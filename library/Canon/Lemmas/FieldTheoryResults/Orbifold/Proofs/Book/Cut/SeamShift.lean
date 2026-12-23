/-
Pushing figures in straight coordinates through the seam.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.BookChart
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Coordinates.Path
import Canon.Lemmas.Manifold.Push
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal

/-!
# Pushing through the seam

Next to the seam the centres stand at the slots and the straight coordinates are periodic in the
time.  A motion along the time, supported next to the seam over the straight page of the slots,
therefore gives a diffeomorphism of the book; it carries a slab just after the seam to times just
before it.

## Main results

* `FieldTheoryResults.Orbifold.injOn_pagePoint`: the points of the page are faithful.
* `FieldTheoryResults.Orbifold.eq_of_bookChart_eq`: two straight points with one point of the book.
* `FieldTheoryResults.Orbifold.injOn_bookChart_seam`: the straight coordinates next to the seam are faithful.
* `FieldTheoryResults.Orbifold.exists_slabMove`: the diffeomorphism following a motion of the time.
* `FieldTheoryResults.Orbifold.exists_seamShift`: the push.
-/

open Set Filter Topology Manifold RibbonGraphB
open scoped Manifold ContDiff Topology
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (bookChart straightPoint straightDomain pagePoint)

universe w' v'

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ} {W : List (Fin (n - 1) × Bool)}

/-- **Two straight points with one point of the page are equal.** -/
theorem injOn_pagePoint (W : List (Fin (n - 1) × Bool)) (s : ℝ) :
    InjOn (pagePoint W s) (straightDomain (centres W s)) := fun z hz z' hz' e => by
  have h := Coordinates.offSlits_of_mem_straightDomain hz
  have h' := Coordinates.offSlits_of_mem_straightDomain hz'
  refine Coordinates.gauged_injOn (Model.isCentres_strand W s) 0 h h' ?_
  rw [← (Coordinates.turn_bookPos_bookPoint W s h.1 h.2).2,
    ← (Coordinates.turn_bookPos_bookPoint W s h'.1 h'.2).2]
  exact congrArg (fun p => turn W s (bookPos n p)) e

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {g : C(V.carrier, X)}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  (P : Presentation φ w t d V.orientation g) (hW : ∀ z, monodromy W z = monodromy w z)
  {tm : ℝ → ℝ}

include hW in
/-- **Two straight points with one point of the book** are one straight point at one time of the
turn. -/
theorem eq_of_bookChart_eq {p p' : ℝ × ℝ × ℝ}
    (hp : straightPoint p ∈ straightDomain (centres W (tm (Int.fract p.2.2))))
    (hp' : straightPoint p' ∈ straightDomain (centres W (tm (Int.fract p'.2.2))))
    (heq : bookChart P.quot W tm p = bookChart P.quot W tm p') :
    straightPoint p = straightPoint p' ∧ Int.fract p.2.2 = Int.fract p'.2.2 := by
  let s : Icc (0 : ℝ) 1 := ⟨Int.fract p.2.2, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  let s' : Icc (0 : ℝ) 1 := ⟨Int.fract p'.2.2, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hz : straightPoint p ∈ straightDomain (centres W (tm s)) := hp
  have hz' : straightPoint p' ∈ straightDomain (centres W (tm s')) := hp'
  have hm := pageInterior_subset_page n (Cell.pagePoint_mem hz)
  have hm' := pageInterior_subset_page n (Cell.pagePoint_mem hz')
  rw [Cell.bookChart_of_fract P.quot (s := s) rfl hm,
    Cell.bookChart_of_fract P.quot (s := s') rfl hm', P.quot_eq_iff] at heq
  rcases (eqvGen_glue_inner w heq).2 (Cell.pagePoint_mem hz) with e | ⟨e, -⟩ | ⟨-, e, -⟩
  · obtain ⟨epage, es⟩ := Prod.mk.injEq .. ▸ e
    have hval : pagePoint W (tm s) (straightPoint p) = pagePoint W (tm s') (straightPoint p') :=
      congrArg Subtype.val epage
    rw [← es] at hval hz'
    exact ⟨injOn_pagePoint W _ hz hz' hval, congrArg Subtype.val es⟩
  · exact absurd e (Int.fract_lt_one _).ne
  · exact absurd e (Int.fract_lt_one _).ne

variable {δ : ℝ} (hδ : 0 < δ) (h₀ : ∀ t ≤ δ, tm t = 0)
  (h₁ : ∀ t, 1 - δ ≤ t → tm t = W.length)
include hW hδ h₀ h₁

/-- **The straight coordinates are faithful next to the seam.** -/
theorem injOn_bookChart_seam (hδ' : δ ≤ 1 / 4) :
    InjOn (bookChart P.quot W tm)
      {p | straightPoint p ∈ straightDomain (centres W 0) ∧ p.2.2 ∈ Ioo (-δ) δ} := by
  -- a point next to the seam in the quotient
  have key : ∀ p : ℝ × ℝ × ℝ, straightPoint p ∈ straightDomain (centres W 0) →
      p.2.2 ∈ Ioo (-δ) δ →
        straightPoint p ∈ straightDomain (centres W (tm (Int.fract p.2.2))) := fun p hp ht => by
    rcases le_or_gt 0 p.2.2 with h | h
    · rwa [Int.fract_eq_self.2 ⟨h, by linarith [ht.2]⟩, h₀ _ ht.2.le]
    · have e : Int.fract p.2.2 = p.2.2 + 1 := by
        rw [← Int.fract_add_one, Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith⟩]
      rwa [e, h₁ _ (by linarith [ht.1]), Cell.centres_length, Cell.straightDomain_comp]
  rintro p ⟨hp, ht⟩ p' ⟨hp', ht'⟩ heq
  obtain ⟨ez, ef⟩ := eq_of_bookChart_eq P hW (key p hp ht) (key p' hp' ht') heq
  obtain ⟨j, hj⟩ := Int.fract_eq_fract.1 ef
  obtain rfl : j = 0 := by
    have h1 : ((-1 : ℤ) : ℝ) < j := by push_cast; linarith [ht.1, ht'.2]
    have h2 : (j : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.2, ht'.1]
    have := Int.cast_lt.1 h1
    have := Int.cast_lt.1 h2
    omega
  refine Prod.ext (Complex.ext_iff.1 ez).1 (Prod.ext (Complex.ext_iff.1 ez).2 ?_)
  simpa [sub_eq_zero] using hj

/-- **A move along the time next to the seam.**  A motion `T` of the time supported next to the
seam gives a motion of the straight points over an open set `U` of the page, equal to `T` near a
compact set of them, and a diffeomorphism of the book which follows it. -/
theorem exists_slabMove (htm : ContDiff ℝ ∞ tm) (hδ' : δ ≤ 1 / 4) {U : Set ℂ} (hU : IsOpen U)
    (hUd : U ⊆ straightDomain (centres W 0)) {Z : Set ℂ} (hZ : IsCompact Z) (hZU : Z ⊆ U)
    {T : ℝ → ℝ → ℝ} (hT : IsSupportedFamily (Ioo (-δ) δ) T) :
    let O : Set (ℝ × ℝ × ℝ) := {p | straightPoint p ∈ U ∧ p.2.2 ∈ Ioo (-δ) δ}
    ∃ (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V.carrier),
      IsSupportedFamily O Θ ∧ (∀ p, straightPoint (Θ 1 p) = straightPoint p) ∧
      (∀ p, ∃ u, ∀ q, straightPoint q = straightPoint p → (Θ 1 q).2.2 = T u q.2.2) ∧
      (∀ᶠ z in 𝓝ˢ Z, ∀ p, straightPoint p = z → (Θ 1 p).2.2 = T 1 p.2.2) ∧
      V.orientation.Preserves V.orientation Ψ ∧
      (∀ p ∈ O, Ψ (bookChart P.quot W tm p) = bookChart P.quot W tm (Θ 1 p)) ∧
      ∀ y ∉ bookChart P.quot W tm '' O, Ψ y = y := by
  intro O
  classical
  obtain ⟨T', hT', hinv⟩ := hT.exists_inverse
  -- the cut off over the page
  let pt : ℝ × ℝ → ℂ := fun q => ⟨q.1, q.2⟩
  have hpt : Continuous pt := Complex.equivRealProdCLM.symm.continuous
  have hre : Continuous fun z : ℂ => (z.re, z.im) := Complex.equivRealProdCLM.continuous
  have hZ' : IsCompact ((fun z : ℂ => (z.re, z.im)) '' Z) := hZ.image hre
  obtain ⟨K, hK, hZK, hKd⟩ := exists_compact_between hZ' (hU.preimage hpt)
    (by rintro _ ⟨z, hz, rfl⟩; exact hZU hz)
  obtain ⟨β, hβ, hβ1, hβ0⟩ := RibbonGraphB.exists_contDiff_cutoff hZ' isOpen_interior.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hZK)
  have hβK : ∀ q ∉ K, β q = 0 := fun q hq =>
    (hβ0 q fun h => hq (interior_subset h)).self_of_nhds
  -- the motion of space
  obtain ⟨hTc, hT0, -, C, hC, hCU, hCid⟩ := id hT
  have hT'c := hT'.1
  let Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun u p =>
    (p.1, p.2.1, T (u * β (p.1, p.2.1)) p.2.2)
  have hβ' : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ × ℝ => y.1 * β (y.2.1, y.2.2.1) :=
    contDiff_fst.mul (hβ.comp (by fun_prop))
  have hsm : ∀ {g : ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (Function.uncurry g) → ContDiff ℝ ∞
      (Function.uncurry fun u (p : ℝ × ℝ × ℝ) => (p.1, p.2.1, g (u * β (p.1, p.2.1)) p.2.2)) :=
    fun {g} hg => (contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
        (hg.comp (hβ'.prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))))
  have hΘ : IsSupportedFamily O Θ := by
    refine ⟨hsm hTc, fun p => by simp [Θ, hT0],
      ⟨fun u p => (p.1, p.2.1, T' (u * β (p.1, p.2.1)) p.2.2), hsm hT'c,
        fun u p => by simp [Θ, (hinv _ _).1, (hinv _ _).2]⟩,
      (fun y : (ℝ × ℝ) × ℝ => (y.1.1, y.1.2, y.2)) '' (K ×ˢ C),
      (hK.prod hC).image (by fun_prop), ?_, fun u p hp => ?_⟩
    · rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩
      exact ⟨hKd h1, hCU h2⟩
    · by_cases h : (p.1, p.2.1) ∈ K
      · simp [Θ, hCid _ p.2.2 fun h' => hp ⟨((p.1, p.2.1), p.2.2), ⟨h, h'⟩, rfl⟩]
      · simp [Θ, hβK _ h, hT0]
  -- the push of the manifold
  have hO : IsOpen O := ((hU.preimage
    (hpt.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).inter
      (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)))
  have hloc : ∀ p ∈ O, straightPoint p ∈ straightDomain (centres W (tm (Int.fract p.2.2))) := by
    rintro p ⟨hp, ht⟩
    rcases le_or_gt 0 p.2.2 with h | h
    · rw [Int.fract_eq_self.2 ⟨h, by linarith [ht.2]⟩, h₀ _ ht.2.le]
      exact hUd hp
    · have e : Int.fract p.2.2 = p.2.2 + 1 := by
        rw [← Int.fract_add_one, Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith⟩]
      rw [e, h₁ _ (by linarith [ht.1]), Cell.centres_length, Cell.straightDomain_comp]
      exact hUd hp
  have hseam := injOn_bookChart_seam P hW hδ h₀ h₁ hδ'
  have hinj : InjOn (bookChart P.quot W tm) O := by
    refine hseam.mono ?_
    intro p hp
    exact ⟨hUd hp.1, hp.2⟩
  obtain ⟨Ψ, hΨ, hΨq⟩ := hΘ.exists_isPush (o := V.orientation) (-spaceOrientation) hO
    (fun p hp => (Cell.isLocalDiffeomorphAt_bookChart P hW hδ h₀ h₁ htm
      (hloc p hp)).1.contMDiffAt.contMDiffWithinAt)
    (fun p hp => (Cell.isLocalDiffeomorphAt_bookChart P hW hδ h₀ h₁ htm (hloc p hp)).2)
    hinj
  refine ⟨Θ, Ψ, hΘ, fun p => rfl, fun p => ⟨1 * β (p.1, p.2.1), fun q hq => ?_⟩, ?_,
    hΨ.preserves, hΨq, fun y hy => hΨ.eq_of_notMem hy⟩
  · obtain ⟨e₁, e₂⟩ := Complex.ext_iff.1 hq
    simp only [straightPoint] at e₁ e₂
    show T _ _ = T _ _
    rw [e₁, e₂]
  · refine eventually_nhdsSet_iff_forall.2 fun z hz => ?_
    filter_upwards [hre.continuousAt.eventually (hβ1 _ ⟨z, hz, rfl⟩)] with z' hz' p hp
    show T _ _ = T _ _
    rw [show (p.1, p.2.1) = (z'.re, z'.im) by rw [← hp]; rfl, hz', mul_one]

/-- **A push through the seam.**  It carries the straight points over a compact set of the page at
the times `[a, b]` next to the seam to times before the seam, along the time and in order, keeps
the straight points of all others, and is the identity away from the seam. -/
theorem exists_seamShift (htm : ContDiff ℝ ∞ tm) (hδ' : δ ≤ 1 / 4) {Z : Set ℂ} (hZ : IsCompact Z)
    (hZd : Z ⊆ straightDomain (centres W 0)) {a b : ℝ} (ha : a ∈ Ioo (-δ) δ) (hb : b ∈ Ioo (-δ) δ) :
    let O : Set (ℝ × ℝ × ℝ) :=
      {p | straightPoint p ∈ straightDomain (centres W 0) ∧ p.2.2 ∈ Ioo (-δ) δ}
    ∃ (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V.carrier),
      IsSupportedFamily O Θ ∧ (∀ p, straightPoint (Θ 1 p) = straightPoint p) ∧
      (∀ p q, straightPoint p = straightPoint q → p.2.2 < q.2.2 →
        (Θ 1 p).2.2 < (Θ 1 q).2.2) ∧
      (∀ p, straightPoint p ∈ Z → p.2.2 ∈ Icc a b → (Θ 1 p).2.2 ∈ Ioo (-δ) 0) ∧
      V.orientation.Preserves V.orientation Ψ ∧
      (∀ p ∈ O, Ψ (bookChart P.quot W tm p) = bookChart P.quot W tm (Θ 1 p)) ∧
      ∀ y ∉ bookChart P.quot W tm '' O, Ψ y = y := by
  intro O
  -- the motion of the time
  obtain ⟨T, hT, hTb⟩ := exists_isSupportedFamily_apply_eq (U := Ioo (-δ) δ) isOpen_Ioo
    isPreconnected_Ioo hb (show -(δ / 2) ∈ Ioo (-δ) δ from ⟨by linarith, by linarith⟩)
  have hmono : ∀ u, StrictMono (T u) := fun u => by
    rcases ((hT.contDiff u).continuous.strictMono_of_inj (hT.bijective u).1) with h | h
    · exact h
    · have h1 := h (show δ + 1 < δ + 2 by linarith)
      rw [hT.eq_of_notMem u fun hh => by linarith [hh.2],
        hT.eq_of_notMem u fun hh => by linarith [hh.2]] at h1
      linarith
  obtain ⟨Θ, Ψ, hΘ, hsp, hfib, hnear, hΨo, hΨ, hfix⟩ :=
    exists_slabMove P hW hδ h₀ h₁ htm hδ' (isOpen_iff_eventually.2 fun z hz =>
      Cell.eventually_mem_straightDomain (c := fun _ => centres W 0) continuousAt_const
        continuousAt_id hz) subset_rfl hZ hZd hT
  refine ⟨Θ, Ψ, hΘ, hsp, fun p q hpq hlt => ?_, fun p hp ht => ?_, hΨo, hΨ, hfix⟩
  · obtain ⟨u, hu⟩ := hfib q
    rw [hu q rfl, hu p hpq]
    exact hmono u hlt
  · rw [(eventually_nhdsSet_iff_forall.1 hnear _ hp).self_of_nhds p rfl]
    refine ⟨(hT.mapsTo 1 (show p.2.2 ∈ Ioo (-δ) δ from
      ⟨by linarith [ha.1, ht.1], by linarith [hb.2, ht.2]⟩)).1, ?_⟩
    have := (hmono 1).monotone ht.2
    rw [hTb] at this
    linarith

end FieldTheoryResults.Orbifold

end
