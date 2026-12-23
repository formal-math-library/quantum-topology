/-
Thin squeezed models at the seam moved onto the lenses of a layout.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.PlacedMembers
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensInside
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Move.Straight

/-!
# Placed models become lenses

Motions supported over the insides of the regions of a layout next to the seam have disjoint
supports in the book, so they combine into one diffeomorphism.  With it thin enough models,
squeezed along the chart of a reference and placed at the seam, become the handlebodies over a
level inside the lenses of the layout.

## Main results

* `FieldTheoryResults.Orbifold.IsRegionLayout.disjoint_regionInside`: the insides of two regions are
  disjoint.
* `FieldTheoryResults.Orbifold.exists_seamPush`: motions over the regions as one diffeomorphism.
* `FieldTheoryResults.Orbifold.exists_placedLenses`: **placed models become lenses**.
-/

open Set Function Filter Topology Manifold RibbonGraphB
open scoped Manifold ContDiff
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (bookSchedule bookFlips bookWord slots monodromy_bookWord)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (bookChart toSpace straightPoint straightDomain
  bookPoint)
open Canon.HandlebodyProfile (edge rounded)

universe w' v'

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ} {ι : Type}

/-- The insides of two regions of a layout are disjoint. -/
theorem IsRegionLayout.disjoint_regionInside {w : List (Fin (n - 1) × Bool)} {g a : ι → ℕ}
    (hL : IsRegionLayout w g a) {i j : ι} (hij : i ≠ j) :
    Disjoint (regionInside (hL.le i)) (regionInside (hL.le j)) := by
  refine Set.disjoint_left.2 fun z hi hj => ?_
  obtain ⟨x, q, rfl⟩ : ∃ x q, regionPoint (hL.le j) x q = z := by
    simpa [regionSet] using interior_subset hj.1
  exact rowPoint_notMem_regionInside w (h := hL.le i) (i := regionTri (hL.le j) x)
    (fun ⟨x', e⟩ => hL.regionTri_ne hij x' x e) q hi

variable {X : Type v'} [TopologicalSpace X] {x₀ : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x₀ ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {γ : C(V.carrier, X)}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  {g a : ι → ℕ}

/-- **Motions over the regions as one diffeomorphism.** -/
theorem exists_seamPush (P : Presentation φ w t d V.orientation γ) [Finite ι]
    {W : List (Fin (n - 1) × Bool)} (hW : ∀ z, monodromy W z = monodromy w z) {tm : ℝ → ℝ}
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1 / 4) (h₀ : ∀ s ≤ b, tm s = 0)
    (h₁ : ∀ s, 1 - b ≤ s → tm s = W.length) (htm : ContDiff ℝ ∞ tm)
    (hL : IsRegionLayout w g a) {F : ι → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hF : ∀ i, IsSupportedFamily (seamSlab (hL.le i) b) (F i)) :
    ∃ Ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V.carrier,
      V.orientation.Preserves V.orientation Ψ ∧
      ∀ i, ∀ p ∈ seamSlab (hL.le i) b,
        Ψ (bookChart P.quot W tm p) = bookChart P.quot W tm (F i 1 p) := by
  have e₀ : centres W 0 = slots n := funext fun k => Braid.strand_zero W k
  have hdom : ∀ i, ∀ p ∈ seamSlab (hL.le i) b,
      straightPoint p ∈ straightDomain (centres W 0) := fun i p hp => e₀ ▸ hp.1.2
  have hloc : ∀ i, ∀ p ∈ seamSlab (hL.le i) b,
      straightPoint p ∈ straightDomain (centres W (tm (Int.fract p.2.2))) := fun i p hp => by
    rcases le_or_gt 0 p.2.2 with h | h
    · rw [Int.fract_eq_self.2 ⟨h, by linarith [hp.2.2]⟩, h₀ _ hp.2.2.le]
      exact hdom i p hp
    · have e : Int.fract p.2.2 = p.2.2 + 1 := by
        rw [← Int.fract_add_one, Int.fract_eq_self.2 ⟨by linarith [hp.2.1], by linarith⟩]
      rw [e, h₁ _ (by linarith [hp.2.1]), Cell.centres_length, Cell.straightDomain_comp]
      exact hdom i p hp
  have hseam := injOn_bookChart_seam P hW hb h₀ h₁ hb'
  choose Φ hΦ hΦq using fun i => (hF i).exists_isPush (o := V.orientation) (-spaceOrientation)
    (isOpen_seamSlab (hL.le i) b)
    (fun p hp => (Cell.isLocalDiffeomorphAt_bookChart P hW hb h₀ h₁ htm
      (hloc i p hp)).1.contMDiffAt.contMDiffWithinAt)
    (fun p hp => (Cell.isLocalDiffeomorphAt_bookChart P hW hb h₀ h₁ htm (hloc i p hp)).2)
    (InjOn.mono (fun p hp => (⟨hdom i p hp, hp.2⟩ : straightPoint p ∈
      straightDomain (centres W 0) ∧ p.2.2 ∈ Ioo (-b) b)) hseam)
  obtain ⟨Ψ, hΨ, hΨi, -⟩ := exists_isPush_pieces hΦ fun i j hij => by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    obtain rfl := hseam ⟨hdom j q hq, hq.2⟩ ⟨hdom i p hp, hp.2⟩ e
    exact Set.disjoint_left.1 (hL.disjoint_regionInside hij) hp.1 hq.1
  exact ⟨Ψ, hΨ.preserves, fun i p hp => (hΨi i _ ⟨p, hp, rfl⟩).trans (hΦq i p hp)⟩

/-- **Placed models become lenses.**  For models squeezed along charts of references, over their
levels, there is a lens family of the layout, with charts moved from those of the references, such
that one oriented diffeomorphism carries every thin enough placed copy onto the level inside its
lens. -/
theorem exists_placedLenses (P : Presentation φ w t d V.orientation γ) [Fintype ι]
    (hL : IsRegionLayout w g a) (m : ι → ℕ) (hm : ∀ i, a i + m i ≤ n)
    {δ : ∀ i, RegionIndex (g i) → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
    {K₀ : ι → ℝ × ℝ × ℝ → ℂ} {h₀ : ∀ i, 1 + g i ≤ g i + 2}
    (hδ : ∀ i, IsRegionPattern (g i) (δ i)) (hK₀ : ∀ i, IsRegionChart (h₀ i) (δ i) (K₀ i))
    {L : ι → ℝ} (hLv : ∀ i, 0 < L i)
    {Θ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΘ : ∀ i, IsModelSqueeze (g i) (K₀ i) (L i) (Θ i))
    (hwin : ∀ i, ∀ p ∈ levelSolid (g i) (L i),
      scaleNormal 0 (Θ i (Skein.ofCoords3 p)) ∈ holedRect (m i)) :
    ∃ (K : ι → ℝ × ℝ × ℝ → ℂ) (b c h κ : ℝ) (χ : ℝ → ℝ) (ρ : C(page n, ℝ))
      (Φ : ∀ j, C(closedRounded (g j), V.carrier)),
      0 < c ∧ c ≤ b ∧ (bookFlips w).length * c + DefectTQFT.MoveBall.rate ≤ 1 / 2 ∧
      ContDiff ℝ ∞ χ ∧ (∀ s, s ≤ c / 2 → χ s = 1) ∧ (∀ s, c ≤ s → χ s = 0) ∧
      IsLensFamily P hL δ K b κ ρ Φ ∧ IsLensProfile ρ χ h ∧ κ * Real.sqrt edge < h ∧
      (∀ i, ∃ W, IsRegionMotion (h₀ := h₀ i) (hL.le i) (δ i) (K₀ i) W ∧
        K i = fun p => W 1 (K₀ i p, p.2.2)) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V.carrier,
        V.orientation.Preserves V.orientation Ψ ∧
        ∀ i (p : closedRounded (g i)), p.1 ∈ levelSolid (g i) (L i) →
          Ψ (P.surgery (Knot.stereoInv
            (seamChart w (a i) (scaleNormal ε (Θ i (Skein.ofCoords3 p.1)))))) = Φ i p := by
  choose K hK hW hmove using fun i =>
    exists_straightMove (hδ i) (hK₀ i) (hLv i) (hΘ i) (hL.le i) (hL.one_le i) (hL.lt i)
  obtain ⟨b, c, h, κ₀, χ, hκ₀, hc, hcb, hcF, hχ, hone, hzero, hfam⟩ :=
    exists_isLensFamily P hL hδ hK
  obtain ⟨ρ, Φ, hΦ, hprof, hκh⟩ := hfam κ₀ (right_mem_Ioc.2 hκ₀)
  refine ⟨K, b, c, h, κ₀, χ, ρ, Φ, hc, hcb, hcF, hχ, hone, hzero, hΦ, hprof, hκh, hW, ?_⟩
  have hb : 0 < b := hc.trans_le hcb
  -- near the seam the readings agree
  set Z := ⋃ i, seamPage (a i) '' holedRect (m i)
  obtain ⟨hZc, hZd⟩ : IsCompact Z ∧ Z ⊆ straightDomain (slots n) :=
    isCompact_iUnion_seamPage a m hm
  have hread := eventually_surgery_seamBook P (monodromy_bookWord w) hb hΦ.time_start
    hΦ.time_end (Stages.contDiff_staircase _ _) hZd fun z hz => by
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hz
      exact eventually_bookPoint_seamPage (hm i) hx
  have hts : Continuous fun r : ℂ × ℝ => toSpace r.1 r.2 :=
    (Complex.continuous_re.comp continuous_fst).prodMk
      ((Complex.continuous_im.comp continuous_fst).prodMk continuous_snd)
  have htube := (hts.tendsto_nhdsSet (s := Z ×ˢ {(0 : ℝ)})
    (fun r hr => show straightPoint (toSpace r.1 r.2) ∈ Z ∧ r.2 = 0 from
      ⟨by simpa [straightPoint, toSpace] using hr.1, hr.2⟩)).eventually hread
  rw [hZc.nhdsSet_prod_eq isCompact_singleton, nhdsSet_singleton, eventually_prod_iff] at htube
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := htube
  obtain ⟨η, hη, hpbη⟩ := Metric.eventually_nhds_iff.1 hpb
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * Real.sqrt edge < min η b :=
    Eventually.filter_mono nhdsWithin_le_nhds
      (((continuous_id.mul continuous_const).tendsto 0).eventually
        (Iio_mem_nhds (by simpa using lt_min hη hb)))
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε hε hε0
  choose F hF hFe using fun i => hmove i b ε κ₀ hε0 hΦ.depth_pos
    (hε.trans_le (min_le_right _ _)) hΦ.depth_lt
  obtain ⟨Ψ, hΨo, hΨ⟩ := exists_seamPush P (monodromy_bookWord w) hb hΦ.margin_le hΦ.time_start
    hΦ.time_end (Stages.contDiff_staircase _ _) hL hF
  refine ⟨Ψ, hΨo, fun i p hp => ?_⟩
  set x := Θ i (Skein.ofCoords3 p.1) with hx
  obtain ⟨-, -, hx1⟩ := (hΘ i).mem_slotBox hp
  rw [← hx] at hx1
  have hin : p.1 ∈ openRounded (g i) := levelSolid_subset (hLv i) hp
  have hmemZ : seamPage (a i) x ∈ Z := by
    refine mem_iUnion.2 ⟨i, _, hwin i _ hp, ?_⟩
    rw [← hx]
    simp [seamPage, scaleNormal]
  have htime : |ε * x 1| < η := by
    rw [hx1, abs_mul, abs_neg, abs_of_pos (show 0 < ε from hε0)]
    refine (mul_le_mul_of_nonneg_left ?_ (le_of_lt (α := ℝ) hε0)).trans_lt
      (hε.trans_le (min_le_left _ _))
    exact Real.abs_le_sqrt ((levelSolid_profile hp).2 (hLv i).le)
  have hq := hab (x := seamPage (a i) x) (hpa.self_of_nhdsSet _ hmemZ) (y := ε * x 1)
    (hpbη (by rwa [Real.dist_eq, sub_zero]))
  have hsc : seamChart w (a i) (scaleNormal ε x) =
      seamBook w (-(toSpace (seamPage (a i) x) (ε * x 1)).2.2,
        straightPoint (toSpace (seamPage (a i) x) (ε * x 1))) := by
    simp [seamChart, seamPage, scaleNormal, straightPoint, toSpace, mul_comm ε]
    ring_nf
  rw [hsc, hq]
  set q := toSpace (seamPage (a i) x) (ε * x 1) with hqdef
  have hq1 : F i 1 q = toSpace (K i p.1) (-(κ₀ * p.1.2.2)) := by
    rw [← hFe i p.1 hp, hqdef, ← hx]
    congr 2
    exact Complex.ext (by simp [seamPage, add_comm]) (by simp [seamPage])
  have htarget : F i 1 q ∈ seamSlab (hL.le i) b := by
    rw [hq1]
    obtain ⟨y, r, e, -, hin'⟩ := hΦ.exists_of_mem_openRounded hin
    have hκ := abs_lt.1 (hΦ.depth_mul_abs_lt p)
    refine ⟨?_, by show -(κ₀ * p.1.2.2) ∈ Ioo (-b) b; constructor <;> linarith⟩
    rw [show straightPoint (toSpace (K i p.1) (-(κ₀ * p.1.2.2))) = K i p.1 from
      Complex.ext rfl rfl, ← e]
    exact hin'
  have hqO : q ∈ seamSlab (hL.le i) b := by
    obtain ⟨-, -, -, C, -, hCO, hid⟩ := hF i
    by_contra hq'
    have e := hid 1 q fun hC => hq' (hCO hC)
    rw [e] at htarget
    exact hq' htarget
  rw [hΨ i q hqO, hq1, hΦ.apply_inside i p hin]

end FieldTheoryResults.Orbifold

end
