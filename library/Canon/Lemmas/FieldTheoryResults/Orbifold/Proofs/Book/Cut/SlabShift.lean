/-
Slabs next to the seam moved affinely to given times.
-/
import Canon.Lemmas.PlaneIsotopy.Bijective
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.SeamShift

/-!
# Moving slabs next to the seam

An increasing diffeomorphism of the line which is the identity outside a compact subset of an
interval is the end of a motion supported in the interval.  So an affine increasing map of one
closed interval of times next to the seam onto another extends to such a motion, and the straight
points over a compact set of the page at times of the one interval are carried to those at the
times of the other by a diffeomorphism of the book supported next to the seam.

## Main results

* `FieldTheoryResults.Orbifold.exists_isSupportedFamily_of_increasing`: the motion.
* `FieldTheoryResults.Orbifold.exists_isSupportedFamily_affine`: the affine move of an interval.
* `FieldTheoryResults.Orbifold.exists_slabShift`: **the slab shift**.
-/

open Set Filter Function Topology Manifold RibbonGraphB
open scoped Manifold ContDiff Topology
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (bookChart straightPoint straightDomain)

universe w' v'

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- An increasing map of the line with support in an interval is the end of a motion supported
there. -/
theorem exists_isSupportedFamily_of_increasing {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (hd : ∀ t, 0 < deriv q t) {A B : ℝ} {U : Set ℝ} (hU : Icc A B ⊆ U)
    (hfix : ∀ t ∉ Icc A B, q t = t) :
    ∃ T : ℝ → ℝ → ℝ, IsSupportedFamily U T ∧ ∀ t, T 1 t = q t := by
  let c : ℝ → ℝ := Real.smoothTransition
  let h : ℝ → ℝ → ℝ := fun u t => t + c u * (q t - t)
  have hs : ContDiff ℝ ∞ (uncurry h) := contDiff_snd.add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hq.comp contDiff_snd).sub contDiff_snd))
  have hdh : ∀ u t, HasDerivAt (h u) (1 + c u * (deriv q t - 1)) t := fun u t =>
    (hasDerivAt_id t).add
      (((hq.differentiable (by simp) t).hasDerivAt.sub (hasDerivAt_id t)).const_mul (c u))
  have hpos : ∀ u t, 0 < 1 + c u * (deriv q t - 1) := fun u t => by
    rcases le_or_gt 1 (deriv q t) with h1 | h1
    · nlinarith [Real.smoothTransition.nonneg u]
    · have : c u ≤ 1 := Real.smoothTransition.le_one u
      nlinarith [hd t]
  have hid : ∀ u, ∀ t ∉ Icc A B, h u t = t := fun u t ht => by simp [h, hfix t ht]
  have hbij : ∀ u, Bijective (h u) := fun u => by
    refine ⟨(strictMono_of_hasDerivAt_pos (hdh u) (hpos u)).injective,
      (continuous_iff_continuousAt.2 fun t => (hdh u t).continuousAt).surjective ?_ ?_⟩
    · exact tendsto_id.congr' ((eventually_gt_atTop B).mono fun t ht =>
        (hid u t fun hm => ht.not_ge hm.2).symm)
    · exact tendsto_id.congr' ((eventually_lt_atBot A).mono fun t ht =>
        (hid u t fun hm => ht.not_ge hm.1).symm)
  obtain ⟨G, hG⟩ := PlaneIsotopy.exists_isotopy_of_bijective hs hbij fun u t =>
    ⟨_, (hdh u t).hasFDerivAt_equiv (hpos u t).ne'⟩
  let k : ℝ → ℝ → ℝ := fun u t => (G.symm (u, t)).2
  have hks : ContDiff ℝ ∞ (uncurry k) := by
    obtain ⟨g', hg', hgs'⟩ : ∃ g', (G.symm : ℝ × ℝ → ℝ × ℝ) = g' ∧
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ g' :=
      ⟨_, rfl, G.symm.contMDiff⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff, ← hg'] at hgs'
    exact contDiff_snd.comp hgs'
  have hkh : ∀ u t, k u (h u t) = t := fun u t => by
    show (G.symm (u, h u t)).2 = t
    rw [← hG u t, Diffeomorph.symm_apply_apply]
  refine ⟨h, ⟨hs, fun t => by simp [h, c], ⟨k, hks, fun u t => ⟨hkh u t, ?_⟩⟩, Icc A B,
    isCompact_Icc, hU, hid⟩, fun t => by simp [h, c]⟩
  obtain ⟨v, rfl⟩ := (hbij u).2 t
  rw [hkh]

/-- **An affine move of an interval.**  Of two closed intervals inside an open one the first is
carried onto the second affinely, and near it, by a motion supported in the open one. -/
theorem exists_isSupportedFamily_affine {l r a b c d : ℝ} (hla : l < a) (hab : a < b) (hbr : b < r)
    (hlc : l < c) (hcd : c < d) (hdr : d < r) :
    ∃ T : ℝ → ℝ → ℝ, IsSupportedFamily (Ioo l r) T ∧
      ∀ᶠ t in 𝓝ˢ (Icc a b), T 1 t = c + (d - c) / (b - a) * (t - a) := by
  set s := (d - c) / (b - a) with hs
  have hs0 : 0 < s := div_pos (by linarith) (by linarith)
  set L : ℝ → ℝ := fun t => c + s * (t - a) with hL
  have hLs : ContDiff ℝ ∞ L := contDiff_const.add (contDiff_const.mul
    (contDiff_id.sub contDiff_const))
  have hLd : ∀ t, HasDerivAt L s t := fun t => by
    simpa [hL] using (((hasDerivAt_id t).sub_const a).const_mul s).const_add c
  have hLb : L b = d := by
    have : s * (b - a) = d - c := div_mul_cancel₀ _ (by linarith)
    simp only [hL]
    linarith
  -- room on either side
  have hLa : L a = c := by simp [hL]
  obtain ⟨a₁, h1, ha₁, ha₁'⟩ : ∃ a₁, l < a₁ ∧ a₁ < a ∧ l < L a₁ := by
    have h : ∀ᶠ t in 𝓝[<] a, l < t ∧ t < a ∧ l < L t := by
      filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hla),
        nhdsWithin_le_nhds (hLs.continuous.continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds (show l < L a by rwa [hLa])))] with t h h' h''
      exact ⟨h', h, h''⟩
    exact h.exists
  obtain ⟨b₁, h2, hb₁, hb₁'⟩ : ∃ b₁, b₁ < r ∧ b < b₁ ∧ L b₁ < r := by
    have h : ∀ᶠ t in 𝓝[>] b, t < r ∧ b < t ∧ L t < r := by
      filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hbr),
        nhdsWithin_le_nhds (hLs.continuous.continuousAt.preimage_mem_nhds
          (Iio_mem_nhds (show L b < r by rwa [hLb])))] with t h h' h''
      exact ⟨h', h, h''⟩
    exact h.exists
  obtain ⟨A, hA, hA'⟩ := exists_between (lt_min h1 ha₁')
  obtain ⟨B, hB, hB'⟩ := exists_between (max_lt h2 hb₁')
  obtain ⟨hAa, hAL⟩ := lt_min_iff.1 hA'
  obtain ⟨hBb, hBL⟩ := max_lt_iff.1 hB
  obtain ⟨q₁, hq₁, hd₁, hq₁l, hq₁r⟩ := exists_smooth_increasing_glue (f := id) (g := L)
    contDiff_id hLs (fun t => by simp) (fun t => by rw [(hLd t).deriv]; exact hs0) hAa hAL
  obtain ⟨q, hq, hd, hql, hqr⟩ := exists_smooth_increasing_glue (f := q₁) (g := id) hq₁
    contDiff_id hd₁ (fun t => by simp) hBb (by rw [hq₁r b₁ (by linarith)]; exact hBL)
  obtain ⟨T, hT, hT1⟩ := exists_isSupportedFamily_of_increasing hq hd
    (A := A) (B := B) (U := Ioo l r) (Icc_subset_Ioo hA hB') fun t ht => by
      rcases le_or_gt t A with h | h
      · rw [hql t (by linarith), hq₁l t h]
        rfl
      · exact hqr t (le_of_not_ge fun h' => ht ⟨h.le, h'⟩)
  refine ⟨T, hT, eventually_of_mem ((isOpen_Ioo (a := a₁) (b := b₁)).mem_nhdsSet.2
    (Icc_subset_Ioo ha₁ hb₁)) fun t ht => ?_⟩
  rw [hT1, hql t ht.2.le, hq₁r t ht.1.le]

variable {n : ℕ} {W : List (Fin (n - 1) × Bool)}
  {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {g : C(V.carrier, X)}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  (P : Presentation φ w t d V.orientation g) (hW : ∀ z, monodromy W z = monodromy w z)
  {tm : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (h₀ : ∀ t ≤ δ, tm t = 0)
  (h₁ : ∀ t, 1 - δ ≤ t → tm t = W.length)
include hW hδ h₀ h₁

/-- **The slab shift.**  The straight points over a compact set `Z` of the page, inside an open set
`U` of it, at the times `[a, b]` next to the seam are carried affinely to those at the times
`[c, d]`, also near them, by an oriented diffeomorphism of the book, which is the identity away
from the straight points over `U` next to the seam. -/
theorem exists_slabShift (htm : ContDiff ℝ ∞ tm) (hδ' : δ ≤ 1 / 4) {U : Set ℂ} (hU : IsOpen U)
    (hUd : U ⊆ straightDomain (centres W 0)) {Z : Set ℂ} (hZ : IsCompact Z) (hZU : Z ⊆ U)
    {a b c d' : ℝ} (ha : -δ < a) (hab : a < b) (hb : b < δ) (hc : -δ < c) (hcd : c < d')
    (hd : d' < δ) :
    ∃ Ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V.carrier,
      V.orientation.Preserves V.orientation Ψ ∧
      (∀ᶠ p in 𝓝ˢ {p | straightPoint p ∈ Z ∧ p.2.2 ∈ Icc a b},
        Ψ (bookChart P.quot W tm p) =
          bookChart P.quot W tm (p.1, p.2.1, c + (d' - c) / (b - a) * (p.2.2 - a))) ∧
      ∀ y ∉ bookChart P.quot W tm '' {p | straightPoint p ∈ U ∧ p.2.2 ∈ Ioo (-δ) δ},
        Ψ y = y := by
  obtain ⟨T, hT, hTab⟩ := exists_isSupportedFamily_affine ha hab hb hc hcd hd
  obtain ⟨Θ, Ψ, -, hsp, -, hnear, hΨo, hΨ, hfix⟩ :=
    exists_slabMove P hW hδ h₀ h₁ htm hδ' hU hUd hZ hZU hT
  refine ⟨Ψ, hΨo, eventually_nhdsSet_iff_forall.2 fun p hp => ?_, hfix⟩
  have hc₁ : ContinuousAt straightPoint p :=
    (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousAt
  have hc₂ : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.2) p := by fun_prop
  filter_upwards [hc₁.eventually (hU.eventually_mem (hZU hp.1)),
    hc₁.eventually (eventually_nhdsSet_iff_forall.1 hnear _ hp.1),
    hc₂.eventually (isOpen_Ioo.eventually_mem (show p.2.2 ∈ Ioo (-δ) δ from
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)),
    hc₂.eventually (eventually_nhdsSet_iff_forall.1 hTab _ hp.2)] with p' hzU hzn ht hta
  rw [hΨ p' ⟨hzU, ht⟩]
  congr 1
  obtain ⟨e₁, e₂⟩ := Complex.ext_iff.1 (hsp p')
  refine Prod.ext e₁ (Prod.ext e₂ ?_)
  rw [hzn p' rfl, hta]

end FieldTheoryResults.Orbifold

end
