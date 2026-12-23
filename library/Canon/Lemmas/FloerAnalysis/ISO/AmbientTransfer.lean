/-
Ambient isotopies: inverses, supports away from a closed set, and transfer between surfaces.
-/
import Canon.Lemmas.FloerAnalysis.BP.CircleIsotopyExtension
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.ImmersionRetraction

/-!
# Operations on ambient isotopies

An ambient isotopy can be inverted.  If it fixes a closed set that misses some circles, another
isotopy of compact support away from that set moves the circles in the same way.  An isotopy of
compact support inside an open set of the ambient space acts on every other immersed manifold
that agrees with the first in this open set.

## Main results

* `FloerAnalysis.Isotopy.AmbientIsotopy.inv`: the inverse isotopy.
* `FloerAnalysis.Isotopy.AmbientIsotopy.exists_clear`: support away from the fixed set.
* `FloerAnalysis.Isotopy.AmbientIsotopy.exists_transfer`: the transferred isotopy.
-/

open Set Filter Topology Real
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Isotopy

section Inverse

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {P : Set X}

/-- The inverse of an ambient isotopy. -/
def AmbientIsotopy.inv (A : AmbientIsotopy I P) : AmbientIsotopy I P where
  map t := (A.map t).symm
  contMDiff_map := A.contMDiff_symm
  contMDiff_symm := A.contMDiff_map
  map_zero z := (A.map 0).toEquiv.symm_apply_eq.2 (A.map_zero z).symm
  map_eq_self t z hz := (A.map t).toEquiv.symm_apply_eq.2 (A.map_eq_self t z hz).symm

/-- The inverse undoes the isotopy. -/
theorem AmbientIsotopy.inv_map (A : AmbientIsotopy I P) (t : ℝ) (x : X) :
    A.inv.map t (A.map t x) = x :=
  (A.map t).symm_apply_apply x

end Inverse

section Clear

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [SigmaCompactSpace S]

/-- When an isotopy fixes a closed set `P` which some disjoint circles miss, an isotopy of
compact support away from `P` moves the circles in the same way. -/
theorem AmbientIsotopy.exists_clear {P : Set S} (A : AmbientIsotopy 𝓘(ℝ, ℂ) P) (hP : IsClosed P)
    {n : ℕ} {c : Fin n → Circle → S}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hcP : ∀ i, Disjoint (range (c i)) P) :
    ∃ L : Set S, IsCompact L ∧ Disjoint L P ∧ ∃ B : AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ,
      ∀ i u, B.map 1 (c i u) = A.map 1 (c i u) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  set G : Fin n → ℝ → Circle → S := fun i t u => A.map (smoothTransition t) (c i u) with hG
  have hoff : ∀ i t u, A.map t (c i u) ∉ P := fun i t u h => by
    have h' := (A.map t).injective (A.map_eq_self t _ h).symm
    exact disjoint_left.1 (hcP i) (mem_range_self u) (h' ▸ h)
  -- the track of the circles
  set Q : Set S := ⋃ i, (fun p : ℝ × Circle => A.map p.1 (c i p.2)) '' (Icc 0 1 ×ˢ univ)
  have hQ : IsCompact Q := isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_univ).image
    (A.contMDiff_map.continuous.comp
      (continuous_fst.prodMk ((hc i).isEmbedding.continuous.comp continuous_snd)))
  have hQP : Q ⊆ Pᶜ := iUnion_subset fun i => by
    rintro _ ⟨p, -, rfl⟩
    exact hoff i p.1 p.2
  obtain ⟨L, hL, hQL, hLP⟩ := exists_compact_between hQ hP.isOpen_compl hQP
  have hGL : ∀ i t u, G i t u ∈ interior L := fun i t u => hQL (mem_iUnion.2
    ⟨i, (smoothTransition t, u), ⟨⟨smoothTransition.nonneg t, smoothTransition.le_one t⟩,
      mem_univ u⟩, rfl⟩)
  have hsheet : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (BP.sheet (G i)) := fun i =>
    A.contMDiff_map.comp ((smoothTransition.contDiff.comp contDiff_fst).contMDiff.prodMk
      ((hc i).contMDiff.comp (contMDiff_circleExp.comp contDiff_snd.contMDiff)))
  have hemb : ∀ t i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (G i t) := fun t i =>
    (hc i).diffeomorph_comp (A.map (smoothTransition t))
  have hdis : ∀ t, Pairwise fun i j => Disjoint (range (G i t)) (range (G j t)) := fun t i j hij => by
    show Disjoint (range (A.map (smoothTransition t) ∘ c i)) (range (A.map (smoothTransition t) ∘ c j))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective (A.map _).injective (hcd hij)
  have hne : ∀ i t θ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ' => BP.sheet (G i) (t, θ')) θ (1 : ℝ) ≠ 0 := by
    intro i t θ
    have hfam := Diag.isCurveFamily_of_isSmoothEmbedding (c := fun k => G k t) (hemb t) (hdis t)
    show curveVelocity (fun θ' => G i t (Circle.exp θ')) θ ≠ 0
    rw [RegionIndex.curveVelocity_comp_exp (c := G i t) (hfam.contMDiff i)]
    exact hfam.velocity_ne_zero i _
  have hinj : ∀ t i j u v, G i t u = G j t v → i = j ∧ u = v := by
    intro t i j u v huv
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hdis t hij) (mem_range_self u) ⟨v, huv.symm⟩
    exact ⟨rfl, (hemb t i).isEmbedding.injective huv⟩
  obtain ⟨D, hD, hD', hD0, hfix, hcarry⟩ :=
    BP.exists_diffeotopy_of_movingCircles (F := G) isOpen_interior.isClosed_compl hL
      (by rw [compl_compl]; exact interior_subset) hsheet hne hinj fun i t u h => h (hGL i t u)
  refine ⟨L, hL, disjoint_left.2 fun x hx hxP => hLP hx hxP,
    ⟨D, hD, hD', hD0, fun t z hz => hfix t z fun h => hz (interior_subset h)⟩, fun i u => ?_⟩
  have h := hcarry i 1 u
  simpa [hG, smoothTransition.zero_of_nonpos le_rfl, smoothTransition.one_of_one_le le_rfl,
    A.map_zero] using h

end Clear

section Transfer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace H N]
  {S : Type*} [TopologicalSpace S] [ChartedSpace E S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace E S']

/-- An isotopy of an immersed manifold with compact support inside an open set `V` of the ambient
space acts on every immersed manifold with the same points in `V`. -/
theorem AmbientIsotopy.exists_transfer {ι : S → N} {ι' : S' → N}
    (hι : ContMDiff 𝓘(ℝ, E) J ∞ ι) (hι' : ContMDiff 𝓘(ℝ, E) J ∞ ι') (he : IsEmbedding ι)
    (he' : IsEmbedding ι') (hd : ∀ z, Function.Injective (mfderiv 𝓘(ℝ, E) J ι z))
    (hd' : ∀ z, Function.Injective (mfderiv 𝓘(ℝ, E) J ι' z)) {V : Set N} (hV : IsOpen V)
    (hr : range ι ∩ V = range ι' ∩ V) {L : Set S} (hL : IsCompact L) (hLV : ι '' L ⊆ V)
    (A : AmbientIsotopy 𝓘(ℝ, E) Lᶜ) :
    ∃ L' : Set S', IsCompact L' ∧ L' = ι' ⁻¹' (ι '' L) ∧
      ∃ A' : AmbientIsotopy 𝓘(ℝ, E) L'ᶜ,
        ∀ t x x', ι' x' = ι x → ι' (A'.map t x') = ι (A.map t x) := by
  classical
  have hLK : IsCompact (ι '' L) := hL.image he.continuous
  have hLr : ι '' L ⊆ range ι' := fun q hq =>
    (hr.subset ⟨image_subset_range ι L hq, hLV hq⟩).1
  set L' := ι' ⁻¹' (ι '' L) with hL'
  have hL'c : IsCompact L' := he'.isInducing.isCompact_preimage' hLK hLr
  -- one family of maps
  have one : ∀ G : ℝ → S → S, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × S => G p.1 p.2) → (∀ t, ∀ z ∈ Lᶜ, G t z = z) → (∀ t, MapsTo (G t) L L) →
      ∃ g : ℝ → S' → S', ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun p : ℝ × S' => g p.1 p.2) ∧ (∀ t x x', ι' x' = ι x → ι' (g t x') = ι (G t x)) ∧
        ∀ t x', (¬∃ x, ι x = ι' x') → g t x' = x' := by
    intro G hG hfix hmaps
    have hex : ∀ t x', ∃ y', (∀ x, ι' x' = ι x → ι' y' = ι (G t x)) ∧
        ((¬∃ x, ι x = ι' x') → y' = x') := by
      intro t x'
      by_cases h : ∃ x, ι x = ι' x'
      · obtain ⟨x, hx⟩ := h
        obtain ⟨y', hy'⟩ : ι (G t x) ∈ range ι' := by
          by_cases hxL : x ∈ L
          · exact hLr (mem_image_of_mem ι (hmaps t hxL))
          · rw [hfix t x hxL]
            exact hx ▸ mem_range_self x'
        refine ⟨y', fun z hz => ?_, fun hn => absurd ⟨x, hx⟩ hn⟩
        obtain rfl : z = x := he.injective (hz.symm.trans hx.symm)
        exact hy'
      · exact ⟨x', fun x hx => absurd ⟨x, hx.symm⟩ h, fun _ => rfl⟩
    choose g hg hg' using hex
    refine ⟨g, fun p => ?_, fun t x x' h => hg t x' x h, hg'⟩
    obtain ⟨t₀, x₀'⟩ := p
    refine Manifold.contMDiffAt_of_immersion_comp hι' he'.isInducing (hd' _) ?_
    by_cases hV₀ : ι' x₀' ∈ V
    · obtain ⟨x₀, hx₀⟩ := (hr.symm.subset ⟨mem_range_self x₀', hV₀⟩).1
      have : Nonempty S := ⟨x₀⟩
      set j : S' → S := fun x' => Function.invFun ι (ι' x')
      have hW : ∀ᶠ x' in 𝓝 x₀', ι (j x') = ι' x' := by
        filter_upwards [(hV.preimage he'.continuous).mem_nhds hV₀] with x' hx'
        exact Function.invFun_eq (hr.symm.subset ⟨mem_range_self x', hx'⟩).1
      have hj : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j x₀' :=
        Manifold.contMDiffAt_of_immersion_comp hι he.isInducing (hd _)
          ((hι' x₀').congr_of_eventuallyEq hW)
      have hcomp : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) J ∞
          (fun p : ℝ × S' => ι (G p.1 (j p.2))) (t₀, x₀') :=
        (hι _).comp _ ((hG _).comp (t₀, x₀') (f := fun p : ℝ × S' => (p.1, j p.2))
          (contMDiffAt_fst.prodMk (hj.comp (t₀, x₀') contMDiffAt_snd)))
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto (t₀, x₀')).eventually hW] with p hp
      exact hg p.1 p.2 _ hp.symm
    · refine ((hι' _).comp (t₀, x₀') contMDiffAt_snd).congr_of_eventuallyEq ?_
      have hnot : ι' x₀' ∉ ι '' L := fun h => hV₀ (hLV h)
      filter_upwards [(continuous_snd.tendsto (t₀, x₀')).eventually
        ((hLK.isClosed.isOpen_compl.preimage he'.continuous).mem_nhds hnot)] with p hp
      show ι' (g p.1 p.2) = ι' p.2
      by_cases h : ∃ x, ι x = ι' p.2
      · obtain ⟨x, hx⟩ := h
        rw [hg p.1 p.2 x hx.symm, hfix p.1 x fun hxL => hp ⟨x, hxL, hx⟩, hx]
      · rw [hg' p.1 p.2 h]
  obtain ⟨g, hg, hgspec, hgoff⟩ := one (fun t => A.map t) A.contMDiff_map A.map_eq_self
    fun t z hz => by_contra fun h =>
      h ((((A.map t).injective (A.map_eq_self t _ h)).symm ▸ hz : A.map t z ∈ L))
  obtain ⟨k, hk, hkspec, hkoff⟩ := one (fun t => (A.map t).symm) A.contMDiff_symm
    (fun t z hz => (A.map t).toEquiv.symm_apply_eq.2 (A.map_eq_self t z hz).symm)
    fun t z hz => by_contra fun h =>
      h (by rwa [← ((A.map t).apply_symm_apply z).symm.trans (A.map_eq_self t _ h)])
  have hkg : ∀ t x', k t (g t x') = x' := fun t x' => by
    by_cases h : ∃ x, ι x = ι' x'
    · obtain ⟨x, hx⟩ := h
      apply he'.injective
      rw [hkspec t _ _ (hgspec t x x' hx.symm), (A.map t).symm_apply_apply, hx]
    · rw [hgoff t x' h, hkoff t x' h]
  have hgk : ∀ t x', g t (k t x') = x' := fun t x' => by
    by_cases h : ∃ x, ι x = ι' x'
    · obtain ⟨x, hx⟩ := h
      apply he'.injective
      rw [hgspec t _ _ (hkspec t x x' hx.symm), (A.map t).apply_symm_apply, hx]
    · rw [hkoff t x' h, hgoff t x' h]
  refine ⟨L', hL'c, rfl, {
    map := fun t => ⟨⟨g t, k t, hkg t, hgk t⟩,
      hg.comp (contMDiff_const.prodMk contMDiff_id),
      hk.comp (contMDiff_const.prodMk contMDiff_id)⟩
    contMDiff_map := hg
    contMDiff_symm := hk
    map_zero := fun x' => ?_
    map_eq_self := fun t x' hx' => ?_ }, hgspec⟩
  · show g 0 x' = x'
    by_cases h : ∃ x, ι x = ι' x'
    · obtain ⟨x, hx⟩ := h
      apply he'.injective
      rw [hgspec 0 x x' hx.symm, A.map_zero, hx]
    · exact hgoff 0 x' h
  · show g t x' = x'
    by_cases h : ∃ x, ι x = ι' x'
    · obtain ⟨x, hx⟩ := h
      apply he'.injective
      rw [hgspec t x x' hx.symm, A.map_eq_self t x fun hxL => hx' ⟨x, hxL, hx⟩, hx]
    · exact hgoff t x' h

end Transfer

end FloerAnalysis.Isotopy
