/-
The local form of differential operators that are given by iterated commutators.
-/
import Canon.FieldTheory.BV.Fields
import Canon.Lemmas.Analysis.DifferentialOperator.JetFunctional
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The local form of a differential operator on a manifold

An operator whose iterated commutators with `r + 1` functions vanish is local, and near each point
it is a combination with smooth coefficients of the partial derivatives of order at most `r` in
the coordinates of a chart.

## Main results

* `BVTheory.IsDiffOpOfOrder.apply_congr_nhds`: locality.
* `BVTheory.IsDiffOpOfOrder.exists_chart_form`: the formula in the charts of the manifold.
* `BVTheory.IsDiffOpOfOrder.exists_local_form`: the formula in a chart, for a smooth map from the
  whole coordinate space that inverts the chart.
-/

open scoped Manifold ContDiff Topology
open Set Filter EllipticTorus DifferentialOperator

noncomputable section

namespace BVTheory

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*}
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X]
  [ChartedSpace HX X] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {r : ℕ} {A : (X → V) → X → W}

omit [TopologicalSpace X] in
/-- At a common zero of the functions an iterated commutator is the operator on the product. -/
theorem iteratedCommutator_apply_of_eq_zero (fs : List (X → ℝ)) (x : X)
    (hx : ∀ f ∈ fs, f x = 0) (u : X → V) :
    iteratedCommutator fs A u x = A (fs.prod • u) x := by
  induction fs generalizing u with
  | nil => simp [iteratedCommutator]
  | cons f fs ih =>
    have h := ih (fun g hg => hx g (List.mem_cons_of_mem _ hg)) (f • u)
    show (iteratedCommutator fs A (f • u) - f • iteratedCommutator fs A u) x = _
    rw [Pi.sub_apply, h, Pi.smul_apply', hx f List.mem_cons_self, zero_smul, sub_zero,
      List.prod_cons, smul_smul, mul_comm fs.prod f]

/-- A product of smooth functions is smooth. -/
theorem contMDiff_list_prod {fs : List (X → ℝ)}
    (hf : ∀ f ∈ fs, ContMDiff IX 𝓘(ℝ, ℝ) ∞ f) : ContMDiff IX 𝓘(ℝ, ℝ) ∞ fs.prod := by
  induction fs with
  | nil => exact contMDiff_const
  | cons f fs ih =>
    rw [List.prod_cons]
    exact (hf f List.mem_cons_self).mul (ih fun g hg => hf g (List.mem_cons_of_mem _ hg))

/-- The inverse of a chart near a point extends to a smooth map on the whole coordinate space. -/
theorem exists_smooth_chart_symm [FiniteDimensional ℝ EX] [IsManifold IX ∞ X] [IX.Boundaryless]
    (x₀ : X) {d : ℕ} (L : EX ≃L[ℝ] (Fin d → ℝ)) :
    ∃ ρ : (Fin d → ℝ) → X, ContMDiff 𝓘(ℝ, Fin d → ℝ) IX ∞ ρ ∧
      ∀ᶠ z in 𝓝 (L (extChartAt IX x₀ x₀)), ρ z = (extChartAt IX x₀).symm (L.symm z) := by
  set e := extChartAt IX x₀
  set z₀ : Fin d → ℝ := L (e x₀) with hz₀
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1
    ((isOpen_extChartAt_target (I := IX) x₀).preimage L.symm.continuous) z₀ (by simp [z₀, e])
  obtain ⟨b, hb⟩ : ∃ b : ContDiffBump z₀, b.rOut = R / 2 :=
    ⟨⟨R / 4, R / 2, by positivity, by linarith⟩, rfl⟩
  -- a retraction of the coordinate space into the image of the chart
  let q : (Fin d → ℝ) → Fin d → ℝ := fun z => z₀ + b z • (z - z₀)
  have hq : ∀ z, L.symm (q z) ∈ e.target := fun z => hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg b.nonneg]
    rcases lt_or_ge ‖z - z₀‖ R with hz | hz
    · exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans_lt hz
    · rw [b.zero_of_le_dist (by rw [dist_eq_norm, hb]; linarith), zero_mul]
      exact hR
  have hqs : ContDiff ℝ ∞ q :=
    contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const))
  refine ⟨fun z => e.symm (L.symm (q z)), (contMDiffOn_extChartAt_symm x₀).comp_contMDiff
    (L.symm.contDiff.comp hqs).contMDiff hq, ?_⟩
  filter_upwards [b.eventuallyEq_one] with z hz
  simp [q, hz]

namespace IsDiffOpOfOrder

/-- An operator of order at most `r` kills at a point a product with `r + 1` functions that
vanish there. -/
theorem apply_prod_smul_eq_zero (h : IsDiffOpOfOrder IX r A) {fs : List (X → ℝ)}
    (hlen : fs.length = r + 1) (hf : ∀ f ∈ fs, ContMDiff IX 𝓘(ℝ, ℝ) ∞ f) {x : X}
    (hx : ∀ f ∈ fs, f x = 0) {u : X → V} (hu : ContMDiff IX 𝓘(ℝ, V) ∞ u) :
    A (fs.prod • u) x = 0 := by
  rw [← iteratedCommutator_apply_of_eq_zero (A := A) fs x hx u,
    h.iteratedCommutator_eq_zero fs hlen hf u hu]
  rfl

/-- The operator takes the zero map to the zero map. -/
theorem map_zero (h : IsDiffOpOfOrder IX r A) : A 0 = 0 := by
  simpa using h.map_smul 0 0 contMDiff_const

/-- The operator commutes with finite sums of smooth maps. -/
theorem map_sum (h : IsDiffOpOfOrder IX r A) {ι : Type*} (s : Finset ι) {f : ι → X → V}
    (hf : ∀ i ∈ s, ContMDiff IX 𝓘(ℝ, V) ∞ (f i)) :
    A (∑ i ∈ s, f i) = ∑ i ∈ s, A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.map_zero
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, ContMDiff IX 𝓘(ℝ, V) ∞ (f i) :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : ContMDiff IX 𝓘(ℝ, V) ∞ (∑ i ∈ s, f i) := by
      rw [show (∑ i ∈ s, f i) = fun x => ∑ i ∈ s, f i x from funext fun x => Finset.sum_apply ..]
      exact contMDiff_finsetSum hs
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      h.map_add _ _ (hf a (Finset.mem_insert_self a s)) hsum, ih hs]

variable [FiniteDimensional ℝ EX] [T2Space X] [IsManifold IX ∞ X]

/-- **Locality**: the value at a point depends only on the map near the point. -/
theorem apply_congr_nhds (h : IsDiffOpOfOrder IX r A) {u v : X → V}
    (hu : ContMDiff IX 𝓘(ℝ, V) ∞ u) (hv : ContMDiff IX 𝓘(ℝ, V) ∞ v) {x : X}
    (he : u =ᶠ[𝓝 x] v) : A u x = A v x := by
  obtain ⟨φ, -, hφ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := IX) x).mem_iff.1 he
  let f : X → ℝ := fun y => 1 - φ y
  have hf : ∀ g ∈ List.replicate (r + 1) f, ContMDiff IX 𝓘(ℝ, ℝ) ∞ g := fun g hg => by
    obtain rfl := List.eq_of_mem_replicate hg
    exact contMDiff_const.sub φ.contMDiff
  have hfx : ∀ g ∈ List.replicate (r + 1) f, g x = 0 := fun g hg => by
    obtain rfl := List.eq_of_mem_replicate hg
    simp [f]
  have hv' : ContMDiff IX 𝓘(ℝ, V) ∞ ((-1 : ℝ) • v) :=
    (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := (-1 : ℝ))).smul hv
  have hw : ContMDiff IX 𝓘(ℝ, V) ∞ (u + (-1 : ℝ) • v) := hu.add hv'
  have hprod : (List.replicate (r + 1) f).prod • (u + (-1 : ℝ) • v) = u + (-1 : ℝ) • v := by
    funext y
    rw [List.prod_replicate]
    by_cases hy : y ∈ tsupport φ
    · have e : u y = v y := hφ hy
      simp [e]
    · simp [f, image_eq_zero_of_notMem_tsupport hy]
  have h0 := h.apply_prod_smul_eq_zero (by simp) hf hfx hw
  rw [hprod, h.map_add _ _ hu hv', h.map_smul _ _ hv] at h0
  simpa [sub_eq_zero, ← sub_eq_add_neg] using h0

variable [IX.Boundaryless]

/-- **The operator in a chart**: near every point it is a combination of the partial derivatives of
order at most `r` in the coordinates `L ∘ extChartAt x₀`, with smooth coefficients.  The derivatives
are taken along a smooth map `ρ` from the whole coordinate space that inverts the chart. -/
theorem exists_chart_form [FiniteDimensional ℝ V] (h : IsDiffOpOfOrder IX r A) {x₀ : X} {d : ℕ}
    {L : EX ≃L[ℝ] (Fin d → ℝ)} {ρ : (Fin d → ℝ) → X} (hρ : ContMDiff 𝓘(ℝ, Fin d → ℝ) IX ∞ ρ)
    (hρe : ∀ᶠ z in 𝓝 (L (extChartAt IX x₀ x₀)), ρ z = (extChartAt IX x₀).symm (L.symm z)) :
    ∃ (a : (Fin d → ℕ) → (Fin d → ℝ) → V →L[ℝ] W) (O : Set X),
      IsOpen O ∧ x₀ ∈ O ∧ O ⊆ (chartAt HX x₀).source ∧
      (∀ α ∈ multiIndices (Fin d) r, ∀ x ∈ O, ContMDiffAt IX 𝓘(ℝ, V →L[ℝ] W) ∞
        (fun y => a α (L (extChartAt IX x₀ y))) x) ∧
      ∀ u : X → V, ContMDiff IX 𝓘(ℝ, V) ∞ u → ∀ x ∈ O,
        A u x = ∑ α ∈ multiIndices (Fin d) r, a α (L (extChartAt IX x₀ x))
          (multiPartial α (u ∘ ρ) (L (extChartAt IX x₀ x))) := by
  set e := extChartAt IX x₀
  let κ : X → Fin d → ℝ := fun x => L (e x)
  obtain ⟨Z, hZ, hZo, hz₀⟩ := eventually_nhds_iff.1 <| hρe.and <|
    ((isOpen_extChartAt_target (I := IX) x₀).preimage L.symm.continuous).eventually_mem
      (show L (e x₀) ∈ _ by simp [e])
  have hρκ : ∀ x ∈ e.source, κ x ∈ Z → ρ (κ x) = x := fun x hx hz => by
    rw [(hZ _ hz).1, L.symm_apply_apply, e.left_inv hx]
  have hκρ : ∀ z ∈ Z, κ (ρ z) = z := fun z hz => by
    rw [(hZ _ hz).1]
    simp [κ, e.right_inv (hZ _ hz).2]
  -- a bump function in the chart
  obtain ⟨χ⟩ : Nonempty (SmoothBumpFunction IX x₀) := inferInstance
  have hκs : ContMDiffOn IX 𝓘(ℝ, Fin d → ℝ) ∞ κ (chartAt HX x₀).source :=
    L.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt
  let lift : ((Fin d → ℝ) → V) → X → V := fun g x => χ x • g (κ x)
  have hlift : ∀ g, ContDiff ℝ ∞ g → ContMDiff IX 𝓘(ℝ, V) ∞ (lift g) := fun g hg =>
    χ.contMDiff_smul (hg.contMDiff.comp_contMDiffOn hκs)
  let O₁ : Set X := interior {x | χ x = 1} ∩ (chartAt HX x₀).source
  let O : Set X := O₁ ∩ κ ⁻¹' Z
  have hO₁ : IsOpen O₁ := isOpen_interior.inter (chartAt HX x₀).open_source
  have hO : IsOpen O :=
    (hκs.continuousOn.mono inter_subset_right).isOpen_inter_preimage hO₁ hZo
  have hx₀ : x₀ ∈ O := ⟨⟨mem_interior_iff_mem_nhds.2 χ.eventuallyEq_one,
    mem_chart_source HX x₀⟩, hz₀⟩
  have hOρ : ∀ x ∈ O, ρ (κ x) = x := fun x hx =>
    hρκ x (by rw [extChartAt_source]; exact hx.1.2) hx.2
  let U : Set (Fin d → ℝ) := Z ∩ ρ ⁻¹' O
  have hU : IsOpen U := hZo.inter (hO.preimage hρ.continuous)
  have hOU : ∀ x ∈ O, κ x ∈ U := fun x hx =>
    ⟨hx.2, show ρ (κ x) ∈ O by rwa [hOρ x hx]⟩
  have hnear : ∀ x ∈ O, ∀ᶠ y in 𝓝 x, χ y = 1 ∧ ρ (κ y) = y := fun x hx =>
    (hO.eventually_mem hx).mono fun y hy => ⟨interior_subset (s := {w | χ w = 1}) hy.1.1, hOρ y hy⟩
  -- the operator at a point as a functional of jets in the coordinates
  have hjet : ∀ z ∈ U, IsJetFunctional ℝ r z fun g : (Fin d → ℝ) → V => A (lift g) (ρ z) := by
    intro z hz
    refine ⟨fun f g hf hg => ?_, fun c g hg => ?_, fun γ hγ g hg => ?_⟩
    · have e : lift (fun y => f y + g y) = lift f + lift g :=
        funext fun x => smul_add _ _ _
      rw [e, h.map_add _ _ (hlift f hf) (hlift g hg)]; rfl
    · have e : lift (fun y => c • g y) = c • lift g := funext fun x => smul_comm _ _ _
      rw [e, h.map_smul _ _ (hlift g hg)]; rfl
    · let F : Fin d → X → ℝ := fun i x => χ x • (κ x i - z i)
      have hF : ∀ i, ContMDiff IX 𝓘(ℝ, ℝ) ∞ (F i) := fun i => χ.contMDiff_smul
        (((contDiff_apply ℝ ℝ i).sub contDiff_const).contMDiff.comp_contMDiffOn hκs)
      have hlen : ((indexList γ).map F).length = r + 1 := by
        rw [List.length_map, length_indexList]; exact hγ
      have hmem : ∀ f ∈ (indexList γ).map F, ContMDiff IX 𝓘(ℝ, ℝ) ∞ f ∧ f (ρ z) = 0 := by
        intro f hf
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hf
        exact ⟨hF i, by simp [F, hκρ z hz.1]⟩
      rw [← h.apply_prod_smul_eq_zero hlen (fun f hf => (hmem f hf).1) (fun f hf => (hmem f hf).2)
        (hlift g hg)]
      refine h.apply_congr_nhds (hlift _ ((contDiff_coordMonomial_sub γ z).smul hg))
        ((contMDiff_list_prod fun f hf => (hmem f hf).1).smul (hlift g hg))
        ((hnear _ hz.2).mono fun y hy => ?_)
      have hp : ((indexList γ).map F).prod y = coordMonomial γ (κ y - z) := by
        rw [Pi.list_prod_apply, List.map_map, coordMonomial, ← prod_map_indexList]
        simp [Function.comp_def, F, hy.1, Pi.sub_def]
      simp [lift, hy.1, hp]
  have hsm : ∀ γ ∈ multiIndices (Fin d) r, ∀ v : V,
      ContDiffOn ℝ ∞ (fun z => A (lift fun y => coordMonomial γ y • v) (ρ z)) U := fun γ _ v => by
    have hm : ContDiff ℝ ∞ fun y : Fin d → ℝ => coordMonomial γ y • v := by
      simpa using IsJetFunctional.contDiff_monomial_smul_const γ 0 v
    exact (contMDiff_iff_contDiff.1
      ((h.contMDiff_apply _ (hlift _ hm)).comp hρ)).contDiffOn
  obtain ⟨a, ha, hform⟩ := exists_smooth_coefficients hjet hsm
  refine ⟨a, O, hO, hx₀, fun x hx => hx.1.2, fun α hα x hx => ?_, fun u hu x hx => ?_⟩
  · exact ((ha α hα).contDiffAt (hU.mem_nhds (hOU x hx))).contMDiffAt.comp x
      ((hκs.mono fun y hy => hy.1.2).contMDiffAt (hO.mem_nhds hx))
  · have hg : ContDiff ℝ ∞ (u ∘ ρ) := contMDiff_iff_contDiff.1 (hu.comp hρ)
    rw [← hform (κ x) (hOU x hx) (u ∘ ρ) hg]
    show A u x = A (lift (u ∘ ρ)) (ρ (κ x))
    rw [hOρ x hx]
    exact h.apply_congr_nhds hu (hlift _ hg) ((hnear x hx).mono fun y hy => by
      simp [lift, hy.1, hy.2])

/-- Near every point there are coordinates `κ` and a smooth map `ρ` from the whole coordinate
space that inverts them, in which the operator is a combination of partial derivatives of order
at most `r` with smooth coefficients. -/
theorem exists_local_form [FiniteDimensional ℝ V] (h : IsDiffOpOfOrder IX r A) (x₀ : X) :
    ∃ (d : ℕ) (κ : X → Fin d → ℝ) (ρ : (Fin d → ℝ) → X)
      (a : (Fin d → ℕ) → (Fin d → ℝ) → V →L[ℝ] W) (O : Set X),
      IsOpen O ∧ x₀ ∈ O ∧ ContMDiff 𝓘(ℝ, Fin d → ℝ) IX ∞ ρ ∧
      ContMDiffOn IX 𝓘(ℝ, Fin d → ℝ) ∞ κ O ∧
      (∀ α ∈ multiIndices (Fin d) r, ∀ x ∈ O, ContMDiffAt IX 𝓘(ℝ, V →L[ℝ] W) ∞
        (fun y => a α (κ y)) x) ∧
      ∀ u : X → V, ContMDiff IX 𝓘(ℝ, V) ∞ u → ∀ x ∈ O,
        A u x = ∑ α ∈ multiIndices (Fin d) r, a α (κ x) (multiPartial α (u ∘ ρ) (κ x)) := by
  let L : EX ≃L[ℝ] (Fin (Module.finrank ℝ EX) → ℝ) := (Module.finBasis ℝ EX).equivFunL
  obtain ⟨ρ, hρ, hρe⟩ := exists_smooth_chart_symm (IX := IX) x₀ L
  obtain ⟨a, O, hO, hx₀, hOs, ha, hform⟩ := h.exists_chart_form hρ hρe
  exact ⟨_, fun x => L (extChartAt IX x₀ x), ρ, a, O, hO, hx₀, hρ,
    (L.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt).mono hOs, ha, hform⟩

end IsDiffOpOfOrder

end BVTheory
