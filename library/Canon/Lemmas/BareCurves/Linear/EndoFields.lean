/-
Fields of endomorphisms of tangent spaces and changes of almost complex structures.
-/
import Canon.Lemmas.BareCurves.Linear.Variation
import Canon.Lemmas.BareCurves.NearbyTimes
import Canon.Lemmas.BareCurves.Path.Cayley
import Canon.Lemmas.StatementNotions.OpenModuli.EndomorphismFields
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Changes of almost complex structures

A small field `K` of endomorphisms that is antilinear for an almost complex structure `J` changes
`J` to another almost complex structure near `J`, and the derivatives of the two at the zeros of `K`
differ by that of `K`.

## Main results

* `BareCurves.exists_forall_apply_le_mul`: structures that are tamed by one form.
* `BareCurves.IsSmoothEndoAt.hasFDerivAt_smul`: the derivative of a product.
* `BareCurves.isAlmostComplexStructure_changedStructure`: the changed structure.
-/

open Bundle Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The form of a tame structure on multiples. -/
theorem apply_two_smul_smul (f : E [⋀^Fin 2]→L[ℝ] ℝ) (A : E →L[ℝ] E) (t : ℝ) (v : E) :
    f ![t • v, A (t • v)] = t ^ 2 * f ![v, A v] := by
  rw [smul_apply_two, map_smul, apply_two_swap, smul_apply_two, apply_two_swap f (A v) v]
  ring

/-- The triangle inequality for this form. -/
theorem apply_two_add_le {f : E [⋀^Fin 2]→L[ℝ] ℝ} {A : E →L[ℝ] E} (h : ∀ v, 0 ≤ f ![v, A v])
    {v w : E} {s t Q : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hQ : 0 ≤ Q) (hv : f ![v, A v] ≤ s ^ 2 * Q)
    (hw : f ![w, A w] ≤ t ^ 2 * Q) : f ![v + w, A (v + w)] ≤ (s + t) ^ 2 * Q := by
  set B := f ![v, A w] + f ![w, A v]
  have h1 (x : ℝ) :
      f ![x • v + w, A (x • v + w)] = f ![v, A v] * (x * x) + B * x + f ![w, A w] := by
    rw [map_add, apply_two_add, add_apply_two, add_apply_two, apply_two_smul_smul, map_smul,
      apply_two_swap f w (x • A v), smul_apply_two, smul_apply_two, apply_two_swap f (A v) w]
    ring
  have h2 := discrim_le_zero fun x => (h1 x) ▸ h _
  have h3 : B ^ 2 ≤ (2 * (s * t * Q)) ^ 2 := by
    have := mul_le_mul hv hw (h w) (by positivity)
    rw [discrim] at h2
    linarith
  have h4 := h1 1
  rw [one_smul] at h4
  linarith [abs_le_of_sq_le_sq' h3 (by positivity)]

/-- **The change of the complex structure `A` by the antilinear map `K`.** -/
def changedStructure (A K : E →L[ℝ] E) : E →L[ℝ] E :=
  (A + (1 / 2 : ℝ) • K) * Ring.inverse (1 + (1 / 2 : ℝ) • (A * K))

/-- The changed structure on the sum of a vector and a small one. -/
theorem changedStructure_apply {A K : E →L[ℝ] E} (h : IsUnit (1 + (1 / 2 : ℝ) • (A * K))) (w : E) :
    changedStructure A K (w + (1 / 2 : ℝ) • A (K w)) = A w + (1 / 2 : ℝ) • K w :=
  congrArg (A + (1 / 2 : ℝ) • K) (congrArg (· w) (Ring.inverse_mul_cancel _ h))

/-- Without a change the structure stays. -/
theorem changedStructure_zero (A : E →L[ℝ] E) : changedStructure A 0 = A := by
  simp [changedStructure]

/-- Changed structures of conjugate ones. -/
theorem changedStructure_conj (T : E ≃L[ℝ] E) (A K : E →L[ℝ] E) :
    changedStructure ((T : E →L[ℝ] E) ∘L A ∘L (T.symm : E →L[ℝ] E))
      ((T : E →L[ℝ] E) ∘L K ∘L (T.symm : E →L[ℝ] E)) =
    (T : E →L[ℝ] E) ∘L changedStructure A K ∘L (T.symm : E →L[ℝ] E) := by
  show changedStructure (T.conjContinuousAlgEquiv A) (T.conjContinuousAlgEquiv K) =
    T.conjContinuousAlgEquiv (changedStructure A K)
  simp only [changedStructure, map_mul, map_smul, map_one, map_ringInverse, map_add]

/-- The changed structure depends smoothly on the structure and the change. -/
theorem contDiffAt_changedStructure [CompleteSpace E] {A K : E →L[ℝ] E}
    (h : IsUnit (1 + (1 / 2 : ℝ) • (A * K))) (T : E ≃L[ℝ] E) :
    ContDiffAt ℝ ∞ (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => changedStructure p.1 p.2)
      ((T : E →L[ℝ] E) ∘L A ∘L (T.symm : E →L[ℝ] E),
        (T : E →L[ℝ] E) ∘L K ∘L (T.symm : E →L[ℝ] E)) := by
  obtain ⟨u, hu⟩ := h.map T.conjContinuousAlgEquiv
  simp only [map_add, map_one, map_smul, map_mul] at hu
  have h1 : ContDiffAt ℝ ∞ Ring.inverse (1 + (1 / 2 : ℝ) • (T.conjContinuousAlgEquiv A *
      T.conjContinuousAlgEquiv K)) := hu ▸ contDiffAt_ringInverse ℝ u
  exact ContDiffAt.mul (by fun_prop) (ContDiffAt.comp (T.conjContinuousAlgEquiv A,
    T.conjContinuousAlgEquiv K) (f := fun p : (E →L[ℝ] E) × (E →L[ℝ] E) =>
      1 + (1 / 2 : ℝ) • (p.1 * p.2)) h1 (by fun_prop))

/-- **The changed structure** is a complex structure near the old one. -/
theorem changedStructure_spec [FiniteDimensional ℝ E] {f : E [⋀^Fin 2]→L[ℝ] ℝ} {A K : E →L[ℝ] E}
    (hA : ∀ v, A (A v) = -v) (hf : ∀ v, v ≠ 0 → 0 < f ![v, A v]) (hK : ∀ v, K (A v) = -A (K v))
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : ∀ v, f ![K v, A (K v)] ≤ δ ^ 2 * f ![v, A v]) :
    IsUnit (1 + (1 / 2 : ℝ) • (A * K)) ∧
      (∀ v, changedStructure A K (changedStructure A K v) = -v) ∧
      ∀ v, f ![(changedStructure A K - A) v, A ((changedStructure A K - A) v)] ≤
        (2 * δ) ^ 2 * f ![v, A v] := by
  have := FiniteDimensional.complete ℝ E
  have h0 (v : E) : 0 ≤ f ![v, A v] := by
    rcases eq_or_ne v 0 with rfl | hv
    · exact (f.map_coord_zero (m := ![0, A 0]) 0 rfl).ge
    · exact (hf v hv).le
  have hAA (v : E) : f ![A v, A (A v)] = f ![v, A v] := by
    rw [hA, apply_two_neg, ← apply_two_swap]
  have h1 (w : E) :
      f ![(1 / 2 : ℝ) • A (K w), A ((1 / 2 : ℝ) • A (K w))] ≤ 1 / 4 * f ![w, A w] := by
    rw [apply_two_smul_smul, hAA]
    nlinarith [h w, h0 w, pow_le_one₀ (n := 2) hδ hδ1]
  have hu : IsUnit (1 + (1 / 2 : ℝ) • (A * K)) := by
    have hi : Function.Injective ((1 + (1 / 2 : ℝ) • (A * K) : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => by_contra fun hw0 => ?_
      have h2 : w = -((1 / 2 : ℝ) • A (K w)) := eq_neg_of_add_eq_zero_left hw
      have h3 := h1 w
      rw [← apply_two_neg_neg, ← h2] at h3
      linarith [hf w hw0]
    exact ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hi, LinearMap.surjective_of_injective hi⟩
  have hw (v : E) : ∃ w, w + (1 / 2 : ℝ) • A (K w) = v :=
    (ContinuousLinearMap.isUnit_iff_bijective.1 hu).2 v
  refine ⟨hu, fun v => ?_, fun v => ?_⟩
  · obtain ⟨w, rfl⟩ := hw v
    have h2 := changedStructure_apply hu (A w)
    rw [hK, map_neg, hA, neg_neg] at h2
    rw [changedStructure_apply hu, h2, hA]
    module
  · obtain ⟨w, rfl⟩ := hw v
    have h2 : (changedStructure A K - A) (w + (1 / 2 : ℝ) • A (K w)) = K w := by
      rw [sub_apply, changedStructure_apply hu, map_add, map_smul, hA]
      module
    have h3 := apply_two_sub_le h0 (w + (1 / 2 : ℝ) • A (K w)) ((1 / 2 : ℝ) • A (K w))
    rw [add_sub_cancel_right] at h3
    rw [h2]
    nlinarith [h w, h1 w, sq_nonneg δ]

end Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {J K L : EndoField E X}
  {f : X → ℝ} {x : X}

/-- The field `K` of endomorphisms of tangent spaces is smooth at `x`. -/
def IsSmoothEndoAt (K : EndoField E X) (x : X) : Prop :=
  ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun x => TotalSpace.mk'
    (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) x (K x)) x

/-- The field zero is smooth. -/
theorem isSmoothEndoAt_zero : IsSmoothEndoAt (fun _ => 0 : EndoField E X) x :=
  contMDiffAt_zeroSection ℝ _

/-- Products of smooth functions and smooth fields are smooth. -/
theorem IsSmoothEndoAt.smul (hK : IsSmoothEndoAt K x) (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f x) :
    IsSmoothEndoAt (fun x => f x • K x) x :=
  ContMDiffAt.smul_section hf hK

/-- Sums of smooth fields are smooth. -/
theorem IsSmoothEndoAt.add (hK : IsSmoothEndoAt K x) (hL : IsSmoothEndoAt L x) :
    IsSmoothEndoAt (fun x => K x + L x) x :=
  ContMDiffAt.add_section hK hL

/-- The antilinear part of a field of endomorphisms. -/
def antilinearPart (J K : EndoField E X) : EndoField E X := fun x =>
  (1 / 2 : ℝ) • (K x + (J x).comp ((K x).comp (J x)))

/-- The antilinear part is antilinear. -/
theorem antilinearPart_apply (hJ : IsAlmostComplexStructure J) (v : TangentSpace 𝓘(ℝ, E) x) :
    antilinearPart J K x (J x v) = -J x (antilinearPart J K x v) := by
  have h (v : TangentSpace 𝓘(ℝ, E) x) : J x (J x v) = -v := congrArg (· v) (hJ.comp_self x)
  simp only [antilinearPart, smul_apply, add_apply, ContinuousLinearMap.comp_apply, map_smul,
    map_add, h, map_neg]
  module

/-- Antilinear parts of smooth fields are smooth. -/
theorem IsSmoothEndoAt.antilinearPart (hK : IsSmoothEndoAt K x) (hJ : IsSmoothEndoAt J x) :
    IsSmoothEndoAt (antilinearPart J K) x := by
  refine StatementNotions.OpenModuli.contMDiffAt_of_conj
    (Φ := fun A B => (1 / 2 : ℝ) • (B + A ∘L B ∘L A)) (fun T a b => ?_) (fun T => by fun_prop) hJ hK
  ext v
  simp

/-- A smooth field of endomorphisms is small near its zeros. -/
theorem IsSmoothEndoAt.eventually_apply_le [FiniteDimensional ℝ E] {σ : SymplecticForm 𝓘(ℝ, E) X}
    (hK : IsSmoothEndoAt K x) (h0 : K x = 0) (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 x, ∀ v, σ.toFun y ![K y v, J y (K y v)] ≤ δ ^ 2 * σ.toFun y ![v, J y v] := by
  classical
  -- every neighbourhood of the first of the two structures contains the second
  let J' : Prop → EndoField E X := fun p y => if p then J y + K y else J y
  have hF : J' False = J := funext fun y => if_neg not_false
  have h2 := eventually_isWithin_of_continuousAt (σ := σ) (J := J') (t₀ := False) (x₀ := x) (by
    rw [ContinuousAt, nhds_prod_eq, nhds_false]
    intro W hW
    rw [hF] at hW
    have h3 := (IsSmoothEndoAt.add (hJ.contMDiff x) hK : ContMDiffAt _ _ _ _ _
      ).continuousAt.preimage_mem_nhds (t := W) (by beta_reduce; rwa [h0, add_zero])
    refine mem_map.2 (mem_prod_iff.2 ⟨univ, univ_mem, _, inter_mem h3
      ((hJ.contMDiff x).continuousAt.preimage_mem_nhds hW), ?_⟩)
    rintro ⟨p, y⟩ ⟨-, hy, hy'⟩
    by_cases hp : p
    · have h4 : J' p y = J y + K y := if_pos hp
      rw [mem_preimage, h4]
      exact hy
    · have h4 : J' p y = J y := if_neg hp
      rw [mem_preimage, h4]
      exact hy') (hF ▸ hσ) hδ
  rw [nhds_prod_eq, nhds_false] at h2
  have h3 : Tendsto (fun y => (True, y)) (𝓝 x) (⊤ ×ˢ 𝓝 x) := tendsto_top.prodMk tendsto_id
  filter_upwards [h3.eventually h2] with y hy v
  have h4 := hy v
  rw [hF, show J' True y = J y + K y from if_pos trivial, add_sub_cancel_left] at h4
  exact h4

/-- The affine family of two smooth fields of endomorphisms. -/
theorem IsSmoothEndoAt.contMDiffAt_add_smul (hK : IsSmoothEndoAt K x) (hL : IsSmoothEndoAt L x)
    (t : ℝ) : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : ℝ × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (K q.2 + q.1 • L q.2)) (t, x) := by
  have h {F : EndoField E X} (hF : IsSmoothEndoAt F x) := ((contMDiffAt_hom_bundle _).1
    (ContMDiffAt.comp (f := (Prod.snd : ℝ × X → X)) (g := fun x => TotalSpace.mk' (E := fun x : X =>
      TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) x (F x)) (t, x) hF
      (contMDiffAt_snd (I := 𝓘(ℝ, ℝ))))).2
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_snd, ((h hK).add
    (contMDiffAt_fst.smul (h hL))).congr_of_eventuallyEq (.of_forall fun q => ?_)⟩
  ext v
  simp [ContinuousLinearMap.inCoordinates]

/-- On compact sets two structures that are tamed by one form give similar norms. -/
theorem exists_forall_apply_le_mul [FiniteDimensional ℝ E] {σ : SymplecticForm 𝓘(ℝ, E) X}
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    (hL : ∀ x, IsSmoothEndoAt L x) {C : Set X} (hC : IsCompact C) :
    ∃ B, 0 ≤ B ∧ ∀ x ∈ C, ∀ v, σ.toFun x ![v, L x v] ≤ B * σ.toFun x ![v, J x v] := by
  obtain ⟨M, hM, hMC⟩ := exists_forall_abs_le (V := ℝ) (w := fun _ => 0) σ hJ hσ contMDiff_const hC
  let J' (t : ℝ) : EndoField E X := fun x => J x + t • L x
  have h0 : J' 0 = J := funext fun x => by simp [J']
  have h1 := hC.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun t x => IsWithin σ (J' 0) 1 x (J' t x) (J' 0 x)) fun x _ =>
    eventually_isWithin_of_continuousAt (J := J') (σ := σ)
      (IsSmoothEndoAt.contMDiffAt_add_smul (hJ.contMDiff x) (hL x) 0).continuousAt (h0 ▸ hσ)
      zero_lt_one
  obtain ⟨t, ht, ht0⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have ht0 : 0 < t := ht0
  refine ⟨M / t, by positivity, fun x hx v => ?_⟩
  have h2 := ht x hx v
  rw [h0, show J' t x = J x + t • L x from rfl, add_sub_cancel_left, smul_apply] at h2
  have h3 := (apply_two_smul_smul (E := E) (σ.toFun x) (J x) t (L x v)).ge.trans h2
  have h4 : √(σ.toFun x ![L x v, J x (L x v)]) ≤ √(σ.toFun x ![v, J x v]) / t := by
    rw [le_div_iff₀ ht0, ← Real.sqrt_sq ht0.le, ← Real.sqrt_mul' _ (sq_nonneg t)]
    exact Real.sqrt_le_sqrt ((mul_comm _ _).trans_le (h3.trans_eq (by rw [one_pow, one_mul])))
  calc _ ≤ M * √(σ.toFun x ![v, J x v]) * √(σ.toFun x ![L x v, J x (L x v)]) :=
        (le_abs_self _).trans ((hMC x hx).1 _ _)
    _ ≤ M * √(σ.toFun x ![v, J x v]) * (√(σ.toFun x ![v, J x v]) / t) := by gcongr
    _ = M / t * (√(σ.toFun x ![v, J x v]) * √(σ.toFun x ![v, J x v])) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (apply_nonneg_of_isTamed σ hσ x v)]

/-- Smooth fields of endomorphisms are smooth in charts. -/
theorem IsSmoothEndoAt.hasFDerivAt (hK : IsSmoothEndoAt K x) :
    HasFDerivAt (structureInChart K x)
      (fderiv ℝ (structureInChart K x) (extChartAt 𝓘(ℝ, E) x x)) (extChartAt 𝓘(ℝ, E) x x) := by
  have h : ContDiffAt ℝ ∞ (structureInChart K x) (extChartAt 𝓘(ℝ, E) x x) :=
    (contDiffAt_structureInChart_family (P := ℝ) (J' := fun _ => K) (e₁ := 0)
      (ContMDiffAt.comp (g := fun x => TotalSpace.mk' (E := fun x : X =>
        TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) x (K x)) (0, x) hK
        contMDiffAt_snd)).comp (extChartAt 𝓘(ℝ, E) x x) (contDiffAt_const.prodMk contDiffAt_id)
  exact (h.differentiableAt (by simp)).hasFDerivAt

/-- The derivative of the product of a function and a field of endomorphisms. -/
theorem IsSmoothEndoAt.hasFDerivAt_smul (hK : IsSmoothEndoAt K x) {f' : E →L[ℝ] ℝ}
    (hf : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x f') :
    HasFDerivAt (structureInChart (fun x => f x • K x) x) (f x • fderiv ℝ (structureInChart K x)
      (extChartAt 𝓘(ℝ, E) x x) + f'.smulRight (structureAt K x)) (extChartAt 𝓘(ℝ, E) x x) := by
  have h1 : HasFDerivAt (fun z => f ((extChartAt 𝓘(ℝ, E) x).symm z)) f' (extChartAt 𝓘(ℝ, E) x x) :=
    HasFDerivWithinAt.hasFDerivAt (s := range 𝓘(ℝ, E)) hf.2 (by simp)
  have h2 := h1.smul hK.hasFDerivAt
  rw [structureInChart_self, extChartAt_to_inv] at h2
  exact h2.congr_of_eventuallyEq (.of_forall fun z => ContinuousLinearMap.ext fun v =>
    map_smul (tangentCoordChange 𝓘(ℝ, E) _ x _) (f _) _)

/-- Fields that agree near a point have the same derivatives there. -/
theorem fderiv_structureInChart_congr (h : ∀ᶠ y in 𝓝 x, K y = L y) :
    fderiv ℝ (structureInChart K x) (extChartAt 𝓘(ℝ, E) x x) =
      fderiv ℝ (structureInChart L x) (extChartAt 𝓘(ℝ, E) x x) := by
  refine EventuallyEq.fderiv_eq ?_
  have h1 := continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) x
  rw [ContinuousAt, extChartAt_to_inv] at h1
  filter_upwards [h1.eventually h] with z hz
  exact congrArg (fun M : E →L[ℝ] E => (tangentCoordChange 𝓘(ℝ, E) _ x _).comp (M.comp _)) hz

/-- The derivative of the field zero. -/
theorem fderiv_structureInChart_zero (e v : E) : fderiv ℝ (structureInChart (fun _ : X =>
    (0 : E →L[ℝ] E)) x) (extChartAt 𝓘(ℝ, E) x x) e v = 0 := by
  have h : structureInChart (fun _ : X => (0 : E →L[ℝ] E)) x = fun _ => 0 :=
    funext fun z => ContinuousLinearMap.ext fun v => map_zero (tangentCoordChange 𝓘(ℝ, E) _ _ _)
  simp [h]

/-- The derivative of a sum of fields of endomorphisms. -/
theorem IsSmoothEndoAt.fderiv_add (hK : IsSmoothEndoAt K x) (hL : IsSmoothEndoAt L x) :
    fderiv ℝ (structureInChart (fun x => K x + L x) x) (extChartAt 𝓘(ℝ, E) x x) =
      fderiv ℝ (structureInChart K x) (extChartAt 𝓘(ℝ, E) x x) +
        fderiv ℝ (structureInChart L x) (extChartAt 𝓘(ℝ, E) x x) := by
  refine ((hK.hasFDerivAt.add hL.hasFDerivAt).congr_of_eventuallyEq
    (.of_forall fun z => ContinuousLinearMap.ext fun v => ?_)).fderiv
  exact map_add (tangentCoordChange 𝓘(ℝ, E) _ x _) _ _

/-- The derivative of the product of a function and a field of endomorphisms at a zero of the
field. -/
theorem IsSmoothEndoAt.fderiv_smul (hK : IsSmoothEndoAt K x) (h0 : K x = 0)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) (e v : E) :
    fderiv ℝ (structureInChart (fun x => f x • K x) x) (extChartAt 𝓘(ℝ, E) x x) e v =
      f x • fderiv ℝ (structureInChart K x) (extChartAt 𝓘(ℝ, E) x x) e v := by
  rw [(hK.hasFDerivAt_smul hf.hasMFDerivAt).fderiv]
  have h1 (c : E →L[ℝ] ℝ) (B : E →L[ℝ] E) (hB : B = 0) : c.smulRight B e v = 0 := by simp [hB]
  exact (congrArg (f x • fderiv ℝ (structureInChart K x) _ e v + ·) (h1 _ _ h0)).trans (add_zero _)

/-- The derivative of a combination of fields of endomorphisms at a zero of the coefficients. -/
theorem hasFDerivAt_structureInChart_sum {ι : Type*} [Fintype ι] {f : ι → X → ℝ}
    {K : ι → EndoField E X} {f' : ι → E →L[ℝ] ℝ} (hK : ∀ j, IsSmoothEndoAt (K j) x)
    (hf : ∀ j, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (f j) x (f' j)) (h0 : ∀ j, f j x = 0) :
    HasFDerivAt (structureInChart (fun x => ∑ j, f j x • K j x) x)
      (∑ j, (f' j).smulRight (structureAt (K j) x)) (extChartAt 𝓘(ℝ, E) x x) := by
  have h1 := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (hK j).hasFDerivAt_smul (hf j)
  have h2 (L N : E →L[ℝ] E) (M : ι → E →L[ℝ] E) :
      L.comp ((∑ j, M j).comp N) = ∑ j, L.comp ((M j).comp N) := by
    simp only [ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum]
  refine (h1.congr_fderiv (Finset.sum_congr rfl fun j _ => ContinuousLinearMap.ext fun v => ?_)
    ).congr_of_eventuallyEq (.of_forall fun z => h2 _ _ fun j =>
      f j ((extChartAt 𝓘(ℝ, E) x).symm z) • K j ((extChartAt 𝓘(ℝ, E) x).symm z))
  rw [h0]
  exact (congrArg (· + _) (zero_smul ℝ (fderiv ℝ (structureInChart (K j) x) _ v))).trans
    (zero_add _)

/-- The change of a field of structures in a chart. -/
private theorem structureInChart_changedStructure
    (h : ∀ x, IsUnit (1 + (1 / 2 : ℝ) • (J x * K x))) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x).target) (w : E) :
    structureInChart (fun x => changedStructure (E := E) (J x) (K x)) x z
      (w + (1 / 2 : ℝ) • structureInChart J x z (structureInChart K x z w)) =
        structureInChart J x z w + (1 / 2 : ℝ) • structureInChart K x z w := by
  have h1 := (extChartAt 𝓘(ℝ, E) x).map_target hz
  have h2 := mem_extChartAt_source (I := 𝓘(ℝ, E)) ((extChartAt 𝓘(ℝ, E) x).symm z)
  have h3 (v : E) : tangentCoordChange 𝓘(ℝ, E) x ((extChartAt 𝓘(ℝ, E) x).symm z)
      ((extChartAt 𝓘(ℝ, E) x).symm z) (tangentCoordChange 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x).symm z) x
        ((extChartAt 𝓘(ℝ, E) x).symm z) v) = v :=
    (tangentCoordChange_comp ⟨⟨h2, h1⟩, h2⟩).trans (tangentCoordChange_self h2)
  simp only [structureInChart, ContinuousLinearMap.comp_apply]
  rw [map_add, map_smul, h3, h3, ← map_smul (tangentCoordChange 𝓘(ℝ, E) _ x _), ← map_add]
  exact congrArg _ (changedStructure_apply (E := E) (h _) _)

/-- **Changing an almost complex structure** by a small antilinear field. -/
theorem isAlmostComplexStructure_changedStructure [FiniteDimensional ℝ E]
    {σ : SymplecticForm 𝓘(ℝ, E) X} (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    (hK : ∀ x, IsSmoothEndoAt K x) (hKJ : ∀ x v, K x (J x v) = -J x (K x v)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1)
    (h : ∀ x v, σ.toFun x ![K x v, J x (K x v)] ≤ δ ^ 2 * σ.toFun x ![v, J x v]) :
    let J' : EndoField E X := fun x => changedStructure (E := E) (J x) (K x)
    IsAlmostComplexStructure J' ∧ (∀ x, IsWithin σ J (2 * δ) x (J' x) (J x)) ∧
      ∀ x, K x = 0 → ∀ e w, fderiv ℝ (structureInChart J' x) (extChartAt 𝓘(ℝ, E) x x) e w =
        fderiv ℝ (structureInChart J x) (extChartAt 𝓘(ℝ, E) x x) e w +
          fderiv ℝ (structureInChart K x) (extChartAt 𝓘(ℝ, E) x x) e w := by
  intro J'
  have := FiniteDimensional.complete ℝ E
  have hJJ (x : X) (v : TangentSpace 𝓘(ℝ, E) x) : J x (J x v) = -v :=
    congrArg (· v) (hJ.comp_self x)
  have key (x : X) := changedStructure_spec (E := E) (hJJ x) (hσ x) (hKJ x) hδ hδ1 (h x)
  have hJ' : IsAlmostComplexStructure J' := by
    refine ⟨fun x => ContinuousLinearMap.ext (key x).2.1, fun x => ?_⟩
    exact StatementNotions.OpenModuli.contMDiffAt_of_conj (Φ := changedStructure)
      changedStructure_conj (contDiffAt_changedStructure (E := E) (key x).1) (hJ.contMDiff x) (hK x)
  refine ⟨hJ', fun x => (key x).2.2, fun x hx e w => ?_⟩
  set y := extChartAt 𝓘(ℝ, E) x x
  have hd {F : EndoField E X} (hF : IsSmoothEndoAt F x) :
      HasFDerivAt (structureInChart F x) (fderiv ℝ (structureInChart F x) y) y := hF.hasFDerivAt
  have hk := (hd (hK x)).clm_apply (hasFDerivAt_const w y)
  have hj := (hd (hJ.contMDiff x)).clm_apply (hasFDerivAt_const w y)
  have hjk := (hd (hJ.contMDiff x)).clm_apply hk
  have h1 := (hd (hJ'.contMDiff x)).clm_apply
    ((hasFDerivAt_const w y).add (hjk.const_smul (1 / 2 : ℝ)))
  have h2 := h1.unique ((hj.add (hk.const_smul (1 / 2 : ℝ))).congr_of_eventuallyEq
    (eventually_of_mem (extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) x) fun z hz =>
      structureInChart_changedStructure (fun x => (key x).1) hz w))
  have hKy : structureInChart K x y = 0 := (structureInChart_self x).trans hx
  have hJy (v : E) : structureInChart J' x y (structureInChart J x y v) = -v := by
    rw [structureInChart_self, structureInChart_self]
    exact (congrArg (fun L : E →L[ℝ] E => changedStructure (E := E) (J x) L (J x v)) hx).trans
      ((congrArg (fun L : E →L[ℝ] E => L (J x v)) (changedStructure_zero (E := E) (J x))).trans
        (hJJ x v))
  have h3 := congrArg (fun L : E →L[ℝ] E => L e) h2
  simp only [hKy, hJy, add_apply, ContinuousLinearMap.comp_apply, smul_apply, zero_apply, map_zero,
    zero_add, map_smul, ContinuousLinearMap.flip_apply, Pi.add_apply, Pi.smul_apply, smul_zero,
    add_zero] at h3
  linear_combination (norm := module) h3

end BareCurves
