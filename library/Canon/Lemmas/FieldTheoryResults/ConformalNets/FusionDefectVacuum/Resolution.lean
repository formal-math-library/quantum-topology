/-
A fusion resolved into a standard space, and operators through their entries.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeResolution
import Canon.Lemmas.VonNeumann.AdjunctionExpectation

/-!
# Resolutions of a fusion into a standard space

When both factors of a Connes fusion over `N` are resolved into a copy of the standard space of
`N`, compatibly with the actions of `N`, so is the fusion, and the entries of `a ⊠ b` are products
of an entry of `a` and one of `b`. An operator is determined by its entries along a resolution,
and an operator commuting with the entries of one lifts to the resolved space.

## Main results

* `FieldTheoryResults.ConformalNets.exists_resolution_fusion`: the resolution with its product formula.
* `FieldTheoryResults.ConformalNets.IsResolution.exists_lift`, `IsResolution.exists_transfer`: operators
  and resolutions carried to the resolved spaces.
* `FieldTheoryResults.ConformalNets.IsResolution.tensor`: tensor products of resolutions.
-/

open Filter Topology VonNeumannAlgebra VonNeumannAlgebra.StandardForm
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

variable {κ E E₀ : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [CompleteSpace E₀]
  {T : κ → (E →L[ℂ] E₀)}

/-- A resolution expands a vector. -/
theorem IsResolution.hasSum_apply (hT : IsResolution T) (v : E) :
    HasSum (fun q => (T q).adjoint (T q v)) v :=
  (hT.tendsto v).congr fun s => by
    rw [sum_apply]
    rfl

/-- **Operators are determined by their entries** along a resolution. -/
theorem IsResolution.ext_entries (hT : IsResolution T) {A B : E →L[ℂ] E}
    (h : ∀ p q, T p ∘L A ∘L (T q).adjoint = T p ∘L B ∘L (T q).adjoint) : A = B :=
  hT.hom_ext fun q => ContinuousLinearMap.ext fun w => hT.ext fun p => DFunLike.congr_fun (h p q) w

/-- **An operator commuting with the entries of a resolution lifts to the resolved space.** -/
theorem IsResolution.exists_lift (hT : IsResolution T) {y : E₀ →L[ℂ] E₀}
    (hy : ∀ p q v, y (T p ((T q).adjoint v)) = T p ((T q).adjoint (y v))) :
    ∃ a : E →L[ℂ] E, ∀ p v, T p (a v) = y (T p v) := by
  obtain ⟨U, hU⟩ := hT.exists_isometry
  let u := U.toContinuousLinearMap
  refine ⟨u.adjoint ∘L ampCLM y ∘L u, fun p v => ?_⟩
  classical
  have h1 : HasSum (fun q => (T q).adjoint (y (T q v))) (u.adjoint (ampCLM y (U v))) := by
    refine ((lp.hasSum_single (p := 2) (by norm_num) (ampCLM y (U v))).mapL u.adjoint).congr_fun
      fun q => ?_
    rw [adjoint_isometry_single U hU]
    exact congrArg (fun w => (T q).adjoint (y w)) (hU v q).symm
  refine (h1.mapL (T p)).unique ?_
  refine (((hT.hasSum_apply v).mapL (T p)).mapL y).congr_fun fun q => ?_
  exact (hy p q _).symm

/-- Where the entries of `m` commute with `y`, a lift of `y` commutes with `m`. -/
theorem IsResolution.commute_lift (hT : IsResolution T) {y : E₀ →L[ℂ] E₀} {a a' m : E →L[ℂ] E}
    (ha : ∀ p v, T p (a v) = y (T p v)) (ha' : ∀ p v, T p (a' v) = star y (T p v))
    (h : ∀ p q v, y (T p (m ((T q).adjoint v))) = T p (m ((T q).adjoint (y v)))) :
    a * m = m * a := by
  obtain ⟨U, hU⟩ := hT.exists_isometry
  have hadj : ∀ v w, ⟪a' v, w⟫_ℂ = ⟪v, a w⟫_ℂ := fun v w => by
    rw [← U.inner_map_map (a' v), ← U.inner_map_map v, lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun p => ?_
    rw [hU, hU, hU, hU, ha, ha', ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  have hq : ∀ q w, (T q).adjoint (y w) = a ((T q).adjoint w) := fun q w =>
    ext_inner_left ℂ fun v => by
      rw [← hadj, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
        ha', ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  refine hT.ext_entries fun p q => ContinuousLinearMap.ext fun w => ?_
  show T p (a (m ((T q).adjoint w))) = T p (m (a ((T q).adjoint w)))
  rw [ha, h, hq]

section Transfer

variable {ι ν G G₀ : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup G₀] [InnerProductSpace ℂ G₀] [CompleteSpace G₀]

/-- **A resolution is carried through two resolutions** whose Gram operators it intertwines: the
maps so obtained resolve the identity and intertwine the operators with corresponding entries. -/
theorem IsResolution.exists_transfer {T : ι → (E →L[ℂ] E₀)} (hT : IsResolution T)
    {W : ι → (G →L[ℂ] G₀)} (hW : IsResolution W) {S : ν → (E₀ →L[ℂ] G₀)} (hS : IsResolution S)
    (h : ∀ p q k v, W p ((W q).adjoint (S k v)) = S k (T p ((T q).adjoint v))) :
    ∃ T' : ν → (E →L[ℂ] G), IsResolution T' ∧ (∀ p k v, W p (T' k v) = S k (T p v)) ∧
      ∀ (a : E →L[ℂ] E) (b : G →L[ℂ] G),
        (∀ p q k v, W p (b ((W q).adjoint (S k v))) = S k (T p (a ((T q).adjoint v)))) →
          ∀ k v, T' k (a v) = b (T' k v) := by
  obtain ⟨UT, hUT⟩ := hT.exists_isometry
  obtain ⟨UW, hUW⟩ := hW.exists_isometry
  let uW := UW.toContinuousLinearMap
  let T' : ν → (E →L[ℂ] G) := fun k => uW.adjoint ∘L
    lp.mapCLM 2 (fun _ : ι => S k) (norm_nonneg (S k)) (fun _ => le_rfl) ∘L
      UT.toContinuousLinearMap
  have hsum : ∀ k v, HasSum (fun q => (W q).adjoint (S k (T q v))) (T' k v) := fun k v => by
    classical
    refine ((lp.hasSum_single (p := 2) (by norm_num)
      (lp.mapCLM 2 (fun _ : ι => S k) (norm_nonneg (S k)) (fun _ => le_rfl) (UT v))).mapL
        uW.adjoint).congr_fun fun q => ?_
    rw [adjoint_isometry_single UW hUW]
    exact congrArg (fun w => (W q).adjoint (S k w)) (hUT v q).symm
  have hWT : ∀ p k v, W p (T' k v) = S k (T p v) := fun p k v => by
    refine ((hsum k v).mapL (W p)).unique ?_
    refine (((hT.hasSum_apply v).mapL (T p)).mapL (S k)).congr_fun fun q => ?_
    exact h p q k (T q v)
  refine ⟨T', IsResolution.of_hasSum fun v => ?_, hWT, fun a b hab k v =>
    hW.ext fun p => ?_⟩
  · have h1 := ((Equiv.prodComm ν ι).hasSum_iff.2 ((hT.comp hS).hasSum_norm_sq v))
    refine h1.prod_fiberwise fun k => ?_
    refine (hW.hasSum_norm_sq (T' k v)).congr_fun fun p => ?_
    show ‖(S k ∘L T p) v‖ ^ 2 = _
    rw [hWT]
    rfl
  · rw [hWT]
    refine ((((hT.hasSum_apply v).mapL a).mapL (T p)).mapL (S k)).unique ?_
    refine (((hW.hasSum_apply (T' k v)).mapL b).mapL (W p)).congr_fun fun q => ?_
    rw [hWT]
    exact (hab p q k (T q v)).symm

end Transfer

section Tensor

variable {α β F F₀ : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀] [CompleteSpace F₀]

omit [CompleteSpace E] [CompleteSpace F] in
/-- Contractions that tend to one pointwise still do after tensoring with one. -/
theorem tendsto_tensor_one {ι : Type} [SemilatticeSup ι] [Nonempty ι]
    (S : ι → (E →L[ℂ] E)) (hle : ∀ s, ‖S s‖ ≤ 1)
    (hS : ∀ v, Tendsto (fun s => S s v) atTop (𝓝 v)) (z : HilbertTensor E F) :
    Tendsto (fun s => HilbertTensor.map (S s) (1 : F →L[ℂ] F) z) atTop (𝓝 z) := by
  let Z : Set (HilbertTensor E F) :=
    {z | Tendsto (fun s => HilbertTensor.map (S s) (1 : F →L[ℂ] F) z) atTop (𝓝 z)}
  have hle' : ∀ s, ‖HilbertTensor.map (S s) (1 : F →L[ℂ] F)‖ ≤ 1 := fun s =>
    (HilbertTensor.norm_map_le _ _).trans
      (mul_le_one₀ (hle s) (norm_nonneg _) ContinuousLinearMap.norm_id_le)
  have hcl : IsClosed Z := isClosed_of_closure_subset fun z hz =>
    Metric.tendsto_atTop.2 fun ε hε => by
      obtain ⟨w, hw, hwz⟩ := Metric.mem_closure_iff.1 hz (ε / 3) (by positivity)
      obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.1 hw (ε / 3) (by positivity)
      refine ⟨s₀, fun s hs => (dist_triangle4 _ (HilbertTensor.map (S s) 1 w) w _).trans_lt ?_⟩
      have h₁ := ContinuousLinearMap.le_of_opNorm_le _ (hle' s) (z - w)
      rw [map_sub, one_mul, ← dist_eq_norm, ← dist_eq_norm] at h₁
      rw [dist_comm w z]
      linarith [hs₀ s hs]
  suffices h : ∀ v ∈ Submodule.span ℂ (Set.range fun p : E × F => tensorVector p.1 p.2), v ∈ Z from
    HilbertTensor.dense_span.induction (P := (· ∈ Z)) h hcl z
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨x, y⟩, rfl⟩ := hv
    exact ((((HilbertTensor.tensorCLM (H := E) (K := F)).flip y).continuous.tendsto x).comp
      (hS x)).congr fun s => (HilbertTensor.map_tensorVector (S s) 1 x y).symm
  | zero => exact tendsto_const_nhds.congr fun s => (map_zero _).symm
  | add a b _ _ ha hb => exact (ha.add hb).congr fun s => (map_add _ a b).symm
  | smul c a _ ha => exact (ha.const_smul c).congr fun s => (map_smul _ c a).symm

/-- A resolution amplified on the left of a Hilbert tensor product is one. -/
theorem IsResolution.tensor_left {T : α → (E →L[ℂ] E₀)} (hT : IsResolution T) :
    IsResolution fun p => HilbertTensor.map (T p) (1 : F →L[ℂ] F) := by
  classical
  have hsum : ∀ s : Finset α, ∑ p ∈ s, (HilbertTensor.map (T p) (1 : F →L[ℂ] F)).adjoint ∘L
      HilbertTensor.map (T p) (1 : F →L[ℂ] F) =
        HilbertTensor.map (∑ p ∈ s, (T p).adjoint ∘L T p) 1 := fun s => by
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact ((zero_smul ℂ _).symm.trans ((HilbertTensor.map_smul_left 0 0 1).symm.trans
        (congrArg (HilbertTensor.map · 1) (zero_smul ℂ _))))
    | insert p s hp ih =>
      rw [Finset.sum_insert hp, Finset.sum_insert hp, ih, HilbertTensor.map_add_left,
        HilbertTensor.adjoint_map, ← HilbertTensor.map_comp]
      simp [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  refine ⟨fun s => ?_, fun z => ?_⟩
  · rw [hsum]
    exact (HilbertTensor.norm_map_le _ _).trans
      (mul_le_one₀ (hT.norm_sum_le s) (norm_nonneg _) ContinuousLinearMap.norm_id_le)
  · exact (tendsto_tensor_one _ hT.norm_sum_le hT.tendsto z).congr fun s =>
      (DFunLike.congr_fun (hsum s) z).symm

/-- **The tensor products of two resolutions resolve the tensor product.** -/
theorem IsResolution.tensor {T : α → (E →L[ℂ] E₀)} (hT : IsResolution T)
    {W : β → (F →L[ℂ] F₀)} (hW : IsResolution W) :
    IsResolution fun p : α × β => HilbertTensor.map (T p.1) (W p.2) := by
  let c : HilbertTensor E₀ F ≃ₗᵢ[ℂ] HilbertTensor F E₀ := HilbertTensor.comm E₀ F
  let c' : HilbertTensor F₀ E₀ ≃ₗᵢ[ℂ] HilbertTensor E₀ F₀ := HilbertTensor.comm F₀ E₀
  have h₂ : IsResolution fun q => HilbertTensor.map (1 : E₀ →L[ℂ] E₀) (W q) := by
    refine IsResolution.of_hasSum fun v => ?_
    have h := (hW.tensor_left (F := E₀)).hasSum_norm_sq (c v)
    rw [c.norm_map] at h
    refine h.congr_fun fun q => ?_
    have key : HilbertTensor.map (1 : E₀ →L[ℂ] E₀) (W q) =
        c'.toContinuousLinearEquiv.toContinuousLinearMap ∘L HilbertTensor.map (W q) 1 ∘L
          c.toContinuousLinearEquiv.toContinuousLinearMap :=
      HilbertTensor.ext fun x y => by simp [c, c']
    rw [key]
    exact congrArg (· ^ 2) (c'.norm_map _)
  refine IsResolution.of_hasSum fun v =>
    ((hT.tensor_left (F := F)).comp h₂).hasSum_norm_sq v |>.congr_fun fun p => ?_
  show ‖HilbertTensor.map (T p.1) (W p.2) v‖ ^ 2 = _
  have key : HilbertTensor.map (T p.1) (W p.2) =
      HilbertTensor.map 1 (W p.2) ∘L HilbertTensor.map (T p.1) 1 :=
    HilbertTensor.ext fun x y => by simp
  rw [key]

end Tensor

section Fusion

variable {K₁ K₂ K₃ L : Type} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
  [NormedAddCommGroup K₃] [InnerProductSpace ℂ K₃] [CompleteSpace K₃]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra K₁} {N : VonNeumannAlgebra K₂} {P : VonNeumannAlgebra K₃}
  {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P}

/-- The second factor resolved into the standard space resolves the fusion into the first factor:
`ξ ⊠ η` has components `ξ (T i η)`, and the entries of `1 ⊠ b` are the right actions of those
of `b`. -/
theorem exists_resolution_first_entries (R : RelativeTensorProduct S X Y) {β : Type}
    {T : β → (Y.space →L[ℂ] S.space)} (hT : IsResolution T)
    (hl : ∀ j n w, T j (Y.left n w) = S.rep n (T j w)) :
    ∃ W : β → (R.toBimodule.space →L[ℂ] X.space), IsResolution W ∧
      (∀ (a : X.space →L[ℂ] X.space) (ha) j w, W j (R.mapFirst R a ha w) = a (W j w)) ∧
      ∀ (b : Y.space →L[ℂ] Y.space) (hb) j l, ∃ m : N.toStarSubalgebra,
        (∀ w, (S.right m).unop w = T j (b ((T l).adjoint w))) ∧
          ∀ x, W j (R.mapSecond R b hb ((W l).adjoint x)) = (X.right m).unop x := by
  let F₀ := VonNeumannAlgebra.ConnesFusion.fusion S X S.toBimodule
  have hl' : ∀ j n, T j ∘L Y.left n = S.toBimodule.left n ∘L T j :=
    fun j n => ContinuousLinearMap.ext fun w => hl j n w
  let W : β → (R.toBimodule.space →L[ℂ] X.space) := fun j =>
    (fuseRightUnit F₀).hom.toCLM ∘L R.mapSecond F₀ (T j) (hl' j)
  have hW : ∀ j ξ η, W j (R.tmul ξ η) = ξ.1 (T j η) := fun j ξ η =>
    (congrArg (fuseRightUnit F₀).hom.toCLM (R.mapSecond_tmul F₀ _ _ ξ η)).trans
      (fuseRightUnit_tmul F₀ ξ (T j η))
  have hadj : ∀ j n v, (T j).adjoint (S.rep n v) = Y.left n ((T j).adjoint v) := fun j n v => by
    refine ext_inner_right ℂ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint (S.rep n), ← map_star, ← hl,
      ← ContinuousLinearMap.adjoint_inner_left, map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hWadj : ∀ j (ξ : S.boundedVectors X) v,
      (W j).adjoint (ξ.1 v) = R.tmul ξ ((T j).adjoint v) := fun j ξ v =>
    R.eq_of_inner_tmul fun ζ θ => by
      rw [R.inner_tmul, ← hadj]
      refine (ContinuousLinearMap.adjoint_inner_right _ _ _).trans ?_
      rw [hW]
      exact ((inner_rep_innerN ζ ξ (T j θ) v).symm.trans
        (ContinuousLinearMap.adjoint_inner_right _ _ _).symm)
  refine ⟨W, IsResolution.of_hasSum fun v =>
    ((hT.mapSecond hl' R F₀).hasSum_norm_sq v).congr_fun fun j => by
      show ‖(fuseRightUnit F₀).hom.toCLM (R.mapSecond F₀ (T j) (hl' j) v)‖ ^ 2 = _
      rw [norm_fuseRightUnit],
    fun a ha j => DFunLike.congr_fun (R.ext_tmul (A := W j ∘L R.mapFirst R a ha)
      (B := a ∘L W j) fun ξ η => by
        simp only [ContinuousLinearMap.comp_apply, RelativeTensorProduct.mapFirst_tmul, hW]
        rfl), fun b hb j l => ?_⟩
  have hc : T j ∘L b ∘L (T l).adjoint ∈ Set.centralizer (Set.range S.rep) := by
    rintro _ ⟨n, rfl⟩
    refine ContinuousLinearMap.ext fun w => ?_
    show S.rep n (T j (b ((T l).adjoint w))) = T j (b ((T l).adjoint (S.rep n w)))
    rw [hadj, show b (Y.left n ((T l).adjoint w)) = Y.left n (b ((T l).adjoint w)) from
      DFunLike.congr_fun (hb n) _, hl]
  obtain ⟨m, hm⟩ := (S.mem_commutant _).1 hc
  refine ⟨m, DFunLike.congr_fun hm, DFunLike.congr_fun (ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.2 (topologicalClosure_boundedRange_eq_top S X))
    (f := W j ∘L R.mapSecond R b hb ∘L (W l).adjoint) (g := (X.right m).unop) ?_)⟩
  rintro _ ⟨ξ, w, rfl⟩
  show W j (R.mapSecond R b hb ((W l).adjoint (ξ.1 w))) = (X.right m).unop (ξ.1 w)
  rw [hWadj, RelativeTensorProduct.mapSecond_tmul, hW]
  exact (congrArg ξ.1 (DFunLike.congr_fun hm w).symm).trans
    (DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 m) w)

/-- **Resolutions of the two factors resolve the fusion**, and the entries of `a ⊠ b` are the
products of those of `a` and `b`. -/
theorem exists_resolution_fusion (R : RelativeTensorProduct S X Y) (U : S.space ≃ₗᵢ[ℂ] L)
    {α β : Type} {Tα : α → (X.space →L[ℂ] L)} (hTα : IsResolution Tα)
    (hr : ∀ i y v, U.symm (Tα i ((X.right y).unop v)) = (S.right y).unop (U.symm (Tα i v)))
    {Tβ : β → (Y.space →L[ℂ] L)} (hTβ : IsResolution Tβ)
    (hl : ∀ j n w, U.symm (Tβ j (Y.left n w)) = S.rep n (U.symm (Tβ j w))) :
    ∃ T : α × β → (R.toBimodule.space →L[ℂ] L), IsResolution T ∧
      ∀ (a : X.space →L[ℂ] X.space) (ha) (b : Y.space →L[ℂ] Y.space) (hb) (p q : α × β) v,
        T p (R.mapFirst R a ha (R.mapSecond R b hb ((T q).adjoint v))) =
          Tα p.1 (a ((Tα q.1).adjoint (Tβ p.2 (b ((Tβ q.2).adjoint v))))) := by
  let u : L →L[ℂ] S.space := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let T' : β → (Y.space →L[ℂ] S.space) := fun j => u ∘L Tβ j
  have hT' : IsResolution T' := IsResolution.of_hasSum fun v =>
    (hTβ.hasSum_norm_sq v).congr_fun fun j => congrArg (· ^ 2) (U.symm.norm_map (Tβ j v))
  obtain ⟨W, hW, hWa, hWb⟩ := exists_resolution_first_entries R hT' hl
  refine ⟨fun p => Tα p.1 ∘L W p.2, IsResolution.of_hasSum fun v =>
    ((Equiv.prodComm α β).hasSum_iff.2 ((hW.comp hTα).hasSum_norm_sq v)).congr_fun fun p => rfl,
    fun a ha b hb p q v => ?_⟩
  obtain ⟨m, hm, hm'⟩ := hWb b hb p.2 q.2
  show Tα p.1 (W p.2 (R.mapFirst R a ha (R.mapSecond R b hb
    ((Tα q.1 ∘L W q.2).adjoint v)))) = _
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, hWa, hm']
  refine congrArg (fun w => Tα p.1 (a w)) (ext_inner_right ℂ fun x => ?_)
  have hB : (T' q.2).adjoint (U.symm v) = (Tβ q.2).adjoint v := ext_inner_right ℂ fun w => by
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    exact U.symm.inner_map_map v _
  rw [← ContinuousLinearMap.adjoint_inner_right (X.right m).unop, adjoint_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    ← U.symm.inner_map_map v, hr, ← ContinuousLinearMap.adjoint_inner_left, map_star,
    MulOpposite.unop_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint,
    hm, ← U.symm.inner_map_map (Tβ p.2 _), hB]
  rfl

end Fusion

end FieldTheoryResults.ConformalNets

end
