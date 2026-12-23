import Canon.AlgebraicTopology.TQFT.OpenClosed.Algebraic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

open CategoryTheory OpenClosedObject
open scoped TensorProduct

noncomputable section

universe u v w

/-- The trace form `(x, y) ↦ tr(x y)` on `M₂(ℚ)` is nondegenerate (Mathlib only). -/
theorem matrix_trace_nondegenerate :
    ((LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ)).compr₂
      (Matrix.traceLinearMap (Fin 2) ℚ ℚ)).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · rw [Matrix.ext_iff_trace_mul_right]
    intro z; simpa using hx z
  · rw [Matrix.ext_iff_trace_mul_left]
    intro z; simpa using hy z

/-- `(ℚ, id)`, the closed string algebra of the trivial theory. -/
abbrev ratClosed : ClosedStringAlgebra.{0} ℚ where
  carrier := ℚ
  form := LinearMap.id
  isFrobeniusForm := ⟨inferInstance, fun I hI => (Submodule.eq_bot_iff I).2 hI⟩

/-- One boundary condition, `O = M₂(ℚ)`, `θ = tr`. -/
abbrev matrixSector : OpenSectorAlgebra.{0} ℚ Unit where
  O _ _ := Matrix (Fin 2) (Fin 2) ℚ
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  mul _ _ _ := LinearMap.mul ℚ _
  one _ := 1
  mul_assoc _ _ _ _ x y z := by simp [mul_assoc]
  one_mul _ _ x := by simp
  mul_one _ _ x := by simp
  trace _ := Matrix.traceLinearMap (Fin 2) ℚ ℚ
  finite _ := inferInstance
  nondegenerate _ := matrix_trace_nondegenerate

/-- Boundary conditions `Bool`, `O_ab = ℚ`, `θ_true = 2·`, `θ_false = 1·`. -/
abbrev twistedSector : OpenSectorAlgebra.{0} ℚ Bool where
  O _ _ := ℚ
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  mul _ _ _ := LinearMap.mul ℚ ℚ
  one _ := 1
  mul_assoc _ _ _ _ x y z := by simp [mul_assoc]
  one_mul _ _ x := by simp
  mul_one _ _ x := by simp
  trace a := (if a then 2 else 1 : ℚ) • LinearMap.id
  finite _ := inferInstance
  nondegenerate a := by
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have := hx 1; cases a <;> simpa using this
    · have := hy 1; cases a <;> simpa using this

section Split

variable {K : Type w} [Field K] {B₀ : Type v} {V : OpenClosedObject B₀ → Type w}
  [∀ x, AddCommGroup (V x)] [∀ x, Module K (V x)]
  (e : ∀ x : OpenClosedObject B₀, V x ≃ₗ[K] ⨂[K] j : Fin x.length, V (x.component j))

/-- The isomorphism of a disjoint union, on a tensor of vectors of the components. -/
theorem OpenClosedObject.splitEquiv_tprod (z z' : OpenClosedObject B₀)
    (v : ∀ j, V ((z.append z').component j)) :
    splitEquiv e z z' ((e _).symm (⨂ₜ[K] j, v j)) =
      (e z).symm (⨂ₜ[K] i, LinearEquiv.cast (R := K) (M := V) (component_append_inl z z' i)
        (v (finSumFinEquiv (.inl i)))) ⊗ₜ
      (e z').symm (⨂ₜ[K] i, LinearEquiv.cast (R := K) (M := V) (component_append_inr z z' i)
        (v (finSumFinEquiv (.inr i)))) := by
  have h1 : PiTensorProduct.reindex K (fun j => V ((z.append z').component j)) finSumFinEquiv.symm
      (⨂ₜ[K] j, v j) = ⨂ₜ[K] k, v (finSumFinEquiv k) := PiTensorProduct.reindex_tprod _ _
  have h2 : (PiTensorProduct.tmulEquivDep K
      (fun k => V ((z.append z').component (finSumFinEquiv k)))).symm
        (⨂ₜ[K] k, v (finSumFinEquiv k)) =
      (⨂ₜ[K] i, v (finSumFinEquiv (.inl i))) ⊗ₜ (⨂ₜ[K] i, v (finSumFinEquiv (.inr i))) :=
    PiTensorProduct.tmulEquivDep_symm_apply K _ fun k => v (finSumFinEquiv k)
  simp only [splitEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  erw [h1, h2]
  simp only [TensorProduct.congr_tmul, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod]

variable (s : ∀ x, V x) (φ : ∀ x, V x →ₗ[K] K)
  (hs : ∀ x, e x (s x) = ⨂ₜ[K] j, s (x.component j))
  (hφ : ∀ (x : OpenClosedObject B₀) (v : ∀ j : Fin x.length, V (x.component j)),
    φ x ((e x).symm (⨂ₜ[K] j, v j)) = ∏ j, φ (x.component j) (v j))

include hs in
theorem OpenClosedObject.splitEquiv_vector (z z' : OpenClosedObject B₀) :
    splitEquiv e z z' (s (z.append z')) = s z ⊗ₜ s z' := by
  have hc : ∀ {c c' : OpenClosedObject B₀} (h : c = c'),
      LinearEquiv.cast (R := K) (M := V) h (s c) = s c' := by
    rintro c _ rfl
    rfl
  have hs' : ∀ x, (e x).symm (⨂ₜ[K] j, s (x.component j)) = s x := fun x =>
    (LinearEquiv.symm_apply_eq _).2 (hs x).symm
  rw [← hs' (z.append z'), splitEquiv_tprod]
  simp only [hc, hs']

include hφ in
theorem OpenClosedObject.form_splitEquiv (z z' : OpenClosedObject B₀) (t : V (z.append z')) :
    LinearMap.mul' K K (TensorProduct.map (φ z) (φ z') (splitEquiv e z z' t)) =
      φ (z.append z') t := by
  have hc : ∀ {c c' : OpenClosedObject B₀} (h : c = c') (a : V c),
      φ c' (LinearEquiv.cast (R := K) (M := V) h a) = φ c a := by
    rintro c _ rfl a
    rfl
  suffices h : LinearMap.mul' K K ∘ₗ TensorProduct.map (φ z) (φ z') ∘ₗ
      (splitEquiv e z z').toLinearMap ∘ₗ (e (z.append z')).symm.toLinearMap =
        φ (z.append z') ∘ₗ (e (z.append z')).symm.toLinearMap by
    simpa using LinearMap.congr_fun h (e _ t)
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  change LinearMap.mul' K K (TensorProduct.map (φ z) (φ z') (splitEquiv e z z'
    ((e _).symm (⨂ₜ[K] j, v j)))) = φ (z.append z') ((e _).symm (⨂ₜ[K] j, v j))
  have hp := finSumFinEquiv.prod_comp fun j => φ ((z.append z').component j) (v j)
  rw [Fintype.prod_sum_type] at hp
  rw [splitEquiv_tprod, TensorProduct.map_tmul, LinearMap.mul'_apply, hφ, hφ, hφ]
  simp only [hc]
  exact hp


end Split

section Geometric

variable {B₀ : Type v}

/-- The tensor product of a space `ℚ^(n 0 + 1)` for every circle and a space `ℚ^(n 1 + 1)` for every
interval. -/
abbrev coordinateSpace (n : Fin 2 → ℕ) (x : OpenClosedObject B₀) : Type :=
  ⨂[ℚ] j : Fin x.length, (Fin (n (x.seq j) + 1) → ℚ)

/-- The space of an object is the tensor product of the spaces of its components. -/
def coordinateEquiv (n : Fin 2 → ℕ) (x : OpenClosedObject B₀) :
    coordinateSpace n x ≃ₗ[ℚ] ⨂[ℚ] j : Fin x.length, coordinateSpace n (x.component j) :=
  PiTensorProduct.congr fun j => (PiTensorProduct.subsingletonEquiv (R := ℚ)
    (s := fun _ : Fin 1 => Fin (n (x.seq j) + 1) → ℚ) 0).symm

/-- The product of the first coordinates. -/
def firstCoordinate (n : Fin 2 → ℕ) (x : OpenClosedObject B₀) : coordinateSpace n x →ₗ[ℚ] ℚ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin x.length) ℚ).compLinearMap
    fun _ => LinearMap.proj 0)

theorem coordinateEquiv_tprod (n : Fin 2 → ℕ) (x : OpenClosedObject B₀)
    (v : ∀ j : Fin x.length, Fin (n (x.seq j) + 1) → ℚ) : coordinateEquiv n x (⨂ₜ[ℚ] j, v j) =
      ⨂ₜ[ℚ] j, (⨂ₜ[ℚ] _ : Fin 1, v j : coordinateSpace n (x.component j)) :=
  (PiTensorProduct.congr_tprod _ _).trans (congrArg _ (funext fun _ =>
    PiTensorProduct.subsingletonEquiv_symm_apply' _ _))

theorem firstCoordinate_tprod (n : Fin 2 → ℕ) (x : OpenClosedObject B₀)
    (v : ∀ j : Fin x.length, Fin (n (x.seq j) + 1) → ℚ) :
    firstCoordinate n x (⨂ₜ[ℚ] j, v j) = ∏ j, v j 0 := by
  simp [firstCoordinate]

/-- Convention: on an outgoing `I_ab` the end `φ 0` is labelled `a` and `φ 1` is labelled `b`.
Catalogue: qt-not-notation-c-and-o-ab-for-the-vector-spaces-of-an-open-closed. -/
theorem exists_colouring_interval {x : OpenClosedObject B₀} {a b : B₀}
    (P : HomRep.{u, v} x (interval a b)) :
    ∃ φ : unitInterval → P.cob.carrier,
      ∃ h₁ h₀, P.cob.colouring (.mk ⟨φ 1, h₁⟩) = b ∧ P.cob.colouring (.mk ⟨φ 0, h₀⟩) = a := by
  obtain ⟨a', b', ha, hb, φ, hφ, -⟩ := P.equips_target ⟨0, Nat.one_pos⟩ rfl
  simp only [interval, Option.some.injEq] at ha hb
  subst ha hb
  exact ⟨φ, hφ⟩

end Geometric

section Monoidal

variable {B₀ : Type v} (𝒞 : OpenClosedCobordismCategory.{u, v} B₀) [MonoidalCategory 𝒞.Carrier]
  [SymmetricCategory 𝒞.Carrier] [𝒞.IsDisjointUnionMonoidal] {K : Type w} [Field K]

/-- Degenerate: the monoidal unit, the empty 1-manifold, goes to the ground field, `Z(∅) ≅ K`.
Catalogue: qt-def-open-closed-topological-field-theory-2. -/
theorem colouredOpenClosedTQFT_nonempty_unit_iso
    (Z : 𝒞.ColouredOpenClosedTQFT (ModuleCat.{w} K)) :
    Nonempty (Z.toFunctor.obj (MonoidalCategoryStruct.tensorUnit 𝒞.Carrier) ≅
      ModuleCat.of K K) := by
  obtain ⟨F, b⟩ := Z
  exact ⟨(Functor.Monoidal.εIso F).symm⟩

/-- Characterisation: the cylinder on every object acts as the identity.
Catalogue: qt-def-open-closed-topological-field-theory-2, qt-def-reduced-open-closed-tft. -/
theorem colouredOpenClosedTQFT_map_id (Z : 𝒞.ColouredOpenClosedTQFT (ModuleCat.{w} K))
    (x : OpenClosedObject B₀) :
    Z.toFunctor.map (X := ⟨x⟩) (Y := ⟨x⟩) (𝒞.id x) = 𝟙 (Z.toFunctor.obj ⟨x⟩) :=
  Z.toFunctor.map_id ⟨x⟩

/-- Characterisation (monoidality on objects): `Z(y ⊔ z) ≅ Z(y) ⊗ Z(z)`.
Catalogue: qt-def-open-closed-topological-field-theory-2. -/
theorem colouredOpenClosedTQFT_nonempty_append_iso
    (Z : 𝒞.ColouredOpenClosedTQFT (ModuleCat.{w} K)) (y z : OpenClosedObject B₀) :
    Nonempty (Z.toFunctor.obj ⟨y.append z⟩ ≅
      MonoidalCategoryStruct.tensorObj (Z.toFunctor.obj ⟨y⟩) (Z.toFunctor.obj ⟨z⟩)) := by
  obtain ⟨F, b⟩ := Z
  have h := congrArg (fun w : OpenClosedObject B₀ => (⟨w⟩ : 𝒞.Carrier))
    (OpenClosedCobordismCategory.IsDisjointUnionMonoidal.tensorObj_eq (C := 𝒞) ⟨y⟩ ⟨z⟩)
  exact ⟨(F.mapIso (eqToIso h)).symm ≪≫ (Functor.Monoidal.μIso F ⟨y⟩ ⟨z⟩).symm⟩

end Monoidal

/-- Non-instance: a nonzero closed string algebra has a nonzero trace.
Catalogue: qt-def-closed-string-algebra. -/
theorem ClosedStringAlgebra.trace_ne_zero {K : Type w} [Field K] (C : ClosedStringAlgebra.{u} K)
    [Nontrivial C.carrier] : C.form ≠ 0 := fun h =>
  top_ne_bot (C.isFrobeniusForm.eq_bot_of_le_ker ⊤ fun x _ => by simp [h])

/-- Degenerate: `(ℚ, id)` is a one-dimensional closed string algebra with `θ_C(1_C) = 1`.
Catalogue: qt-def-closed-string-algebra. -/
theorem ratClosed_finrank_trace_one :
    Module.finrank ℚ ratClosed.carrier = 1 ∧ ratClosed.form 1 = 1 :=
  ⟨Module.finrank_self ℚ, rfl⟩

/-- Non-instance: `θ_a = 0` on a nonzero `O_aa` is not allowed.
Catalogue: qt-def-open-sector-algebra-data-products-and-traces-on-o-ab. -/
theorem OpenSectorAlgebra.trace_ne_zero {K : Type w} [Field K] {B₀ : Type v}
    (A : OpenSectorAlgebra.{u} K B₀) (a : B₀) [Nontrivial (A.O a a)] : A.trace a ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : A.O a a)
  exact hx ((A.nondegenerate a).1 x fun y => by simp [h])

/-- Characterisation: `O_aa` need not be commutative (`M₂(ℚ)`, `E₁₂ E₂₁ ≠ E₂₁ E₁₂`).
Catalogue: qt-def-open-sector-algebra-data-products-and-traces-on-o-ab. -/
theorem matrixSector_mul_ne :
    matrixSector.mul () () () !![0, 1; 0, 0] !![0, 0; 1, 0] ≠
      matrixSector.mul () () () !![0, 0; 1, 0] !![0, 1; 0, 0] := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp at this

/-- Test (2.1): `Hom_B(b, a) = O_ab` and `ψ₂ ≫ ψ₁ = ψ₁ ψ₂`; in `M₂(ℚ)`,
`E₁₂ ≫ E₂₁ = E₂₁ E₁₂ = E₂₂`.
Catalogue: qt-con-category-of-boundary-conditions. -/
theorem matrixSector_comp (X Y Z : matrixSector.BoundaryCondition) (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : (f : Matrix (Fin 2) (Fin 2) ℚ) = !![0, 1; 0, 0])
    (hg : (g : Matrix (Fin 2) (Fin 2) ℚ) = !![0, 0; 1, 0]) :
    ((f ≫ g : X ⟶ Z) : Matrix (Fin 2) (Fin 2) ℚ) = !![0, 0; 0, 1] := by
  change LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ) g f = _
  rw [LinearMap.mul_apply', hf, hg, Matrix.mul_fin_two]
  simp

/-- Agreement: `End_B(a)` is `O_aa` as a `K`-space, `dim End_B(∗) = dim M₂(ℚ) = 4`.
Catalogue: qt-con-category-of-boundary-conditions. -/
theorem matrixSector_finrank_hom (X Y : matrixSector.BoundaryCondition) :
    Module.finrank ℚ (X ⟶ Y) = 4 := by
  show Module.finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ) = 4
  simp [Module.finrank_matrix]

/-- Non-instance: `θ_true = 2·`, `θ_false = 1·` violate `θ_a(ψ₁ ψ₂) = θ_b(ψ₂ ψ₁)`.
Catalogue: qt-def-perfect-pairing-between-o-ab-and-o-ba. -/
theorem twistedSector_not_hasPerfectPairing : ¬ twistedSector.HasPerfectPairing := by
  intro h
  have := h.symm true false 1 1
  norm_num [OpenSectorAlgebra.pairing] at this

/-- Instance: `(ψ₁, ψ₂) ↦ tr(ψ₁ ψ₂)` on `M₂(ℚ)` is perfect and symmetric.
Catalogue: qt-def-perfect-pairing-between-o-ab-and-o-ba. -/
theorem matrixSector_hasPerfectPairing : matrixSector.HasPerfectPairing where
  isPerfPair _ _ := by
    refine LinearMap.IsPerfPair.of_injective ((injective_iff_map_eq_zero _).2 fun x hx =>
      matrix_trace_nondegenerate.1 x fun y => LinearMap.congr_fun hx y) ((injective_iff_map_eq_zero
        _).2 fun y hy => matrix_trace_nondegenerate.2 y fun x => LinearMap.congr_fun hy x)
  symm _ _ x y := by
    simp only [OpenSectorAlgebra.pairing, LinearMap.compr₂_apply, LinearMap.mul_apply',
      Matrix.traceLinearMap_apply]
    exact Matrix.trace_mul_comm x y

/-- Non-instance: `ι_a = 0` is not unital when `O_aa ≠ 0`.
Catalogue: qt-def-open-closed-and-closed-open-transition-maps. -/
theorem OpenClosedTransition.closedToOpen_ne_zero {K : Type w} [Field K] {B₀ : Type v}
    {C : ClosedStringAlgebra.{u} K} {A : OpenSectorAlgebra.{u} K B₀} (T : OpenClosedTransition C A)
    (a : B₀) [Nontrivial (A.O a a)] : T.closedToOpen a ≠ 0 := by
  intro h
  have h1 := T.map_one a
  rw [h, LinearMap.zero_apply] at h1
  obtain ⟨x, hx⟩ := exists_ne (0 : A.O a a)
  apply hx
  rw [← A.one_mul a a x, ← h1, map_zero, LinearMap.zero_apply]

/-- Over `(ℚ, id)` with `ι_a(φ) = φ · 1` on `M₂(ℚ)`, adjointness forces `ι^a = tr`; the
pair is transition data.
Catalogue: qt-def-open-closed-and-closed-open-transition-maps. -/
theorem exists_transition_ratClosed_matrixSector :
    ∃ T : OpenClosedTransition ratClosed matrixSector,
      ∀ ψ : Matrix (Fin 2) (Fin 2) ℚ, T.openToClosed () ψ = ψ.trace :=
  ⟨{ closedToOpen := fun _ => Algebra.linearMap ℚ (Matrix (Fin 2) (Fin 2) ℚ)
     openToClosed := fun _ => Matrix.traceLinearMap (Fin 2) ℚ ℚ
     map_mul := fun _ φ₁ φ₂ => by simp
     map_one := fun _ => by simp
     central := fun _ _ φ ψ => by simp [Algebra.commutes]
     adjoint := fun _ ψ φ => by simp [Algebra.algebraMap_eq_smul_one, mul_comm] },
   fun _ => rfl⟩

/-- Chan–Paton dimensions `dim W_false = 1`, `dim W_true = 2`. -/
abbrev chanPatonDim (a : Bool) : ℕ := if a then 2 else 1

/-- Rectangular matrix product `M_{l×m}(ℚ) ⊗ M_{m×n}(ℚ) → M_{l×n}(ℚ)` as a bilinear map. -/
abbrev matMul (l m n : ℕ) :
    Matrix (Fin l) (Fin m) ℚ →ₗ[ℚ] Matrix (Fin m) (Fin n) ℚ →ₗ[ℚ] Matrix (Fin l) (Fin n) ℚ :=
  LinearMap.mk₂ ℚ (· * ·) Matrix.add_mul (fun c x y => Matrix.smul_mul c x y) Matrix.mul_add
    (fun c x y => Matrix.mul_smul x c y)

/-- The trace form `(x, y) ↦ tr(x y)` on `M_k(ℚ)` is nondegenerate (Mathlib only). -/
theorem matMul_trace_nondegenerate (k : ℕ) :
    ((matMul k k k).compr₂ (Matrix.traceLinearMap (Fin k) ℚ ℚ)).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · rw [Matrix.ext_iff_trace_mul_right]
    intro z; simpa using hx z
  · rw [Matrix.ext_iff_trace_mul_left]
    intro z; simpa using hy z

/-- Boundary conditions `Bool` with Chan–Paton spaces `W_a = ℚ^{dim a}`, `O_ab = Hom(W_b, W_a)`
as `dim a × dim b` matrices, product the matrix product, `θ_a = tr`. -/
abbrev chanPatonSector : OpenSectorAlgebra.{0} ℚ Bool where
  O a b := Matrix (Fin (chanPatonDim a)) (Fin (chanPatonDim b)) ℚ
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  mul _ _ _ := matMul _ _ _
  one _ := 1
  mul_assoc _ _ _ _ x y z := Matrix.mul_assoc x y z
  one_mul _ _ x := Matrix.one_mul x
  mul_one _ _ x := Matrix.mul_one x
  trace a := Matrix.traceLinearMap (Fin (chanPatonDim a)) ℚ ℚ
  finite _ := inferInstance
  nondegenerate a := matMul_trace_nondegenerate (chanPatonDim a)

/-- Instance (Moore–Segal's `C = K` example): `ι_a(φ) = φ · 1_a`, `ι^a = tr` over `(ℚ, id)` with
two boundary conditions of Chan–Paton dimensions `1` and `2`.
Catalogue: qt-def-open-closed-and-closed-open-transition-maps. -/
def chanPatonTransition : OpenClosedTransition ratClosed chanPatonSector where
  closedToOpen a := Algebra.linearMap ℚ (Matrix (Fin (chanPatonDim a)) (Fin (chanPatonDim a)) ℚ)
  openToClosed a := Matrix.traceLinearMap (Fin (chanPatonDim a)) ℚ ℚ
  map_mul _ φ₁ φ₂ := by simp
  map_one _ := by simp
  central _ _ φ ψ := by simp [Algebra.algebraMap_eq_smul_one]
  adjoint _ ψ φ := by simp [Algebra.algebraMap_eq_smul_one, mul_comm]

/-- The disc map `ι^a(1_a) = dim W_a`; for the rank-two boundary condition it is `2`.
Catalogue: qt-def-open-closed-and-closed-open-transition-maps. -/
theorem chanPatonTransition_openToClosed_one :
    chanPatonTransition.openToClosed true (chanPatonSector.one true) = 2 := by
  simp [chanPatonTransition, Matrix.trace_one]

/-- The trace pairing on rectangular matrices separates the left factor: `tr(x y) = 0` for all
`y ∈ M_{m×l}(ℚ)` forces `x = 0` in `M_{l×m}(ℚ)` (Mathlib only). -/
theorem matMul_trace_eq_zero_left {l m : ℕ} (x : Matrix (Fin l) (Fin m) ℚ)
    (hx : ∀ y : Matrix (Fin m) (Fin l) ℚ, (x * y).trace = 0) : x = 0 := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro z; simpa using hx z

/-- The trace pairing on rectangular matrices separates the right factor (Mathlib only). -/
theorem matMul_trace_eq_zero_right {l m : ℕ} (y : Matrix (Fin m) (Fin l) ℚ)
    (hy : ∀ x : Matrix (Fin l) (Fin m) ℚ, (x * y).trace = 0) : y = 0 := by
  rw [Matrix.ext_iff_trace_mul_left]
  intro z; simpa using hy z

/-- Instance: the pairings `O_ab ⊗ O_ba → ℚ`, `(ψ₁, ψ₂) ↦ tr(ψ₁ ψ₂)` on the rectangular
Chan–Paton matrices (`dim W = 1, 2`) are perfect and `tr(ψ₁ ψ₂) = tr(ψ₂ ψ₁)` (2.5).
Catalogue: qt-def-perfect-pairing-between-o-ab-and-o-ba. -/
theorem chanPatonSector_hasPerfectPairing : chanPatonSector.HasPerfectPairing where
  isPerfPair a b := by
    refine LinearMap.IsPerfPair.of_injective ((injective_iff_map_eq_zero _).2 fun x hx =>
      matMul_trace_eq_zero_left x fun y => ?_) ((injective_iff_map_eq_zero _).2 fun y hy =>
        matMul_trace_eq_zero_right y fun x => ?_)
    · simpa [OpenSectorAlgebra.pairing] using LinearMap.congr_fun hx y
    · simpa [OpenSectorAlgebra.pairing] using LinearMap.congr_fun hy x
  symm a b x y := by
    simp only [OpenSectorAlgebra.pairing, LinearMap.compr₂_apply, LinearMap.mk₂_apply,
      Matrix.traceLinearMap_apply]
    exact Matrix.trace_mul_comm x y

/-- The sum form `θ(x) = x true + x false` on `ℚ × ℚ = (Bool → ℚ)`. -/
abbrev boolSumForm : (Bool → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.proj (R := ℚ) (φ := fun _ : Bool => ℚ) true +
    LinearMap.proj (R := ℚ) (φ := fun _ : Bool => ℚ) false

/-- `θ = pr₁ + pr₂` is a Frobenius form on `ℚ × ℚ`: an ideal in its kernel is `0` (multiply by
the idempotents `e₁ = (1, 0)`, `e₂ = (0, 1)`) (Mathlib only). -/
theorem boolSumForm_isFrobeniusForm : boolSumForm.IsFrobeniusForm := by
  refine ⟨inferInstance, fun I hI => (Submodule.eq_bot_iff I).2 fun x hx => funext fun i => ?_⟩
  cases i
  · simpa [boolSumForm, LinearMap.proj_apply, Function.eval_apply] using
      hI _ (I.mul_mem_right (fun b => if b then 0 else 1) hx)
  · simpa [boolSumForm, LinearMap.proj_apply, Function.eval_apply] using
      hI _ (I.mul_mem_right (fun b => if b then 1 else 0) hx)

/-- `(ℚ × ℚ, pr₁ + pr₂)`: the two-dimensional semisimple closed string algebra `ℚ e₁ ⊕ ℚ e₂`,
the direct sum of two copies of `(ℚ, id)`. -/
abbrev boolSumClosed : ClosedStringAlgebra.{0} ℚ where
  carrier := Bool → ℚ
  form := boolSumForm
  isFrobeniusForm := boolSumForm_isFrobeniusForm

/-- Nondegeneracy evidence: `dim C = 2` for `C = ℚ × ℚ`. -/
theorem finrank_boolSumClosed : Module.finrank ℚ boolSumClosed.carrier = 2 := by
  show Module.finrank ℚ (Bool → ℚ) = 2
  simp [Module.finrank_fintype_fun_eq_card]

/-- The trace form `(x, y) ↦ θ(x y)` on `ℚ × ℚ` is nondegenerate (Mathlib only). -/
theorem boolSumForm_nondegenerate :
    ((LinearMap.mul ℚ (Bool → ℚ)).compr₂ boolSumForm).Nondegenerate := by
  refine ⟨fun x hx => funext fun i => ?_, fun y hy => funext fun i => ?_⟩
  · cases i
    · simpa [boolSumForm, LinearMap.proj_apply, Function.eval_apply] using
        hx (fun b => if b then 0 else 1)
    · simpa [boolSumForm, LinearMap.proj_apply, Function.eval_apply] using
        hx (fun b => if b then 1 else 0)
  · cases i
    · simpa [boolSumForm, LinearMap.proj_apply, Function.eval_apply] using
        hy (fun b => if b then 0 else 1)
    · simpa [boolSumForm, LinearMap.proj_apply, Function.eval_apply] using
        hy (fun b => if b then 1 else 0)

/-- Two boundary conditions `Bool`, every `O_ab = ℚ × ℚ = C` with the product of `C` and
`θ_a = pr₁ + pr₂`: the closed algebra as its own boundary condition, doubled. -/
abbrev boolSumSector : OpenSectorAlgebra.{0} ℚ Bool where
  O _ _ := Bool → ℚ
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  mul _ _ _ := LinearMap.mul ℚ (Bool → ℚ)
  one _ := 1
  mul_assoc _ _ _ _ x y z := by simp [mul_assoc]
  one_mul _ _ x := by simp
  mul_one _ _ x := by simp
  trace _ := boolSumForm
  finite _ := inferInstance
  nondegenerate _ := boolSumForm_nondegenerate

/-- Instance: `(ψ₁, ψ₂) ↦ θ(ψ₁ ψ₂)` on `O_ab = ℚ × ℚ` is perfect and symmetric (2.5).
Catalogue: qt-def-perfect-pairing-between-o-ab-and-o-ba. -/
theorem boolSumSector_hasPerfectPairing : boolSumSector.HasPerfectPairing where
  isPerfPair _ _ :=
    LinearMap.IsPerfPair.of_injective ((injective_iff_map_eq_zero _).2 fun x hx =>
      boolSumForm_nondegenerate.1 x fun y => LinearMap.congr_fun hx y)
      ((injective_iff_map_eq_zero _).2 fun y hy =>
        boolSumForm_nondegenerate.2 y fun x => LinearMap.congr_fun hy x)
  symm _ _ x y := by
    simp only [OpenSectorAlgebra.pairing, LinearMap.compr₂_apply, LinearMap.mul_apply']
    rw [mul_comm]

/-- Instance: `ι_a = ι^a = id : C → O_aa = C` over `C = ℚ × ℚ`, the open-closed theory of a
two-dimensional commutative Frobenius algebra paired with itself (2.6-2.10 by commutativity).
Catalogue: qt-def-open-closed-and-closed-open-transition-maps. -/
def boolSumTransition : OpenClosedTransition boolSumClosed boolSumSector where
  closedToOpen _ := LinearMap.id
  openToClosed _ := LinearMap.id
  map_mul _ _ _ := by simp
  map_one _ := rfl
  central _ _ φ ψ := by simp [mul_comm]
  adjoint _ _ _ := by simp

/-- `ι^a(1_a) = θ`-dual of the unit, `θ_C(ι^a(1_a)) = 2 = dim C`, not `1`. -/
theorem boolSumTransition_form_openToClosed_one :
    boolSumClosed.form (boolSumTransition.openToClosed true (boolSumSector.one true)) = 2 := by
  show boolSumForm (1 : Bool → ℚ) = 2
  norm_num [boolSumForm, LinearMap.proj_apply, Function.eval_apply, Pi.one_apply]

