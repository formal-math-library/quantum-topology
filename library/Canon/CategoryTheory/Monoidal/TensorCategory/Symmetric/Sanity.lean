import Canon.CategoryTheory.Monoidal.TensorCategory.Symmetric
import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Tactic.Module

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory Opposite Limits
open scoped MonObj ComonObj TensorProduct

namespace CategoryTheory.SymmetricTensorSanity

section Schemes

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Agreement: affine schemes in `(Type, ×)` are the dual of commutative monoids.
Catalogue: qt-def-affine-scheme-object. -/
theorem internalAffineScheme_type :
    Nonempty (InternalAffineScheme (Type u) ≌ CommMonCat.{u}ᵒᵖ) :=
  ⟨commMonTypeEquivalenceCommMon.op⟩

/-- Degenerate: the point `Spec 𝟙` is terminal among affine schemes.
Catalogue: qt-def-affine-scheme-object. -/
theorem isTerminal_spec_unit :
    Nonempty (IsTerminal (op (CommMon.trivial C) : InternalAffineScheme C)) :=
  ⟨(IsInitial.ofUnique (CommMon.trivial C)).op⟩

/-- Characterisation (group object): `O(G)` carries an antipode, the inverse of `G`.
Catalogue: qt-def-affine-group-scheme-object. -/
theorem exists_antipode (G : InternalAffineGroupScheme C) :
    ∃ S : G.X ⟶ G.X, Δ[G.X] ≫ S ▷ G.X ≫ μ[G.X] = ε[G.X] ≫ η[G.X] :=
  ⟨HopfObj.antipode, HopfObj.antipode_left G.X⟩

/-- Characterisation: the coaction of an object of `Rep(G)` is split by the counit.
Catalogue: qt-def-affine-group-scheme-object. -/
theorem isSplitMono_coact {G : InternalAffineGroupScheme C} (M : G.Comod) :
    IsSplitMono M.coact :=
  IsSplitMono.mk' ⟨M.X ◁ ε[G.X] ≫ (ρ_ M.X).hom, by rw [reassoc_of% M.counit, Iso.inv_hom_id]⟩

/-- Example: the regular representation, `O(G)` coacting on itself by `Δ`, is in `Rep(G)`.
Catalogue: qt-def-affine-group-scheme-object. -/
theorem exists_regular_comod (G : InternalAffineGroupScheme C) : ∃ M : G.Comod, M.X = G.X :=
  ⟨InternalAffineGroupScheme.Comod.mk (G := G) G.X Δ[G.X] (ComonObj.comul_counit G.X)
    (ComonObj.comul_assoc G.X), rfl⟩

variable (V : C) [HasRightDual V]

omit [BraidedCategory C] in
/-- Characterisation (counit of `Δ x = (x ⊗ x) ∘ δ`, every `V`): evaluating the first factor of
`δ` gives the identity, `(ev ⊗ id) ∘ δ = id`, i.e. `Σ_k δ_{ik} f^k ⊗ e_j = f^i ⊗ e_j`; this
fixes the index placement of `δ` beyond rank one (a trace-placement `δ` gives `dim V · id`).
Catalogue: qt-con-gl-v. -/
theorem glComul_counit :
    glComul V ≫ ε_ V Vᘁ ▷ (Vᘁ ⊗ V) ≫ (λ_ (Vᘁ ⊗ V)).hom = 𝟙 _ := by
  have hz : (Vᘁ ◁ η_ V Vᘁ ≫ (α_ Vᘁ V Vᘁ).inv ≫ ε_ V Vᘁ ▷ Vᘁ) ▷ V =
      ((ρ_ Vᘁ).hom ≫ (λ_ Vᘁ).inv) ▷ V := by
    rw [ExactPairing.coevaluation_evaluation]
  calc glComul V ≫ ε_ V Vᘁ ▷ (Vᘁ ⊗ V) ≫ (λ_ (Vᘁ ⊗ V)).hom
      = (Vᘁ ◁ (λ_ V).inv ≫ (α_ Vᘁ (𝟙_ C) V).inv) ≫
          (Vᘁ ◁ η_ V Vᘁ ≫ (α_ Vᘁ V Vᘁ).inv ≫ ε_ V Vᘁ ▷ Vᘁ) ▷ V ≫
          ((α_ (𝟙_ C) Vᘁ V).hom ≫ (λ_ (Vᘁ ⊗ V)).hom) := by
        rw [glComul]
        monoidal
    _ = 𝟙 _ := by
        rw [hz]
        monoidal

omit [BraidedCategory C] in
/-- Characterisation (every `V`): the identity matrix `ev : V* ⊗ V → 𝟙` coacts trivially,
`v ↦ v ⊗ 1` (`e_j ↦ Σ_k e_k ⊗ δ_{kj}`); a trace-placement coaction gives `v ↦ v · dim V`.
Catalogue: qt-con-orthogonal-group-scheme-symplectic-group-scheme. -/
theorem matrixCoaction_evaluation : matrixCoaction V (ε_ V Vᘁ) = (ρ_ V).inv := by
  rw [matrixCoaction, ExactPairing.evaluation_coevaluation, Iso.inv_hom_id_assoc]

/-- Characterisation (factor order of `δ`, every `V`): contracting the middle pair `V ⊗ V*` of
`δ : V* ⊗ V → (V* ⊗ V) ⊗ (V* ⊗ V)` with `β ≫ ev` gives `dim V · id`, where
`dim V = η ≫ β ≫ ε` (`Σ_k (f^i ⊗ e_k) ⊗ (f^k ⊗ e_j) ↦ Σ_k f^k(e_k) f^i ⊗ e_j`); for
`δ^op = P_{12,34} ∘ δ` the middle pair is `e_j ⊗ f^i` and the contraction is `ev` followed by
`(β ∘ coev)`, `f^i ⊗ e_j ↦ δ_ij Σ_k f^k ⊗ e_k`.
Catalogue: qt-con-gl-v. -/
theorem glComul_contract_middle :
    glComul V ≫ (α_ Vᘁ V (Vᘁ ⊗ V)).hom ≫ Vᘁ ◁ (α_ V Vᘁ V).inv ≫
        Vᘁ ◁ (((β_ V Vᘁ).hom ≫ ε_ V Vᘁ) ▷ V) ≫ Vᘁ ◁ (λ_ V).hom =
      (λ_ (Vᘁ ⊗ V)).inv ≫ (η_ V Vᘁ ≫ (β_ V Vᘁ).hom ≫ ε_ V Vᘁ) ▷ (Vᘁ ⊗ V) ≫
        (λ_ (Vᘁ ⊗ V)).hom := by
  set d := η_ V Vᘁ ≫ (β_ V Vᘁ).hom ≫ ε_ V Vᘁ
  have hd : Vᘁ ◁ d = (ρ_ Vᘁ).hom ≫ (λ_ Vᘁ).inv ≫ d ▷ Vᘁ ≫ (λ_ Vᘁ).hom ≫ (ρ_ Vᘁ).inv := by
    have h := BraidedCategory.braiding_naturality_left d Vᘁ
    rw [braiding_tensorUnit_left] at h
    calc Vᘁ ◁ d = ((ρ_ Vᘁ).hom ≫ (λ_ Vᘁ).inv) ≫ ((λ_ Vᘁ).hom ≫ (ρ_ Vᘁ).inv) ≫ Vᘁ ◁ d := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
      _ = _ := by
          rw [← h]
          simp only [Category.assoc]
  calc _ = Vᘁ ◁ (λ_ V).inv ≫ Vᘁ ◁ (d ▷ V) ≫ Vᘁ ◁ (λ_ V).hom := by
        simp only [glComul, d]
        monoidal
    _ = Vᘁ ◁ (λ_ V).inv ≫ (α_ _ _ _).inv ≫ (Vᘁ ◁ d) ▷ V ≫ (α_ _ _ _).hom ≫
          Vᘁ ◁ (λ_ V).hom := by
        monoidal
    _ = _ := by
        rw [hd]
        monoidal

end Schemes

section Points

variable (M : Type u) [CommMonoid M] (a b : M)

/-- The commutative monoid `M` as a commutative monoid object of `Type`. -/
abbrev cm : CommMon (Type u) := CommMonTypeEquivalenceCommMon.inverse.obj (CommMonCat.of M)

/-- `GL(1) = 𝔾_m`: a point `(x, y) = (a, b)` of `GL(𝟙)` with values in a
commutative monoid satisfies the relations iff `ab = 1`.
Catalogue: qt-con-gl-v. -/
theorem glRel_unit_type :
    glRel (𝟙_ (Type u)) (cm M) (TypeCat.ofHom fun _ => a) (TypeCat.ofHom fun _ => b) ↔
      a * b = 1 := by
  constructor
  · rintro ⟨h, -⟩
    exact congrArg (fun f : (𝟙_ (Type u))ᘁ ⊗ 𝟙_ (Type u) ⟶ (cm M).X =>
      f (PUnit.unit, PUnit.unit)) h
  · intro h
    exact ⟨by ext; exact h, by ext; exact h⟩

/-- `O(1) = μ₂`: for any form on `𝟙`, `(a, b)` is a point of the
isometry group iff `ab = 1` and `b = a` (the adjoint of a scalar is itself).
Catalogue: qt-con-orthogonal-group-scheme-symplectic-group-scheme. -/
theorem isometryRel_unit_type (f : 𝟙_ (Type u) ⊗ 𝟙_ (Type u) ⟶ 𝟙_ (Type u)) :
    isometryRel (𝟙_ (Type u)) f (cm M) (TypeCat.ofHom fun _ => a) (TypeCat.ofHom fun _ => b) ↔
      a * b = 1 ∧ b = a := by
  rw [isometryRel, glRel_unit_type]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · exact congrArg (fun g : 𝟙_ (Type u) ⊗ 𝟙_ (Type u) ⟶ 𝟙_ (Type u) ⊗ (cm M).X =>
      (g (PUnit.unit, PUnit.unit)).2) h
  · ext p
    exact h

end Points

section RankTwo

/-- The plane `ℚ²` in `Vec_ℚ` (`ModuleCat ℚ`, where `V` is given an explicit dual). -/
abbrev plane : ModuleCat.{0} ℚ := ModuleCat.of ℚ (Fin 2 → ℚ)

/-- The bilinear map `f ⊗ v ↦ a f₀ v₀ + b f₁ v₁` on `ℚ²`. -/
def diagDot (a b : ℚ) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun f v => a * f 0 * v 0 + b * f 1 * v 1)
    (fun f f' v => by simp only [Pi.add_apply]; ring)
    (fun c f v => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun f v v' => by simp only [Pi.add_apply]; ring)
    (fun c f v => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The canonical element `e₀ ⊗ e₀ + e₁ ⊗ e₁` of `ℚ² ⊗ ℚ²`. -/
def planeCasimir : (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ) :=
  (![1, 0] : Fin 2 → ℚ) ⊗ₜ (![1, 0] : Fin 2 → ℚ) + (![0, 1] : Fin 2 → ℚ) ⊗ₜ ![0, 1]

/-- The coevaluation `1 ↦ e₀ ⊗ e₀ + e₁ ⊗ e₁` of `ℚ²`. -/
def planeCoev : 𝟙_ (ModuleCat.{0} ℚ) ⟶ plane ⊗ plane :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ planeCasimir)

theorem planeCoev_apply (r : 𝟙_ (ModuleCat.{0} ℚ)) :
    planeCoev.hom r = (r : ℚ) • planeCasimir := rfl

/-- The evaluation `f ⊗ v ↦ f₀ v₀ + f₁ v₁` of `ℚ²`. -/
def planeEv : plane ⊗ plane ⟶ 𝟙_ (ModuleCat.{0} ℚ) :=
  ModuleCat.ofHom (TensorProduct.lift (diagDot 1 1))

theorem planeEv_apply (f v : plane) : planeEv.hom (f ⊗ₜ v) = 1 * f 0 * v 0 + 1 * f 1 * v 1 :=
  rfl

theorem vec_two_eq (v : Fin 2 → ℚ) : v = v 0 • (![1, 0] : Fin 2 → ℚ) + v 1 • ![0, 1] := by
  funext i; fin_cases i <;> simp

theorem scalar_tmul_basis (v : Fin 2 → ℚ) :
    (v 0 : ℚ) ⊗ₜ[ℚ] (![1, 0] : Fin 2 → ℚ) + (v 1 : ℚ) ⊗ₜ[ℚ] (![0, 1] : Fin 2 → ℚ) =
      (1 : ℚ) ⊗ₜ[ℚ] v := by
  conv_rhs => rw [vec_two_eq v]
  rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one,
    mul_one]

theorem basis_tmul_scalar (v : Fin 2 → ℚ) :
    (![1, 0] : Fin 2 → ℚ) ⊗ₜ[ℚ] (v 0 : ℚ) + (![0, 1] : Fin 2 → ℚ) ⊗ₜ[ℚ] (v 1 : ℚ) =
      v ⊗ₜ[ℚ] (1 : ℚ) := by
  conv_rhs => rw [vec_two_eq v]
  rw [TensorProduct.add_tmul, TensorProduct.smul_tmul, TensorProduct.smul_tmul, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one]

/-- The exact pairing of `ℚ²` with itself (`V* = ℚ²`, `ev` the dot product). -/
instance planeExactPairing : ExactPairing plane plane where
  coevaluation' := planeCoev
  evaluation' := planeEv
  coevaluation_evaluation' := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun v r => ?_)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_whiskerLeft,
      ModuleCat.hom_whiskerRight, ModuleCat.hom_inv_associator, ModuleCat.hom_hom_rightUnitor,
      ModuleCat.hom_inv_leftUnitor, LinearEquiv.coe_coe, TensorProduct.rid_tmul]
    rw [LinearMap.lTensor_tmul, planeCoev_apply, planeCasimir, TensorProduct.tmul_smul, map_smul,
      map_smul, TensorProduct.tmul_add, map_add, map_add, TensorProduct.assoc_symm_tmul,
      TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      planeEv_apply, planeEv_apply, TensorProduct.lid_symm_apply]
    simpa [← smul_add] using congrArg (fun t => r • t) (scalar_tmul_basis v)
  evaluation_coevaluation' := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun r v => ?_)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_whiskerLeft,
      ModuleCat.hom_whiskerRight, ModuleCat.hom_hom_associator, ModuleCat.hom_hom_leftUnitor,
      ModuleCat.hom_inv_rightUnitor, LinearEquiv.coe_coe, TensorProduct.lid_tmul]
    rw [LinearMap.rTensor_tmul, planeCoev_apply, planeCasimir, ← TensorProduct.smul_tmul',
      map_smul, map_smul, TensorProduct.add_tmul, map_add, map_add, TensorProduct.assoc_tmul,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      planeEv_apply, planeEv_apply, TensorProduct.rid_symm_apply]
    simpa [← smul_add, TensorProduct.smul_tmul'] using
      congrArg (fun t => r • t) (basis_tmul_scalar v)

/-- `ℚ²` is its own right dual. -/
instance planeHasRightDual : HasRightDual plane := ⟨plane⟩

theorem plane_evaluation : ε_ plane planeᘁ = planeEv := rfl

theorem plane_coevaluation : η_ plane planeᘁ = planeCoev := rfl

/-- The diagonal matrix `diag(a, b)` as entries `V* ⊗ V → 𝟙`, `f ⊗ v ↦ a f₀ v₀ + b f₁ v₁`
(`x(f^k ⊗ e_j) = X_kj`). -/
def diagEntries (a b : ℚ) : planeᘁ ⊗ plane ⟶ (CommMon.trivial (ModuleCat.{0} ℚ)).X :=
  ModuleCat.ofHom (TensorProduct.lift (diagDot a b))

theorem diagEntries_apply (a b : ℚ) (f v : Fin 2 → ℚ) :
    (diagEntries a b).hom (f ⊗ₜ v) = a * f 0 * v 0 + b * f 1 * v 1 := rfl

/-- The bilinear map `v ⊗ w ↦ v₀ w₁ + v₁ w₀`. -/
def hyperbolicDot : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun v w => v 0 * w 1 + v 1 * w 0)
    (fun f f' v => by simp only [Pi.add_apply]; ring)
    (fun c f v => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun f v v' => by simp only [Pi.add_apply]; ring)
    (fun c f v => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The hyperbolic (split symmetric) form `b(v, w) = v₀ w₁ + v₁ w₀` on `ℚ²`. -/
def hyperbolicForm : plane ⊗ plane ⟶ 𝟙_ (ModuleCat.{0} ℚ) :=
  ModuleCat.ofHom (TensorProduct.lift hyperbolicDot)

theorem hyperbolicForm_apply (v w : Fin 2 → ℚ) :
    hyperbolicForm.hom (v ⊗ₜ w) = v 0 * w 1 + v 1 * w 0 := rfl

/-- `δ(f ⊗ v) = Σ_k (f ⊗ e_k) ⊗ (e_k ⊗ v)` on `ℚ²`. -/
theorem glComul_plane_apply (f v : Fin 2 → ℚ) :
    (glComul plane).hom (f ⊗ₜ v) =
      (f ⊗ₜ (![1, 0] : Fin 2 → ℚ)) ⊗ₜ ((![1, 0] : Fin 2 → ℚ) ⊗ₜ v) +
        (f ⊗ₜ (![0, 1] : Fin 2 → ℚ)) ⊗ₜ ((![0, 1] : Fin 2 → ℚ) ⊗ₜ v) := by
  simp only [glComul, plane_coevaluation, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_whiskerLeft, ModuleCat.hom_whiskerRight, ModuleCat.hom_hom_associator,
    ModuleCat.hom_inv_associator, ModuleCat.hom_inv_leftUnitor, LinearEquiv.coe_coe]
  rw [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, planeCoev_apply,
    planeCasimir]
  erw [one_smul]
  rw [TensorProduct.add_tmul, map_add, TensorProduct.assoc_tmul, TensorProduct.assoc_tmul,
    TensorProduct.tmul_add, map_add, TensorProduct.assoc_symm_tmul,
    TensorProduct.assoc_symm_tmul]

/-- The coaction of the matrix with entries `x` on `ℚ²`, `v ↦ Σ_k e_k ⊗ x(e_k ⊗ v)`. -/
theorem matrixCoaction_plane_apply {A : ModuleCat.{0} ℚ} (x : planeᘁ ⊗ plane ⟶ A)
    (v : Fin 2 → ℚ) :
    (matrixCoaction plane x).hom v =
      (![1, 0] : Fin 2 → ℚ) ⊗ₜ x.hom ((![1, 0] : Fin 2 → ℚ) ⊗ₜ v) +
        (![0, 1] : Fin 2 → ℚ) ⊗ₜ x.hom ((![0, 1] : Fin 2 → ℚ) ⊗ₜ v) := by
  simp only [matrixCoaction, plane_coevaluation, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_whiskerLeft, ModuleCat.hom_whiskerRight, ModuleCat.hom_hom_associator,
    ModuleCat.hom_inv_leftUnitor, LinearEquiv.coe_coe]
  rw [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, planeCoev_apply, planeCasimir]
  erw [one_smul]
  rw [TensorProduct.add_tmul, map_add, TensorProduct.assoc_tmul, TensorProduct.assoc_tmul,
    map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]

theorem trivial_mul_apply (r s : ℚ) :
    μ[(CommMon.trivial (ModuleCat.{0} ℚ)).X].hom (r ⊗ₜ s) = r * s := rfl

/-- Computation at rank two (`O(V)` beyond rank one): for the hyperbolic plane
`V = ℚ²`, `b(v, w) = v₀ w₁ + v₁ w₀`, with values in `A = ℚ`, the pair `X = diag(2, 1/2)`,
`Y = diag(1/2, 2)` is a point of the isometry group: `XY = YX = 1` and
`b(Yv, w) = b(v, Xw)` (`X` is orthogonal for `b`, `b(Xv, Xw) = b(v, w)`), although `Y ≠ X`. A
relation `b(Yv, w) = b(Xv, w)` (which forces `Y = X`, so `X² = 1`) fails here at `v = e₀`,
`w = e₁`: `1/2 ≠ 2`.
Catalogue: qt-con-orthogonal-group-scheme-symplectic-group-scheme. -/
theorem isometryRel_plane_hyperbolic :
    isometryRel plane hyperbolicForm (CommMon.trivial _) (diagEntries 2 (1 / 2))
      (diagEntries (1 / 2) 2) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ModuleCat.hom_ext (TensorProduct.ext' fun f v => ?_)
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, glComul_plane_apply, ModuleCat.hom_comp,
      LinearMap.comp_apply, map_add, ModuleCat.hom_tensorHom, TensorProduct.map_tmul,
      TensorProduct.map_tmul, diagEntries_apply, diagEntries_apply, diagEntries_apply,
      diagEntries_apply, map_add, trivial_mul_apply, trivial_mul_apply, ModuleCat.hom_comp,
      LinearMap.comp_apply, plane_evaluation, planeEv_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
    rfl
  · refine ModuleCat.hom_ext (TensorProduct.ext' fun f v => ?_)
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, glComul_plane_apply, ModuleCat.hom_comp,
      LinearMap.comp_apply, map_add, ModuleCat.MonoidalCategory.braiding_hom_apply,
      ModuleCat.MonoidalCategory.braiding_hom_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      map_add, ModuleCat.hom_tensorHom, TensorProduct.map_tmul, TensorProduct.map_tmul,
      diagEntries_apply, diagEntries_apply, diagEntries_apply,
      diagEntries_apply, map_add, trivial_mul_apply, trivial_mul_apply, ModuleCat.hom_comp,
      LinearMap.comp_apply, plane_evaluation, planeEv_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
    rfl
  · rw [← cancel_mono (λ_ _).hom]
    refine ModuleCat.hom_ext (TensorProduct.ext' fun v w => ?_)
    simp only [Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_whiskerLeft, ModuleCat.hom_whiskerRight]
    rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, matrixCoaction_plane_apply,
      matrixCoaction_plane_apply, TensorProduct.add_tmul, map_add, map_add, map_add, map_add,
      map_add, TensorProduct.tmul_add, map_add, map_add, map_add]
    simp only [ModuleCat.hom_hom_associator, ModuleCat.hom_inv_associator,
      ModuleCat.hom_hom_leftUnitor, LinearEquiv.coe_coe]
    rw [TensorProduct.assoc_tmul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
      LinearMap.lTensor_tmul, ModuleCat.MonoidalCategory.braiding_hom_apply,
      ModuleCat.MonoidalCategory.braiding_hom_apply,
      TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul,
      TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
      TensorProduct.lid_tmul, hyperbolicForm_apply, hyperbolicForm_apply, hyperbolicForm_apply,
      hyperbolicForm_apply, diagEntries_apply, diagEntries_apply, diagEntries_apply,
      diagEntries_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    change (1 * w 1 + 0 * w 0) * (1 / 2 * 1 * v 0 + 2 * 0 * v 1) +
        (0 * w 1 + 1 * w 0) * (1 / 2 * 0 * v 0 + 2 * 1 * v 1) =
      (v 0 * 0 + v 1 * 1) * (2 * 1 * w 0 + 1 / 2 * 0 * w 1) +
        (v 0 * 1 + v 1 * 0) * (2 * 0 * w 0 + 1 / 2 * 1 * w 1)
    ring

end RankTwo

section Positivity

variable (K : Type u) [Field K]

/-- Test (`Rep(G)` positive, `G` trivial): in `Vec`, `dim V = dim_K V`.
Catalogue: qt-def-positive-symmetric-fusion-category. -/
theorem canonicalDim_fgModuleCat (V : FGModuleCat.{u} K) :
    SymmetricCategory.canonicalDim V = (Module.finrank K V : K) • 𝟙 (𝟙_ (FGModuleCat.{u} K)) := by
  have hη : (η_ V Vᘁ).hom.hom (1 : K) = ∑ i : Module.Basis.ofVectorSpaceIndex K V,
      (Module.Basis.ofVectorSpace K V) i ⊗ₜ[K] (Module.Basis.ofVectorSpace K V).coord i :=
    FGModuleCat.FGModuleCatCoevaluation_apply_one K V
  have hterm : ∀ i, (ε_ V Vᘁ).hom.hom ((β_ V Vᘁ).hom.hom
      ((Module.Basis.ofVectorSpace K V) i ⊗ₜ[K] (Module.Basis.ofVectorSpace K V).coord i)) = 1 :=
    fun i => by
      change contractLeft K V ((Module.Basis.ofVectorSpace K V).coord i ⊗ₜ
        (Module.Basis.ofVectorSpace K V) i) = 1
      rw [contractLeft_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_same]
  refine InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext_ring ?_))
  change (ε_ V Vᘁ).hom.hom ((β_ V Vᘁ).hom.hom ((η_ V Vᘁ).hom.hom 1)) =
    (Module.finrank K V : K) • (1 : K)
  erw [hη, map_sum, map_sum]
  erw [Finset.sum_congr rfl fun i _ => hterm i]
  simp [Module.finrank_eq_card_basis (Module.Basis.ofVectorSpace K V)]

/-- `Vec` (`Rep` of the trivial group) has non-negative integer dimensions.
Catalogue: qt-def-positive-symmetric-fusion-category. -/
theorem hasNatDims_fgModuleCat : SymmetricCategory.HasNatDims K (FGModuleCat.{u} K) :=
  fun V => ⟨_, canonicalDim_fgModuleCat K V⟩

variable (G : Type u) [Group G]

/-- The comparison `Vᘁ.V ≅ V.Vᘁ` through which `Action` transports right duals. -/
def fdRepDualComparison (V : FDRep K G) : V.Vᘁ ≅ V.Vᘁ :=
  (((Action.functorCategoryEquivalence (FGModuleCat K) G).toAdjunction.toEquivalence.counitIso.app
    ((Action.functorCategoryEquivalence (FGModuleCat K) G).functor.obj V)ᘁ).app
      (SingleObj.star G)).symm

/-- The coevaluation of `V` in `Rep(G)` is that of `V.V` in `Vec`, up to the comparison. -/
theorem fdRep_coevaluation_hom (V : FDRep K G) :
    (η_ V Vᘁ).hom = η_ V.V V.Vᘁ ≫ V.V ◁ (fdRepDualComparison K G V).hom := by
  change ((Action.functorCategoryEquivalence (FGModuleCat K) G).functor.map (η_ V Vᘁ)).app
    (SingleObj.star G) = _
  erw [Functor.map_preimage]
  change 𝟙 _ ≫ (η_ V.V V.Vᘁ ≫ V.V ◁ (fdRepDualComparison K G V).hom) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

/-- The evaluation of `V` in `Rep(G)` is that of `V.V` in `Vec`, up to the comparison. -/
theorem fdRep_evaluation_hom (V : FDRep K G) :
    (ε_ V Vᘁ).hom = (fdRepDualComparison K G V).inv ▷ V.V ≫ ε_ V.V V.Vᘁ := by
  change ((Action.functorCategoryEquivalence (FGModuleCat K) G).functor.map (ε_ V Vᘁ)).app
    (SingleObj.star G) = _
  erw [Functor.map_preimage]
  change 𝟙 _ ≫ ((fdRepDualComparison K G V).inv ▷ V.V ≫ ε_ V.V V.Vᘁ) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

/-- Test (`Rep(G)` positive, any group `G`, in particular finite `G`): in `Rep(G)` the canonical
dimension of `V` is `dim_K V`.
Catalogue: qt-def-positive-symmetric-fusion-category. -/
theorem canonicalDim_fdRep (V : FDRep K G) :
    SymmetricCategory.canonicalDim V = (Module.finrank K V : K) • 𝟙 (𝟙_ (FDRep K G)) := by
  refine Action.Hom.ext ?_
  change (η_ V Vᘁ).hom ≫ (β_ V.V V.Vᘁ).hom ≫ (ε_ V Vᘁ).hom = _
  rw [fdRep_coevaluation_hom, fdRep_evaluation_hom]
  change (η_ V.V V.Vᘁ ≫ V.V ◁ (fdRepDualComparison K G V).hom) ≫ (β_ V.V V.Vᘁ).hom ≫
    (fdRepDualComparison K G V).inv ▷ V.V ≫ ε_ V.V V.Vᘁ = _
  rw [Category.assoc, BraidedCategory.braiding_naturality_right_assoc,
    ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  exact (canonicalDim_fgModuleCat K V.V).trans rfl

/-- `Rep(G)` has non-negative integer dimensions, for every group `G` (the source states
it for finite `G`).
Catalogue: qt-def-positive-symmetric-fusion-category. -/
theorem hasNatDims_fdRep : SymmetricCategory.HasNatDims K (FDRep K G) :=
  fun V => ⟨_, canonicalDim_fdRep K G V⟩

/-- Example at a nontrivial group: `Rep_ℚ(ℤ/2)` has non-negative integer dimensions (the sign
representation has dimension `1`, not `-1`, for the symmetric structure of `Rep`).
Catalogue: qt-def-positive-symmetric-fusion-category. -/
theorem hasNatDims_fdRep_zmodTwo :
    SymmetricCategory.HasNatDims ℚ (FDRep ℚ (Multiplicative (ZMod 2))) :=
  hasNatDims_fdRep ℚ _

/-- Non-instance: a symmetric category over a field of characteristic `0` with an object of
canonical dimension `-1` (the odd line of `sVec`) does not have natural-number dimensions,
unless `𝟙 = 0`.
Catalogue: qt-def-positive-symmetric-fusion-category. -/
theorem not_hasNatDims_of_canonicalDim_eq_neg_one [CharZero K] {D : Type*} [Category D]
    [Preadditive D] [Linear K D] [MonoidalCategory D] [SymmetricCategory D]
    [RightRigidCategory D] (X : D) (hX : SymmetricCategory.canonicalDim X = -𝟙 (𝟙_ D))
    (h1 : 𝟙 (𝟙_ D) ≠ 0) : ¬ SymmetricCategory.HasNatDims K D := by
  intro h
  obtain ⟨n, hn⟩ := h X
  have h0 : ((n : K) + 1) • 𝟙 (𝟙_ D) = 0 := by
    rw [add_smul, one_smul, ← hn, hX, neg_add_cancel]
  exact h1 ((smul_eq_zero_iff_right (Nat.cast_add_one_ne_zero n)).1 h0)

end Positivity

section Jacobi

variable (k : Type w) [Field k]

/-- The elementary matrix `E_{cd}` with `k` in place `(c, d)` and `0` elsewhere. -/
def elementary (c d : ℕ) : ℕ × ℕ → ModuleCat.{w} k := fun p =>
  if p = (c, d) then ModuleCat.of k k else ModuleCat.of k PUnit

/-- `E_{cd}` vanishes off `(c, d)`. -/
theorem subsingleton_elementary {c d : ℕ} (p : ℕ × ℕ) (h : p ≠ (c, d)) :
    Subsingleton (elementary k c d p) := by
  unfold elementary; rw [if_neg h]; infer_instance

/-- Degenerate: the unit object `1_{ij} = k δ_{ij}` is a Jacobi matrix (one nonzero diagonal).
Catalogue: qt-con-category-of-jacobi-matrices-of-vector-spaces. -/
theorem isJacobiMatrix_unitObj : IsJacobiMatrix k (JacobiMatrixCat.unitObj k) := by
  refine ⟨fun p => ?_, 0, fun i j h => ?_⟩
  · unfold JacobiMatrixCat.unitObj
    by_cases hp : p.1 = p.2
    · rw [if_pos hp]; infer_instance
    · rw [if_neg hp]
      infer_instance
  · unfold JacobiMatrixCat.unitObj
    rw [if_neg (show ¬ (i, j).1 = (i, j).2 by dsimp only; omega)]
    infer_instance

/-- Non-instance: the constant matrix `V_{ij} = k` has infinitely many nonzero diagonals.
Catalogue: qt-con-category-of-jacobi-matrices-of-vector-spaces. -/
theorem not_isJacobiMatrix_const : ¬ IsJacobiMatrix k (fun _ => ModuleCat.of k k) := by
  rintro ⟨-, N, hN⟩
  exact zero_ne_one (@Subsingleton.elim k (hN 0 (N + 1) (Or.inl (by omega))) 0 1)

/-- Characterisation: `E_{12} ⊗ E_{01} = 0`, the order of the matrix product `(V ⊗ W)_{il} =
⊕_j V_{ij} ⊗ W_{jl}` (whereas `E_{01} ⊗ E_{12} = E_{02}`).
Catalogue: qt-con-category-of-jacobi-matrices-of-vector-spaces. -/
theorem tensorObj_elementary_eq_zero (p : ℕ × ℕ) :
    Subsingleton (JacobiMatrixCat.tensorObj k (elementary k 1 2) (elementary k 0 1) p) := by
  obtain ⟨i, l⟩ := p
  have : ∀ j, Subsingleton (elementary k 1 2 (i, j) ⊗[k] elementary k 0 1 (j, l)) := by
    intro j
    by_cases h : (i, j) = (1, 2)
    · have := subsingleton_elementary k (j, l) (c := 0) (d := 1) (by simp_all)
      infer_instance
    · have := subsingleton_elementary k (i, j) h
      infer_instance
  change Subsingleton (DirectSum ℕ fun j => elementary k 1 2 (i, j) ⊗[k] elementary k 0 1 (j, l))
  infer_instance

/-- Characterisation: `(E_{01})*` vanishes at `(0, 1)` (it is `E_{10}`): the dual transposes.
Catalogue: qt-con-category-of-jacobi-matrices-of-vector-spaces. -/
theorem dualObj_elementary :
    Subsingleton (JacobiMatrixCat.dualObj k (elementary k 0 1) (0, 1)) := by
  change Subsingleton (Module.Dual k (elementary k 0 1 (1, 0)))
  have := subsingleton_elementary k (1, 0) (c := 0) (d := 1) (by simp)
  exact ⟨fun f g => LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩

/-- Characterisation: at `(0, 0)`, `ev_𝟙 : 𝟙* ⊗ 𝟙 → 𝟙` sends `id ⊗ 1` in the summand
`𝟙*_{00} ⊗ 𝟙_{00} = k* ⊗ k` to `1`, the canonical contraction (read in `𝟙_{00} = k`).
Catalogue: qt-con-category-of-jacobi-matrices-of-vector-spaces. -/
theorem ev_unit_apply :
    ((JacobiMatrixCat.ev (JacobiMatrixCat.unit k)).hom (0, 0) ≫
        eqToHom (if_pos rfl : JacobiMatrixCat.unitObj k (0, 0) = ModuleCat.of k k)).hom
      (DirectSum.lof k ℕ (fun j => JacobiMatrixCat.dualObj k (JacobiMatrixCat.unitObj k) (0, j)
        ⊗[k] JacobiMatrixCat.unitObj k (j, 0)) 0 ((LinearMap.id : Module.Dual k k) ⊗ₜ[k] (1 : k))) =
      (1 : k) := by
  simp only [JacobiMatrixCat.ev, ObjectProperty.homMk_hom, dif_pos]
  erw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  erw [ModuleCat.hom_ofHom, DirectSum.toModule_lof]
  have key : ∀ (A : ModuleCat.{w} k) (q : A = A) (f : Module.Dual k A) (a : A),
      (contractLeft k A ∘ₗ TensorProduct.map LinearMap.id (eqToHom q).hom) (f ⊗ₜ a) = f a := by
    intro A q f a
    rw [eqToHom_refl, ModuleCat.hom_id, TensorProduct.map_id, LinearMap.comp_id,
      contractLeft_apply]
  exact (key _ _ _ _).trans (LinearMap.id_apply _)

/-- Characterisation: at `(0, 0)`, `coev_𝟙 : 𝟙 → 𝟙 ⊗ 𝟙*` sends `1 ∈ 𝟙_{00} = k` to the canonical
element of the summand `𝟙_{00} ⊗ 𝟙*_{00} = k ⊗ k*`, whose contraction is `dim k = 1`.
Catalogue: qt-con-category-of-jacobi-matrices-of-vector-spaces. -/
theorem coev_unit_apply :
    contractRight k k (DirectSum.component k ℕ (fun j => JacobiMatrixCat.unitObj k (0, j) ⊗[k]
        Module.Dual k (JacobiMatrixCat.unitObj k (0, j))) 0
      ((eqToHom (if_pos rfl : JacobiMatrixCat.unitObj k (0, 0) = ModuleCat.of k k).symm ≫
        (JacobiMatrixCat.coev (JacobiMatrixCat.unit k)).hom (0, 0)).hom (1 : k))) = (1 : k) := by
  simp only [JacobiMatrixCat.coev, ObjectProperty.homMk_hom, dif_pos]
  erw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  erw [ModuleCat.hom_ofHom, LinearMap.sum_apply, map_sum, Finset.sum_eq_single 0
    (fun j _ hj => by erw [LinearMap.comp_apply, DirectSum.component.of, dif_neg hj])
    (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos _)) h)]
  erw [LinearMap.comp_apply, DirectSum.component.lof_self, LinearMap.comp_apply, eqToHom_refl,
    ModuleCat.hom_id]
  have key : ∀ (A : Type w) [AddCommGroup A] [Module k A] [FiniteDimensional k A],
      contractRight k A (coevaluation k A (1 : k)) = (Module.finrank k A : k) := by
    intro A _ _ _
    rw [coevaluation_apply_one, map_sum,
      Module.finrank_eq_card_basis (Module.Basis.ofVectorSpace k A), ← Finset.card_univ,
      Finset.cast_card]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [contractRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same]
  rw [TensorProduct.map_id, LinearMap.id_apply]
  exact (key _).trans (by erw [Module.finrank_self, Nat.cast_one])

/-- Characterisation: the tensor product of identity morphisms is the identity,
`(𝟙 ⊗ 𝟙)_{il} = ⊕_j id ⊗ id = id` (so `tensorHom` is not `0` on nonzero objects).
Catalogue: qt-con-category-of-jacobi-matrices-of-vector-spaces. -/
theorem tensorHom_id_id (V W : JacobiMatrixCat k) :
    JacobiMatrixCat.tensorHom (𝟙 V) (𝟙 W) = 𝟙 (JacobiMatrixCat.tensor V W) := by
  refine InducedCategory.hom_ext (funext fun p => ModuleCat.hom_ext ?_)
  change DirectSum.lmap (fun j => TensorProduct.map LinearMap.id LinearMap.id) = LinearMap.id
  simp only [TensorProduct.map_id, DirectSum.lmap_id]

end Jacobi

section RMatrix

variable (k : Type w) [Field k] [Invertible (2 : k)] {G : Type u} [Group G]

open MonoidAlgebra

/-- Degenerate: `R_1 = 1 ⊗ 1`, so `Rep(kG, R_1) = Rep(G)` with the trivial symmetry.
Catalogue: qt-con-triangular-structure-r-z-on-a-group-algebra-and-its-twists. -/
theorem centralInvolutionRMatrix_one :
    centralInvolutionRMatrix k (1 : G) (Subgroup.one_mem _) (one_pow 2) = 1 := by
  rw [centralInvolutionRMatrix, map_one, Algebra.TensorProduct.one_def, add_sub_cancel_right,
    ← two_smul k, smul_smul, invOf_mul_self, one_smul]

/-- Characterisation: `R_z` is triangular, `(R_z)₂₁ R_z = 1`.
Catalogue: qt-con-triangular-structure-r-z-on-a-group-algebra-and-its-twists. -/
theorem centralInvolutionRMatrix_triangular (z : G) (hz : z ∈ Subgroup.center G)
    (hz2 : z ^ 2 = 1) :
    Algebra.TensorProduct.comm k _ _ (centralInvolutionRMatrix k z hz hz2) *
      centralInvolutionRMatrix k z hz hz2 = 1 := by
  have hZ : of k G z * of k G z = 1 := by rw [← map_mul, ← pow_two, hz2, map_one]
  have h2 : (⅟2 : k) * ⅟2 * 4 = 1 := by
    rw [show (4 : k) = 2 * 2 by norm_num, mul_mul_mul_comm, invOf_mul_self, one_mul]
  simp only [centralInvolutionRMatrix, map_smul, map_sub, map_add,
    Algebra.TensorProduct.comm_tmul, smul_mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hZ, Algebra.TensorProduct.one_def]
  linear_combination (norm := module) h2 • ((1 : MonoidAlgebra k G) ⊗ₜ[k] (1 : MonoidAlgebra k G))

/-- The unit `J = g ⊗ 1` of `kG ⊗ kG`. -/
def leftUnit (g : G) : (MonoidAlgebra k G ⊗[k] MonoidAlgebra k G)ˣ where
  val := of k G g ⊗ₜ 1
  inv := of k G g⁻¹ ⊗ₜ 1
  val_inv := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, mul_inv_cancel, map_one, one_mul,
      Algebra.TensorProduct.one_def]
  inv_val := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, inv_mul_cancel, map_one, one_mul,
      Algebra.TensorProduct.one_def]

/-- Characterisation: twisting `R_1 = 1` by `J = g ⊗ 1` gives `J₂₁⁻¹ J = g ⊗ g⁻¹`.
Catalogue: qt-con-triangular-structure-r-z-on-a-group-algebra-and-its-twists. -/
theorem twistedCentralInvolutionRMatrix_leftUnit (g : G) :
    twistedCentralInvolutionRMatrix k (1 : G) (Subgroup.one_mem _) (one_pow 2) (leftUnit k g) =
      of k G g ⊗ₜ of k G g⁻¹ := by
  rw [twistedCentralInvolutionRMatrix, centralInvolutionRMatrix_one, mul_one]
  change Algebra.TensorProduct.comm k _ _ (of k G g⁻¹ ⊗ₜ 1) * (of k G g ⊗ₜ 1) = _
  rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

section Sign

open Multiplicative

/-- Every element of `ℤ/2` is `1` or the generator. -/
theorem zmodTwo_cases (a : Multiplicative (ZMod 2)) : a = 1 ∨ a = ofAdd 1 := by
  revert a; decide

/-- The generator of `ℤ/2` is not `1`. -/
theorem zmodTwo_gen_ne_one : (ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide

/-- The generator of `ℤ/2` squares to `1`. -/
theorem zmodTwo_gen_mul_gen : (ofAdd 1 : Multiplicative (ZMod 2)) * ofAdd 1 = 1 := by decide

/-- The sign character of `ℤ/2`. -/
def signHom : Multiplicative (ZMod 2) →* ℚ where
  toFun g := if g = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl <;>
      simp [zmodTwo_gen_mul_gen]

/-- The sign character as an algebra map `ℚ[ℤ/2] → ℚ`. -/
def sign : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ (Multiplicative (ZMod 2)) signHom

/-- The generator of `ℤ/2` is central. -/
theorem hz : (ofAdd 1 : Multiplicative (ZMod 2)) ∈ Subgroup.center (Multiplicative (ZMod 2)) :=
  Subgroup.mem_center_iff.2 fun _ => mul_comm _ _

/-- The generator of `ℤ/2` has square `1`. -/
theorem hz2 : (ofAdd 1 : Multiplicative (ZMod 2)) ^ 2 = 1 := by decide

/-- `2` is invertible in `ℚ`. -/
local instance : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero

/-- Characterisation at a nontrivial `z`: for `G = ℤ/2`, `z` the generator and `χ` the sign
character, `(χ ⊗ χ)(R_z) = -1`, so on the odd line of `Rep(G, z)` the symmetry `τ ∘ R_z` is `-τ`.
Catalogue: qt-con-triangular-structure-r-z-on-a-group-algebra-and-its-twists. -/
theorem centralInvolutionRMatrix_sign :
    Algebra.TensorProduct.productMap sign sign
      (centralInvolutionRMatrix ℚ (ofAdd 1 : Multiplicative (ZMod 2)) hz hz2) = -1 := by
  simp only [centralInvolutionRMatrix, map_smul, map_sub, map_add,
    Algebra.TensorProduct.productMap_apply_tmul, map_one, sign, MonoidAlgebra.lift_of]
  simp [signHom, invOf_eq_inv]
  norm_num

end Sign

end RMatrix

section Models

section Hopf

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]

/-- The algebra structure of `A` as a monoid object of `ModuleCat R`. -/
instance laurentMonObj : MonObj (ModuleCat.of R A) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of R A)

/-- The coalgebra structure of `A` as a comonoid object of `ModuleCat R`. -/
instance hopfComonObj : ComonObj (ModuleCat.of R A) where
  counit := ModuleCat.ofHom Coalgebra.counit
  comul := ModuleCat.ofHom Coalgebra.comul
  counit_comul := ModuleCat.hom_ext <| by simpa using! Coalgebra.rTensor_counit_comp_comul
  comul_counit := ModuleCat.hom_ext <| by simpa using! Coalgebra.lTensor_counit_comp_comul
  comul_assoc := ModuleCat.hom_ext Coalgebra.coassoc.symm

/-- `(m ⊗ m) ∘ (1 ⊗ τ ⊗ 1)` is the multiplication of the algebra `A ⊗ A`. -/
theorem map_mul'_tensorTensorTensorComm (x y : A ⊗[R] A) :
    TensorProduct.map (LinearMap.mul' R A) (LinearMap.mul' R A)
      (TensorProduct.tensorTensorTensorComm R A A A A (x ⊗ₜ y)) = x * y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [TensorProduct.add_tmul, add_mul, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp [TensorProduct.tmul_add, mul_add, hy, hy']
    | tmul c d => simp

/-- A bialgebra is a bimonoid object of `ModuleCat R`. -/
instance hopfBimonObj : BimonObj (ModuleCat.of R A) where
  mul_comul := by
    rw [ModuleCat.MonoidalCategory.tensorμ_eq_tensorTensorTensorComm]
    refine ModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
    change Coalgebra.comul (a * b) = TensorProduct.map (LinearMap.mul' R A) (LinearMap.mul' R A)
      (TensorProduct.tensorTensorTensorComm R A A A A
        (Coalgebra.comul a ⊗ₜ Coalgebra.comul b))
    rw [map_mul'_tensorTensorTensorComm, Bialgebra.comul_mul]
  one_comul := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change Coalgebra.comul (algebraMap R A 1) = algebraMap R A 1 ⊗ₜ algebraMap R A 1
    simp [Algebra.TensorProduct.one_def]
  mul_counit := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
    change Coalgebra.counit (a * b) = Coalgebra.counit (R := R) a * Coalgebra.counit b
    exact Bialgebra.counit_mul a b
  one_counit := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change Coalgebra.counit (algebraMap R A 1) = (1 : R)
    simp

/-- A Hopf algebra is a Hopf object of `ModuleCat R`. -/
instance hopfHopfObj : HopfObj (ModuleCat.of R A) where
  antipode := ModuleCat.ofHom (HopfAlgebra.antipode R)
  antipode_left := ModuleCat.hom_ext HopfAlgebra.mul_antipode_rTensor_comul
  antipode_right := ModuleCat.hom_ext HopfAlgebra.mul_antipode_lTensor_comul

/-- A commutative algebra is a commutative monoid object of `ModuleCat R`. -/
instance hopfIsCommMonObj : IsCommMonObj (ModuleCat.of R A) where
  mul_comm := ModuleCat.hom_ext (TensorProduct.ext' fun a b => mul_comm b a)

end Hopf

section MultiplicativeGroup

open LaurentPolynomial

/-- Example: the multiplicative group `𝔾_m` over `ℚ` as an affine group scheme in `Vec`:
`O(𝔾_m) = ℚ[T, T⁻¹]` with `Δ T = T ⊗ T`, `ε T = 1`, `S T = T⁻¹`. -/
def multiplicativeGroup : InternalAffineGroupScheme (ModuleCat.{0} ℚ) where
  X := ModuleCat.of ℚ ℚ[T;T⁻¹]

/-- The coaction `r ↦ r ⊗ T` of the weight-one character of `𝔾_m`. -/
def weightOneCoaction : ℚ →ₗ[ℚ] ℚ ⊗[ℚ] ℚ[T;T⁻¹] :=
  (TensorProduct.mk ℚ ℚ ℚ[T;T⁻¹]).flip (T 1)

/-- Example: the weight-one character `ℚ(1)` of `𝔾_m` (the defining representation of
`GL₁ = 𝔾_m`), `ρ(r) = r ⊗ T`, an object of `Rep(𝔾_m)`. -/
def weightOneCharacter : multiplicativeGroup.Comod where
  X := ModuleCat.of ℚ ℚ
  coact := ModuleCat.ofHom weightOneCoaction
  counit := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change (1 : ℚ) ⊗ₜ[ℚ] Coalgebra.counit (R := ℚ) (T 1 : ℚ[T;T⁻¹]) = (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)
    rw [counit_T]
  coassoc := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change (1 : ℚ) ⊗ₜ[ℚ] Coalgebra.comul (R := ℚ) (T 1 : ℚ[T;T⁻¹]) =
      (1 : ℚ) ⊗ₜ[ℚ] ((T 1 : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] (T 1 : ℚ[T;T⁻¹]))
    rw [comul_T]

/-- The regular representation of `𝔾_m`: `ℚ[T, T⁻¹]` coacting on itself by `Δ`. -/
def regularComod : multiplicativeGroup.Comod where
  X := multiplicativeGroup.X
  coact := Δ[multiplicativeGroup.X]
  counit := ComonObj.comul_counit _
  coassoc := ComonObj.comul_assoc _

/-- Example: the embedding `ℚ(1) → ℚ[T, T⁻¹]`, `r ↦ r T`, of the weight-one character into the
regular representation of `𝔾_m`, a morphism of `Rep(𝔾_m)`. -/
def weightOneToRegular : InternalAffineGroupScheme.Comod.Hom weightOneCharacter regularComod where
  hom := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ℚ[T;T⁻¹] (T 1))
  comm := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change Coalgebra.comul (R := ℚ) ((1 : ℚ) • (T 1 : ℚ[T;T⁻¹])) =
      ((1 : ℚ) • (T 1 : ℚ[T;T⁻¹])) ⊗ₜ[ℚ] (T 1 : ℚ[T;T⁻¹])
    rw [one_smul, comul_T]

/-- Characterisation (tensor product in `Rep(G)`): `ℚ(1) ⊗ ℚ(1) = ℚ(2)`, the coaction of the tensor
product of two weight-one characters of `𝔾_m` is `r ⊗ s ↦ (r ⊗ s) ⊗ T²` (the coactions are
multiplied in `O(𝔾_m)`).
Catalogue: qt-def-affine-group-scheme-object. -/
theorem tensorObj_weightOneCharacter_coact (r s : ℚ) :
    (InternalAffineGroupScheme.Comod.tensorObj weightOneCharacter weightOneCharacter).coact.hom
      (r ⊗ₜ s) = (r ⊗ₜ[ℚ] s) ⊗ₜ[ℚ] (T 2 : ℚ[T;T⁻¹]) := by
  change ((weightOneCharacter.coact ⊗ₘ weightOneCharacter.coact) ≫
    tensorμ _ _ _ _ ≫ _ ◁ μ[multiplicativeGroup.X]).hom (r ⊗ₜ s) = _
  rw [ModuleCat.MonoidalCategory.tensorμ_eq_tensorTensorTensorComm]
  change (r ⊗ₜ[ℚ] s) ⊗ₜ[ℚ] ((T 1 : ℚ[T;T⁻¹]) * T 1) = _
  rw [← T_add]
  rfl

/-- Characterisation (unit of `Rep(G)`): the unit comodule of `𝔾_m` is the trivial representation
`ℚ`, with coaction `r ↦ r ⊗ 1` through the unit of `O(𝔾_m)` (not the regular comodule `Δ`).
Catalogue: qt-def-affine-group-scheme-object. -/
theorem tensorUnit_multiplicativeGroup_coact (r : ℚ) :
    (InternalAffineGroupScheme.Comod.tensorUnit multiplicativeGroup).coact.hom r =
      r ⊗ₜ[ℚ] (1 : ℚ[T;T⁻¹]) := by
  change r ⊗ₜ[ℚ] (algebraMap ℚ ℚ[T;T⁻¹] 1) = _
  rw [map_one]

/-- The monomials `T⁰ = 1` and `T¹` of `ℚ[T, T⁻¹]` are distinct. -/
theorem T_zero_ne_T_one : (T 0 : ℚ[T;T⁻¹]) ≠ T 1 := fun e => by
  unfold T at e
  exact absurd ((AddMonoidAlgebra.single_left_inj one_ne_zero).1 e) (by decide)

/-- Characterisation (morphisms of `Rep(G)`): `Hom(ℚ(1), 𝟙) = 0` in `Rep(𝔾_m)`, every comodule
map from the weight-one character to the trivial representation is zero (a map commuting with
the coactions `r ↦ r ⊗ T` and `r ↦ r ⊗ 1`).
Catalogue: qt-def-affine-group-scheme-object. -/
theorem hom_weightOneCharacter_tensorUnit_eq_zero
    (f : weightOneCharacter ⟶ InternalAffineGroupScheme.Comod.tensorUnit multiplicativeGroup) :
    f.hom = 0 := by
  have h0 := congrArg (fun g => g.hom (1 : ℚ)) f.comm
  have h1 := tensorUnit_multiplicativeGroup_coact
    (f.hom.hom (show weightOneCharacter.X from (1 : ℚ)))
  have h : (f.hom.hom (show weightOneCharacter.X from (1 : ℚ)) : ℚ) ⊗ₜ[ℚ] (1 : ℚ[T;T⁻¹]) =
      (f.hom.hom (show weightOneCharacter.X from (1 : ℚ)) : ℚ) ⊗ₜ[ℚ] (T 1 : ℚ[T;T⁻¹]) :=
    h1.symm.trans h0
  have key : ∀ c : ℚ, c ⊗ₜ[ℚ] (1 : ℚ[T;T⁻¹]) = c ⊗ₜ[ℚ] (T 1 : ℚ[T;T⁻¹]) → c = 0 := by
    intro c hc
    have h2 := congrArg (TensorProduct.lid ℚ ℚ[T;T⁻¹]) hc
    rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, ← sub_eq_zero, ← smul_sub,
      smul_eq_zero] at h2
    exact h2.resolve_right fun h3 => T_zero_ne_T_one (by rw [T_zero]; exact sub_eq_zero.1 h3)
  exact ModuleCat.hom_ext (LinearMap.ext_ring (key _ h))

/-- Characterisation (coassociativity in `Rep(𝔾_m)`): if a vector `m` of a comodule is an
eigenvector of the coaction, `ρ(m) = m ⊗ p`, then `m = 0` or its eigenvalue `p` is grouplike,
`Δ p = p ⊗ p`.
Catalogue: qt-def-affine-group-scheme-object. -/
theorem comod_eigenvalue_grouplike (M : multiplicativeGroup.Comod) (m : M.X)
    (p : ℚ[T;T⁻¹]) (h : M.coact.hom m = m ⊗ₜ[ℚ] p) :
    m = 0 ∨ Coalgebra.comul (R := ℚ) p = p ⊗ₜ[ℚ] p := by
  have hc := congrArg (fun g => g.hom m) M.coassoc
  change (M.X ◁ Δ[multiplicativeGroup.X]).hom (M.coact.hom m) =
    (α_ M.X multiplicativeGroup.X multiplicativeGroup.X).hom.hom
      ((M.coact ▷ multiplicativeGroup.X).hom (M.coact.hom m)) at hc
  rw [h] at hc
  change m ⊗ₜ[ℚ] Coalgebra.comul (R := ℚ) p =
    (α_ M.X multiplicativeGroup.X multiplicativeGroup.X).hom.hom
      ((M.coact.hom m) ⊗ₜ[ℚ] p) at hc
  rw [h] at hc
  change m ⊗ₜ[ℚ] Coalgebra.comul (R := ℚ) p = m ⊗ₜ[ℚ] (p ⊗ₜ[ℚ] p) at hc
  by_cases hm : m = 0
  · exact Or.inl hm
  right
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ M.X, φ m ≠ 0 := by
    by_contra! H
    exact hm ((Module.forall_dual_apply_eq_zero_iff ℚ m).1 H)
  have h2 := congrArg (fun t => TensorProduct.lid ℚ _ (LinearMap.rTensor _ φ t)) hc
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h2
  exact smul_right_injective _ hφ h2

end MultiplicativeGroup

section GeneralLinear

open LaurentPolynomial
open scoped ModuleCat.MonModuleEquivalenceAlgebra

/-- `O(𝔾_m) = ℚ[T, T⁻¹]` as a commutative algebra in `Vec`. -/
abbrev laurentAlgebra : CommMon (ModuleCat.{0} ℚ) := ⟨ModuleCat.of ℚ ℚ[T;T⁻¹]⟩

/-- The object `𝟙* ⊗ 𝟙 = ℚ ⊗ ℚ` carrying the entries of a `1 × 1` matrix. -/
abbrev unitPair : ModuleCat.{0} ℚ := (𝟙_ (ModuleCat.{0} ℚ))ᘁ ⊗ 𝟙_ (ModuleCat.{0} ℚ)

/-- The element `1 ⊗ 1` of `𝟙* ⊗ 𝟙 = ℚ ⊗ ℚ`. -/
def oneTmulOne : unitPair :=
  (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)

/-- A morphism out of `𝟙* ⊗ 𝟙` is determined by its value at `1 ⊗ 1`. -/
theorem hom_ext_unit {M : ModuleCat.{0} ℚ}
    {f g : (𝟙_ (ModuleCat.{0} ℚ))ᘁ ⊗ 𝟙_ (ModuleCat.{0} ℚ) ⟶ M}
    (h : f.hom oneTmulOne = g.hom oneTmulOne) : f = g :=
  ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext_ring (LinearMap.ext_ring h)))

/-- The entry `𝟙* ⊗ 𝟙 → ℚ[T, T⁻¹]`, `r ⊗ s ↦ rs p`. -/
def entry (p : ℚ[T;T⁻¹]) : (𝟙_ (ModuleCat.{0} ℚ))ᘁ ⊗ 𝟙_ (ModuleCat.{0} ℚ) ⟶ laurentAlgebra.X :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ℚ[T;T⁻¹] p ∘ₗ LinearMap.mul' ℚ ℚ)

theorem entry_apply (p : ℚ[T;T⁻¹]) : (entry p).hom oneTmulOne = p := by
  change ((1 : ℚ) * 1) • p = p
  rw [mul_one, one_smul]

/-- The relations of `GL(𝟙)` on `x, y` say `xy = 1` in the ring `B`. -/
theorem glRel_unit_iff (B : CommMon (ModuleCat.{0} ℚ))
    (x y : (𝟙_ (ModuleCat.{0} ℚ))ᘁ ⊗ 𝟙_ (ModuleCat.{0} ℚ) ⟶ B.X) :
    glRel (𝟙_ (ModuleCat.{0} ℚ)) B x y ↔ x.hom oneTmulOne * y.hom oneTmulOne = 1 := by
  have hone : (ε_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))ᘁ ≫ η[B.X]).hom oneTmulOne =
      (1 : B.X) := by
    change η[B.X].hom ((1 : ℚ) • (1 : ℚ)) = η[B.X].hom 1
    rw [one_smul]
  constructor
  · rintro ⟨h, -⟩
    rw [← hone]
    exact congrArg (fun f => f.hom oneTmulOne) h
  · intro h
    refine ⟨hom_ext_unit ?_, hom_ext_unit ?_⟩ <;> rw [hone] <;> exact h

/-- The algebra map `ℚ[T, T⁻¹] → B`, `T ↦ u`. -/
def laurentLift (B : CommMon (ModuleCat.{0} ℚ)) (u : (B.X : Type)ˣ) : ℚ[T;T⁻¹] →ₐ[ℚ] B.X :=
  AddMonoidAlgebra.lift ℚ B.X ℤ ((Units.coeHom B.X).comp (zpowersHom (B.X : Type)ˣ u))

theorem laurentLift_T (B : CommMon (ModuleCat.{0} ℚ)) (u : (B.X : Type)ˣ) (n : ℤ) :
    laurentLift B u (T n) = ((u ^ n : (B.X : Type)ˣ) : B.X) := by
  rw [laurentLift, T, AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- An algebra map out of `ℚ[T, T⁻¹]` is determined by the image of `T`. -/
theorem laurent_algHom_ext {A : Type} [Semiring A] [Algebra ℚ A] {f g : ℚ[T;T⁻¹] →ₐ[ℚ] A}
    (h : f (T 1) = g (T 1)) : f = g :=
  (AddMonoidAlgebra.lift ℚ A ℤ).symm.injective (MonoidHom.ext_mint h)

/-- An algebra map `ℚ[T, T⁻¹] → B` as a morphism of commutative algebras in `Vec`. -/
def homOfAlgHom (B : CommMon (ModuleCat.{0} ℚ)) (f : ℚ[T;T⁻¹] →ₐ[ℚ] B.X) :
    laurentAlgebra ⟶ B :=
  CommMon.homMk (Mon.Hom.mk' (ModuleCat.ofHom f.toLinearMap)
    (ModuleCat.hom_ext (LinearMap.ext_ring (by
      change f (algebraMap ℚ ℚ[T;T⁻¹] 1) = η[B.X].hom 1
      rw [map_one, map_one]
      rfl)))
    (ModuleCat.hom_ext (TensorProduct.ext' fun p q => map_mul f p q)))

/-- A morphism of commutative algebras `ℚ[T, T⁻¹] → B` in `Vec` as an algebra map. -/
def algHomOfHom (B : CommMon (ModuleCat.{0} ℚ)) (g : laurentAlgebra ⟶ B) :
    ℚ[T;T⁻¹] →ₐ[ℚ] B.X :=
  AlgHom.ofLinearMap g.hom.hom.hom
    (by
      have h := congrArg (fun f => f.hom (1 : ℚ)) (IsMonHom.one_hom g.hom.hom)
      change g.hom.hom.hom (algebraMap ℚ ℚ[T;T⁻¹] 1) = η[B.X].hom 1 at h
      rw [map_one] at h
      exact h)
    (fun p q => congrArg (fun f => f.hom (p ⊗ₜ[ℚ] q)) (IsMonHom.mul_hom g.hom.hom))

end GeneralLinear

section Vec

attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type u) [Field k]

/-- `Vec_k` is rigid: right duals, and left duals through the braiding. -/
instance fgModuleCatRigid : RigidCategory (FGModuleCat.{u} k) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

variable {k}

/-- `Hom(𝟙, W) ≃ W` in `Vec`, `f ↦ f 1`. -/
def vecHomUnitEquiv (W : FGModuleCat.{u} k) : (𝟙_ (FGModuleCat.{u} k) ⟶ W) ≃ₗ[k] W where
  toFun f := f.hom.hom 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := FGModuleCat.ofHom (LinearMap.toSpanSingleton k W w)
  left_inv _ := FGModuleCat.hom_ext (LinearMap.ext_ring (one_smul k _))
  right_inv w := one_smul k w

/-- `Hom(X, ⨁ S) ≃ Π i, Hom(X, S i)` as `k`-modules. -/
def vecHomBiproductEquiv {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [HasFiniteBiproducts C] {n : ℕ} (X : C) (S : Fin n → C) :
    (X ⟶ ⨁ S) ≃ₗ[k] ((i : Fin n) → (X ⟶ S i)) where
  toFun g i := g ≫ biproduct.π S i
  map_add' f g := by funext i; exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' c f := by funext i; exact Linear.smul_comp _ _ _ _ _ _
  invFun h := biproduct.lift h
  left_inv g := biproduct.hom_ext _ _ fun i => by simp only [biproduct.lift_π]
  right_inv h := by funext i; simp only [biproduct.lift_π]

/-- A monomorphism of `Vec` is injective. -/
theorem vec_injective_of_mono {X Y : FGModuleCat.{u} k} (f : Y ⟶ X) [Mono f] :
    Function.Injective f.hom.hom := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro y hy
  let ι : FGModuleCat.of k (LinearMap.ker f.hom.hom) ⟶ Y :=
    FGModuleCat.ofHom (LinearMap.ker f.hom.hom).subtype
  have h : ι ≫ f = 0 ≫ f := by
    ext z
    simp only [ι, Limits.zero_comp]
    exact z.2
  exact congrArg (fun g => g.hom.hom ⟨y, hy⟩) ((cancel_mono f).1 h)

/-- The unit `k` of `Vec` is simple. -/
instance vec_simple_unit : Simple (𝟙_ (FGModuleCat.{u} k)) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h
      subst h
      have h1 := IsIso.inv_hom_id (0 : Y ⟶ 𝟙_ (FGModuleCat.{u} k))
      rw [Limits.comp_zero] at h1
      exact one_ne_zero (α := k) (congrArg (fun g => g.hom.hom (1 : k)) h1.symm)
    · intro hf
      have hs : Function.Surjective f.hom.hom := by
        obtain ⟨y, hy⟩ : ∃ y, f.hom.hom y ≠ 0 := by
          by_contra! h
          exact hf (by ext y; exact h y)
        intro c
        refine ⟨(f.hom.hom y)⁻¹ • c • y, ?_⟩
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm c, ← mul_assoc,
          inv_mul_cancel₀ hy, one_mul]
      let e := LinearEquiv.ofBijective f.hom.hom ⟨vec_injective_of_mono f, hs⟩
      exact (e.toFGModuleCatIso).isIso_hom

/-- Every simple object of `Vec` is isomorphic to the unit `k`. -/
theorem vec_nonempty_iso_unit_of_simple (X : FGModuleCat.{u} k) [Simple X] :
    Nonempty (X ≅ 𝟙_ (FGModuleCat.{u} k)) := by
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra! h
    exact id_nonzero X (by ext x; exact h x)
  let f : 𝟙_ (FGModuleCat.{u} k) ⟶ X := FGModuleCat.ofHom (LinearMap.toSpanSingleton k X x)
  have : Mono f := ⟨fun g h hgh => by
    ext y
    exact smul_left_injective k hx (congrArg (fun u => u.hom.hom y) hgh)⟩
  have hf : f ≠ 0 := fun h =>
    hx ((one_smul k x).symm.trans (congrArg (fun u => u.hom.hom (1 : k)) h))
  have := (Simple.mono_isIso_iff_nonzero f).2 hf
  exact ⟨(asIso f).symm⟩

/-- `End(𝟙) ≃ k` in `Vec`. -/
def vecEndUnitEquiv : (𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k)) ≃ₗ[k] k :=
  vecHomUnitEquiv (𝟙_ (FGModuleCat.{u} k))

/-- `dim ⨁_{i < n} k = n` in `Vec`. -/
theorem vec_finrank_biproduct_unit (n : ℕ) :
    Module.finrank k (⨁ fun _ : Fin n => 𝟙_ (FGModuleCat.{u} k) : FGModuleCat.{u} k) = n := by
  rw [← (vecHomUnitEquiv _).finrank_eq, (vecHomBiproductEquiv (k := k) _ _).finrank_eq,
    (LinearEquiv.piCongrRight fun _ => vecEndUnitEquiv).finrank_eq,
    Module.finrank_fin_fun]

/-- `Vec_k` is a fusion category, with the single simple object `k`. -/
theorem isFusionCategory_vec : IsFusionCategory k (FGModuleCat.{u} k) where
  finiteDimensional_hom _ _ := inferInstance
  exists_iso_biproduct_simple X := by
    refine ⟨Module.finrank k X, fun _ => 𝟙_ _, fun _ => inferInstance, ⟨?_⟩⟩
    exact (LinearEquiv.ofFinrankEq X _
      (vec_finrank_biproduct_unit (Module.finrank k X)).symm).toFGModuleCatIso
  exists_simple_representatives :=
    ⟨1, fun _ => 𝟙_ _, fun X _ => ⟨0, vec_nonempty_iso_unit_of_simple X⟩⟩
  finrank_end_tensorUnit :=
    vecEndUnitEquiv.finrank_eq.trans (Module.finrank_self k)

/-- Degenerate example: `Vec_ℚ = Rep(1)` (the trivial group, rank one, no braiding sign), with
the symmetric braiding `v ⊗ w ↦ w ⊗ v`, is a positive symmetric fusion category:
`dim V = dim_ℚ V ∈ ℕ`. -/
theorem isPositiveSymmetricFusion_vec : IsPositiveSymmetricFusion ℚ (FGModuleCat.{0} ℚ) where
  toIsFusionCategory := isFusionCategory_vec
  hasNatDims := hasNatDims_fgModuleCat ℚ

/-- Model reduction at a nontrivial group: `Rep_ℚ(G)` (left duals through the braiding) is a
positive symmetric fusion category as soon as it is a fusion category (rigid structure from
`fgModuleCatRigid` through `Action`). The positivity half is
`hasNatDims_fdRep`, proved for every `G`; the fusion half is proved for `G = ℤ/2` in the witness
module (Maschke's decomposition for every finite `G`, the two simple lines of `ℤ/2`). -/
theorem isPositiveSymmetricFusion_fdRep_of_isFusionCategory (G : Type) [Group G] :
    IsFusionCategory ℚ (FDRep ℚ G) → IsPositiveSymmetricFusion ℚ (FDRep ℚ G) :=
  fun h => { toIsFusionCategory := h, hasNatDims := hasNatDims_fdRep ℚ G }

end Vec

end Models

end CategoryTheory.SymmetricTensorSanity
