/-
The orbit space of the complement of a complexified reflection arrangement, over the complexified
space itself.
-/
import Canon.Coxeter.ArtinOrbitSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The orbit space `N_Γ = M_Γ / W`

Paris' survey complexifies the action of the Coxeter group `W` on `V` to `V_ℂ = ℂ ⊗ V`, removes
the subspaces `ℂ ⊗ H_r`, where `H_r` is the hyperplane of `V` that the reflection `r` fixes, and
divides what is left by `W`.  The library writes a vector of `V_ℂ` as the pair of its real and its
imaginary part.  Both give the same space.

## Main results

* `Checks.ComplexOrbitSpace.exists_homeomorph_pairs`: for every representation on a
  finite-dimensional real space and every set of vectors of its complexification, the orbit space
  is `Representation.DiagonalOrbitSpace` of the set of pairs.
* `Checks.ComplexOrbitSpace.exists_homeomorph`: the case of the complement `M_Γ`.
-/

open scoped TensorProduct

namespace Checks.ComplexOrbitSpace

variable {W E : Type*} [Group W] [AddCommGroup E] [Module ℝ E]

variable (E) in
/-- The pair `(x, y)` is read as the vector `x + iy` of `ℂ ⊗ E`. -/
noncomputable def ofParts : (E × E) ≃ₗ[ℝ] ℂ ⊗[ℝ] E :=
  LinearEquiv.ofLinearMap
    (LinearMap.coprod (TensorProduct.mk ℝ ℂ E 1) (TensorProduct.mk ℝ ℂ E Complex.I))
    (LinearMap.prod (TensorProduct.lift (LinearMap.lsmul ℝ E ∘ₗ Complex.reLm))
      (TensorProduct.lift (LinearMap.lsmul ℝ E ∘ₗ Complex.imLm)))
    (TensorProduct.ext' fun z v => by
      have h : z.re • (1 : ℂ) + z.im • Complex.I = z := by simp [Complex.re_add_im]
      change (1 : ℂ) ⊗ₜ[ℝ] (z.re • v) + Complex.I ⊗ₜ[ℝ] (z.im • v) = z ⊗ₜ[ℝ] v
      rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul, h])
    (by ext x <;> simp)

/-- The value at `(x, y)` is `1 ⊗ x + i ⊗ y`. -/
theorem ofParts_apply (x y : E) : ofParts E (x, y) = 1 ⊗ₜ x + Complex.I ⊗ₜ y := rfl

/-- The complexified action of a group on `ℂ ⊗ E`. -/
noncomputable def complexAction (ρ : Representation ℝ W E) : Representation ℂ W (ℂ ⊗[ℝ] E) :=
  (Module.End.baseChangeHom ℝ ℂ E).toMonoidHom.comp ρ

/-- The complexified action moves both parts. -/
theorem complexAction_ofParts (ρ : Representation ℝ W E) (w : W) (p : E × E) :
    complexAction ρ w (ofParts E p) = ofParts E (ρ w p.1, ρ w p.2) := by
  obtain ⟨x, y⟩ := p
  change (ρ w).baseChange ℂ (1 ⊗ₜ x + Complex.I ⊗ₜ y) = _
  rw [map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, ofParts_apply]

/-- Two vectors of a set `Y` in `ℂ ⊗ E` are equivalent when the complexified action carries one to
the other; the quotient is the orbit space `Y / W`. -/
def orbitSetoid (ρ : Representation ℝ W E) (Y : Set (ℂ ⊗[ℝ] E)) : Setoid Y where
  r p q := ∃ w : W, complexAction ρ w p = (q : ℂ ⊗[ℝ] E)
  iseqv :=
    { refl := fun p => ⟨1, by rw [map_one, Module.End.one_apply]⟩
      symm := fun {p q} ⟨w, hw⟩ => ⟨w⁻¹, by
        rw [← hw, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]⟩
      trans := fun {p q r} ⟨w, hw⟩ ⟨w', hw'⟩ => ⟨w' * w, by
        rw [← hw', ← hw, map_mul, Module.End.mul_apply]⟩ }

/-- **The orbit space of a set `Y` of complexified vectors** is the orbit space of the set `X` of
the pairs of their parts, for every topology that makes the complexification a Hausdorff
topological vector space. -/
theorem exists_homeomorph_pairs [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] [TopologicalSpace (ℂ ⊗[ℝ] E)]
    [IsTopologicalAddGroup (ℂ ⊗[ℝ] E)] [ContinuousSMul ℂ (ℂ ⊗[ℝ] E)] [T2Space (ℂ ⊗[ℝ] E)]
    (ρ : Representation ℝ W E) (Y : Set (ℂ ⊗[ℝ] E)) (X : Set (E × E))
    (hX : ∀ x y : E, 1 ⊗ₜ x + Complex.I ⊗ₜ y ∈ Y ↔ (x, y) ∈ X) :
    ∃ Φ : Quotient (orbitSetoid ρ Y) ≃ₜ ρ.DiagonalOrbitSpace X,
      ∀ (x y : E) (h : 1 ⊗ₜ x + Complex.I ⊗ₜ y ∈ Y),
        Φ (Quotient.mk _ ⟨_, h⟩) = Quotient.mk _ ⟨(x, y), (hX x y).1 h⟩ := by
  have : ContinuousSMul ℝ (ℂ ⊗[ℝ] E) := IsScalarTower.continuousSMul ℂ
  let e : Y ≃ₜ X := ((ofParts E).toContinuousLinearEquiv.toHomeomorph.subtype
    fun p => (hX p.1 p.2).symm).symm
  have he (p : Y) : ofParts E (e p).1 = p.1 := (ofParts E).apply_symm_apply p.1
  have hr (p q : Y) : (orbitSetoid ρ Y).r p q ↔ (ρ.diagonalOrbitSetoid X).r (e p) (e q) :=
    exists_congr fun w => by
      rw [← he p, ← he q, complexAction_ofParts, (ofParts E).injective.eq_iff]
  refine ⟨Homeomorph.Quotient.congr e hr, fun x y h => congrArg (Quotient.mk _) ?_⟩
  exact Subtype.ext ((ofParts E).injective (he _))

/-- A complexified vector lies in `ℂ ⊗ H` exactly when both its parts lie in `H`. -/
theorem add_mem_baseChange_iff (H : Submodule ℝ E) (x y : E) :
    1 ⊗ₜ x + Complex.I ⊗ₜ y ∈ H.baseChange ℂ ↔ x ∈ H ∧ y ∈ H := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := (ofParts H).surjective t
    have h : ofParts E (a, b) = ofParts E (x, y) := by
      rw [ofParts_apply, ofParts_apply, ← ht, ofParts_apply]
      simp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((ofParts E).injective h)
    exact ⟨a.2, b.2⟩
  · exact fun h => add_mem (Submodule.tmul_mem_baseChange_of_mem _ h.1)
      (Submodule.tmul_mem_baseChange_of_mem _ h.2)

variable {B : Type*} [Finite B] (M : CoxeterMatrix B)

/-- The hyperplane `H_r` of the vectors of `V` that a reflection `r` fixes. -/
noncomputable def mirror (r : M.Group) : Submodule ℝ (B → ℝ) :=
  LinearMap.eqLocus (M.titsRepresentation r) LinearMap.id

/-- The complement `M_Γ` in `V_ℂ = ℂ ⊗ V` of the union of the subspaces `ℂ ⊗ H_r`, over the
reflections `r`. -/
def complement : Set (ℂ ⊗[ℝ] (B → ℝ)) :=
  (⋃ r ∈ {r | M.toCoxeterSystem.IsReflection r},
    ((mirror M r).baseChange ℂ : Set (ℂ ⊗[ℝ] (B → ℝ))))ᶜ

/-- `M_Γ` is the library's set of pairs. -/
theorem add_mem_complement_iff (x y : B → ℝ) :
    1 ⊗ₜ x + Complex.I ⊗ₜ y ∈ complement M ↔ (x, y) ∈ M.complexArrangementComplement := by
  simp only [complement, Set.mem_compl_iff, Set.mem_iUnion, SetLike.mem_coe,
    add_mem_baseChange_iff, not_exists]
  rfl

/-- **The orbit space `N_Γ = M_Γ / W`** of the survey is the library's orbit space of pairs, by
`x + iy ↦ (x, y)`. -/
theorem exists_homeomorph [TopologicalSpace (ℂ ⊗[ℝ] (B → ℝ))]
    [IsTopologicalAddGroup (ℂ ⊗[ℝ] (B → ℝ))] [ContinuousSMul ℂ (ℂ ⊗[ℝ] (B → ℝ))]
    [T2Space (ℂ ⊗[ℝ] (B → ℝ))] :
    ∃ Φ : Quotient (orbitSetoid M.titsRepresentation (complement M)) ≃ₜ
        M.titsRepresentation.DiagonalOrbitSpace M.complexArrangementComplement,
      ∀ (x y : B → ℝ) (h : 1 ⊗ₜ x + Complex.I ⊗ₜ y ∈ complement M),
        Φ (Quotient.mk _ ⟨_, h⟩) = Quotient.mk _ ⟨(x, y), (add_mem_complement_iff M x y).1 h⟩ :=
  exists_homeomorph_pairs M.titsRepresentation _ _ (add_mem_complement_iff M)

end Checks.ComplexOrbitSpace
