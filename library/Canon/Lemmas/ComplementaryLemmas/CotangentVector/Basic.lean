import Canon.AlgebraicGeometry.Perverse.CotangentVector

/-!
# First properties of cotangent vectors

## Main results

* `ComplementaryLemmas.codifferential_differentialAt`: the chain rule `f^*(dg) = d(g ∘ f)`.
* `ComplementaryLemmas.CotangentVector.isClosed_iff`: closed sets of cotangent vectors are tested on
  algebraic families.
* `ComplementaryLemmas.CotangentVector.continuous_differential`: the differential of a function is a
  continuous section of the cotangent bundle.
-/

universe u

open CategoryTheory IsLocalRing AlgebraicGeometry MonoidalCategory
open scoped Topology

noncomputable section

namespace ComplementaryLemmas

/-- The map of fibres of differentials sends the class of `da` to the class of `d(φ a)`. -/
theorem DifferentialFiber.map_mk_D {k A B : Type*} [CommRing k] [CommRing A] [IsLocalRing A]
    [Algebra k A] [CommRing B] [IsLocalRing B] [Algebra k B] (φ : A →ₐ[k] B)
    [IsLocalHom φ.toRingHom] (a : A) :
    DifferentialFiber.map φ (Submodule.Quotient.mk (KaehlerDifferential.D k A a)) =
      Submodule.Quotient.mk (KaehlerDifferential.D k B (φ a)) := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq' φ.comp_algebraMap.symm
  exact congrArg Submodule.Quotient.mk (KaehlerDifferential.map_D k k A B a)

variable {k : Type u} [Field k] {X Y : Over (Spec (.of k))}

attribute [local instance] stalkAlgebra

/-- The differential of the function zero is zero. -/
theorem differentialAt_zero {U : Y.left.Opens} (y : RationalPoint Y) (hy : y.image ∈ U) :
    differentialAt (0 : Γ(Y.left, U)) y hy = 0 :=
  (congrArg (fun t =>
    (Submodule.Quotient.mk t : DifferentialFiber k (Y.left.presheaf.stalk y.image)))
    ((congrArg (KaehlerDifferential.D k _) (map_zero (Y.left.presheaf.germ U _ hy).hom)).trans
      (map_zero _))).trans (Submodule.Quotient.mk_zero _)

/-- The chain rule: the codifferential of `f` sends the differential of `g` at `f(x)` to the
differential of `g ∘ f` at `x`. -/
theorem codifferential_differentialAt (f : X ⟶ Y) {U : Y.left.Opens} (g : Γ(Y.left, U))
    (x : RationalPoint X) (hx : RationalPoint.image (x ≫ f) ∈ U) :
    codifferential f x (differentialAt g (x ≫ f) hx) =
      differentialAt (U := f.left ⁻¹ᵁ U) (f.left.app U g) x hx := by
  have h : (f.left.stalkMap x.image).hom (Y.left.presheaf.germ U _ hx g) =
      X.left.presheaf.germ (f.left ⁻¹ᵁ U) x.image hx (f.left.app U g) :=
    Scheme.Hom.germ_stalkMap_apply f.left U x.image hx g
  let φ : Y.left.presheaf.stalk (RationalPoint.image (x ≫ f)) →ₐ[k] _ := stalkAlgHom f x.image
  have : IsLocalHom φ.toRingHom := inferInstanceAs (IsLocalHom (f.left.stalkMap x.image).hom)
  exact (DifferentialFiber.map_mk_D φ _).trans
    (congrArg (fun t => (Submodule.Quotient.mk (KaehlerDifferential.D k _ t) :
      DifferentialFiber k (X.left.presheaf.stalk x.image))) h)

namespace CotangentVector

/-- A set of cotangent vectors is closed if every algebraic family of cotangent vectors meets it in
a closed set of parameters. -/
theorem isClosed_iff {N : Set (CotangentVector Y)} : IsClosed N ↔
    ∀ (X : Over (Spec (.of k))) (g : X ⟶ Y) (ω : CovectorFamily g),
      IsClosed[RationalPoint.zariskiTopology X] {x | ⟨x ≫ g, ω.eval x⟩ ∈ N} := by
  rw [isClosed_iSup_iff]
  refine forall_congr' fun X => ?_
  rw [isClosed_iSup_iff]
  refine forall_congr' fun g => ?_
  rw [isClosed_iSup_iff]
  exact forall_congr' fun ω => isClosed_coinduced

/-- The differential of a function is a continuous section of the cotangent bundle. -/
theorem continuous_differential (g : Γ(Y.left, ⊤)) :
    @Continuous _ _ (RationalPoint.zariskiTopology Y) _ (differential g) := by
  refine (@continuous_iff_isClosed _ _ (RationalPoint.zariskiTopology Y) _ _).2 fun N hN => ?_
  let ω : CovectorFamily (𝟙 Y) := ⟨⊤, fun _ => trivial, 1, fun _ => g, fun _ => 1⟩
  have h := isClosed_iff.1 hN Y (𝟙 Y) ω
  convert h using 1
  ext y
  have h1 : y.value 1 = 1 := by simp [RationalPoint.value]
  have : ω.eval y = differentialAt g y trivial := by
    change ∑ _i : Fin 1, y.value 1 • differentialAt g (y ≫ 𝟙 Y) trivial = _
    rw [Finset.sum_const, h1, one_smul]
    exact one_smul ℕ _
  exact iff_of_eq (congrArg (fun ξ => (⟨y, ξ⟩ : CotangentVector Y) ∈ N) this.symm)

end CotangentVector

end ComplementaryLemmas
