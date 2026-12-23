import Canon.Lemmas.ClassicalLanglands.VectorField.Glue
import Canon.Lemmas.ClassicalLanglands.GroupDifferentials.Chart
import Canon.Lemmas.ClassicalLanglands.GroupDifferentials.Commute

/-!
# Invariant vector fields of a group scheme

A tangent vector at the identity of a group scheme gives one global vector field, the invariant
derivation on each affine chart. For a commutative group these vector fields commute.

## Main results

* `ClassicalLanglands.exists_invariantVectorField`: the vector field.
* `ClassicalLanglands.lie_eq_zero_of_invariant`: they commute.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry TrivSqZeroExt

open scoped DualNumber MonObj

namespace AlgebraicGeometry

variable {k B C : Type u} [CommRing k] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- Invariant derivations are natural in the chart. -/
theorem invariantDerivation_natural (v : TangentVector k G) (r : B →ₐ[k] C)
    (j : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B)) ⟶ G) [IsOpenImmersion j.left]
    (j' : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C)) ⟶ G) [IsOpenImmersion j'.left]
    (hr : (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom r).op ≫ j = j') (b : B) :
    r (invariantDerivation j v b) = invariantDerivation j' v (r b) := by
  set d := invariantDerivation j v
  set d' := invariantDerivation j' v
  have e₁ : (dualNumberMap r).comp (inlAlgHom k B B) = (inlAlgHom k C C).comp r :=
    AlgHom.ext fun x => TrivSqZeroExt.ext (by simp [dualNumberMap]) (by simp [dualNumberMap])
  have e₂ : (dualNumberMap r).comp (dualNumberMap (Algebra.ofId k B)) =
      dualNumberMap (Algebra.ofId k C) := by
    rw [dualNumberMap_comp]
    congr 1
    exact Subsingleton.elim _ _
  have sv : specMap (derivationLift (A := B) d) ≫ j = specMap (inlAlgHom k B B) ≫ j *
      specMap (dualNumberMap (Algebra.ofId k B)) ≫ v.1 := invariantDerivation_spec j v
  have sv' : specMap (derivationLift (A := C) d') ≫ j' = specMap (inlAlgHom k C C) ≫ j' *
      specMap (dualNumberMap (Algebra.ofId k C)) ≫ v.1 := invariantDerivation_spec j' v
  have hr' : specMap r ≫ j = j' := hr
  have key : specMap (C := C[ε]) ((dualNumberMap r).comp (derivationLift (A := B) d)) ≫ j =
      specMap (C := C[ε]) ((derivationLift (A := C) d').comp r) ≫ j := by
    rw [specMap_comp, specMap_comp, Category.assoc, sv, Category.assoc, hr', sv', MonObj.comp_mul,
      ← Category.assoc, ← Category.assoc, ← specMap_comp, ← specMap_comp, e₁, e₂, specMap_comp,
      Category.assoc, hr']
  have key' := congrArg (fun φ : B →ₐ[k] C[ε] => (φ b).snd)
    (show (dualNumberMap r).comp (derivationLift (A := B) d) =
        (derivationLift (A := C) d').comp r from
      congrArg (fun f => f.unop.hom) (algSpec.fullyFaithful.map_injective
        (Over.OverMorphism.ext ((cancel_mono j.left).1 (congrArg CommaMorphism.left key)))))
  simpa [dualNumberMap, derivationLift] using key'

end AlgebraicGeometry

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {G : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- Restriction between affine opens carries one chart to the other. -/
theorem specMap_restrictSections_affineChart {W W' : G.left.Opens} (hW : IsAffineOpen W)
    (hW' : IsAffineOpen W') (h : W' ≤ W) :
    (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (restrictSections G h)).op ≫
      affineChart hW = affineChart hW' :=
  Over.OverMorphism.ext (hW.map_fromSpec hW' (homOfLE h).op)

variable [GrpObj G]

/-- Invariant derivations commute with restriction between affine opens. -/
theorem restrictSections_invariantDerivation (v : TangentVector k G) {W W' : G.left.Opens}
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (h : W' ≤ W) (s : Γ(G.left, W)) :
    haveI := isOpenImmersion_affineChart hW
    haveI := isOpenImmersion_affineChart hW'
    restrictSections G h (invariantDerivation (B := Γ(G.left, W)) (affineChart hW) v s) =
      invariantDerivation (B := Γ(G.left, W')) (affineChart hW') v (restrictSections G h s) := by
  have := isOpenImmersion_affineChart hW
  have := isOpenImmersion_affineChart hW'
  exact invariantDerivation_natural (B := Γ(G.left, W)) (C := Γ(G.left, W')) v (restrictSections G h)
    (affineChart hW) (affineChart hW') (specMap_restrictSections_affineChart hW hW' h) s

/-- The vector field of a tangent vector at the identity. -/
theorem exists_invariantVectorField (v : TangentVector k G) :
    ∃ P : vectorFields G ⊤, ∀ (W : G.left.Opens) (hW : IsAffineOpen W) (s : Γ(G.left, W)),
      haveI := isOpenImmersion_affineChart hW
      P.1.1 ⟨W, le_top⟩ s =
        invariantDerivation (B := Γ(G.left, W)) (affineChart hW) v s := by
  obtain ⟨P, hP⟩ := exists_vectorField_of_affine (X := G) ⊤
    (fun W hW _ => haveI := isOpenImmersion_affineChart hW
      invariantDerivation (B := Γ(G.left, W)) (affineChart hW) v)
    fun W W' hW hW' _ h s => restrictSections_invariantDerivation v hW hW' h s
  exact ⟨P, fun W hW s => hP W hW le_top s⟩

/-- The invariant vector fields of a commutative group scheme commute. -/
theorem lie_eq_zero_of_invariant [IsCommMonObj G] (v w : TangentVector k G)
    {P Q : vectorFields G ⊤}
    (hP : ∀ (W : G.left.Opens) (hW : IsAffineOpen W) (s : Γ(G.left, W)),
      haveI := isOpenImmersion_affineChart hW
      P.1.1 ⟨W, le_top⟩ s = invariantDerivation (B := Γ(G.left, W)) (affineChart hW) v s)
    (hQ : ∀ (W : G.left.Opens) (hW : IsAffineOpen W) (s : Γ(G.left, W)),
      haveI := isOpenImmersion_affineChart hW
      Q.1.1 ⟨W, le_top⟩ s = invariantDerivation (B := Γ(G.left, W)) (affineChart hW) w s) :
    vectorFieldBracket P Q = 0 := by
  refine vectorFields_ext_affine fun W _ hW s => ?_
  have := isOpenImmersion_affineChart hW
  change P.1.1 ⟨W, le_top⟩ (Q.1.1 ⟨W, le_top⟩ s) - Q.1.1 ⟨W, le_top⟩ (P.1.1 ⟨W, le_top⟩ s) = 0
  rw [hQ W hW, hP W hW, hP W hW, hQ W hW, invariantDerivation_comm, sub_self]

end ClassicalLanglands
