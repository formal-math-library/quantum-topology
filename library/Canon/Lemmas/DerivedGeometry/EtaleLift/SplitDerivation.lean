import Canon.Lemmas.DerivedGeometry.Cotangent.StrictDerivation
import Canon.Lemmas.DerivedGeometry.EtaleLift.SplitPairPoints

/-!
# Derivations of dg algebras as derivations of animated algebras

Let `φ : R ⟶ B` be a map of commutative dg algebras and `q : E ⟶ B` a map with a section `i` whose
kernel squares to zero.  A section `ψ` of `q` that agrees with `i` on `R` gives a derivation of the
animated algebras of `R ⟶ B` into the pair of the extension.

## Main definitions

* `DerivedGeometry.splitStrictDerivation`: the derivation of `ψ`.

## Main results

* `DerivedGeometry.splitStrictDerivation_derivation`: it is `ψ` on points.
-/

universe u

open CategoryTheory Opposite

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

theorem cyclePointsMap_id (R : CommDGAlgCat.{u} k) : cyclePointsMap (𝟙 R) = 𝟙 _ := by
  refine NatTrans.ext (funext fun a => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun l => ?_)))
  apply ConcreteCategory.hom_ext
  intro (g : a.unop.Ring →ₐ[k] (cycleAlgebra R).obj l)
  refine AlgHom.ext fun p => ?_
  show ((cycleAlgebraMap (𝟙 R)).app l).hom (g p) = g p
  have h : (tensorFormsHom (𝟙 R)).app l = 𝟙 _ := CommDGAlgCat.tensorMap_id
  show (CommDGAlgCat.degreeZeroCycles.map ((tensorFormsHom (𝟙 R)).app l)).hom (g p) = g p
  rw [h, CategoryTheory.Functor.map_id]
  rfl

theorem cyclePointsMap_comp {R S T : CommDGAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) :
    cyclePointsMap (f ≫ g) = cyclePointsMap f ≫ cyclePointsMap g := by
  refine NatTrans.ext (funext fun a => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun l => ?_)))
  apply ConcreteCategory.hom_ext
  intro (x : a.unop.Ring →ₐ[k] (cycleAlgebra R).obj l)
  refine AlgHom.ext fun p => ?_
  have h : (tensorFormsHom (f ≫ g)).app l = (tensorFormsHom f).app l ≫ (tensorFormsHom g).app l := by
    show CommDGAlgCat.tensorMap (f ≫ g) (𝟙 _) =
      CommDGAlgCat.tensorMap f (𝟙 _) ≫ CommDGAlgCat.tensorMap g (𝟙 _)
    rw [← CommDGAlgCat.tensorMap_comp, Category.comp_id]
  show (CommDGAlgCat.degreeZeroCycles.map ((tensorFormsHom (f ≫ g)).app l)).hom (x p) =
    (CommDGAlgCat.degreeZeroCycles.map ((tensorFormsHom g).app l)).hom
      ((CommDGAlgCat.degreeZeroCycles.map ((tensorFormsHom f).app l)).hom (x p))
  rw [h, CategoryTheory.Functor.map_comp]
  rfl

variable {R B E : CommDGAlgCat.{u} k} (φ : R ⟶ B) {i : B ⟶ E} {q : E ⟶ B}
  (hiq : i ≫ q = 𝟙 B)
  (hsq : ∀ x y, q.hom.toAlgHom x = 0 → q.hom.toAlgHom y = 0 → x * y = 0)
  {ψ : B ⟶ E} (hψ : ψ ≫ q = 𝟙 B) (hφ : φ ≫ ψ = φ ≫ i)

/-- The derivation of a section that is trivial on the base. -/
def splitStrictDerivation : StrictDerivation k where
  pair := splitPairPoints i q
  pair_preserves := ⟨takesToPoint_splitPairPoints i q, takesToProduct_splitPairPoints i q⟩
  source := cyclePoints R
  source_preserves := ⟨takesToPoint_cyclePoints R, takesToProduct_cyclePoints R⟩
  structureMap := cyclePointsMap φ ≫ (splitPairZeroIso i q).inv
  derivation :=
    (splitPairZeroIso i q).hom ≫ cyclePointsMap ψ ≫ (splitPairDifferentialsIso hiq hsq).inv
  derivation_projection := by
    have e : Functor.whiskerRight (NatTrans.op (PolynomialModuleCat.toDifferentials k))
        (splitPairPoints i q) =
        (splitPairDifferentialsIso hiq hsq).hom ≫ cyclePointsMap q ≫ (splitPairZeroIso i q).inv := by
      rw [← Category.assoc, ← splitPair_projection hiq hsq, Category.assoc, Iso.hom_inv_id]
      exact (Category.comp_id _).symm
    rw [e]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (cyclePointsMap ψ), ← cyclePointsMap_comp, hψ, cyclePointsMap_id,
      Category.id_comp, Iso.hom_inv_id]
  structureMap_derivation := by
    have e : Functor.whiskerRight (NatTrans.op (PolynomialModuleCat.ofDifferentials k))
        (splitPairPoints i q) =
        (splitPairZeroIso i q).hom ≫ cyclePointsMap i ≫ (splitPairDifferentialsIso hiq hsq).inv := by
      rw [← Category.assoc, ← splitPair_zeroSection hiq hsq, Category.assoc, Iso.hom_inv_id]
      exact (Category.comp_id _).symm
    rw [e]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (cyclePointsMap φ), ← cyclePointsMap_comp, ← hφ, cyclePointsMap_comp,
      Category.assoc]

/-- On points the derivation is the section. -/
theorem splitStrictDerivation_derivation :
    (splitPairZeroIso i q).inv ≫ (splitStrictDerivation φ hiq hsq hψ hφ).derivation ≫
        (splitPairDifferentialsIso hiq hsq).hom = cyclePointsMap ψ := by
  simp [splitStrictDerivation]

/-- The structure map is the map of algebras on points. -/
theorem splitStrictDerivation_structureMap :
    (splitStrictDerivation φ hiq hsq hψ hφ).structureMap ≫ (splitPairZeroIso i q).hom =
      cyclePointsMap φ := by
  simp [splitStrictDerivation]

end DerivedGeometry

end
