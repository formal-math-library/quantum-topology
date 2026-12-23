import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.Monoidal
import Canon.CobordismLow.DimensionOne
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.CobordismLow.DimensionOne.Dualizable
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.HomotopyPullback

/-!
# Dualizable objects under maps of symmetric monoidal Segal spaces

Maps of symmetric monoidal Segal spaces carry dualizable objects to dualizable objects, the
dualizable objects fill path components of the space of objects, and they have duals also in the
homotopy category that `Canon.GammaSpace` puts on the levels.

## Main results

* `CobordismLow.DimensionOne.isDualizable_objMap`
* `CobordismLow.DimensionOne.dualizableCore_eq_componentsSubcomplex`
* `CobordismLow.DimensionOne.nonempty_hasRightDual_toOtherHo`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge

namespace CobordismLow.DimensionOne

open HigherCat.NUpleSimplicialSpace

universe u

variable {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}

/-- Maps of symmetric monoidal Segal spaces carry dualizable objects to dualizable objects. -/
theorem isDualizable_objMap (hA : IsSymmetricMonoidal A) (hB : IsSymmetricMonoidal B)
    (F : A ⟶ B) {x : (A.obj (1 : ℕ)).Obj} (h : IsDualizable hA x) :
    IsDualizable hB (objMap (F.app (1 : ℕ)) x) := by
  let m := (hoSymmMonoidal hA).1
  let s := (hoSymmMonoidal hA).2
  let m' := (hoSymmMonoidal hB).1
  let s' := (hoSymmMonoidal hB).2
  obtain ⟨b⟩ := InducedComparisons.nonempty_braided_map (hoSymmMonoidal_nonempty_comparisons hA) hA
    (hoSymmMonoidal_nonempty_comparisons hB) F
  obtain ⟨d⟩ := h
  have := d.exact
  let G : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (B.obj (1 : ℕ)) := hoCat.map (F.app (1 : ℕ))
  have : G.Braided := b
  let p := Functor.Monoidal.mapExactPairing G (hoCat.mk x) d.rightDual
  exact ⟨{ rightDual := G.obj d.rightDual, exact := p }⟩

/-- The components of the space of objects that consist of dualizable objects. -/
def dualizableClasses (hA : IsSymmetricMonoidal A) : Set (SSet.π₀ (A.obj (1 : ℕ)).core) :=
  {c | ∃ x : (A.obj (1 : ℕ)).Obj, SSet.π₀.mk x = c ∧ IsDualizable hA x}

/-- A component is one of dualizable objects exactly when an object in it is dualizable. -/
theorem mem_dualizableClasses (hA : IsSymmetricMonoidal A) (x : (A.obj (1 : ℕ)).Obj) :
    SSet.π₀.mk x ∈ dualizableClasses hA ↔ IsDualizable hA x :=
  ⟨fun ⟨_, e, h⟩ => (nonempty_hasRightDual_hoSymmMonoidal_iff hA e).1 h, fun h => ⟨x, rfl, h⟩⟩

/-- The space of dualizable objects is a union of components. -/
theorem dualizableCore_eq_componentsSubcomplex (hA : IsSymmetricMonoidalComplete A) :
    dualizableCore hA =
      Canon.componentsSubcomplex (A.obj (1 : ℕ)).core (dualizableClasses hA.1) := by
  ext Δ s
  constructor
  · intro h v
    exact ⟨_, rfl, h (SimplexCategory.const ⦋0⦌ Δ.unop v)⟩
  · intro h v
    rw [SimplexCategory.eq_const_of_zero v]
    exact (mem_dualizableClasses hA.1 _).1 (h _)

variable {Z : Canon.GammaSpace.{0} 1}

/-- A dualizable object has a right dual in the homotopy category of the levels. -/
theorem nonempty_hasRightDual_toOtherHo (hZ : Z.IsSymmetricMonoidalNFoldSegalSpace)
    {x : ((ofGammaSpace Z).obj (1 : ℕ)).Obj}
    (h : IsDualizable (isSymmetricMonoidal_ofGammaSpace hZ) x) :
    Nonempty (HasRightDual
      (show Z.HomotopyCategory hZ from (toOtherHo hZ 1).obj (hoCat.mk x))) := by
  let hY := isSymmetricMonoidal_ofGammaSpace hZ
  let m := (hoSymmMonoidal hY).1
  let s := (hoSymmMonoidal hY).2
  let G : Z.HomotopyCategory hZ ⥤ hoCat ((ofGammaSpace Z).obj (1 : ℕ)) := (toOtherHo hZ 1).inv
  obtain ⟨b⟩ := nonempty_braided_toOtherHo_inv hZ (hoSymmMonoidal_nonempty_comparisons hY)
  have : G.Braided := b
  have hG : G.IsEquivalence := (toOtherHo hZ 1).asEquivalence.isEquivalence_inverse
  let e := G.asEquivalence
  have : e.functor.Braided := b
  let _ := TensorCat.inverseBraided e
  obtain ⟨d⟩ := h
  have := d.exact
  let p := Functor.Monoidal.mapExactPairing e.inverse (hoCat.mk x) d.rightDual
  have hd : HasRightDual (e.inverse.obj (hoCat.mk x)) :=
    { rightDual := e.inverse.obj d.rightDual, exact := p }
  let y : Z.HomotopyCategory hZ := (toOtherHo hZ 1).obj (hoCat.mk x)
  exact (nonempty_hasRightDual_congr (G.preimageIso
    (e.counitIso.app (hoCat.mk x) ≪≫ (toOtherHo hZ 1).asEquivalence.unitIso.app _ :
      G.obj (e.inverse.obj (hoCat.mk x)) ≅ G.obj y))).1 ⟨hd⟩

end CobordismLow.DimensionOne
