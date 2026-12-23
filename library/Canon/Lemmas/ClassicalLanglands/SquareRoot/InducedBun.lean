/-
Bundles of families of Borel torsors and of the torsors induced from them.
-/
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunInducedBase
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedFamily
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedTorsor

/-!
# Bundles of families of induced torsors

On a family of `B`-torsors with its induced `G`- and `T`-torsors the bundle `V_P ⊗ L` of the
`G`-torsor is that of the `B`-torsor and `V` restricted to `B`, and for a representation `W` of
`B` trivial on `N` that of the `T`-torsor and `W` restricted to `T` is that of the `B`-torsor and
`W`. Both isomorphisms commute with the comparison maps along arrows.

## Main definitions

* `HopfAlgebra.BorelTorus.BunInduced.groupBundleIso`,
  `HopfAlgebra.BorelTorus.BunInduced.torusBundleIso`.

## Main results

* `HopfAlgebra.BorelTorus.BunInduced.groupBundleIso_natural`,
  `HopfAlgebra.BorelTorus.BunInduced.torusBundleIso_natural`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped TensorProduct

namespace ClassicalLanglands.Bun

/-- An arrow with an equal map of test schemes in place of its own has the same map of total
spaces. -/
theorem Hom.withBase_hom {B : Scheme.{u}} {C G : Over B} [GrpObj G] {a b : Bun C G} (φ : a ⟶ b)
    (ψ : a.base ⟶ b.base) (h : ψ = φ.base) : (Hom.withBase φ ψ h).map.hom = φ.map.hom := by
  subst h
  rfl

end ClassicalLanglands.Bun

namespace HopfAlgebra.BorelTorus

/-- For a reductive group functions on `B` are detected on `T × N`. -/
theorem injective_torusRadical {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)
    (hH : IsReductive k H) : Function.Injective P.torusRadical :=
  P.injective_torus_radical hH

end HopfAlgebra.BorelTorus

namespace HopfAlgebra.BorelTorus.BunInduced

open ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {C : Over (Spec (CommRingCat.of k))}

variable (V : FDComod.{u, u} k H) (L : C.left.Modules)

/-- `V` restricted to the Borel subgroup. -/
abbrev borelRestrict (P : BorelTorus k H X) : FDComod.{u, u} k (H ⧸ P.borel) :=
  V.restrict (Bialgebra.Quotient.mkBialgHom (R := k) P.borel).toCoalgHom

variable (P) in
/-- A representation of `G` and its restriction to `B` agree through `B → G`. -/
theorem lTensor_coact_borelRestrict (v : V) :
    (AlgHom.id k (H ⧸ P.borel)).toLinearMap.lTensor _ ((borelRestrict V P).coact v) =
      (LinearEquiv.refl k V).toLinearMap.rTensor _
        ((Ideal.Quotient.mkₐ k P.borel).toLinearMap.lTensor V (V.coact v)) := by
  rw [AlgHom.toLinearMap_id, LinearMap.lTensor_id, LinearEquiv.refl_toLinearMap,
    LinearMap.rTensor_id]
  rfl

/-- The bundle `V_P ⊗ L` of the induced `G`-torsor is that of the `B`-torsor and the restriction
of `V`. -/
def groupBundleIso (a : BunInduced P C) :
    Bun.twistedBundle V L (toBunGroupOverTorus.obj a) ≅
      Bun.twistedBundle (borelRestrict V P) L (toBorelOverTorus.obj a) :=
  Bun.inducedTwistedIso (a := a.bundle) _ _ a.toGroup a.inducesGroup.comp_proj
    a.inducesGroup.changeFactor_comp (LinearEquiv.refl k V) (lTensor_coact_borelRestrict P V)
    Function.injective_id L

/-- It is natural in the family. -/
theorem groupBundleIso_natural {a b : BunInduced P C} (f : a ⟶ b) :
    Scheme.Modules.IsPullbackSquare (totalMap C.hom f.torus.base) (groupBundleIso V L b).hom
      (groupBundleIso V L a).hom (Bun.twistedBundleComparison V L (toBunGroupOverTorus.map f))
      (Bun.twistedBundleComparison (borelRestrict V P) L (toBorelOverTorus.map f)) := by
  have h :=
    Bun.inducedTwistedIso_natural (k := k) (H := H) (H' := H ⧸ P.borel)
      (A := H ⧸ P.borel) (C := C) (AlgHom.id k (H ⧸ P.borel)) (Ideal.Quotient.mkₐ k P.borel)
      (a := a.bundle) (b := b.bundle) (Fa := a.groupTorsor) (Fb := b.groupTorsor)
      a.toGroup a.inducesGroup.comp_proj a.inducesGroup.changeFactor_comp
      b.toGroup b.inducesGroup.comp_proj b.inducesGroup.changeFactor_comp
      (V := V) (V' := borelRestrict V P) (LinearEquiv.refl k V) (lTensor_coact_borelRestrict P V)
      Function.injective_id L (Bun.Hom.withBase f.bundle f.torus.base f.torus_base)
      (Bun.Hom.withBase f.group f.torus.base (f.torus_base.trans f.group_base.symm)).map
      ((congrArg (· ≫ b.toGroup) (Bun.Hom.withBase_hom f.bundle _ f.torus_base)).trans
      (f.hom_toGroup.trans (congrArg (a.toGroup ≫ ·) (Bun.Hom.withBase_hom f.group _
      (f.torus_base.trans f.group_base.symm)).symm)))
  exact h

variable (W : FDComod.{u, u} k (H ⧸ P.borel))
  (hW : ∀ w, P.radicalRestriction.toCoalgHom.toLinearMap.lTensor W (W.coact w) = w ⊗ₜ[k] 1)
  (hP : Function.Injective P.torusRadical)

include hW in
/-- A representation of `B` trivial on `N` and its restriction to `T` agree through `T × N`. -/
theorem lTensor_coact_torusRestrict (w : W.restrict P.torusRestriction.toCoalgHom) :
    P.torusRadical.toLinearMap.lTensor W (W.coact (LinearEquiv.refl k W w)) =
      (LinearEquiv.refl k W).toLinearMap.rTensor _
        ((Algebra.TensorProduct.includeLeft (R := k) (S := k)
          (B := H ⧸ P.radical)).toLinearMap.lTensor W
            ((W.restrict P.torusRestriction.toCoalgHom).coact w)) := by
  rw [LinearEquiv.refl_toLinearMap, LinearMap.rTensor_id]
  exact P.lTensor_torusRadical_coact W hW w

/-- For `W` trivial on `N` the bundle `(W|T)_P ⊗ L` of the induced `T`-torsor is that of the
`B`-torsor and `W`. -/
def torusBundleIso (a : BunInduced P C) :
    Bun.twistedBundle (W.restrict P.torusRestriction.toCoalgHom) L (toBunTorus.obj a) ≅
      Bun.twistedBundle W L (toBorelOverTorus.obj a) :=
  Bun.inducedTwistedIso (a := a.bundle) _ _ a.toTorus a.inducesTorus.comp_proj
    a.inducesTorus.changeFactor_comp
    (V := W.restrict P.torusRestriction.toCoalgHom) (LinearEquiv.refl k W)
    (lTensor_coact_torusRestrict W hW) hP L

/-- It is natural in the family. -/
theorem torusBundleIso_natural {a b : BunInduced P C} (f : a ⟶ b) :
    Scheme.Modules.IsPullbackSquare (totalMap C.hom f.torus.base) (torusBundleIso L W hW hP b).hom
      (torusBundleIso L W hW hP a).hom
      (Bun.twistedBundleComparison (W.restrict P.torusRestriction.toCoalgHom) L (toBunTorus.map f))
      (Bun.twistedBundleComparison W L (toBorelOverTorus.map f)) := by
  have h :=
    Bun.inducedTwistedIso_natural (k := k) (H := AddMonoidAlgebra k X) (H' := H ⧸ P.borel)
      (A := AddMonoidAlgebra k X ⊗[k] (H ⧸ P.radical)) (C := C) P.torusRadical
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (B := H ⧸ P.radical))
      (a := a.bundle) (b := b.bundle) (Fa := a.torusTorsor) (Fb := b.torusTorsor)
      a.toTorus a.inducesTorus.comp_proj a.inducesTorus.changeFactor_comp
      b.toTorus b.inducesTorus.comp_proj b.inducesTorus.changeFactor_comp
      (V := W.restrict P.torusRestriction.toCoalgHom) (V' := W) (LinearEquiv.refl k W)
      (lTensor_coact_torusRestrict W hW) hP L
      (Bun.Hom.withBase f.bundle f.torus.base f.torus_base) f.torus.map
      ((congrArg (· ≫ b.toTorus) (Bun.Hom.withBase_hom f.bundle _ f.torus_base)).trans
        f.hom_toTorus)
  exact h

end HopfAlgebra.BorelTorus.BunInduced
