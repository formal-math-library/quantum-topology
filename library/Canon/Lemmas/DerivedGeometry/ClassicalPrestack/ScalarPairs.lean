import Canon.ClassicalLanglands.Picard.Maps
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.UnderFieldProduct
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Points over algebras over an algebra, as pairs

Let `K` be an algebra over `k`.  The points of a prestack in groupoids over `K`-algebras, seen over
`k`, are the pairs of a point and a point of the spectrum of `K`.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.scalarPairs K V`: the morphism to the product.

## Main results

* `DerivedGeometry.ClassicalPrestack.isPointEquivalence_scalarPairs`: it is an equivalence.
-/

universe u

open CategoryTheory CommAlgCat AlgebraicGeometry Opposite ClassicalLanglands
open LanglandsTheory.BunPicard (ReachesPoints)
open SatakeTheory (IsPointEquivalence)

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {K : Type u} [CommRing K] [Algebra k K]

variable (k K) in
/-- The spectrum of `K` over `k`, as a prestack. -/
abbrev scalarPrestack : ClassicalPrestack k :=
  schemePrestack ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)))

/-- The scalars in `K` of the points of a prestack on `K`-algebras. -/
def toScalars (Y : ClassicalPrestack K) :
    (Y.underField k).toBasedCategory ⥤ᵇ (scalarPrestack k K).toBasedCategory where
  obj v := ⟨(restrictScalarsAlgebraMap k K).obj (Y.p.obj v),
    (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (scalarsOf k (Y.p.obj v))).op⟩
  map φ := CategoryOfElements.homMk _ _ ((restrictScalarsAlgebraMap k K).map (Y.p.map φ))
    (((algSpec (CommRingCat.of k)).map_comp _ _).symm.trans
      (congrArg (fun g => (algSpec (CommRingCat.of k)).map (Quiver.Hom.op g))
        (CommAlgCat.hom_ext (map_comp_scalarsOf (Y.p.map φ)))))
  map_id v := CategoryOfElements.ext _ _ _
    ((congrArg (restrictScalarsAlgebraMap k K).map (Y.p.map_id v)).trans
      (CategoryTheory.Functor.map_id _ _))
  map_comp φ ψ := CategoryOfElements.ext _ _ _
    ((congrArg (restrictScalarsAlgebraMap k K).map (Y.p.map_comp φ ψ)).trans
      (CategoryTheory.Functor.map_comp _ _ _))
  w := rfl

variable (K) in
/-- A point with scalars in `K`, as a pair. -/
def scalarPairs (V : ClassicalPrestack k) : ((V.restrictField K).underField k).toBasedCategory ⥤ᵇ
    (V.prod (scalarPrestack k K)).toBasedCategory :=
  prodLift (fromRestrictField K V) (toScalars (V.restrictField K))

variable {V : ClassicalPrestack k}

theorem comp_scalars_of_scalarPairs {P Q : ScalarPoint K V}
    (n : (scalarPairs K V).obj P ⟶ (scalarPairs K V).obj Q) :
    (V.p.map n.fst).hom.comp P.scalars = Q.scalars := by
  have h₁ : n.snd.1.hom.comp (scalarsOf k (ofScalars P.scalars)) =
      scalarsOf k (ofScalars Q.scalars) :=
    congrArg (fun g => CommAlgCat.Hom.hom (Quiver.Hom.unop g))
      ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective
        (((algSpec (CommRingCat.of k)).map_comp _ _).trans n.snd.2))
  ext x
  have h₂ : (V.p.map n.fst ≫ eqToHom (eq_restrictScalars_ofScalars Q.scalars)).hom (P.scalars x) =
      (eqToHom (eq_restrictScalars_ofScalars P.scalars) ≫ n.snd.1).hom (P.scalars x) :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom n.w) (P.scalars x)
  refine ((eqToHom_restrictScalars_ofScalars_apply Q.scalars _).symm.trans h₂).trans ?_
  refine (congrArg n.snd.1.hom (eqToHom_restrictScalars_ofScalars_apply P.scalars _)).trans ?_
  exact DFunLike.congr_fun h₁ x

instance : (scalarPairs K V).toFunctor.Faithful where
  map_injective h := ScalarPoint.Hom.ext (congrArg FiberProductPoint.Hom.fst h)

instance : (scalarPairs K V).toFunctor.Full where
  map_surjective {P Q} n :=
    let m : P ⟶ Q := ScalarPoint.Hom.mk n.fst (comp_scalars_of_scalarPairs n)
    ⟨m, FiberProductPoint.Hom.ext rfl (CategoryOfElements.ext _ _ _
      ((cancel_epi (eqToHom (eq_restrictScalars_ofScalars (P : ScalarPoint K V).scalars))).1
        (((scalarPairs K V).map m).w.symm.trans n.w)))⟩

theorem reachesPoints_scalarPairs : ReachesPoints (scalarPairs K V) := fun y => by
  obtain ⟨f, hf⟩ := (algSpec.fullyFaithful (R := CommRingCat.of k)).map_surjective y.snd.2
  let e : V.p.obj y.fst ≅ y.snd.1 := y.iso
  let P : ScalarPoint K V := ⟨y.fst, (f.unop ≫ e.inv).hom⟩
  let i := eqToHom (eq_restrictScalars_ofScalars P.scalars).symm
  have hi : eqToHom (eq_restrictScalars_ofScalars P.scalars) ≫ i = 𝟙 (V.p.obj y.fst) :=
    (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)
  have h : CommAlgCat.ofHom (scalarsOf k (ofScalars P.scalars)) ≫ i ≫ e.hom = f.unop := by
    ext x
    have hi' (a : V.p.obj y.fst) : i.hom a = a :=
      (congrArg i.hom (eqToHom_restrictScalars_ofScalars_apply P.scalars a).symm).trans
        (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hi) a)
    exact (congrArg e.hom.hom (hi' _)).trans
      (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom e.inv_hom_id) (f.unop.hom x))
  let σ : (toScalars (V.restrictField K)).obj P ⟶ y.snd := CategoryOfElements.homMk _ _ (i ≫ e.hom)
    (((algSpec (CommRingCat.of k)).map_comp _ _).symm.trans
      ((congrArg (fun g => (algSpec (CommRingCat.of k)).map (Quiver.Hom.op g)) h).trans hf))
  refine ⟨P, ⟨𝟙 _, σ, ?_⟩, ?_⟩
  · change V.p.map (𝟙 y.fst) ≫ e.hom =
      eqToHom (eq_restrictScalars_ofScalars P.scalars) ≫ i ≫ e.hom
    rw [V.p.map_id, ← Category.assoc, hi]
  · exact IsHomLift.of_fac' _ _ _ rfl rfl ((V.p.map_id _).trans (Category.id_comp _).symm)

variable (K V) in
/-- **Points over `K`-algebras are pairs** of a point and a point of the spectrum of `K`. -/
theorem isPointEquivalence_scalarPairs : IsPointEquivalence (scalarPairs K V) :=
  .of_full_faithful reachesPoints_scalarPairs

end DerivedGeometry.ClassicalPrestack

end
