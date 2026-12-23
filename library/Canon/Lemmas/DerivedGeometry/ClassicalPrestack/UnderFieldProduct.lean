import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.UnderField
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences

/-!
# Products with a restricted prestack

Let `K` be an algebra over `k`, `Y` a prestack in groupoids on `K`-algebras and `L` one on
`k`-algebras.  The product of `Y` with the restriction of `L` to `K`-algebras, seen over `k`, is the
product of `Y`, seen over `k`, with `L`.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.underFieldProd Y L`: the morphism of products.

## Main results

* `DerivedGeometry.ClassicalPrestack.isPointEquivalence_underFieldProd`: it is an equivalence.
-/

universe u

open CategoryTheory CommAlgCat
open LanglandsTheory.BunPicard (ReachesPoints prod_iso_hom_eq)
open SatakeTheory (IsPointEquivalence)

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {K : Type u} [CommRing K] [Algebra k K]

section Scalars

variable {A : CommAlgCat.{u} K} {B : CommAlgCat.{u} k} {s : K →ₐ[k] B}

/-- Elements of equal algebras over `K` are identified as those over `k`. -/
theorem eqToHom_restrictScalars_apply (h : A = ofScalars s)
    (h' : (restrictScalarsAlgebraMap k K).obj A = B) (x : A) :
    (eqToHom h').hom x = (eqToHom h).hom x := by
  subst h
  have := eqToHom_restrictScalars_ofScalars_apply s ((eqToHom h').hom x)
  refine this.symm.trans ?_
  exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
    ((eqToHom_trans h' (eq_restrictScalars_ofScalars s)).trans (eqToHom_refl _ rfl))) x

/-- The scalars of an algebra over `K` along an equality. -/
theorem eqToHom_comp_scalarsOf (h : A = ofScalars s)
    (h' : (restrictScalarsAlgebraMap k K).obj A = B) :
    (eqToHom h').hom.comp (scalarsOf k A) = s := by
  subst h
  ext x
  exact eqToHom_restrictScalars_apply rfl h' (s x)

variable {A' : CommAlgCat.{u} K} {B' : CommAlgCat.{u} k} {s' : K →ₐ[k] B'} (h : A = ofScalars s)
  (h' : A' = ofScalars s') (e : (restrictScalarsAlgebraMap k K).obj A = B)
  (e' : (restrictScalarsAlgebraMap k K).obj A' = B') (f : A ⟶ A') {g : B ⟶ B'}
  (w : (restrictScalarsAlgebraMap k K).map f ≫ eqToHom e' = eqToHom e ≫ g)

include h h' w in
/-- A map of `k`-algebras that agrees with one of `K`-algebras respects the scalars. -/
theorem comp_scalars_of_comp_eqToHom : g.hom.comp s = s' := by
  rw [← eqToHom_comp_scalarsOf h e, ← eqToHom_comp_scalarsOf h' e', ← map_comp_scalarsOf f,
    ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, ← CommAlgCat.hom_comp, ← CommAlgCat.hom_comp, w]

include w in
/-- It agrees with the map of `K`-algebras as one of `K`-algebras. -/
theorem comp_eqToHom_of_restrictScalars {g' : ofScalars s ⟶ ofScalars s'}
    (hg : ∀ x, g'.hom x = g.hom x) : f ≫ eqToHom h' = eqToHom h ≫ g' := by
  ext x
  have h₁ := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom w) x
  exact (eqToHom_restrictScalars_apply h' e' (f.hom x)).symm.trans (h₁.trans
    ((congrArg g.hom (eqToHom_restrictScalars_apply h e x)).trans (hg _).symm))

end Scalars

variable (K) in
/-- The points under the points with scalars, over `k`. -/
def fromRestrictField (V : ClassicalPrestack k) :
    ((V.restrictField K).underField k).toBasedCategory ⥤ᵇ V.toBasedCategory where
  toFunctor := forgetScalars V
  w := forgetScalars_comp V

variable (Y : ClassicalPrestack K) (L : ClassicalPrestack k)

/-- The product of `Y` with points of `L` over `K`-algebras, seen over `k`. -/
def underFieldProd : ((Y.prod (L.restrictField K)).underField k).toBasedCategory ⥤ᵇ
    ((Y.underField k).prod L).toBasedCategory :=
  prodLift (underFieldMap k (fiberProductFst _ _))
    ((underFieldMap k (fiberProductSnd _ _)).comp (fromRestrictField K L))

variable {Y L}

instance : (underFieldProd Y L).toFunctor.Faithful where
  map_injective {P Q} m m' h := by
    have h₁ : FiberProductPoint.Hom.fst m = FiberProductPoint.Hom.fst m' :=
      congrArg (FiberProductPoint.Hom.fst (F := (Y.underField k).toFinal) (G := L.toFinal)) h
    have h₂ : ScalarPoint.Hom.hom (FiberProductPoint.Hom.snd m) =
        ScalarPoint.Hom.hom (FiberProductPoint.Hom.snd m') :=
      congrArg (FiberProductPoint.Hom.snd (F := (Y.underField k).toFinal) (G := L.toFinal)) h
    exact FiberProductPoint.Hom.ext h₁ (ScalarPoint.Hom.ext h₂)

theorem restrictScalars_base_eq (P : FiberProductPoint Y.toFinal (L.restrictField K).toFinal) :
    (restrictScalarsAlgebraMap k K).obj (Y.p.obj P.fst) =
      L.p.obj (P.snd : ScalarPoint K L).point :=
  (FiberProductPoint.base_eq ((underFieldProd Y L).obj P)).symm

instance : (underFieldProd Y L).toFunctor.Full where
  map_surjective {P Q} (n : FiberProductPoint.Hom _ _) := by
    have hP := FiberProductPoint.base_eq P
    have hQ := FiberProductPoint.base_eq Q
    let t : (FiberProductPoint.snd P : ScalarPoint K L) ⟶ FiberProductPoint.snd Q :=
      ScalarPoint.Hom.mk n.snd (comp_scalars_of_comp_eqToHom hP.symm hQ.symm
        (restrictScalars_base_eq P) (restrictScalars_base_eq Q) (Y.p.map n.fst) n.w)
    refine ⟨FiberProductPoint.Hom.mk n.fst t ?_, rfl⟩
    exact (congrArg (Y.p.map n.fst ≫ ·) (prod_iso_hom_eq Q)).trans
      ((comp_eqToHom_of_restrictScalars hP.symm hQ.symm (restrictScalars_base_eq P)
        (restrictScalars_base_eq Q) (Y.p.map n.fst) n.w fun _ => rfl).trans
          (congrArg (· ≫ (L.restrictField K).p.map t) (prod_iso_hom_eq P)).symm)

theorem reachesPoints_underFieldProd : ReachesPoints (underFieldProd Y L) :=
  fun (z : FiberProductPoint (Y.underField k).toFinal L.toFinal) => by
  have e := ofScalars_scalarsOf z.base_eq
  let P : FiberProductPoint Y.toFinal (L.restrictField K).toFinal :=
    ⟨z.fst, (⟨z.snd, _⟩ : ScalarPoint K L), eqToIso e.symm,
      IsHomLift.of_fac' (𝟭 (CommAlgCat.{u} K)) _ _ rfl e
        ((Category.id_comp _).trans (Category.id_comp _)).symm⟩
  refine ⟨P, FiberProductPoint.Hom.mk (𝟙 z.fst) (𝟙 z.snd) ?_, ?_⟩
  · exact ((congrArg (· ≫ z.iso.hom) ((Y.underField k).p.map_id z.fst)).trans
      ((Category.id_comp _).trans (prod_iso_hom_eq z))).trans
        ((congrArg ((FiberProductPoint.iso ((underFieldProd Y L).obj P)).hom ≫ ·)
          (L.p.map_id z.snd)).trans (Category.comp_id _)).symm
  · exact IsHomLift.of_fac' _ _ _ rfl rfl
      (((Y.underField k).p.map_id z.fst).trans (Category.id_comp _).symm)

variable (Y L) in
/-- **Products with a restricted prestack** over `K` are products over `k`. -/
theorem isPointEquivalence_underFieldProd : IsPointEquivalence (underFieldProd Y L) :=
  .of_full_faithful reachesPoints_underFieldProd

end DerivedGeometry.ClassicalPrestack

end
