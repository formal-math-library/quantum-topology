import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.AffineTuples
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.SchemeQCoh
import Canon.Lemmas.DerivedGeometry.DG.TupleEdges
import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.BaseChange

/-!
# Tuples of K-flat complexes on spectra in the family of modules

A diagram of tuples of K-flat complexes over spectra of algebras gives, by global sections and
semifree replacement, simplices of the family of modules over the semifree resolutions of those
algebras and the same positions.

## Main definitions and results

* `DerivedGeometry.affinePairs k`: chains of pairs are pairs of chains;
* `DerivedGeometry.affineModel`, `DerivedGeometry.affineFamily`;
* `DerivedGeometry.affineFamily_proj`: the base of the family.
-/

universe w' w u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat SSet

noncomputable section

namespace DerivedGeometry

/-- Chains of pairs of an algebra and a pointed finite set are pairs of chains. -/
def affinePairs (k : Type u) [CommRing k] :
    nerve (CommAlgCat.{u} k × FinPtd.{u + 1}) ≅ nerve (CommAlgCat.{u} k) ⊗ NFin.{u + 1} where
  hom :=
    { app := fun _ => ↾fun x => (x ⋙ CategoryTheory.Prod.fst _ _, x ⋙ CategoryTheory.Prod.snd _ _)
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => ↾fun x => Functor.prod' x.1 x.2
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The base of the spectra, through chains of pairs. -/
theorem affinesBase_eq {k : Type u} [CommRing k] :
    affinesBase (k := k) =
      (affinePairs k).inv ≫ nerveMap ((affineSchemes k).prod (𝟭 FinPtd.{u + 1})) :=
  rfl

variable {k : Type u} [Field k] [CharZero k] {C : Type (u + 1)} [Category.{u} C]
  (G : C ⥤ Scheme.KFlatTuple (qcsSchemes k))
  (b : C ⥤ CommAlgCat.{u} k × FinPtd.{u + 1})
  (h : G ⋙ Scheme.KFlatTuple.proj = b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}))

/-- The semifree tuples of global sections. -/
def affineModel : C ⥤ SemifreeTuples k :=
  affineTuples G b h ⋙ ModuleTuple.toSemifreeTuples k

/-- The tuples on spectra, in the family of modules. -/
def affineFamily : nerve C ⟶ moduleFamily k :=
  nerveMap (affineModel G b h) ≫ SemifreeTuples.toFamily k

/-- The maps of algebras of the semifree tuples are the resolutions of those of the diagram. -/
theorem affineModel_toAlgebra :
    affineModel G b h ⋙ SemifreeTuples.toAlgebra k ⋙ algebraConstantForms k =
      (b ⋙ CategoryTheory.Prod.fst _ _) ⋙ resolvedSemifree k := by
  have hA := affineTuples_toAlgebra G b h
  refine CategoryTheory.Functor.hext (fun c => Subtype.ext
    (congrArg semifreeResolution (Functor.congr_obj hA c))) fun c d f => ?_
  have key : ∀ {A A' B B' : CommDGAlgCat.{u} k} (hA : A' = A) (hB : B' = B) (φ : A' ⟶ B')
      (ψ : A ⟶ B), φ = eqToHom hA ≫ ψ ≫ eqToHom hB.symm →
      HEq (algebraMapHom (R := (⟨semifreeResolution A', isSemifree_semifreeResolution A'⟩ :
          {R : CommDGAlgCat.{u} k // IsSemifree R}))
        (S := ⟨semifreeResolution B', isSemifree_semifreeResolution B'⟩) (resolutionMap φ))
        (homOfMap (X := (⟨semifreeResolution A, isSemifree_semifreeResolution A⟩ :
          (semifreeAlgebras k).Obj))
          (Y := ⟨semifreeResolution B, isSemifree_semifreeResolution B⟩) (resolutionMap ψ)) := by
    rintro A _ B _ rfl rfl φ ψ e
    obtain rfl : φ = ψ := e.trans ((Category.id_comp _).trans (Category.comp_id _))
    exact HEq.rfl
  exact key (Functor.congr_obj hA c) (Functor.congr_obj hA d) _
    ((degreeZeroAlgebras k).map (b.map f).1) (Functor.congr_hom hA f)

/-- The family lies over the resolutions. -/
theorem affineFamily_toAlgebra :
    affineFamily G b h ≫ moduleFamilyToAlgebra k =
      nerveMap (b ⋙ CategoryTheory.Prod.fst _ _) ≫ resolvedPoints k := by
  refine (congrArg (nerveMap (affineModel G b h) ≫ ·)
    (tupleConstantForms_toAlgebra (k := k))).trans ?_
  exact congrArg (fun F => nerveMap F ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj)
    (affineModel_toAlgebra G b h)

/-- The family lies over the resolved algebras and the positions. -/
theorem affineFamily_proj :
    affineFamily G b h ≫ moduleFamilyProj k =
      nerveMap b ≫ (affinePairs k).hom ≫ resolvedPoints k ▷ NFin.{u + 1} := by
  rw [moduleFamilyProj, comp_lift, affineFamily_toAlgebra]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [lift_fst, Category.assoc, whiskerRight_fst]
    rfl
  simp only [lift_snd, Category.assoc, whiskerRight_snd]
  ext d x
  refine (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k)
    d.unop.len (x ⋙ affineModel G b h ⋙ tupleConstantForms k)).trans ?_
  refine congrArg (x ⋙ ·) (?_ : affineModel G b h ⋙ tupleConstantForms k ⋙
    moduleTuplesToFinPtd k = b ⋙ CategoryTheory.Prod.snd _ _)
  have hN := affineTuples_toFinPtd G b h
  refine CategoryTheory.Functor.hext (fun c => congrArg (fun n : FinPtd.{u} => FinPtd.of n.card)
    (Functor.congr_obj hN c)) fun c c' f => ?_
  refine HEq.trans (heq_of_eq (tupleExtension_indexHom _ (op ⦋0⦌))) ?_
  exact HEq.trans (heq_of_eq (Functor.congr_hom hN f))
    ((eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl))

end DerivedGeometry
