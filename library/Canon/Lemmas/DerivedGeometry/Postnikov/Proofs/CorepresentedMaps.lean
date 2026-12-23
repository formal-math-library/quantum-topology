import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingWhisker
import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison
import Canon.Lemmas.DerivedGeometry.Postnikov.Limit
import Canon.Lemmas.InfinityCat.Proofs.CoherentCospanMaps
import Canon.Lemmas.InfinityCat.Proofs.CoherentTowerMaps

/-!
# Maps out of an algebra into resolved Postnikov towers and squares

In dg algebras over a `ℚ`-algebra, restriction from the resolved cone of a Postnikov tower to the
tower, and from the resolved square of a square-zero extension to its cospan, are weak equivalences
of maps into the arrows out of a semifree algebra: the mapping spaces into the resolutions map by
trivial fibrations to those into the algebras, which form a limit and a fibre product.

## Main results

* `DerivedGeometry.isWeakEquivalence_precomp_postnikovCone`
* `DerivedGeometry.isWeakEquivalence_precomp_squareCone`
-/

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory InfinityCat HomotopicalAlgebra
  InfinityCat.LeftLocalization
open SSet.modelCategoryQuillen

noncomputable section

namespace DerivedGeometry

/-- A thin category with an initial object added is thin. -/
theorem isThin_withInitial {J : Type} [SmallCategory J] [Quiver.IsThin J] :
    Quiver.IsThin (WithInitial J) := fun a b => ⟨fun f g => by
  cases a <;> cases b
  · exact Subsingleton.elim (α := (_ : J) ⟶ _) f g
  · exact f.elim
  · rfl
  · rfl⟩

variable {k : Type u} [CommRing k]

/-- The mapping spaces out of an algebra as a functor of dg algebras. -/
def mapsFunctor (R : CommDGAlgCat.{u} k) : CommDGAlgCat.{u} k ⥤ SSet.{u} where
  obj S := (mapsUnderForms R S : SSet.{u})
  map f := mapsPostcomp R f
  map_id S := by
    ext d φ
    apply (mapsUnderFormsEquiv R S d).injective
    refine (mapsUnderFormsEquiv_postcomp _ d φ).trans ?_
    rw [tensorFormsHom_id]
    exact Category.comp_id _
  map_comp f g := mapsPostcomp_comp f g

/-- A quotient of a connective algebra is connective. -/
theorem commQuotient_connective {A : CommDGAlgCat.{u} k} {I : TwoSidedIdeal A.obj.carrier}
    (hI : DGQuotient.IsDGIdeal A.obj I) (hA : ∀ i < 0, A.obj.deg i = ⊥) (i : ℤ) (hi : i < 0) :
    (DGQuotient.commQuotient hI).obj.deg i = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun q hqi => by
    obtain ⟨x, hx, rfl⟩ := DGQuotient.exists_commQuotientMap_eq hqi
    rw [eq_zero_of_connective hA hi hx, map_zero]

variable [Algebra ℚ k]

/-- The maps into a resolution of a connective algebra are those into the algebra. -/
theorem isWeakEquivalence_mapsPostcomp_resolutionProj {R B : CommDGAlgCat.{u} k}
    (hR : IsSemifree R) (hB : ∀ i < 0, B.obj.deg i = ⊥) :
    HigherCat.IsWeakEquivalence (mapsPostcomp R (resolutionProj B)) := by
  obtain ⟨σ, hσ, ⟨H⟩⟩ := InfinityCat.exists_section_of_hasLiftingProperty_boundary
    (mapsPostcomp R (resolutionProj B)) fun m => hasLiftingProperty_mapsPostcomp _
      (surjective_resolutionProj B fun i hi a ha => (Submodule.mem_bot k).1 (hB i hi ▸ ha))
      (resolutionProj_exists_primitive B) hR m
  exact HigherCat.isWeakEquivalence_of_homotopyInverse _ σ
    (HigherCat.HomotopyClass.mk_eq_of_homotopy H) (congrArg HigherCat.HomotopyClass.mk hσ)

/-- Composition with a resolved map, followed by the projection. -/
theorem eHomWhiskerLeft_resolutionMap_proj (R : (semifreeAlgebras k).Obj)
    {B B' : CommDGAlgCat.{u} k} (f : B ⟶ B') :
    eHomWhiskerLeft SSet R
        (homOfMap (X := resolvedAlgebra B) (Y := resolvedAlgebra B') (resolutionMap f)) ≫
        mapsPostcomp R.1 (resolutionProj B') =
      mapsPostcomp R.1 (resolutionProj B) ≫ mapsPostcomp R.1 f := by
  rw [eHomWhiskerLeft_homOfMap]
  exact (mapsPostcomp_comp _ _).symm.trans
    ((congrArg (mapsPostcomp R.1) (resolutionMap_proj f)).trans (mapsPostcomp_comp _ _))

variable {A : CommDGAlgCat.{u} k} (hA : ∀ i < 0, A.obj.deg i = ⊥)

omit [Algebra ℚ k] in
/-- The maps into an algebra are the limit of the maps into its Postnikov tower. -/
theorem nonempty_isLimit_mapsPostnikov (R : CommDGAlgCat.{u} k) :
    Nonempty (IsLimit ((mapsFunctor R).mapCone (postnikovCone hA))) := by
  have hs : ∀ (s : Cone (Functor.ofOpSequence (postnikovStep hA) ⋙ mapsFunctor R))
      (d : SimplexCategoryᵒᵖ) (z : s.pt.obj d) (n : ℕ),
      (mapsPostcomp R (postnikovStep hA n)).app d ((s.π.app (op (n + 1))).app d z) =
        (s.π.app (op n)).app d z := fun s d z n => by
    have e := s.w (homOfLE (Nat.le_succ n)).op
    rw [Functor.comp_map, Functor.ofOpSequence_map_homOfLE_succ] at e
    exact congrArg (fun g => g.app d z) e
  choose l hl hu using fun (s : Cone (Functor.ofOpSequence (postnikovStep hA) ⋙ mapsFunctor R))
    (d : SimplexCategoryᵒᵖ) (z : s.pt.obj d) => existsUnique_mapsPostcomp_postnikovMap hA d
      (fun n => (s.π.app (op n)).app d z) (hs s d z)
  refine ⟨{
    lift := fun s => { app := fun d => ↾l s d, naturality := fun d d' θ => ?_ }
    fac := fun s ⟨n⟩ => SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => hl s d z n
    uniq := fun s f hf => SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z =>
      hu s d z _ fun n => congrArg (fun g => g.app d z) (hf (op n)) }⟩
  ext z
  refine (hu s d' (s.pt.map θ z) _ fun n => ?_).symm
  refine (NatTrans.naturality_apply (mapsPostcomp R (postnikovMap hA n)) θ _).trans ?_
  exact (congrArg ((mapsUnderForms R (postnikov hA n) : SSet.{u}).map θ) (hl s d z n)).trans
    (NatTrans.naturality_apply (s.π.app (op n)) θ z).symm

/-- Restriction from the resolved cone of a Postnikov tower to the tower is a weak equivalence of
maps into the arrows out of a semifree algebra. -/
theorem isWeakEquivalence_precomp_postnikovCone (R : (semifreeAlgebras k).Obj)
    (g : nerve (AsSmall.{u + 1} ℕᵒᵖ) ⟶ DGAlgebra k)
    (hg : nerveMap (shapeIncl.{u} ℕᵒᵖ) ≫
      CoherentNerve.liftedDiagram.{u, u + 1} (resolvedFunctor (coneFunctor (postnikovCone hA))) = g) :
    HigherCat.IsWeakEquivalence (mapOver.precomp (nerveMap (shapeIncl.{u} ℕᵒᵖ)) hg
      (sliceEnd (algebraVertex R))) := by
  have := isThin_withInitial (J := ℕᵒᵖ)
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  let D := Functor.ofOpSequence (postnikovStep hA)
  let p : ∀ B : CommDGAlgCat.{u} k, (semifreeResolution B) ⟶ B := resolutionProj
  exact CoherentNerve.isWeakEquivalence_tower_precomp WithInitial.incl
    (resolvedFunctor (coneFunctor (postnikovCone hA))) (algebraVertex R) WithInitial.starInitial
    (Y := D ⋙ mapsFunctor R.1) (fun m => kanComplex_mapsUnderForms _ R.2)
    (fun n => by
      rw [Functor.comp_map, Functor.ofOpSequence_map_homOfLE_succ]
      exact fibration_postnikovStep hA R.2 n)
    (fun m => mapsPostcomp R.1 (p (D.obj m)))
    (fun {m n} f => eHomWhiskerLeft_resolutionMap_proj R (D.map f))
    (fun m => isWeakEquivalence_mapsPostcomp_resolutionProj R.2 (postnikov_connective hA m.unop))
    (nonempty_isLimit_mapsPostnikov hA R.1).some (mapsPostcomp R.1 (p A))
    (fun m => by
      rw [WithInitial.starInitial.hom_ext (WithInitial.starInitial.to (WithInitial.incl.obj m))
        (WithInitial.homTo m)]
      exact (eHomWhiskerLeft_resolutionMap_proj R ((postnikovCone hA).π.app m)).symm)
    (isWeakEquivalence_mapsPostcomp_resolutionProj R.2 hA) g hg

/-- Restriction from the resolved square of a square-zero extension to its cospan is a weak
equivalence of maps into the arrows out of a semifree algebra. -/
theorem isWeakEquivalence_precomp_squareCone (hA : ∀ i < 0, A.obj.deg i = ⊥)
    (S : SquareZeroIdeals A) (R : (semifreeAlgebras k).Obj)
    (g : nerve (AsSmall.{u + 1} WalkingCospan) ⟶ DGAlgebra k)
    (hg : nerveMap (shapeIncl.{u} WalkingCospan) ≫
      CoherentNerve.liftedDiagram.{u, u + 1} (resolvedFunctor (coneFunctor S.squareCone)) = g) :
    HigherCat.IsWeakEquivalence (mapOver.precomp (nerveMap (shapeIncl.{u} WalkingCospan)) hg
      (sliceEnd (algebraVertex R))) := by
  have := isThin_withInitial (J := WalkingCospan)
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  have := S.fibration_toBase R.2
  have := kanComplex_mapsUnderForms S.cover R.2
  have := kanComplex_mapsUnderForms S.base R.2
  have := kanComplex_mapsUnderForms (DGQuotient.commQuotient S.isDGIdeal_ann) R.2
  let p : ∀ B : CommDGAlgCat.{u} k, (semifreeResolution B) ⟶ B := resolutionProj
  have hc := S.cover_connective hA
  exact CoherentNerve.isWeakEquivalence_cospan_precomp
    (resolvedFunctor (coneFunctor S.squareCone)) (algebraVertex R) WithInitial.incl
    WithInitial.starInitial (S.isPullback_mapsPostcomp (R := R.1))
    (α := mapsPostcomp R.1 (p S.cover))
    (β := mapsPostcomp R.1 (p (DGQuotient.commQuotient S.isDGIdeal_ann)))
    (γ := mapsPostcomp R.1 (p S.base)) (ω := mapsPostcomp R.1 (p A))
    (isWeakEquivalence_mapsPostcomp_resolutionProj R.2 hc)
    (isWeakEquivalence_mapsPostcomp_resolutionProj R.2 (commQuotient_connective _ hA))
    (isWeakEquivalence_mapsPostcomp_resolutionProj R.2 (commQuotient_connective _ hc))
    (isWeakEquivalence_mapsPostcomp_resolutionProj R.2 hA)
    (eHomWhiskerLeft_resolutionMap_proj R S.toBase)
    (eHomWhiskerLeft_resolutionMap_proj R S.bottom)
    (by
      rw [WithInitial.starInitial.hom_ext
        (WithInitial.starInitial.to (WithInitial.incl.obj WalkingCospan.left))
        (WithInitial.homTo WalkingCospan.left)]
      exact (eHomWhiskerLeft_resolutionMap_proj R S.incl).symm)
    (by
      rw [WithInitial.starInitial.hom_ext
        (WithInitial.starInitial.to (WithInitial.incl.obj WalkingCospan.right))
        (WithInitial.homTo WalkingCospan.right)]
      exact (eHomWhiskerLeft_resolutionMap_proj R
        (DGQuotient.commQuotientMap S.isDGIdeal_ann)).symm)
    g hg

end DerivedGeometry

end
