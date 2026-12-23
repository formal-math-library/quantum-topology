import Canon.Lemmas.DerivedGeometry.DG.EmptyTupleFibration
import Canon.Lemmas.DerivedGeometry.ZeroSheaf
import Canon.Lemmas.InfinityCat.CoherentSource

/-!
# Tuples of modules without generators

Over every algebra and every finite pointed set there is the tuple of modules without generators,
functorially in both, so every simplicial set over algebras and pointed sets maps to the family of
modules by zero modules.  An edge of it along which the positions map injectively onto those of
the end is coCartesian.

## Main definitions and results

* `DerivedGeometry.zeroTuples k`: the zero section of the family of modules over algebras and
  pointed sets, with `zeroTuples_proj`.
* `DerivedGeometry.isCoCartesianEdge_zeroTuples`: its coCartesian edges.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The tuple of modules without generators at the positions of a pointed set. -/
abbrev zeroTupleAt (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (I : FinPtd.{u + 1}) :
    SemifreeTuple k :=
  ⟨R, FinPtd.of I.card, fun _ => zeroSemifree R⟩

/-- Its forms have one element at each position. -/
theorem subsingleton_zeroTupleAt_level (I : FinPtd.{u + 1}) (n : SimplexCategoryᵒᵖ)
    (a : Fin I.card) : Subsingleton (((zeroTupleAt R I).level n).obj a).carrier :=
  ⟨fun _ _ => Finsupp.ext fun i : PEmpty.{u + 1} => i.elim⟩

/-- A map into a level of zero modules is fixed by its algebra and its positions. -/
theorem hom_zeroTupleAt_ext {Z : ModuleTuple.{u} k} {I : FinPtd.{u + 1}} {n : SimplexCategoryᵒᵖ}
    {f g : Z ⟶ (zeroTupleAt S I).level n} (h : f.algHom = g.algHom)
    (h' : f.indexHom = g.indexHom) : f = g :=
  ModuleTuple.Hom.ext h h' fun a _ => (subsingleton_zeroTupleAt_level I n a).elim _ _

/-- The zero map along a map of algebras at levels of forms and a map of pointed sets. -/
def zeroTupleMap {I J : FinPtd.{u + 1}} (α : I ⟶ J) {n n' : SimplexCategoryᵒᵖ}
    (χ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n') :
    (zeroTupleAt R I).level n ⟶ (zeroTupleAt S J).level n' where
  algHom := χ
  indexHom := α
  maps j :=
    { toFun := fun _ => 0
      mem' := fun _ => zero_mem _
      congr' := fun _ => rfl
      map_add' := fun _ _ _ _ _ _ _ => (subsingleton_zeroTupleAt_level J n' j).elim _ _
      map_smul' := fun _ _ _ _ _ => (subsingleton_zeroTupleAt_level J n' j).elim _ _
      d_apply' := fun _ => (subsingleton_zeroTupleAt_level J n' j).elim _ _ }

variable (k)

/-- The zero modules along a simplex of algebras and a chain of pointed sets. -/
def zeroTupleSimplex {m : ℕ}
    (T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (m + 1))))
      (semifreeAlgebras k).Obj)
    (σ : ComposableArrows FinPtd.{u + 1} m) :
    EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (m + 1))))
      (moduleTuples k).Obj where
  obj i := zeroTupleAt (T.obj i) (σ.obj i.as.down)
  map i j :=
    { app := fun d => ↾fun p =>
        ⟨{ app := fun n θ => zeroTupleMap
              (σ.map (homOfLE (show i.as.down ≤ j.as.down from
                SimplicialThickening.Path.le (i := i.as) (j := j.as)
                  ((show ComposableArrows (i ⟶ j) d.unop.len from p).obj 0))))
              (((T.map i j).app d p).1.app n θ)
           naturality := fun {n n'} f θ =>
             hom_zeroTupleAt_ext (((T.map i j).app d p).1.naturality f θ)
               ((Category.id_comp _).trans (Category.comp_id _).symm) },
          ((T.map i j).app d p).2⟩
      naturality := fun d d' g => ConcreteCategory.hom_ext _ _ fun p => by
        refine Subtype.ext (Functor.functorHom_ext fun n θ => hom_zeroTupleAt_ext ?_ ?_)
        · exact congrArg (fun z => z.1.app n θ)
            (ConcreteCategory.congr_hom ((T.map i j).naturality g) p)
        · rfl }
  map_id i := by
    ext d x
    refine Subtype.ext (Functor.functorHom_ext fun n θ => hom_zeroTupleAt_ext ?_ ?_)
    · exact congrArg (fun z => z.1.app n θ)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (T.map_id i) d) x)
    · exact σ.map_id _
  map_comp i j l := by
    ext d x
    refine Subtype.ext (Functor.functorHom_ext fun n θ => hom_zeroTupleAt_ext ?_ ?_)
    · exact congrArg (fun z => z.1.app n θ)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (T.map_comp i j l) d) x)
    · exact σ.map_comp _ _

/-- **The zero section** of the family of modules over algebras and pointed sets. -/
def zeroTuples : DGAlgebra k ⊗ NFin.{u + 1} ⟶ moduleFamily k where
  app d := ↾fun x => zeroTupleSimplex k x.1 x.2
  naturality d d' g := ConcreteCategory.hom_ext _ _ fun x => by
    refine EnrichedFunctor.ext _ (fun i => ?_) fun i j => ?_
    · change zeroTupleAt _ _ = zeroTupleAt _ _
      rfl
    refine (Category.comp_id _).trans ?_
    ext e p
    refine Subtype.ext (Functor.functorHom_ext fun n θ => hom_zeroTupleAt_ext ?_ ?_)
    · rfl
    · rfl

/-- It is a section. -/
theorem zeroTuples_proj : zeroTuples k ≫ moduleFamilyProj k = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · ext d x
    rfl
  · ext d x
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    rfl

/-- An edge of zero tuples along which every position of the end has one position over it is
coCartesian. -/
theorem isCoCartesianEdge_zeroTuples (e : (DGAlgebra k ⊗ NFin.{u + 1}) _⦋1⦌)
    (he : ∀ j, ∃ i, fibre (show ComposableArrows FinPtd.{u + 1} 1 from e.2).hom j = {i}) :
    IsCoCartesianEdge (moduleFamilyProj k) ((zeroTuples k).app _ e) := by
  let E : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
    (semifreeAlgebras k).Obj := e.1
  let σ : ComposableArrows FinPtd.{u + 1} 1 := e.2
  obtain ⟨f, hf, hI⟩ : ∃ f : (show (moduleTuples k).Obj from zeroTupleAt (E.obj ⟨⟨0⟩⟩) (σ.obj 0)) ⟶
      zeroTupleAt (E.obj ⟨⟨1⟩⟩) (σ.obj 1),
      (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        (zeroTuples k).app _ e ∧ ∀ n, (f.1.app n).indexHom = σ.hom :=
    ⟨_, (CoherentNerve.eq_ofOrderFunctor_mk₁ (zeroTupleSimplex k E σ)).symm, fun n => rfl⟩
  rw [← hf]
  choose i hi using he
  exact CoherentNerve.isCoCartesianEdge_pairing_of_source.{u, u + 1} (moduleTuplesToAlgebras k)
    (moduleTuplesToFinPtd k) (isConstantOnEdges_moduleTuplesToFinPtd k) (moduleFamilyProj k)
    (moduleFamilyProj_app k)
    (fun Z => fibration_pairFunctor_map_of_isEmpty _ Z fun _ => inferInstanceAs (IsEmpty PEmpty)) f
    (isStrictlyCoCartesianPair_of_genTuple f
      (fun n j =>
        { toFun := fun x => PEmpty.elim x
          invFun := fun g => PEmpty.elim (g ⟨i j, by
            rw [show (f.1.app n).indexHom = _ from hI n]
            exact (hi j).symm ▸ Finset.mem_singleton_self _⟩)
          left_inv := fun x => PEmpty.elim x
          right_inv := fun g => PEmpty.elim (g ⟨i j, by
            rw [show (f.1.app n).indexHom = _ from hI n]
            exact (hi j).symm ▸ Finset.mem_singleton_self _⟩) })
      fun n j x => PEmpty.elim x)

end DerivedGeometry

end
