import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyBaseChange
import Canon.Lemmas.DerivedGeometry.StructureSheaf

/-!
# The zero sheaf

The module without generators is functorial in the algebra, so it gives a section of the family of
modules with coCartesian edges, and with it a zero sheaf on every prestack.

## Main definitions and results

* `DerivedGeometry.zeroSheafSection k`.
* `DerivedGeometry.Prestack.zeroSheaf Y`, with `DerivedGeometry.Prestack.evaluation_zeroSheaf`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The module without generators. -/
abbrev zeroSemifree (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : SemifreeModule R.1.obj :=
  SemifreeModule.free R.1.obj fun e : PEmpty.{u + 1} => e.elim

/-- The module without generators, as a tuple. -/
abbrev zeroSemifreeTuple (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : SemifreeTuple k :=
  ⟨R, FinPtd.of 1, fun _ => zeroSemifree R⟩

/-- Its forms have one element. -/
theorem subsingleton_zeroSemifreeTuple_level (n : SimplexCategoryᵒᵖ) (a : Fin 1) :
    Subsingleton (((zeroSemifreeTuple R).level n).obj a).carrier :=
  ⟨fun _ _ => Finsupp.ext fun i : PEmpty.{u + 1} => i.elim⟩

/-- The map of zero modules along a map of algebras at levels of forms. -/
def zeroSemifreeMap {n n' : SimplexCategoryᵒᵖ}
    (χ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n') :
    (zeroSemifreeTuple R).level n ⟶ (zeroSemifreeTuple S).level n' where
  algHom := χ
  indexHom := 𝟙 _
  maps a := MultilinearMap.ofSemilinear χ.hom ((zeroSemifreeTuple R).level n).obj a
    (ModuleTuple.fibre_id a) (((zeroSemifreeTuple S).level n').obj a) 0
    (fun _ => zero_mem _) (fun _ _ => (subsingleton_zeroSemifreeTuple_level n' a).elim _ _)
    (fun _ => (subsingleton_zeroSemifreeTuple_level n' a).elim _ _)

theorem hom_zeroSemifreeTuple_ext {Z : ModuleTuple.{u} k} {n : SimplexCategoryᵒᵖ}
    {f g : Z ⟶ (zeroSemifreeTuple S).level n} (h : f.algHom = g.algHom)
    (h' : f.indexHom = g.indexHom) :
    f = g :=
  ModuleTuple.Hom.ext h h' fun a _ =>
    (subsingleton_zeroSemifreeTuple_level n a).elim _ _

variable (k)

/-- The module without generators, as a simplicial functor of the algebra. -/
def zeroSemifreeTuples :
    EnrichedFunctor SSet.{u} (semifreeAlgebras k).Obj (moduleTuples k).Obj where
  obj R := zeroSemifreeTuple R
  map R S :=
    { app := fun d => ↾fun ψ => ⟨
        { app := fun n θ => zeroSemifreeMap (R := R) (S := S) (ψ.1.app n θ)
          naturality := fun {n n'} f θ => hom_zeroSemifreeTuple_ext (ψ.1.naturality f θ) rfl },
        ψ.2⟩
      naturality := fun _ _ _ => rfl }
  map_id R := by
    ext d x
    exact Subtype.ext (Functor.functorHom_ext fun n θ => hom_zeroSemifreeTuple_ext rfl rfl)
  map_comp R S T := by
    ext d x
    exact Subtype.ext (Functor.functorHom_ext fun n θ =>
      hom_zeroSemifreeTuple_ext rfl (Category.id_comp _).symm)

/-- The module without generators, as a section of the family of modules. -/
def zeroSheafSection : DGAlgebra k ⟶ moduleFamily k where
  app _ := ↾fun T => EnrichedFunctor.comp SSet T (zeroSemifreeTuples k)
  naturality _ _ _ := rfl

theorem zeroSheafSection_toAlgebra : zeroSheafSection k ≫ moduleFamilyToAlgebra k = 𝟙 _ := by
  ext d T
  rfl

theorem zeroSheafSection_toNFin :
    zeroSheafSection k ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
  ext d T
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => rfl

/-- Every edge of the section is coCartesian. -/
theorem isCoCartesianEdge_zeroSheafSection [Algebra ℚ k] (e : (DGAlgebra k) _⦋1⦌) :
    IsCoCartesianEdge (moduleFamilyProj k) ((zeroSheafSection k).app _ e) := by
  let E : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
    (semifreeAlgebras k).Obj := e
  obtain ⟨f, hf, hI⟩ : ∃ f : (zeroSemifreeTuples k).obj (E.obj ⟨⟨0⟩⟩) ⟶
      (zeroSemifreeTuples k).obj (E.obj ⟨⟨1⟩⟩),
      (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        (zeroSheafSection k).app _ e ∧ ∀ n, (f.1.app n).indexHom = 𝟙 _ :=
    ⟨_, (CoherentNerve.eq_ofOrderFunctor_mk₁ (show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin 2))) (moduleTuples k).Obj from
        E.comp SSet (zeroSemifreeTuples k))).symm, fun n => rfl⟩
  rw [← hf]
  exact CoherentNerve.isCoCartesianEdge_pairing.{u, u + 1} (moduleTuplesToAlgebras k)
    (moduleTuplesToFinPtd k) (isConstantOnEdges_moduleTuplesToFinPtd k) (moduleFamilyProj k)
    (moduleFamilyProj_app k) fibration_moduleTuplesToAlgebras_map f
    (isStrictlyCoCartesianPair_of_genTuple f
      (fun n j => gensSingleEquiv ((zeroSemifreeTuple (E.obj ⟨⟨0⟩⟩)).levelModule n) j
        ((congrArg (fun γ => fibre γ j) (hI n)).trans (ModuleTuple.fibre_id j)))
      fun n j i => PEmpty.elim i)

namespace Prestack

variable {k} [Algebra ℚ k] (Y : Prestack k)

theorem zeroSheaf_mem :
    ((homVertexEquiv _ _ (dgPoints.algebra Y ≫ zeroSheafSection k), NFin.pt.{u + 1} 1) :
      ((ihom (dgPoints Y : SSet.{u + 1})).obj (moduleFamily k) ⊗ NFin.{u + 1}) _⦋0⦌) ∈
        (QCohTensor Y).obj (op ⦋0⦌) :=
  vertex_mem_QCohTensor Y _ _
    (by rw [Category.assoc, zeroSheafSection_toAlgebra, Category.comp_id])
    (by rw [Category.assoc, zeroSheafSection_toNFin, SSet.comp_const])
    (fun _ => isCoCartesianEdge_zeroSheafSection k _)

/-- The zero sheaf: at each dg point the module without generators. -/
def zeroSheaf : (QCoh Y : SSet.{u + 1}) _⦋0⦌ :=
  ⟨⟨_, zeroSheaf_mem Y⟩, (vertex_mem_fibre_iff _ _ _).2 rfl⟩

/-- The value of the zero sheaf at a dg point. -/
theorem evaluation_zeroSheaf (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ((evaluation Y y).app _ (zeroSheaf Y).1).1 =
      (zeroSheafSection k).app _ ((dgPoints.algebra Y).app _ y) := by
  refine (evaluation_eq_section Y y (zeroSheaf Y).1).trans ?_
  exact congrArg (fun s : (dgPoints Y : SSet.{u + 1}) ⟶ moduleFamily k => s.app (op ⦋0⦌) y)
    ((homVertexEquiv _ _).symm_apply_apply (dgPoints.algebra Y ≫ zeroSheafSection k))

end Prestack

end DerivedGeometry
