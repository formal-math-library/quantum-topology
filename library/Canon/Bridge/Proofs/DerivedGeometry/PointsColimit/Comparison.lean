import Canon.Bridge.Proofs.InfinityCat.CatLimits.CellInduction
import Canon.Bridge.Proofs.InfinityCat.CatLimits.StrictPullback
import Canon.Bridge.Proofs.InfinityCat.CoherentColimit.LastVertex
import Canon.Bridge.Proofs.InfinityCat.CoherentColimit.Point
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PointFamilies
import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPointsLastVertex
import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPointsRestriction
import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPointsSheaf
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Strict families of points are the cocones in the infinity-category of dg algebras

For a diagram of polynomial algebras over a `ℚ`-algebra and a semifree algebra `S`, the map from
the strict families of points in `S` to the cocones with vertex `S` is a weak equivalence. Both
sides are glued from simplices; on a simplex both restrict to the last vertex by weak
equivalences, and on a point both are the maps out of one polynomial algebra.

## Main results

* `DerivedGeometry.mapsToPoints_pointsToCocones`: the triangle with maps out of an algebra.
* `DerivedGeometry.isWeakEquivalence_pointsToCocones`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Limits HomotopicalAlgebra
  InfinityCat SSet.modelCategoryQuillen

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {K : SSet.{u}} (p : K ⟶ nerve (PolynomialAlgebraCat k))
  (S : SemifreeObj k)

/-- The simplices of maps out of an algebra with a family of points give the cocones of the
family's strict cocone composed with them. -/
theorem mapsToPoints_pointsToCocones {C : Over K} {R : SemifreeObj k}
    (c : PointsFamily (C.hom ≫ p) (cycleAlgebra R.1)) :
    SSet.uliftFunctor.{u + 1, u}.map (mapsToPoints c S.1) ≫ pointsToCoconesApp p S C =
      (pointsStrictCocone c).postcompFibre S := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun f => ?_)
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  refine Eq.trans (congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)) ?_
  refine altSlice.obj_ext ?_ (comp_const _ _)
  have hid : (SSet.yonedaEquiv (n := n.unop)).symm
      (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.{u + 1}.obj n.unop))) = 𝟙 _ :=
    Equiv.symm_apply_apply _ _
  refine Eq.trans ?_ (prismCocone_mapsToPoints (S := S) c (m := n.unop) f.down)
  refine Eq.trans ?_ (Category.id_comp _)
  refine congrArg (· ≫ _) ?_
  refine Eq.trans (congrArg (fun g => MonoidalCategoryStruct.whiskerRight
    (MonoidalCategoryStruct.whiskerLeft _ g) _) hid) ?_
  rw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight]

variable [Algebra ℚ k]

instance kanComplex_semifreeHom (X Y : SemifreeObj k) : SSet.KanComplex (sHom X Y) :=
  kanComplex_mapsUnderForms Y.1 X.2

/-- On the point the strict families are the cocones. -/
theorem isWeakEquivalence_pointsToCocones_point (C : Over K)
    (e : C.left = (Δ[0] : SSet.{u})) :
    HigherCat.IsWeakEquivalence (pointsToCoconesApp p S C) := by
  obtain ⟨L, _, s⟩ := C
  change L = _ at e
  subst e
  let C' : Over K := Over.mk s
  change HigherCat.IsWeakEquivalence (pointsToCoconesApp p S C')
  let q := C'.hom ≫ p
  have := isIso_mapsToPoints_tautologicalFamily q S.1
  have key := (pointsStrictCocone
    (S := polynomialDGAlgebra k (pointAlgebra q).arity) (tautologicalFamily q)
      ).isWeakEquivalence_postcompFibre_point (polynomialDiagram_point q)
      (fun _ σ j _ s => pointsStrictCocone_tautologicalFamily q σ j s) S
  have h := mapsToPoints_pointsToCocones p S (C := C')
    (R := polynomialDGAlgebra k (pointAlgebra q).arity) (tautologicalFamily q)
  refine (HigherCat.isWeakEquivalence_of_isIso
    (SSet.uliftFunctor.{u + 1, u}.map (mapsToPoints (tautologicalFamily q) S.1))).of_comp_left ?_
  exact h.symm ▸ key

/-- Restriction of strict families along a monomorphism of shapes is a Kan fibration. -/
theorem fibration_strictPointsMap {C C' : Over K} (g : C ⟶ C') [Mono g.left] :
    Fibration (strictPointsMap p S.1 g) := by
  have := fibration_strictPointsRestrict_of_mono (p := C'.hom ≫ p) (S := S.1) g.left
  rw [strictPointsMap]
  infer_instance

/-- An identification is a weak equivalence. -/
theorem isWeakEquivalence_eqToHom {A B : SSet.{u}} (h : A = B) :
    HigherCat.IsWeakEquivalence (eqToHom h) := by
  subst h
  exact HigherCat.isWeakEquivalence_of_isIso (𝟙 A)

/-- Restriction of strict families to the last vertex of a simplex is a weak equivalence. -/
theorem isWeakEquivalence_strictPointsMap_lastVertex {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ K) :
    HigherCat.IsWeakEquivalence (strictPointsMap p S.1
      (Over.homMk (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))) :
        Over.mk (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) ≫ s) ⟶
          Over.mk s)) :=
  (isWeakEquivalence_strictPointsRestrict_lastVertex (S := S.1) (s ≫ p)).comp
    (isWeakEquivalence_eqToHom _)

/-- Strict families are cocones on every simplex. -/
theorem isWeakEquivalence_pointsToCocones_simplex {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ K) :
    HigherCat.IsWeakEquivalence ((pointsToCocones p S).app (op (Over.mk s))) := by
  have := quasicategory_dgAlgebra k
  let g : Over.mk (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) ≫ s) ⟶
      Over.mk s :=
    Over.homMk (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)))
  have hF : HigherCat.IsWeakEquivalence
      ((strictPointsFunctor p S.1 ⋙ SSet.uliftFunctor.{u + 1, u}).map g.op) :=
    (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1 ((SSet.Ulift.isWeakEquivalence_map_iff _).2
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
        (isWeakEquivalence_strictPointsMap_lastVertex p S s)))
  have hG := isWeakEquivalence_sliceFamily_lastVertex (polynomialDiagram p)
    (CoherentNerve.vertexOf S) s
  refine hG.of_comp_right ?_
  rw [← (pointsToCocones p S).naturality g.op]
  exact hF.comp (isWeakEquivalence_pointsToCocones_point p S _ rfl)

/-- Strict families of points are the cocones. -/
theorem isWeakEquivalence_pointsToCocones (C : Over K) :
    HigherCat.IsWeakEquivalence ((pointsToCocones p S).app (op C)) := by
  have := quasicategory_dgAlgebra k
  let F := strictPointsFunctor p S.1 ⋙ SSet.uliftFunctor.{u + 1, u}
  let G := sliceFamily (polynomialDiagram p) (CoherentNerve.vertexOf S)
  have hFk : ∀ C, SSet.KanComplex (F.obj C) := fun C =>
    (SSet.Ulift.kanComplex_iff _).2 (kanComplex_strictPoints (C.unop.hom ≫ p) S.1)
  have hGk : ∀ C, SSet.KanComplex (G.obj C) := fun C =>
    kanComplex_sliceFamily_obj (polynomialDiagram p) (CoherentNerve.vertexOf S) C
  refine (SSet.isEquivalence_iff_isWeakEquivalence _).1 (CatLimits.isEquivalence_app_of_simplices (F := F) (G := G) (pointsToCocones p S)
    (isSheafOnSimplicesOver_strictPointsFunctor p S.1)
    (isSheafOnSimplicesOver_sliceFamily _ _) (fun n s => ?_) (fun n s => ?_) (fun n s => ?_)
      C)
  · have : Mono (CatLimits.boundaryOver s).left := inferInstanceAs (Mono ∂Δ[n].ι)
    have := fibration_strictPointsMap p S (CatLimits.boundaryOver s)
    have : Fibration (F.map (CatLimits.boundaryOver s).op) :=
      SSet.Ulift.fibration_map (strictPointsMap p S.1 (CatLimits.boundaryOver s))
    exact isIsofibration_of_fibration _
  · have : Mono (CatLimits.boundaryOver s).left := inferInstanceAs (Mono ∂Δ[n].ι)
    exact isIsofibration_sliceFamily_map _ _ _
  · exact (SSet.isEquivalence_iff_isWeakEquivalence _).2
      (isWeakEquivalence_pointsToCocones_simplex p S s)

end DerivedGeometry
