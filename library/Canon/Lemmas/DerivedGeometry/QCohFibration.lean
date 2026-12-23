import Canon.Lemmas.DerivedGeometry.FamilyPullback
import Canon.Lemmas.InfinityCat.RelativeNerveOverBase

/-!
# The family of the categories of quasi-coherent sheaves of a functor to prestacks

The symmetric monoidal categories `QCoh (G c)` of a functor `G` from `C` to prestacks form, with
their pullbacks, a coCartesian fibration over `Cᵒᵖ × Fin_*`.

## Main definitions and results

* `DerivedGeometry.QCohFibration.total G`, with its projection and the inclusions of the
  `QCoh (G c)`.
* `DerivedGeometry.QCohFibration.isCoCartesianFibration_proj`.
* `DerivedGeometry.QCohFibration.values`: the values of sheaves at dg points, which determine them.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.Monadicity InfinityCat.RelativeNerve
open Export (relativeNerve)

noncomputable section

namespace DerivedGeometry.QCohFibration

open Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {C : Type (u + 1)} [Category.{u} C]

section Total

variable (G : C ⥤ Prestack k)

/-- The categories `QCoh (G c)` with their pullbacks, as a diagram on `Cᵒᵖ`. -/
def diagram : AsSmall.{u + 1} Cᵒᵖ ⥤ SSet.{u + 1} where
  obj c := QCohTensor (G.obj (AsSmall.down.obj c).unop)
  map f := pullback (G.map (AsSmall.down.map f).unop)
  map_id c := by
    rw [CategoryTheory.Functor.map_id, unop_id, CategoryTheory.Functor.map_id, pullback_id]
  map_comp f g := by
    rw [CategoryTheory.Functor.map_comp, unop_comp, CategoryTheory.Functor.map_comp, pullback_comp]

/-- The maps of the diagram are the pullbacks. -/
theorem diagram_map_app {c c' : Cᵒᵖ} (f : c ⟶ c')
    {g : AsSmall.up.{u, u + 1, u + 1}.obj c ⟶ AsSmall.up.{u, u + 1, u + 1}.obj c'}
    (hg : g = AsSmall.up.{u, u + 1, u + 1}.map f) {d : SimplexCategoryᵒᵖ}
    (x : (QCohTensor (G.obj c.unop) : SSet.{u + 1}).obj d) :
    ((diagram G).map g).app d x = (pullback (G.map f.unop)).app d x := by
  subst hg
  rfl

/-- The diagram lies over pointed finite sets. -/
def diagramProj : diagram G ⟶ (Functor.const _).obj NFin.{u + 1} where
  app c := qcohProj (G.obj (AsSmall.down.obj c).unop)
  naturality _ _ f := pullback_proj (G.map (AsSmall.down.map f).unop)

/-- The family of the categories `QCoh (G c)` with their pullbacks. -/
abbrev total : SSet.{u + 1} :=
  relativeNerve (diagram G)

/-- The projection of the family to `Cᵒᵖ × Fin_*`. -/
abbrev proj : total G ⟶ nerve (AsSmall.{u + 1} Cᵒᵖ) ⊗ NFin.{u + 1} :=
  overProj (diagramProj G)

variable (C) in
/-- Pairs of chains as chains of pairs. -/
def toPairs : nerve (AsSmall.{u + 1} Cᵒᵖ) ⊗ NFin.{u + 1} ⟶ nerve (Cᵒᵖ × FinPtd.{u + 1}) where
  app _ := ↾fun x => ((x.1 ⋙ AsSmall.down : ComposableArrows Cᵒᵖ _).prod'
    (show ComposableArrows FinPtd.{u + 1} _ from x.2) : ComposableArrows (Cᵒᵖ × FinPtd.{u + 1}) _)
  naturality _ _ _ := rfl

/-- The inclusion of `QCoh (G c)` into the family. -/
abbrev inclusion (c : C) : (QCohTensor (G.obj c) : SSet.{u + 1}) ⟶ total G :=
  valueIncl (diagram G) (AsSmall.up.{u, u + 1, u + 1}.obj (op c))

/-- Pullbacks preserve coCartesian edges. -/
theorem isCoCartesianEdge_diagram_map {c c' : AsSmall.{u + 1} Cᵒᵖ} (f : c ⟶ c')
    (e : ((diagram G).obj c) _⦋1⦌) (he : IsCoCartesianEdge ((diagramProj G).app c) e) :
    IsCoCartesianEdge ((diagramProj G).app c') (((diagram G).map f).app _ e) :=
  have := quasicategory_dgAlgebra k
  (isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k)
    (G.map (AsSmall.down.map f).unop)).2 e he

/-- **The family of the categories `QCoh (G c)` is a coCartesian fibration over
`Cᵒᵖ × Fin_*`.** -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration (proj G) :=
  have := quasicategory_dgAlgebra k
  isCoCartesianFibration_overProj _ (isCoCartesianEdge_diagram_map G) fun _ =>
    (isSymmetricMonoidal_qcohProj
      (isCoCartesianFamily_moduleFamilyProj k) _).isCoCartesianFibration

end Total

/-! ### Values at dg points -/

/-- The values of quasi-coherent sheaves at dg points. -/
abbrev values (Y : Prestack k) :
    (dgPoints Y : SSet.{u + 1}) ⊗ (QCohTensor Y : SSet.{u + 1}) ⟶ moduleFamily k :=
  familiesMap (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1})

/-- Simplices of quasi-coherent sheaves are equal if their values at dg points and their pointed
finite sets are. -/
theorem sheaf_ext {Y : Prestack k} {n : ℕ} {s s' : (QCohTensor Y : SSet.{u + 1}) _⦋n⦌}
    (h : ∀ (m : SimplexCategory) (θ : m ⟶ ⦋n⦌) (z : (dgPoints Y : SSet.{u + 1}).obj (op m)),
      (values Y).app (op m) (z, (QCohTensor Y : SSet.{u + 1}).map θ.op s) =
        (values Y).app (op m) (z, (QCohTensor Y : SSet.{u + 1}).map θ.op s'))
    (h₀ : (qcohProj Y).app _ s = (qcohProj Y).app _ s') : s = s' := by
  refine yonedaEquiv.symm.injective (coCartesianSections_hom_ext
    ((uncurry_eq_familiesMap (yonedaEquiv.symm s)).trans
      (Eq.trans ?_ (uncurry_eq_familiesMap (yonedaEquiv.symm s')).symm)) ?_)
  · exact NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨z, t⟩ =>
      h d.unop (stdSimplex.objEquiv t) z)
  · exact (yonedaEquiv_symm_comp (X := (QCohTensor Y : SSet.{u + 1})) s (qcohProj Y)).trans
      ((congrArg yonedaEquiv.symm h₀).trans (yonedaEquiv_symm_comp s' (qcohProj Y)).symm)

/-- The value of a coCartesian edge of sheaves at an edge of dg points is coCartesian. -/
theorem isCoCartesianEdge_values {Y : Prestack k} (z : (dgPoints Y : SSet.{u + 1}) _⦋1⦌)
    (s : (QCohTensor Y : SSet.{u + 1}) _⦋1⦌) (hs : IsCoCartesianEdge (qcohProj Y) s) :
    IsCoCartesianEdge (moduleFamilyProj k) ((values Y).app (op ⦋1⦌) (z, s)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hm := isCoCartesianFamily_moduleFamilyProj k
  let D : SSet.{u + 1} := dgPoints Y
  let Q : SSet.{u + 1} := QCohTensor Y
  let w : (D ⊗ Q) _⦋2⦌ := (D.σ 0 z, Q.σ 1 s)
  have e : ∀ (i : Fin 3) {a : D _⦋1⦌} {b : Q _⦋1⦌}, D.δ i (D.σ 0 z) = a → Q.δ i (Q.σ 1 s) = b →
      (moduleFamily k).δ i ((values Y).app _ w) =
        (values Y).app _ ((a, b) : (D ⊗ Q) _⦋1⦌) := by
    rintro i _ _ rfl rfl
    exact (δ_naturality_apply (values Y) i w).symm
  refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) (e 1 (δ_comp_σ_succ_apply (i := 0) z)
    (δ_comp_σ_self_apply (i := 1) s))).mp (IsCoCartesianEdge.long_of_triangle hm.1.1 _ ?_ ?_)
  · refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) (e 2
      (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) z)
      (δ_comp_σ_succ_apply (i := 1) s))).mpr ?_
    exact (hm.1.isCoCartesianEdge_familiesProj_iff (g := dgPoints.algebra Y ▷ NFin) s).1 hs _
  · refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) (e 0 (δ_comp_σ_self_apply (i := 0) z)
      (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl s))).mpr ?_
    exact isCoCartesianEdge_familiesMap z _

end DerivedGeometry.QCohFibration

end
