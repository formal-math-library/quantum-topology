/-
Pairs over a cospan, along a homotopy of one leg.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapBase
import Canon.FusionFieldTheory.Proofs.FixedPoints.ComponentFibres
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Fibres of a square whose end is moved by a homotopy

Let a map into the fibre product of `v : R' ⟶ B` and a fibration `bd : E ⟶ B` have empty or
contractible homotopy fibres, let `ψ : R' ⟶ R` be a weak equivalence and let `h` be paths from
`v` to `ψ ≫ b`. Then so has the map into the fibre product of `b` with the cells with a path from
their boundary, and so has the map of homotopy fibres over every point of `R`.

* `FusionFieldTheory.movedEnd`: a pair moved along the paths.
* `FusionFieldTheory.isWeakEquivalence_moveEnd`: moving is a weak equivalence.
* `FusionFieldTheory.liftsFrom_hoPullback_snd_movedFibreMap`: the map of fibres.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  HomotopicalAlgebra HigherCat

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

variable {W R R' E B : SSet.{0}} (bd : E ⟶ B) (h : R' ⟶ pathSpace B) (ψ : R' ⟶ R) (b : R ⟶ B)
  (hb : h ≫ pathSpace.ev B 1 = ψ ≫ b)

include hb

/-- A cell over the start of the paths, with the path from its boundary to their end. -/
def movedEnd {q : W ⟶ R'} {e : W ⟶ E} (w : q ≫ h ≫ pathSpace.ev B 0 = e ≫ bd) :
    W ⟶ hoPullback bd (𝟙 B) :=
  hoPullback.mk e (q ≫ ψ ≫ b) (q ≫ h) (by rw [Category.assoc, w])
    (by rw [Category.comp_id, Category.assoc, hb])

/-- The end of a moved pair. -/
theorem movedEnd_snd {q : W ⟶ R'} {e : W ⟶ E} (w : q ≫ h ≫ pathSpace.ev B 0 = e ≫ bd) :
    movedEnd bd h ψ b hb w ≫ hoPullback.snd bd (𝟙 B) = (q ≫ ψ) ≫ b := by
  rw [movedEnd, hoPullback.mk_snd, Category.assoc]

/-- The pairs over the starts of the paths moved to their ends. -/
def moveEnd : pullback (h ≫ pathSpace.ev B 0) bd ⟶ pullback b (hoPullback.snd bd (𝟙 B)) :=
  pullback.lift (pullback.fst _ _ ≫ ψ) (movedEnd bd h ψ b hb pullback.condition)
    (movedEnd_snd bd h ψ b hb _).symm

omit hb in
/-- A cell over the start of a path, with that path, over the end of the path. -/
def pathCell : pullback (pathSpace.ev B 0) bd ⟶
    pullback (pathSpace.ev B 1) (hoPullback.snd bd (𝟙 B)) :=
  pullback.lift (pullback.fst _ _)
    (hoPullback.mk (pullback.snd _ _) (pullback.fst _ _ ≫ pathSpace.ev B 1) (pullback.fst _ _)
      pullback.condition.symm (Category.comp_id _))
    (hoPullback.mk_snd _ _ _ _ _).symm

omit hb in
/-- The cells over the starts of paths are those over their ends, being a section of a trivial
projection. -/
theorem isWeakEquivalence_pathCell [SSet.KanComplex B] [SSet.KanComplex E] [Fibration bd] :
    Canon.IsWeakEquivalence (pathCell bd) := by
  have : Fibration (hoPullback.snd bd (𝟙 B)) := fibration_hoPullback_snd bd (𝟙 B)
  have := kanComplex_pathSpace B
  let π := pullback.snd (pathSpace.ev B 1) (hoPullback.snd bd (𝟙 B))
  let π' := pullback.snd (𝟙 B) (hoPullback.snd bd (𝟙 B))
  have : IsIso π' := inferInstance
  have hπ : Canon.IsWeakEquivalence π := by
    rw [show π = pullback.map _ _ _ _ (pathSpace.ev B 1) (𝟙 _) (𝟙 _) rfl (by simp) ≫ π' by
      rw [pullback.lift_snd, Category.comp_id]]
    exact (CobordismLow.Slices.isWeakEquivalence_pullback_map_flip _ _
      ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_pathSpace_ev B 1)) (.of_isIso _)
      (.of_isIso _)).comp (.of_isIso _)
  refine (Canon.IsWeakEquivalence.comp_iff_left hπ).1 ?_
  have : IsIso (pathCell bd ≫ π) := by
    refine ⟨pullback.lift (hoPullback.path bd (𝟙 B)) (hoPullback.fst bd (𝟙 B))
      (hoPullback.condition₀ bd (𝟙 B)).symm, ?_, ?_⟩
    · refine pullback.hom_ext ?_ ?_ <;>
        simp [π, pathCell, pullback.lift_fst, pullback.lift_snd, hoPullback.mk_fst,
          hoPullback.mk_path]
    · refine hoPullback.hom_ext ?_ ?_ ?_
      · simp [π, pathCell, pullback.lift_snd, hoPullback.mk_fst]
      · simpa [π, pathCell, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
          hoPullback.mk_snd] using (hoPullback.condition₁ bd (𝟙 B)).symm
      · simp [π, pathCell, pullback.lift_fst, pullback.lift_snd_assoc, hoPullback.mk_path]
  exact Canon.IsWeakEquivalence.of_isIso _

/-- **Moving the ends is a weak equivalence.** -/
theorem isWeakEquivalence_moveEnd [SSet.KanComplex R] [SSet.KanComplex R'] [SSet.KanComplex B]
    [SSet.KanComplex E] [Fibration bd] (hψ : Canon.IsWeakEquivalence ψ) :
    Canon.IsWeakEquivalence (moveEnd bd h ψ b hb) := by
  have : Fibration (hoPullback.snd bd (𝟙 B)) := fibration_hoPullback_snd bd (𝟙 B)
  have := kanComplex_pathSpace B
  have : Fibration (pullback.fst (pathSpace.ev B 0) bd) :=
    fibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
  have : Fibration (pullback.fst (pathSpace.ev B 1) (hoPullback.snd bd (𝟙 B))) :=
    fibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
  -- base change along the paths, then along the weak equivalence
  have e : moveEnd bd h ψ b hb = (pullbackRightPullbackFstIso (pathSpace.ev B 0) bd h).inv ≫
      pullback.map h (pullback.fst _ _) h (pullback.fst _ _) (𝟙 _) (pathCell bd) (𝟙 _) (by simp)
        ((Category.comp_id _).trans (pullback.lift_fst _ _ _).symm) ≫
      (pullbackRightPullbackFstIso (pathSpace.ev B 1) (hoPullback.snd bd (𝟙 B)) h).hom ≫
      pullback.map _ _ b (hoPullback.snd bd (𝟙 B)) ψ (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hb) (by simp) := by
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, moveEnd, pullback.map, pullback.lift_fst]
      rw [pullbackRightPullbackFstIso_hom_fst_assoc, pullback.lift_fst_assoc, Category.assoc,
        Category.id_comp, pullbackRightPullbackFstIso_inv_fst_assoc]
    · simp only [Category.assoc, moveEnd, pullback.map, pullback.lift_snd, Category.comp_id]
      rw [pullbackRightPullbackFstIso_hom_snd, pullback.lift_snd_assoc, Category.assoc, pathCell,
        pullback.lift_snd]
      refine hoPullback.hom_ext ?_ ?_ ?_
      · simp only [Category.assoc, movedEnd, hoPullback.mk_fst]
        exact (pullbackRightPullbackFstIso_inv_snd_snd (pathSpace.ev B 0) bd h).symm
      · simp only [Category.assoc, movedEnd, hoPullback.mk_snd]
        rw [pullbackRightPullbackFstIso_inv_snd_fst_assoc, hb]
      · simp only [Category.assoc, movedEnd, hoPullback.mk_path]
        exact (pullbackRightPullbackFstIso_inv_snd_fst (pathSpace.ev B 0) bd h).symm
  rw [e]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp
    ((CobordismLow.Slices.isWeakEquivalence_pullback_map_flip _ _ (.of_isIso _)
      (isWeakEquivalence_pathCell bd) (.of_isIso _)).comp
        ((Canon.IsWeakEquivalence.of_isIso _).comp
          (CobordismLow.Slices.isWeakEquivalence_pullback_map_flip _ _ hψ (.of_isIso _)
            (.of_isIso _))))

/-- **The map of fibres with moved ends** has homotopy fibres filling boundaries of positive
dimension when the map into the pairs at the start has. -/
theorem liftsFrom_hoPullback_snd_movedFibreMap [SSet.KanComplex W] [SSet.KanComplex R]
    [SSet.KanComplex R'] [SSet.KanComplex B] [SSet.KanComplex E] [Fibration bd]
    {T : SSet.{0}} [SSet.KanComplex T]
    (hψ : Canon.IsWeakEquivalence ψ) {q : W ⟶ R'} {e : W ⟶ E}
    (w : q ≫ h ≫ pathSpace.ev B 0 = e ≫ bd)
    (hm : LiftsFrom (hoPullback.snd (pullback.lift q e w) (𝟙 _)) 1) (r : T ⟶ R) :
    LiftsFrom (hoPullback.snd
      (hoPullback.map (f := q ≫ ψ) (g := r) (f' := hoPullback.snd bd (𝟙 B)) (g' := r ≫ b)
        (movedEnd bd h ψ b hb w) (𝟙 _) b (movedEnd_snd bd h ψ b hb w).symm
        (Category.id_comp _).symm) (𝟙 _)) 1 := by
  have : Fibration (hoPullback.snd bd (𝟙 B)) := fibration_hoPullback_snd bd (𝟙 B)
  have := kanComplex_hoPullback bd (𝟙 B)
  refine liftsFrom_hoPullback_snd_fibreMap (movedEnd_snd bd h ψ b hb w).symm ?_ r
  have : Fibration (pullback.fst b (hoPullback.snd bd (𝟙 B))) :=
    fibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
  have : SSet.KanComplex (pullback b (hoPullback.snd bd (𝟙 B))) :=
    isFibrant_of_fibration (pullback.fst b (hoPullback.snd bd (𝟙 B)))
  have : Fibration (pullback.fst (h ≫ pathSpace.ev B 0) bd) :=
    fibration_of_isPullback (IsPullback.of_hasPullback _ _).flip
  have : SSet.KanComplex (pullback (h ≫ pathSpace.ev B 0) bd) :=
    isFibrant_of_fibration (pullback.fst (h ≫ pathSpace.ev B 0) bd)
  refine (liftsFrom_hoPullback_snd_iff (α := 𝟙 _) (k := moveEnd bd h ψ b hb) ?_
    (isWeakEquivalence_of_isIso _)
    ((Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_moveEnd bd h ψ b hb hψ))).1 hm
  refine Eq.trans ?_ (Category.id_comp _).symm
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, moveEnd, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst]
  · rw [Category.assoc, moveEnd, pullback.lift_snd, pullback.lift_snd]
    refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, movedEnd, movedEnd, hoPullback.mk_fst, hoPullback.mk_fst,
        pullback.lift_snd]
    · rw [Category.assoc, movedEnd, movedEnd, hoPullback.mk_snd, hoPullback.mk_snd,
        pullback.lift_fst_assoc]
    · rw [Category.assoc, movedEnd, movedEnd, hoPullback.mk_path, hoPullback.mk_path,
        pullback.lift_fst_assoc]

end FusionFieldTheory
