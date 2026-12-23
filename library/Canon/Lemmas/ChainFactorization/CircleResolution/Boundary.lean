/-
The boundary of an annulus, and cyclic words as a model of an outgoing circle.
-/
import Canon.Lemmas.ChainFactorization.CircleResolution.Annuli

/-!
# Cyclic words as a model of an outgoing circle

The boundary of the annulus of a word is the sum of the annuli of shorter words after the discs that
merge letters.  So gluing in the annuli is a map of complexes, and it is a quasi-isomorphism.

* `ChainFactorization.CircleResolution.d_annulus`: the boundary of an annulus.
* `ChainFactorization.CircleResolution.isHomologyIso_circle`: the quasi-isomorphism.
-/

universe u

noncomputable section

namespace ChainFactorization.CircleResolution

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory TheoryCalabiYau DerivedExtension
  AnnulusFreeness ClosedSector

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- The values of the cone are those of its extended category. -/
def coneRealisation (N : LeftModule.{u, u, u, u} K (Open K d L)) :
    Realisation (coneTheory N) (coneModule N) where
  value _ := LinearEquiv.refl K _
  value_d _ _ := rfl
  value_perm _ _ := rfl
  value_act _ _ _ := rfl

/-- The part of a value of the cone in the functor itself. -/
def coneFst (N : LeftModule.{u, u, u, u} K (Open K d L)) (Y : Open K d L) :
    (coneModule N).obj Y →ₗ[K] N.obj Y :=
  LinearMap.fst K (N.obj Y) (N.obj Y)

theorem coneFst_act (N : LeftModule.{u, u, u, u} K (Open K d L)) {Y Z : Open K d L} (φ : Y ⟶ Z)
    (z : (coneModule N).obj Y) : coneFst N Z ((coneModule N).act φ z) = N.act φ (coneFst N Y z) :=
  rfl

theorem coneFst_coneIncl (N : LeftModule.{u, u, u, u} K (Open K d L)) (α : List (L × L))
    (x : N.obj (openObject α)) :
    coneFst N (openObject α) ((coneRealisation N).value α (coneIncl N α x)) = x :=
  rfl

variable (X : Open K d L)

/-- A value of a representable functor as a morphism. -/
def reprHom (Y : Open K d L) :
    (representable X).obj Y →ₗ[K] ((openInclusion K d L).obj X ⟶ (openInclusion K d L).obj Y) :=
  mapLinear (openInclusion K d L) X Y

theorem reprHom_act {Y Z : Open K d L} (φ : Y ⟶ Z) (x : (representable X).obj Y) :
    reprHom X Z ((representable X).act φ x) = reprHom X Y x ≫ (openInclusion K d L).map φ :=
  (openInclusion K d L).map_comp (x : X ⟶ Y) φ

theorem reprHom_reprId : reprHom X X (reprId X) = 𝟙 _ := (openInclusion K d L).map_id X

/-- A morphism to an open part followed by a surface. -/
def coneComp (Y : Open K d L) : (homFunctor (openInclusion K d L) (oneCircle K d L)).obj Y →ₗ[K]
    (coneModule (representable X)).obj Y →ₗ[K] ((openInclusion K d L).obj X ⟶ oneCircle K d L) :=
  (Linear.comp ((openInclusion K d L).obj X) ((openInclusion K d L).obj Y)
    (oneCircle K d L) ∘ₗ reprHom X Y ∘ₗ coneFst (representable X) Y).flip

theorem coneComp_act {Y Z : Open K d L} (φ : Y ⟶ Z)
    (g : (homFunctor (openInclusion K d L) (oneCircle K d L)).obj Z)
    (z : (coneModule (representable X)).obj Y) :
    coneComp X Y ((homFunctor (openInclusion K d L) (oneCircle K d L)).act φ g) z =
      coneComp X Z g ((coneModule (representable X)).act φ z) := by
  change reprHom X _ (coneFst (representable X) _ z) ≫ (openInclusion K d L).map φ ≫ g =
    reprHom X _ (coneFst (representable X) _ ((coneModule (representable X)).act φ z)) ≫ g
  rw [coneFst_act, reprHom_act, Category.assoc]

/-- The tensor product with a representable functor in the surfaces from its object. -/
def coneEval : coendModule (homFunctor (openInclusion K d L) (oneCircle K d L))
    (coneModule (representable X)) →ₗ[K] ((openInclusion K d L).obj X ⟶ oneCircle K d L) :=
  coendDesc (coneComp X) (coneComp_act X)

theorem coneEval_coendClass {Y : Open K d L}
    (g : (homFunctor (openInclusion K d L) (oneCircle K d L)).obj Y)
    (z : (coneModule (representable X)).obj Y) :
    coneEval X (coendClass (homFunctor (openInclusion K d L) (oneCircle K d L))
      (coneModule (representable X)) Y g z) = coneComp X Y g z := by
  rw [coneEval, coendDesc_coendClass _ (coneComp_act X)]

/-- The annuli after a morphism to the intervals of a word. -/
def circleAfter : Words (representable X) →ₗ[K]
    ((openInclusion K d L).obj X ⟶ oneCircle K d L) :=
  onWords _ fun W => Linear.rightComp K _ (annulus K d W) ∘ₗ reprHom X (wordObject W)

theorem circleAfter_incl (W : ClosedWord L) (x : (representable X).obj (wordObject W)) :
    circleAfter X (incl (representable X) W x) = reprHom X _ x ≫ annulus K d W :=
  onWords_incl _ _ W _

theorem coneEval_wordClass (W : ClosedWord L) (x : (representable X).obj (wordObject W)) :
    coneEval X (wordClass (coneModule (representable X)) W
      ((coneRealisation (representable X)).value _ (coneIncl (representable X) _ x))) =
        reprHom X _ x ≫ annulus K d W := by
  rw [wordClass, LinearMap.comp_apply]
  refine (coneEval_coendClass X _ _).trans ?_
  change reprHom X _ (coneFst _ _ ((coneModule (representable X)).act (wordHom W) _)) ≫
    annulusGen K d W = _
  rw [coneFst_act, coneFst_coneIncl, reprHom_act, annulus, Category.assoc]

theorem coneEval_circleMap (r : Words (representable X)) :
    coneEval X (circleMap (coneRealisation (representable X)) (toCone _ r)) = circleAfter X r := by
  refine LinearMap.congr_fun (f := coneEval X ∘ₗ circleMap (coneRealisation (representable X)) ∘ₗ
    toCone _) (g := circleAfter X) (words_ext fun W x => ?_) r
  simp only [LinearMap.comp_apply]
  rw [toCone_incl, circleMap_incl, coneEval_wordClass, circleAfter_incl]

theorem toCone_boundary (N : LeftModule.{u, u, u, u} K (Open K d L)) (r : Words N) :
    toCone N ((wordBar N).boundary r) = (coneTheory N).wordCyclicBar.boundary (toCone N r) :=
  CyclicBar.map_boundary (B := (coneTheory N).wordCyclicBar) (C := wordBar N) (fun h => h)
    (toCone_innerD N) (toCone_rotate N) (toCone_mergeAt N) r

theorem annulusGen_mem (W : ClosedWord L) : annulusGen K d W ∈ homDeg _ _ ((W.size : ℤ) - 1) :=
  chainClass_genCell_mem W

theorem d_reprId (X : Open K d L) : (representable X).d X (reprId X) = 0 :=
  (closed (Open K d L)).id_mem X

theorem boundary_incl_reprId (W : ClosedWord L) :
    (wordBar (representable (wordObject W : Open K d L))).boundary
      (incl _ W (reprId (wordObject W))) =
        mergeSum (representable (wordObject W : Open K d L)) W.size
          (incl _ W (reprId (wordObject W))) := by
  rw [boundary_incl_eq, innerD, onWords_incl, LinearMap.smul_apply, LinearMap.comp_apply,
    d_reprId, map_zero, smul_zero, zero_add]

theorem coneEval_coendD {Y : Open K d L} {p : ℤ}
    {g : (homFunctor (openInclusion K d L) (oneCircle K d L)).obj Y}
    (hg : g ∈ (homFunctor (openInclusion K d L) (oneCircle K d L)).deg Y p)
    {z : (coneModule (representable X)).obj Y} (hz : (coneModule (representable X)).d Y z = 0) :
    coneEval X (coendD (homFunctor (openInclusion K d L) (oneCircle K d L))
      (coneModule (representable X)) (coendClass _ _ Y g z)) =
        coneComp X Y ((homFunctor (openInclusion K d L) (oneCircle K d L)).d Y g) z := by
  rw [coendD_coendClass _ _ hg, hz, map_zero, smul_zero, add_zero, coneEval_coendClass]

theorem coneModule_d_act_reprId (W : ClosedWord L) :
    (coneModule (representable (wordObject W : Open K d L))).d _
      ((coneModule (representable (wordObject W))).act (wordHom W)
        ((coneRealisation (representable (wordObject W))).value _
          (coneIncl (representable (wordObject W)) _ (reprId (wordObject W))))) = 0 := by
  rw [LeftModule.d_act _ _ (closedDegZero_wordHom W).1, (closedDegZero_wordHom W).2, map_zero,
    LinearMap.zero_apply, zero_add, Int.negOnePow_zero, one_smul, ← (coneRealisation _).value_d,
    d_coneIncl, d_reprId, map_zero, map_zero, map_zero]

/-- **The boundary of an annulus.** -/
theorem d_annulus (W : ClosedWord L) : ChainDGCategory.d _ _ (annulus K d W) =
    circleAfter (wordObject W) (mergeSum (representable (wordObject W)) W.size
      (incl _ W (reprId (wordObject W)))) := by
  have h := congrArg (coneEval (wordObject W)) (circleMap_boundary
    (coneRealisation (representable (wordObject W : Open K d L)))
    (toCone _ (incl _ W (reprId (wordObject W)))))
  rw [← toCone_boundary, coneEval_circleMap, boundary_incl_reprId, toCone_incl, circleMap_incl,
    wordClass, LinearMap.comp_apply] at h
  refine Eq.trans ?_ (h.trans (coneEval_coendD (wordObject W) (chainClass_genCell_mem W)
    (coneModule_d_act_reprId W))).symm
  change _ = reprHom _ _ (coneFst _ _ ((coneModule (representable (wordObject W))).act (wordHom W)
    ((coneRealisation (representable (wordObject W))).value _
      (coneIncl (representable (wordObject W)) _ (reprId (wordObject W)))))) ≫
        ChainDGCategory.d _ _ (annulusGen K d W)
  rw [coneFst_act, coneFst_coneIncl, reprHom_act, reprHom_reprId, Category.id_comp, annulus,
    d_comp _ (annulusGen_mem W), ← (openInclusion K d L).map_d, (closedDegZero_wordHom W).2,
    show (openInclusion K d L).map 0 = 0 from map_zero (mapLinear (openInclusion K d L) _ _),
    Limits.zero_comp, smul_zero, add_zero]

variable (a y : OpenClosed K d L)

/-- A value as a natural transformation from a representable functor. -/
def besideAct {X : Open K d L} (x : (besideModule a y).obj X) (Y : Open K d L) :
    (representable X).obj Y →ₗ[K] (besideModule a y).obj Y :=
  ((besideModule a y).act.flip x : (X ⟶ Y) →ₗ[K] _)

variable {a y}

theorem besideAct_act {X : Open K d L} (x : (besideModule a y).obj X) {Y Z : Open K d L}
    (φ : Y ⟶ Z) (ψ : (representable X).obj Y) :
    besideAct a y x Z ((representable X).act φ ψ) =
      (besideModule a y).act φ (besideAct a y x Y ψ) :=
  (besideModule a y).act_comp (ψ : X ⟶ Y) φ x

theorem besideAct_reprId {X : Open K d L} (x : (besideModule a y).obj X) :
    besideAct a y x X (reprId X) = x := (besideModule a y).act_id x

theorem circle_besideAct {X : Open K d L} (x : (besideModule a y).obj X)
    (r : Words (representable X)) :
    circle a y (mapWords (besideAct a y x) r) =
      beside a y X x ≫ tensorHom (circleAfter X r) (𝟙 y) := by
  refine LinearMap.congr_fun (f := circle a y ∘ₗ mapWords (besideAct a y x))
    (g := Linear.leftComp K _ (beside a y X x) ∘ₗ tensorHom.flip (𝟙 y) ∘ₗ circleAfter X)
    (words_ext fun W φ => ?_) r
  simp only [LinearMap.comp_apply]
  rw [mapWords_incl, circle_incl, circleAfter_incl]
  change _ = beside a y X x ≫ tensorHom (reprHom X _ φ ≫ annulus K d W) (𝟙 y)
  rw [← tensorHom_id_comp, ← Category.assoc]
  rfl

theorem annulus_mem (W : ClosedWord L) : annulus K d W ∈ homDeg _ _ ((W.size : ℤ) - 1) := by
  have h := comp_mem ((openInclusion K d L).map_mem (closedDegZero_wordHom (K := K) (d := d) W).1)
    (annulusGen_mem W)
  rwa [zero_add] at h

variable (a y) in
/-- The annuli beside `y` form a map of complexes. -/
theorem circle_boundary (r : Words (besideModule a y)) :
    circle a y ((wordBar _).boundary r) = ChainDGCategory.d _ _ (circle a y r) := by
  refine LinearMap.congr_fun (f := circle a y ∘ₗ (wordBar _).boundary)
    (g := ChainDGCategory.d _ _ ∘ₗ circle a y) (words_ext fun W x => ?_) r
  simp only [LinearMap.comp_apply]
  have hA := tensorHom_mem (annulus_mem (K := K) (d := d) W) (id_mem y)
  rw [add_zero] at hA
  have h := mapWords_mergeSum (besideAct_act x) W.size (incl _ W (reprId (wordObject W)))
  rw [mapWords_incl, besideAct_reprId] at h
  rw [boundary_incl_eq, map_add, ← h, circle_besideAct, ← d_annulus, circle_incl, d_comp _ hA,
    d_tensorHom_id, innerD, onWords_incl, LinearMap.smul_apply, map_zsmul, LinearMap.comp_apply,
    circle_incl, add_comm]
  rfl

/-- **Cyclic words compute the surfaces with an outgoing circle**, beside every object, from the
objects without circles. -/
theorem isHomologyIso_circle (a : Open K d L) (y : OpenClosed K d L) :
    IsHomologyIso (wordBar (besideModule ((openInclusion K d L).obj a) y)).boundary
      (ChainDGCategory.d _ _) (circle ((openInclusion K d L).obj a) y) := by
  set U := wordBarUnits (besideModule ((openInclusion K d L).obj a) y)
  let g := Submodule.liftQ U.degenerate (circle _ y) (degenerate_le_ker_circle _ y)
  have hg : Function.Bijective g := ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _
    (ker_circle y a).le), fun c => by
      obtain ⟨x, rfl⟩ := circle_surjective y a c
      exact ⟨Submodule.Quotient.mk x, rfl⟩⟩
  exact U.isHomologyIso_mkQ_degenerate.comp (IsHomologyIso.of_bijective
    (Submodule.linearMap_qext _ (LinearMap.ext fun x => circle_boundary _ y x)) hg)

end ChainFactorization.CircleResolution
