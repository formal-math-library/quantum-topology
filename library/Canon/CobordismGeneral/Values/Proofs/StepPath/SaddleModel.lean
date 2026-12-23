import Canon.CobordismGeneral.Generation.Proofs.Exports.SaddleFamily
import Canon.CobordismGeneral.Generation.Proofs.Models.ProfileMap
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.MemberClasses

/-!
# Maps of parts given by saddles of the plane of times

A planar function on intervals over an index in `j + 3` directions gives a map of a part of that
index with parameters into the bordisms of index at most `c + 1`, when on the labelled faces of
the part it is a planar model whose critical points are saddles, positive on a vector killed by
the covector of the label.  So moving such data gives paths of maps of the part.

## Main definitions

* `CobordismGeneral.Values.IsSaddleModel`: the conditions.
* `CobordismGeneral.Values.IsSaddleModel.map`: the map with parameters.
* `CobordismGeneral.Values.IsSaddleModel.saddleMap`: the map with the label of the saddle.

## Main results

* `CobordismGeneral.Values.IsSaddleModel.map_app`: its simplices.
* `CobordismGeneral.Values.IsSaddleModel.map_congr`, `saddleMap_congr`: equal data at two
  parameters give one map.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat
open CobordismLow CobordismGeneral.Generation
open CobordismLow.Local (insertParam)

noncomputable section

namespace CobordismGeneral.Values

variable {j c : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (j + 3) → SimplexCategory}
  (s : LowerSet (Local.Face 1 k)) (E : MovingGrid P fun r ↦ (k r).len) (q : Coord 2 × P → ℝ)
  (w : C(P, Coord 2)) (B : C(P, FramingSpace (c + 2) (j + 3)))

/-- On the labelled faces of a part a planar function is a planar model with saddles only,
positive on a vector killed by the covector. -/
structure IsSaddleModel : Prop where
  /-- The function is smooth along fibres. -/
  smooth : IsSmoothAlongFibres q univ
  /-- The vectors fit into the coordinates. -/
  le : c ≤ j + 1
  /-- The labelled faces are planar models. -/
  planar : ∀ {d : Local.Index (j + 3)} (z : Local.Index.mk 1 k ⟶ d), Local.face z ∈ s →
    (colour z).isSome → IsPlanarModel (faceGrid E z) q B
  /-- The covector does not vanish. -/
  ne_zero : ∀ p, w p ≠ 0
  /-- Over labelled faces the critical points are saddles. -/
  saddle : ∀ {d : Local.Index (j + 3)} (z : Local.Index.mk 1 k ⟶ d), Local.face z ∈ s →
    (colour z).isSome → ∀ p, ∀ t ∈ planeSpan (faceGrid E z) p, fibreDeriv q (t, p) = 0 →
    fderiv ℝ (fderiv ℝ fun t ↦ q (t, p)) t (Pi.single 0 1) (Pi.single 0 1) *
        fderiv ℝ (fderiv ℝ fun t ↦ q (t, p)) t (Pi.single 1 1) (Pi.single 1 1) <
      fderiv ℝ (fderiv ℝ fun t ↦ q (t, p)) t (Pi.single 0 1) (Pi.single 1 1) ^ 2 ∧
    ∃ v, 0 < fderiv ℝ (fderiv ℝ fun t ↦ q (t, p)) t v v ∧ w p ⬝ᵥ v = 0

variable {s E q w B}

namespace IsSaddleModel

variable (h : IsSaddleModel s E q w B)
include h

/-- The faces of the part are placed models. -/
theorem isProfileModel {d : Local.Index (j + 3)} (z : Local.Index.mk 1 k ⟶ d)
    (hz : Local.face z ∈ s) :
    IsProfileModel (faceGrid E z) (timedRows B) (planeProfile q) (modelForm B c)
      (standardFrame (j + 2) P) (colour z) where
  smooth := isSmoothAlongFibres_planeProfile h.smooth
  nondeg := modelForm_nondeg B (by have := h.le; omega) fun hk ↦ by omega
  continuousOn_frame := (standardFrame (j + 2) P).continuous.continuousOn
  frame_indep x _ := linearIndependent_standardFrame x
  regular ho := ((h.planar z hz ho).isProfileModel (standardFrame (j + 2) P).continuous
    linearIndependent_standardFrame).regular ho

variable [T2Space P] (tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3)))
  (htag : ∀ x (l : Fin (c + 1)) (hl : (l : ℕ) < j + 3), tag x ⟨l, hl⟩ =
    Fin.append (fun i : Fin c ↦ (B x.2).1 (Fin.castAdd 2 i))
      (fun _ : Fin 1 ↦ planeVector (B x.2).1 (w x.2)) l)
  (hB : ∀ p i l, (B p).1 i ⬝ᵥ (B p).1 l = if i = l then 1 else 0)

include htag hB in
/-- **The members have index at most one more than the number of negative vectors.** -/
theorem hasCriticalPointsIn {d : Local.Index (j + 3)} (z : Local.Index.mk 1 k ⟶ d)
    (hz : Local.face z ∈ s) {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P)) :
    HasCriticalPointsIn (CriticalData.IsInFiltration (c + 2))
      ((h.isProfileModel z hz).family tag.continuous.continuousOn g) := by
  by_cases hs : (colour z).isSome
  · refine (h.planar z hz hs).hasCriticalPointsIn (B := B) tag.continuous.continuousOn g
      fun u p _ _ _ ht _ hd J hlab hH _ ↦ (CriticalData.isInFiltration_succ J).2 ?_
    obtain ⟨hdet, v, hv, hwv⟩ := h.saddle z hz hs p _ ht hd
    refine Or.inl ⟨c + 1, le_rfl, isMorse_of_saddle (hB p) (J := J)
      (G := fderiv ℝ (fderiv ℝ fun t ↦ q (t, p)) (plane j (timedRows B p u))) (fun x y ↦ ?_)
      (fun x y ↦ hH x y) hdet hv (h.ne_zero p) hwv fun l hl' ↦ ?_⟩
    · exact ((h.smooth.1 (plane j (timedRows B p u), p) trivial).of_le (m := 2)
        (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp) x y
    · rw [hlab]
      exact htag (u, p) l hl'
  · refine IsProfileModel.hasCriticalPointsIn (h.isProfileModel z hz)
      (tag := fun _ ↦ tag) (fun _ ↦ tag.continuous.continuousOn) g fun i _ _ _ _ _ _ _ ↦ ?_
    rw [Option.not_isSome_iff_eq_none.1 hs] at i
    exact i.elim0

variable {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)

/-- **The map of the part with parameters.** -/
def map : (Local.part s).toDiagram ⋙ tensorRight S ⟶ (filtration (j + 2) (c + 2)).toDiagram :=
  Local.Sub.lift
    (profileMap tag (Local.part s).ι (fun x ↦ h.isProfileModel x.1 x.2) Rd)
    (filtration (j + 2) (c + 2))
    fun y ↦ h.hasCriticalPointsIn tag htag hB y.1.1 y.1.2 (Rd.read y.2)

/-- A simplex of the map is the family of the model. -/
theorem map_app {d : Local.Index (j + 3)} {l : SimplexCategoryᵒᵖ}
    (y : (((Local.part s).toDiagram ⋙ tensorRight S).obj d).obj l) :
    ((((h.map tag htag hB Rd).app d).app l y).1 :
      StructuredFamily (fieldStructure (labelType (j + 3))) _ _ _) =
      (h.isProfileModel y.1.1 y.1.2).family tag.continuous.continuousOn (Rd.read y.2)
        (a := l.unop) :=
  rfl

variable {P' : Type} [TopologicalSpace P'] [T2Space P'] {E' : MovingGrid P' fun r ↦ (k r).len}
  {q' : Coord 2 × P' → ℝ} {w' : C(P', Coord 2)} {B' : C(P', FramingSpace (c + 2) (j + 3))}

/-- Models with equal data at two parameters have equal families over them. -/
theorem family_congr (h' : IsSaddleModel s E' q' w' B')
    (tag' : C(Coord (j + 3) × P', Fin (j + 3) → Coord (j + 3))) {p : P} {p' : P'}
    (hE : ∀ r x, E.lo r x p = E'.lo r x p' ∧ E.hi r x p = E'.hi r x p')
    (hq : ∀ z, q (z, p) = q' (z, p')) (hBp : B p = B' p')
    (htag' : ∀ u, tag (u, p) = tag' (u, p')) {d : Local.Index (j + 3)}
    (z : Local.Index.mk 1 k ⟶ d) (hz : Local.face z ∈ s) {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P)) (g' : C(Canon.TopologicalSimplex a.len, P'))
    (hg : ∀ t, g t = p) (hg' : ∀ t, g' t = p') :
    (h.isProfileModel z hz).family tag.continuous.continuousOn g =
      (h'.isProfileModel z hz).family tag'.continuous.continuousOn g' := by
  refine IsProfileModel.family_congr _ _ _ _ _ _ rfl (funext fun r ↦ ?_) (fun u t ↦ ?_)
    fun u t _ ↦ ?_
  · refine IntervalFamily.ext (funext fun i ↦ funext fun t ↦ ?_)
      (funext fun i ↦ funext fun t ↦ ?_)
    · exact (congrArg _ (hg t)).trans ((hE r _).1.trans (congrArg _ (hg' t)).symm)
    · exact (congrArg _ (hg t)).trans ((hE r _).2.trans (congrArg _ (hg' t)).symm)
  · rw [hg, hg']
    refine funext fun r ↦ ?_
    cases r using Fin.lastCases with
    | last => simp [planeProfile, hBp, hq]
    | cast r => simp [hBp]
  · rw [hg, hg']
    exact ⟨rfl, (htag' u).symm⟩

/-- **Equal data at two parameters give one map.** -/
theorem map_congr (h' : IsSaddleModel s E' q' w' B')
    (tag' : C(Coord (j + 3) × P', Fin (j + 3) → Coord (j + 3)))
    (htagw : ∀ x (l : Fin (c + 1)) (hl : (l : ℕ) < j + 3), tag' x ⟨l, hl⟩ =
      Fin.append (fun i : Fin c ↦ (B' x.2).1 (Fin.castAdd 2 i))
        (fun _ : Fin 1 ↦ planeVector (B' x.2).1 (w' x.2)) l)
    (hB' : ∀ p i l, (B' p).1 i ⬝ᵥ (B' p).1 l = if i = l then 1 else 0) {S' : SSet.{0}}
    (Rd' : DimensionOne.SimplexReading S' P') {t : S _⦋0⦌} {t' : S' _⦋0⦌} {p : P} {p' : P'}
    (ht : ∀ x, Rd.read t x = p) (ht' : ∀ x, Rd'.read t' x = p')
    (hE : ∀ r x, E.lo r x p = E'.lo r x p' ∧ E.hi r x p = E'.hi r x p')
    (hq : ∀ z, q (z, p) = q' (z, p')) (hBp : B p = B' p')
    (htag' : ∀ u, tag (u, p) = tag' (u, p')) :
    insertParam _ t ≫ h.map tag htag hB Rd = insertParam _ t' ≫ h'.map tag' htagw hB' Rd' := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  refine Subtype.ext (h.family_congr tag h' tag' hE hq hBp htag' z.1 z.2 _ _ (fun x ↦ ?_)
    fun x ↦ ?_)
  · exact (congrArg (fun f : C(_, P) ↦ f x)
      (Rd.read_map (SimplexCategory.const l.unop ⦋0⦌ 0).op t)).trans (ht _)
  · exact (congrArg (fun f : C(_, P') ↦ f x)
      (Rd'.read_map (SimplexCategory.const l.unop ⦋0⦌ 0).op t')).trans (ht' _)

/-- **The map with the label of the saddle.** -/
def saddleMap : (Local.part s).toDiagram ⋙ tensorRight S ⟶ (filtration (j + 2) (c + 2)).toDiagram :=
  h.map (Generation.saddleLabel B w) (Generation.saddleLabel_apply B w) hB Rd

/-- With the labels of the saddles only the covectors at the two parameters matter. -/
theorem saddleMap_congr (h' : IsSaddleModel s E' q' w' B')
    (hB' : ∀ p i l, (B' p).1 i ⬝ᵥ (B' p).1 l = if i = l then 1 else 0) {S' : SSet.{0}}
    (Rd' : DimensionOne.SimplexReading S' P') {t : S _⦋0⦌} {t' : S' _⦋0⦌} {p : P} {p' : P'}
    (ht : ∀ x, Rd.read t x = p) (ht' : ∀ x, Rd'.read t' x = p')
    (hE : ∀ r x, E.lo r x p = E'.lo r x p' ∧ E.hi r x p = E'.hi r x p')
    (hq : ∀ z, q (z, p) = q' (z, p')) (hBp : B p = B' p') (hwp : w p = w' p') :
    insertParam _ t ≫ h.saddleMap hB Rd = insertParam _ t' ≫ h'.saddleMap hB' Rd' :=
  h.map_congr _ _ hB Rd h' _ _ hB' Rd' ht ht' hE hq hBp fun u ↦ funext fun i ↦ by
    simp [Generation.saddleLabel, hBp, hwp]

end IsSaddleModel

end CobordismGeneral.Values
