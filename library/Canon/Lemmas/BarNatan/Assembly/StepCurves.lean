/-
The common parts of curves before and after a step of a movie of tangle diagrams.
-/
import Canon.BarNatan.TangleIsotopy
import Canon.Lemmas.BarNatan.Assembly.SharedCurves

/-!
# Common parts of curves before and after a step

The curves of a record are named by marks: the ends of an arc, and the number of a closed curve.
The relation `BarNatan.TangleStep.Keeps` between the marks before and after a step of a movie is a
relation between the curves.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.curve`: the curve that a mark names.
* `BarNatan.OrientedPlanarArcCode.share_iff`: common parts of curves of composite diagrams.
* `BarNatan.TangleStep.Common`: a step keeps a common part of two curves.
* `BarNatan.TangleStep.keeps_iff`: it does so for all marks of the curves.
-/

namespace BarNatan

open ArcDiagram

namespace ArcDiagram.Joint

variable {k : ℕ} {ι : Type} {ks : ι → ℕ} {κ : ι → Type} {ls : ∀ i, κ i → ℕ}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {D : ArcDiagram ι ks k} {E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)} {L : ι → Type}
  {X M : Type} {p : X → X} (J : Joint D E L p M) (z : SubstEnd ι ks k κ ls)

theorem curveAt_eq_thru_iff (hp : Function.Involutive p) (x : X) : J.curveAt z = Curves.thru x ↔
    (curveSetoid (substArc_involutive D E) substSeam_involutive).r z (J.inc x) := by
  refine ⟨fun h => ?_, fun h => (J.curveAt_congr h).symm.trans (J.curveAt_inc x)⟩
  rcases J.curveAt_cases z with ⟨y, hz, h'⟩ | ⟨γ, -, h'⟩
  · rcases Curves.eq_or_eq_of_thru hp (h'.symm.trans h) with rfl | rfl
    · exact hz
    · rw [J.inc_pair]
      exact Setoid.trans' _ hz (curveSetoid_through _ _ (J.seam_inc y))
  · exact absurd (h'.symm.trans h) (Curves.closed_ne_thru _ _)

theorem curveAt_eq_closed_iff (m : M) : J.curveAt z = Curves.closed m ↔
    ∃ γ, J.label.symm m = Sum.inr γ ∧ Quotient.mk _ z = γ.1 := by
  constructor
  · intro h
    rcases J.curveAt_cases z with ⟨y, hz, h'⟩ | ⟨γ, hz, h'⟩
    · exact absurd (h.symm.trans h') (Curves.closed_ne_thru _ _)
    · exact ⟨γ, (Equiv.symm_apply_eq _).2 (Curves.closed_injective (h.symm.trans h')), hz⟩
  · rintro ⟨γ, h, hz⟩
    rw [J.curveAt_of_mk_eq hz, ← h, Equiv.apply_symm_apply]

end ArcDiagram.Joint

/-- The curve that a mark names. -/
def OrientedTangleDiagram.curve {s : List Bool} (X : OrientedTangleDiagram s) (u : X.arcs.Mark) :
    X.Strand := Quot.mk _ u

theorem OrientedTangleDiagram.curve_surjective {s : List Bool} (X : OrientedTangleDiagram s) :
    Function.Surjective X.curve := Quot.exists_rep

/-- Equality of curves, in terms of marks. -/
theorem OrientedTangleDiagram.eq_iff_marks {s : List Bool} (X : OrientedTangleDiagram s)
    (x x' : X.Strand) : x = x' ↔ ∃ c c', c = c' ∧ X.curve c = x ∧ X.curve c' = x' := by
  constructor
  · rintro rfl
    obtain ⟨c, rfl⟩ := X.curve_surjective x
    exact ⟨c, c, rfl, rfl, rfl⟩
  · rintro ⟨c, _, rfl, rfl, rfl⟩
    rfl

theorem OrientedTangleDiagram.closed_eq_curve_iff {s : List Bool} (X : OrientedTangleDiagram s)
    (l : Fin X.arcs.loops) (u : X.arcs.Mark) :
    Curves.closed l = X.curve u ↔ u = Sum.inr l := by
  rcases u with x | l'
  · exact ⟨fun h => absurd h (Curves.closed_ne_thru _ _), fun h => nomatch h⟩
  · exact ⟨fun h => congrArg _ (Curves.closed_injective h).symm, fun h => by cases h; rfl⟩

namespace OrientedPlanarArcCode

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool} (D : OrientedPlanarArcCode (Fin d) ss s)
  (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)

theorem through_iff (z) (u : (D.composite T J ν hJ).arcs.Mark) : D.Through ν z u ↔
    (D.compositeJoint T J ν hJ).curveAt z = (D.composite T J ν hJ).curve u := by
  rcases u with x | n
  · exact ((D.compositeJoint T J ν hJ).curveAt_eq_thru_iff z
      (D.composite T J ν hJ).arcs.pair_pair x).symm
  · exact ((D.compositeJoint T J ν hJ).curveAt_eq_closed_iff z n).symm

theorem isPart_inl_iff (c : D.toPlanarArcCode.toArcDiagram.Mark)
    (u : (D.composite T J ν hJ).arcs.Mark) : D.IsPart ν (Sum.inl c) u ↔
      (D.compositeAssembly T J ν hJ).outer (Quot.mk _ c) = (D.composite T J ν hJ).curve u := by
  rcases c with z | l
  · exact D.through_iff T J ν hJ (Sum.inl z) u
  · exact ((D.composite T J ν hJ).closed_eq_curve_iff _ u).symm

theorem isPart_inr_iff (i : Fin d) (c : (T i).arcs.Mark) (u : (D.composite T J ν hJ).arcs.Mark) :
    D.IsPart ν (Sum.inr ⟨i, c⟩) u ↔
      (D.compositeAssembly T J ν hJ).inner ⟨i, (T i).curve c⟩ =
        (D.composite T J ν hJ).curve u := by
  rcases c with z | l
  · exact D.through_iff T J ν hJ (Sum.inr ⟨i, z⟩) u
  · exact ((D.composite T J ν hJ).closed_eq_curve_iff _ u).symm

variable {T' : ∀ i, OrientedTangleDiagram (ss i)} {m' : ℕ} (J' : D.PieceRegion T' → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop T')) ≃ D.SeamLoop T') (hJ' : D.IsRegionGluing T' J')

variable {T} in
/-- The common parts of curves, named by marks. -/
theorem share_iff {R : ∀ i, (T i).arcs.Mark → (T' i).arcs.Mark → Prop}
    {K : ∀ i, (T i).Strand → (T' i).Strand → Prop}
    (h : ∀ i x x', K i x x' ↔ ∃ c c', R i c c' ∧ (T i).curve c = x ∧ (T' i).curve c' = x')
    (u : (D.composite T J ν hJ).arcs.Mark) (u' : (D.composite T' J' ν' hJ').arcs.Mark) :
    D.Share ν ν' R u u' ↔ (D.compositeAssembly T J ν hJ).Share (D.compositeAssembly T' J' ν' hJ') K
      ((D.composite T J ν hJ).curve u) ((D.composite T' J' ν' hJ').curve u') := by
  constructor
  · rintro (⟨c, h1, h2⟩ | ⟨i, c, c', hR, h1, h2⟩)
    · exact Or.inl ⟨_, (D.isPart_inl_iff T J ν hJ c u).1 h1,
        (D.isPart_inl_iff T' J' ν' hJ' c u').1 h2⟩
    · exact Or.inr ⟨i, _, _, (h i _ _).2 ⟨c, c', hR, rfl, rfl⟩,
        (D.isPart_inr_iff T J ν hJ i c u).1 h1, (D.isPart_inr_iff T' J' ν' hJ' i c' u').1 h2⟩
  · rintro (⟨c, h1, h2⟩ | ⟨i, x, x', hK, h1, h2⟩)
    · obtain ⟨c, rfl⟩ := Quot.exists_rep c
      exact Or.inl ⟨c, (D.isPart_inl_iff T J ν hJ c u).2 h1,
        (D.isPart_inl_iff T' J' ν' hJ' c u').2 h2⟩
    · obtain ⟨c, c', hR, rfl, rfl⟩ := (h i _ _).1 hK
      exact Or.inr ⟨i, c, c', hR, (D.isPart_inr_iff T J ν hJ i c u).2 h1,
        (D.isPart_inr_iff T' J' ν' hJ' i c' u').2 h2⟩

end OrientedPlanarArcCode

/-- The elementary string interactions, in all small disks. -/
abbrev Interaction : Type :=
  Σ (s₀ : List Bool) (L L' : OrientedTangleDiagram s₀), LocalStep L L'

namespace TangleStep

variable {s : List Bool}

/-- A step keeps a common part of two curves. -/
def Common {X Y : OrientedTangleDiagram s} (t : TangleStep X Y) (x : X.Strand) (y : Y.Strand) :
    Prop :=
  ∃ u u', t.Keeps u u' ∧ X.curve u = x ∧ Y.curve u' = y

theorem common_eq {X Y : OrientedTangleDiagram s} {t : TangleStep X Y}
    {K : X.Strand → Y.Strand → Prop} (h : ∀ u u', t.Keeps u u' ↔ K (X.curve u) (Y.curve u')) :
    t.Common = K := by
  funext x y
  obtain ⟨u, rfl⟩ := X.curve_surjective x
  obtain ⟨u', rfl⟩ := Y.curve_surjective y
  refine propext ⟨?_, fun hK => ⟨u, u', (h u u').2 hK, rfl, rfl⟩⟩
  rintro ⟨v, v', hv, h1, h2⟩
  rw [← h1, ← h2]
  exact (h v v').1 hv

theorem keeps_act_iff {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) s)
    {L L' : OrientedTangleDiagram s₀} (σ : LocalStep L L') (T : ∀ j, OrientedTangleDiagram (ss j))
    {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
    (hJ : D.IsRegionGluing (withActive L T) J)
    {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
    (hJ' : D.IsRegionGluing (withActive L' T) J') (u u') :
    (act D σ T J ν hJ J' ν' hJ').Keeps u u' ↔
      (D.compositeAssembly (withActive L T) J ν hJ).Share
        (D.compositeAssembly (withActive L' T) J' ν' hJ') (Fin.cases (fun _ _ => False) fun _ => Eq)
        ((D.composite (withActive L T) J ν hJ).curve u)
        ((D.composite (withActive L' T) J' ν' hJ').curve u') := by
  refine D.share_iff J ν hJ J' ν' hJ' (fun i => ?_) u u'
  exact Fin.cases (fun x x' => ⟨False.elim, fun ⟨_, _, h, _⟩ => h⟩) (fun j => (T j).eq_iff_marks) i

theorem keeps_relabel_iff {X Y : OrientedTangleDiagram s} (R : X.Renaming Y)
    {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops} (h : X.IsRelabelling Y R.cross R.turn π)
    (hπ : ∀ l, R.strand (Curves.closed l) = Curves.closed (π l)) (u u') :
    (relabel R.cross R.turn π h).Keeps u u' ↔ R.strand (X.curve u) = Y.curve u' := by
  have h1 : R.strand (X.curve u) = Y.curve (u.map (TangleDiagram.relabel R.cross R.turn) π) := by
    rcases u with x | l
    · exact R.strand_thru x
    · exact hπ l
  rw [h1]
  constructor
  · rintro (h | h)
    · exact congrArg _ h
    · refine (congrArg Y.curve h).trans ?_
      rcases u' with x | l
      · exact Curves.thru_apply x
      · rfl
  · intro h
    show u.map (TangleDiagram.relabel R.cross R.turn) π = u' ∨
      u.map (TangleDiagram.relabel R.cross R.turn) π = u'.map Y.arcs.pair id
    generalize u.map (TangleDiagram.relabel R.cross R.turn) π = v at h ⊢
    rcases v with y | m
    · rcases u' with x | l
      · exact (Curves.eq_or_eq_of_thru Y.arcs.pair_pair h.symm).imp (congrArg Sum.inl)
          (congrArg Sum.inl)
      · exact absurd h.symm (Curves.closed_ne_thru _ _)
    · exact Or.inl ((Y.closed_eq_curve_iff m u').1 h).symm

theorem keeps_iff : ∀ {X Y : OrientedTangleDiagram s} (t : TangleStep X Y) (u u'),
    t.Keeps u u' ↔ t.Common (X.curve u) (Y.curve u')
  | _, _, .act D σ T J ν hJ J' ν' hJ', u, u' => by
    rw [common_eq (keeps_act_iff D σ T J ν hJ J' ν' hJ')]
    exact keeps_act_iff D σ T J ν hJ J' ν' hJ' u u'
  | _, _, .relabel e r π h, u, u' => by
    obtain ⟨R, rfl, rfl, hπ⟩ := h.exists_renaming
    rw [common_eq (K := fun x y => R.strand x = y) (keeps_relabel_iff R h hπ)]
    exact keeps_relabel_iff R h hπ u u'

end TangleStep

end BarNatan
