import Canon.CobordismLow.DimensionTwo.Proofs.Small.Local
import Canon.CobordismProgram.Strata.Proofs.Excision.Side
import Canon.CobordismProgram.Strata.Proofs.WallShear.Deformation

/-!
# Positivity along the wall costs nothing

Among the bordisms with a side condition which makes them transverse to the wall and which shears
along the wall keep, those whose last time is positive along the wall include by a weak
equivalence at every index: a family deforms by shears to one of them, and families of them stay
there.

## Main definitions

* `CobordismProgram.Strata.positiveSide S`: a side condition with positivity along the wall.

## Main results

* `CobordismProgram.Strata.isLocal_positiveSide`: the comparison.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow CobordismProgram.Excision
open CobordismLow.Generic (Move atParam)
open CobordismLow.Tower (IsAlikeAt PointProperty IsPointProperty isAlikeAt_of_isPiece)
open scoped Topology unitInterval

noncomputable section

namespace CobordismProgram.Strata

variable {n m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory} {D : FieldType (n + 1)}

/-- Where two families look alike their vertical tangent spaces are equal. -/
theorem verticalTangent_eq_of_isAlikeAt {m' : ℕ} {k' : Fin (n + 1) → ℕ} {b : SimplexCategory}
    {x : StructuredFamily (fieldStructure D) m k a} {p : x.family.total}
    {y : StructuredFamily (fieldStructure D) m' k' b} {q : y.family.total}
    (h : IsAlikeAt x p y q) :
    verticalTangent y.family.total q.1 = verticalTangent x.family.total p.1 := by
  unfold verticalTangent
  rw [h.fst_eq]
  congr 1
  refine tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 (Filter.eventuallyEq_set.2 ?_))
  rw [← h.fst_eq]
  exact h.mem_iff

/-- The condition that at a point of the wall the last time is positive. -/
def wallPositivity (D : FieldType (n + 1)) : PointProperty D :=
  fun _ _ _ x p ↦ p.1.1.1 0 = 0 → IsPositiveAt x.family 0 p.1

/-- Positivity along the wall is a condition at the points. -/
theorem isPointProperty_wallPositivity : IsPointProperty (wallPositivity D) where
  congr h := by
    simp only [wallPositivity, IsPositiveAt, verticalTangent_eq_of_isAlikeAt h, h.fst_eq]
  isOpen x := by
    simp only [wallPositivity, imp_iff_not_or, Set.ofPred_or]
    exact (isClosed_eq (by fun_prop) continuous_const).isOpen_compl.union
      (isOpen_setOf_isPositiveAt x.family continuous_const)

/-- A side condition with positivity along the wall. -/
def positiveSide (S : Side D) : Side D where
  everywhere _ _ _ x p := S.everywhere x p ∧ wallPositivity D x p
  overCut := S.overCut
  isPointProperty_everywhere :=
    { congr := fun h ↦
        and_congr (S.isPointProperty_everywhere.congr h) (isPointProperty_wallPositivity.congr h)
      isOpen := fun x ↦ (S.isPointProperty_everywhere.isOpen x).inter
        (isPointProperty_wallPositivity.isOpen x) }
  isPointProperty_overCut := S.isPointProperty_overCut

variable {S : Side D}

/-- A family satisfies the side condition with positivity when it satisfies the side condition and
is positive along the wall. -/
theorem isAdmissible_positiveSide_iff {x : StructuredFamily (fieldStructure D) m k a} :
    IsAdmissible (positiveSide S) x ↔ IsAdmissible S x ∧ IsWallPositive x.family :=
  ⟨fun h ↦ ⟨⟨fun p ↦ (h.1 p).1, h.2⟩, fun p hp h0 ↦ (h.1 ⟨p, hp⟩).2 h0⟩,
    fun h ↦ ⟨fun p ↦ ⟨h.1.1 p, fun h0 ↦ h.2 p.1 p.2 h0⟩, h.1.2⟩⟩

/-- The families positive along the wall are among the families with the side condition. -/
theorem sideSub_positiveSide_le (S : Side D) : sideSub (positiveSide S) ≤ sideSub S :=
  fun _ _ _ h ↦ (isAdmissible_positiveSide_iff.1 h).1

/-- A side condition holds for a family when it holds for its member at each parameter. -/
theorem isAdmissible_of_atParam (x : StructuredFamily (fieldStructure D) m k a)
    (h : ∀ s, IsAdmissible S (atParam x s)) : IsAdmissible S x := by
  have hmem : ∀ p : x.family.total,
      ((p.1.1, stdSimplex.vertex 0) : Point (n + 1) 0) ∈ (atParam x p.1.2).family.total :=
    fun p ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    exact mem_iUnion.2 ⟨β, hβ⟩
  refine ⟨fun p ↦ (S.isPointProperty_everywhere.congr (isAlikeAt_of_isPiece
      (Stage.isPiece_pullField 0 x (ContinuousMap.const _ p.1.2)) ⟨_, hmem p⟩)).1
        ((h p.1.2).1 ⟨_, hmem p⟩), fun i j p hp ↦ ?_⟩
  exact ((S.isPointProperty_overCut i).congr (isAlikeAt_of_isPiece
    (Stage.isPiece_pullField 0 x (ContinuousMap.const _ p.1.2)) ⟨_, hmem p⟩)).1
      ((h p.1.2).2 i j ⟨_, hmem p⟩ hp)

/-- The levels of the families with a side condition are Kan complexes. -/
theorem kanComplex_sideSub (S : Side D) (d : Local.Index (n + 1)) :
    SSet.KanComplex ((sideSub S).set d : SSet.{0}) := by
  have : SSet.KanComplex ((Opens.fieldBord D).obj d) :=
    Canon.kanComplex_fieldStructure D (Bridge.toCanonGamma.obj d.1, d.2)
  exact (Stage.fieldPullbacks D).kanComplex_of_pointwise _ fun {l} x ↦
    ⟨fun h s ↦ mem_pull_sideSub S _ h, fun h ↦ isAdmissible_of_atParam _ h⟩

/-- A property of the faces of a simplex holds at the parameters on its boundary. -/
theorem atParam_mem_of_boundary {A : Local.Sub (Opens.fieldBord D)}
    (hA : ∀ {d : Local.Index (n + 1)} {a b : ℕ}
      (u : C(TopologicalSimplex a, TopologicalSimplex b)) {z : ((Opens.fieldBord D).obj d) _⦋b⦌},
        A.Mem z → A.Mem ((Stage.fieldPullbacks D).pull u z))
    {d : Local.Index (n + 1)} {l : ℕ} (x : ((Opens.fieldBord D).obj d) _⦋l⦌)
    (hx : ∀ {a : ℕ} (α : ⦋a⦌ ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
      A.Mem (((Opens.fieldBord D).obj d).map α.op x))
    (s : TopologicalSimplex l) (hs : ∃ i, s i = 0) :
    A.Mem ((Stage.fieldPullbacks D).pull (ContinuousMap.const (TopologicalSimplex 0) s) x) := by
  obtain ⟨i, hi⟩ := hs
  cases l with
  | zero =>
    have h₁ := s.2.2
    rw [Fin.sum_univ_one, Subsingleton.elim (α := Fin 1) 0 i] at h₁
    exact absurd (hi.symm.trans h₁) zero_ne_one
  | succ l =>
    obtain ⟨u, rfl⟩ := Canon.TopologicalSimplex.exists_map_δ_eq i s hi
    have h₂ := hx (SimplexCategory.δ i) fun hs ↦ by
      obtain ⟨j, hj⟩ := hs i
      exact Fin.succAbove_ne i j hj
    rw [← (Stage.fieldPullbacks D).pull_map (a := l) (b := l + 1) (SimplexCategory.δ i) x] at h₂
    have h₃ := hA (ContinuousMap.const (TopologicalSimplex 0) u) h₂
    rw [(Stage.fieldPullbacks D).pull_pull] at h₃
    exact h₃

/-- **Positivity along the wall costs nothing.** For a side condition which makes families
transverse to the wall and which shears along the wall keep, the families positive along the wall
are local among all families with the side condition. -/
theorem isLocal_positiveSide (S : Side D)
    (hS : ∀ {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
      (x : StructuredFamily (fieldStructure D) m k a), IsAdmissible S x →
        IsWallTransverse x.family)
    (hshear : ∀ {m : ℕ} {k : Fin (n + 1) → ℕ} (x : StructuredFamily (fieldStructure D) m k ⦋0⦌)
      (N : ℕ) (F : Move (n + 1) N (TopologicalSimplex 0)) (hF : F.Fits x.1),
        IsWallShear F x.1 → IsAdmissible S x → IsAdmissible S (Move.moveField x hF)) :
    Local.IsLocal (Local.Sub.homOfLE (sideSub_positiveSide_le S)) :=
  Local.isLocal_of_levelwise fun d ↦ by
    have := kanComplex_sideSub S d
    have := kanComplex_sideSub (positiveSide S) d
    refine (Stage.fieldPullbacks D).isWeakEquivalence_homOfLE_of_deformations
      (sideSub_positiveSide_le S) (fun {_ _ _} u {_} h ↦ mem_pull_sideSub S u h) 
      fun {l} x hxS hx ↦ ?_
    let x' : StructuredFamily (fieldStructure D) _ _ ⦋l⦌ := x
    obtain ⟨y, G, -, hy, hkeep⟩ := exists_wallDeformation x' (hS x' hxS)
    have hall := hkeep (IsAdmissible S) univ (fun z N F hF h hz ↦ hshear z N F hF h hz)
      fun s _ ↦ mem_pull_sideSub S _ hxS
    have hbd := hkeep (IsAdmissible (positiveSide S)) {s | ∃ i, s i = 0}
      (fun z N F hF h hz ↦ isAdmissible_positiveSide_iff.2
        ⟨hshear z N F hF h (isAdmissible_positiveSide_iff.1 hz).1,
          h.isWallPositive hF (isAdmissible_positiveSide_iff.1 hz).2⟩)
      fun s hs ↦ atParam_mem_of_boundary (fun {_ _ _} u {_} h ↦ mem_pull_sideSub _ u h) x hx s hs
    refine ⟨fun {a} w ↦ G.family ⦋a⦌ (ContinuousMap.snd.comp w) (ContinuousMap.fst.comp w),
      fun {a a'} α w ↦ (DimensionOne.pullField_map α _).symm.trans
        (G.natural _ _ (TopologicalSimplex.map α)), fun u ↦ G.start _ _ fun _ ↦ rfl,
      fun w ↦ isAdmissible_of_atParam _ fun t ↦ ?_,
      fun w hw ↦ isAdmissible_of_atParam _ fun t ↦ ?_⟩
    · rw [G.atParam_family]
      exact hall _ (mem_univ _) _
    · rw [G.atParam_family]
      rcases hw t with h | h
      · rw [show ContinuousMap.fst.comp w t = 1 from h, G.member_one]
        have hyS : IsAdmissible S (atParam y (w t).2) := by
          rw [← G.member_one]
          exact hall _ (mem_univ _) _
        exact isAdmissible_positiveSide_iff.2 ⟨hyS, fun p hp h0 ↦ by
          obtain ⟨v, hv, hv'⟩ := hy (p.1, (w t).2)
            (DimensionOne.pullPoint _ y.family ⟨p, hp⟩).2 h0
          exact ⟨v, (verticalTangent_total_pullFamily y.family _ p).symm ▸ hv, hv'⟩⟩
      · exact hbd _ h _

end CobordismProgram.Strata
