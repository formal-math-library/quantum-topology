/-
Tests of the Legendrian algebra of the conormal of a link.
-/
import Canon.KnotContact.Conormal.Sanity
import Canon.KnotContact.ConormalDGA.Links
import Canon.KnotContact.ConormalDGA.Links.Witnesses.Composable
import Canon.KnotContact.ConormalDGA.Links.Witnesses.KnotDifferential
import Canon.KnotContact.ConormalDGA.Links.Witnesses.LinkedCircles
import Canon.KnotContact.CylindricalStructure.Sanity
import Canon.KnotContact.DiscWeight.Sanity

/-!
# Tests of the algebra of a link

For one component the algebra is that of the knot, and so are the signs and weights of discs.  Words
are read along the boundary, so they lead from one component to another.  The algebra of the empty
link is its coefficient ring.  A link with a round component has no generic data, nor has any link
for the zero field.

A chord is a common normal of the link, and the shortest one between two linked circles has degree
zero.  The chords of a component are chords of the link, of the same degree, and a chord can be
reversed, which exchanges its components.
-/

noncomputable section

namespace KnotContact.ConormalLinksSanity

open scoped RealInnerProductSpace
open StructureModels (standard e0 e1)
open Links

variable {n : ℕ} {J : Phase → Phase →L[ℝ] Phase}

/-- **For one component the notion is that for a knot**: `d'` is a differential of the link `K` if
and only if the same values `d` are a differential of the knot `K`. -/
theorem isConormalDifferential_one_iff {K : SpaceKnot}
    {d : ReebChord K → FreeAlgebra KnotContact.Coefficient (ReebChord K)}
    {d' : Chord (n := 1) K → FreeAlgebra (Links.Coefficient 1) (Chord (n := 1) K)}
    (h : ∀ c, d' (chordEquiv K c) = toLink (d c)) :
    Links.IsConormalDifferential (n := 1) K J d' ↔ KnotContact.IsConormalDifferential K J d := by
  have e : (fun c => toLink (d ((chordEquiv K).symm c))) = d' := funext fun c => by
    rw [← h, Equiv.apply_symm_apply]
  rw [Links.isConormalDifferential_iff, e]

/-- The signs of its discs are those of the discs of the knot, if the chords are nondegenerate. -/
theorem hasSign_one_iff {K : SpaceKnot} (h : HasMorseChords K) (D : ConeDisc K J)
    (cap : ∀ c : Links.Chord (n := 1) K, Links.CappingOperator J c) (σ : ℤˣ) :
    Links.Disc.HasSign (discEquiv D) cap σ ↔ ConeDisc.HasSign D (knotCap cap) σ :=
  hasSign_discEquiv D cap h σ

/-- The weights of its discs are those of the points of the moduli spaces of the knot that they
represent. -/
theorem hasWeight_one_iff {K : SpaceKnot} {N : Fin 1 → ℝ → Space}
    (hN : ∀ j, IsSeifertNormal (Knot.Link.component K j) (N j))
    {b : ∀ j : Fin 1, unitConormal (Knot.Link.component K j)}
    (path : ∀ c : Links.Chord (n := 1) K, Links.CappingPath b c)
    {c : ReebChord K} {q : List (ReebChord K)} {A : List (Fin 2 → ℤ)}
    (x : PuncturedDisc J ((isSeifertNormal_component 0).1 (hN 0)) (knotPath path) c q A)
    {w : Space → Space} (hw : Links.IsDualField (n := 1) K w) (m : Fin 3 → ℤ) :
    x.HasWeight ((isDualField_iff w).1 hw) m ↔
      ∀ D ∈ Supplements.discs x, (toArcDisc D hN path).HasWeight hw m :=
  hasWeight_toArcDisc hN path x hw m

/-- **Words are read from `+∞` down**: of two punctures the larger comes first. -/
theorem boundaryWord_pair {L : SpaceLink n} (a b : Chord L) :
    boundaryWord ![a, b] = FreeAlgebra.ι (Links.Coefficient n) b * FreeAlgebra.ι _ a := by
  simp [boundaryWord, List.ofFn_succ]

/-- **So the words are composable**: the differential of a chord is a combination of words that lead
from the component where the chord begins to that where it ends. -/
theorem mem_span_composable {L : SpaceLink n}
    {d : Chord L → FreeAlgebra (Links.Coefficient n) (Chord L)}
    (h : Links.IsConormalDifferential L J d) (c : Chord L) :
    d c ∈ Submodule.span (Links.Coefficient n)
      {x | ∃ l, IsComposable c.source l c.target ∧ x = (l.map (FreeAlgebra.ι _)).prod} := by
  obtain ⟨-, N, hN, cap, b, path, w, hw, h⟩ := h
  obtain ⟨k, D, σ, m, h, -, -, e⟩ := h c
  rw [e]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, (h i).1 ▸ (D i).isComposable, ?_⟩)
  rw [boundaryWord, List.map_ofFn]
  rfl

/-- **A chord is a common normal**: it joins two different points of the link, and its length is
their distance. -/
theorem binormal_of_chord {L : SpaceLink n} (c : Chord L) :
    ∃ s t, L c.source s = c.start.1 ∧ L c.target t = c.finish.1 ∧ L c.source s ≠ L c.target t ∧
      ‖L c.target t - L c.source s‖ = c.length ∧
      ⟪L c.target t - L c.source s, deriv (L c.source) s⟫ = 0 ∧
      ⟪L c.target t - L c.source s, deriv (L c.target) t⟫ = 0 := by
  obtain ⟨s, hs, hn, hps⟩ := c.start_mem
  obtain ⟨t, ht, -, hpt⟩ := c.finish_mem
  have hs : L c.source s = c.start.1 := hs
  have ht : L c.target t = c.finish.1 := ht
  have hd : L c.target t - L c.source s = c.length • c.start.2 := by
    rw [hs, ht]
    simp [Chord.finish, reebFlow]
  have hl : ‖L c.target t - L c.source s‖ = c.length := by
    rw [hd, norm_smul, hn, mul_one, Real.norm_of_nonneg c.length_pos.le]
  refine ⟨s, t, hs, ht, fun h => ?_, hl, ?_, ?_⟩
  · rw [h, sub_self, norm_zero] at hl
    exact c.length_pos.ne hl
  · rw [hd, real_inner_smul_left]
    exact mul_eq_zero_of_right _ hps
  · rw [hd, real_inner_smul_left]
    exact mul_eq_zero_of_right _ hpt

/-- Of two linked circles the shortest chord from the one to the other has degree zero. -/
theorem exists_chord_linkedCircles :
    ∃ c : Chord linkedCircles, c.source = 0 ∧ c.target = 1 ∧ c.length = 1 / 2 ∧ c.degree = 0 :=
  ⟨shortChord, rfl, rfl, rfl, degree_shortChord⟩

/-- The long axis of the ellipse has degree two. -/
theorem degree_long_axis (c : Chord (n := 1) ellipse) (h : c.start.1 = !₂[2, 0, 0]) :
    c.degree = 2 :=
  ConormalSanity.degree_long_axis ((chordEquiv ellipse).symm c) h

/-- The ellipse is in general position. -/
theorem hasNondegenerateChords_ellipse : Links.HasNondegenerateChords (n := 1) ellipse :=
  hasNondegenerateChords_iff.2 ConormalSanity.nondegenerate_ellipse

/-- A disc is the same as itself. -/
theorem isSame_refl {L : SpaceLink n} (D : Links.Disc L J) : D.IsSame D :=
  ⟨1, one_pos, 0, 1, one_pos, rfl, rfl, fun i => ⟨rfl, by simp⟩, fun z _ => by simp⟩

/-- A rigid disc never has a chord of degree zero at its positive puncture. -/
theorem degree_ne_zero_of_isRigid {L : SpaceLink n} (D : Links.Disc L J) (h : D.IsRigid) :
    D.positive.degree ≠ 0 :=
  h ▸ Nat.succ_ne_zero _

/-- The opposite directions of skew lines that fill three-space are dual to the fibre sphere over
the round circle. -/
theorem isDualField_neg_lineField :
    Links.IsDualField (n := 1) Knot.unknot fun q => -lineField q :=
  (isDualField_iff _).2 Supplements.DiscWeightSanity.isDualField_neg_lineField

/-- The data of the cylinder over a chord, switched at the origin, are static. -/
theorem isStatic_switch {L : SpaceLink n} (J : Phase → Phase →L[ℝ] Phase) (c : Chord L) :
    Links.IsStatic J c (fun s => if 0 ≤ s then coneCondition (L.component c.source) J c.start
        else coneCondition (L.component c.target) J c.finish)
      fun z => ((starRingEnd ℂ) z)⁻¹ •
        linearPotential J c.cylinder endStrip (z.arg * Complex.I) :=
  ⟨1, fun s hs => if_pos (zero_le_one.trans hs), fun s hs => if_neg (by linarith),
    fun z _ _ v => rfl⟩

/-- The chords of a component are chords of the link. -/
def ofComponent (L : SpaceLink n) (i : Fin n) (c : ReebChord (L.component i)) : Chord L :=
  ⟨i, i, c.start, c.length, c.length_pos, c.start_mem, c.finish_mem⟩

/-- They have the same degree. -/
theorem degree_ofComponent (L : SpaceLink n) (i : Fin n) (c : ReebChord (L.component i)) :
    (ofComponent L i c).degree = c.degree := rfl

/-- A chord of a link can be reversed, with the components at its ends exchanged. -/
def reverse {L : SpaceLink n} (c : Chord L) : Chord L where
  source := c.target
  target := c.source
  start := (c.finish.1, -c.finish.2)
  length := c.length
  length_pos := c.length_pos
  start_mem := ConormalSanity.neg_mem_unitConormal _ c.finish_mem
  finish_mem := by
    have e : reebFlow c.length (c.finish.1, -c.finish.2) = (c.start.1, -c.start.2) := by
      simp [reebFlow, Chord.finish]
    exact e ▸ ConormalSanity.neg_mem_unitConormal _ c.start_mem

/-- This keeps its degree. -/
theorem degree_reverse {L : SpaceLink n} (c : Chord L) : (reverse c).degree = c.degree := by
  have e : (reverse c).finish.1 = c.start.1 := by simp [reverse, Chord.finish, reebFlow]
  have h : (reverse c).hessian.det = c.hessian.det ∧
      (reverse c).hessian.trace = c.hessian.trace := by
    have hs : (reverse c).start.1 = c.finish.1 := rfl
    have h1 : (reverse c).source = c.target := rfl
    have h2 : (reverse c).target = c.source := rfl
    simp only [Chord.hessian, e, hs, h1, h2, Matrix.det_fin_two_of, Matrix.trace_fin_two_of,
      real_inner_comm, ← neg_sub c.start.1 c.finish.1, inner_neg_left]
    constructor <;> ring
  rw [Chord.degree, Chord.degree, h.1, h.2]

/-- A component of a link in general position is in general position. -/
theorem hasNondegenerateChords_component {L : SpaceLink n} (h : Links.HasNondegenerateChords L)
    (i : Fin n) : KnotContact.HasNondegenerateChords (L.component i) :=
  ⟨fun x => (Set.encard_le_encard (Set.inter_subset_inter_left _
    (Set.subset_iUnion (fun i => unitConormal (L.component i)) i))).trans (h.encard_le_two x),
    fun c => h.det_ne_zero (ofComponent L i c)⟩

/-- A link with a round component has no generic data. -/
theorem not_isRegularStructure_round (L : SpaceLink n) (i : Fin n)
    (hi : L.component i = Knot.unknot) (J : Phase → Phase →L[ℝ] Phase) :
    ¬ Links.IsRegularStructure L J := fun h =>
  ConormalSanity.not_nondegenerate_unknot (hi ▸ hasNondegenerateChords_component h.nondegenerate i)

/-- The zero field is generic for no link. -/
theorem not_isRegularStructure_zero (L : SpaceLink n) : ¬ Links.IsRegularStructure L fun _ => 0 :=
  fun h => CylindricalStructureSanity.not_isCylindrical_zero h.cylindrical

/-- **The empty link**: it has no chords, and its algebra is the coefficient ring. -/
theorem isConormalDifferential_empty (L : SpaceLink 0)
    (d : Chord L → FreeAlgebra (Links.Coefficient 0) (Chord L)) :
    Links.IsConormalDifferential L standard d := by
  have hc : IsEmpty (Chord L) := ⟨fun c => c.source.elim0⟩
  refine ⟨⟨⟨fun x => by simp, hc.elim⟩, fun D => hc.elim D.positive,
    CylindricalStructureSanity.isCylindrical_standard,
    .inl ⟨0, fun x _ _ _ v => StructureModels.standard_apply x v⟩⟩, ?_⟩
  refine ⟨fun _ _ => 0, fun j => j.elim0, hc.elim, fun j => j.elim0, hc.elim, fun _ => e0,
    ⟨contDiff_const, fun _ => ?_, fun j => j.elim0, hc.elim, fun _ => e1, contDiff_const,
      fun _ => ⟨?_, ?_⟩, fun j => j.elim0⟩, hc.elim⟩
  · simp [e0]
  · simp [e1]
  · simp [e0, e1, EuclideanSpace.inner_single_left]

end KnotContact.ConormalLinksSanity

end
