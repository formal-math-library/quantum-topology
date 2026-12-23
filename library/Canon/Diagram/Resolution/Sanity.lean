/-
Tests for the resolutions of a link diagram.
-/
import Canon.Diagram.Resolution
import Canon.Diagram.Presents.Sanity
import Canon.Diagram.Resolve
import Canon.Diagram.SeifertResolution
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.Resolve
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.LinkPoly.KauffmanBracket

/-!
# Tests for the resolutions of a link diagram

The resolution `Diagram.PD.resolution D L` joins the four arc ends at every crossing by two new
arcs: by the 1-resolution at the crossings of `L` and by the 0-resolution at the others.  The
tests show which ends are joined: at a crossing outside `L` each end of the strand that passes
over is joined to the next end clockwise, at a crossing of `L` to the next end
counterclockwise, so that a new arc always joins an end of the upper strand to an end of the
lower strand of the same crossing.  They show that the sets of crossings correspond bijectively
to the choices of a resolution at each crossing, so that a diagram with `n` crossings has
`2 ^ n` resolutions; that adding a crossing to `L` changes the resolution at that crossing
only; that the curves of `D(L)` are those of the resolution of the diagram in which one
crossing has been replaced by its 0-resolution or its 1-resolution (`Diagram.PD.resolve`),
according to whether the crossing lies in `L`; that the Seifert resolution is `D(L)` for the
set `L` of the negative crossings; and that the Kauffman state sum is the sum over the sets `L`
in which `D(L)` has the weight `A ^ (n - |L|) * A⁻¹ ^ |L|`, so that the 0-resolution is the
`A`-smoothing.  The curves of the resolutions are counted for the diagrams of the unknot with
one crossing, where the two resolutions have two curves and one curve, in the order fixed by
the strand that passes over; for a diagram with two crossings in which `D(a)` has two curves
and `D(ab)` three; for the Hopf link; and for the left-handed trefoil, whose cube has `3`, `2`,
`1`, `2` curves according to the size of `L`.  The codes `kinkCode b` and `trefoilCode b` of the
lemma files are used for the unknot and the trefoil.
-/

namespace Diagram

namespace PD

namespace ResolutionSanity

open Diagram.Example

/-! ### The new arcs at one crossing -/

/-- Value. At a crossing outside `L` the resolution `D(L)` is the 0-resolution: each end of the
strand that passes over is joined to the next end clockwise, and each end of the strand that
passes under to the next end counterclockwise. -/
theorem resolution_apply_of_notMem (D : PD) {L : Finset D.Crossing} {c : D.Crossing}
    (hc : c ∉ L) (i : ZMod 4) :
    D.resolution L (c, i) = if D.isOver (c, i) then (c, i - 1) else (c, i + 1) := by
  show D.smooth (fun c => decide (c ∈ L)) (c, i) = _
  unfold smooth
  cases h : D.isOver (c, i) <;> simp [hc]

/-- Value. At a crossing of `L` the resolution `D(L)` is the 1-resolution: each end of the
strand that passes over is joined to the next end counterclockwise, and each end of the strand
that passes under to the next end clockwise. -/
theorem resolution_apply_of_mem (D : PD) {L : Finset D.Crossing} {c : D.Crossing}
    (hc : c ∈ L) (i : ZMod 4) :
    D.resolution L (c, i) = if D.isOver (c, i) then (c, i + 1) else (c, i - 1) := by
  show D.smooth (fun c => decide (c ∈ L)) (c, i) = _
  unfold smooth
  cases h : D.isOver (c, i) <;> simp [hc]

/-- Property. A new arc of a resolution joins two arc ends at the same crossing. -/
theorem resolution_apply_fst (D : PD) (L : Finset D.Crossing) (d : D.Dart) :
    (D.resolution L d).1 = d.1 := by
  obtain ⟨c, i⟩ := d
  by_cases hc : c ∈ L
  · rw [resolution_apply_of_mem D hc]
    split_ifs <;> rfl
  · rw [resolution_apply_of_notMem D hc]
    split_ifs <;> rfl

/-- Property. A new arc of a resolution joins an end of the strand that passes over to an end
of the strand that passes under: the two new arcs at a crossing do not cross. -/
theorem isOver_resolution_apply (D : PD) (L : Finset D.Crossing) (d : D.Dart) :
    D.isOver (D.resolution L d) = !D.isOver d := by
  obtain ⟨c, i⟩ := d
  by_cases hc : c ∈ L
  · rw [resolution_apply_of_mem D hc]
    split_ifs
    · exact D.isOver_rot c i
    · exact D.isOver_sub_one c i
  · rw [resolution_apply_of_notMem D hc]
    split_ifs
    · exact D.isOver_sub_one c i
    · exact D.isOver_rot c i

/-- Property. A resolution exchanges the two ends of each new arc. -/
theorem resolution_apply_apply (D : PD) (L : Finset D.Crossing) (d : D.Dart) :
    D.resolution L (D.resolution L d) = d :=
  D.smooth_involutive (fun c => decide (c ∈ L)) d

/-- Property. The two ends of a new arc are different arc ends. -/
theorem resolution_apply_ne (D : PD) (L : Finset D.Crossing) (d : D.Dart) :
    D.resolution L d ≠ d := fun h => by
  have h1 := isOver_resolution_apply D L d
  rw [h] at h1
  cases h2 : D.isOver d <;> simp [h2] at h1

/-- Non-example. The 0-resolution and the 1-resolution of a crossing join every arc end at the
crossing to different ends. -/
theorem resolution_apply_ne_of_mem_of_notMem (D : PD) {L L' : Finset D.Crossing}
    {c : D.Crossing} (hc : c ∈ L) (hc' : c ∉ L') (i : ZMod 4) :
    D.resolution L (c, i) ≠ D.resolution L' (c, i) := by
  rw [resolution_apply_of_mem D hc, resolution_apply_of_notMem D hc']
  have key : ∀ j : ZMod 4, j + 1 ≠ j - 1 := by decide
  split_ifs
  · exact fun h => key i (Prod.mk.inj h).2
  · exact fun h => key i (Prod.mk.inj h).2.symm

/-- Property. Adding a crossing to `L` leaves the new arcs at the other crossings as they
are. -/
theorem resolution_insert_apply (D : PD) (L : Finset D.Crossing) {c x : D.Crossing}
    (hx : x ≠ c) (i : ZMod 4) : D.resolution (insert c L) (x, i) = D.resolution L (x, i) := by
  by_cases hxL : x ∈ L
  · rw [resolution_apply_of_mem D hxL, resolution_apply_of_mem D (Finset.mem_insert_of_mem hxL)]
  · rw [resolution_apply_of_notMem D hxL,
      resolution_apply_of_notMem D fun h => hxL (Finset.mem_of_mem_insert_of_ne h hx)]

/-! ### Resolutions and sets of crossings -/

/-- Property. Different sets of crossings give different resolutions. -/
theorem resolution_injective (D : PD) : Function.Injective D.resolution := by
  intro L L' h
  ext c
  have h0 := congrArg (fun σ : Equiv.Perm D.Dart => σ (c, 0)) h
  by_cases hc : c ∈ L <;> by_cases hc' : c ∈ L'
  · exact ⟨fun _ => hc', fun _ => hc⟩
  · exact absurd h0 (resolution_apply_ne_of_mem_of_notMem D hc hc' 0)
  · exact absurd h0.symm (resolution_apply_ne_of_mem_of_notMem D hc' hc 0)
  · exact ⟨fun h => absurd h hc, fun h => absurd h hc'⟩

/-- Property. Every choice of a resolution at each crossing, that is every state, is the
resolution `D(L)` of the set `L` of the crossings where the 1-resolution was chosen. -/
theorem smoothPerm_eq_resolution (D : PD) (s : D.State) :
    D.smoothPerm s = D.resolution (Finset.univ.filter fun c => s c = true) := by
  unfold resolution
  congr 1
  funext c
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Finset.mem_filter]
  exact ⟨fun h => ⟨Finset.mem_univ c, h⟩, fun h => h.2⟩

/-- Value. A diagram with `n` crossings has `2 ^ n` resolutions. -/
theorem card_image_resolution (D : PD) :
    (Finset.univ.image D.resolution).card = 2 ^ D.numCrossings := by
  rw [Finset.card_image_of_injective _ (resolution_injective D), Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin]

/-- Non-example. In a diagram with a crossing, the resolution with the 0-resolution everywhere
is not the one with the 1-resolution everywhere. -/
theorem resolution_empty_ne_univ (D : PD) (c : D.Crossing) :
    D.resolution ∅ ≠ D.resolution Finset.univ := fun h =>
  Finset.notMem_empty c (resolution_injective D h ▸ Finset.mem_univ c)

/-! ### The curves of a resolution

Passing along an arc of the diagram and then along a new arc of the resolution follows a curve
of the resolution.  Every curve through a former crossing is followed in this way in its two
directions, and the components without crossings are curves of every resolution: the number of
curves of `D(L)` is `numCycles (D.resolution L * D.edgePerm) / 2 + D.loops`. -/

/-- Link. The curves of the resolution `D(L)` are the circles of the state that chooses the
1-resolution exactly at the crossings of `L`. -/
theorem numCircles_decide_mem (D : PD) (L : Finset D.Crossing) :
    (D.numCircles fun c => decide (c ∈ L)) =
      numCycles (D.resolution L * D.edgePerm) / 2 + D.loops :=
  rfl

/-- Link. The circles of a state are the curves of the resolution `D(L)` for the set `L` of
the crossings at which the state chooses the 1-resolution. -/
theorem numCircles_eq (D : PD) (s : D.State) :
    D.numCircles s =
      numCycles (D.resolution (Finset.univ.filter fun c => s c = true) * D.edgePerm) / 2 +
        D.loops := by
  unfold numCircles
  rw [smoothPerm_eq_resolution]

/-- Link. The curves of `D(L)` are the curves of a resolution of the diagram in which the
crossing `c` has been replaced by one of its two resolutions, in the sense of
`Diagram.PD.resolve`: by its 1-resolution if `c` lies in `L` and by its 0-resolution
otherwise; the other crossings are resolved as in `D(L)`, that is, by the set `L'` of the
remaining crossings that lie in `L`. -/
theorem numCycles_resolution_resolve (D : PD) (L : Finset D.Crossing) (c : D.Crossing)
    (L' : Finset (D.resolve c (decide (c ∈ L))).Crossing) (h : ∀ x, x ∈ L' ↔ skip c x ∈ L) :
    numCycles ((D.resolve c (decide (c ∈ L))).resolution L' *
        (D.resolve c (decide (c ∈ L))).edgePerm) / 2 + (D.resolve c (decide (c ∈ L))).loops =
      numCycles (D.resolution L * D.edgePerm) / 2 + D.loops := by
  have h0 := D.numCircles_resolve c fun x => decide (x ∈ L)
  refine Eq.trans (congrArg (D.resolve c (decide (c ∈ L))).numCircles (funext fun x => ?_)) h0
  exact decide_eq_decide.2 (h x)

/-! ### The Seifert resolution and the Kauffman state sum -/

/-- Link. The Seifert resolution of an oriented diagram is the resolution `D(L)` for the set
`L` of its negative crossings. -/
theorem smoothPerm_seifertResolution (D : PD) (o : D.Orientation) :
    D.smoothPerm (D.seifertResolution o) =
      D.resolution (Finset.univ.filter fun c => D.sign o c = -1) := by
  rw [smoothPerm_eq_resolution]
  congr 1
  ext c
  rw [Finset.mem_filter, Finset.mem_filter]
  unfold seifertResolution
  rw [decide_eq_true_iff]

/-- Link. The Kauffman state sum is a sum over the sets of crossings: the resolution `D(L)`
has the weight `A ^ (n - |L|) * A⁻¹ ^ |L|` times `(-A ^ 2 - A⁻¹ ^ 2)` to the number of its
curves, where `n` is the number of crossings.  So every 0-resolution carries the factor `A`
of the `A`-smoothing and every 1-resolution the factor `A⁻¹` of the `B`-smoothing. -/
theorem bracketAt_eq_sum_resolution {R : Type*} [CommRing R] (A : Rˣ) (D : PD) :
    LinkPoly.bracketAt A D = ∑ L : Finset D.Crossing,
      (A : R) ^ (D.numCrossings - L.card) * ((A⁻¹ : Rˣ) : R) ^ L.card *
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^
          (numCycles (D.resolution L * D.edgePerm) / 2 + D.loops) := by
  unfold LinkPoly.bracketAt
  have hbij : Function.Bijective
      fun L : Finset D.Crossing => (fun c => decide (c ∈ L) : D.State) := by
    refine ⟨fun L L' h => ?_, fun s => ⟨Finset.univ.filter fun c => s c = true, ?_⟩⟩
    · ext c
      have := congrFun h c
      rwa [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff] at this
    · funext c
      rw [Bool.eq_iff_iff, decide_eq_true_iff, Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ c, h⟩⟩
  refine (Fintype.sum_bijective _ hbij _ _ fun L => ?_).symm
  have h1 : (Finset.univ.filter fun c => decide (c ∈ L) = false) = Lᶜ := by
    ext c
    rw [Finset.mem_filter, decide_eq_false_iff_not, Finset.mem_compl]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ c, h⟩⟩
  have h2 : (Finset.univ.filter fun c => decide (c ∈ L) = true) = L := by
    ext c
    rw [Finset.mem_filter, decide_eq_true_iff]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ c, h⟩⟩
  rw [h1, h2, Finset.card_compl, Fintype.card_fin, numCircles_decide_mem]

/-! ### Values -/

/-- Example. The code `kinkCode true` with one crossing is a diagram of the unknot, and the code
`trefoilCode true` with three crossings is a diagram of the left-handed trefoil. -/
theorem isDiagramOf_kinkCode_trefoilCode :
    (Example.kinkCode true).IsDiagramOf (Example.kinkCodeOrientation true) Knot.unknot ∧
      (trefoilCode true).IsDiagramOf (trefoilCodeOrientation true) Knot.leftTrefoil :=
  ⟨PresentsSanity.isDiagramOf_kinkCode_unknot, isDiagramOf_trefoilCode_leftTrefoil⟩

/-- Value. The diagram of the unknot with one crossing has two resolutions.  If the strand
through the darts `1` and `3` passes over, the 0-resolution of the crossing has two curves and
the 1-resolution has one. -/
theorem numCycles_resolution_kinkCode_true :
    numCycles ((Example.kinkCode true).resolution (∅ : Finset (Fin 1)) *
        (Example.kinkCode true).edgePerm) / 2 + (Example.kinkCode true).loops = 2 ∧
      numCycles ((Example.kinkCode true).resolution ({0} : Finset (Fin 1)) *
        (Example.kinkCode true).edgePerm) / 2 + (Example.kinkCode true).loops = 1 := by
  decide

/-- Value. Changing the crossing exchanges its two resolutions, since the 0-resolution is the
`A`-smoothing, which turns from the strand that passes over: if the strand through the darts
`1` and `3` passes under, the 0-resolution has one curve and the 1-resolution has two. -/
theorem numCycles_resolution_kinkCode_false :
    numCycles ((Example.kinkCode false).resolution (∅ : Finset (Fin 1)) *
        (Example.kinkCode false).edgePerm) / 2 + (Example.kinkCode false).loops = 1 ∧
      numCycles ((Example.kinkCode false).resolution ({0} : Finset (Fin 1)) *
        (Example.kinkCode false).edgePerm) / 2 + (Example.kinkCode false).loops = 2 := by
  decide

/-- A diagram of a knot with two crossings: in the diagram of the unknot in which one arc is
pushed across another, the first crossing is changed, so that the strand on top at one crossing
is below at the other. -/
def twistedUnknot : PD := twoCrossingUnknot.crossingChange (0 : Fin 2)

/-- The diagram `twistedUnknot` has two crossings and one component. -/
theorem twistedUnknot_numComponents :
    twistedUnknot.numCrossings = 2 ∧ twistedUnknot.numComponentsB = 1 := by
  decide

/-- Value. A diagram with two crossings `a`, `b` and its four resolutions: for the diagram
`twistedUnknot`, `D(∅)` is one curve, `D(a)` and `D(b)` have two curves, and `D(ab)` has
three. -/
theorem numCycles_resolution_twistedUnknot :
    numCycles (twistedUnknot.resolution (∅ : Finset (Fin 2)) * twistedUnknot.edgePerm) / 2 +
        twistedUnknot.loops = 1 ∧
      numCycles (twistedUnknot.resolution ({0} : Finset (Fin 2)) * twistedUnknot.edgePerm) / 2 +
        twistedUnknot.loops = 2 ∧
      numCycles (twistedUnknot.resolution ({1} : Finset (Fin 2)) * twistedUnknot.edgePerm) / 2 +
        twistedUnknot.loops = 2 ∧
      numCycles (twistedUnknot.resolution ({0, 1} : Finset (Fin 2)) * twistedUnknot.edgePerm) /
        2 + twistedUnknot.loops = 3 := by
  decide

/-- Value. The four resolutions of the standard diagram of the Hopf link: `D(∅)` and `D(ab)`
have two curves, `D(a)` and `D(b)` have one. -/
theorem numCycles_resolution_hopf :
    numCycles (hopf.resolution (∅ : Finset (Fin 2)) * hopf.edgePerm) / 2 + hopf.loops = 2 ∧
      numCycles (hopf.resolution ({0} : Finset (Fin 2)) * hopf.edgePerm) / 2 + hopf.loops = 1 ∧
      numCycles (hopf.resolution ({1} : Finset (Fin 2)) * hopf.edgePerm) / 2 + hopf.loops = 1 ∧
      numCycles (hopf.resolution ({0, 1} : Finset (Fin 2)) * hopf.edgePerm) / 2 + hopf.loops =
        2 := by
  decide

/-- Value. The eight resolutions of the diagram `trefoilCode true` of the left-handed trefoil
with its three crossings: `D(∅)` has three curves, each `D(a)` two, each `D(ab)` one, and
`D(abc)` two. -/
theorem numCycles_resolution_trefoilCode :
    numCycles ((trefoilCode true).resolution (∅ : Finset (Fin 3)) *
        (trefoilCode true).edgePerm) / 2 + (trefoilCode true).loops = 3 ∧
      (∀ a : Fin 3, numCycles ((trefoilCode true).resolution ({a} : Finset (Fin 3)) *
        (trefoilCode true).edgePerm) / 2 + (trefoilCode true).loops = 2) ∧
      (∀ a b : Fin 3, a ≠ b → numCycles ((trefoilCode true).resolution ({a, b} : Finset (Fin 3)) *
        (trefoilCode true).edgePerm) / 2 + (trefoilCode true).loops = 1) ∧
      numCycles ((trefoilCode true).resolution (Finset.univ : Finset (Fin 3)) *
        (trefoilCode true).edgePerm) / 2 + (trefoilCode true).loops = 2 := by
  decide

/-- Non-example. In the diagram of the left-handed trefoil the resolution of a set of one
crossing is not the Seifert resolution, which takes the 1-resolution at all three crossings. -/
theorem resolution_trefoilCode_ne_seifertResolution (a : Fin 3) :
    (trefoilCode true).resolution ({a} : Finset (Fin 3)) ≠
      (trefoilCode true).smoothPerm
        ((trefoilCode true).seifertResolution (trefoilCodeOrientation true)) := by
  revert a
  decide

end ResolutionSanity

end PD

end Diagram
