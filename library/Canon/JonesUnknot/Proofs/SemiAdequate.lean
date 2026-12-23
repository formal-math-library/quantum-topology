/-
The Jones polynomial detects the unknot among the knots with a semi-adequate diagram.
-/
import Canon.JonesUnknot.Proofs.SimpleDiagrams
import Canon.Lemmas.Diagram.Adequate
import Canon.Lemmas.Knot.ConnectedSum
import Canon.Lemmas.Knot.GenusZero
import Canon.Lemmas.Knot.SeifertAlgorithm.Positive
import Canon.Lemmas.Lee.AlternatingStates
import Canon.Lemmas.Lee.Positive
import Canon.Lemmas.LinkPoly.JonesSkein
import Canon.Lemmas.LinkPoly.MortonCromwell.MirrorDiagram
import Canon.Lemmas.SkeinStructure.StateSurface.BracketTop

/-!
# The Jones polynomial and the unknot: semi-adequate diagrams

A diagram is semi-adequate when it is `A`-adequate or `B`-adequate.  Let `(P, o)` be an
`A`-adequate diagram of a knot with Jones polynomial `1`.

* The second coefficient of the Jones polynomial vanishes, so the circles of the all-`A` state and
  the pairs of circles that share a crossing form a tree.  A tree has a colouring in two colours,
  and the diagram of a knot has only two labellings of the circles of all its states with
  different labels at every crossing.  Those of the smoothing along the orientation are of this
  kind, so this smoothing is the all-`A` state: all crossings are positive.
* The lowest power of the Jones polynomial of a positive diagram of a knot is the genus of the
  surface of Seifert's algorithm.  Here it is `0`, so the knot bounds a disc.

The case of a `B`-adequate diagram is the mirror image.

These are special cases of `JonesUnknot.isotopic_unknot_of_jones_eq_one`, not proofs of it: the
knots all of whose diagrams are neither `A`- nor `B`-adequate are left.

## Main results

* `FurtherProofs.JonesUnknot.isPositive_of_jones_eq_one`
* `FurtherProofs.JonesUnknot.isotopic_unknot_of_jones_eq_one_of_isSemiAdequate`
-/

open scoped Manifold

namespace FurtherProofs.JonesUnknot

open Diagram LinkPoly LaurentPolynomial SkeinStructure

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}

/-- The Laurent polynomial `1` has its only coefficient at `0`. -/
theorem coeff_one_apply (j : ℤ) : (1 : ℤ[T;T⁻¹]).coeff j = if j = 0 then 1 else 0 := by
  rw [← T_zero, T_apply]
  exact if_congr eq_comm rfl rfl

/-- The lowest power in the Laurent polynomial `1` is `0`. -/
theorem isLeast_coeff_one : IsLeast {j : ℤ | (1 : ℤ[T;T⁻¹]).coeff j ≠ 0} 0 := by
  refine ⟨by simp [coeff_one_apply], fun j hj => ?_⟩
  by_contra h
  exact hj (by rw [coeff_one_apply, if_neg (by omega)])

/-- If the circles of the all-`A` state of a knot diagram have a colouring in two colours with
different colours at every crossing, then the diagram is positive. -/
theorem isPositive_of_colouring (h1 : P.numComponentsB = 1) (f : P.Circle (fun _ => false) → Bool)
    (hf : ∀ c : P.Crossing, f (P.dartCircle _ (c, 0)) ≠ f (P.dartCircle _ (c, 2))) :
    P.IsPositive o := by
  classical
  intro c
  by_contra hc
  obtain ⟨x, hx, hxs⟩ := P.isPlanar.exists_isAlternating_state_eq o
  have hcard := P.isPlanar.card_alternating_states
  rw [h1, pow_one] at hcard
  have key : ∀ a b d : {x : Σ s : P.State, P.Circle s → Bool //
      ∀ c, x.2 (P.circleOf x.1 (P.edgeOf (c, 0))) ≠ x.2 (P.circleOf x.1 (P.edgeOf (c, 2)))},
      a ≠ b → a ≠ d → b ≠ d → False := by
    intro a b d hab had hbd
    have := Finset.card_le_univ {a, b, d}
    rw [Finset.card_eq_three.2 ⟨a, b, d, hab, had, hbd, rfl⟩] at this
    have h3 : Fintype.card {x : Σ s : P.State, P.Circle s → Bool //
      ∀ c, x.2 (P.circleOf x.1 (P.edgeOf (c, 0))) ≠ x.2 (P.circleOf x.1 (P.edgeOf (c, 2)))} = 2 :=
      by convert hcard
    omega
  have hs : x.state c ≠ false := by
    rw [hxs, PD.orientedState_eq_decide_sign]
    have : P.sign o c = -1 := (P.sign_eq_one_or o c).resolve_left hc
    simp [this]
  refine key ⟨⟨fun _ => false, f⟩, hf⟩ ⟨⟨fun _ => false, fun C => !f C⟩, fun c h => hf c ?_⟩
    ⟨⟨x.state, x.label⟩, hx⟩ (fun h => ?_) (fun h => ?_) (fun h => ?_)
  · exact Bool.not_inj h
  · have h2 := congrArg Subtype.val h
    have h3 := eq_of_heq (Sigma.mk.inj h2).2
    have h4 := congrFun h3 (P.dartCircle _ (c, 0))
    simp at h4
  · exact hs (congrFun (Sigma.mk.inj (congrArg Subtype.val h)).1 c).symm
  · exact hs (congrFun (Sigma.mk.inj (congrArg Subtype.val h)).1 c).symm

/-- **An `A`-adequate diagram of a knot with Jones polynomial `1` is positive.** -/
theorem isPositive_of_jones_eq_one (h1 : P.numComponentsB = 1) (hA : P.IsAAdequate)
    (hV : jones P o = 1) : P.IsPositive o := by
  have hc := PD.isConnected_of_numComponents_eq_one P h1
  have hk : IsLeast {j | (jones P o).coeff j ≠ 0} 0 := hV ▸ isLeast_coeff_one
  have htree := (StateGraph.coeff_jones_add_two_eq_zero_iff o hc hA hk).1
    (by rw [hV, coeff_one_apply, if_neg (by omega)])
  obtain ⟨κ⟩ := htree.colorable_two
  refine isPositive_of_colouring h1 (fun C => decide (κ C = 0)) fun c h => ?_
  have hadj : (StateGraph.circleGraph P fun _ => false).Adj (P.dartCircle _ (c, 0))
      (P.dartCircle _ (c, 2)) := ⟨P.isAAdequate_iff_dartCircle_ne.1 hA c, c, rfl⟩
  have hne := κ.valid hadj
  generalize κ (P.dartCircle _ (c, 0)) = a at h hne
  generalize κ (P.dartCircle _ (c, 2)) = b at h hne
  revert a b
  decide

/-- A knot of the sphere with an `A`-adequate diagram with Jones polynomial `1` is trivial. -/
theorem isotopic_unknot_of_jones_eq_one_of_isAAdequate (hP : P.IsDiagramOfSphere o K)
    (hV : jones P o = 1) (hA : P.IsAAdequate) : K.IsotopicB Knot.unknot.toSphere := by
  have h1 : P.numComponentsB = 1 := by
    obtain ⟨L, -, hL⟩ := hP
    exact hL.numComponents_eq
  have hpos := isPositive_of_jones_eq_one h1 hA hV
  obtain ⟨L, F, g, hKL, hF, hg, hcount⟩ := Knot.exists_isSeifertSurface_of_isPositive K P o hP hpos
  have hk := StateGraph.two_mul_eq_of_isLeast_jones o
    (PD.isConnected_of_numComponents_eq_one P h1) hA (k := 0) (hV ▸ isLeast_coeff_one)
  have hw : P.writhe o = P.numCrossings := by
    rw [PD.writhe, Finset.sum_congr rfl fun c _ => hpos c]
    simp
  obtain rfl : g = 0 := by omega
  exact hKL.trans (hF.isotopic_unknot_of_isOfType_zero hg).toSphere

/-- **The Jones polynomial detects the unknot among the knots with a semi-adequate diagram.**  Let
`K` be a knot of the 3-sphere with an `A`-adequate or a `B`-adequate diagram.  If the Jones
polynomial of `K`, computed from any diagram of `K`, is `1`, then `K` is the unknot. -/
theorem isotopic_unknot_of_jones_eq_one_of_isSemiAdequate (hP : P.IsDiagramOfSphere o K)
    (hV : jones P o = 1) (hP' : P'.IsDiagramOfSphere o' K)
    (hs : P'.IsAAdequate ∨ P'.IsBAdequate) : K.IsotopicB Knot.unknot.toSphere := by
  have hV' : jones P' o' = 1 :=
    (ConjectureProofs.JonesUnknot.jones_eq_of_isDiagramOfSphere hP' hP).trans hV
  rcases hs with hA | hB
  · exact isotopic_unknot_of_jones_eq_one_of_isAAdequate hP' hV' hA
  · have h := isotopic_unknot_of_jones_eq_one_of_isAAdequate
      (MortonCromwell.isDiagramOfSphere_mirror hP')
      ((jones_mirror P' o' _ rfl).trans (by rw [hV', map_one])) (P'.isAAdequate_mirror.2 hB)
    have h2 := MortonCromwell.isotopic_sphereMirror h
    rwa [MortonCromwell.sphereMirror_sphereMirror_eq, ← MortonCromwell.toSphere_mirror,
      Knot.mirror_unknot_eq] at h2

end FurtherProofs.JonesUnknot
