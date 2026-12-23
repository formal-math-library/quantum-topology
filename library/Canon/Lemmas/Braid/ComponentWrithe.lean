/-
The writhe of each component of a closed braid, as a weighted exponent sum of the word.
-/
import Canon.Lemmas.Braid.BlackboardClosure
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Braid.ClosureDiagram.Components
import Canon.Lemmas.Braid.LabelledExponent
import Canon.Lemmas.Diagram.BlackboardWrithe
import Canon.Lemmas.Diagram.PresentsSelfWrithe

/-!
# The writhe of the components of a closed braid

Seen from above, the closed braid of a word is a link diagram with one crossing for every letter.
A crossing is a self-crossing of the component `i` exactly when both strands of its letter lie
on this component, so the signed number of the self-crossings of the component `i`, its writhe,
is the weighted exponent sum of the word for the labelling of the slots by the components and
the weight that is `1` on the pair `(i, i)` and `0` elsewhere.  The writhe of a component is an
invariant of the link framed by the vertical field, hence:

* `Diagram.PlaneDiagram.IsProjectionOf.finsum_overCrossings_eq_of_isBlackboard`: the signed
  numbers of the crossings of one curve over another, and of the self-crossings of a curve, are
  invariants of the link framed by the vertical field.
* `Braid.IsClosedBraidFrom.weightedExponent_diag`: the weighted exponent sum of a word, for
  weights that vanish on pairs of different labels, is the weighted sum of the writhes of the
  components of its closed braid.
* `Braid.weightedExponent_diag_eq_of_framed_isotopic`: two words whose closed braids, with the
  vertical field, are isotopic framed links with numbered components have the same such
  weighted exponent sums.
-/

open scoped Manifold

namespace Diagram

namespace PlaneDiagram

/-- **The writhes of the components are invariants of the link framed by the vertical field.**
If two plane diagrams are the vertical projections of the links of two framed links whose field
is the vertical field, and the two framed links are isotopic as framed links, then the signed
numbers of the crossings at which the curve `i` passes over the curve `j` agree, and so do the
signed numbers of the self-crossings of the curve `i`. -/
theorem IsProjectionOf.finsum_overCrossings_eq_of_isBlackboard {p : ℕ}
    {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p} {D D' : Diagram.PlaneDiagram p}
    (hD : D.IsProjectionOf K.toLink) (hb : K.IsBlackboard) (hD' : D'.IsProjectionOf K'.toLink)
    (hb' : K'.IsBlackboard) (h : K.IsotopicB K') (i j : Fin p) :
    ∑ᶠ q ∈ D.overCrossings i j, D.localWrithe q =
      ∑ᶠ q ∈ D'.overCrossings i j, D'.localWrithe q := by
  have k1 : K = Knot.FramedLink.blackboard K.toLink Diagram.vertical
      hD.vertical_ne_smul_deriv := hb.eq_blackboard
  have k2 : K' = Knot.FramedLink.blackboard K'.toLink Diagram.vertical
      hD'.vertical_ne_smul_deriv := hb'.eq_blackboard
  have i1 : K.IsotopicB (Diagram.horizontalFramed K.toLink hD.deriv_horizontal) := by
    have h1 := hD.blackboard_isotopic_horizontalFramed
    rwa [← k1] at h1
  have i2 : K'.IsotopicB (Diagram.horizontalFramed K'.toLink hD'.deriv_horizontal) := by
    have h2 := hD'.blackboard_isotopic_horizontalFramed
    rwa [← k2] at h2
  exact Diagram.PlaneDiagram.IsProjectionOf.finsum_overCrossings_eq_of_framed_isotopic
    (K := Diagram.horizontalFramed K.toLink hD.deriv_horizontal)
    (K' := Diagram.horizontalFramed K'.toLink hD'.deriv_horizontal) hD
    (fun i t => ⟨Diagram.leftNormal_apply_two _, Diagram.inner_leftNormal_self _⟩) hD'
    (fun i t => ⟨Diagram.leftNormal_apply_two _, Diagram.inner_leftNormal_self _⟩)
    ((i1.symm.trans h).trans i2) i j

end PlaneDiagram

end Diagram

namespace Braid

variable {ι : Type*} {n m : ℕ}

/-- **The weighted exponent sum as a sum over the letters.**  The letter number `j` counts with
the labels of the slots in which the two strands through its crossing start the word. -/
theorem weightedExponent_eq_sum (φ : ι → ι → ℤ) (w : List (Fin (n - 1) × Bool))
    (lab : Fin n → ι) :
    weightedExponent φ w lab = ∑ j : Fin w.length,
      if (w.get j).2 then φ (lab (dartSlot w (j, 0))) (lab (dartSlot w (j, 1)))
      else -φ (lab (dartSlot w (j, 1))) (lab (dartSlot w (j, 0))) := by
  induction w generalizing lab with
  | nil => rfl
  | cons g w ih =>
    rw [weightedExponent_cons, ih]
    have hsum := Fin.sum_univ_succ (n := w.length) fun j : Fin (w.length + 1) =>
      if ((g :: w).get j).2 then φ (lab (dartSlot (g :: w) (j, 0))) (lab (dartSlot (g :: w) (j, 1)))
      else -φ (lab (dartSlot (g :: w) (j, 1))) (lab (dartSlot (g :: w) (j, 0)))
    exact hsum.symm

variable {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- A labelling of the slots that is constant on the cycles of the permutation of the word and
gives the base slot of every component its number labels every slot by its component. -/
theorem IsClosedBraidFrom.baseOf_eq (h : IsClosedBraidFrom w f L) {lab : Fin n → Fin m}
    (hlab : ∀ k, lab (strandPerm w k) = lab k) (hf : ∀ c, lab (f c) = c) (k : Fin n) :
    h.baseOf k = lab k := by
  have h2 : ∀ (r : ℕ) (j : Fin n), lab ((strandPerm w ^ r) j) = lab j := by
    intro r
    induction r with
    | zero => intro j; rfl
    | succ r ih =>
      intro j
      rw [pow_succ', Equiv.Perm.mul_apply, hlab, ih]
  have h1 := h.pow_turnOf k
  rw [← hf (h.baseOf k), ← h2 (h.turnOf k) (f (h.baseOf k)), h1]

/-- **The weighted exponent sum of a word through the writhes of the components of its closed
braid.**  Let the slots of the word `w` be labelled by the components of a closed braid of `w`,
and let the weight of a pair of labels be `ψ i` for the pair `(i, i)` and `0` for two different
labels.  Then the weighted exponent sum of `w` is the sum over the components `i` of `ψ i`
times the writhe of the component `i`, the signed number of the self-crossings of the curve `i`
of a plane diagram that is the vertical projection of the closed braid. -/
theorem IsClosedBraidFrom.weightedExponent_diag (h : IsClosedBraidFrom w f L)
    {D : Diagram.PlaneDiagram m} (hD : D.IsProjectionOf L) {lab : Fin n → Fin m}
    (hlab : ∀ k, lab (strandPerm w k) = lab k) (hf : ∀ c, lab (f c) = c) (ψ : Fin m → ℤ) :
    weightedExponent (fun x y => if x = y then ψ x else 0) w lab =
      ∑ i, ψ i * ∑ᶠ q ∈ D.overCrossings i i, D.localWrithe q := by
  have hM := h.isMarking hD
  have hcomp : ∀ d : Fin w.length × ZMod 4, h.dartComp d = lab (dartSlot w d) := fun d =>
    h.baseOf_eq hlab hf _
  have hfin : ∀ i, ∑ᶠ q ∈ D.overCrossings i i, D.localWrithe q =
      ∑ j : Fin w.length, if lab (dartSlot w (j, 0)) = i ∧ lab (dartSlot w (j, 1)) = i then
        (if (w.get j).2 then (1 : ℤ) else -1) else 0 := by
    intro i
    rw [← hM.sum_sign_self i, Finset.sum_filter]
    refine Finset.sum_congr rfl fun (j : Fin w.length) _ => ?_
    have e0 : h.dartComp (j, 0) = lab (dartSlot w (j, 0)) := hcomp _
    have e1 : h.dartComp (j, 1) = lab (dartSlot w (j, 1)) := hcomp _
    have e2 := sign_closureOrientation w j
    change (if h.dartComp (j, 0) = i ∧ h.dartComp (j, 1) = i then
      (closureDiagram w).sign (closureOrientation w) j else 0) = _
    rw [e0, e1, e2]
  rw [weightedExponent_eq_sum]
  simp only [hfin, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (lab (dartSlot w (j, 0)))
    (fun i _ hi => by rw [if_neg fun h' => hi h'.1.symm, mul_zero])
    (fun hn => absurd (Finset.mem_univ _) hn)]
  generalize lab (dartSlot w (j, 0)) = a
  generalize lab (dartSlot w (j, 1)) = b
  generalize (w.get j).2 = s
  by_cases hab : a = b
  · subst hab
    cases s <;> simp
  · have hba : ¬ b = a := fun h' => hab h'.symm
    cases s <;> simp [hab, hba]

/-- **The weighted exponent sums that the framed link remembers.**  Let the closed braids of two
words, with the vertical field, be isotopic framed links with numbered components, and let the
slots of each word be labelled by the components.  Then the two words have the same weighted
exponent sum for every weight that vanishes on pairs of different labels: the writhe of every
component of the closed braid is an invariant of the framed link. -/
theorem weightedExponent_diag_eq_of_framed_isotopic {n' p : ℕ}
    {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p} {f : Fin p → Fin n}
    {f' : Fin p → Fin n'} (hK : IsClosedBraidFrom w f K.toLink) (hb : K.IsBlackboard)
    (hK' : IsClosedBraidFrom w' f' K'.toLink) (hb' : K'.IsBlackboard) (h : K.IsotopicB K')
    {lab : Fin n → Fin p} {lab' : Fin n' → Fin p}
    (hlab : ∀ k, lab (strandPerm w k) = lab k) (hf : ∀ c, lab (f c) = c)
    (hlab' : ∀ k, lab' (strandPerm w' k) = lab' k) (hf' : ∀ c, lab' (f' c) = c)
    (ψ : Fin p → ℤ) :
    weightedExponent (fun x y => if x = y then ψ x else 0) w lab =
      weightedExponent (fun x y => if x = y then ψ x else 0) w' lab' := by
  rw [hK.weightedExponent_diag hK.isProjectionOf_planeDiagram hlab hf ψ,
    hK'.weightedExponent_diag hK'.isProjectionOf_planeDiagram hlab' hf' ψ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hK.isProjectionOf_planeDiagram.finsum_overCrossings_eq_of_isBlackboard hb
    hK'.isProjectionOf_planeDiagram hb' h i i]

end Braid
