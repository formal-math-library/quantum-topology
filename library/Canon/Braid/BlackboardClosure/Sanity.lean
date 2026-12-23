import Canon.Braid.BlackboardClosure
import Canon.Lemmas.Braid.BlackboardClosure

/-!
# Tests for the closure of a braid as a framed link

Examples and values of `Braid.IsBlackboardClosure`:

* the plane circle with the vertical field is a closure of the trivial braid on one strand, and
  so is the plane circle with the radial field, which is isotopic to it as a framed knot;
* the knot `t ↦ ((3 + cos t) cos 2t, (3 + cos t) sin 2t, -sin t)`, which winds twice around the
  axis and crosses itself once in its diagram, with the vertical field, is a closure of the
  generator of the braid group on two strands, and its mirror image in the horizontal plane is a
  closure of the inverse of the generator;
* the closed braid of a word with the vertical field is a closure of its braid, and every braid
  has a closure;
* forgetting the framing of a closure leaves a closure of the braid as an oriented link, so the
  number of components is the number of cycles of the permutation;
* the closure is a property of the framed oriented link type, it is well defined up to
  equivalence of framed links whatever word is chosen for the braid, and conjugate braids have
  the same closures;
* the framing of the closure: the self-linking number of a framed knot that is a closure of a
  braid is the exponent sum of the braid, for instance `3` for the cube of the generator on two
  strands, so the framed knot remembers the exponent sum of the braids that close to it;
* the self-linking number of every closure of a braid is also the writhe of a diagram of a
  closure whose blackboard framing is the framing of the closure, so this writhe is an invariant
  of the braid; it is `0` for the trivial braid on one strand, `1` for the generator on two
  strands and `-1` for its inverse, although the three closures are the same knot;
* the framing matters: the plane circle with a field that turns once around it is not a closure
  of the trivial braid on one strand, the plane circle with the vertical field is not a closure
  of the generator on two strands, and a closure of the generator is not a closure of its
  inverse nor of the trivial braid on one strand, although the underlying knots are closures of
  these braids.
-/

namespace Braid

namespace BlackboardClosureSanity

open scoped Manifold

section Examples

/-- Example. The plane circle `t ↦ (cos t, sin t, 0)` with the constant vertical field
`(0, 0, 1)` is a closure of the trivial braid on one strand, with the blackboard framing. -/
theorem isBlackboardClosure_one_circle_vertical :
    ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, K.toFun 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
        (∀ t, K.framing 0 t = !₂[0, 0, 1]) ∧
          ∀ β : BraidGroup 1, β = 1 → IsBlackboardClosure β K := by
  refine ⟨upright Knot.unknot isBraided_unknot, fun t => rfl, fun t => ?_, ?_⟩
  · rw [upright_framing]
    ext i
    fin_cases i <;> simp
  · rintro β rfl
    exact isBlackboardClosure_one_unknot

/-- Example. The plane circle with the radial field `t ↦ (cos t, sin t, 0)`, which points away
from the centre in the plane of the circle, is a closure of the trivial braid on one strand as
well: it is isotopic, as a framed knot, to the circle with the vertical field. -/
theorem isBlackboardClosure_one_circle_radial :
    ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, K.toFun 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
        (∀ t, K.framing 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
          ∀ β : BraidGroup 1, β = 1 → IsBlackboardClosure β K := by
  refine ⟨radialUnknot, fun _ => rfl, fun _ => rfl, ?_⟩
  rintro β rfl
  exact isBlackboardClosure_one_unknot.of_isotopic upright_unknot_isotopic_radialUnknot

/-- Example. The knot `t ↦ ((3 + cos t) cos 2t, (3 + cos t) sin 2t, -sin t)` winds twice around
the vertical axis; its vertical projection is a diagram with the single crossing `(-3, 0)`. With
the constant vertical field `(0, 0, 1)` it is a closure of the generator `σ 0` of the braid group
on two strands, with the blackboard framing. -/
theorem isBlackboardClosure_σ_winding :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (D : Diagram.PlaneDiagram 1),
      (∀ t, K.toFun 0 t = !₂[(3 + Real.cos t) * Real.cos (2 * t),
          (3 + Real.cos t) * Real.sin (2 * t), -Real.sin t]) ∧
        (∀ t, K.framing 0 t = !₂[0, 0, 1]) ∧
          D.IsProjectionOf K.toLink ∧ D.crossings = {!₂[-3, 0]} ∧
            ∀ β : BraidGroup 2, β = BraidGroup.σ 0 → IsBlackboardClosure β K := by
  refine ⟨upright (windingKnot true) (isBraided_windingKnot true), windingDiagram true,
    fun t => ?_, fun t => ?_, windingDiagram_isProjectionOf true, crossings_windingDiagram true,
    ?_⟩
  · show windingKnot true 0 t = _
    rw [windingKnot_apply]
    simp [windingCurve, letterSign]
  · rw [upright_framing]
    ext i
    fin_cases i <;> simp
  · rintro β rfl
    exact isBlackboardClosure_windingKnot true

/-- Example. The mirror image `t ↦ ((3 + cos t) cos 2t, (3 + cos t) sin 2t, sin t)` of that knot
in the horizontal plane, with the constant vertical field `(0, 0, 1)`, is a closure of the inverse
of the generator `σ 0` of the braid group on two strands, with the blackboard framing. -/
theorem isBlackboardClosure_σ_inv_winding_mirror :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (D : Diagram.PlaneDiagram 1),
      (∀ t, K.toFun 0 t = !₂[(3 + Real.cos t) * Real.cos (2 * t),
          (3 + Real.cos t) * Real.sin (2 * t), Real.sin t]) ∧
        (∀ t, K.framing 0 t = !₂[0, 0, 1]) ∧
          D.IsProjectionOf K.toLink ∧ D.crossings = {!₂[-3, 0]} ∧
            ∀ β : BraidGroup 2, β = (BraidGroup.σ 0)⁻¹ → IsBlackboardClosure β K := by
  refine ⟨upright (windingKnot false) (isBraided_windingKnot false), windingDiagram false,
    fun t => ?_, fun t => ?_, windingDiagram_isProjectionOf false,
    crossings_windingDiagram false, ?_⟩
  · show windingKnot false 0 t = _
    rw [windingKnot_apply]
    simp [windingCurve, letterSign]
  · rw [upright_framing]
    ext i
    fin_cases i <;> simp
  · rintro β rfl
    exact isBlackboardClosure_windingKnot false

/-- Example. A closed braid of a word, framed by the constant vertical field, is a closure with
the blackboard framing of the braid that the word represents. -/
theorem isBlackboardClosure_mk_of_isClosedBraid {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m} (hK : IsClosedBraid w K.toLink)
    (hb : ∀ i t, K.framing i t = !₂[0, 0, 1]) :
    IsBlackboardClosure (BraidGroup.mk n (FreeGroup.mk w)) K := by
  rw [hK.eq_upright (isBlackboard_of_framing_eq hb)]
  exact isBlackboardClosure_upright hK

/-- Example. Every braid has a closure with the blackboard framing. -/
theorem exists_isBlackboardClosure_of_braid {n : ℕ} (β : BraidGroup n) :
    ∃ (m : ℕ) (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m), IsBlackboardClosure β L :=
  exists_framedLink_isBlackboardClosure β

end Examples

section Properties

/-- Property. Forgetting the framing of a closure with the blackboard framing leaves a closure
of the braid as an oriented link. -/
theorem isClosure_toLink {n m : ℕ} {β : BraidGroup n}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m} (h : IsBlackboardClosure β L) :
    IsClosure β L.toLink :=
  h.isClosure

/-- Property. A closure of a braid `β` with the blackboard framing has as many components as
the permutation of `β` has cycles, fixed strands included. -/
theorem card_components_eq_card_cycles {n m : ℕ} {β : BraidGroup n}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m} (h : IsBlackboardClosure β L) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (BraidGroup.toPerm n β))) = m :=
  h.isClosure.card_eq

/-- Property. Being a closure with the blackboard framing is a property of the framed oriented
link type: a framed link equivalent to a closure of `β`, that is, isotopic to it as a framed link
after a renumbering of the components, is a closure of `β`. -/
theorem isBlackboardClosure_of_equivalent {n m : ℕ} {β : BraidGroup n}
    {L L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m} (h : IsBlackboardClosure β L)
    (h' : L.Equivalent L') : IsBlackboardClosure β L' :=
  h.of_equivalent h'

/-- Property. The closure with the blackboard framing is well defined: any two closures of a
braid, with their components numbered by the same set, are equivalent as framed oriented links.
In particular the choice of the word that represents the braid does not matter. -/
theorem equivalent_of_isBlackboardClosure {n m : ℕ} {β : BraidGroup n}
    {L L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m} (h : IsBlackboardClosure β L)
    (h' : IsBlackboardClosure β L') : L.Equivalent L' :=
  h.equivalent h'

/-- Property. Conjugate braids have the same closures with the blackboard framing. -/
theorem isBlackboardClosure_conj_iff_isBlackboardClosure {n m : ℕ} (β γ : BraidGroup n)
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m} :
    IsBlackboardClosure (γ * β * γ⁻¹) L ↔ IsBlackboardClosure β L :=
  isBlackboardClosure_conj_iff γ

/-- Value: the self-linking number of the closure is the exponent sum of the braid. Let the
framed knot `K` be a closure with the blackboard framing of a braid `β` on any number of strands.
Then the Gauss linking integral of `K` and of its copy pushed off by a small `ε > 0` along its
field is `4π` times the exponent sum of `β`, the number of generators minus the number of
inverses of generators in a word for `β`. -/
theorem linkingIntegral_pushoff_eq_exponentSum_of_isBlackboardClosure {n : ℕ} {β : BraidGroup n}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (h : IsBlackboardClosure β K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Knot.linkingIntegral (K.toFun 0) (fun t => K.toFun 0 t + ε • K.framing 0 t) =
        4 * Real.pi * ((Multiplicative.toAdd (BraidGroup.exponentSum n β) : ℤ) : ℝ) :=
  h.exists_pos_linkingIntegral_pushoff_eq_exponentSum

/-- Property: the framed closure remembers the exponent sum of the braid. If one framed knot is a
closure with the blackboard framing of two braids, on any numbers of strands, then the two braids
have the same exponent sum. -/
theorem exponentSum_eq_of_isBlackboardClosure {n n' : ℕ} {β : BraidGroup n} {β' : BraidGroup n'}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (h : IsBlackboardClosure β K)
    (h' : IsBlackboardClosure β' K) :
    BraidGroup.exponentSum n β = BraidGroup.exponentSum n' β' :=
  h.exponentSum_eq h'

/-- Property: the self-linking number of the closure is the writhe of a blackboard diagram. Let
the framed knot `K`, with the constant vertical field `(0, 0, 1)`, be a closure of a braid `β`,
and let the diagram `D` be its vertical projection, so that the framing of `K` is the blackboard
framing of `D`. Then every closure `K'` of `β` with the blackboard framing, whatever its position
and its field, has self-linking number the writhe of `D`: the Gauss linking integral of `K'` and
of its copy pushed off by a small `ε > 0` along its field is `4π` times the writhe of `D`. -/
theorem linkingIntegral_pushoff_eq_writhe_of_isBlackboardClosure {n : ℕ} {β : BraidGroup n}
    {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {D : Diagram.PlaneDiagram 1}
    (hD : D.IsProjectionOf K.toLink) (hb : ∀ t, K.framing 0 t = !₂[0, 0, 1])
    (h : IsBlackboardClosure β K) (h' : IsBlackboardClosure β K') :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Knot.linkingIntegral (K'.toFun 0) (fun t => K'.toFun 0 t + ε • K'.framing 0 t) =
        4 * Real.pi * (D.writhe : ℝ) :=
  h.exists_pos_linkingIntegral_pushoff_eq_writhe hD
    (isBlackboard_of_framing_eq fun i t => by rw [Subsingleton.elim i 0, hb t]) h'

/-- Property: the writhe of a blackboard diagram of the closure is an invariant of the braid. If
two framed knots with the constant vertical field `(0, 0, 1)` are closures of one braid, then the
diagrams that are their vertical projections have the same writhe. -/
theorem writhe_eq_writhe_of_isBlackboardClosure {n : ℕ} {β : BraidGroup n}
    {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {D D' : Diagram.PlaneDiagram 1}
    (hD : D.IsProjectionOf K.toLink) (hb : ∀ t, K.framing 0 t = !₂[0, 0, 1])
    (h : IsBlackboardClosure β K) (hD' : D'.IsProjectionOf K'.toLink)
    (hb' : ∀ t, K'.framing 0 t = !₂[0, 0, 1]) (h' : IsBlackboardClosure β K') :
    D.writhe = D'.writhe :=
  h.writhe_eq hD (isBlackboard_of_framing_eq fun i t => by rw [Subsingleton.elim i 0, hb t])
    h' hD' (isBlackboard_of_framing_eq fun i t => by rw [Subsingleton.elim i 0, hb' t])

/-- Value. The closures of the trivial braid on one strand, with the blackboard framing, are
exactly the framed knots that are isotopic to the plane circle with the vertical field. -/
theorem isBlackboardClosure_one_iff_isotopic_circle
    {K L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : ∀ t, K.toFun 0 t = !₂[Real.cos t, Real.sin t, 0])
    (hb : ∀ t, K.framing 0 t = !₂[0, 0, 1]) (β : BraidGroup 1) (hβ : β = 1) :
    IsBlackboardClosure β L ↔ K.IsotopicB L := by
  have hKeq : K = upright Knot.unknot isBraided_unknot := by
    refine Knot.FramedLink.ext' (fun i t => ?_) fun i t => ?_
    · rw [Subsingleton.elim i 0, hK t]
      rfl
    · rw [Subsingleton.elim i 0, hb t, upright_framing]
      ext j
      fin_cases j <;> simp
  rw [hKeq, hβ]
  exact isBlackboardClosure_one_iff

/-- Value: the framing of the closure of the trivial braid on one strand is `0`. Let the framed
knot `K`, with the constant vertical field `(0, 0, 1)`, be a closure of the trivial braid on one
strand, and let the diagram `D` be its vertical projection, so that the framing of `K` is the
blackboard framing of `D`. Then the writhe of `D` is `0`. -/
theorem writhe_eq_zero_of_isBlackboardClosure_one
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {D : Diagram.PlaneDiagram 1}
    (hD : D.IsProjectionOf K.toLink) (hb : ∀ t, K.framing 0 t = !₂[0, 0, 1])
    (β : BraidGroup 1) (hβ : β = 1) (h : IsBlackboardClosure β K) : D.writhe = 0 := by
  subst hβ
  exact h.writhe_eq_zero hD
    (isBlackboard_of_framing_eq fun i t => by rw [Subsingleton.elim i 0, hb t])

/-- Value: the framing of the closure of the generator on two strands is `+1`. Let the framed
knot `K`, with the constant vertical field `(0, 0, 1)`, be a closure of the generator `σ 0` of
the braid group on two strands, and let the diagram `D` be its vertical projection, so that the
framing of `K` is the blackboard framing of `D`. Then the writhe of `D` is `1`: the generator
closes to a positive crossing. -/
theorem writhe_eq_one_of_isBlackboardClosure_σ
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {D : Diagram.PlaneDiagram 1}
    (hD : D.IsProjectionOf K.toLink) (hb : ∀ t, K.framing 0 t = !₂[0, 0, 1])
    (β : BraidGroup 2) (hβ : β = BraidGroup.σ 0) (h : IsBlackboardClosure β K) :
    D.writhe = 1 := by
  subst hβ
  exact h.writhe_eq_one hD
    (isBlackboard_of_framing_eq fun i t => by rw [Subsingleton.elim i 0, hb t])

/-- Value: the framing of the closure of the inverse of the generator on two strands is `-1`.
Let the framed knot `K`, with the constant vertical field `(0, 0, 1)`, be a closure of the
inverse of the generator `σ 0` of the braid group on two strands, and let the diagram `D` be its
vertical projection. Then the writhe of `D` is `-1`. -/
theorem writhe_eq_neg_one_of_isBlackboardClosure_σ_inv
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {D : Diagram.PlaneDiagram 1}
    (hD : D.IsProjectionOf K.toLink) (hb : ∀ t, K.framing 0 t = !₂[0, 0, 1])
    (β : BraidGroup 2) (hβ : β = (BraidGroup.σ 0)⁻¹) (h : IsBlackboardClosure β K) :
    D.writhe = -1 := by
  subst hβ
  exact h.writhe_eq_neg_one hD
    (isBlackboard_of_framing_eq fun i t => by rw [Subsingleton.elim i 0, hb t])

/-- Value: the framing of the closure of the cube of the generator on two strands is `+3`. The
braid `σ 0 ^ 3` on two strands has a closure with the blackboard framing that is a framed knot,
and for every such closure `K` the Gauss linking integral of `K` and of its copy pushed off by a
small `ε > 0` along its field is `12π`, that is, `4π` times `3`. -/
theorem linkingIntegral_pushoff_of_isBlackboardClosure_σ_cube (β : BraidGroup 2)
    (hβ : β = BraidGroup.σ 0 ^ 3) :
    (∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1, IsBlackboardClosure β K) ∧
      ∀ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1, IsBlackboardClosure β K →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          Knot.linkingIntegral (K.toFun 0) (fun t => K.toFun 0 t + ε • K.framing 0 t) =
            12 * Real.pi := by
  subst hβ
  refine ⟨?_, fun K h => ?_⟩
  · obtain ⟨m, L, h⟩ := exists_framedLink_isBlackboardClosure (BraidGroup.σ 0 ^ 3 : BraidGroup 2)
    have h1 := h.isClosure.card_eq
    have hf : ∀ k : Fin 2, ∃! c : Fin 1,
        (BraidGroup.toPerm 2 (BraidGroup.σ 0 ^ 3 : BraidGroup 2)).SameCycle
          ((fun _ => 0 : Fin 1 → Fin 2) c) k := by
      intro k
      refine ⟨0, ?_, fun c _ => Subsingleton.elim c 0⟩
      rw [map_pow, BraidGroup.toPerm_σ_eq_swap]
      fin_cases k
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact ⟨1, by decide⟩
    have h2 := ClosedBraid.card_quotient_sameCycle_eq hf
    have hm : m = 1 := by omega
    subst hm
    exact ⟨L, h⟩
  · obtain ⟨ε₀, hε₀, h0⟩ := h.exists_pos_linkingIntegral_pushoff_eq_exponentSum
    refine ⟨ε₀, hε₀, fun ε hε hle => ?_⟩
    have h3 := h0 ε hε hle
    rw [BraidGroup.toAdd_exponentSum_σ_pow] at h3
    rw [show (fun t => K.toFun 0 t + ε • K.framing 0 t) = K.pushoff 0 ε from rfl, h3]
    push_cast
    ring

end Properties

section NonExamples

/-- Non-example: the framing matters. The plane circle `t ↦ (cos t, sin t, 0)` with the field
`t ↦ (cos t cos t, cos t sin t, sin t)`, which turns once around the circle, is not a closure of
the trivial braid on one strand with the blackboard framing, although the circle itself is a
closure of that braid. -/
theorem not_isBlackboardClosure_one_circle_twisted
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : ∀ t, K.toFun 0 t = !₂[Real.cos t, Real.sin t, 0])
    (hv : ∀ t, K.framing 0 t = !₂[Real.cos t * Real.cos t, Real.cos t * Real.sin t, Real.sin t])
    (β : BraidGroup 1) (hβ : β = 1) :
    IsClosure β K.toLink ∧ ¬ IsBlackboardClosure β K := by
  have hKeq : K = Knot.twistedUnknot := by
    refine Knot.FramedLink.ext' (fun i t => ?_) fun i t => ?_
    · rw [Subsingleton.elim i 0, hK t]
      rfl
    · rw [Subsingleton.elim i 0, hv t]
      rfl
  rw [hKeq, hβ]
  exact ⟨ClosedBraid.isClosure_one_unknot, not_isBlackboardClosure_one_twistedUnknot⟩

/-- Non-example: the framing matters. The plane circle `t ↦ (cos t, sin t, 0)` with the constant
vertical field `(0, 0, 1)`, which is a closure of the trivial braid on one strand, is not a
closure of the generator `σ 0` of the braid group on two strands with the blackboard framing,
although the circle itself is a closure of that generator. -/
theorem not_isBlackboardClosure_σ_circle_vertical
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : ∀ t, K.toFun 0 t = !₂[Real.cos t, Real.sin t, 0])
    (hb : ∀ t, K.framing 0 t = !₂[0, 0, 1]) (β : BraidGroup 2) (hβ : β = BraidGroup.σ 0) :
    IsClosure β K.toLink ∧ ¬ IsBlackboardClosure β K := by
  have hKeq : K = upright Knot.unknot isBraided_unknot := by
    refine Knot.FramedLink.ext' (fun i t => ?_) fun i t => ?_
    · rw [Subsingleton.elim i 0, hK t]
      rfl
    · rw [Subsingleton.elim i 0, hb t, upright_framing]
      ext j
      fin_cases j <;> simp
  rw [hKeq, hβ]
  exact ⟨isClosure_σ_unknot true, not_isBlackboardClosure_σ_unknot true⟩

/-- Non-example: the sign of the crossing matters. A closure of the generator `σ 0` of the braid
group on two strands, with the blackboard framing, is not a closure of the inverse of the
generator, although its underlying knot is one. -/
theorem not_isBlackboardClosure_σ_inv_of_isBlackboardClosure_σ
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (β : BraidGroup 2)
    (hβ : β = BraidGroup.σ 0) (h : IsBlackboardClosure β K) :
    IsClosure β⁻¹ K.toLink ∧ ¬ IsBlackboardClosure β⁻¹ K := by
  subst hβ
  exact h.isClosure_inv_and_not_inv

/-- Non-example: stabilisation changes the framing. A closure of the generator `σ 0` of the braid
group on two strands, with the blackboard framing, is not a closure of the trivial braid on one
strand, although its underlying knot is one: the two braids differ by a stabilisation, which adds
a kink to the diagram. -/
theorem not_isBlackboardClosure_one_of_isBlackboardClosure_σ
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (β : BraidGroup 2)
    (hβ : β = BraidGroup.σ 0) (h : IsBlackboardClosure β K) (γ : BraidGroup 1) (hγ : γ = 1) :
    IsClosure γ K.toLink ∧ ¬ IsBlackboardClosure γ K := by
  subst hβ hγ
  have h' : IsBlackboardClosure
      (if true then BraidGroup.σ 0 else (BraidGroup.σ 0)⁻¹ : BraidGroup 2) K := h
  exact h'.isClosure_one_and_not_one

/-- Non-example. A framed knot is not a closure of the trivial braid on two strands, whose
closures have two components. -/
theorem not_isBlackboardClosure_one_of_knot (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (β : BraidGroup 2) (hβ : β = 1) : ¬ IsBlackboardClosure β K := by
  subst hβ
  intro h
  have h1 := h.isClosure.card_eq
  have hf : ∀ k : Fin 2, ∃! c : Fin 2,
      (BraidGroup.toPerm 2 (1 : BraidGroup 2)).SameCycle (id c) k := by
    intro k
    rw [map_one]
    exact ⟨k, Equiv.Perm.SameCycle.refl _ _, fun c hc => Equiv.Perm.sameCycle_one.1 hc⟩
  have h2 := ClosedBraid.card_quotient_sameCycle_eq hf
  omega

end NonExamples

end BlackboardClosureSanity

end Braid
