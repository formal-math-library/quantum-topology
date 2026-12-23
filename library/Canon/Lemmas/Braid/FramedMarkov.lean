/-
The writhe of a closed braid, and Markov's theorem for framed links.
-/
import Canon.Lemmas.Braid.BlackboardClosure
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Braid.ClosureDiagram.Components
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.PLMarkov.Assembly

/-!
# The writhe of a closed braid, and Markov's theorem for framed links

Seen from above, the closed braid of a word is a link diagram with one crossing for every letter,
positive for a letter and negative for its inverse, so its writhe is the exponent sum of the
word. The writhe of a diagram is an invariant of the link framed by the vertical field. Hence the
closure of a braid with the blackboard framing remembers the exponent sum of the braid, and with
Markov's theorem:

* `Braid.IsClosedBraid.writhe_eq_exponentSum`: a plane diagram that is the vertical projection of
  a closed braid of a word has the exponent sum of the word as its writhe.
* `Diagram.PlaneDiagram.IsProjectionOf.writhe_eq_of_isBlackboard`: the diagrams of two isotopic
  framed links with the vertical field have the same writhe.
* `Braid.IsBlackboardClosure.writhe_eq_exponentSum`: a diagram of a framed link with the vertical
  field that is a closure of a braid with the blackboard framing has the exponent sum of the braid
  as its writhe.
* `Braid.markovEquiv_and_exponentSum_eq_of_framed_isotopic`,
  `Braid.IsBlackboardClosure.markovEquiv_and_exponentSum_eq`: two braids that have the same framed
  link as closure with the blackboard framing are Markov equivalent and have the same exponent
  sum.
-/

open scoped Manifold

/-- **The writhe is an invariant of the link framed by the vertical field.**  If two plane
diagrams are the vertical projections of the links of two framed links whose field is the
vertical field, and the two framed links are isotopic as framed links, then the two diagrams have
the same writhe. -/
theorem Diagram.PlaneDiagram.IsProjectionOf.writhe_eq_of_isBlackboard {p : ℕ}
    {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p} {D D' : Diagram.PlaneDiagram p}
    (hD : D.IsProjectionOf K.toLink) (hb : K.IsBlackboard) (hD' : D'.IsProjectionOf K'.toLink)
    (hb' : K'.IsBlackboard) (h : K.IsotopicB K') : D.writhe = D'.writhe := by
  -- the vertical field is isotopic to the field of horizontal normals of the diagram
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
  exact Diagram.PlaneDiagram.IsProjectionOf.writhe_eq_of_framed_isotopic
    (K := Diagram.horizontalFramed K.toLink hD.deriv_horizontal)
    (K' := Diagram.horizontalFramed K'.toLink hD'.deriv_horizontal) hD
    (fun i t => ⟨Diagram.leftNormal_apply_two _, Diagram.inner_leftNormal_self _⟩) hD'
    (fun i t => ⟨Diagram.leftNormal_apply_two _, Diagram.inner_leftNormal_self _⟩)
    ((i1.symm.trans h).trans i2)

namespace Braid

variable {n : ℕ}

/-- **The writhe of a closed braid is the exponent sum.**  A plane diagram that is the vertical
projection of a closed braid of the word `w` has writhe the exponent sum of the braid of `w`:
every letter contributes a positive crossing and every inverse letter a negative one. -/
theorem IsClosedBraid.writhe_eq_exponentSum {w : List (Fin (n - 1) × Bool)} {p : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) p}
    (h : IsClosedBraid w L) {D : Diagram.PlaneDiagram p} (hD : D.IsProjectionOf L) :
    D.writhe =
      Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w))) := by
  obtain ⟨f, hf⟩ := h
  rw [← (hf.isMarking hD).writhe_eq, writhe_closureOrientation]

/-- **The writhe of a diagram of a closure with the blackboard framing is the exponent sum.**
Let the framed link `K`, with the vertical field, be a closure of the braid `β` with the
blackboard framing. Then a diagram that is the vertical projection of `K` has writhe the
exponent sum of `β`. -/
theorem IsBlackboardClosure.writhe_eq_exponentSum {β : BraidGroup n} {p : ℕ}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p} {D : Diagram.PlaneDiagram p}
    (h : IsBlackboardClosure β K) (hD : D.IsProjectionOf K.toLink) (hb : K.IsBlackboard) :
    D.writhe = Multiplicative.toAdd (BraidGroup.exponentSum n β) := by
  obtain ⟨w, K₀, rfl, hK₀, hb₀, hiso⟩ := h
  obtain ⟨f, hf⟩ := id hK₀
  rw [hD.writhe_eq_of_isBlackboard hb hf.isProjectionOf_planeDiagram hb₀ hiso.symm]
  exact hK₀.writhe_eq_exponentSum hf.isProjectionOf_planeDiagram

/-- **Markov's theorem for framed links, for words.**  If the closed braids of two words, with
the vertical field, are isotopic framed links, then the braids of the two words are Markov
equivalent and have the same exponent sum. -/
theorem markovEquiv_and_exponentSum_eq_of_framed_isotopic {m m' p : ℕ}
    {w : List (Fin (m - 1) × Bool)} {w' : List (Fin (m' - 1) × Bool)}
    {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p}
    (hK : IsClosedBraid w K.toLink) (hb : K.IsBlackboard)
    (hK' : IsClosedBraid w' K'.toLink) (hb' : K'.IsBlackboard) (h : K.IsotopicB K') :
    MarkovEquiv ⟨m, BraidGroup.mk m (FreeGroup.mk w)⟩ ⟨m', BraidGroup.mk m' (FreeGroup.mk w')⟩ ∧
      BraidGroup.exponentSum m (BraidGroup.mk m (FreeGroup.mk w)) =
        BraidGroup.exponentSum m' (BraidGroup.mk m' (FreeGroup.mk w')) := by
  rcases Nat.eq_zero_or_pos p with hp | hp
  · -- without components there are no strands, and both words are empty
    subst hp
    obtain ⟨f, hf, -⟩ := hK
    obtain ⟨f', hf', -⟩ := hK'
    have hm : m = 0 := Nat.eq_zero_of_not_pos fun h0 => (hf ⟨0, h0⟩).choose.elim0
    have hm' : m' = 0 := Nat.eq_zero_of_not_pos fun h0 => (hf' ⟨0, h0⟩).choose.elim0
    subst hm hm'
    have hw : ∀ u : List (Fin (0 - 1) × Bool), u = [] := fun u =>
      List.eq_nil_iff_forall_not_mem.2 fun x _ => x.1.elim0
    rw [hw w, hw w']
    exact ⟨MarkovEquiv.refl _, rfl⟩
  have hm : 1 ≤ m := by
    obtain ⟨f, -⟩ := hK
    exact (f ⟨0, hp⟩).pos
  have hm' : 1 ≤ m' := by
    obtain ⟨f, -⟩ := hK'
    exact (f ⟨0, hp⟩).pos
  refine ⟨markovEquiv_of_equivalent_closures hm hm' (ClosedBraid.isClosure_of_isClosedBraid hK)
    (ClosedBraid.isClosure_of_isClosedBraid hK') h.toLink.equivalent, ?_⟩
  obtain ⟨f, hf⟩ := id hK
  obtain ⟨f', hf'⟩ := id hK'
  have e := hf.isProjectionOf_planeDiagram.writhe_eq_of_isBlackboard hb
    hf'.isProjectionOf_planeDiagram hb' h
  rw [hK.writhe_eq_exponentSum hf.isProjectionOf_planeDiagram,
    hK'.writhe_eq_exponentSum hf'.isProjectionOf_planeDiagram] at e
  exact Multiplicative.toAdd.injective e

/-- **Markov's theorem for framed links.**  Two braids that have the same framed link as closure
with the blackboard framing are Markov equivalent and have the same exponent sum: the framing of
the closure records the exponent sum of the braid. -/
theorem IsBlackboardClosure.markovEquiv_and_exponentSum_eq {n' p : ℕ} {β : BraidGroup n}
    {β' : BraidGroup n'} {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p}
    (h : IsBlackboardClosure β L) (h' : IsBlackboardClosure β' L) :
    MarkovEquiv ⟨n, β⟩ ⟨n', β'⟩ ∧ BraidGroup.exponentSum n β = BraidGroup.exponentSum n' β' := by
  obtain ⟨w, K, rfl, hK, hb, hiso⟩ := h
  obtain ⟨w', K', rfl, hK', hb', hiso'⟩ := h'
  exact markovEquiv_and_exponentSum_eq_of_framed_isotopic hK hb hK' hb' (hiso.trans hiso'.symm)

end Braid
