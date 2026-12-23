/-
The framed closure of a braid word in the sphere as a closed braid with the vertical field.
-/
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Braid.ClosureSelfLinking
import Canon.Lemmas.Braid.ComponentWrithe
import Canon.Lemmas.CGP.ZeroFramedClosure
import Canon.Lemmas.Knot.FramedTwistLinking

/-!
# Framed closures and the vertical field

A framed link in `ℝ³` whose self-linking numbers make it, in the 3-sphere, the framed closure of
a braid word is isotopic, as a framed link, to the closed braid of the word with the vertical
field.  The self-linking number of a component of the closed braid with this field is the signed
number of its self-crossings, which is the diagonal entry of the linking matrix of the word, and
isotopic links with equal self-linking numbers are isotopic as framed links.

## Main results

* `Braid.IsFramedClosure.exists_isotopicB_upright`: a framed link with the framings of a framed
  closure is isotopic to the closed braid with the vertical field.
* `Braid.isFramedClosure_iff_isotopicB_upright`: this characterises the framed closures of the
  word.
-/

open scoped Manifold

namespace Braid

open ReshetikhinTuraev

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}

/-- **A framed closure is a closed braid with the vertical field.**  Let `K` be a framed link in
`ℝ³`, let `L` be a framed link in the 3-sphere with the link of `K` whose framings are the
self-linking numbers of the components of `K`, and let `L` be the framed closure of the word `w`.
Then `K` is isotopic, as a framed link, to the closed braid of `w` with the vertical field. -/
theorem IsFramedClosure.exists_isotopicB_upright
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → Component w} (h : IsFramedClosure w L e)
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m} (hL : L.toLink = K.toLink.toSphere)
    (hK : ∀ c, (K.component c).IsSelfLinkingNumber (L.framing c)) :
    ∃ (f : Fin m → Fin n) (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
      (h₀ : IsClosedBraidFrom w f L₀), (∀ c, e c = Component.mk w (f c)) ∧
        K.IsotopicB (upright L₀ (IsClosedBraid.isBraided ⟨f, h₀⟩)) := by
  obtain ⟨f, L₀, h₀, hiso, he, hfr⟩ := h
  refine ⟨f, L₀, h₀, he, Knot.FramedLink.isotopic_of_isotopic_toLink_of_linkingIntegral_eq
    (Knot.Link.isotopic_toSphere_iff.1 (hL ▸ hiso)) ?_⟩
  choose δ hδ e1 using fun c => (hK c).exists_linkingIntegral_pushoff_eq
  choose δ' hδ' e2 using fun c => h₀.exists_pos_linkingIntegral_pushoff_eq
    (K := upright L₀ (IsClosedBraid.isBraided ⟨f, h₀⟩)) (isBlackboard_upright L₀ _) c
  have hfin := Finite.exists_min fun c : Option (Fin m) => c.elim 1 fun c => min (δ c) (δ' c)
  obtain ⟨c₀, hc₀⟩ := hfin
  refine ⟨c₀.elim 1 fun c => min (δ c) (δ' c), ?_, fun ε hε hle c => ?_⟩
  · cases c₀ with
    | none => exact one_pos
    | some c => exact lt_min (hδ c) (hδ' c)
  · have h1 := hle.trans (hc₀ (some c))
    rw [e2 c ε hε (h1.trans (min_le_right _ _)), ← he c, ← hfr c]
    exact e1 c ε hε (h1.trans (min_le_left _ _))

/-- **Framed closures are the blackboard-framed closed braids.**  Let `K` be a framed link in
`ℝ³`, and let `L` be the framed link in the 3-sphere with the link of `K` whose framings are the
self-linking numbers of the components of `K`.  Then `Braid.IsFramedClosure w L e` holds exactly
when `K` is isotopic, as a framed link, to a closed braid of the word `w` with the vertical field,
the blackboard framing of its diagram, whose component `c` runs through the cycle `e c`. -/
theorem isFramedClosure_iff_isotopicB_upright
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → Component w}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m} (hL : L.toLink = K.toLink.toSphere)
    (hK : ∀ c, (K.component c).IsSelfLinkingNumber (L.framing c)) :
    IsFramedClosure w L e ↔
      ∃ (f : Fin m → Fin n) (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
        (h₀ : IsClosedBraidFrom w f L₀), (∀ c, e c = Component.mk w (f c)) ∧
          K.IsotopicB (upright L₀ (IsClosedBraid.isBraided ⟨f, h₀⟩)) := by
  refine ⟨fun h => h.exists_isotopicB_upright hL hK, ?_⟩
  rintro ⟨f, L₀, h₀, he, hiso⟩
  refine ⟨f, L₀, h₀, hL ▸ Knot.Link.isotopic_toSphere_iff.2 hiso.toLink, he, fun c => ?_⟩
  obtain ⟨δ, hδ, e1⟩ := (hK c).exists_linkingIntegral_pushoff_eq
  obtain ⟨δ', hδ', e2⟩ := h₀.exists_pos_linkingIntegral_pushoff_eq
    (K := upright L₀ (IsClosedBraid.isBraided ⟨f, h₀⟩)) (isBlackboard_upright L₀ _) c
  obtain ⟨δ'', hδ'', e3⟩ := hiso.exists_pos_forall_linkingIntegral_pushoff_eq
  have hε : 0 < min δ (min δ' δ'') := lt_min hδ (lt_min hδ' hδ'')
  have h1 := e1 _ hε (min_le_left _ _)
  have h2 := e2 _ hε ((min_le_right _ _).trans (min_le_left _ _))
  have h3 := e3 _ hε ((min_le_right _ _).trans (min_le_right _ _)) c
  have h4 : 4 * Real.pi * (L.framing c : ℝ) =
      4 * Real.pi * (linkingMatrix w (Component.mk w (f c)) (Component.mk w (f c)) : ℝ) :=
    h1.symm.trans (h3.trans h2)
  rw [he c]
  exact_mod_cast mul_left_cancel₀ (by positivity) h4

end Braid
