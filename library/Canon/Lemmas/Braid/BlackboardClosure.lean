/-
Properties of the closure of a braid as a framed link.
-/
import Canon.Braid.BlackboardClosure
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Braid.ClosureDiagram.Components
import Canon.Lemmas.Diagram.BlackboardWrithe
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Knot.FramedLinking

/-!
# The closure of a braid as a framed link

Properties of `Braid.IsBlackboardClosure`, the closure of a braid with the blackboard framing.

## Main results

* `Braid.IsBlackboardClosure.isClosure`: forgetting the framing leaves a closure of the braid.
* `Braid.IsBlackboardClosure.of_isotopic`, `Braid.IsBlackboardClosure.of_equivalent`: the relation
  only depends on the framed oriented link type.
* `Braid.isBlackboardClosure_upright`, `Braid.exists_framedLink_isBlackboardClosure`: the closed
  braid of a word with the vertical field; every braid has a closure with the blackboard framing.
* `Braid.IsClosedBraid.upright_equivalent_of_mk_eq`, `Braid.IsBlackboardClosure.equivalent`: the
  closure with the blackboard framing is well defined up to equivalence of framed links.
* `Braid.IsBlackboardClosure.conj`: conjugate braids have the same closures.
* `Braid.isBlackboardClosure_one_iff`: the closures of the trivial braid on one strand are the
  framed knots isotopic to the plane circle with the vertical field.
* `Braid.not_isBlackboardClosure_one_twistedUnknot`: the plane circle with a field that turns once
  around it is not one of them.
* `Braid.isBlackboardClosure_windingKnot`: the knot
  `t ↦ ((3 + cos t) cos 2t, (3 + cos t) sin 2t, ∓ sin t)` with the vertical field is a closure of
  the generator of the braid group on two strands, respectively of its inverse.
* `Braid.IsBlackboardClosure.exists_pos_linkingIntegral_pushoff`: the framing of a closure of that
  generator or of its inverse: the linking integral of the closure with its small push-offs is
  `4π`, respectively `-4π`.
* `Braid.not_isBlackboardClosure_σ_unknot`: the plane circle with the vertical field is not such a
  closure, although the plane circle is a closure of the generator as an oriented link.
* `Braid.IsBlackboardClosure.writhe_eq_one`, `Braid.IsBlackboardClosure.writhe_eq_neg_one`,
  `Braid.IsBlackboardClosure.writhe_eq_zero`: a diagram of a closure of the generator on two
  strands, of its inverse, or of the trivial braid on one strand, whose blackboard framing is the
  framing of the closure, has writhe `1`, `-1`, `0`.
* `Braid.IsBlackboardClosure.exists_pos_linkingIntegral_pushoff_eq_writhe`,
  `Braid.IsBlackboardClosure.writhe_eq`: the self-linking integral of every closure of a braid is
  `4π` times the writhe of a blackboard diagram of a closure, so this writhe is an invariant of
  the braid.
* `Braid.IsBlackboardClosure.isClosure_inv_and_not_inv`,
  `Braid.IsBlackboardClosure.isClosure_one_and_not_one`: a closure of the generator on two strands
  is not a closure of its inverse, nor of the trivial braid on one strand, although it is one as
  an oriented knot.
* `Braid.IsBlackboardClosure.exists_pos_linkingIntegral_pushoff_eq_exponentSum`,
  `Braid.IsBlackboardClosure.exponentSum_eq`: the self-linking integral of a framed knot that is
  a closure of a braid is `4π` times the exponent sum of the braid, so the framed knot determines
  the exponent sum of the braids that close to it.
-/

open scoped Manifold ContDiff

namespace Braid

open ClosedBraid

variable {n m : ℕ}

/-! ### Closed braids with the vertical field -/

/-- A braided link with its components renumbered is braided. -/
theorem IsBraided.reindex
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsBraided L) (σ : Equiv.Perm (Fin m)) : IsBraided (L.reindex σ) :=
  fun i t => h (σ i) t

/-- Renumbering the components of a braided link with the vertical field. -/
theorem upright_reindex
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (h : IsBraided L) (σ : Equiv.Perm (Fin m)) :
    (upright L h).reindex σ = upright (L.reindex σ) (h.reindex σ) :=
  Knot.FramedLink.ext' (fun _ _ => rfl) fun _ _ => rfl

/-- A framed link over a closed braid that carries the blackboard framing along the axis is the
closed braid with the vertical field. -/
theorem IsClosedBraid.eq_upright {w : List (Fin (n - 1) × Bool)}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m} (hK : IsClosedBraid w K.toLink)
    (hb : K.IsBlackboard) : K = upright K.toLink hK.isBraided :=
  hb.eq (isBlackboard_upright _ _) rfl

/-- **The closed braid of a word with the vertical field is unique** up to a renumbering of its
components and isotopy of framed links. -/
theorem IsClosedBraid.upright_equivalent {w : List (Fin (n - 1) × Bool)}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid w L) (h' : IsClosedBraid w L') :
    (upright L h.isBraided).Equivalent (upright L' h'.isBraided) := by
  have ⟨f, hf, hL⟩ := h
  have ⟨f', hf', hL'⟩ := h'
  obtain ⟨σ, s, hs⟩ := exists_perm_shift_of_strands (strandPerm w) (strandPos w)
    (strandPos_add_two_pi w) hf hf' L L' hL hL'
  have hφ : ∀ i : Fin m, ContDiff ℝ ∞ fun t : ℝ => t + s i := fun i =>
    contDiff_id.add contDiff_const
  have hpos : ∀ (i : Fin m) (t : ℝ), 0 < deriv (fun t : ℝ => t + s i) t := by
    intro i t
    have hd : HasDerivAt (fun t : ℝ => t + s i) 1 t := (hasDerivAt_id t).add_const (s i)
    rw [hd.deriv]
    exact one_pos
  have hper : ∀ (i : Fin m) (t : ℝ), t + 2 * Real.pi + s i = t + s i + 2 * Real.pi :=
    fun i t => by ring
  have hL'eq : (L.reindex σ).reparam (fun i t => t + s i) hφ hpos hper = L' :=
    Knot.Link.ext fun i t => (hs i t).symm
  subst hL'eq
  rw [Knot.FramedLink.equivalent_iff]
  refine ⟨σ, ?_⟩
  rw [upright_reindex]
  exact upright_isotopic_reparam (h.isBraided.reindex σ) _ hφ hpos hper

/-! ### The framed link type of the closed braids of a word -/

/-- The framed oriented link type of the closed braids of a word with the vertical field, as a
set: all framed links, with any number of components, that are equivalent as framed links to a
closed braid of the word `w` with the vertical field. -/
def uprightClass (w : List (Fin (n - 1) × Bool)) :
    Set (Σ m : ℕ, Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m) :=
  {p | ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) p.1)
    (hL : IsClosedBraid w L), (upright L hL.isBraided).Equivalent p.2}

/-- A closed braid of a word with the vertical field belongs to the framed link type of the
closed braids of the word. -/
theorem IsClosedBraid.mem_uprightClass {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid w L) :
    (⟨m, upright L h.isBraided⟩ : Σ m : ℕ, Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m) ∈
      uprightClass w :=
  ⟨L, h, Knot.FramedLink.Equivalent.refl _⟩

/-- If every closed braid of the word `v` is equivalent, with the vertical field, to a closed
braid of the word `v'`, the two words have the same framed link type of closed braids. -/
theorem uprightClass_eq_of_forall {v v' : List (Fin (n - 1) × Bool)}
    (H : ∀ (m : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (hL : IsClosedBraid v L), ∃ (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) m) (hL' : IsClosedBraid v' L'),
        (upright L hL.isBraided).Equivalent (upright L' hL'.isBraided)) :
    uprightClass v = uprightClass v' := by
  ext ⟨m, K⟩
  constructor
  · rintro ⟨L₀, h₀, e₀⟩
    obtain ⟨L₁, h₁, e₁⟩ := H _ L₀ h₀
    exact ⟨L₁, h₁, e₁.symm.trans e₀⟩
  · rintro ⟨L₀, h₀, e₀⟩
    obtain ⟨Lv, hLv⟩ := exists_isClosedBraid v
    obtain ⟨Lv', hLv', e⟩ := H _ Lv hLv
    have hm : m = numCycles (strandPerm v) := by
      have h1 : m = numCycles (strandPerm v') := h₀.eq_numCycles
      rw [h1]
      exact hLv'.eq_numCycles.symm
    subst hm
    exact ⟨Lv, hLv, e.trans ((hLv'.upright_equivalent h₀).trans e₀)⟩

/-- The framed link type of the closed braids of a word is unchanged when the first letter is
moved to the end. -/
theorem uprightClass_rotate (x : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    uprightClass (x :: w) = uprightClass (w ++ [x]) := by
  refine (uprightClass_eq_of_forall fun m L hL => ?_).symm
  obtain ⟨L', hL', hiso⟩ := hL.exists_upright_isotopic_rotate x w
  exact ⟨L', hL', hiso.symm.equivalent⟩

/-- The framed link type of the closed braids of a word is unchanged by a change of the end of
the word between two layered words with the same permutation. -/
theorem uprightClass_append (u : List (Fin (n - 1) × Bool))
    {x y : List (Fin (n - 1) × Bool)} {ρ : Fin n → ℤ} (hx : StrictLayered x ρ)
    (hy : StrictLayered y ρ) (hperm : strandPerm x = strandPerm y) :
    uprightClass (u ++ x) = uprightClass (u ++ y) := by
  refine uprightClass_eq_of_forall fun m L hL => ?_
  obtain ⟨L', hL', hiso⟩ := hL.exists_upright_isotopic_append hx hy hperm
  exact ⟨L', hL', hiso.equivalent⟩

/-- **The closed braid with the vertical field depends only on the braid**: two words that
represent the same braid have the same framed link type of closed braids. -/
theorem uprightClass_eq_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (hw : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    uprightClass w = uprightClass w' := by
  refine BraidGroup.wordInvariant uprightClass uprightClass_rotate
    (fun u i b => ?_) (fun u i j hij => ?_) (fun u i j hij => ?_) hw
  · have h := uprightClass_append u (strictLayered_cancel i b) (strictLayered_nil _)
      (strandPerm_cancel i b)
    rwa [List.append_nil] at h
  · exact uprightClass_append u (strictLayered_far hij) (strictLayered_far' hij)
      (strandPerm_far hij)
  · exact uprightClass_append u (strictLayered_braid hij) (strictLayered_braid' hij)
      (strandPerm_braid hij)

/-- **Closed braids of two words of one braid are equivalent as framed links.** If the words `w`
and `w'` represent the same braid, every closed braid of `w` is equivalent, as a framed link with
the vertical field, to every closed braid of `w'` with the same number of components. -/
theorem IsClosedBraid.upright_equivalent_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (hw : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w'))
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid w L) (h' : IsClosedBraid w' L') :
    (upright L h.isBraided).Equivalent (upright L' h'.isBraided) := by
  have hmem := h.mem_uprightClass
  rw [uprightClass_eq_of_mk_eq hw] at hmem
  obtain ⟨L₀, h₀, e₀⟩ := hmem
  exact e₀.symm.trans (h₀.upright_equivalent h')

/-! ### Closures with the blackboard framing -/

/-- The closed braid of a word, with the vertical field, is a closure with the blackboard
framing of the braid that the word represents. -/
theorem isBlackboardClosure_upright {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid w L) :
    IsBlackboardClosure (BraidGroup.mk n (FreeGroup.mk w)) (upright L h.isBraided) :=
  ⟨w, upright L h.isBraided, rfl, h, isBlackboard_upright L _, Knot.FramedLink.IsotopicB.refl _⟩

/-- **Every braid has a closure with the blackboard framing.** -/
theorem exists_framedLink_isBlackboardClosure (β : BraidGroup n) :
    ∃ (m : ℕ) (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m), IsBlackboardClosure β L := by
  obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n β
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = x := Quot.exists_rep x
  obtain ⟨L, hL⟩ := exists_isClosedBraid w
  exact ⟨_, _, isBlackboardClosure_upright hL⟩

namespace IsBlackboardClosure

variable {β : BraidGroup n} {L L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m}

/-- Forgetting the framing of a closure with the blackboard framing leaves a closure of the
braid. -/
theorem isClosure (h : IsBlackboardClosure β L) : IsClosure β L.toLink := by
  obtain ⟨w, K, hw, hK, -, hiso⟩ := h
  exact ⟨w, K.toLink, hw, hK, hiso.toLink⟩

/-- A framed link isotopic to a closure of a braid with the blackboard framing is such a
closure. -/
theorem of_isotopic (h : IsBlackboardClosure β L) (h' : L.IsotopicB L') :
    IsBlackboardClosure β L' := by
  obtain ⟨w, K, hw, hK, hb, hiso⟩ := h
  exact ⟨w, K, hw, hK, hb, hiso.trans h'⟩

/-- A closure of a braid with the blackboard framing, with its components renumbered, is such a
closure. -/
theorem reindex (h : IsBlackboardClosure β L) (σ : Equiv.Perm (Fin m)) :
    IsBlackboardClosure β (L.reindex σ) := by
  obtain ⟨w, K, hw, hK, hb, hiso⟩ := h
  exact ⟨w, K.reindex σ, hw, hK.reindex σ, fun i t => hb (σ i) t, hiso.reindex σ⟩

/-- A framed link equivalent, as a framed oriented link, to a closure of a braid with the
blackboard framing is such a closure. -/
theorem of_equivalent (h : IsBlackboardClosure β L) (h' : L.Equivalent L') :
    IsBlackboardClosure β L' := by
  obtain ⟨σ, hσ⟩ := Knot.FramedLink.equivalent_iff.1 h'
  exact (h.reindex σ).of_isotopic hσ

/-- **The closure with the blackboard framing is well defined**: any two closures of a braid
with the blackboard framing, with the same number of components, are equivalent as framed
oriented links. -/
theorem equivalent (h : IsBlackboardClosure β L) (h' : IsBlackboardClosure β L') :
    L.Equivalent L' := by
  obtain ⟨w, K, hw, hK, hb, hiso⟩ := h
  obtain ⟨w', K', hw', hK', hb', hiso'⟩ := h'
  have e := hK.upright_equivalent_of_mk_eq (hw.trans hw'.symm) hK'
  rw [← hK.eq_upright hb, ← hK'.eq_upright hb'] at e
  exact hiso.symm.equivalent.trans (e.trans hiso'.equivalent)

/-- **Conjugate braids have the same closures with the blackboard framing.** -/
theorem conj (h : IsBlackboardClosure β L) (γ : BraidGroup n) :
    IsBlackboardClosure (γ * β * γ⁻¹) L := by
  obtain ⟨w, K, rfl, hK, hb, hiso⟩ := h
  obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n γ
  obtain ⟨g, rfl⟩ : ∃ g, FreeGroup.mk g = x := Quot.exists_rep x
  have hword : BraidGroup.mk n (FreeGroup.mk (g ++ (w ++ FreeGroup.invRev g))) =
      BraidGroup.mk n (FreeGroup.mk g) * BraidGroup.mk n (FreeGroup.mk w) *
        (BraidGroup.mk n (FreeGroup.mk g))⁻¹ := by
    rw [← map_inv, ← map_mul, ← map_mul, FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk,
      List.append_assoc]
  have hback : BraidGroup.mk n (FreeGroup.mk ((w ++ FreeGroup.invRev g) ++ g)) =
      BraidGroup.mk n (FreeGroup.mk w) := by
    have h1 : (FreeGroup.mk ((w ++ FreeGroup.invRev g) ++ g) : FreeGroup (Fin (n - 1))) =
        FreeGroup.mk w * (FreeGroup.mk g)⁻¹ * FreeGroup.mk g := by
      rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk]
    rw [h1, inv_mul_cancel_right]
  have hclass : uprightClass (g ++ (w ++ FreeGroup.invRev g)) = uprightClass w :=
    (BraidGroup.wordInvariant_rotate uprightClass uprightClass_rotate g _).trans
      (uprightClass_eq_of_mk_eq hback)
  have hmem := hK.mem_uprightClass
  rw [← hclass] at hmem
  obtain ⟨L₁, h₁, e₁⟩ := hmem
  rw [← hK.eq_upright hb] at e₁
  rw [← hword]
  exact ((isBlackboardClosure_upright h₁).of_equivalent e₁).of_isotopic hiso

end IsBlackboardClosure

/-- A framed link is a closure with the blackboard framing of a conjugate of a braid if and only
if it is one of the braid. -/
theorem isBlackboardClosure_conj_iff {β : BraidGroup n} (γ : BraidGroup n)
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m} :
    IsBlackboardClosure (γ * β * γ⁻¹) L ↔ IsBlackboardClosure β L := by
  refine ⟨fun h => ?_, fun h => h.conj γ⟩
  have h' := h.conj γ⁻¹
  have e : γ⁻¹ * (γ * β * γ⁻¹) * γ⁻¹⁻¹ = β := by group
  rwa [e] at h'

/-! ### The trivial braid on one strand -/

/-- The plane circle is braided about the vertical axis. -/
theorem isBraided_unknot : IsBraided Knot.unknot := by
  intro i t
  have hd : deriv (Knot.unknot i) t =
      (!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3)) :=
    (Knot.hasDerivAt_unknotCurve t).deriv
  rw [hd]
  have h0 : Knot.unknot i t = Knot.unknotCurve t := rfl
  rw [h0]
  simp only [Knot.unknotCurve]
  have := Real.sin_sq_add_cos_sq t
  simp
  nlinarith

/-- The plane circle with the vertical field is a closure with the blackboard framing of the
trivial braid on one strand. -/
theorem isBlackboardClosure_one_unknot :
    IsBlackboardClosure (1 : BraidGroup 1) (upright Knot.unknot isBraided_unknot) :=
  ⟨[], upright Knot.unknot isBraided_unknot, map_one _, isClosedBraid_nil_unknot,
    isBlackboard_upright _ _, Knot.FramedLink.IsotopicB.refl _⟩

/-- **The closures of the trivial braid on one strand**, with the blackboard framing, are
exactly the framed knots isotopic to the plane circle with the vertical field. -/
theorem isBlackboardClosure_one_iff {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} :
    IsBlackboardClosure (1 : BraidGroup 1) L ↔
      (upright Knot.unknot isBraided_unknot).IsotopicB L := by
  refine ⟨fun h => ?_, fun h => isBlackboardClosure_one_unknot.of_isotopic h⟩
  have e := Knot.FramedLink.equivalent_iff_isotopic.1
    (isBlackboardClosure_one_unknot.equivalent h)
  exact e

/-- The plane circle with the radial field, which points away from the centre. -/
noncomputable def radialUnknot : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.FramedLink.withFraming Knot.unknot (fun _ => Knot.unknotCurve)
    (fun _ => Knot.contDiff_unknotCurve) (fun _ => Knot.periodic_unknotCurve) (by
      intro i t c h
      have hd : deriv (Knot.unknot i) t =
          (!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3)) :=
        (Knot.hasDerivAt_unknotCurve t).deriv
      rw [hd] at h
      have h0 : Real.cos t = c * -Real.sin t := congrFun (congrArg WithLp.ofLp h) 0
      have h1 : Real.sin t = c * Real.cos t := congrFun (congrArg WithLp.ofLp h) 1
      have e1 : Real.cos t ^ 2 = Real.cos t * (c * -Real.sin t) := by rw [← h0]; ring
      have e2 : Real.sin t ^ 2 = Real.sin t * (c * Real.cos t) := by rw [← h1]; ring
      have key : Real.sin t ^ 2 + Real.cos t ^ 2 = 0 := by rw [e1, e2]; ring
      rw [Real.sin_sq_add_cos_sq] at key
      exact one_ne_zero key)

/-- On the plane circle the vertical field and the radial field give isotopic framed knots. -/
theorem upright_unknot_isotopic_radialUnknot :
    (upright Knot.unknot isBraided_unknot).IsotopicB radialUnknot := by
  refine Knot.FramedLink.isotopic_of_framing_segment _ _ (fun _ _ => rfl) ?_
  intro u _ i t c h
  have hd : deriv ((upright Knot.unknot isBraided_unknot).toFun i) t =
      (!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3)) :=
    (Knot.hasDerivAt_unknotCurve t).deriv
  rw [hd] at h
  have hf : radialUnknot.framing i t = Knot.unknotCurve t := rfl
  rw [upright_framing, hf] at h
  have h0 : (1 - u) * 0 + u * Real.cos t = c * -Real.sin t := by
    simpa [Knot.unknotCurve] using congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (1 - u) * 0 + u * Real.sin t = c * Real.cos t := by
    simpa [Knot.unknotCurve] using congrFun (congrArg WithLp.ofLp h) 1
  have h2 : (1 - u) * 1 + u * 0 = c * 0 := by
    simpa [Knot.unknotCurve] using congrFun (congrArg WithLp.ofLp h) 2
  have hu : u = 1 := by linarith
  subst hu
  have h0' : Real.cos t = c * -Real.sin t := by linarith
  have h1' : Real.sin t = c * Real.cos t := by linarith
  have e1 : Real.cos t ^ 2 = Real.cos t * (c * -Real.sin t) := by rw [← h0']; ring
  have e2 : Real.sin t ^ 2 = Real.sin t * (c * Real.cos t) := by rw [← h1']; ring
  have key : Real.sin t ^ 2 + Real.cos t ^ 2 = 0 := by rw [e1, e2]; ring
  rw [Real.sin_sq_add_cos_sq] at key
  exact one_ne_zero key

/-- **A framing that is not the blackboard framing.** The plane circle with a field that turns
once around it (`Knot.twistedUnknot`) is not a closure with the blackboard framing of the trivial
braid on one strand, although the plane circle is a closure of that braid: the linking integral
of the circle with its push-off along the field tells the two framings apart. -/
theorem not_isBlackboardClosure_one_twistedUnknot :
    ¬ IsBlackboardClosure (1 : BraidGroup 1) Knot.twistedUnknot := by
  intro h
  have h1 := isBlackboardClosure_one_iff.1 h
  refine Knot.not_isotopic_twistedUnknot_of_flat radialUnknot (fun t => ?_) (fun t => ?_)
    (h1.symm.trans upright_unknot_isotopic_radialUnknot)
  · show Knot.unknotCurve t 2 = 0
    simp [Knot.unknotCurve]
  · show Knot.unknotCurve t 2 = 0
    simp [Knot.unknotCurve]

/-! ### The closure of a generator on two strands -/

/-- The curve `t ↦ ((3 + cos t) cos 2t, (3 + cos t) sin 2t, -e sin t)`: it winds twice around the
vertical axis while it turns once around the horizontal circle of radius `3`. -/
noncomputable def windingCurve (e t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(3 + Real.cos t) * Real.cos (2 * t), (3 + Real.cos t) * Real.sin (2 * t),
    -(e * Real.sin t)]

/-- The winding curve is smooth. -/
theorem contDiff_windingCurve (e : ℝ) : ContDiff ℝ ∞ (windingCurve e) := by
  have h2 : ContDiff ℝ ∞ fun t : ℝ => 2 * t := contDiff_const.mul contDiff_id
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_const.add Real.contDiff_cos).mul (Real.contDiff_cos.comp h2)
  · exact (contDiff_const.add Real.contDiff_cos).mul (Real.contDiff_sin.comp h2)
  · exact (contDiff_const.mul Real.contDiff_sin).neg

/-- The winding curve has period `2π`. -/
theorem periodic_windingCurve (e : ℝ) : Function.Periodic (windingCurve e) (2 * Real.pi) := by
  intro t
  have h2 : 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
  simp only [windingCurve, h2, Real.cos_add_two_pi, Real.sin_add_two_pi,
    Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]

/-- The velocity of the winding curve. -/
theorem hasDerivAt_windingCurve (e t : ℝ) : HasDerivAt (windingCurve e)
    (!₂[-Real.sin t * Real.cos (2 * t) - 2 * (3 + Real.cos t) * Real.sin (2 * t),
      -Real.sin t * Real.sin (2 * t) + 2 * (3 + Real.cos t) * Real.cos (2 * t),
      -(e * Real.cos t)] : EuclideanSpace ℝ (Fin 3)) t := by
  have hr : HasDerivAt (fun s : ℝ => 3 + Real.cos s) (-Real.sin t) t := by
    simpa using (Real.hasDerivAt_cos t).const_add 3
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · refine (hr.mul (Knot.hasDerivAt_cos_mul 2 t)).congr_deriv ?_
    show _ = -Real.sin t * Real.cos (2 * t) - 2 * (3 + Real.cos t) * Real.sin (2 * t)
    ring
  · refine (hr.mul (Knot.hasDerivAt_sin_mul 2 t)).congr_deriv ?_
    show _ = -Real.sin t * Real.sin (2 * t) + 2 * (3 + Real.cos t) * Real.cos (2 * t)
    ring
  · exact ((Real.hasDerivAt_sin t).const_mul e).neg

/-- The winding curve turns counterclockwise around the vertical axis. -/
theorem windingCurve_angular (e t : ℝ) :
    0 < windingCurve e t 0 * deriv (windingCurve e) t 1 -
      windingCurve e t 1 * deriv (windingCurve e) t 0 := by
  rw [(hasDerivAt_windingCurve e t).deriv]
  have hc := Real.cos_sq_add_sin_sq (2 * t)
  have h1 := Real.neg_one_le_cos t
  have key : (3 + Real.cos t) * Real.cos (2 * t) *
      (-Real.sin t * Real.sin (2 * t) + 2 * (3 + Real.cos t) * Real.cos (2 * t)) -
      (3 + Real.cos t) * Real.sin (2 * t) *
      (-Real.sin t * Real.cos (2 * t) - 2 * (3 + Real.cos t) * Real.sin (2 * t)) =
      2 * (3 + Real.cos t) ^ 2 := by
    linear_combination (2 * (3 + Real.cos t) ^ 2) * hc
  show 0 < (3 + Real.cos t) * Real.cos (2 * t) *
      (-Real.sin t * Real.sin (2 * t) + 2 * (3 + Real.cos t) * Real.cos (2 * t)) -
      (3 + Real.cos t) * Real.sin (2 * t) *
      (-Real.sin t * Real.cos (2 * t) - 2 * (3 + Real.cos t) * Real.sin (2 * t))
  rw [key]
  have : 0 < 3 + Real.cos t := by linarith
  positivity

/-- The velocity of the winding curve vanishes nowhere. -/
theorem deriv_windingCurve_ne_zero (e t : ℝ) : deriv (windingCurve e) t ≠ 0 := by
  intro h
  have h1 := windingCurve_angular e t
  rw [h] at h1
  simp at h1

/-- Two points of the winding curve with the same planar part have the same cosine, and then
either the same sine or opposite sines and vanishing cosines. -/
theorem windingCurve_planar {s t : ℝ}
    (h0 : (3 + Real.cos s) * Real.cos (2 * s) = (3 + Real.cos t) * Real.cos (2 * t))
    (h1 : (3 + Real.cos s) * Real.sin (2 * s) = (3 + Real.cos t) * Real.sin (2 * t)) :
    Real.cos s = Real.cos t ∧
      (Real.sin s = Real.sin t ∨ (Real.cos s = 0 ∧ Real.sin t = -Real.sin s)) := by
  have hs := Real.cos_sq_add_sin_sq (2 * s)
  have ht := Real.cos_sq_add_sin_sq (2 * t)
  have hsq : (3 + Real.cos s) ^ 2 = (3 + Real.cos t) ^ 2 := by
    have e1 : (3 + Real.cos s) ^ 2 = ((3 + Real.cos s) * Real.cos (2 * s)) ^ 2 +
        ((3 + Real.cos s) * Real.sin (2 * s)) ^ 2 := by
      linear_combination (-(3 + Real.cos s) ^ 2) * hs
    have e2 : (3 + Real.cos t) ^ 2 = ((3 + Real.cos t) * Real.cos (2 * t)) ^ 2 +
        ((3 + Real.cos t) * Real.sin (2 * t)) ^ 2 := by
      linear_combination (-(3 + Real.cos t) ^ 2) * ht
    rw [e1, e2, h0, h1]
  have hcs := Real.neg_one_le_cos s
  have hct := Real.neg_one_le_cos t
  have hc : Real.cos s = Real.cos t := by
    have h3 : (Real.cos s - Real.cos t) * (6 + Real.cos s + Real.cos t) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.1 h3 with h' | h'
    · linarith
    · linarith
  refine ⟨hc, ?_⟩
  have hpos : (0 : ℝ) < 3 + Real.cos t := by linarith
  have h1' : Real.sin (2 * s) = Real.sin (2 * t) := by
    rw [hc] at h1
    exact mul_left_cancel₀ hpos.ne' h1
  have e1 := Real.sin_sq_add_cos_sq s
  have e2 := Real.sin_sq_add_cos_sq t
  have hsq' : (Real.sin s - Real.sin t) * (Real.sin s + Real.sin t) = 0 := by
    rw [hc] at e1
    linear_combination e1 - e2
  rcases mul_eq_zero.1 hsq' with h' | h'
  · exact Or.inl (by linarith)
  · have hneg : Real.sin t = -Real.sin s := by linarith
    by_cases hs0 : Real.sin s = 0
    · left
      rw [hneg, hs0, neg_zero]
    · right
      rw [Real.sin_two_mul, Real.sin_two_mul, hneg, ← hc] at h1'
      have hcs0 : Real.sin s * Real.cos s = 0 := by linarith
      exact ⟨(mul_eq_zero.1 hcs0).resolve_left hs0, hneg⟩

/-- The winding curve is injective modulo its period. -/
theorem windingCurve_injective {e : ℝ} (he : e ≠ 0) {s t : ℝ}
    (h : windingCurve e s = windingCurve e t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : (3 + Real.cos s) * Real.cos (2 * s) = (3 + Real.cos t) * Real.cos (2 * t) :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (3 + Real.cos s) * Real.sin (2 * s) = (3 + Real.cos t) * Real.sin (2 * t) :=
    congrFun (congrArg WithLp.ofLp h) 1
  have h2 : -(e * Real.sin s) = -(e * Real.sin t) := congrFun (congrArg WithLp.ofLp h) 2
  have hsin : Real.sin s = Real.sin t := by
    have : e * Real.sin s = e * Real.sin t := by linarith
    exact mul_left_cancel₀ he this
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (windingCurve_planar h0 h1).1 hsin

/-- The sign of a letter: `1` for a generator and `-1` for the inverse of a generator. -/
noncomputable def letterSign (b : Bool) : ℝ := bif b then 1 else -1

/-- The sign of a letter is not zero. -/
theorem letterSign_ne_zero (b : Bool) : letterSign b ≠ 0 := by
  cases b <;> simp [letterSign]

/-- The winding knot of a letter: the knot
`t ↦ ((3 + cos t) cos 2t, (3 + cos t) sin 2t, ∓ sin t)`, with the sign `-` for a generator and
`+` for the inverse of a generator. -/
noncomputable def windingKnot (b : Bool) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => windingCurve (letterSign b))
    (fun _ => contDiff_windingCurve _) (fun _ => periodic_windingCurve _)
    (fun _ => deriv_windingCurve_ne_zero _)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, windingCurve_injective (letterSign_ne_zero b) h⟩)

/-- The points of the winding knot. -/
theorem windingKnot_apply (b : Bool) (i : Fin 1) (t : ℝ) :
    windingKnot b i t = windingCurve (letterSign b) t := rfl

/-- The winding knot is braided about the vertical axis. -/
theorem isBraided_windingKnot (b : Bool) : IsBraided (windingKnot b) :=
  fun _ t => windingCurve_angular (letterSign b) t

/-- **Straight-line isotopy of strands, with the vertical field.** In the situation of
`Braid.ClosedBraid.isotopic_of_strand_segment` the two links are isotopic as framed links with
the vertical field. -/
theorem ClosedBraid.upright_isotopic_of_strand_segment (ρ : Equiv.Perm (Fin n))
    (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k) (P P' : Fin n → ℝ → ℝ × ℝ)
    (hP : ∀ k, ContDiff ℝ ∞ (P k)) (hP' : ∀ k, ContDiff ℝ ∞ (P' k))
    (hρ : ∀ k θ, P k (θ + 2 * Real.pi) = P (ρ k) θ)
    (hρ' : ∀ k θ, P' k (θ + 2 * Real.pi) = P' (ρ k) θ)
    (hpos : ∀ k θ, 0 < (P k θ).1) (hpos' : ∀ k θ, 0 < (P' k θ).1)
    (hne : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ (θ : ℝ) (k l : Fin n), k ≠ l →
      (1 - a) • P k θ + a • P' k θ ≠ (1 - a) • P l θ + a • P' l θ)
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (h : IsBraided L) (h' : IsBraided L')
    (hL : ∀ c t, L c t = cyl (P (f c) (Function.minimalPeriod ρ (f c) * t))
      (Function.minimalPeriod ρ (f c) * t))
    (hL' : ∀ c t, L' c t = cyl (P' (f c) (Function.minimalPeriod ρ (f c) * t))
      (Function.minimalPeriod ρ (f c) * t)) :
    (upright L h).IsotopicB (upright L' h') := by
  refine upright_isotopic_of_strandFamily ρ f hf (fun a k θ => (1 - a) • P k θ + a • P' k θ)
    ?_ ?_ ?_ ?_ L L' h h' ?_ ?_
  · intro k
    exact ((contDiff_const.sub contDiff_fst).smul ((hP k).comp contDiff_snd)).add
      (contDiff_fst.smul ((hP' k).comp contDiff_snd))
  · intro a _ k θ
    simp only [hρ, hρ']
  · intro a ha θ k l h
    by_contra hkl
    exact hne a ha θ k l hkl h
  · intro a ha k θ
    have h1 := hpos k θ
    have h2 := hpos' k θ
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rcases eq_or_lt_of_le ha.1 with h0 | h0
    · rw [← h0]; simpa using h1
    · have := mul_pos h0 h2
      have := mul_nonneg (sub_nonneg.2 ha.2) h1.le
      linarith
  · intro c t
    simpa using hL c t
  · intro c t
    simpa using hL' c t

/-- On two strands, the place of the strand from the outer slot during the half turn of a
letter. -/
theorem ClosedBraid.pagePos_halfTurn_letter_zero (b : Bool) (s : ℝ) :
    pagePos 2 (halfTurn ((0, b) : Fin (2 - 1) × Bool) (0 : Fin 2) s) =
      (3 / 2 + 1 / 2 * Real.cos (Real.pi * Real.smoothTransition s),
        -(letterSign b * (1 / 2 * Real.sin (Real.pi * Real.smoothTransition s)))) := by
  cases b
  · rw [pagePos_halfTurn_zero]
    simp [letterSign]
  · rw [halfTurn_left _ (by rfl)]
    simp only [turnAngle, cond_true, pagePos, letterSign]
    have harg : -((Real.pi : ℂ) * (Real.smoothTransition s : ℂ) * Complex.I) =
        ((-(Real.pi * Real.smoothTransition s) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have hre : (Complex.exp (-((Real.pi : ℂ) * (Real.smoothTransition s : ℂ) * Complex.I))).re =
        Real.cos (Real.pi * Real.smoothTransition s) := by
      rw [harg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have him : (Complex.exp (-((Real.pi : ℂ) * (Real.smoothTransition s : ℂ) * Complex.I))).im =
        -Real.sin (Real.pi * Real.smoothTransition s) := by
      rw [harg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    refine Prod.ext ?_ ?_
    · simp [hre]
      ring
    · simp [him]

/-- On two strands, the place of the strand from the inner slot during the half turn of a
letter. -/
theorem ClosedBraid.pagePos_halfTurn_letter_one (b : Bool) (s : ℝ) :
    pagePos 2 (halfTurn ((0, b) : Fin (2 - 1) × Bool) (1 : Fin 2) s) =
      (3 / 2 - 1 / 2 * Real.cos (Real.pi * Real.smoothTransition s),
        letterSign b * (1 / 2 * Real.sin (Real.pi * Real.smoothTransition s))) := by
  cases b
  · rw [pagePos_halfTurn_one]
    simp [letterSign]
  · rw [halfTurn_right _ (by rfl)]
    simp only [turnAngle, cond_true, pagePos, letterSign]
    have harg : -((Real.pi : ℂ) * (Real.smoothTransition s : ℂ) * Complex.I) =
        ((-(Real.pi * Real.smoothTransition s) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have hre : (Complex.exp (-((Real.pi : ℂ) * (Real.smoothTransition s : ℂ) * Complex.I))).re =
        Real.cos (Real.pi * Real.smoothTransition s) := by
      rw [harg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have him : (Complex.exp (-((Real.pi : ℂ) * (Real.smoothTransition s : ℂ) * Complex.I))).im =
        -Real.sin (Real.pi * Real.smoothTransition s) := by
      rw [harg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    refine Prod.ext ?_ ?_
    · simp [hre]
      ring
    · simp [him]

/-- **The closed braid of one letter on two strands and the winding knot.** A closed braid of
the one-letter word `(0, b)` on two strands is isotopic, as a framed link with the vertical
field, to the winding knot of the letter. -/
theorem exists_isClosedBraid_upright_isotopic_windingKnot (b : Bool) :
    ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (hL : IsClosedBraid ([(0, b)] : List (Fin (2 - 1) × Bool)) L),
      (upright L hL.isBraided).IsotopicB (upright (windingKnot b) (isBraided_windingKnot b)) := by
  have hρ0 : strandPerm ([(0, b)] : List (Fin (2 - 1) × Bool)) 0 = 1 := by
    cases b <;> decide
  have hρ1 : strandPerm ([(0, b)] : List (Fin (2 - 1) × Bool)) 1 = 0 := by
    cases b <;> decide
  have hf : ∀ k : Fin 2, ∃! c : Fin 1,
      (strandPerm ([(0, b)] : List (Fin (2 - 1) × Bool))).SameCycle ((fun _ => 0) c) k := by
    intro k
    refine ⟨0, ?_, fun c _ => Subsingleton.elim _ _⟩
    revert k
    cases b <;> decide
  have hd : Function.minimalPeriod
      (strandPerm ([(0, b)] : List (Fin (2 - 1) × Bool))) 0 = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply Function.minimalPeriod_eq_prime
    · rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ, Function.iterate_one,
        Function.comp_apply, hρ0, hρ1]
    · rw [Function.IsFixedPt, hρ0]
      decide
  -- the two strands of the winding knot
  have hQ : ∀ k : Fin 2, ContDiff ℝ ∞ (fun θ : ℝ => if k = 0 then
      ((3 : ℝ) + Real.cos (θ / 2), -(letterSign b * Real.sin (θ / 2))) else
      ((3 : ℝ) - Real.cos (θ / 2), letterSign b * Real.sin (θ / 2))) := by
    intro k
    have h3 : ContDiff ℝ ∞ fun θ : ℝ => θ / 2 := contDiff_id.div_const _
    split_ifs
    · exact (contDiff_const.add (Real.contDiff_cos.comp h3)).prodMk
        (contDiff_const.mul (Real.contDiff_sin.comp h3)).neg
    · exact (contDiff_const.sub (Real.contDiff_cos.comp h3)).prodMk
        (contDiff_const.mul (Real.contDiff_sin.comp h3))
  have hQρ : ∀ (k : Fin 2) (θ : ℝ), (fun (k : Fin 2) (θ : ℝ) => if k = 0 then
      ((3 : ℝ) + Real.cos (θ / 2), -(letterSign b * Real.sin (θ / 2))) else
      ((3 : ℝ) - Real.cos (θ / 2), letterSign b * Real.sin (θ / 2))) k (θ + 2 * Real.pi) =
      (fun (k : Fin 2) (θ : ℝ) => if k = 0 then
      ((3 : ℝ) + Real.cos (θ / 2), -(letterSign b * Real.sin (θ / 2))) else
      ((3 : ℝ) - Real.cos (θ / 2), letterSign b * Real.sin (θ / 2)))
      (strandPerm ([(0, b)] : List (Fin (2 - 1) × Bool)) k) θ := by
    intro k θ
    have h3 : (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi := by ring
    have hc : Real.cos ((θ + 2 * Real.pi) / 2) = -Real.cos (θ / 2) := by
      rw [h3, Real.cos_add_pi]
    have hs : Real.sin ((θ + 2 * Real.pi) / 2) = -Real.sin (θ / 2) := by
      rw [h3, Real.sin_add_pi]
    revert k
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [hρ0]
      simp [hc, hs]
      ring
    · rw [hρ1]
      simp [hc, hs]
  have hQpos : ∀ (k : Fin 2) (θ : ℝ), 0 < ((fun (k : Fin 2) (θ : ℝ) => if k = 0 then
      ((3 : ℝ) + Real.cos (θ / 2), -(letterSign b * Real.sin (θ / 2))) else
      ((3 : ℝ) - Real.cos (θ / 2), letterSign b * Real.sin (θ / 2))) k θ).1 := by
    intro k θ
    have h1 := Real.neg_one_le_cos (θ / 2)
    have h2 := Real.cos_le_one (θ / 2)
    simp only
    split_ifs <;> simp <;> linarith
  refine ⟨closedBraid _ (fun _ => 0) hf, isClosedBraid_closedBraid _ _ hf, ?_⟩
  refine upright_isotopic_of_strand_segment _ (fun _ => 0) hf (strandPos _) _
    (contDiff_strandPos _) hQ (strandPos_add_two_pi _) hQρ
    (fun k θ => lt_of_lt_of_le one_pos (one_le_strandPos_fst _ k θ)) hQpos
    (segment_ne_of_first_turn _ _ _ (strandPos_add_two_pi _) hQρ ?_) _ _ _ _ (fun c t => rfl) ?_
  · -- distinct strands do not meet on the way
    intro a ha θ hθ k l hkl heq
    have hpi := Real.pi_pos
    have hu0 : 0 ≤ θ / (2 * Real.pi) := div_nonneg hθ.1 (by positivity)
    have hu1 : θ / (2 * Real.pi) ≤ 1 := ((div_lt_one (by positivity)).2 hθ.2).le
    have hθ2 : θ / 2 = Real.pi * (θ / (2 * Real.pi)) := by field_simp
    have hlen : ((([(0, b)] : List (Fin (2 - 1) × Bool)).length : ℕ) : ℝ) = 1 := by norm_num
    have hp0 : strandPos ([(0, b)] : List (Fin (2 - 1) × Bool)) 0 θ =
        (3 / 2 + 1 / 2 * Real.cos (Real.pi * Real.smoothTransition (θ / (2 * Real.pi))),
          -(letterSign b *
            (1 / 2 * Real.sin (Real.pi * Real.smoothTransition (θ / (2 * Real.pi)))))) := by
      rw [strandPos_of_mem_Ico _ _ hθ.1 hθ.2, hlen, one_mul, strand_cons_of_le _ _ _ hu1,
        pagePos_halfTurn_letter_zero]
    have hp1 : strandPos ([(0, b)] : List (Fin (2 - 1) × Bool)) 1 θ =
        (3 / 2 - 1 / 2 * Real.cos (Real.pi * Real.smoothTransition (θ / (2 * Real.pi))),
          letterSign b *
            (1 / 2 * Real.sin (Real.pi * Real.smoothTransition (θ / (2 * Real.pi))))) := by
      rw [strandPos_of_mem_Ico _ _ hθ.1 hθ.2, hlen, one_mul, strand_cons_of_le _ _ _ hu1,
        pagePos_halfTurn_letter_one]
    have key : ∀ h : (1 - a) • strandPos ([(0, b)] : List (Fin (2 - 1) × Bool)) 0 θ +
        a • ((3 : ℝ) + Real.cos (θ / 2), -(letterSign b * Real.sin (θ / 2))) =
        (1 - a) • strandPos ([(0, b)] : List (Fin (2 - 1) × Bool)) 1 θ +
        a • ((3 : ℝ) - Real.cos (θ / 2), letterSign b * Real.sin (θ / 2)), False := by
      intro h
      rw [hp0, hp1, hθ2] at h
      have e1 := congrArg Prod.fst h
      have e2 := congrArg Prod.snd h
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at e1 e2
      refine segment_unit_ne_zero ha.2 ha.1 (abs_smoothTransition_sub_lt hu0 hu1) ?_
        (mul_left_cancel₀ (letterSign_ne_zero b) ?_)
      · linear_combination e1
      · linear_combination (-1 : ℝ) * e2
    fin_cases k <;> fin_cases l
    · exact hkl rfl
    · exact key (by simpa using heq)
    · exact key (by simpa using heq.symm)
    · exact hkl rfl
  · -- the winding knot is the link of its two strands
    intro c t
    rw [hd, Subsingleton.elim c 0, windingKnot_apply]
    simp [windingCurve, cyl]


/-! ### The diagram of the winding knot and its writhe -/

/-- The planar part of a point of the winding knot. -/
theorem vertProj_windingKnot (b : Bool) (i : Fin 1) (t : ℝ) :
    Diagram.vertProj (windingKnot b i t) =
      !₂[(3 + Real.cos t) * Real.cos (2 * t), (3 + Real.cos t) * Real.sin (2 * t)] := by
  simp [Diagram.vertProj, windingKnot_apply, windingCurve]

/-- The planar part of the velocity of the winding knot. -/
theorem vertProj_deriv_windingKnot (b : Bool) (i : Fin 1) (t : ℝ) :
    Diagram.vertProj (deriv (windingKnot b i) t) =
      !₂[-Real.sin t * Real.cos (2 * t) - 2 * (3 + Real.cos t) * Real.sin (2 * t),
        -Real.sin t * Real.sin (2 * t) + 2 * (3 + Real.cos t) * Real.cos (2 * t)] := by
  have hc : deriv (windingKnot b i) t = _ := (hasDerivAt_windingCurve (letterSign b) t).deriv
  rw [hc]
  simp [Diagram.vertProj]

/-- Where the cosine of the parameter vanishes, the planar part of the velocity of the winding
knot is `(sin t, -6)`. -/
theorem vertProj_deriv_windingKnot_of_cos_eq_zero (b : Bool) (i : Fin 1) {t : ℝ}
    (ht : Real.cos t = 0) :
    Diagram.vertProj (deriv (windingKnot b i) t) = !₂[Real.sin t, -6] := by
  rw [vertProj_deriv_windingKnot, Real.cos_two_mul, Real.sin_two_mul, ht]
  ext k
  fin_cases k
  · simp
  · simp
    norm_num

/-- Two distinct points of the circle with the same image in the planar picture of the winding
knot: both are zeros of the cosine, with opposite sines. -/
theorem windingKnot_double_point {b : Bool} {i j : Fin 1} {s t : ℝ}
    (h : Diagram.vertProj (windingKnot b i s) = Diagram.vertProj (windingKnot b j t))
    (hne : ¬ Diagram.SameParam i j s t) :
    Real.cos s = 0 ∧ Real.cos t = 0 ∧ Real.sin t = -Real.sin s := by
  rw [vertProj_windingKnot, vertProj_windingKnot] at h
  have h0 : (3 + Real.cos s) * Real.cos (2 * s) = (3 + Real.cos t) * Real.cos (2 * t) :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (3 + Real.cos s) * Real.sin (2 * s) = (3 + Real.cos t) * Real.sin (2 * t) :=
    congrFun (congrArg WithLp.ofLp h) 1
  obtain ⟨hc, hs | ⟨hc0, hneg⟩⟩ := windingCurve_planar h0 h1
  · exact absurd ⟨Subsingleton.elim i j, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs⟩ hne
  · exact ⟨hc0, hc ▸ hc0, hneg⟩

/-- The planar picture of the winding knot is an immersed curve. -/
theorem vertProj_deriv_windingKnot_ne_zero (b : Bool) (i : Fin 1) (t : ℝ) :
    Diagram.vertProj (deriv (windingKnot b i) t) ≠ 0 := by
  rw [vertProj_deriv_windingKnot]
  intro h
  have h0 : -Real.sin t * Real.cos (2 * t) - 2 * (3 + Real.cos t) * Real.sin (2 * t) = 0 :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h1 : -Real.sin t * Real.sin (2 * t) + 2 * (3 + Real.cos t) * Real.cos (2 * t) = 0 :=
    congrFun (congrArg WithLp.ofLp h) 1
  have hc := Real.cos_sq_add_sin_sq (2 * t)
  have hcos := Real.neg_one_le_cos t
  have key : Real.sin t ^ 2 + 4 * (3 + Real.cos t) ^ 2 =
      (-Real.sin t * Real.cos (2 * t) - 2 * (3 + Real.cos t) * Real.sin (2 * t)) ^ 2 +
      (-Real.sin t * Real.sin (2 * t) + 2 * (3 + Real.cos t) * Real.cos (2 * t)) ^ 2 := by
    linear_combination (-(Real.sin t ^ 2 + 4 * (3 + Real.cos t) ^ 2)) * hc
  rw [h0, h1] at key
  nlinarith [sq_nonneg (Real.sin t)]

/-- The double point of the planar picture of the winding knot is transversal. -/
theorem windingKnot_transversal (b : Bool) (i j : Fin 1) (s t : ℝ)
    (h : Diagram.vertProj (windingKnot b i s) = Diagram.vertProj (windingKnot b j t))
    (hne : ¬ Diagram.SameParam i j s t) :
    LinearIndependent ℝ ![Diagram.vertProj (deriv (windingKnot b i) s),
      Diagram.vertProj (deriv (windingKnot b j) t)] := by
  obtain ⟨hs, ht, hst⟩ := windingKnot_double_point h hne
  rw [vertProj_deriv_windingKnot_of_cos_eq_zero b i hs,
    vertProj_deriv_windingKnot_of_cos_eq_zero b j ht, LinearIndependent.pair_iff]
  intro x y hxy
  have h0 : x * Real.sin s + y * Real.sin t = 0 := by
    simpa using congrFun (congrArg WithLp.ofLp hxy) 0
  have h1 : x * (-6) + y * (-6) = 0 := by
    simpa using congrFun (congrArg WithLp.ofLp hxy) 1
  rw [hst] at h0
  have hs1 : Real.sin s ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq s]
  have hs0 : Real.sin s ≠ 0 := by
    intro h'
    rw [h'] at hs1
    norm_num at hs1
  have hxy' : (x - y) * Real.sin s = 0 := by linarith
  have hx : x - y = 0 := (mul_eq_zero.1 hxy').resolve_right hs0
  constructor <;> linarith

/-- The planar picture of the winding knot has no triple point. -/
theorem windingKnot_no_triple (b : Bool) (i j k : Fin 1) (s t u : ℝ)
    (h : Diagram.vertProj (windingKnot b i s) = Diagram.vertProj (windingKnot b j t))
    (h' : Diagram.vertProj (windingKnot b j t) = Diagram.vertProj (windingKnot b k u)) :
    Diagram.SameParam i j s t ∨ Diagram.SameParam j k t u ∨ Diagram.SameParam i k s u := by
  by_contra hcon
  have h1 : ¬ Diagram.SameParam i j s t := fun hc => hcon (Or.inl hc)
  have h2 : ¬ Diagram.SameParam j k t u := fun hc => hcon (Or.inr (Or.inl hc))
  have h3 : ¬ Diagram.SameParam i k s u := fun hc => hcon (Or.inr (Or.inr hc))
  obtain ⟨hs, ht, hst⟩ := windingKnot_double_point h h1
  obtain ⟨_, hu, htu⟩ := windingKnot_double_point h' h2
  exact h3 ⟨Subsingleton.elim i k,
    Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (hs.trans hu.symm) (by rw [htu, hst, neg_neg])⟩

/-- The diagram of the winding knot: a closed plane curve that turns twice around the origin and
crosses itself once. -/
noncomputable def windingDiagram (b : Bool) : Diagram.PlaneDiagram 1 :=
  Diagram.PlaneDiagram.ofLink (windingKnot b) (vertProj_deriv_windingKnot_ne_zero b)
    (windingKnot_transversal b) (windingKnot_no_triple b)

/-- The diagram of the winding knot is its vertical projection. -/
theorem windingDiagram_isProjectionOf (b : Bool) :
    (windingDiagram b).IsProjectionOf (windingKnot b) :=
  Diagram.PlaneDiagram.isProjectionOf_ofLink _ _ _ _

/-- The only crossing of the diagram of the winding knot is the point `(-3, 0)`. -/
theorem crossings_windingDiagram (b : Bool) : (windingDiagram b).crossings = {!₂[-3, 0]} := by
  ext p
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    have h1' : Diagram.vertProj (windingKnot b i s) = p := h1
    have h2' : Diagram.vertProj (windingKnot b j t) = p := h2
    obtain ⟨hs, _, _⟩ := windingKnot_double_point (h1'.trans h2'.symm) hne
    rw [← h1', vertProj_windingKnot, Real.cos_two_mul, Real.sin_two_mul, hs]
    ext k
    fin_cases k
    · simp
    · simp
  · rintro rfl
    refine ⟨0, 0, Real.pi / 2, -(Real.pi / 2), ?_, ?_, ?_⟩
    · show Diagram.vertProj (windingKnot b 0 (Real.pi / 2)) = _
      rw [vertProj_windingKnot]
      have : 2 * (Real.pi / 2) = Real.pi := by ring
      rw [this, Real.cos_pi_div_two, Real.sin_pi, Real.cos_pi]
      ext k
      fin_cases k <;> simp
    · show Diagram.vertProj (windingKnot b 0 (-(Real.pi / 2))) = _
      rw [vertProj_windingKnot]
      have : 2 * (-(Real.pi / 2)) = -Real.pi := by ring
      rw [this, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi, Real.cos_neg,
        Real.cos_pi]
      ext k
      fin_cases k <;> simp
    · rintro ⟨_, k, hk⟩
      have hpi : Real.pi = k * (2 * Real.pi) := by linarith
      have h1 : (1 : ℝ) = 2 * k := by
        have := Real.pi_pos
        have h' : Real.pi * 1 = Real.pi * (2 * k) := by linarith
        exact mul_left_cancel₀ this.ne' h'
      have h2 : (1 : ℤ) = 2 * k := by exact_mod_cast h1
      omega

/-- **The writhe of the diagram of the winding knot** is the sign of the letter: the crossing is
positive for a generator and negative for the inverse of a generator. -/
theorem writhe_windingDiagram (b : Bool) :
    ((windingDiagram b).writhe : ℝ) = letterSign b := by
  have hpi := Real.pi_pos
  -- the two branches through the crossing: `s` above `t`
  obtain ⟨s, t, hs, ht, hss, hst⟩ : ∃ s t : ℝ, Real.cos s = 0 ∧ Real.cos t = 0 ∧
      Real.sin s = -letterSign b ∧ Real.sin t = letterSign b := by
    cases b
    · exact ⟨Real.pi / 2, -(Real.pi / 2), Real.cos_pi_div_two,
        by rw [Real.cos_neg, Real.cos_pi_div_two], by simp [letterSign],
        by rw [Real.sin_neg, Real.sin_pi_div_two]; simp [letterSign]⟩
    · exact ⟨-(Real.pi / 2), Real.pi / 2, by rw [Real.cos_neg, Real.cos_pi_div_two],
        Real.cos_pi_div_two, by rw [Real.sin_neg, Real.sin_pi_div_two]; simp [letterSign],
        by simp [letterSign]⟩
  have he : letterSign b = 1 ∨ letterSign b = -1 := by cases b <;> simp [letterSign]
  have hpt : ∀ {x : ℝ}, Real.cos x = 0 → (windingDiagram b) 0 x = !₂[-3, 0] := by
    intro x hx
    show Diagram.vertProj (windingKnot b 0 x) = _
    rw [vertProj_windingKnot, Real.cos_two_mul, Real.sin_two_mul, hx]
    ext k
    fin_cases k
    · simp
    · simp
  have hst' : (windingDiagram b) 0 s = (windingDiagram b) 0 t := (hpt hs).trans (hpt ht).symm
  have hne : ¬ Diagram.SameParam (0 : Fin 1) 0 s t := by
    rintro ⟨_, k, hk⟩
    have hsin : Real.sin s = Real.sin t := by
      have : s = t + k * (2 * Real.pi) := by linarith
      rw [this, Real.sin_add_int_mul_two_pi]
    rw [hss, hst] at hsin
    rcases he with h | h <;> rw [h] at hsin <;> norm_num at hsin
  have ho : (windingDiagram b).IsOver 0 s := by
    refine ⟨0, t, hst', hne, ?_⟩
    show windingCurve (letterSign b) t 2 < windingCurve (letterSign b) s 2
    show -(letterSign b * Real.sin t) < -(letterSign b * Real.sin s)
    rw [hss, hst]
    rcases he with h | h <;> rw [h] <;> norm_num
  have hd : ∀ x : ℝ, deriv ((windingDiagram b) 0) x =
      Diagram.vertProj (deriv (windingKnot b 0) x) := fun x =>
    Diagram.deriv_vertProj_comp (((windingKnot b).contDiff 0).differentiable (by simp) x)
  have hw : (windingDiagram b).writhe =
      (windingDiagram b).localWrithe ((windingDiagram b) 0 s) := by
    unfold Diagram.PlaneDiagram.writhe
    rw [crossings_windingDiagram, finsum_mem_singleton, hpt hs]
  rw [hw, (windingDiagram b).localWrithe_of_over hst' hne ho, hd, hd,
    vertProj_deriv_windingKnot_of_cos_eq_zero b 0 hs,
    vertProj_deriv_windingKnot_of_cos_eq_zero b 0 ht, hss, hst]
  simp only [Diagram.planeDet]
  rcases he with h | h <;> rw [h] <;> norm_num

/-- **The self-linking integral of the winding knot.** For every small `u > 0` the Gauss linking
integral of the winding knot of a letter and of its copy lifted by `u` is `4π` times the sign of
the letter. -/
theorem exists_pos_linkingIntegral_windingKnot (b : Bool) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u < u₀ →
      Knot.linkingIntegral (windingKnot b 0)
        (fun t => windingKnot b 0 t +
          u • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))) =
            4 * Real.pi * letterSign b := by
  obtain ⟨u₀, hu₀, h⟩ :=
    (windingDiagram_isProjectionOf b).exists_pos_linkingIntegral_add_vertical
  refine ⟨u₀, hu₀, fun u hu hlt => ?_⟩
  rw [← writhe_windingDiagram b]
  exact h u hu hlt

/-- The braid of the one-letter word `(0, b)`: the generator `σ 0` or its inverse. -/
theorem BraidGroup.mk_singleton (i : Fin (n - 1)) (b : Bool) :
    BraidGroup.mk n (FreeGroup.mk [(i, b)]) =
      if b then BraidGroup.σ i else (BraidGroup.σ i)⁻¹ := by
  cases b
  · have h3 : (FreeGroup.mk [(i, false)] : FreeGroup (Fin (n - 1))) = (FreeGroup.of i)⁻¹ := rfl
    rw [h3, map_inv, BraidGroup.mk_of]
    rfl
  · have h3 : (FreeGroup.mk [(i, true)] : FreeGroup (Fin (n - 1))) = FreeGroup.of i := rfl
    rw [h3, BraidGroup.mk_of]
    rfl

/-- **The winding knot is a closure of a generator.** The winding knot of a letter, with the
vertical field, is a closure with the blackboard framing of the generator `σ 0` on two strands,
or of its inverse. -/
theorem isBlackboardClosure_windingKnot (b : Bool) :
    IsBlackboardClosure (if b then BraidGroup.σ 0 else (BraidGroup.σ 0)⁻¹ : BraidGroup 2)
      (upright (windingKnot b) (isBraided_windingKnot b)) := by
  obtain ⟨L', hL', hiso⟩ := exists_isClosedBraid_upright_isotopic_windingKnot b
  have h := (isBlackboardClosure_upright hL').of_isotopic hiso
  rwa [BraidGroup.mk_singleton] at h

/-- **The framing of the closure of a generator.** A closure with the blackboard framing of the
generator `σ 0` on two strands has linking integral `4π` with its small push-offs along the
field, and a closure of the inverse of the generator has linking integral `-4π`: the framings
`+1` and `-1` of the unknot. -/
theorem IsBlackboardClosure.exists_pos_linkingIntegral_pushoff {b : Bool}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsBlackboardClosure
      (if b then BraidGroup.σ 0 else (BraidGroup.σ 0)⁻¹ : BraidGroup 2) K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Knot.linkingIntegral (K.toFun 0) (K.pushoff 0 ε) = 4 * Real.pi * letterSign b := by
  have hiso : (upright (windingKnot b) (isBraided_windingKnot b)).IsotopicB K :=
    Knot.FramedLink.equivalent_iff_isotopic.1 ((isBlackboardClosure_windingKnot b).equivalent h)
  obtain ⟨ε₁, hε₁, heq⟩ := hiso.exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨u₀, hu₀, hw⟩ := exists_pos_linkingIntegral_windingKnot b
  refine ⟨min ε₁ (u₀ / 2), lt_min hε₁ (half_pos hu₀), fun ε hε hle => ?_⟩
  have h2 := heq ε hε (hle.trans (min_le_left _ _)) 0
  have h3 := hw ε hε (lt_of_le_of_lt (hle.trans (min_le_right _ _)) (half_lt_self hu₀))
  exact h2.symm.trans h3

/-- The plane circle is a closure, as an oriented knot, of the generator `σ 0` on two strands
and of its inverse: they are the stabilisations of the trivial braid on one strand. -/
theorem isClosure_σ_unknot (b : Bool) :
    IsClosure (if b then BraidGroup.σ 0 else (BraidGroup.σ 0)⁻¹ : BraidGroup 2)
      Knot.unknot := by
  have h := isClosure_one_unknot.stabilise (n := 1) 0 rfl b
  rwa [map_one, one_mul] at h

/-- **The framing tells the closures apart.** The plane circle with the vertical field is not a
closure with the blackboard framing of the generator `σ 0` on two strands, nor of its inverse,
although the circle is a closure of both as an oriented knot. -/
theorem not_isBlackboardClosure_σ_unknot (b : Bool) :
    ¬ IsBlackboardClosure (if b then BraidGroup.σ 0 else (BraidGroup.σ 0)⁻¹ : BraidGroup 2)
      (upright Knot.unknot isBraided_unknot) := by
  intro h
  obtain ⟨ε₀, hε₀, hε⟩ :=
    (h.of_isotopic upright_unknot_isotopic_radialUnknot).exists_pos_linkingIntegral_pushoff
  have h1 := hε ε₀ hε₀ le_rfl
  rw [radialUnknot.linkingIntegral_pushoff_eq_zero_of_flat 0
    (fun t => by show Knot.unknotCurve t 2 = 0; simp [Knot.unknotCurve])
    (fun t => by show Knot.unknotCurve t 2 = 0; simp [Knot.unknotCurve])] at h1
  have hpi := Real.pi_pos
  have he : letterSign b ≠ 0 := letterSign_ne_zero b
  have : 4 * Real.pi * letterSign b ≠ 0 := mul_ne_zero (by positivity) he
  exact this h1.symm

/-! ### The writhe of a diagram of a closure -/

/-- A framed link in `ℝ³` whose field is the constant vector `(0, 0, 1)` carries the blackboard
framing along the vertical axis. -/
theorem isBlackboard_of_framing_eq {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m}
    (hb : ∀ i t, K.framing i t = !₂[0, 0, 1]) : K.IsBlackboard := by
  intro i t
  rw [hb i t]
  ext j
  fin_cases j <;> simp

/-- **The self-linking integral of a knot with the vertical field is the writhe of its
diagram.** If a knot diagram `D` is the vertical projection of the knot of a framed knot `K` with
the vertical field, then for every small `ε > 0` the Gauss linking integral of the knot and of its
push-off by `ε` along the field is `4π` times the writhe of `D`. -/
theorem exists_pos_linkingIntegral_pushoff_eq_writhe
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {D : Diagram.PlaneDiagram 1}
    (hD : D.IsProjectionOf K.toLink) (hb : K.IsBlackboard) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Knot.linkingIntegral (K.toFun 0) (K.pushoff 0 ε) = 4 * Real.pi * (D.writhe : ℝ) := by
  obtain ⟨u₀, hu₀, h⟩ := hD.exists_pos_linkingIntegral_add_vertical
  refine ⟨u₀, hu₀, fun ε hε hlt => ?_⟩
  have hp : K.pushoff 0 ε = fun t => K.toLink 0 t + ε • Diagram.vertical := by
    funext t
    show K.toFun 0 t + ε • K.framing 0 t = _
    rw [hb 0 t]
    rfl
  rw [hp]
  exact h ε hε hlt

/-- **The writhe of a diagram of the closure of a generator.** Let `K` be a closure with the
blackboard framing of the generator `σ 0` on two strands, or of its inverse, whose field is the
vertical field. Then a diagram that is the vertical projection of `K` has writhe `1`,
respectively `-1`. -/
theorem IsBlackboardClosure.writhe_eq_letterSign {b : Bool}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {D : Diagram.PlaneDiagram 1}
    (h : IsBlackboardClosure
      (if b then BraidGroup.σ 0 else (BraidGroup.σ 0)⁻¹ : BraidGroup 2) K)
    (hD : D.IsProjectionOf K.toLink) (hb : K.IsBlackboard) :
    (D.writhe : ℝ) = letterSign b := by
  obtain ⟨ε₁, hε₁, h1⟩ := h.exists_pos_linkingIntegral_pushoff
  obtain ⟨ε₂, hε₂, h2⟩ := exists_pos_linkingIntegral_pushoff_eq_writhe hD hb
  have hε : 0 < min ε₁ (ε₂ / 2) := lt_min hε₁ (half_pos hε₂)
  have e1 := h1 _ hε (min_le_left _ _)
  have e2 := h2 _ hε (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₂))
  rw [e1] at e2
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  exact (mul_left_cancel₀ hpi e2).symm

/-- **A diagram of the closure of the generator on two strands has writhe `1`**, when the framing
of the closure is the blackboard framing of the diagram. -/
theorem IsBlackboardClosure.writhe_eq_one
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {D : Diagram.PlaneDiagram 1}
    (h : IsBlackboardClosure (BraidGroup.σ 0 : BraidGroup 2) K)
    (hD : D.IsProjectionOf K.toLink) (hb : K.IsBlackboard) :
    D.writhe = 1 := by
  have h' : IsBlackboardClosure
      (if true then BraidGroup.σ 0 else (BraidGroup.σ 0)⁻¹ : BraidGroup 2) K := h
  have e := h'.writhe_eq_letterSign hD hb
  have e' : (D.writhe : ℝ) = ((1 : ℤ) : ℝ) := by rw [e]; simp [letterSign]
  exact_mod_cast e'

/-- **A diagram of the closure of the inverse of the generator on two strands has writhe `-1`**,
when the framing of the closure is the blackboard framing of the diagram. -/
theorem IsBlackboardClosure.writhe_eq_neg_one
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {D : Diagram.PlaneDiagram 1}
    (h : IsBlackboardClosure ((BraidGroup.σ 0)⁻¹ : BraidGroup 2) K)
    (hD : D.IsProjectionOf K.toLink) (hb : K.IsBlackboard) :
    D.writhe = -1 := by
  have h' : IsBlackboardClosure
      (if false then BraidGroup.σ 0 else (BraidGroup.σ 0)⁻¹ : BraidGroup 2) K := h
  have e := h'.writhe_eq_letterSign hD hb
  have e' : (D.writhe : ℝ) = ((-1 : ℤ) : ℝ) := by rw [e]; simp [letterSign]
  exact_mod_cast e'

/-- **A diagram of the closure of the trivial braid on one strand has writhe `0`**, when the
framing of the closure is the blackboard framing of the diagram. -/
theorem IsBlackboardClosure.writhe_eq_zero
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {D : Diagram.PlaneDiagram 1}
    (h : IsBlackboardClosure (1 : BraidGroup 1) K)
    (hD : D.IsProjectionOf K.toLink) (hb : K.IsBlackboard) :
    D.writhe = 0 := by
  have hiso : K.IsotopicB radialUnknot :=
    (isBlackboardClosure_one_iff.1 h).symm.trans upright_unknot_isotopic_radialUnknot
  obtain ⟨ε₁, hε₁, h1⟩ := hiso.exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨ε₂, hε₂, h2⟩ := exists_pos_linkingIntegral_pushoff_eq_writhe hD hb
  have hε : 0 < min ε₁ (ε₂ / 2) := lt_min hε₁ (half_pos hε₂)
  have e1 := h1 _ hε (min_le_left _ _) 0
  have e2 := h2 _ hε (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₂))
  rw [e1, radialUnknot.linkingIntegral_pushoff_eq_zero_of_flat 0
    (fun t => by show Knot.unknotCurve t 2 = 0; simp [Knot.unknotCurve])
    (fun t => by show Knot.unknotCurve t 2 = 0; simp [Knot.unknotCurve])] at e2
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  have e3 : (D.writhe : ℝ) = 0 := by
    rcases mul_eq_zero.1 e2.symm with h0 | h0
    · exact absurd h0 hpi
    · exact h0
  exact_mod_cast e3

/-- **The closures of a generator and of its inverse differ as framed knots.** A closure with the
blackboard framing of the generator `σ 0` on two strands is not a closure of its inverse,
although it is one as an oriented knot: both braids close to the unknot. -/
theorem IsBlackboardClosure.isClosure_inv_and_not_inv
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsBlackboardClosure (BraidGroup.σ 0 : BraidGroup 2) K) :
    IsClosure ((BraidGroup.σ 0)⁻¹ : BraidGroup 2) K.toLink ∧
      ¬ IsBlackboardClosure ((BraidGroup.σ 0)⁻¹ : BraidGroup 2) K := by
  constructor
  · have h1 : IsClosure (BraidGroup.σ 0 : BraidGroup 2) Knot.unknot := isClosure_σ_unknot true
    have h2 : IsClosure ((BraidGroup.σ 0)⁻¹ : BraidGroup 2) Knot.unknot :=
      isClosure_σ_unknot false
    have hiso : Knot.unknot.IsotopicB K.toLink :=
      Knot.Link.equivalent_iff_isotopic.1 (h1.equivalent h.isClosure)
    obtain ⟨w, L', hw, hL', hiso'⟩ := h2
    exact ⟨w, L', hw, hL', hiso'.trans hiso⟩
  · intro h'
    have ht : IsBlackboardClosure
        (if true then BraidGroup.σ 0 else (BraidGroup.σ 0)⁻¹ : BraidGroup 2) K := h
    have hf : IsBlackboardClosure
        (if false then BraidGroup.σ 0 else (BraidGroup.σ 0)⁻¹ : BraidGroup 2) K := h'
    obtain ⟨ε₁, hε₁, h1⟩ := ht.exists_pos_linkingIntegral_pushoff
    obtain ⟨ε₂, hε₂, h2⟩ := hf.exists_pos_linkingIntegral_pushoff
    have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
    have e1 := h1 _ hε (min_le_left _ _)
    have e2 := h2 _ hε (min_le_right _ _)
    rw [e1] at e2
    have hpi := Real.pi_pos
    simp only [letterSign, cond_true, cond_false] at e2
    linarith

/-- **Stabilisation changes the framing.** A closure with the blackboard framing of the generator
`σ 0` on two strands, or of its inverse, is not a closure of the trivial braid on one strand,
although it is one as an oriented knot: the two braids differ by a stabilisation. -/
theorem IsBlackboardClosure.isClosure_one_and_not_one {b : Bool}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsBlackboardClosure
      (if b then BraidGroup.σ 0 else (BraidGroup.σ 0)⁻¹ : BraidGroup 2) K) :
    IsClosure (1 : BraidGroup 1) K.toLink ∧ ¬ IsBlackboardClosure (1 : BraidGroup 1) K := by
  constructor
  · have hiso : Knot.unknot.IsotopicB K.toLink :=
      Knot.Link.equivalent_iff_isotopic.1 ((isClosure_σ_unknot b).equivalent h.isClosure)
    obtain ⟨w, L', hw, hL', hiso'⟩ := isClosure_one_unknot
    exact ⟨w, L', hw, hL', hiso'.trans hiso⟩
  · intro h'
    exact not_isBlackboardClosure_σ_unknot b
      (h.of_isotopic (isBlackboardClosure_one_iff.1 h').symm)

/-- **The self-linking number of a closure is the writhe of a blackboard diagram.** Let the
framed knot `K`, with the vertical field, be a closure of a braid `β`, and let the diagram `D` be
the vertical projection of `K`. Then every closure `K'` of `β` with the blackboard framing has
linking integral `4π` times the writhe of `D` with its small push-offs along its field. -/
theorem IsBlackboardClosure.exists_pos_linkingIntegral_pushoff_eq_writhe {β : BraidGroup n}
    {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {D : Diagram.PlaneDiagram 1}
    (h : IsBlackboardClosure β K) (hD : D.IsProjectionOf K.toLink) (hb : K.IsBlackboard)
    (h' : IsBlackboardClosure β K') :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Knot.linkingIntegral (K'.toFun 0) (K'.pushoff 0 ε) = 4 * Real.pi * (D.writhe : ℝ) := by
  have hiso : K.IsotopicB K' := Knot.FramedLink.equivalent_iff_isotopic.1 (h.equivalent h')
  obtain ⟨ε₁, hε₁, h1⟩ := hiso.exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨ε₂, hε₂, h2⟩ := Braid.exists_pos_linkingIntegral_pushoff_eq_writhe hD hb
  refine ⟨min ε₁ (ε₂ / 2), lt_min hε₁ (half_pos hε₂), fun ε hε hle => ?_⟩
  rw [← h1 ε hε (hle.trans (min_le_left _ _)) 0]
  exact h2 ε hε (lt_of_le_of_lt (hle.trans (min_le_right _ _)) (half_lt_self hε₂))

/-- **The writhe of a blackboard diagram of a closure is an invariant of the braid.** If two
framed knots with the vertical field are closures of one braid, then the diagrams that are their
vertical projections have the same writhe. -/
theorem IsBlackboardClosure.writhe_eq {β : BraidGroup n}
    {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {D D' : Diagram.PlaneDiagram 1}
    (h : IsBlackboardClosure β K) (hD : D.IsProjectionOf K.toLink) (hb : K.IsBlackboard)
    (h' : IsBlackboardClosure β K') (hD' : D'.IsProjectionOf K'.toLink) (hb' : K'.IsBlackboard) :
    D.writhe = D'.writhe := by
  obtain ⟨ε₁, hε₁, h1⟩ := h.exists_pos_linkingIntegral_pushoff_eq_writhe hD hb h'
  obtain ⟨ε₂, hε₂, h2⟩ := Braid.exists_pos_linkingIntegral_pushoff_eq_writhe hD' hb'
  have hε : 0 < min ε₁ (ε₂ / 2) := lt_min hε₁ (half_pos hε₂)
  have e1 := h1 _ hε (min_le_left _ _)
  have e2 := h2 _ hε (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₂))
  rw [e1] at e2
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  exact_mod_cast mul_left_cancel₀ hpi e2

/-- **The self-linking number of a closure is the exponent sum of the braid.** Let the framed
knot `K` be a closure with the blackboard framing of a braid `β`. Then the Gauss linking integral
of `K` and of its small push-offs along its field is `4π` times the exponent sum of `β`: the
closed braid of a word has a diagram whose writhe is the exponent sum of the word. -/
theorem IsBlackboardClosure.exists_pos_linkingIntegral_pushoff_eq_exponentSum {β : BraidGroup n}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (h : IsBlackboardClosure β K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Knot.linkingIntegral (K.toFun 0) (K.pushoff 0 ε) =
        4 * Real.pi * ((Multiplicative.toAdd (BraidGroup.exponentSum n β) : ℤ) : ℝ) := by
  obtain ⟨w, K₀, rfl, hK, hb, hiso⟩ := id h
  obtain ⟨f, hf⟩ := id hK
  have e := (hf.isMarking hf.isProjectionOf_planeDiagram).writhe_eq
  rw [writhe_closureOrientation] at e
  rw [e]
  exact IsBlackboardClosure.exists_pos_linkingIntegral_pushoff_eq_writhe
    ⟨w, K₀, rfl, hK, hb, Knot.FramedLink.IsotopicB.refl K₀⟩ hf.isProjectionOf_planeDiagram hb h

/-- **The framed closure of a braid determines its exponent sum.** If one framed knot is a
closure with the blackboard framing of two braids, on any numbers of strands, then the two braids
have the same exponent sum. -/
theorem IsBlackboardClosure.exponentSum_eq {n' : ℕ} {β : BraidGroup n} {β' : BraidGroup n'}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (h : IsBlackboardClosure β K)
    (h' : IsBlackboardClosure β' K) :
    BraidGroup.exponentSum n β = BraidGroup.exponentSum n' β' := by
  obtain ⟨ε₁, hε₁, h1⟩ := h.exists_pos_linkingIntegral_pushoff_eq_exponentSum
  obtain ⟨ε₂, hε₂, h2⟩ := h'.exists_pos_linkingIntegral_pushoff_eq_exponentSum
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have e1 := h1 _ hε (min_le_left _ _)
  have e2 := h2 _ hε (min_le_right _ _)
  rw [e1] at e2
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  have e3 : Multiplicative.toAdd (BraidGroup.exponentSum n β) =
      Multiplicative.toAdd (BraidGroup.exponentSum n' β') := by
    exact_mod_cast mul_left_cancel₀ hpi e2
  exact Multiplicative.toAdd.injective e3

end Braid
