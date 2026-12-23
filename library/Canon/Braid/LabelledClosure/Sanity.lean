import Canon.Braid.LabelledClosure
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ClosedBraid.TorusKnot
import Canon.Lemmas.Braid.LabelledTrefoil
import Canon.Lemmas.Supplements.ReversedBraid
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Tests for closures with numbered components

A closed braid with its starting slots is a labelled closure, every word has one, a labelled
closure is a closure, the unknot is one of the empty word on one strand, and two components
cannot be labelled by one slot.  A word read backwards has other closures.  The notion is invariant
under isotopy, and the left trefoil is not a closure of the empty word on one strand.  The right trefoil is one of `σ₀³` and the left
trefoil is not, the figure-eight knot is one of its word, and the linking numbers of the closures of
`σ₀²` fix both the handedness and the numbering.

A labelled closure is unique up to isotopy of numbered components, may be based at any slot of the
cycle of a component, is carried along a renumbering, and does not change under conjugation and
stabilisation.  The word of `q` turns on `p` strands has `q (p - 1)` crossings; its labelled
closures have `gcd p q` components and, for coprime `p` and `q`, are the torus knot.
-/

namespace Braid.LabelledClosureSanity

open Braid
open scoped Manifold

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- The closed braid is a labelled closure with its starting slots. -/
theorem isLabelledClosure_of_isClosedBraidFrom (h : IsClosedBraidFrom w f L) :
    IsLabelledClosure w f L :=
  ⟨L, h, Knot.Link.IsotopicB.refl L⟩

/-- Every word has a labelled closure. -/
theorem exists_isLabelledClosure (w : List (Fin (n - 1) × Bool)) :
    ∃ (m : ℕ) (f : Fin m → Fin n)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      IsLabelledClosure w f L := by
  obtain ⟨L, f, h⟩ := ClosedBraid.exists_isClosedBraid w
  exact ⟨_, f, L, isLabelledClosure_of_isClosedBraidFrom h⟩

/-- The unknot is the labelled closure of the empty word on one strand. -/
theorem isLabelledClosure_unknot :
    IsLabelledClosure (n := 1) [] (fun _ : Fin 1 => (0 : Fin 1)) Knot.unknot := by
  obtain ⟨f, h⟩ := ClosedBraid.isClosedBraid_nil_unknot
  rw [show f = fun _ : Fin 1 => (0 : Fin 1) from funext fun _ => Subsingleton.elim _ _] at h
  exact isLabelledClosure_of_isClosedBraidFrom h

/-- A labelled closure is a closure of the braid. -/
theorem isClosure_of_isLabelledClosure (h : IsLabelledClosure w f L) :
    IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L := by
  obtain ⟨L', hL', hiso⟩ := h
  exact ⟨w, L', rfl, ⟨f, hL'⟩, hiso⟩

/-- The order of the letters matters: a labelled closure of a word need not be one of the word read
backwards, whatever the slots. -/
theorem exists_not_isLabelledClosure_reverse :
    ∃ (w : List (Fin (3 - 1) × Bool)) (m : ℕ) (f : Fin m → Fin 3)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      IsLabelledClosure w f L ∧ ∀ g : Fin m → Fin 3, ¬ IsLabelledClosure w.reverse g L := by
  obtain ⟨m, L, ⟨f, hf⟩, h⟩ := Supplements.exists_isClosedBraid_not_isClosure_reverse
  exact ⟨_, m, f, L, isLabelledClosure_of_isClosedBraidFrom hf,
    fun g hg => h (isClosure_of_isLabelledClosure hg)⟩

/-- Every slot is in the cycle of the slot of exactly one component. -/
theorem existsUnique_component (h : IsLabelledClosure w f L) (k : Fin n) :
    ∃! c : Fin m, (strandPerm w).SameCycle (f c) k := by
  obtain ⟨L', hL', -⟩ := h
  exact hL'.1 k

/-- Two components cannot start in the same slot. -/
theorem not_isLabelledClosure_const
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2) :
    ¬ IsLabelledClosure (n := 2) [] (fun _ : Fin 2 => (0 : Fin 2)) L := by
  intro h
  obtain ⟨c, -, hc⟩ := existsUnique_component h 0
  exact absurd ((hc 0 (Equiv.Perm.SameCycle.refl _ _)).trans
    (hc 1 (Equiv.Perm.SameCycle.refl _ _)).symm) (by decide)

/-- A link isotopic to a labelled closure is one with the same slots. -/
theorem isLabelledClosure_of_isotopicB
    {L₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsLabelledClosure w f L) (h₂ : L.IsotopicB L₂) : IsLabelledClosure w f L₂ := by
  obtain ⟨L', hL', hiso⟩ := h
  exact ⟨L', hL', hiso.trans h₂⟩

/-- **Non-example.**  The left trefoil is no closure of the empty word on one strand. -/
theorem not_isLabelledClosure_leftTrefoil :
    ¬ IsLabelledClosure (n := 1) [] (fun _ : Fin 1 => (0 : Fin 1)) Knot.leftTrefoil := by
  intro h
  obtain ⟨L', hL', hiso⟩ := h
  obtain ⟨g, hg⟩ := ClosedBraid.isClosedBraid_nil_unknot
  rw [show g = fun _ : Fin 1 => (0 : Fin 1) from funext fun _ => Subsingleton.elim _ _] at hg
  have e : L' = Knot.unknot := Knot.Link.ext fun c t => (hL'.2 c t).trans (hg.2 c t).symm
  exact Knot.not_isotopic_leftTrefoil_unknot (e ▸ hiso).symm

/-- The right trefoil is a labelled closure of `σ₀³` and the left one is not, whatever the slot. -/
theorem isLabelledClosure_cube :
    (∃ f : Fin 1 → Fin 2, IsLabelledClosure
      ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)) f Knot.rightTrefoil) ∧
    ∀ f : Fin 1 → Fin 2, ¬ IsLabelledClosure
      ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)) f Knot.leftTrefoil :=
  ⟨exists_isLabelledClosure_rightTrefoil, not_isLabelledClosure_cube_leftTrefoil⟩

/-- The left trefoil is a labelled closure of `σ₀⁻³`. -/
theorem isLabelledClosure_inv_cube :
    ∃ f : Fin 1 → Fin 2, IsLabelledClosure
      ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)) f Knot.leftTrefoil :=
  exists_isLabelledClosure_leftTrefoil

/-- The figure-eight knot is a labelled closure of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`. -/
theorem isLabelledClosure_figureEight :
    ∃ f : Fin 1 → Fin 3, IsLabelledClosure
      ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool)) f
      Knot.figureEight := by
  obtain ⟨w, L, hw, hL, hiso⟩ := ClosedBraid.isClosure_figureEight
  obtain ⟨L', ⟨f, hf⟩, hiso'⟩ :=
    hL.exists_isotopic_of_mk_eq (hw.trans ClosedBraid.mk_figureEightWord.symm)
  exact ⟨f, L', hf, hiso'.symm.trans hiso⟩

/-- For `σ₀²` on three strands the components through the slots `0` and `1` have linking number
`+1`, and the third is unlinked from both: the numbering follows `f`, and a generator is a
positive crossing. -/
theorem linkingNumber_square
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 3)
    (h : IsLabelledClosure ([(0, true), (0, true)] : List (Fin (3 - 1) × Bool)) ![0, 1, 2] L) :
    L.linkingNumber 0 1 = 1 ∧ L.linkingNumber 0 2 = 0 ∧ L.linkingNumber 1 2 = 0 := by
  obtain ⟨L', hL', hiso⟩ := h
  rw [← hiso.linkingNumber_eq 0 1, ← hiso.linkingNumber_eq 0 2, ← hiso.linkingNumber_eq 1 2,
    ReshetikhinTuraev.linkingNumber_eq_linkingMatrix hL' (by decide),
    ReshetikhinTuraev.linkingNumber_eq_linkingMatrix hL' (by decide),
    ReshetikhinTuraev.linkingNumber_eq_linkingMatrix hL' (by decide)]
  decide

/-- The Hopf link with linking number `+1` closes `σ₀²` on two strands. -/
theorem linkingNumber_hopf
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2)
    (h : IsLabelledClosure ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) ![0, 1] L) :
    L.linkingNumber 0 1 = 1 := by
  obtain ⟨L', hL', hiso⟩ := h
  rw [← hiso.linkingNumber_eq 0 1,
    ReshetikhinTuraev.linkingNumber_eq_linkingMatrix hL' (by decide)]
  decide

/-- A labelled closure need not be one for the slots in another order. -/
theorem numbering_matters :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 3,
      IsLabelledClosure ([(0, true), (0, true)] : List (Fin (3 - 1) × Bool)) ![0, 1, 2] L ∧
        ¬ IsLabelledClosure ([(0, true), (0, true)] : List (Fin (3 - 1) × Bool)) ![0, 2, 1] L :=
  exists_isLabelledClosure_not_swap

/-- There is a labelled closure with the slots `f` exactly when every slot lies in the cycle of
one of them only. -/
theorem exists_isLabelledClosure_iff (w : List (Fin (n - 1) × Bool)) (f : Fin m → Fin n) :
    (∃ L, IsLabelledClosure w f L) ↔ ∀ k : Fin n, ∃! c : Fin m, (strandPerm w).SameCycle (f c) k :=
  ⟨fun ⟨_, h⟩ => existsUnique_component h, fun hf =>
    ⟨ClosedBraid.closedBraid w f hf,
      isLabelledClosure_of_isClosedBraidFrom (ClosedBraid.isClosedBraidFrom_closedBraid w f hf)⟩⟩

/-- Two labelled closures of a word with the same slots are isotopic component by component. -/
theorem isotopicB_of_isLabelledClosure
    {L₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsLabelledClosure w f L) (h₂ : IsLabelledClosure w f L₂) : L.IsotopicB L₂ := by
  obtain ⟨L', hL', hiso⟩ := h
  obtain ⟨L'', hL'', hiso'⟩ := h₂
  have e : L' = L'' := Knot.Link.ext fun c t => (hL'.2 c t).trans (hL''.2 c t).symm
  exact hiso.symm.trans (e ▸ hiso')

/-- Renumbering the components renumbers the slots. -/
theorem isLabelledClosure_reindex (h : IsLabelledClosure w f L) (σ : Equiv.Perm (Fin m)) :
    IsLabelledClosure w (f ∘ σ) (L.reindex σ) := by
  obtain ⟨L', hL', hiso⟩ := h
  refine ⟨L'.reindex σ, ⟨fun k => ?_, fun c t => hL'.2 (σ c) t⟩, hiso.reindex σ⟩
  obtain ⟨c, hc, hu⟩ := hL'.1 k
  refine ⟨σ.symm c, by simpa using hc, fun d hd => ?_⟩
  rw [← hu (σ d) hd, Equiv.symm_apply_apply]

/-- A component may be based at any slot that it passes. -/
theorem isLabelledClosure_of_sameCycle {g : Fin m → Fin n} (h : IsLabelledClosure w f L)
    (hg : ∀ c, (strandPerm w).SameCycle (f c) (g c)) : IsLabelledClosure w g L := by
  obtain ⟨L', hL', hiso⟩ := h
  have hg' : ∀ k : Fin n, ∃! c : Fin m, (strandPerm w).SameCycle (g c) k := fun k => by
    obtain ⟨c, hc, hu⟩ := hL'.1 k
    exact ⟨c, (hg c).symm.trans hc, fun d hd => hu d ((hg d).trans hd)⟩
  have hG := ClosedBraid.isClosedBraidFrom_closedBraid w g hg'
  choose j hj using hg
  refine ⟨_, hG, (Knot.Link.isotopic_shift
    (fun c => j c * (2 * Real.pi) / Function.minimalPeriod (strandPerm w) (f c))
    fun c t => ?_).symm.trans hiso⟩
  have hd : (0 : ℝ) < Function.minimalPeriod (strandPerm w) (f c) := by
    exact_mod_cast ClosedBraid.minimalPeriod_pos (strandPerm w) (f c)
  have hper : Function.minimalPeriod (strandPerm w) (g c) =
      Function.minimalPeriod (strandPerm w) (f c) :=
    (ClosedBraid.minimalPeriod_eq_of_sameCycle ⟨j c, hj c⟩).symm
  have harg : (Function.minimalPeriod (strandPerm w) (f c) : ℝ) *
      (t + j c * (2 * Real.pi) / Function.minimalPeriod (strandPerm w) (f c)) =
      Function.minimalPeriod (strandPerm w) (f c) * t + j c * (2 * Real.pi) := by
    field_simp
  rw [hG.2, hL'.2, hper, harg, ClosedBraid.apply_add_int_mul_two_pi (strandPerm w)
    (ClosedBraid.strandPos w) (ClosedBraid.strandPos_add_two_pi w), hj c,
    ClosedBraid.cyl_add_int_mul_two_pi]

/-- Conjugation by a generator: a link closes `w x` exactly when it closes `x w`, the slots
being moved by the transposition of `x`. -/
theorem isLabelledClosure_rotate_iff (x : Fin (n - 1) × Bool) :
    IsLabelledClosure (w ++ [x]) f L ↔
      IsLabelledClosure (x :: w) (fun c => BraidGroup.adjSwap n x.1 (f c)) L := by
  constructor
  · rintro ⟨L', hL', hiso⟩
    obtain ⟨L'', hL'', hiso'⟩ := hL'.exists_isotopic_rotate x w
    exact ⟨L'', hL'', hiso'.trans hiso⟩
  · rintro ⟨L', hL', hiso⟩
    have hf : ∀ k : Fin n, ∃! c : Fin m, (strandPerm (w ++ [x])).SameCycle (f c) k := fun k => by
      have hconj : strandPerm (x :: w) = BraidGroup.adjSwap n x.1 * strandPerm (w ++ [x]) *
          (BraidGroup.adjSwap n x.1)⁻¹ := by
        rw [adjSwap_mul_strandPerm_append_singleton, mul_inv_cancel_right]
      have h0 := hL'.1 (BraidGroup.adjSwap n x.1 k)
      simpa [hconj, Equiv.Perm.sameCycle_conj] using h0
    have hF := ClosedBraid.isClosedBraidFrom_closedBraid (w ++ [x]) f hf
    obtain ⟨L'', hL'', hiso'⟩ := hF.exists_isotopic_rotate x w
    have e : L'' = L' := Knot.Link.ext fun c t => (hL''.2 c t).trans (hL'.2 c t).symm
    exact ⟨_, hF, hiso'.symm.trans (e ▸ hiso)⟩

/-- Conjugation by a braid: a link that closes `w u` closes `u w`, the slots being moved by the
permutation of `u`, back to where `u` starts. -/
theorem isLabelledClosure_append_comm {u : List (Fin (n - 1) × Bool)}
    (h : IsLabelledClosure (w ++ u) f L) :
    IsLabelledClosure (u ++ w) (fun c => (strandPerm u).symm (f c)) L := by
  induction u using List.reverseRecOn generalizing w f with
  | nil => simpa [Equiv.Perm.one_def] using h
  | append_singleton u x ih =>
    rw [← List.append_assoc] at h
    have h' := ih (w := x :: w) ((isLabelledClosure_rotate_iff x).1 h)
    rw [List.append_assoc, List.singleton_append]
    have hperm : (fun c => (strandPerm u).symm (BraidGroup.adjSwap n x.1 (f c))) =
        fun c => (strandPerm (u ++ [x])).symm (f c) := by
      funext c
      rw [strandPerm_append_singleton]
      simp [Equiv.Perm.mul_def, BraidGroup.adjSwap]
    exact hperm ▸ h'

/-- Stabilisation by a crossing of either sign on one more strand keeps the labelled closures. -/
theorem isLabelledClosure_stabilise (h : IsLabelledClosure w f L) (i : Fin (n + 1 - 1))
    (hi : i.val + 1 = n) (b : Bool) :
    IsLabelledClosure (n := n + 1) (w.map liftLetter ++ [(i, b)])
      (fun c => (f c).castSucc) L := by
  obtain ⟨L', hL', hiso⟩ := h
  obtain ⟨L'', hL'', hiso'⟩ := hL'.exists_isotopic_stabilised i hi b
  exact ⟨L'', hL'', hiso'.symm.trans hiso⟩

/-- Destabilisation keeps the labelled closures. -/
theorem isLabelledClosure_destabilise (i : Fin (n + 1 - 1)) (hi : i.val + 1 = n) (b : Bool)
    (hf : ∀ k : Fin n, ∃! c : Fin m, (strandPerm w).SameCycle (f c) k)
    (h : IsLabelledClosure (n := n + 1) (w.map liftLetter ++ [(i, b)])
      (fun c => (f c).castSucc) L) : IsLabelledClosure w f L := by
  have h₀ := isLabelledClosure_of_isClosedBraidFrom
    (ClosedBraid.isClosedBraidFrom_closedBraid w f hf)
  exact isLabelledClosure_of_isotopicB h₀
    (isotopicB_of_isLabelledClosure (isLabelledClosure_stabilise h₀ i hi b) h)

/-- The word of `q` turns on `p` strands, each turn `σ₀ σ₁ ⋯ σ_{p-2}`. -/
def torusWord (p q : ℕ) : List (Fin (p - 1) × Bool) :=
  (List.replicate q ((List.finRange (p - 1)).map fun i => (i, true))).flatten

/-- It has `q (p - 1)` crossings. -/
theorem length_torusWord (p q : ℕ) : (torusWord p q).length = q * (p - 1) := by
  simp [torusWord, List.length_flatten]

/-- Its braid is the torus braid. -/
theorem mk_torusWord (p q : ℕ) :
    BraidGroup.mk p (FreeGroup.mk (torusWord p q)) = torusBraid p (q : ℤ) := by
  rw [torusBraid_natCast]
  induction q with
  | zero => simp [torusWord, ← FreeGroup.one_eq_mk]
  | succ q ih =>
    have h1 : ∀ l : List (Fin (p - 1)), BraidGroup.mk p (FreeGroup.mk (l.map fun i => (i, true))) =
        (l.map BraidGroup.σ).prod := by
      intro l
      induction l with
      | nil => simp [← FreeGroup.one_eq_mk]
      | cons i l ih =>
        rw [List.map_cons, List.map_cons, List.prod_cons, ← ih,
          ← List.singleton_append, ← FreeGroup.mul_mk, map_mul]
        rfl
    have hs : torusWord p (q + 1) =
        torusWord p q ++ (List.finRange (p - 1)).map fun i => (i, true) := by
      simp [torusWord, List.replicate_succ']
    rw [hs, ← FreeGroup.mul_mk, map_mul, ih, h1, pow_succ]

/-- A labelled closure of the torus word has `gcd p q` components, so one when they are
coprime. -/
theorem numComponents_torusWord {p q : ℕ} (hp : 0 < p) {f : Fin m → Fin p}
    (h : IsLabelledClosure (torusWord p q) f L) : m = Nat.gcd p q := by
  have hc := (isClosure_of_isLabelledClosure h).card_eq
  rw [mk_torusWord, card_quotient_sameCycle_toPerm_torusBraid hp] at hc
  simpa [Int.gcd_natCast_natCast] using hc.symm

/-- For coprime `p ≥ 2` and `q ≥ 1` the torus knot is the labelled closure of the torus word from
any slot. -/
theorem isLabelledClosure_torusKnot (p q : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q)
    (h : Int.gcd q p = 1) :
    ∃ K₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K₀.toSphere = Knot.torusKnot q p h ∧
        ∀ k : Fin p, IsLabelledClosure (torusWord p q) (fun _ => k) K₀ := by
  obtain ⟨K₀, hK₀, hK⟩ := exists_isClosure_torusBraid p q hp hq h
  refine ⟨K₀, hK, fun k => ?_⟩
  obtain ⟨w', L', hw, hL', hiso⟩ := hK₀
  obtain ⟨L'', ⟨g, hg⟩, hiso'⟩ :=
    hL'.exists_isotopic_of_mk_eq (hw.trans (mk_torusWord p q).symm)
  refine isLabelledClosure_of_sameCycle ⟨L'', hg, hiso'.symm.trans hiso⟩ fun c => ?_
  obtain ⟨d, hd, -⟩ := hg.1 k
  rwa [Subsingleton.elim c d]

/-- The torus link of two strands and four crossings has linking number `2`. -/
theorem linkingNumber_torusWord_two_four
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2)
    (h : IsLabelledClosure (torusWord 2 4) ![0, 1] L) : L.linkingNumber 0 1 = 2 := by
  obtain ⟨L', hL', hiso⟩ := h
  rw [← hiso.linkingNumber_eq 0 1,
    ReshetikhinTuraev.linkingNumber_eq_linkingMatrix hL' (by decide)]
  decide

end Braid.LabelledClosureSanity
