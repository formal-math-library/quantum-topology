/-
Sides of flat discs when the corners of the tetrahedra are named anew.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BandClassMap
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.RelabelledNumbers
import Canon.Manifold3.Hierarchy.Proofs.First.EdgeSides

/-!
# Sides after naming the corners anew

A square seen from its other side counts its discs backwards and has its two sides exchanged.  So
a choice of sides goes along with the numbers, and the signed discs on the edges stay.

## Main definitions

* `LowDimensionalTopology.Tower.isTurned`: whether a type is seen from its other side.
* `LowDimensionalTopology.Tower.relabelSides`: the sides after naming anew.

## Main results

* `LowDimensionalTopology.Tower.isEdgeSideChoice_relabelSides`: they are a choice of sides.
* `LowDimensionalTopology.Tower.signedDiscs_relabelSides`: the signed discs stay.
* `LowDimensionalTopology.Tower.exists_relabelledSides`: numbers and sides together.
-/

open Set Function Equiv NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Haken.Hierarchy

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Whether the image of a type has its separated corners on the other side. -/
def isTurned (ρ : Perm (Fin 4)) (k : Fin 7) : Bool :=
  xor (decide (ρ 0 ∈ separatedCorners (imageType ρ k))) (decide (0 ∈ separatedCorners k))

/-- The sides at the images of the corners. -/
theorem decide_mem_separatedCorners_imageType : ∀ (ρ : Perm (Fin 4)) (k : Fin 7) (b : Fin 4),
    decide (ρ b ∈ separatedCorners (imageType ρ k)) =
      xor (decide (b ∈ separatedCorners k)) (isTurned ρ k) := by
  decide +kernel

variable {τ : Type} (ρ : τ → Perm (Fin 4)) (x : τ × Fin 10 → ℕ)

/-- The old place of a new disc. -/
def turnedPlace (t : τ) (k : Fin 7) (j : ℕ) : ℕ :=
  if isTurned (ρ t) k then relabelNumbers ρ x (t, k.castLE (by norm_num)) - 1 - j else j

/-- The sides of the discs after the corners are named anew. -/
def relabelSides (ν : τ × Fin 7 × ℕ → Bool) : τ × Fin 7 × ℕ → Bool := fun p =>
  xor (ν (p.1, imageType (ρ p.1) p.2.1, turnedPlace ρ x p.1 p.2.1 p.2.2))
    (isTurned (ρ p.1) p.2.1)

variable {ρ x} {t : τ} {k : Fin 7} {j : ℕ}

/-- The old place is a place. -/
theorem turnedPlace_lt (hj : j < relabelNumbers ρ x (t, k.castLE (by norm_num))) :
    turnedPlace ρ x t k j < x (t, (imageType (ρ t) k).castLE (by norm_num)) := by
  rw [← relabelNumbers_disc ρ x]
  unfold turnedPlace
  split_ifs <;> omega

/-- The old weight of a corner, counted from the same side or from the other one. -/
theorem discWeight_imageType (hx : IsDiscNumbers x)
    (hj : j < relabelNumbers ρ x (t, k.castLE (by norm_num))) (b : Fin 4) :
    discWeight x t (imageType (ρ t) k) (ρ t b) = if isTurned (ρ t) k then
      relabelNumbers ρ x (t, k.castLE (by norm_num)) + 1 - discWeight (relabelNumbers ρ x) t k b
      else discWeight (relabelNumbers ρ x) t k b := by
  have hcorner := discLevel_relabelNumbers ρ hx t k ⟨Pi.single b 1, single_mem_stdSimplex ℝ b⟩
  simp only [discLevel_eq_sum] at hcorner
  have h₁ : ∀ a, (Pi.single b (1 : ℝ) : Fin 4 → ℝ) ((ρ t).symm a) =
      if a = ρ t b then 1 else 0 := fun a => by
    simp [Pi.single_apply, Equiv.symm_apply_eq]
  simp [h₁, Pi.single_apply] at hcorner
  have hside := decide_mem_separatedCorners_imageType (ρ t) k b
  -- below one at the separated corners, above the number at the others
  have hnew : ∀ i < relabelNumbers ρ x (t, k.castLE (by norm_num)),
      (b ∈ separatedCorners k → discWeight (relabelNumbers ρ x) t k b - (i + 1) < 0) ∧
        (b ∉ separatedCorners k → 0 < discWeight (relabelNumbers ρ x) t k b - (i + 1)) :=
    fun i hi => discWeight_sub_neg_iff (isDiscNumbers_relabelNumbers ρ hx) hi b
  have hold : ∀ i < relabelNumbers ρ x (t, k.castLE (by norm_num)),
      (ρ t b ∈ separatedCorners (imageType (ρ t) k) →
        discWeight x t (imageType (ρ t) k) (ρ t b) - (i + 1) < 0) ∧
      (ρ t b ∉ separatedCorners (imageType (ρ t) k) →
        0 < discWeight x t (imageType (ρ t) k) (ρ t b) - (i + 1)) :=
    fun i hi => discWeight_sub_neg_iff hx (relabelNumbers_disc ρ x t k ▸ hi) (ρ t b)
  set N := relabelNumbers ρ x (t, k.castLE (by norm_num))
  set w := discWeight (relabelNumbers ρ x) t k b
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlast : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have h0 : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
  cases hf : isTurned (ρ t) k
  · simp only [hf, Bool.false_eq_true, if_false, Bool.xor_false, decide_eq_decide] at hside ⊢
    refine hcorner.elim id fun h => ?_
    by_cases hb : b ∈ separatedCorners k
    · linarith [(hnew 0 (by omega)).1 hb, (hold 0 (by omega)).1 (hside.2 hb)]
    · linarith [(hnew (N - 1) (by omega)).2 hb, (hold (N - 1) (by omega)).2 (mt hside.1 hb)]
  · simp only [hf, if_true, Bool.xor_true] at hside ⊢
    refine hcorner.elim (fun h => ?_) id
    by_cases hb : b ∈ separatedCorners k
    · linarith [(hnew 0 (by omega)).1 hb,
        (hold (N - 1) (by omega)).2 (by simpa [hb] using hside)]
    · linarith [(hnew (N - 1) (by omega)).2 hb, (hold 0 (by omega)).1 (by simpa [hb] using hside)]

/-- **A new disc is the old one at the old place.** -/
theorem mem_flatPiece_turnedPlace (hx : IsDiscNumbers x)
    (hj : j < relabelNumbers ρ x (t, k.castLE (by norm_num))) {y y' : stdSimplex ℝ (Fin 4)}
    (hy' : ∀ a, (y' : Fin 4 → ℝ) a = (y : Fin 4 → ℝ) ((ρ t).symm a))
    (hy : y ∈ flatPiece (relabelNumbers ρ x) t k j) :
    y' ∈ flatPiece x t (imageType (ρ t) k) (turnedPlace ρ x t k j) := by
  rw [mem_flatPiece_iff] at hy ⊢
  rw [discLevel_eq_sum] at hy ⊢
  rw [← Equiv.sum_comp (ρ t)]
  simp only [hy', Equiv.symm_apply_apply, discWeight_imageType hx hj]
  unfold turnedPlace
  cases isTurned (ρ t) k
  · simpa using hy
  · simp only [if_true, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy,
      show ∑ i, (y : Fin 4 → ℝ) i = 1 from y.2.2, one_mul]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring

/-- **The sides after naming anew are a choice of sides.** -/
theorem isEdgeSideChoice_relabelSides {N : ℕ} {V V' : τ → Fin 4 → Fin N}
    (hx : IsDiscNumbers x) (hV : ∀ t a, V' t a = V t (ρ t a)) {ν : τ × Fin 7 × ℕ → Bool}
    (hν : IsEdgeSideChoice V x ν) :
    IsEdgeSideChoice V' (relabelNumbers ρ x) (relabelSides ρ x ν) := by
  classical
  let Φ : τ → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) := fun t y =>
    ⟨fun a => (y : Fin 4 → ℝ) ((ρ t).symm a), fun a => y.2.1 _,
      (Equiv.sum_comp (ρ t).symm _).trans y.2.2⟩
  have hplace : ∀ t (y : stdSimplex ℝ (Fin 4)), placeMap V t (Φ t y) = placeMap V' t y :=
    fun t y => by
      simp only [placeMap, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
      refine (Equiv.sum_comp (ρ t) _).symm.trans (Finset.sum_congr rfl fun b _ => ?_)
      rw [hV]
      show (y : Fin 4 → ℝ) ((ρ t).symm (ρ t b)) • _ = _
      rw [Equiv.symm_apply_apply]
  intro t u k k' j j' y y' b b' hj hj' hy hy' he hcard hb hlab
  have hcard' : (Finset.univ.filter fun a => (Φ t y : Fin 4 → ℝ) a ≠ 0).card ≤ 2 := by
    refine le_trans (le_of_eq ?_) hcard
    refine Finset.card_equiv (ρ t).symm fun a => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have key := hν t u _ _ _ _ (Φ t y) (Φ u y') (ρ t b) (ρ u b') (turnedPlace_lt hj)
    (turnedPlace_lt hj') (mem_flatPiece_turnedPlace hx hj (fun _ => rfl) hy)
    (mem_flatPiece_turnedPlace hx hj' (fun _ => rfl) hy')
    (by rw [hplace, hplace, he]) hcard'
    (by show (y : Fin 4 → ℝ) ((ρ t).symm (ρ t b)) ≠ 0; rwa [Equiv.symm_apply_apply])
    (by rw [← hV, ← hV, hlab])
  rw [decide_mem_separatedCorners_imageType, decide_mem_separatedCorners_imageType] at key
  simp only [relabelSides]
  revert key
  generalize decide (b ∈ separatedCorners k) = p, decide (b' ∈ separatedCorners k') = p',
    isTurned (ρ t) k = f, isTurned (ρ u) k' = f', ν (t, _, _) = q, ν (u, _, _) = q'
  cases p <;> cases p' <;> cases f <;> cases f' <;> cases q <;> cases q' <;> simp

/-- **The signed discs stay.** -/
theorem signedDiscs_relabelSides (ν : τ × Fin 7 × ℕ → Bool) (t : τ) (a b : Fin 4) :
    signedDiscs (relabelNumbers ρ x)
        (fun t k j => if relabelSides ρ x ν (t, k, j) then -1 else 1) t a b =
      signedDiscs x (fun t k j => if ν (t, k, j) then -1 else 1) t (ρ t a) (ρ t b) := by
  refine Fintype.sum_bijective (imageType (ρ t))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨imageType_injective _, rfl⟩) _ _ fun k => ?_
  have hterm : ∀ j,
      (if relabelSides ρ x ν (t, k, j) then (-1 : ℝ) else 1) *
          ((if b ∈ separatedCorners k then 0 else 1) -
            if a ∈ separatedCorners k then 0 else 1) =
        (if ν (t, imageType (ρ t) k, turnedPlace ρ x t k j) then (-1 : ℝ) else 1) *
          ((if ρ t b ∈ separatedCorners (imageType (ρ t) k) then 0 else 1) -
            if ρ t a ∈ separatedCorners (imageType (ρ t) k) then 0 else 1) := fun j => by
    have ha := decide_mem_separatedCorners_imageType (ρ t) k a
    have hb := decide_mem_separatedCorners_imageType (ρ t) k b
    simp only [relabelSides]
    rcases Bool.eq_false_or_eq_true (isTurned (ρ t) k) with hf | hf <;>
      rcases Bool.eq_false_or_eq_true (ν (t, imageType (ρ t) k, turnedPlace ρ x t k j)) with
        hn | hn <;>
      by_cases h₁ : a ∈ separatedCorners k <;> by_cases h₂ : b ∈ separatedCorners k <;>
      simp_all
  simp only [hterm, ← relabelNumbers_disc ρ x]
  unfold turnedPlace
  cases isTurned (ρ t) k
  · rfl
  · exact Finset.sum_range_reflect (fun i => (if ν (t, imageType (ρ t) k, i) then (-1 : ℝ)
      else 1) * _) _

/-- **Numbers and sides after the corners are named anew.** -/
theorem exists_relabelledSides {N : ℕ} {V V' : τ → Fin 4 → Fin N} (hx : IsLabelledNumbers V x)
    (hV : ∀ t a, V' t a = V t (ρ t a)) {ν : τ × Fin 7 × ℕ → Bool}
    (hν : IsEdgeSideChoice V x ν) :
    ∃ (x' : τ × Fin 10 → ℕ) (ν' : τ × Fin 7 × ℕ → Bool),
      IsLabelledNumbers V' x' ∧ IsEdgeSideChoice V' x' ν' ∧
      (∀ t a b, edgeGaps x' t a b = edgeGaps x t (ρ t a) (ρ t b)) ∧
      (∀ t, ∑ k, x' (t, k) = ∑ k, x (t, k)) ∧
      (∀ R : Set ℝ, (∀ r ∈ R, -r ∈ R) → placedBand V' x' R = placedBand V x R) ∧
      cutComplement V' x' = cutComplement V x ∧
      ∀ t a b, signedDiscs x' (fun t k j => if ν' (t, k, j) then -1 else 1) t a b =
        signedDiscs x (fun t k j => if ν (t, k, j) then -1 else 1) t (ρ t a) (ρ t b) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := relabelNumbers_spec ρ hx hV
  exact ⟨_, _, h₁, isEdgeSideChoice_relabelSides hx.numbers hV hν, h₂, h₃, h₄, h₅,
    signedDiscs_relabelSides ν⟩

end LowDimensionalTopology.Tower
