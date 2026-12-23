/-
The loop of configurations that the strands of a word run through.
-/
import Canon.Braid.PlaneConfiguration
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.ConfigurationSpace.GeometricBraidLoops
import Canon.Lemmas.ConfigurationSpace.StandardLoops

/-!
# The loop of a braid word

The strands of the geometric braid of a word are at `n` different points of the plane at every
depth, so they run through a loop of unordered configurations.  The isomorphism of the braid group
with the fundamental group of the unordered configurations sends the braid of the word to the class
of this loop.  Since the generators of the fundamental group are counterclockwise half turns and a
crossing of `Braid.geometricBraid` turns clockwise, the plane is reflected in the real line.

## Main statements

* `Checks.GeometricBraid.place`: the reflection, followed by the translation that brings the points
  `0, …, n - 1` to `1, …, n`.
* `Checks.GeometricBraid.exists_hom_wordLoop`: the isomorphism and the loops of the words.
-/

open Function Set MulOpposite unitInterval
open ConfigurationSpace UnorderedConfigurationSpace Braid

noncomputable section

namespace Checks.GeometricBraid

/-- Two paths that run along one curve, between the same two times, are homotopic. -/
theorem homotopic_of_comp {X : Type*} [TopologicalSpace X] {x y : X} {m : ℝ → X}
    (hm : Continuous m) {p q : Path x y} {f g : I → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ t, p t = m (f t)) (hq : ∀ t, q t = m (g t)) (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    p.Homotopic q := by
  refine ⟨{
    toFun := fun z => m (f z.2 + (z.1 : ℝ) * (g z.2 - f z.2))
    continuous_toFun := hm.comp ((hf.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((hg.comp continuous_snd).sub (hf.comp continuous_snd))))
    map_zero_left := fun t => by simpa using (hp t).symm
    map_one_left := fun t => by simpa using (hq t).symm
    prop' := fun s t ht => ?_ }⟩
  rcases ht with rfl | rfl
  · show m (f 0 + (s : ℝ) * (g 0 - f 0)) = p 0
    rw [← h0, sub_self, mul_zero, add_zero, hp]
  · show m (f 1 + (s : ℝ) * (g 1 - f 1)) = p 1
    rw [← h1, sub_self, mul_zero, add_zero, hp]

/-- The reflection of the plane in the real line, followed by the translation by `1`. -/
def place (z : ℂ) : ℂ := starRingEnd ℂ z + 1

/-- The reflection followed by the translation is continuous. -/
theorem continuous_place : Continuous place := Complex.continuous_conj.add continuous_const

/-- The reflection followed by the translation is injective. -/
theorem place_injective : Injective place := fun _ _ h =>
  (starRingEnd ℂ).injective (add_right_cancel h)

/-- The point `k` is brought to `k + 1`. -/
theorem place_natCast (k : ℕ) : place (k : ℂ) = (k : ℂ) + 1 := by
  rw [place, map_natCast]

variable {n : ℕ}

/-- The configuration of the strands of a word at a depth. -/
def wordMotion (w : List (Fin (n - 1) × Bool)) (t : ℝ) : UnorderedConfigurationSpace (Fin n) ℂ :=
  mk ⟨fun k => place (strand w k t), place_injective.comp (strand_injective w t)⟩

/-- The configurations of the strands of a word depend continuously on the depth. -/
theorem continuous_wordMotion (w : List (Fin (n - 1) × Bool)) : Continuous (wordMotion w) :=
  continuous_mk.comp (continuous_tuple fun k =>
    continuous_place.comp (contDiff_strand w k).continuous)

/-- A configuration of as many points as the base point, all of them among its points, is the base
point. -/
theorem mk_eq_base {w : TopCat.configurationSpace (Fin n) ℂ}
    (h : ∀ k, ∃ j : Fin n, w.1 k = ((j : ℕ) : ℂ) + 1) : mk w = planeBase n :=
  mk_eq_of_forall_mem fun k => let ⟨j, hj⟩ := h k; ⟨j, hj.symm⟩

/-- The loop of configurations that the strands of a word run through. -/
def wordLoop (w : List (Fin (n - 1) × Bool)) : Path (planeBase n) (planeBase n) where
  toFun t := wordMotion w (w.length * t)
  continuous_toFun := (continuous_wordMotion w).comp (continuous_const.mul continuous_subtype_val)
  source' := mk_eq_base fun k => ⟨k, by simp [place_natCast]⟩
  target' := mk_eq_base fun k => ⟨strandPerm w k, by simp [strand_length, place_natCast]⟩

/-- From depth `1` on, the configurations of `a :: w` are those of `w`, one unit lower. -/
theorem wordMotion_cons (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) {t : ℝ}
    (ht : 1 ≤ t) : wordMotion (a :: w) t = wordMotion w (t - 1) :=
  (mk_eq_mk_iff.2 ⟨BraidGroup.adjSwap n a.1, funext fun k => by
    simp [strand_cons_of_one_le a w k ht]⟩).symm

/-- The loop of `a :: w` is the loop of the letter `a` followed by that of `w`. -/
theorem homotopic_wordLoop_cons (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    (wordLoop (a :: w)).Homotopic ((wordLoop [a]).trans (wordLoop w)) := by
  have hl : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  refine homotopic_of_comp (continuous_wordMotion (a :: w))
    (f := fun t => (a :: w).length * (t : ℝ))
    (g := fun t => min (2 * (t : ℝ)) 1 + w.length * max (2 * (t : ℝ) - 1) 0)
    (by fun_prop) (by fun_prop) (fun t => rfl) (fun t => ?_) (by simp) ?_
  · rw [Path.trans_apply]
    split_ifs with ht
    · show wordMotion [a] (([a].length : ℝ) * (2 * t)) = _
      rw [min_eq_left (by linarith), max_eq_right (by linarith), mul_zero, add_zero,
        List.length_singleton, Nat.cast_one, one_mul]
      refine congrArg mk (Subtype.ext (funext fun k => congrArg place ?_))
      rw [strand_cons_of_le a [] k (by linarith), strand_cons_of_le a w k (by linarith)]
    · have ht' : 1 / 2 < (t : ℝ) := not_le.1 ht
      show wordMotion w ((w.length : ℝ) * (2 * t - 1)) = _
      rw [min_eq_right (by linarith), max_eq_left (by linarith),
        wordMotion_cons a w (by nlinarith), add_sub_cancel_left]
  · simp only [Icc.coe_one, List.length_cons]
    norm_num
    ring

/-- During a letter the configurations are those of a half turn: counterclockwise for a generator,
clockwise for its inverse. -/
theorem wordMotion_singleton (a : Fin (n - 1) × Bool) {t : ℝ} (ht : t ≤ 1) :
    wordMotion [a] t = mk ⟨halfTwistPoints a.1 (bif a.2 then Real.smoothTransition t else
      -Real.smoothTransition t), halfTwistPoints_injective a.1 _⟩ := by
  have hexp : ∀ θ : ℝ, starRingEnd ℂ (Complex.exp (θ * Complex.I)) =
      Complex.exp (-θ * Complex.I) := fun θ => by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]
  have hangle : ∀ b : Bool, (-(turnAngle b t : ℂ)) * Complex.I =
      Real.pi * ((bif b then Real.smoothTransition t else -Real.smoothTransition t : ℝ) : ℂ) *
        Complex.I := fun b => by
    cases b <;> simp [turnAngle]
  refine congrArg mk (Subtype.ext (funext fun k => ?_))
  show place (strand [a] k t) = halfTwistPoints a.1 _ k
  rw [strand_cons_of_le a [] k ht, halfTurn, halfTwistPoints, ← hangle]
  split_ifs <;> simp [place, slot, hexp, map_ofNat] <;> ring

/-- The configuration of a half turn does not change when the points turn half a turn further. -/
theorem mk_halfTwistPoints_add_one (i : Fin (n - 1)) (t : ℝ) :
    (mk ⟨halfTwistPoints i (t + 1), halfTwistPoints_injective i _⟩ :
      UnorderedConfigurationSpace (Fin n) ℂ) =
      mk ⟨halfTwistPoints i t, halfTwistPoints_injective i t⟩ := by
  have hexp : Complex.exp (Real.pi * (t + 1 : ℝ) * Complex.I) =
      -Complex.exp (Real.pi * t * Complex.I) := by
    rw [show (Real.pi * (t + 1 : ℝ) * Complex.I : ℂ) =
      Real.pi * t * Complex.I + Real.pi * Complex.I by push_cast; ring, Complex.exp_add,
      Complex.exp_pi_mul_I, mul_neg_one]
  refine mk_eq_mk_iff.2 ⟨BraidGroup.adjSwap n i, funext fun k => ?_⟩
  simp only [comp_apply, halfTwistPoints, hexp]
  by_cases hk : k.val = i.val
  · rw [adjSwap_val_left i hk, if_pos hk, if_neg (Nat.succ_ne_self _), if_pos rfl]
    ring
  · by_cases hk' : k.val = i.val + 1
    · rw [adjSwap_val_right i hk', if_neg hk, if_pos hk', if_pos rfl]
      ring
    · rw [adjSwap_val_other i hk hk', if_neg hk, if_neg hk', if_neg hk, if_neg hk']

/-- The configurations of a half turn depend continuously on the time. -/
theorem continuous_mk_halfTwistPoints (i : Fin (n - 1)) : Continuous fun t : ℝ =>
    (mk ⟨halfTwistPoints i t, halfTwistPoints_injective i t⟩ :
      UnorderedConfigurationSpace (Fin n) ℂ) :=
  continuous_mk.comp (continuous_tuple fun k => by
    show Continuous fun t : ℝ => halfTwistPoints i t k
    unfold halfTwistPoints
    split_ifs <;> fun_prop)

/-- The loop of a generator is the half twist. -/
theorem homotopic_wordLoop_true (i : Fin (n - 1)) :
    (wordLoop [(i, true)]).Homotopic (halfTwistLoop i) := by
  refine homotopic_of_comp (continuous_mk_halfTwistPoints i)
    (f := fun t => Real.smoothTransition t) (g := fun t => t)
    (Real.smoothTransition.continuous.comp continuous_subtype_val) continuous_subtype_val
    (fun t => ?_) (fun t => rfl) (by simp) (by simp)
  show wordMotion [(i, true)] (([(i, true)].length : ℝ) * t) = _
  rw [List.length_singleton, Nat.cast_one, one_mul, wordMotion_singleton _ t.2.2]
  rfl

/-- The loop of the inverse of a generator is the half twist run backwards. -/
theorem homotopic_wordLoop_false (i : Fin (n - 1)) :
    (wordLoop [(i, false)]).Homotopic (halfTwistLoop i).symm := by
  refine homotopic_of_comp (continuous_mk_halfTwistPoints i)
    (f := fun t => -Real.smoothTransition t + 1) (g := fun t => 1 - t)
    ((Real.smoothTransition.continuous.comp continuous_subtype_val).neg.add continuous_const)
    (continuous_const.sub continuous_subtype_val)
    (fun t => ?_) (fun t => rfl) (by simp) (by simp)
  show wordMotion [(i, false)] (([(i, false)].length : ℝ) * t) = _
  rw [List.length_singleton, Nat.cast_one, one_mul, wordMotion_singleton _ t.2.2,
    mk_halfTwistPoints_add_one]
  rfl

/-- **The class of the strands of a word.** An isomorphism of the braid group with the fundamental
group of the unordered configurations, the left factor of a product of loops run first, sends the
braid of every word to the class of the loop of its strands. -/
theorem exists_hom_wordLoop (n : ℕ) : ∃ φ : BraidGroup n →* ConfigBraidGroup n, Bijective φ ∧
    ∀ w : List (Fin (n - 1) × Bool), φ (BraidGroup.mk n (FreeGroup.mk w)) =
      op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (wordLoop w))) := by
  obtain ⟨φ, hφ, hσ⟩ : ∃ φ : BraidGroup n →* ConfigBraidGroup n, Bijective φ ∧
      ∀ i : Fin (n - 1), φ (BraidGroup.σ i) = halfTwistClass i := by
    obtain ⟨φ, hφ, -, hσ⟩ := exists_hom_bijective_natTuple n
    refine ⟨φ, hφ, fun i => hσ i (halfTwistLoop i) fun t =>
      ⟨⟨halfTwistPoints i t, halfTwistPoints_injective i t⟩, rfl, fun k => ?_⟩⟩
    show halfTwistPoints i t k = _
    rw [halfTwistPoints, halfTurnPoint, slot, slot]
    split_ifs <;> ring
  refine ⟨φ, hφ, fun w => ?_⟩
  induction w with
  | nil =>
    have h : (wordLoop ([] : List (Fin (n - 1) × Bool))).Homotopic (Path.refl _) :=
      homotopic_of_comp (continuous_wordMotion []) (f := fun _ => 0) (g := fun _ => 0)
        continuous_const continuous_const (fun t => by simp [wordLoop])
        (fun t => (mk_eq_base fun k => ⟨k, by simp [place_natCast]⟩).symm) rfl rfl
    rw [Path.Homotopic.Quotient.eq.2 h]
    exact map_one φ
  | cons a w ih =>
    have ha : φ (BraidGroup.mk n (FreeGroup.mk [a])) =
        op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (wordLoop [a]))) := by
      obtain ⟨i, b⟩ := a
      cases b
      · rw [Path.Homotopic.Quotient.eq.2 (homotopic_wordLoop_false i)]
        have hinv : (FreeGroup.mk [(i, false)] : FreeGroup (Fin (n - 1))) =
          (FreeGroup.of i)⁻¹ := rfl
        rw [hinv, map_inv, map_inv]
        exact congrArg Inv.inv (hσ i)
      · rw [Path.Homotopic.Quotient.eq.2 (homotopic_wordLoop_true i)]
        exact hσ i
    have hmul : (FreeGroup.mk (a :: w) : FreeGroup (Fin (n - 1))) =
        FreeGroup.mk [a] * FreeGroup.mk w := rfl
    rw [hmul, map_mul, map_mul, ha, ih, Path.Homotopic.Quotient.eq.2 (homotopic_wordLoop_cons a w)]
    rfl

end Checks.GeometricBraid
