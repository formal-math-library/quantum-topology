/-
Diagrams below which a block stands in front, up to what is killed above.
-/
import Canon.FoamCategories.Webster.Proofs.RedKLR.BlockRotation

/-!
# Diagrams with a block in front below, on the shuffles of the other strands

Below let a block of weight `ν'` stand first and then the colours `v`, above a left part that kills
the sequences which begin with a colour of the block, and a right part. Up to what is killed such
diagrams are, uniquely, combinations of juxtapositions over the rotations by the shuffles of `v`,
and a diagram of the block below multiplies the coefficients on the right part. So as a module
over the block they are a sum, over these shuffles and a basis of the left part, of the diagrams
of the right part above the block with straight strands.

## Main definitions

* `FloerLinks.Webster.RedKLR.rotatedSum`: the combination over the rotations.

## Main results

* `FloerLinks.Webster.RedKLR.exists_rotatedSum_sub_mem`: every diagram is such a combination.
* `FloerLinks.Webster.RedKLR.map_mkQ_eq_zero_of_rotatedSum_mem`: uniqueness.
* `FloerLinks.Webster.RedKLR.rotatedSum_mul_frontLift_sub_mem`: the action of the block.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.KLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {ν ν' μ : I →₀ ℕ}

/-- Killing more keeps what is killed. -/
theorem juxtaposeKilled_mono {X X' : Submodule k (KLRAlgebra P ν)}
    {Y Y' : Submodule k (KLRAlgebra P ν')} (hX : X ≤ X') (hY : Y ≤ Y') :
    juxtaposeKilled X Y ≤ juxtaposeKilled X' Y' := by
  refine Submodule.span_mono fun y hy => ?_
  obtain ⟨c, r, hc, rfl⟩ := hy
  refine ⟨c, r, ?_, rfl⟩
  have e : TensorProduct.map (Submodule.factor hX) (Submodule.factor hY) ∘ₗ
      TensorProduct.map X.mkQ Y.mkQ = TensorProduct.map X'.mkQ Y'.mkQ :=
    TensorProduct.ext' fun p q => by simp
  rw [← e, LinearMap.comp_apply, hc, map_zero]

variable (P ν ν') in
/-- The two-sided ideal of the sequences that begin with a colour of the block. -/
def blockHeaded : Submodule k (KLRAlgebra P ν) :=
  Submodule.span k {y | ∃ (u : Canon.KLR.Seq ν) (i : I) (r r' : KLRAlgebra P ν),
    ν' i ≠ 0 ∧ u.1.head? = some i ∧ y = r * e P u * r'}

/-- It contains what the rotation needs. -/
theorem mul_e_mem_blockHeaded (u : Canon.KLR.Seq ν) (i : I) (hi : ν' i ≠ 0)
    (hu : u.1.head? = some i) (r : KLRAlgebra P ν) : r * e P u ∈ blockHeaded P ν ν' :=
  Submodule.subset_span ⟨u, i, r, 1, hi, hu, (mul_one _).symm⟩

/-- It is stable on the left. -/
theorem mul_mem_blockHeaded (a : KLRAlgebra P ν) {y : KLRAlgebra P ν}
    (hy : y ∈ blockHeaded P ν ν') : a * y ∈ blockHeaded P ν ν' := by
  induction hy using Submodule.span_induction with
  | zero => simp
  | add p q _ _ hp hq => rw [mul_add]; exact add_mem hp hq
  | smul c p _ hp => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hp
  | mem y hy =>
    obtain ⟨u, i, r, r', hi, hu, rfl⟩ := hy
    exact Submodule.subset_span ⟨u, i, a * r, r', hi, hu, by simp only [mul_assoc]⟩

/-- It lies in every right ideal that kills these sequences. -/
theorem blockHeaded_le {X : Submodule k (KLRAlgebra P ν)} (hX : ∀ x ∈ X, ∀ r, x * r ∈ X)
    (hJ : ∀ (u : Canon.KLR.Seq ν) (i : I), ν' i ≠ 0 → u.1.head? = some i → ∀ r, r * e P u ∈ X) :
    blockHeaded P ν ν' ≤ X :=
  Submodule.span_le.2 fun _ ⟨u, i, r, r', hi, hu, h⟩ => h ▸ hX _ (hJ u i hi hu r) r'

/-- Juxtapositions keep what is killed in a two-sided ideal of the left part. -/
theorem juxtapose_mul_mem_blockHeaded (c : KLRAlgebra P ν ⊗[k] KLRAlgebra P μ)
    {y : KLRAlgebra P (ν + μ)}
    (hy : y ∈ juxtaposeKilled (blockHeaded P ν ν') (⊥ : Submodule k (KLRAlgebra P μ))) :
    juxtapose P ν μ c * y ∈
      juxtaposeKilled (blockHeaded P ν ν') (⊥ : Submodule k (KLRAlgebra P μ)) := by
  induction hy using Submodule.span_induction with
  | zero => simp
  | add p q _ _ hp hq => rw [mul_add]; exact add_mem hp hq
  | smul a p _ hp => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hp
  | mem y hy =>
    obtain ⟨d, r, hd, rfl⟩ := hy
    refine Submodule.subset_span ⟨c * d, r, ?_, by rw [map_mul, mul_assoc]⟩
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
    | tmul a b =>
      have key : TensorProduct.map (blockHeaded P ν ν').mkQ
            (⊥ : Submodule k (KLRAlgebra P μ)).mkQ ∘ₗ LinearMap.mulLeft k (a ⊗ₜ b) =
          TensorProduct.map
              (Submodule.mapQ _ (blockHeaded P ν ν') (LinearMap.mulLeft k a)
                fun x hx => mul_mem_blockHeaded a hx)
              (Submodule.mapQ ⊥ ⊥ (LinearMap.mulLeft k b) (by simp)) ∘ₗ
            TensorProduct.map (blockHeaded P ν ν').mkQ (⊥ : Submodule k (KLRAlgebra P μ)).mkQ :=
        TensorProduct.ext' fun p q => by simp [Algebra.TensorProduct.tmul_mul_tmul]; rfl
      simpa [hd] using LinearMap.congr_fun key d

variable (v : Canon.KLR.Seq (ν + μ))

/-- The rotation by a shuffle of the other strands, as a shuffle. -/
def rotated (g : Shuffle ν μ v) (t : Canon.KLR.Seq ν') : Shuffle ν (ν' + μ) (frontSeq t v) :=
  ⟨rotateShuffle ν' g.1, by
    rw [rotateShuffle, List.length_append, List.length_replicate, g.2.1, size_add, size_add,
      size_add]
    omega, by
    rw [rotateShuffle, ← t.length_eq,
      show (frontSeq (ν := ν) t v).1 = t.1 ++ v.1 from rfl,
      (leftPart_rightPart_rotateShuffle t.1 v.1 g.1).1]
    exact g.2.2⟩

/-- The colours on the left of a rotation. -/
theorem rotated_leftSeq (g : Shuffle ν μ v) (t : Canon.KLR.Seq ν') :
    (rotated v g t).leftSeq = g.leftSeq := Seq.ext <| by
  show leftPart (rotateShuffle ν' g.1) (t.1 ++ v.1) = leftPart g.1 v.1
  rw [rotateShuffle, ← t.length_eq]
  exact (leftPart_rightPart_rotateShuffle t.1 v.1 g.1).1

/-- The colours on the right of a rotation. -/
theorem rotated_rightSeq (g : Shuffle ν μ v) (t : Canon.KLR.Seq ν') :
    (rotated v g t).rightSeq = t.append g.rightSeq := Seq.ext <| by
  show rightPart (rotateShuffle ν' g.1) (t.1 ++ v.1) = t.1 ++ rightPart g.1 v.1
  rw [rotateShuffle, ← t.length_eq]
  exact (leftPart_rightPart_rotateShuffle t.1 v.1 g.1).2

/-- A shuffle of the other strands has as many strands to the left as the left part. -/
theorem count_true_of_shuffle (g : Shuffle ν μ v) : g.1.count true = size ν := by
  rw [← g.leftSeq.length_eq]
  exact (length_leftPart g.length_eq).symm

variable (P ν') in
/-- The diagrams from the block in front of `v`. -/
def frontColumn : KLRAlgebra P (ν + (ν' + μ)) := ∑ t : Canon.KLR.Seq ν', e P (frontSeq t v)

/-- The column commutes with the diagrams of the block. -/
theorem frontLift_mul_frontColumn (d : KLRAlgebra P ν') :
    frontLift P ν ν' μ d * frontColumn P ν' v = frontColumn P ν' v * frontLift P ν ν' μ d := by
  have h : frontColumn P ν' v = weightCast P (add_left_comm ν' ν μ)
      (juxtapose P ν' (ν + μ) (1 ⊗ₜ e P v)) := by
    rw [← sum_e (P := P) (ν := ν'), TensorProduct.sum_tmul, map_sum, map_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [juxtapose_e, weightCast_e]; rfl
  show weightCast P _ (juxtapose P ν' (ν + μ) (d ⊗ₜ 1)) * _ =
    _ * weightCast P _ (juxtapose P ν' (ν + μ) (d ⊗ₜ 1))
  rw [h, ← map_mul, ← map_mul, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul, mul_one]

variable (P) in
/-- The block in front of straight strands on the right above. -/
def blockBeside (g : Shuffle ν μ v) : KLRAlgebra P (ν' + μ) :=
  juxtapose P ν' μ (1 ⊗ₜ e P g.rightSeq)

/-- The combination of juxtapositions over the rotations. -/
def rotatedSum (c : Shuffle ν μ v → KLRAlgebra P ν ⊗[k] KLRAlgebra P (ν' + μ)) :
    KLRAlgebra P (ν + (ν' + μ)) :=
  ∑ g, juxtapose P ν (ν' + μ) (c g * e P g.leftSeq ⊗ₜ blockBeside P v g) *
    (crossingWord P _ (shuffleLetters 0 (rotateShuffle ν' g.1)) * frontColumn P ν' v)

variable {v}

/-- One sequence of the block in a rotation. -/
theorem juxtapose_mul_rotated (c : KLRAlgebra P ν ⊗[k] KLRAlgebra P (ν' + μ))
    (g : Shuffle ν μ v) (t : Canon.KLR.Seq ν') :
    juxtapose P ν (ν' + μ) (c * e P g.leftSeq ⊗ₜ blockBeside P v g) *
        (crossingWord P _ (shuffleLetters 0 (rotated v g t).1) * e P (frontSeq t v)) =
      juxtapose P ν (ν' + μ) (c * e P (rotated v g t).leftSeq ⊗ₜ e P (rotated v g t).rightSeq) *
        (crossingWord P _ (shuffleLetters 0 (rotated v g t).1) * e P (frontSeq t v)) := by
  rw [crossingWord_mul_e]
  have hw : wordSeq (shuffleLetters 0 (rotated v g t).1) (frontSeq t v) =
      (rotated v g t).leftSeq.append (rotated v g t).rightSeq := Seq.ext (by
    have := (crossingWord_shuffleLetters_mem_degreePiece P (rotated v g t).1
      (frontSeq (ν := ν) t v).1 [] _ (rotated v g t).length_eq rfl).1
    simpa [Shuffle.leftSeq, Shuffle.rightSeq] using this)
  rw [hw, ← mul_assoc, ← mul_assoc, ← juxtapose_e, ← map_mul, ← map_mul, rotated_leftSeq,
    rotated_rightSeq, blockBeside, ← sum_e (P := P) (ν := ν'), TensorProduct.sum_tmul, map_sum,
    TensorProduct.tmul_sum, Finset.mul_sum, Finset.sum_mul, ← juxtapose_e (P := P) (ν := ν'),
    Finset.sum_eq_single t (fun t' _ ht => ?_) (fun h => absurd (Finset.mem_univ t) h)]
  · simp only [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, e_mul_self, juxtapose_e]
    rw [e_mul_of_ne P fun e' => ht (Seq.append_injective e').1]
    simp

variable {X : Submodule k (KLRAlgebra P ν)} {Y : Submodule k (KLRAlgebra P (ν' + μ))}
  (hX : ∀ x ∈ X, ∀ r, x * r ∈ X)
  (hJ : ∀ (u : Canon.KLR.Seq ν) (i : I), ν' i ≠ 0 → u.1.head? = some i → ∀ r, r * e P u ∈ X)

include hJ in
/-- **Every diagram with the block in front is a combination over the rotations.** -/
theorem exists_rotatedSum_sub_mem (r : KLRAlgebra P (ν + (ν' + μ))) :
    ∃ c, concatUnit P ν (ν' + μ) * r * frontColumn P ν' v - rotatedSum v c ∈
      juxtaposeKilled X Y := by
  choose c hc using fun t => exists_shuffle_sum (P := P) (frontSeq (ν := ν) t v) r
  let c' : Shuffle ν μ v → KLRAlgebra P ν ⊗[k] KLRAlgebra P (ν' + μ) := fun g =>
    ∑ t, c t (rotated v g t) *
      e P (rotated v g t).leftSeq ⊗ₜ e P (rotated v g t).rightSeq
  refine ⟨c', ?_⟩
  have hsum : rotatedSum v c' = ∑ t, ∑ g, juxtapose P ν (ν' + μ)
      (c t (rotated v g t) * e P (rotated v g t).leftSeq ⊗ₜ e P (rotated v g t).rightSeq) *
        (crossingWord P _ (shuffleLetters 0 (rotated v g t).1) * e P (frontSeq t v)) := by
    rw [rotatedSum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [frontColumn, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show rotateShuffle ν' g.1 = (rotated v g t).1 from rfl, juxtapose_mul_rotated]
    refine congrArg (fun z => juxtapose P ν (ν' + μ) z * _) ?_
    simp only [c', Finset.sum_mul]
    rw [Finset.sum_eq_single t]
    · rw [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, e_mul_self, e_mul_self]
    · intro t' _ ht
      rw [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, rotated_rightSeq, rotated_rightSeq,
        e_mul_of_ne P fun e' => ht (Seq.append_injective e').1]
      simp
    · simp
  rw [hsum, frontColumn, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun t _ => ?_
  have hinj : Function.Injective fun g : Shuffle ν μ v => rotated v g t := fun g g' e' =>
    Subtype.ext (List.append_cancel_left (congrArg Subtype.val e'))
  rw [hc t, ← Finset.sum_sdiff
      (Finset.subset_univ (Finset.univ.image fun g : Shuffle ν μ v => rotated v g t)),
    Finset.sum_image fun a _ b _ e' => hinj e', add_sub_cancel_right]
  refine sum_mem fun f hf => juxtaposeKilled_mono le_rfl bot_le
    (juxtapose_mul_crossingWord_mem_killed hJ (frontSeq_take t v) _
      ⟨f.2.1, by rw [← f.leftSeq.length_eq]; exact (length_leftPart f.length_eq).symm⟩ ?_)
  by_contra ht
  refine (Finset.mem_sdiff.1 hf).2 (Finset.mem_image.2 ?_)
  have hfl : f.1.take (size ν') = List.replicate (size ν') false := List.eq_replicate_iff.2
    ⟨by rw [List.length_take, f.2.1, size_add, size_add]; omega,
      fun x hx => by cases x <;> simp_all⟩
  have hf' : rotateShuffle ν' (f.1.drop (size ν')) = f.1 := by
    rw [rotateShuffle, ← hfl, List.take_append_drop]
  refine ⟨⟨f.1.drop (size ν'),
    by rw [List.length_drop, f.2.1, size_add, size_add, size_add]; omega, ?_⟩,
    Finset.mem_univ _, Subtype.ext hf'⟩
  rw [← (leftPart_rightPart_rotateShuffle t.1 v.1 (f.1.drop (size ν'))).1, t.length_eq,
    ← rotateShuffle, hf']
  exact f.2.2

include hX in
/-- **The combination is unique up to what is killed.** -/
theorem map_mkQ_eq_zero_of_rotatedSum_mem (hY : ∀ y ∈ Y, ∀ b, y * b ∈ Y)
    (c : Shuffle ν μ v → KLRAlgebra P ν ⊗[k] KLRAlgebra P (ν' + μ))
    (h : rotatedSum v c ∈ juxtaposeKilled X Y) (g : Shuffle ν μ v) :
    TensorProduct.map X.mkQ Y.mkQ (c g * e P g.leftSeq ⊗ₜ blockBeside P v g) = 0 := by
  rw [blockBeside, ← sum_e (P := P) (ν := ν'), TensorProduct.sum_tmul, map_sum,
    TensorProduct.tmul_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [juxtapose_e, ← rotated_rightSeq v g t, ← rotated_leftSeq v g t]
  let C : Shuffle ν (ν' + μ) (frontSeq t v) → KLRAlgebra P ν ⊗[k] KLRAlgebra P (ν' + μ) :=
    fun f => ∑ g' : Shuffle ν μ v, if rotated v g' t = f then c g' else 0
  have hC : ∀ g', C (rotated v g' t) = c g' := fun g' => by
    simp only [C]
    rw [Finset.sum_eq_single g']
    · simp
    · intro g'' _ hne
      exact if_neg fun e' => hne (Subtype.ext (List.append_cancel_left (congrArg Subtype.val e')))
    · simp
  rw [← hC g]
  refine map_mkQ_eq_zero_of_mem (frontSeq t v) hX hY C ?_ _
  have h' := mul_mem_juxtaposeKilled _ _ h (e P (frontSeq t v))
  convert h' using 1
  rw [rotatedSum, Finset.sum_mul]
  have hE : frontColumn P ν' v * e P (frontSeq (ν := ν) t v) = e P (frontSeq t v) := by
    rw [frontColumn, Finset.sum_mul, Finset.sum_eq_single t]
    · exact e_mul_self P _
    · exact fun t' _ ht => e_mul_of_ne P fun e' => ht (frontSeq_injective e').1
    · simp
  simp only [C, Finset.sum_mul, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [Finset.sum_eq_single (rotated v g' t)]
  · rw [if_pos rfl, ← juxtapose_mul_rotated, mul_assoc, mul_assoc, hE]
    rfl
  · intro f _ hf
    rw [if_neg (Ne.symm hf)]
    simp
  · simp

include hX hJ in
/-- **A diagram of the block below multiplies the coefficients on the right part.** -/
theorem rotatedSum_mul_frontLift_sub_mem
    (c : Shuffle ν μ v → KLRAlgebra P ν ⊗[k] KLRAlgebra P (ν' + μ)) (d : KLRAlgebra P ν') :
    rotatedSum v c * frontLift P ν ν' μ d -
        rotatedSum v (fun g => c g * (1 : KLRAlgebra P ν) ⊗ₜ juxtapose P ν' μ (d ⊗ₜ 1)) ∈
      juxtaposeKilled X Y := by
  refine juxtaposeKilled_mono (blockHeaded_le hX hJ) bot_le ?_
  rw [rotatedSum, rotatedSum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine sum_mem fun g _ => ?_
  have hcol : crossingWord P _ (shuffleLetters 0 (rotateShuffle ν' g.1)) * frontColumn P ν' v *
      frontLift P ν ν' μ d = ∑ t, crossingWord P _ (shuffleLetters 0 (rotateShuffle ν' g.1)) *
        frontLift P ν ν' μ d * e P (frontSeq t v) := by
    rw [mul_assoc, ← frontLift_mul_frontColumn, ← mul_assoc, frontColumn, Finset.mul_sum]
  have hcomm : (e P g.leftSeq ⊗ₜ[k] blockBeside P v g) *
      ((1 : KLRAlgebra P ν) ⊗ₜ juxtapose P ν' μ (d ⊗ₜ 1)) =
      (1 : KLRAlgebra P ν) ⊗ₜ juxtapose P ν' μ (d ⊗ₜ 1) * e P g.leftSeq ⊗ₜ blockBeside P v g := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, blockBeside, ← map_mul, one_mul, mul_one]
  have h := juxtapose_mul_mem_blockHeaded (c g * e P g.leftSeq ⊗ₜ blockBeside P v g)
    (sum_mem (t := Finset.univ) fun t _ => rotate_frontLift_sub_mem
      (fun u i hi hu r => mul_e_mem_blockHeaded (ν' := ν') u i hi hu r)
      g.2.1 (count_true_of_shuffle v g) d t v)
  convert h using 1
  rw [Finset.sum_sub_distrib, mul_sub, mul_assoc (juxtapose P ν (ν' + μ) _), hcol]
  refine congrArg₂ (· - ·) ?_ ?_
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [← mul_assoc, juxtapose_mul_concatUnit]
  · rw [← Finset.mul_sum, ← Finset.mul_sum, ← frontColumn, ← mul_assoc _ (juxtapose P ν _ _),
      ← map_mul, mul_assoc (c g) _ (_ ⊗ₜ _), ← hcomm, ← mul_assoc (c g)]
    simp only [← mul_assoc, juxtapose_mul_concatUnit]

end FloerLinks.Webster.RedKLR

end
