/-
Two insertions in separate places.
-/
import Canon.Lemmas.FieldTheory.BV.Insertion.Basic
import Canon.Lemmas.FieldTheory.BV.Tensor

/-!
# Two insertions in separate places

For operators `B` with `k` and `B'` with `a` arguments, `separateArray B B' u` has the value of
`B'` in the first place, that of `B` in the second and the other places after them.  Exchanging
two insertions, their arguments and their places costs the sign of the product of their degrees.

## Main results

* `BVTheory.reindex_frontFlip_apply`
* `BVTheory.IsInsertion.separateArray_flip`: the exchange.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ}

/-- Changing the length of the first block of appended tuples. -/
theorem append_comp_cast {A : Type*} {a b c : ℕ} (h : a = b) (f : Fin b → A) (g : Fin c → A) :
    Fin.append f g ∘ Fin.cast (congrArg (· + c) h) = Fin.append (f ∘ Fin.cast h) g := by
  subst h
  rfl

/-- The equality of lengths that carries the place of an operator in front of `a` others. -/
theorem one_add_add_eq (a c : ℕ) : 1 + (a + c) = a + (1 + c) := by omega

/-- The permutation of `a + (1 + c)` places that puts the first one behind the `a` after it. -/
def frontFlip (a c : ℕ) : Equiv.Perm (Fin (a + (1 + c))) :=
  (finCongr (Nat.add_assoc a 1 c)).permCongr (blockPerm (flipPerm 1 a) 1)

/-- The place that the first one goes to. -/
theorem frontFlip_apply_zero (a c : ℕ) :
    frontFlip a c (Fin.cast (one_add_add_eq a c) (Fin.castAdd (a + c) 0)) =
      Fin.natAdd a (Fin.castAdd c 0) := by
  have e : (finCongr (Nat.add_assoc a 1 c)).symm (Fin.cast (one_add_add_eq a c)
      (Fin.castAdd (a + c) 0)) = Fin.castAdd c (Fin.cast (Nat.add_comm 1 a) (Fin.castAdd a 0)) :=
    rfl
  rw [frontFlip, Equiv.permCongr_apply, e, blockPerm_castAdd, flipPerm_cast_castAdd]
  rfl

/-- An array with the first place put behind the next `a`, at a tuple. -/
theorem reindex_frontFlip_apply {a c : ℕ} (v : Kernel E (1 + (a + c))) (x : Fin a → M)
    (z : Fin 1 → M) (r : Fin c → M) (α : Fin a → Fin E.size) (γ : Fin 1 → Fin E.size)
    (δ : Fin c → Fin E.size) :
    reindex (frontFlip a c) (castKernel (one_add_add_eq a c) v) (Fin.append x (Fin.append z r))
        (Fin.append α (Fin.append γ δ)) =
      (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree γ) *
        v (Fin.append z (Fin.append x r)) (Fin.append γ (Fin.append α δ)) := by
  let v' : Kernel E (1 + a) := fun p μ =>
    v (Fin.append p r ∘ Fin.cast (Nat.add_assoc 1 a c).symm)
      (Fin.append μ δ ∘ Fin.cast (Nat.add_assoc 1 a c).symm)
  have e1 : castKernel (one_add_add_eq a c) v = castKernel (Nat.add_assoc a 1 c)
      (castKernel (show 1 + (a + c) = a + 1 + c by omega) v) := rfl
  rw [frontFlip, e1, reindex_castKernel]
  set w := castKernel (show 1 + (a + c) = a + 1 + c by omega) v
  have hc : ∀ {j : ℕ} (f : Fin (1 + a + c) → Fin j),
      f ∘ Fin.cast (Nat.add_assoc 1 a c).symm ∘ Fin.cast (Nat.add_assoc 1 a c) = f := fun f => rfl
  calc castKernel (Nat.add_assoc a 1 c) (reindex (blockPerm (flipPerm 1 a) 1) w)
        (Fin.append x (Fin.append z r)) (Fin.append α (Fin.append γ δ))
      = reindex (blockPerm (flipPerm 1 a) 1) w (Fin.append (Fin.append x z) r)
          (Fin.append (Fin.append α γ) δ) := by
        simp only [castKernel, Fin.append_assoc]
    _ = reindex (flipPerm 1 a) (castKernel (Nat.add_comm 1 a) v') (Fin.append x z)
          (Fin.append α γ) := by
        have hM : ∀ f : Fin (a + 1) → M, Fin.append f r ∘
            Fin.cast (show 1 + (a + c) = a + 1 + c by omega) =
              Fin.append (f ∘ Fin.cast (Nat.add_comm 1 a)) r ∘
                Fin.cast (Nat.add_assoc 1 a c).symm := fun f => by
          rw [← append_comp_cast (Nat.add_comm 1 a)]
          rfl
        have hE : ∀ f : Fin (a + 1) → Fin E.size, Fin.append f δ ∘
            Fin.cast (show 1 + (a + c) = a + 1 + c by omega) =
              Fin.append (f ∘ Fin.cast (Nat.add_comm 1 a)) δ ∘
                Fin.cast (Nat.add_assoc 1 a c).symm := fun f => by
          rw [← append_comp_cast (Nat.add_comm 1 a)]
          rfl
        simp only [reindex, castKernel, w, v', append_comp_blockPerm, koszulSign_blockPerm,
          koszulSign_one, mul_one, Equiv.Perm.coe_one, Function.comp_id, hM, hE]
    _ = (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree γ) * v' (Fin.append z x) (Fin.append γ α) :=
        reindex_flipPerm_apply v' z x γ α
    _ = _ := by
        simp only [v', Fin.append_assoc]
        rfl

/-- The array of two operators in separate places: `B'` on the `a` places after those of `B`. -/
def separateArray {a c : ℕ} (B : MultiOp E k) (B' : MultiOp E a) (u : Kernel E (k + a + c)) :
    Kernel E (1 + (1 + c)) :=
  applyFirst B' (reindex (frontFlip a c)
    (castKernel (one_add_add_eq a c) (applyFirst B (castKernel (Nat.add_assoc k a c) u))))

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The array of two operators in separate places is smooth. -/
theorem IsInsertion.isSmoothKernel_separateArray {a c : ℕ} {B : MultiOp E k} {B' : MultiOp E a}
    {e e' : ℤ} (hB : IsInsertion e B) (hB' : IsInsertion e' B')
    {u : Kernel E (k + a + c)} (hu : IsSmoothKernel u) : IsSmoothKernel (separateArray B B' u) :=
  hB'.isSmoothKernel_applyFirst
    (((hB.isSmoothKernel_applyFirst (hu.castKernel _)).castKernel _).reindex _)

/-- The value of the array of two operators in separate places. -/
theorem IsInsertion.separateArray_apply {a c : ℕ} {B : MultiOp E k} {B' : MultiOp E a}
    {e e' : ℤ} (hB : IsInsertion e B) (hB' : IsInsertion e' B')
    {u : Kernel E (k + a + c)} (hu : IsSmoothKernel u) (y z : Fin 1 → M) (r : Fin c → M)
    (γ γ' : Fin 1 → Fin E.size) (δ : Fin c → Fin E.size) :
    separateArray B B' u (Fin.append y (Fin.append z r)) (Fin.append γ (Fin.append γ' δ)) =
      (-1 : ℝ) ^ ((E.degree (γ 0) - e') * E.degree (γ' 0)) *
        evalFunctional B' (y 0) (γ 0) fun x α => evalFunctional B (z 0) (γ' 0) fun x' α' =>
          firstSlice r δ u (Fin.append x' x) (Fin.append α' α) := by
  have hG := hB'.isDistribution (y 0) (γ 0)
  have hGc := hB'.isCompact_distSupport (y 0) (γ 0)
  have hGd := hB'.isOfDegree (y 0) (γ 0)
  have hF := hB.isDistribution (z 0) (γ' 0)
  have hFc := hB.isCompact_distSupport (z 0) (γ' 0)
  have hs := hu.firstSlice r δ
  have hW : IsSmoothKernel (fun x α => evalFunctional B (z 0) (γ' 0) fun x' α' =>
      firstSlice r δ u (Fin.append x' x) (Fin.append α' α) : Kernel E a) := by
    refine contMDiff_pi_space.2 fun α => ?_
    exact (hF.contMDiff_apply_family hFc (m := 0)
      (fun _ x x' α' => firstSlice r δ u (Fin.append x' x) (Fin.append α' α))
      (contMDiff_pi_space.2 fun α' => (contMDiff_pi_space.1 hs _).comp (contMDiff_append.comp
        (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst))))).comp
      ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contMDiff_id)
  have hv := (((hB.isSmoothKernel_applyFirst (hu.castKernel (Nat.add_assoc k a c))).castKernel
    (one_add_add_eq a c)).reindex (frontFlip a c)).firstSlice (Fin.append z r) (Fin.append γ' δ)
  have hn : ∀ {j : ℕ} (p : Fin 1 → M) (q : Fin j → M), Fin.append p q ∘ Fin.natAdd 1 = q :=
    fun p q => funext fun i => Fin.append_right p q i
  have hn' : ∀ {j : ℕ} (p : Fin 1 → Fin E.size) (q : Fin j → Fin E.size),
      Fin.append p q ∘ Fin.natAdd 1 = q :=
    fun p q => funext fun i => Fin.append_right p q i
  rw [separateArray, applyFirst_eq, hn, hn', Fin.append_left, Fin.append_left,
    ← hG.map_smul _ _ ((isAdmissible_iff hGc).2 hW)]
  refine (onSmooth_apply (fun v => B' v (y 0) (γ 0)) hv).symm.trans ?_
  refine hGd.apply_congr hG hGc hv (hW.const_smul _) fun x α hα => ?_
  simp only [firstSlice, reindex_frontFlip_apply, Pi.smul_apply, smul_eq_mul]
  have hα' : E.wordDegree α = E.degree (γ 0) - e' := by omega
  have hγ' : E.wordDegree γ' = E.degree (γ' 0) := by simp [FieldBundle.wordDegree]
  rw [hα', hγ', applyFirst_eq, hn, hn', Fin.append_left, Fin.append_left,
    evalFunctional, onSmooth_apply _ (contMDiff_pi_space.2 fun α' =>
      (contMDiff_pi_space.1 hs (Fin.append α' α)).comp
        (contMDiff_append.comp (contMDiff_id.prodMk contMDiff_const)) :
      IsSmoothKernel (fun x' α' => u (Fin.append (Fin.append x' x) r)
        (Fin.append (Fin.append α' α) δ) : Kernel E k))]
  refine congrArg (_ * ·) (congrFun (congrFun (congrArg B (funext fun x' => funext fun α' => ?_)) _) _)
  simp only [firstSlice, castKernel, Fin.append_assoc]

/-- **Two operators of degree one in separate places anticommute**: exchanging them with their
arguments is minus the exchange of their places. -/
theorem IsInsertion.separateArray_flip {a c : ℕ} {B : MultiOp E k} {B' : MultiOp E a}
    {e e' : ℤ} (hB : IsInsertion e B) (hB' : IsInsertion e' B')
    {u : Kernel E (k + a + c)} (hu : IsSmoothKernel u) :
    separateArray B' B (reindex (blockPerm (flipPerm k a) 1)
        (castKernel (show k + a + c = a + k + c by omega) u)) =
      (-1 : ℝ) ^ (e * e') • reindex (frontFlip 1 c) (separateArray B B' u) := by
  funext p μ
  obtain ⟨y, p, rfl⟩ : ∃ (y : Fin 1 → M) (q : Fin (1 + c) → M), p = Fin.append y q :=
    ⟨p ∘ Fin.castAdd _, p ∘ Fin.natAdd 1, (Fin.append_castAdd_natAdd (f := p)).symm⟩
  obtain ⟨z, r, rfl⟩ : ∃ (z : Fin 1 → M) (r : Fin c → M), p = Fin.append z r :=
    ⟨p ∘ Fin.castAdd _, p ∘ Fin.natAdd 1, (Fin.append_castAdd_natAdd (f := p)).symm⟩
  obtain ⟨γ, μ, rfl⟩ : ∃ (γ : Fin 1 → Fin E.size) (q : Fin (1 + c) → Fin E.size),
      μ = Fin.append γ q :=
    ⟨μ ∘ Fin.castAdd _, μ ∘ Fin.natAdd 1, (Fin.append_castAdd_natAdd (f := μ)).symm⟩
  obtain ⟨γ', δ, rfl⟩ : ∃ (γ' : Fin 1 → Fin E.size) (δ : Fin c → Fin E.size),
      μ = Fin.append γ' δ :=
    ⟨μ ∘ Fin.castAdd _, μ ∘ Fin.natAdd 1, (Fin.append_castAdd_natAdd (f := μ)).symm⟩
  have hF := hB.isDistribution (y 0) (γ 0)
  have hFc := hB.isCompact_distSupport (y 0) (γ 0)
  have hFd := hB.isOfDegree (y 0) (γ 0)
  have hG := hB'.isDistribution (z 0) (γ' 0)
  have hGc := hB'.isCompact_distSupport (z 0) (γ' 0)
  have hGd := hB'.isOfDegree (z 0) (γ' 0)
  have hs := hu.firstSlice r δ
  have key : ∀ (x' : Fin a → M) (x : Fin k → M) (α' : Fin a → Fin E.size)
      (α : Fin k → Fin E.size),
      firstSlice r δ (reindex (blockPerm (flipPerm k a) 1)
          (castKernel (show k + a + c = a + k + c by omega) u))
          (Fin.append x' x) (Fin.append α' α) =
        (-1 : ℝ) ^ (E.wordDegree α' * E.wordDegree α) *
          firstSlice r δ u (Fin.append x x') (Fin.append α α') := by
    intro x' x α' α
    have hM : Fin.append (Fin.append x' x ∘ flipPerm k a) r ∘
        Fin.cast (show k + a + c = a + k + c by omega) =
        Fin.append ((Fin.append x' x ∘ flipPerm k a) ∘ Fin.cast (Nat.add_comm k a)) r :=
      append_comp_cast (Nat.add_comm k a) _ r
    have hE : Fin.append (Fin.append α' α ∘ flipPerm k a) δ ∘
        Fin.cast (show k + a + c = a + k + c by omega) =
        Fin.append ((Fin.append α' α ∘ flipPerm k a) ∘ Fin.cast (Nat.add_comm k a)) δ :=
      append_comp_cast (Nat.add_comm k a) _ δ
    simp only [firstSlice, reindex, castKernel, append_comp_blockPerm, koszulSign_blockPerm,
      koszulSign_one, mul_one, Equiv.Perm.coe_one, Function.comp_id, hM, hE]
    exact reindex_flipPerm_apply (fun q ν => u (Fin.append q r) (Fin.append ν δ)) x x' α α'
  show _ = (-1 : ℝ) ^ (e * e') * reindex (frontFlip 1 c) (castKernel (one_add_add_eq 1 c)
    (separateArray B B' u)) (Fin.append y (Fin.append z r)) (Fin.append γ (Fin.append γ' δ))
  rw [hB'.separateArray_apply hB ((hu.castKernel _).reindex _), reindex_frontFlip_apply,
    hB.separateArray_apply hB' hu]
  simp only [key]
  have hν : ∀ ν : Fin 1 → Fin E.size, E.wordDegree ν = E.degree (ν 0) := fun ν => by
    simp [FieldBundle.wordDegree]
  have hcomm := tensor_comm hFd hGd hF hFc hG hGc hs
  rw [tensor_flipPerm] at hcomm
  have hL : (evalFunctional B (y 0) (γ 0) fun x α => evalFunctional B' (z 0) (γ' 0) fun x' α' =>
      (-1 : ℝ) ^ (E.wordDegree α' * E.wordDegree α) *
        firstSlice r δ u (Fin.append x x') (Fin.append α α')) =
      tensor (evalFunctional B (y 0) (γ 0)) (evalFunctional B' (z 0) (γ' 0)) (firstSlice r δ u) :=
    congrArg _ (funext fun x => funext fun α => congrArg _ (funext fun x' => funext fun α' => by
      rw [mul_comm (E.wordDegree α') (E.wordDegree α)]))
  rw [hL, hcomm, hν, hν]
  simp only [← mul_assoc, neg_one_zpow_mul]
  refine congrArg (· * _) ?_
  have key : (-1 : ℝ) ^ ((E.degree (γ 0) - e) * E.degree (γ' 0)) =
      (-1 : ℝ) ^ (e * e' + E.degree (γ 0) * E.degree (γ' 0) +
        (E.degree (γ' 0) - e') * E.degree (γ 0) +
        (e - E.degree (γ 0)) * (e' - E.degree (γ' 0))) := by
    refine neg_one_zpow_congr ?_
    push_cast
    generalize (e : ZMod 2) = a
    generalize (e' : ZMod 2) = b
    generalize (E.degree (γ 0) : ZMod 2) = g
    generalize (E.degree (γ' 0) : ZMod 2) = g'
    revert a b g g'
    decide
  refine key.trans (congrArg _ ?_)
  ring

end BVTheory
