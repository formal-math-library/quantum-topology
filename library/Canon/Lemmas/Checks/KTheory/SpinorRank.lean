/-
Modules of spinors are irreducible, and irreducible Clifford modules have their rank.
-/
import Canon.Lemmas.FurtherNotions.SpinorUniqueness
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The rank of the spinors

A complex vector space with `m` pairs of anticommuting involutions and no invariant subspace has
dimension `2 ^ m`: the product of one pair splits it in two halves, exchanged by an involution of
the pair, and the other pairs leave no subspace of a half invariant.  So the irreducible Clifford
modules of a representation with spinors have the rank of its modules of spinors, and these are
irreducible.

## Main results

* `Checks.SpinorRank.finrank_eq_two_pow`: the dimension, for pairs of involutions.
* `Checks.SpinorRank.finrank_eq`: irreducible Clifford modules have the rank of the spinors.
* `Checks.SpinorRank.isIrreducible_clifford`: modules of spinors are irreducible.
-/

open Module KTheory

noncomputable section

namespace Checks.SpinorRank

/-- The operators `a i`, `b i` are pairwise anticommuting involutions. -/
structure IsClifford {W : Type*} [AddCommGroup W] [Module ℂ W] {m : ℕ}
    (a b : Fin m → End ℂ W) : Prop where
  left_sq : ∀ i w, a i (a i w) = w
  right_sq : ∀ i w, b i (b i w) = w
  left_right : ∀ i j w, a i (b j w) = -b j (a i w)
  left_left : ∀ i j, i ≠ j → ∀ w, a i (a j w) = -a j (a i w)
  right_right : ∀ i j, i ≠ j → ∀ w, b i (b j w) = -b j (b i w)

/-- The operators have no invariant subspace besides the trivial ones. -/
def IsIrreducible {W : Type*} [AddCommGroup W] [Module ℂ W] {ι : Type*} (a : ι → End ℂ W) : Prop :=
  ∀ U : Submodule ℂ W, (∀ i, ∀ w ∈ U, a i w ∈ U) → U = ⊥ ∨ U = ⊤

section Half

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {m : ℕ} {a b : Fin (m + 1) → End ℂ W}
  (h : IsClifford a b)

variable (a b) in
/-- The involution which is the product of the first pair. -/
def involution : End ℂ W :=
  Complex.I • (a 0 ∘ₗ b 0)

variable (a b) in
/-- The subspace which the involution fixes. -/
def half : Submodule ℂ W :=
  LinearMap.eqLocus (involution a b) LinearMap.id

/-- A vector lies in the half when the involution fixes it. -/
theorem mem_half {w : W} : w ∈ half a b ↔ involution a b w = w :=
  Iff.rfl

/-- The involution is `i` times the product of the first pair of operators. -/
theorem involution_apply (w : W) : involution a b w = Complex.I • a 0 (b 0 w) :=
  rfl

include h

/-- The involution is its own inverse. -/
theorem involution_involution (w : W) : involution a b (involution a b w) = w := by
  simp only [involution_apply, map_smul, h.left_right, h.left_sq, h.right_sq, map_neg, smul_neg,
    smul_smul, Complex.I_mul_I]
  simp

/-- The involution anticommutes with the first operator of the first pair. -/
theorem involution_left (w : W) : involution a b (a 0 w) = -a 0 (involution a b w) := by
  simp only [involution_apply, map_smul, h.left_right, h.left_sq, map_neg, smul_neg, neg_neg]

/-- The involution commutes with the first operators of the other pairs. -/
theorem involution_left_succ (i : Fin m) (w : W) :
    involution a b (a i.succ w) = a i.succ (involution a b w) := by
  simp only [involution_apply, map_smul, h.left_right, map_neg,
    h.left_left 0 i.succ (Fin.succ_ne_zero i).symm, neg_neg]

/-- The involution commutes with the second operators of the other pairs. -/
theorem involution_right_succ (i : Fin m) (w : W) :
    involution a b (b i.succ w) = b i.succ (involution a b w) := by
  simp only [involution_apply, map_smul, h.left_right, map_neg,
    h.right_right 0 i.succ (Fin.succ_ne_zero i).symm, neg_neg]

/-- On the half, the second operator of the first pair is `-i` times the first one. -/
theorem right_of_mem_half {w : W} (hw : w ∈ half a b) : b 0 w = -(Complex.I • a 0 w) := by
  have h1 := congrArg (a 0) (mem_half.1 hw)
  rw [involution_apply, map_smul, h.left_sq] at h1
  rw [← h1, smul_smul, Complex.I_mul_I, neg_smul, one_smul, neg_neg]

end Half

/-- **A complex vector space with `m` pairs of anticommuting involutions and no invariant subspace
has dimension `2 ^ m`.** -/
theorem finrank_eq_two_pow {m : ℕ} : ∀ {W : Type*} [AddCommGroup W] [Module ℂ W] [Nontrivial W]
    {a b : Fin m → End ℂ W}, IsClifford a b → IsIrreducible (Sum.elim a b) →
      finrank ℂ W = 2 ^ m := by
  induction m with
  | zero =>
    intro W _ _ _ a b _ hi
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    have h := (hi (Submodule.span ℂ {w}) (by rintro (i | i) <;> exact i.elim0)).resolve_left
      fun h => hw (by simpa using h)
    rw [pow_zero]
    exact finrank_eq_one w hw fun v => Submodule.mem_span_singleton.1 (h ▸ Submodule.mem_top)
  | succ m ih =>
    intro W _ _ _ a b h hi
    set P := involution a b
    have hP0 : ∀ w ∈ half a b, P (a 0 w) = -a 0 w := fun w hw => by
      rw [involution_left h, mem_half.1 hw]
    have ha : ∀ i : Fin m, ∀ w ∈ half a b, a i.succ w ∈ half a b := fun i w hw => by
      rw [mem_half, involution_left_succ h, mem_half.1 hw]
    have hb : ∀ i : Fin m, ∀ w ∈ half a b, b i.succ w ∈ half a b := fun i w hw => by
      rw [mem_half, involution_right_succ h, mem_half.1 hw]
    have hmem : ∀ w, w + P w ∈ half a b := fun w => by
      rw [mem_half, map_add, involution_involution h, add_comm]
    -- the half is not trivial
    have hne : Nontrivial (half a b) := by
      by_contra hcon
      rw [not_nontrivial_iff_subsingleton] at hcon
      have h0 : ∀ w, w + P w = 0 := fun w =>
        congrArg Subtype.val (Subsingleton.elim (⟨_, hmem w⟩ : half a b) 0)
      obtain ⟨w, hw⟩ := exists_ne (0 : W)
      have h1 : P w = -w := (neg_eq_of_add_eq_zero_right (h0 w)).symm
      have h2 := h0 (a 0 w)
      rw [involution_left h, h1, map_neg, neg_neg, ← two_smul ℂ,
        smul_eq_zero_iff_right two_ne_zero] at h2
      exact hw (by rw [← h.left_sq 0 w, h2, map_zero])
    let a' : Fin m → End ℂ (half a b) := fun i => (a i.succ).restrict (ha i)
    let b' : Fin m → End ℂ (half a b) := fun i => (b i.succ).restrict (hb i)
    have hsucc : ∀ i j : Fin m, i ≠ j → i.succ ≠ j.succ := fun i j hij e =>
      hij (Fin.succ_injective _ e)
    have h' : IsClifford a' b' :=
      { left_sq := fun i w => Subtype.ext (h.left_sq i.succ w)
        right_sq := fun i w => Subtype.ext (h.right_sq i.succ w)
        left_right := fun i j w => Subtype.ext (h.left_right i.succ j.succ w)
        left_left := fun i j hij w => Subtype.ext (h.left_left _ _ (hsucc i j hij) w)
        right_right := fun i j hij w => Subtype.ext (h.right_right _ _ (hsucc i j hij) w) }
    have hi' : IsIrreducible (Sum.elim a' b') := by
      intro U hU
      let X : Submodule ℂ W := LinearMap.range (((half a b).subtype ∘ₗ U.subtype).coprod
        (a 0 ∘ₗ (half a b).subtype ∘ₗ U.subtype))
      have hX : ∀ u ∈ U, ∀ v ∈ U, (u : W) + a 0 v ∈ X := fun u hu v hv => ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
      have hinv : ∀ i, ∀ w ∈ X, Sum.elim a b i w ∈ X := by
        rintro (i | i) _ ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, rfl⟩ <;> refine Fin.cases ?_ (fun i => ?_) i
        · convert! hX v hv u hu using 1
          change a 0 ((u : W) + a 0 v) = _
          rw [map_add, h.left_sq, add_comm]
        · convert! hX _ (hU (.inl i) u hu) _ (U.neg_mem (hU (.inl i) v hv)) using 1
          change a i.succ ((u : W) + a 0 v) = a i.succ u + a 0 (-a i.succ v)
          rw [map_add, h.left_left _ _ (Fin.succ_ne_zero i), map_neg]
        · convert! hX _ (U.smul_mem Complex.I hv) _ (U.neg_mem (U.smul_mem Complex.I hu)) using 1
          change b 0 ((u : W) + a 0 v) = Complex.I • (v : W) + a 0 (-(Complex.I • (u : W)))
          have h1 : b 0 (a 0 v) = -a 0 (b 0 v) := by rw [h.left_right, neg_neg]
          rw [map_add, right_of_mem_half h u.2, h1, right_of_mem_half h v.2, map_neg, map_neg,
            map_smul, map_smul, h.left_sq, neg_neg, add_comm]
        · convert! hX _ (hU (.inr i) u hu) _ (U.neg_mem (hU (.inr i) v hv)) using 1
          change b i.succ ((u : W) + a 0 v) = b i.succ u + a 0 (-b i.succ v)
          rw [map_add, map_neg, h.left_right, neg_neg]
      refine (hi X hinv).imp (fun hbot => ?_) fun htop => ?_
      · refine (Submodule.eq_bot_iff U).2 fun u hu => Subtype.ext ?_
        have h1 := hX u hu 0 U.zero_mem
        rw [hbot, Submodule.mem_bot] at h1
        simpa using h1
      · refine Submodule.eq_top_iff'.2 fun w => ?_
        obtain ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, hw⟩ : (w : W) ∈ X := htop ▸ Submodule.mem_top
        have h1 : (u : W) + a 0 v = w := hw
        have h2 := congrArg P h1
        rw [map_add, hP0 v v.2, mem_half.1 u.2, mem_half.1 w.2] at h2
        have h3 : (2 : ℂ) • (w : W) = (2 : ℂ) • (u : W) := by
          rw [two_smul, two_smul]
          nth_rw 1 [← h1]
          rw [← h2]
          abel
        have h4 : w = u := Subtype.ext (smul_right_injective W (two_ne_zero (α := ℂ)) h3)
        exact h4 ▸ hu
    have hr := ih h' hi'
    have : Module.Finite ℂ (half a b) := Module.finite_of_finrank_pos (by rw [hr]; positivity)
    let e : (half a b × half a b) ≃ₗ[ℂ] W := LinearEquiv.ofBijective
      ((half a b).subtype.coprod (a 0 ∘ₗ (half a b).subtype)) ⟨by
        refine (injective_iff_map_eq_zero _).2 fun ⟨u, v⟩ huv => ?_
        have h1 : (u : W) + a 0 v = 0 := huv
        have h2 := congrArg P h1
        rw [map_add, hP0 v v.2, mem_half.1 u.2, map_zero] at h2
        have h3 : (2 : ℂ) • (u : W) = 0 := by
          rw [two_smul]
          nth_rw 1 [eq_neg_of_add_eq_zero_left h1]
          rw [eq_neg_of_add_eq_zero_left h2]
          abel
        have h4 : (u : W) = 0 := (smul_eq_zero_iff_right two_ne_zero).1 h3
        rw [h4, zero_add] at h1
        refine Prod.ext (Subtype.ext h4) (Subtype.ext ?_)
        change (v : W) = 0
        rw [← h.left_sq 0 v, h1, map_zero], fun w => by
        refine ⟨((2 : ℂ)⁻¹ • ⟨_, hmem w⟩, (2 : ℂ)⁻¹ • ⟨_, hmem (a 0 w)⟩), ?_⟩
        change (2 : ℂ)⁻¹ • (w + P w) + a 0 ((2 : ℂ)⁻¹ • (a 0 w + P (a 0 w))) = w
        rw [map_smul, map_add, h.left_sq, involution_left h, map_neg, h.left_sq, ← smul_add,
          show w + P w + (w + -P w) = (2 : ℂ) • w by rw [two_smul]; abel,
          inv_smul_smul₀ two_ne_zero]⟩
    rw [← e.finrank_eq, finrank_prod, hr, pow_succ]
    ring

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] {q : V → ℝ} (S : SpinorModule G V q)

include S in
/-- **The irreducible Clifford modules of a representation with spinors have the rank of the
spinors.** -/
theorem finrank_eq {W : Type*} [AddCommGroup W] [Module ℂ W] [Nontrivial W]
    (c : V →ₗ[ℝ] End ℂ W) (hc : ∀ v w, c v (c v w) = (q v : ℂ) • w) (hi : IsIrreducible c) :
    finrank ℂ W = 2 ^ S.m := by
  obtain ⟨e, he⟩ := FurtherNotions.exists_spinor_coordinates S
  let ε : Fin 2 × Fin S.m → V := fun j => e.symm (Pi.single (finProdFinEquiv j) 1)
  have hq : ∀ j, q (ε j) = 1 := fun j => by
    rw [← he]
    simp [ε]
  have hq2 : ∀ i j, i ≠ j → q (ε i + ε j) = 2 := fun i j hij => by
    have h1 : finProdFinEquiv i ≠ finProdFinEquiv j := finProdFinEquiv.injective.ne hij
    rw [← he]
    simp [ε, h1, h1.symm, dotProduct_add]
    norm_num
  have hsq : ∀ j w, c (ε j) (c (ε j) w) = w := fun j w => by
    rw [hc, hq, Complex.ofReal_one, one_smul]
  have hanti : ∀ i j, i ≠ j → ∀ w, c (ε i) (c (ε j) w) = -c (ε j) (c (ε i) w) := by
    intro i j hij w
    have h1 := hc (ε i + ε j) w
    simp only [hq2 i j hij, map_add, LinearMap.add_apply, hsq, Complex.ofReal_ofNat, two_smul] at h1
    have h2 : c (ε i) (c (ε j) w) + c (ε j) (c (ε i) w) = 0 := by
      have h3 : w + w + (c (ε i) (c (ε j) w) + c (ε j) (c (ε i) w)) = w + w := by
        conv_rhs => rw [← h1]
        abel
      simpa using h3
    exact eq_neg_of_add_eq_zero_left h2
  refine finrank_eq_two_pow (a := fun i => c (ε (0, i))) (b := fun i => c (ε (1, i)))
    { left_sq := fun i => hsq _
      right_sq := fun i => hsq _
      left_right := fun i j => hanti _ _ (by simp)
      left_left := fun i j hij => hanti _ _ (by simpa using hij)
      right_right := fun i j hij => hanti _ _ (by simpa using hij) }
    fun U hU => hi U fun v w hw => ?_
  let B := (Pi.basisFun ℝ (Fin (2 * S.m))).map e.symm
  have hB : ∀ j, c (B j) w ∈ U := fun j => by
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective j
    have h1 : B (finProdFinEquiv (i, j)) = ε (i, j) := by simp [B, ε]
    rw [h1]
    fin_cases i
    · exact hU (.inl j) w hw
    · exact hU (.inr j) w hw
  rw [← B.sum_repr v, map_sum, LinearMap.sum_apply]
  refine U.sum_mem fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply]
  exact U.smul_of_tower_mem _ (hB j)

/-- **Modules of spinors are irreducible**: Clifford multiplication has no invariant subspace
besides the trivial ones. -/
theorem isIrreducible_clifford : IsIrreducible fun v => Matrix.toLin' (S.clifford v) := by
  intro U hU
  refine or_iff_not_imp_left.2 fun hne => ?_
  obtain ⟨X, ⟨hX0, hXU, hX⟩, hmin⟩ := wellFounded_lt.has_min
    {X : Submodule ℂ (Fin (2 ^ S.m) → ℂ) | X ≠ ⊥ ∧ X ≤ U ∧
      ∀ v, ∀ w ∈ X, Matrix.toLin' (S.clifford v) w ∈ X} ⟨U, hne, le_rfl, hU⟩
  have : Nontrivial X := (Submodule.nontrivial_iff_ne_bot).2 hX0
  let c : V →ₗ[ℝ] End ℂ X :=
    { toFun := fun v => (Matrix.toLin' (S.clifford v)).restrict (hX v)
      map_add' := fun v v' => LinearMap.ext fun w => Subtype.ext (by
        simp [LinearMap.restrict_apply])
      map_smul' := fun r v => LinearMap.ext fun w => Subtype.ext (by
        simp [LinearMap.restrict_apply, Matrix.smul_mulVec]) }
  have hc : ∀ v w, c v (c v w) = (q v : ℂ) • w := fun v w => Subtype.ext (by
    change Matrix.toLin' (S.clifford v) (Matrix.toLin' (S.clifford v) w) = (q v : ℂ) • w.1
    rw [← Matrix.toLin'_mul_apply, S.clifford_mul_self, map_smul, Matrix.toLin'_one]
    rfl)
  have hr := finrank_eq S c hc fun Y hY => by
    refine or_iff_not_imp_left.2 fun hY0 => ?_
    have h1 : Y.map X.subtype = X := by
      refine (Submodule.map_subtype_le X Y).eq_of_not_lt (hmin _ ⟨?_, ?_, ?_⟩)
      · exact fun h => hY0 (Submodule.map_injective_of_injective X.injective_subtype
          (h.trans (Submodule.map_bot _).symm))
      · exact (Submodule.map_subtype_le X Y).trans hXU
      · rintro v _ ⟨w, hw, rfl⟩
        exact ⟨_, hY v w hw, rfl⟩
    refine Submodule.eq_top_iff'.2 fun w => ?_
    obtain ⟨w', hw', h2⟩ : (w : Fin (2 ^ S.m) → ℂ) ∈ Y.map X.subtype := h1.symm ▸ w.2
    exact Subtype.ext h2 ▸ hw'
  have htop : X = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hr, finrank_fin_fun])
  exact top_le_iff.1 (htop ▸ hXU)

end Checks.SpinorRank

end
