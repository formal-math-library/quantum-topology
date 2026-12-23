/-
The highest weight of the dual of a simple integrable module of `sl N`.
-/
import Canon.Lemmas.ConformalBlock.Integrable.Finite

/-!
# The dual highest weight

In a simple module of `sl N` with locally nilpotent root matrices and a vector of highest weight
`l`, reflecting along adjacent transpositions gives a vector of lowest weight `l ∘ rev`, and so
the dual module has a highest weight vector of weight `-l ∘ rev`.

## Main definitions

* `LieAlgebra.SpecialLinear.upperAlong`: the upper triangular matrices for an order of the indices.

## Main results

* `LieAlgebra.SpecialLinear.exists_lowestWeight`: the lowest weight vector.
* `LieAlgebra.SpecialLinear.exists_dual_highestWeight`: the highest weight vector of the dual.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.SpecialLinear

open AffineLaurent

variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The strictly upper triangular traceless matrices for the order `σ 0, σ 1, …` of the indices. -/
def upperAlong (σ : Equiv.Perm (Fin N)) : Submodule ℂ (sl (Fin N) ℂ) where
  carrier := {X | ∀ a b, σ.symm b ≤ σ.symm a → X.1 a b = 0}
  add_mem' := fun {X Y} hX hY a b h => by simp [hX a b h, hY a b h]
  zero_mem' := fun a b _ => rfl
  smul_mem' := fun c X hX a b h => by simp [hX a b h]

/-- A root matrix above the diagonal in an order lies in its upper triangle. -/
theorem single_mem_upperAlong {σ : Equiv.Perm (Fin N)} {a b : Fin N} (h : a ≠ b)
    (hlt : σ.symm a < σ.symm b) : single a b h (1 : ℂ) ∈ upperAlong σ := fun c d hcd => by
  rw [val_single, Matrix.single_apply, if_neg]
  rintro ⟨rfl, rfl⟩
  exact absurd hcd (not_le.2 hlt)

/-- A diagonal matrix on a root matrix. -/
theorem lie_single_of_mem_diagonalPart {X : sl (Fin N) ℂ} (hX : X ∈ diagonalPart N) {a b : Fin N}
    (h : a ≠ b) :
    ⁅X, single a b h (1 : ℂ)⁆ = (X.1 a a - X.1 b b) • single a b h (1 : ℂ) := by
  ext c d
  simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, Matrix.sub_apply,
    diagonalPart_mul_apply hX, mul_diagonalPart_apply hX,
    SetLike.val_smul, Matrix.smul_apply, val_single, smul_eq_mul]
  rcases Decidable.em (a = c ∧ b = d) with ⟨rfl, rfl⟩ | hn
  · simp only [Matrix.single_apply, and_self, if_true]
    ring
  · simp [hn]

variable (R : sl (Fin N) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- A root matrix shifts the weight of a weight vector. -/
theorem apply_single_weight {X : sl (Fin N) ℂ} (hX : X ∈ diagonalPart N) {a b : Fin N} (h : a ≠ b)
    {w : V} {μ : ℂ} (hw : R X w = μ • w) :
    R X (R (single a b h (1 : ℂ)) w) = (μ + (X.1 a a - X.1 b b)) • R (single a b h (1 : ℂ)) w := by
  have hc := rep_lie_apply R X (single a b h (1 : ℂ)) w
  rw [lie_single_of_mem_diagonalPart hX h, map_smul, LinearMap.smul_apply, hw, map_smul,
    eq_sub_iff_add_eq] at hc
  rw [← hc]
  module

/-- **Reflection of an extremal weight vector** along an adjacent transposition. -/
theorem exists_reflected_weight
    (hnil : ∀ (a b : Fin N) (h : a ≠ b) (w : V), ∃ n, (R (single a b h (1 : ℂ)) ^ n) w = 0)
    (l : Fin N → ℂ) {σ : Equiv.Perm (Fin N)} {i j : Fin N} (hij : (j : ℕ) = i + 1) {m : ℕ}
    (hm : l i - l j = m) {u : V} (hu : u ≠ 0) (hup : ∀ X ∈ upperAlong σ, R X u = 0)
    (hwt : ∀ X ∈ diagonalPart N, R X u = (∑ a, l a * X.1 (σ a) (σ a)) • u) :
    ∃ u' : V, u' ≠ 0 ∧ (∀ X ∈ upperAlong (σ * Equiv.swap i j), R X u' = 0) ∧
      ∀ X ∈ diagonalPart N,
        R X u' = (∑ a, l a * X.1 ((σ * Equiv.swap i j) a) ((σ * Equiv.swap i j) a)) • u' := by
  have hijne : i ≠ j := fun h => by subst h; omega
  set p := σ i with hp
  set q := σ j with hq
  have hpq : p ≠ q := fun h => hijne (σ.injective h)
  set e := single p q hpq (1 : ℂ) with he
  set f := single q p hpq.symm (1 : ℂ) with hf
  have heu : R e u = 0 := hup e (single_mem_upperAlong hpq (by
    simp only [p, q, Equiv.symm_apply_apply, Fin.lt_def]; omega))
  have hef : ⁅e, f⁆ = singleSubSingle p q (1 : ℂ) := single_lie_single_self hpq
  have hev : R ⁅e, f⁆ u = (m : ℂ) • u := by
    rw [hef, hwt _ (singleSubSingle_mem_diagonalPart p q)]
    congr 1
    rw [← hm]
    simp [p, q, Matrix.single_apply, mul_sub, Finset.sum_sub_distrib, σ.injective.eq_iff]
  have hh : ⁅⁅e, f⁆, f⁆ = -((2 : ℂ) • f) := by
    rw [hef, singleSubSingle_lie_single_symm hpq, neg_smul]
  have hstep := lower_apply_pow_succ R hh heu hev
  classical
  have hex := hnil q p hpq.symm u
  set n := Nat.find hex
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 => hu (by simpa [n, h0] using Nat.find_spec hex)
  have hlast : (R f ^ (n - 1)) u ≠ 0 := Nat.find_min hex (by omega)
  have hnm : n - 1 = m := by
    have h0 := hstep (n - 1)
    rw [show n - 1 + 1 = n by omega, Nat.find_spec hex, map_zero] at h0
    rcases mul_eq_zero.1 ((smul_eq_zero.1 h0.symm).resolve_right hlast) with h1 | h1
    · exact absurd (by exact_mod_cast h1 : n - 1 + 1 = 0) (Nat.succ_ne_zero _)
    · exact_mod_cast (sub_eq_zero.1 h1).symm
  rw [hnm] at hlast
  have hkillf : R f ((R f ^ m) u) = 0 := by
    have hs := Nat.find_spec hex
    rw [show Nat.find hex = m + 1 by omega, pow_succ', Module.End.mul_apply] at hs
    exact hs
  let P : Submodule ℂ (sl (Fin N) ℂ) :=
    { carrier := {X | X ∈ upperAlong σ ∧ X.1 p q = 0}
      add_mem' := fun {X Y} hX hY => ⟨add_mem hX.1 hY.1, by simp [hX.2, hY.2]⟩
      zero_mem' := ⟨zero_mem _, rfl⟩
      smul_mem' := fun c X hX => ⟨Submodule.smul_mem _ c hX.1, by simp [hX.2]⟩ }
  have hP : ∀ X ∈ P, ⁅f, X⁆ ∈ P := by
    rintro X ⟨hX, hXpq⟩
    have key : ∀ a b, (⁅f, X⁆ : sl (Fin N) ℂ).1 a b =
        (if a = q then X.1 p b else 0) - if b = p then X.1 a q else 0 := fun a b => by
      simp only [hf, LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
        Matrix.sub_apply, val_single, Matrix.mul_apply, Matrix.single_apply]
      congr 1
      · rw [Finset.sum_eq_single p (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
        simp [eq_comm]
      · rw [Finset.sum_eq_single q (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
        simp [eq_comm]
    refine ⟨fun a b hab => ?_, by simp [key, hpq, hpq.symm]⟩
    rw [key]
    have h1 : (if a = q then X.1 p b else 0) = 0 := by
      split_ifs with h
      · subst h
        rcases eq_or_ne b q with rfl | hbq
        · exact hXpq
        refine hX p b (Fin.le_def.2 ?_)
        have : σ.symm b ≠ j := fun hh => hbq (by rw [hq, ← hh, Equiv.apply_symm_apply])
        have := Fin.le_def.1 hab
        simp only [p, q, Equiv.symm_apply_apply] at this ⊢
        have : (σ.symm b : ℕ) ≠ j := fun hh => ‹σ.symm b ≠ j› (Fin.ext hh)
        omega
      · rfl
    have h2 : (if b = p then X.1 a q else 0) = 0 := by
      split_ifs with h
      · subst h
        rcases eq_or_ne a p with rfl | hap
        · exact hXpq
        refine hX a q (Fin.le_def.2 ?_)
        have : σ.symm a ≠ i := fun hh => hap (by rw [hp, ← hh, Equiv.apply_symm_apply])
        have := Fin.le_def.1 hab
        simp only [p, q, Equiv.symm_apply_apply] at this ⊢
        have : (σ.symm a : ℕ) ≠ i := fun hh => ‹σ.symm a ≠ i› (Fin.ext hh)
        omega
      · rfl
    rw [h1, h2, sub_zero]
  refine ⟨(R f ^ m) u, hlast, fun X hX => ?_, fun X hX => ?_⟩
  · have hsw : ∀ c : Fin N, (σ * Equiv.swap i j).symm c = Equiv.swap i j (σ.symm c) := fun c =>
      (Equiv.symm_apply_eq _).2 (by simp)
    rw [← sub_add_cancel X (X.1 q p • f), map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, hkillf, smul_zero, add_zero]
    refine apply_pow_eq_zero_of_lie_mem R hP (fun Y hY => hup Y hY.1) m ⟨fun a b hab => ?_, ?_⟩
    · simp only [hf, AddSubgroupClass.coe_sub, SetLike.val_smul, Matrix.sub_apply,
        Matrix.smul_apply, val_single, Matrix.single_apply, smul_eq_mul]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        ring
      · rw [mul_zero, sub_zero]
        refine hX a b ?_
        rw [hsw, hsw, Fin.le_def]
        have hab' := Fin.le_def.1 hab
        rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
        split_ifs with c1 c2 c3 c4 c5 c6 <;> try subst_vars
        all_goals first
          | omega
          | simp_all [Fin.ext_iff]
    · have h0 : X.1 p q = 0 := hX p q (by
        rw [hsw, hsw]
        simp only [p, q, Equiv.symm_apply_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact Fin.le_def.2 (by omega))
      simp [hf, h0, hpq, hpq.symm]
  · have hpow : ∀ t : ℕ, R X ((R f ^ t) u) =
        ((∑ a, l a * X.1 (σ a) (σ a)) + t * (X.1 q q - X.1 p p)) • (R f ^ t) u := by
      intro t
      induction t with
      | zero => simp [hwt X hX]
      | succ t ih =>
        rw [pow_succ', Module.End.mul_apply, hf, apply_single_weight R hX hpq.symm ih]
        congr 1
        push_cast
        ring
    rw [hpow]
    congr 1
    have hsplit : ∀ g : Fin N → ℂ, ∑ a, g a =
        g i + (g j + ∑ a ∈ (Finset.univ.erase i).erase j, g a) := fun g => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
        (Finset.mem_erase.2 ⟨hijne.symm, Finset.mem_univ j⟩)]
    rw [hsplit, hsplit (fun a => l a * X.1 ((σ * Equiv.swap i j) a) ((σ * Equiv.swap i j) a))]
    have hrest : ∀ a ∈ (Finset.univ.erase i).erase j, (σ * Equiv.swap i j) a = σ a := fun a ha => by
      simp only [Finset.mem_erase] at ha
      simp [Equiv.swap_apply_of_ne_of_ne ha.2.1 ha.1]
    rw [Finset.sum_congr rfl fun a ha => show
      l a * X.1 ((σ * Equiv.swap i j) a) ((σ * Equiv.swap i j) a) = l a * X.1 (σ a) (σ a) by
        rw [hrest a ha], ← hm]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, p, q]
    ring

/-- **The lowest weight vector** of weight `l ∘ rev`. -/
theorem exists_lowestWeight
    (hnil : ∀ (a b : Fin N) (h : a ≠ b) (w : V), ∃ n, (R (single a b h (1 : ℂ)) ^ n) w = 0)
    (l : Fin N → ℂ) (hdom : ∀ i j : Fin N, (j : ℕ) = i + 1 → ∃ m : ℕ, l i - l j = m) {v : V}
    (hv : v ≠ 0) (hup : ∀ (a b : Fin N) (h : a ≠ b), a < b → R (single a b h (1 : ℂ)) v = 0)
    (hwt : ∀ X ∈ diagonalPart N, R X v = (∑ a, l a * X.1 a a) • v) :
    ∃ u : V, u ≠ 0 ∧
      (∀ (a b : Fin N) (h : a ≠ b), b < a → R (single a b h (1 : ℂ)) u = 0) ∧
      ∀ X ∈ diagonalPart N, R X u = (∑ a, l (Fin.rev a) * X.1 a a) • u := by
  classical
  let S : Finset (Equiv.Perm (Fin N)) := Finset.univ.filter fun σ => ∃ u : V, u ≠ 0 ∧
    (∀ X ∈ upperAlong σ, R X u = 0) ∧
      ∀ X ∈ diagonalPart N, R X u = (∑ a, l a * X.1 (σ a) (σ a)) • u
  have h1 : (1 : Equiv.Perm (Fin N)) ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, v, hv, fun X hX => ?_, hwt⟩
    have hXs : X = ∑ p : {p : Fin N × Fin N // p.1 < p.2},
        X.1 p.1.1 p.1.2 • single p.1.1 p.1.2 p.2.ne (1 : ℂ) := by
      ext a b
      simp only [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
      rcases lt_or_ge a b with hab | hab
      · rw [Finset.sum_eq_single ⟨(a, b), hab⟩ (fun p _ hp => ?_)
          (fun h => absurd (Finset.mem_univ _) h)]
        · simp
        · have : ¬(p.1.1 = a ∧ p.1.2 = b) := fun e => hp (Subtype.ext (Prod.ext e.1 e.2))
          simp [this]
      · rw [hX a b hab, Finset.sum_eq_zero fun p _ => ?_]
        have : ¬(p.1.1 = a ∧ p.1.2 = b) := fun e => absurd p.2 (by rw [e.1, e.2]; exact not_lt.2 hab)
        simp [this]
    rw [hXs, map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun p _ => by
      rw [map_smul, LinearMap.smul_apply, hup _ _ _ p.2, smul_zero]
  obtain ⟨σ, hσ, hmin⟩ := S.exists_min_image
    (fun σ => ∑ a : Fin N, ((a : ℤ) * ((σ a : Fin N) : ℤ))) ⟨1, h1⟩
  obtain ⟨u, hu, hupσ, hwtσ⟩ := (Finset.mem_filter.1 hσ).2
  have hanti : Antitone σ := by
    suffices h : ∀ i j : Fin N, (j : ℕ) = i + 1 → σ j ≤ σ i by
      cases N with
      | zero => exact fun a => a.elim0
      | succ N => exact Fin.antitone_iff_succ_le.2 fun i => h _ _ (by simp)
    intro i j hij
    by_contra hlt
    have hne : i ≠ j := fun h => by rw [← h] at hij; omega
    obtain ⟨m, hm⟩ := hdom i j hij
    obtain ⟨u', hu', hup', hwt'⟩ := exists_reflected_weight R hnil l hij hm hu hupσ hwtσ
    have hle := hmin (σ * Equiv.swap i j) (Finset.mem_filter.2
      ⟨Finset.mem_univ _, u', hu', hup', hwt'⟩)
    have hsplit : ∀ g : Fin N → ℤ, ∑ a, g a =
        g i + (g j + ∑ a ∈ (Finset.univ.erase i).erase j, g a) := fun g => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
        (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ j⟩)]
    rw [hsplit, hsplit fun a => ((a : ℤ) * (((σ * Equiv.swap i j) a : Fin N) : ℤ))] at hle
    rw [Finset.sum_congr rfl fun (a : Fin N) ha => show ((a : ℤ) * (((σ * Equiv.swap i j) a : Fin N) : ℤ)) =
      (a : ℤ) * ((σ a : Fin N) : ℤ) by
        simp only [Finset.mem_erase] at ha
        simp [Equiv.swap_apply_of_ne_of_ne ha.2.1 ha.1]] at hle
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hle
    have hlt' : ((σ i : Fin N) : ℤ) < ((σ j : Fin N) : ℤ) := by
      have := Fin.lt_def.1 (not_le.1 hlt); omega
    rw [show (j : ℤ) = i + 1 by omega] at hle
    nlinarith
  have hrev : ∀ a, σ a = Fin.rev a := by
    have hmono : StrictMono (fun a => Fin.rev (σ a)) := fun a b hab =>
      Fin.rev_lt_rev.2 (lt_of_le_of_ne (hanti hab.le) fun h => hab.ne' (σ.injective h))
    intro a
    have := congrFun hmono.eq_id a
    simp only [id_eq] at this
    rw [← congrArg Fin.rev this, Fin.rev_rev]
  refine ⟨u, hu, fun a b h hba => hupσ _ (single_mem_upperAlong h ?_), fun X hX => ?_⟩
  · have hs : ∀ c, σ.symm c = Fin.rev c := fun c => (Equiv.symm_apply_eq _).2 (by
      rw [hrev, Fin.rev_rev])
    rw [hs, hs, Fin.rev_lt_rev]
    exact hba
  · rw [hwtσ X hX]
    congr 1
    exact Fintype.sum_equiv Fin.revPerm _ _ fun a => by simp [hrev]

/-- The words in root matrices above the diagonal applied to a vector, with their degree. -/
inductive UpperWord (u : V) : ℕ → V → Prop
  | base : UpperWord u 0 u
  | step {n : ℕ} {w : V} {a b : Fin N} (h : a ≠ b) : a < b → UpperWord u n w →
      UpperWord u (n + ((b : ℕ) - a)) (R (single a b h (1 : ℂ)) w)

/-- **The highest weight vector of the dual** of a simple module with a highest weight vector of
weight `l`: its weight, for the action `-φ ∘ X`, is `-l ∘ rev`. -/
theorem exists_dual_highestWeight
    (hnil : ∀ (a b : Fin N) (h : a ≠ b) (w : V), ∃ n, (R (single a b h (1 : ℂ)) ^ n) w = 0)
    (hsimple : ∀ U : Submodule ℂ V, (∀ X, ∀ w ∈ U, R X w ∈ U) → U = ⊥ ∨ U = ⊤)
    (l : Fin N → ℂ) (hdom : ∀ i j : Fin N, (j : ℕ) = i + 1 → ∃ m : ℕ, l i - l j = m) {v : V}
    (hv : v ≠ 0) (hup : ∀ (a b : Fin N) (h : a ≠ b), a < b → R (single a b h (1 : ℂ)) v = 0)
    (hwt : ∀ X ∈ diagonalPart N, R X v = (∑ a, l a * X.1 a a) • v) :
    ∃ φ : Module.Dual ℂ V, φ ≠ 0 ∧
      (∀ (a b : Fin N) (h : a ≠ b), a < b → φ ∘ₗ R (single a b h (1 : ℂ)) = 0) ∧
      ∀ X ∈ diagonalPart N, φ ∘ₗ R X = (∑ a, l (Fin.rev a) * X.1 a a) • φ := by
  obtain ⟨u, hu, hlow, hwtu⟩ := exists_lowestWeight R hnil l hdom hv hup hwt
  set A : Submodule ℂ V := Submodule.span ℂ {w | ∃ n, UpperWord R u n w}
  set Y : Submodule ℂ V := Submodule.span ℂ {w | ∃ n, 0 < n ∧ UpperWord R u n w}
  have hweight : ∀ {n w}, UpperWord R u n w → ∀ X ∈ diagonalPart N, ∃ c : ℂ, R X w = c • w := by
    intro n w hw
    induction hw with
    | base => exact fun X hX => ⟨_, hwtu X hX⟩
    | @step n w a b h hab _ ih =>
      intro X hX
      obtain ⟨c, hc⟩ := ih X hX
      exact ⟨_, apply_single_weight R hX h hc⟩
  have hsup : ∀ {w} (a b : Fin N) (h : a ≠ b), a < b → w ∈ A →
      R (single a b h (1 : ℂ)) w ∈ Y := by
    intro w a b h hab hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨n, hn⟩ := hw
      exact Submodule.subset_span ⟨_, by have := Fin.lt_def.1 hab; omega, .step h hab hn⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add p q _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c p _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  have hYA : Y ≤ A := Submodule.span_mono fun w ⟨n, _, hn⟩ => ⟨n, hn⟩
  have red : ∀ w, (∀ (a b : Fin N) (h : a ≠ b), R (single a b h (1 : ℂ)) w ∈ A) →
      (∀ X ∈ diagonalPart N, R X w ∈ A) → ∀ X, R X w ∈ A := by
      intro w hs hd X
      suffices (diagonalPart N ⊔ Submodule.span ℂ
          (Set.range fun p : {p : Fin N × Fin N // p.1 ≠ p.2} =>
            single p.1.1 p.1.2 p.2 (1 : ℂ))) ≤
          A.comap (R.toLinearMap.flip w) from
        this (diagonalPart_sup_span_single_eq_top.symm ▸ Submodule.mem_top)
      exact sup_le (fun Y hY => hd Y hY)
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun p => hs _ _ p.2))
  have key : ∀ {n w}, UpperWord R u n w → ∀ X, R X w ∈ A := by
    intro n w hw
    induction hw with
    | base =>
      refine red u (fun a b h => ?_) fun X hX => ?_
      · rcases lt_or_gt_of_ne h with hab | hba
        · exact hYA (hsup a b h hab (Submodule.subset_span ⟨0, .base⟩))
        · rw [hlow a b h hba]
          exact zero_mem _
      · rw [hwtu X hX]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, .base⟩)
    | @step n w a b h hab hw ih =>
      intro X
      have hc := rep_lie_apply R X (single a b h (1 : ℂ)) w
      rw [eq_sub_iff_add_eq] at hc
      rw [← hc]
      exact add_mem (ih _) (hYA (hsup a b h hab (ih X)))
  have hA : A = ⊤ := (hsimple A fun X w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw => exact key hw.choose_spec X
    | zero => rw [map_zero]; exact zero_mem _
    | add p q _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c p _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha).resolve_left
      fun h => hu ((Submodule.mem_bot ℂ).1 (h ▸ Submodule.subset_span ⟨0, .base⟩))
  let d : sl (Fin N) ℂ := ⟨Matrix.diagonal fun a => (N : ℂ) - 1 - 2 * (a : ℕ), by
    show (Matrix.diagonal fun a : Fin N => (N : ℂ) - 1 - 2 * (a : ℕ)).trace = 0
    rw [Matrix.trace_diagonal]
    have hs : ∀ n : ℕ, 2 * ∑ a : Fin n, ((a : ℕ) : ℂ) = (n : ℂ) * ((n : ℂ) - 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, mul_add, ih]
        push_cast
        ring
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
    simp
    ring⟩
  have hd : d ∈ diagonalPart N := fun a b hab => Matrix.diagonal_apply_ne _ hab
  set δ : ℂ := ∑ a, l (Fin.rev a) * d.1 a a
  have hdeg : ∀ {n w}, UpperWord R u n w → R d w = (δ + 2 * (n : ℂ)) • w := by
    intro n w hw
    induction hw with
    | base => simp [δ, hwtu d hd]
    | @step n w a b h hab _ ih =>
      rw [apply_single_weight R hd h ih]
      congr 1
      have hle : (a : ℕ) ≤ b := (Fin.lt_def.1 hab).le
      simp only [d, Matrix.diagonal_apply_eq]
      push_cast [Nat.cast_sub hle]
      ring
  have hY : u ∉ Y := fun hmem => hu <| (Submodule.mem_bot ℂ).1 <| by
    rw [← ((Module.End.eigenspaces_iSupIndep (R d)) δ).eq_bot]
    refine ⟨Module.End.mem_eigenspace_iff.2 (by simpa using hdeg .base), ?_⟩
    refine (Submodule.span_le.2 ?_ : Y ≤ _) hmem
    rintro w ⟨n, hn, hw⟩
    refine Submodule.mem_iSup_of_mem (δ + 2 * (n : ℂ)) (Submodule.mem_iSup_of_mem ?_
      (Module.End.mem_eigenspace_iff.2 (hdeg hw)))
    simp [hn.ne']
  obtain ⟨φ, hφu, hφY⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hY inferInstance
  have hφY' : ∀ y ∈ Y, φ y = 0 := fun y hy => by
    have : φ y ∈ Y.map φ := Submodule.mem_map_of_mem hy
    rwa [hφY, Submodule.mem_bot] at this
  refine ⟨φ, fun h => hφu (by simp [h]), fun a b h hab => LinearMap.ext fun w =>
    hφY' _ (hsup a b h hab (hA ▸ Submodule.mem_top)), fun X hX =>
      LinearMap.ext_on (s := {w | ∃ n, UpperWord R u n w}) hA ?_⟩
  rintro w ⟨n, hw⟩
  rw [LinearMap.comp_apply, LinearMap.smul_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : w = u := by
      generalize hz : (0 : ℕ) = z at hw
      cases hw with
      | base => rfl
      | step h hab _ => have := Fin.lt_def.1 hab; omega
    rw [this, hwtu X hX, map_smul]
  · obtain ⟨c, hc⟩ := hweight hw X hX
    rw [hc, map_smul, hφY' w (Submodule.subset_span ⟨n, hn, hw⟩), smul_zero, smul_zero]

end LieAlgebra.SpecialLinear
