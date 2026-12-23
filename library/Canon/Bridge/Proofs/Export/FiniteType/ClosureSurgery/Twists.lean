import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.KinkChain
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitPairCable
import Canon.Bridge.Proofs.Export.FiniteType.ClosureSurgery.Basic

/-!
# Kinks and pairs of a doubled strand

Destabilisations turn doubled kinks into full twists of a pair of parallel strands, and the braid
of a slide into one with a pair loop, for the manifolds that closed braids present.

## Main results

* `Export.ClosureSurgery.presented_doubledKinks`, `Export.ClosureSurgery.presented_pairBraid`
-/

noncomputable section

open Canon Canon.BraidGroup Canon.BraidWord Canon.CableFormula Function
open scoped Manifold ContDiff

namespace Export.ClosureSurgery

variable {m n : ℕ}

/-- A crossing of two doubled strands destabilises to a full twist of one pair. -/
theorem presented_kink (A : BraidGroup (m + 2)) (φ : Fin (m + 2) → ℤ) (o : Bool) :
    presented (inclusion (show m + 2 ≤ m + 4 by omega) A *
        lettersValue (m + 4) ((gridLetters 2 2).map fun k => (m + k, o)))
      (Fin.snoc (Fin.snoc φ (φ (Fin.last m).castSucc)) (φ (Fin.last (m + 1)))) =
    presented (A * letterElement (m + 2) (m, o) ^ 2) φ := by
  set a := letterElement (m + 2) (m, o) with ha
  set a₀ := letterElement (m + 3) (m, o)
  set b₀ := letterElement (m + 3) (m + 1, o)
  set a₁ := letterElement (m + 4) (m, o)
  set b₁ := letterElement (m + 4) (m + 1, o)
  set c₁ := letterElement (m + 4) (m + 2, o)
  have hinc : ∀ {M M' : ℕ} (h : M ≤ M') (k : ℕ), k < M - 1 →
      inclusion h (letterElement M (k, o)) = letterElement M' (k, o) := fun h k hk => by
    cases o <;> simp [letterElement, inclusion_natGen h hk]
  have hperm : ∀ {M : ℕ} (k : ℕ) (h : k + 1 < M), toPerm (letterElement M (k, o)) =
      Equiv.swap ⟨k, by omega⟩ ⟨k + 1, h⟩ := fun {M} k h => by
    cases o <;> simp [letterElement, natGen_of_lt (show k < M - 1 by omega)] <;> rfl
  have hac : Commute a₁ c₁ := by
    have := commute_natGen (n := m + 4) (i := m) (j := m + 2) (Or.inl le_rfl)
    cases o <;> simp only [a₁, c₁, letterElement, cond_true, cond_false]
    exacts [this.inv_inv, this]
  have hbr : b₀ * a₀ * b₀ = a₀ * b₀ * a₀ := by
    have := natGen_braid (n := m + 3) (i := m) (by omega)
    cases o <;> simp only [a₀, b₀, letterElement, cond_true, cond_false]
    · simpa [mul_assoc] using congrArg (·⁻¹) this.symm
    · exact this.symm
  have hstab : ∀ {M : ℕ} (Z : BraidGroup (M + 1)),
      stabilization M.succ_pos Z o = inclusion (M + 1).le_succ Z * letterElement (M + 2) (M, o) :=
    fun {M} Z => by
    cases o <;> simp [stabilization, letterElement, natGen_of_lt (show M < M + 2 - 1 by omega)]
  -- the four steps
  have e₁ : inclusion (show m + 2 ≤ m + 4 by omega) A *
      lettersValue (m + 4) ((gridLetters 2 2).map fun k => (m + k, o)) =
      inclusion (show m + 2 ≤ m + 4 by omega) A * b₁ * a₁ * c₁ * b₁ := by
    simp only [show (gridLetters 2 2).map (fun k => (m + k, o)) =
      [(m + 1, o), (m + 2, o), (m, o), (m + 1, o)] from by simp [gridLetters, rowLetters,
        List.range_succ], lettersValue, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    show _ * (b₁ * (c₁ * (a₁ * b₁))) = _
    rw [← mul_assoc c₁, ← hac.eq]
    simp [mul_assoc]
  set Y := b₀ * inclusion (show m + 2 ≤ m + 3 by omega) A * b₀ * a₀
  have e₂ : b₁ * (inclusion (show m + 2 ≤ m + 4 by omega) A * b₁ * a₁ * c₁ * b₁) * b₁⁻¹ =
      stabilization (m + 2).succ_pos Y o := by
    rw [hstab]
    simp only [Y, map_mul, b₀, a₀, hinc _ (m + 1) (show m + 1 < m + 3 - 1 by omega),
      hinc _ m (show m < m + 3 - 1 by omega), inclusion_inclusion]
    simp [mul_assoc]
    rfl
  have e₃ : a₀ * (b₀⁻¹ * Y * b₀) * a₀⁻¹ =
      stabilization (m + 1).succ_pos (a * A * a) o := by
    rw [hstab]
    simp only [map_mul, ha, hinc (m + 2).le_succ m (show m < m + 2 - 1 by omega)]
    calc a₀ * (b₀⁻¹ * Y * b₀) * a₀⁻¹
        = a₀ * inclusion (show m + 2 ≤ m + 3 by omega) A * (b₀ * a₀ * b₀) * a₀⁻¹ := by
          simp [Y, mul_assoc]
      _ = _ := by rw [hbr]; simp [mul_assoc]; rfl
  have e₄ : a⁻¹ * (a * A * a) * a = A * a ^ 2 := by simp [pow_two, mul_assoc]
  -- the framing numbers
  set ψ : Fin (m + 4) → ℤ :=
    Fin.snoc (Fin.snoc φ (φ (Fin.last m).castSucc)) (φ (Fin.last (m + 1)))
  set ψ₁ : Fin (m + 3) → ℤ := fun p => ψ (toPerm b₁⁻¹ p.castSucc)
  set ψ₂ : Fin (m + 3) → ℤ := ψ₁ ∘ toPerm b₀
  set ψ₃ : Fin (m + 2) → ℤ := fun p => ψ₂ (toPerm a₀⁻¹ p.castSucc)
  have hne : ∀ {M : ℕ} {i j : Fin M}, (i : ℕ) ≠ j → i ≠ j := fun h e => h (congrArg Fin.val e)
  have v₀ : ∀ q : Fin (m + 2), ψ q.castSucc.castSucc = φ q := fun q => by simp [ψ]
  have v₂ : ψ (⟨m + 2, by omega⟩ : Fin (m + 4)) = φ (Fin.last m).castSucc :=
    (Fin.snoc_castSucc (α := fun _ => ℤ) _ _ (Fin.last (m + 2))).trans (Fin.snoc_last _ _)
  have v₃ : ψ (⟨m + 3, by omega⟩ : Fin (m + 4)) = φ (Fin.last (m + 1)) := Fin.snoc_last _ _
  have hψ₂ : ∀ p : Fin (m + 3), ψ₂ p = ψ p.castSucc := fun p => by
    simp only [ψ₂, ψ₁, Function.comp_apply, map_inv, b₀, b₁, hperm (M := m + 4) (m + 1) (by omega),
      hperm (M := m + 3) (m + 1) (by omega), Equiv.swap_inv]
    rw [← (Fin.castSucc_injective _).swap_apply]
    simp only [Fin.castSucc_mk, Equiv.swap_apply_self]
  have hψ₁ : ψ ∘ toPerm b₁⁻¹ = Fin.snoc ψ₁ (ψ₁ (Fin.last (m + 2))) := by
    funext q
    induction q using Fin.lastCases with
    | cast q => simp [ψ₁]
    | last =>
      simp only [Fin.snoc_last, Function.comp_apply, ψ₁, map_inv, b₁,
        hperm (M := m + 4) (m + 1) (by omega), Equiv.swap_inv]
      rw [Equiv.swap_apply_of_ne_of_ne (hne (by simp)) (hne (by simp)),
        show (Fin.last (m + 2)).castSucc = (⟨m + 2, by omega⟩ : Fin (m + 4)) from rfl]
      simp only [Equiv.swap_apply_right]
      exact v₃.trans (v₀ (Fin.last (m + 1))).symm
  have hψ₃ : ψ₂ ∘ toPerm a₀⁻¹ = Fin.snoc ψ₃ (ψ₃ (Fin.last (m + 1))) := by
    funext q
    induction q using Fin.lastCases with
    | cast q => simp [ψ₃]
    | last =>
      simp only [Fin.snoc_last, Function.comp_apply, ψ₃, hψ₂, map_inv, a₀,
        hperm (M := m + 3) m (by omega), Equiv.swap_inv]
      rw [Equiv.swap_apply_of_ne_of_ne (hne (by simp)) (hne (by simp)),
        show (Fin.last (m + 1)).castSucc = (⟨m + 1, by omega⟩ : Fin (m + 3)) from rfl]
      simp only [Equiv.swap_apply_right]
      exact v₂.trans (v₀ (Fin.last m).castSucc).symm
  have hψ₄ : ψ₃ ∘ toPerm a = φ := by
    funext q
    simp only [Function.comp_apply, ψ₃, hψ₂, map_inv, a, a₀,
      hperm (M := m + 3) m (by omega), hperm (M := m + 2) m (by omega), Equiv.swap_inv]
    rw [← (Fin.castSucc_injective _).swap_apply, ← (Fin.castSucc_injective _).swap_apply,
      ← (Fin.castSucc_injective _).swap_apply]
    simp only [Fin.castSucc_mk, Equiv.swap_apply_self]
    exact v₀ q
  rw [e₁, ← presented_conj _ b₁⁻¹ ψ, inv_inv, e₂, hψ₁, presented_stabilization,
    ← presented_conj Y b₀, ← presented_conj _ a₀⁻¹ (ψ₁ ∘ toPerm b₀), inv_inv, e₃]
  rw [show (ψ₁ ∘ toPerm b₀) ∘ toPerm a₀⁻¹ = _ from hψ₃, presented_stabilization,
    ← presented_conj _ a, e₄, hψ₄]

/-- A braid of a slide destabilises once to the braid with a pair loop. -/
theorem presented_pairBraid (X : BraidGroup (n + 1)) (P : BraidGroup (n + 2))
    (hP : toPerm P = 1) (hPb : Commute P (natGen (n + 2) n)) (ψ : Fin (n + 1) → ℤ)
    (hψ : ψ ∘ toPerm X = ψ) (r : ℤ) :
    presented (inclusion (show n + 1 ≤ n + 3 by omega) X * (natGen (n + 3) n)⁻¹ *
        (natGen (n + 3) n * natGen (n + 3) (n + 1) * inclusion (n + 2).le_succ P *
          (natGen (n + 3) n * natGen (n + 3) (n + 1))⁻¹))
      (Fin.snoc (Fin.snoc ψ (ψ (Fin.last n))) r) =
    presented (inclusion (n + 1).le_succ X * P) (Fin.snoc ψ r) := by
  set b := natGen (n + 3) n with hb
  set c := natGen (n + 3) (n + 1) with hc
  set X₃ := inclusion (show n + 1 ≤ n + 3 by omega) X
  set P₃ := inclusion (n + 2).le_succ P
  set g := X₃ * c * P₃ * b * c⁻¹
  have hXc : Commute X₃ c := inclusion_commute_natGen _ le_rfl X
  have hbr : b * c * b = c * b * c := natGen_braid (by omega)
  have hPb' : Commute P₃ b := by
    rw [hb, ← inclusion_natGen (n + 2).le_succ (show n < n + 2 - 1 by omega)]
    exact hPb.map _
  set Z := (natGen (n + 2) n)⁻¹ * (inclusion (n + 1).le_succ X * P) * natGen (n + 2) n
  have hZ : g⁻¹ * (X₃ * b⁻¹ * (b * c * P₃ * (b * c)⁻¹)) * g =
      stabilization (n + 1).succ_pos Z false := by
    rw [stabilization, cond_false, ← natGen_val]
    simp only [Z, map_mul, map_inv, inclusion_natGen (n + 2).le_succ (show n < n + 2 - 1 by omega)]
    rw [show inclusion (n + 2).le_succ (inclusion (n + 1).le_succ X) = X₃ from
      inclusion_inclusion _ _ X]
    show _ = b⁻¹ * (X₃ * P₃) * b * c⁻¹
    have hcbc : c⁻¹ * b⁻¹ * c = b * c⁻¹ * b⁻¹ :=
      calc c⁻¹ * b⁻¹ * c = c⁻¹ * b⁻¹ * (c * b * c) * c⁻¹ * b⁻¹ := by simp [mul_assoc]
        _ = c⁻¹ * b⁻¹ * (b * c * b) * c⁻¹ * b⁻¹ := by rw [hbr]
        _ = _ := by simp [mul_assoc]
    calc g⁻¹ * (X₃ * b⁻¹ * (b * c * P₃ * (b * c)⁻¹)) * g
        = (P₃ * b * c⁻¹)⁻¹ * P₃ * c⁻¹ * b⁻¹ * (X₃ * c) * P₃ * b * c⁻¹ := by
          simp [g, mul_assoc]
      _ = (P₃ * b * c⁻¹)⁻¹ * P₃ * (c⁻¹ * b⁻¹ * c) * X₃ * P₃ * b * c⁻¹ := by
          rw [hXc.eq]; simp [mul_assoc]
      _ = b⁻¹ * (X₃ * P₃) * b * c⁻¹ := by rw [hcbc]; simp [mul_assoc]
  have hperm : ((Fin.snoc (Fin.snoc ψ (ψ (Fin.last n))) r : Fin (n + 3) → ℤ)) ∘ toPerm g =
      Fin.snoc ((Fin.snoc ψ r : Fin (n + 2) → ℤ) ∘
          Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))
        (((Fin.snoc ψ r : Fin (n + 2) → ℤ) ∘
          Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) (Fin.last (n + 1))) := by
    have hP₃ : toPerm P₃ = 1 := toPerm_inclusion _ P hP
    have hbp : toPerm b = Equiv.swap (Fin.last n).castSucc.castSucc
        (Fin.last (n + 1)).castSucc := by
      rw [hb, natGen_of_lt (by omega), toPerm_σ]; rfl
    have hcp : toPerm c = Equiv.swap (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) := by
      rw [hc, natGen_of_lt (by omega), toPerm_σ]; rfl
    have hX₁ : ∀ p : Fin (n + 1), toPerm X₃ p.castSucc.castSucc =
        (toPerm X p).castSucc.castSucc := fun p => (toPerm_inclusion_apply _ X).1 p
    have hX₂ : ∀ q : Fin (n + 3), n + 1 ≤ (q : ℕ) → toPerm X₃ q = q :=
      (toPerm_inclusion_apply _ X).2
    have hcbc' : ∀ q : Fin (n + 3), toPerm c (toPerm b (toPerm c q)) =
        Equiv.swap (Fin.last n).castSucc.castSucc (Fin.last (n + 2)) q := fun q => by
      rw [hbp, hcp]
      simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
      split_ifs <;> simp_all
    funext q
    rw [Function.comp_apply]
    simp only [g, map_mul, map_inv, hP₃, mul_one, Equiv.Perm.mul_apply]
    rw [show (toPerm c)⁻¹ = toPerm c from by rw [hcp, Equiv.swap_inv], hcbc']
    induction q using Fin.lastCases with
    | last =>
      rw [Equiv.swap_apply_right, hX₁]
      simp [show ψ (toPerm X (Fin.last n)) = ψ (Fin.last n) from congrFun hψ _]
    | cast q =>
      induction q using Fin.lastCases with
      | last =>
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp)),
          hX₂ _ (by simp)]
        simp
      | cast q =>
        by_cases hq : q = Fin.last n
        · subst hq
          rw [Equiv.swap_apply_left, hX₂ _ (by simp)]
          simp
        · have hq' : (q : ℕ) ≠ n := fun h => hq (Fin.ext h)
          rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simpa using hq'))
            (Fin.ne_of_val_ne (by simp; omega)), hX₁]
          simp [show ψ (toPerm X q) = ψ q from congrFun hψ q, Equiv.swap_apply_of_ne_of_ne,
            Fin.ext_iff, hq', (Nat.ne_of_lt q.isLt)]
  rw [← presented_conj _ g, hperm, hZ, presented_stabilization]
  conv_rhs => rw [← presented_conj _ (natGen (n + 2) n)]
  congr 2
  rw [natGen_of_lt (by omega), toPerm_σ]
  rfl

/-- The same, when the other of the two letters is deleted. -/
theorem presented_pairBraid' (X : BraidGroup (n + 1)) (P : BraidGroup (n + 2))
    (hP : toPerm P = 1) (hPb : Commute P (natGen (n + 2) n)) (ψ : Fin (n + 1) → ℤ)
    (hψ : ψ ∘ toPerm X = ψ) (r : ℤ) :
    presented (inclusion (show n + 1 ≤ n + 3 by omega) X *
        ((natGen (n + 3) n)⁻¹ * (natGen (n + 3) (n + 1))⁻¹ * natGen (n + 3) n) *
        (natGen (n + 3) n * natGen (n + 3) (n + 1) * inclusion (n + 2).le_succ P *
          (natGen (n + 3) n * natGen (n + 3) (n + 1))⁻¹))
      (Fin.snoc (Fin.snoc ψ r) (ψ (Fin.last n))) =
    presented (inclusion (n + 1).le_succ X * P) (Fin.snoc ψ r) := by
  rw [← presented_pairBraid X P hP hPb ψ hψ r,
    ← presented_conj _ (natGen (n + 3) (n + 1))]
  set b := natGen (n + 3) n
  set c := natGen (n + 3) (n + 1)
  set P₃ := inclusion (n + 2).le_succ P
  have hbr : b * c * b = c * b * c := natGen_braid (by omega)
  have hXc : Commute (inclusion (show n + 1 ≤ n + 3 by omega) X) c :=
    inclusion_commute_natGen _ le_rfl X
  have hPb' : Commute P₃ b := by
    have := hPb.map (inclusion (n + 2).le_succ)
    rwa [inclusion_natGen _ (by omega)] at this
  have hQ : Commute (b * c * P₃ * (b * c)⁻¹) c := by
    have h : c * (b * c) = b * c * b := by rw [← mul_assoc, hbr]
    rw [Commute, SemiconjBy]
    calc b * c * P₃ * (b * c)⁻¹ * c = b * c * P₃ * b * (b * c)⁻¹ := by
          rw [mul_assoc _ b, mul_assoc _ _ c]
          congr 1
          rw [eq_mul_inv_iff_mul_eq, mul_assoc, h]; simp [mul_assoc]
      _ = c * (b * c * P₃ * (b * c)⁻¹) := by
          rw [mul_assoc (b * c), hPb'.eq, ← mul_assoc, ← h]; simp [mul_assoc]
  congr 1
  · have e : b⁻¹ * c⁻¹ * b = c * b⁻¹ * c⁻¹ :=
      calc b⁻¹ * c⁻¹ * b = b⁻¹ * c⁻¹ * (b * c * b) * b⁻¹ * c⁻¹ := by simp [mul_assoc]
        _ = b⁻¹ * c⁻¹ * (c * b * c) * b⁻¹ * c⁻¹ := by rw [hbr]
        _ = _ := by simp [mul_assoc]
    rw [e]
    calc c⁻¹ * (inclusion _ X * (c * b⁻¹ * c⁻¹) * (b * c * P₃ * (b * c)⁻¹)) * c
        = c⁻¹ * (inclusion _ X * c) * b⁻¹ * c⁻¹ * ((b * c * P₃ * (b * c)⁻¹) * c) := by
          simp [mul_assoc]
      _ = _ := by rw [hXc.eq, hQ.eq]; simp [mul_assoc]
  · funext q
    rw [show c = σ (⟨n + 1, by omega⟩ : Fin (n + 3 - 1)) from natGen_of_lt (by omega), toPerm_σ,
      Function.comp_apply]
    change (Fin.snoc (Fin.snoc ψ r) (ψ (Fin.last n)) : Fin (n + 3) → ℤ)
      (Equiv.swap (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) q) = _
    induction q using Fin.lastCases with
    | last => simp
    | cast q =>
      induction q using Fin.lastCases with
      | last => simp
      | cast q =>
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
          (Fin.ne_of_val_ne (by simp; omega))]
        simp

/-- Kinks on the last strand, framed as that strand, are stabilisations. -/
theorem presented_addKinks (v : BraidWord (m + 1)) (o : Bool) (φ : Fin (m + 1) → ℤ) :
    ∀ N, presented (ofWord (addKinks v o N))
        (fun q : Fin (m + N + 1) => φ ⟨min q m, by omega⟩) = presented (ofWord v) φ
  | 0 => congrArg _ (funext fun q => congrArg φ (Fin.ext (by
      have := q.isLt; show min (q : ℕ) m = q; omega)))
  | N + 1 => by
    rw [ofWord_addKinks_succ, ← presented_addKinks v o φ N,
      ← presented_stabilization (ofWord (addKinks v o N)) _ o]
    congr 1
    funext q
    induction q using Fin.lastCases with
    | last =>
      rw [show Fin.last (m + (N + 1)) = Fin.last (m + N + 1) from rfl, Fin.snoc_last]
      exact congrArg φ (Fin.ext (by simp only [Fin.val_last]; omega))
    | cast p => rw [Fin.snoc_castSucc]; rfl

/-- A doubled chain of kinks twists the last pair once for each kink. -/
theorem presented_doubledKinks {E : List (ℕ × Bool)} (hE : ∀ a ∈ E, a.1 + 2 ≤ m + 2)
    (o : Bool) :
    ∀ (N k : ℕ) (ψ : Fin (m + 2 * N + 2) → ℤ),
      (∀ q, ψ (toPerm (lettersValue _ (E ++ doubledKinks m o N)) q) = ψ q) →
      presented (lettersValue _ (E ++ doubledKinks m o N) *
          letterElement (m + 2 * N + 2) (m + 2 * N, o) ^ (2 * k)) ψ =
        presented (lettersValue (m + 2) E * letterElement (m + 2) (m, o) ^ (2 * (k + N)))
          (ψ ∘ Fin.castLE (by omega : m + 2 ≤ m + 2 * N + 2))
  | 0, k, ψ, _ => by
    rw [doubledKinks, List.append_nil]
    rfl
  | N + 1, k, ψ, hψ => by
    have hM : m + 2 * N + 2 ≤ m + 2 * (N + 1) + 2 := by omega
    set C := lettersValue (m + 2 * N + 2) (E ++ doubledKinks m o N)
    set φ : Fin (m + 2 * N + 2) → ℤ := ψ ∘ Fin.castLE hM
    have hC : lettersValue (m + 2 * (N + 1) + 2) (E ++ doubledKinks m o (N + 1)) =
        inclusion hM C * lettersValue (m + 2 * (N + 1) + 2)
          ((gridLetters 2 2).map fun a => (m + 2 * N + a, o)) := by
      rw [doubledKinks, ← List.append_assoc, lettersValue_append,
        lettersValue_eq_inclusion hM fun a ha => ?_]
      rcases List.mem_append.1 ha with h | h
      · have := hE a h; omega
      · exact add_two_le_of_mem_doubledKinks h
    have hpure : ∀ {M : ℕ} (i : ℕ) (j : ℕ),
        toPerm (letterElement M (i, o) ^ (2 * j)) = 1 := fun {M} i j => by
      rw [pow_mul, map_pow, map_pow]
      cases o <;>
        simp [letterElement, natGen] <;> split_ifs <;> simp [pow_two]
    have hφ : ∀ q, φ (toPerm C q) = φ q := (apply_doubledKinks_succ hE o N hψ).2
    have hG : ∀ j, lettersValue (m + 2 * (N + 1) + 2)
          ((gridLetters 2 2).map fun a => (m + 2 * N + a, o)) *
        letterElement (m + 2 * (N + 1) + 2) (m + 2 * (N + 1), o) ^ (2 * j) =
      letterElement (m + 2 * (N + 1) + 2) (m + 2 * N, o) ^ (2 * j) *
        lettersValue (m + 2 * (N + 1) + 2)
          ((gridLetters 2 2).map fun a => (m + 2 * N + a, o)) := fun j => by
      rw [pow_mul, pow_mul]
      exact (SemiconjBy.pow_right (lettersValue_grid_mul_sq (by omega) o) j)
    have hinc : inclusion hM (letterElement (m + 2 * N + 2) (m + 2 * N, o)) =
        letterElement (m + 2 * (N + 1) + 2) (m + 2 * N, o) := by
      cases o <;> simp [letterElement, inclusion_natGen hM
        (show m + 2 * N < m + 2 * N + 2 - 1 by omega)]
    obtain ⟨hnew, -⟩ := apply_doubledKinks_succ hE o N hψ
    have hψe : ψ = Fin.snoc (Fin.snoc φ (φ (Fin.last (m + 2 * N)).castSucc))
        (φ (Fin.last (m + 2 * N + 1))) := funext fun q => by
      induction q using Fin.lastCases with
      | last =>
        exact ((Fin.snoc_last (α := fun _ => ℤ) _ _).trans
          ((hnew 1 one_lt_two (by omega)).trans (congrArg ψ (Fin.ext (by simp; omega))))).symm
      | cast q =>
        refine Eq.trans ?_ (Fin.snoc_castSucc (α := fun _ => ℤ) _ _ q).symm
        induction q using Fin.lastCases with
        | last =>
          exact ((Fin.snoc_last (α := fun _ => ℤ) _ _).trans
            ((hnew 0 two_pos (by omega)).trans (congrArg ψ (Fin.ext (by simp; omega))))).symm
        | cast q => exact (Fin.snoc_castSucc (α := fun _ => ℤ) _ φ q).symm
    rw [hC, mul_assoc, hG, ← mul_assoc, ← hinc, ← map_pow, ← map_mul]
    refine (congrArg (presented _) hψe).trans
      ((presented_kink (C * letterElement (m + 2 * N + 2) (m + 2 * N, o) ^ (2 * k)) φ
        o).trans ?_)
    rw [mul_assoc, ← pow_add, show 2 * k + 2 = 2 * (k + 1) by ring,
      presented_doubledKinks hE o N (k + 1) φ hφ, show k + 1 + N = k + (N + 1) by omega]
    rfl

end Export.ClosureSurgery

end
