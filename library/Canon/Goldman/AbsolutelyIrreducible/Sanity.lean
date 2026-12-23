import Canon.Goldman.AbsolutelyIrreducible
import Mathlib.Algebra.Group.Int.TypeTags

/-!
# Absolute irreducibility: tests

Over `ℝ` and `ℂ` the complex action is that of the same matrix; representations in `GL(1)` are
irreducible and those in `GL(0)` are not; the trivial representation in `GL(2)` is not; the
rotation by a quarter turn has no real invariant line but is not absolutely irreducible, and two
non-commuting triangular matrices generate an absolutely irreducible representation.  No
representation by upper triangular matrices is absolutely irreducible, though that of all of them
is no direct sum and commutes with the scalar matrices only.
-/

noncomputable section

namespace Goldman

namespace AbsolutelyIrreducibleSanity

/-- The complex action is by the matrix with the same entries. -/
theorem complexAction_apply_real {π : Type*} [Monoid π] {n : ℕ}
    (φ : π →* (Matrix (Fin n) (Fin n) ℝ)ˣ) (γ : π) (v : Fin n → ℂ) :
    complexAction φ γ v = ((φ γ : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal).mulVec v := by
  show (((φ γ : Matrix (Fin n) (Fin n) ℝ).map (complexEmbedding ℝ))).mulVec v = _
  congr 2
  funext r
  simp [complexEmbedding]

/-- Over `ℂ` it is the matrix itself. -/
theorem complexAction_apply_complex {π : Type*} [Monoid π] {n : ℕ}
    (φ : π →* (Matrix (Fin n) (Fin n) ℂ)ˣ) (γ : π) (v : Fin n → ℂ) :
    complexAction φ γ v = (φ γ : Matrix (Fin n) (Fin n) ℂ).mulVec v := by
  show (((φ γ : Matrix (Fin n) (Fin n) ℂ).map (complexEmbedding ℂ))).mulVec v = _
  congr 1
  ext i j
  simp [complexEmbedding]

variable {π : Type*} [Monoid π]

/-- Irreducible means: some vector is nonzero and the invariant subspaces are trivial. -/
theorem isAbsolutelyIrreducible_iff {n : ℕ} {K : Type*} [RCLike K]
    (φ : π →* (Matrix (Fin n) (Fin n) K)ˣ) :
    IsAbsolutelyIrreducible φ ↔ 0 < n ∧
      ∀ W : Submodule ℂ (Fin n → ℂ), (∀ γ, ∀ v ∈ W, complexAction φ γ v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  constructor
  · intro h
    have h' : IsSimpleOrder (Subrepresentation (complexAction φ)) := h
    constructor
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain ⟨a, b, hab⟩ := h'.exists_pair_ne
        exact absurd (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)) hab
      · exact hn
    · intro W hW
      rcases h'.eq_bot_or_eq_top ⟨W, fun γ v hv => hW γ v hv⟩ with h1 | h1
      · exact Or.inl (congrArg Subrepresentation.toSubmodule h1)
      · exact Or.inr (congrArg Subrepresentation.toSubmodule h1)
  · rintro ⟨hn, hW⟩
    have : Nontrivial (Subrepresentation (complexAction φ)) := by
      refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
      have h1 : (⊥ : Submodule ℂ (Fin n → ℂ)) = ⊤ := congrArg Subrepresentation.toSubmodule h
      have h2 : (Pi.single (⟨0, hn⟩ : Fin n) (1 : ℂ)) ∈ (⊥ : Submodule ℂ (Fin n → ℂ)) := by
        rw [h1]; trivial
      simpa using congrFun ((Submodule.mem_bot ℂ).1 h2) ⟨0, hn⟩
    refine ⟨fun U => ?_⟩
    rcases hW U.toSubmodule (fun γ v hv => U.apply_mem_toSubmodule γ hv) with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)

/-- Every representation in `GL(1)` is absolutely irreducible, none in `GL(0)` is. -/
theorem isAbsolutelyIrreducible_small {K : Type*} [RCLike K]
    (φ : π →* (Matrix (Fin 1) (Fin 1) K)ˣ) (ψ : π →* (Matrix (Fin 0) (Fin 0) K)ˣ) :
    IsAbsolutelyIrreducible φ ∧ ¬ IsAbsolutelyIrreducible ψ := by
  constructor
  · rw [isAbsolutelyIrreducible_iff]
    refine ⟨one_pos, fun W _ => ?_⟩
    by_cases hW : W = ⊥
    · exact Or.inl hW
    · obtain ⟨v, hv, hv0⟩ := W.exists_mem_ne_zero_of_ne_bot hW
      refine Or.inr (eq_top_iff.2 fun w _ => ?_)
      have hv1 : v 0 ≠ 0 := fun h => hv0 (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
      have : w = (w 0 / v 0) • v := funext fun i => by
        rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hv1]
      rw [this]
      exact W.smul_mem _ hv
  · rw [isAbsolutelyIrreducible_iff]
    exact fun h => absurd h.1 (lt_irrefl 0)

/-- The trivial representation in `GL(2)` is not irreducible. -/
theorem not_isAbsolutelyIrreducible_one :
    ¬ IsAbsolutelyIrreducible (1 : π →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ) := by
  rw [isAbsolutelyIrreducible_iff]
  rintro ⟨-, h⟩
  rcases h (Submodule.span ℂ {![1, 0]}) (fun γ v hv => by
      rw [complexAction_apply_complex]
      simpa using hv) with h1 | h1
  · rw [Submodule.span_singleton_eq_bot] at h1
    simpa using congrFun h1 0
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (show (![0, 1] : Fin 2 → ℂ) ∈ Submodule.span ℂ {![1, 0]} by rw [h1]; trivial)
    simpa using congrFun hc 1

/-- The rotation by a quarter turn, as an invertible real matrix. -/
def quarterTurn : (Matrix (Fin 2) (Fin 2) ℝ)ˣ where
  val := !![0, -1; 1, 0]
  inv := !![0, 1; -1, 0]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

/-- The rotation by a quarter turn fixes no real line but is not absolutely irreducible. -/
theorem quarterTurn_not_isAbsolutelyIrreducible :
    ¬ IsAbsolutelyIrreducible (zpowersHom (Matrix (Fin 2) (Fin 2) ℝ)ˣ quarterTurn) ∧
      ∀ v : Fin 2 → ℝ, ∀ c : ℝ, quarterTurn.1.mulVec v = c • v → v = 0 := by
  constructor
  · rw [isAbsolutelyIrreducible_iff]
    rintro ⟨-, h⟩
    set φ := zpowersHom (Matrix (Fin 2) (Fin 2) ℝ)ˣ quarterTurn
    have h1 : ∀ v, complexAction φ (Multiplicative.ofAdd 1) v = ![-(v 1), v 0] := fun v => by
      rw [complexAction_apply_real]
      ext i
      fin_cases i <;> simp [φ, quarterTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    set W : Submodule ℂ (Fin 2 → ℂ) := Submodule.span ℂ {![1, -Complex.I]} with hW
    have hmem : ∀ k : Multiplicative ℤ, ∀ v ∈ W, complexAction φ k v ∈ W := by
      have hgen : ∀ v ∈ W, complexAction φ (Multiplicative.ofAdd 1) v = Complex.I • v := by
        intro v hv
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
        rw [h1]
        ext i
        fin_cases i <;> simp
        all_goals first | ring1 | linear_combination c * Complex.I_sq
      intro k
      induction k using Multiplicative.rec with
      | _ k =>
      induction k using Int.induction_on with
      | zero => intro v hv; simpa using hv
      | succ m ih =>
        intro v hv
        rw [ofAdd_add, map_mul]
        show complexAction φ _ (complexAction φ _ v) ∈ W
        rw [hgen v hv, map_smul]
        exact W.smul_mem _ (ih v hv)
      | pred m ih =>
        intro v hv
        have h2 : complexAction φ (Multiplicative.ofAdd (-1)) v = (-Complex.I) • v := by
          have h3 : complexAction φ (Multiplicative.ofAdd (-1))
              (complexAction φ (Multiplicative.ofAdd 1) v) = v := by
            show ((complexAction φ (Multiplicative.ofAdd (-1))) *
              (complexAction φ (Multiplicative.ofAdd 1))) v = v
            rw [← map_mul, ← ofAdd_add]
            simp
          rw [hgen v hv, map_smul] at h3
          calc complexAction φ (Multiplicative.ofAdd (-1)) v
              = (-Complex.I) • (Complex.I • complexAction φ (Multiplicative.ofAdd (-1)) v) := by
                rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
            _ = (-Complex.I) • v := by rw [h3]
        rw [sub_eq_add_neg, ofAdd_add, map_mul]
        show complexAction φ _ (complexAction φ _ v) ∈ W
        rw [h2, map_smul]
        exact W.smul_mem _ (ih v hv)
    rcases h W hmem with h2 | h2
    · rw [hW, Submodule.span_singleton_eq_bot] at h2
      simpa using congrFun h2 0
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
        (show (![0, 1] : Fin 2 → ℂ) ∈ Submodule.span ℂ {![1, -Complex.I]} by rw [← hW, h2]; trivial)
      have e0 := congrFun hc 0
      have e1 := congrFun hc 1
      simp at e0 e1
      subst e0
      simp at e1
  · intro v c hv
    have e0 := congrFun hv 0
    have e1 := congrFun hv 1
    simp [quarterTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    have h0 : v 0 * (1 + c ^ 2) = 0 := by
      linear_combination e1 - c * e0
    have hv0 : v 0 = 0 := (mul_eq_zero.1 h0).resolve_right (by positivity)
    funext i
    fin_cases i
    · exact hv0
    · simpa [hv0] using e0

/-- Representations in `GL(2)` by upper triangular matrices are not absolutely irreducible: the first
coordinate line is invariant. -/
theorem not_isAbsolutelyIrreducible_of_triangular (φ : π →* (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
    (hφ : ∀ γ, (φ γ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0) : ¬ IsAbsolutelyIrreducible φ := by
  rw [isAbsolutelyIrreducible_iff]
  rintro ⟨-, h⟩
  rcases h (Submodule.span ℂ {![1, 0]}) (fun γ v hv => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      refine Submodule.mem_span_singleton.2 ⟨c * (φ γ : Matrix (Fin 2) (Fin 2) ℝ) 0 0, ?_⟩
      rw [complexAction_apply_real]
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hφ, mul_comm]) with h1 | h1
  · rw [Submodule.span_singleton_eq_bot] at h1
    simpa using congrFun h1 0
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (show (![0, 1] : Fin 2 → ℂ) ∈ Submodule.span ℂ {![1, 0]} by rw [h1]; trivial)
    simpa using congrFun hc 1

/-- The unipotent matrices of the two triangles. -/
def upper : (Matrix (Fin 2) (Fin 2) ℝ)ˣ where
  val := !![1, 1; 0, 1]
  inv := !![1, -1; 0, 1]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

/-- The lower unipotent matrix. -/
def lower : (Matrix (Fin 2) (Fin 2) ℝ)ˣ where
  val := !![1, 0; 1, 1]
  inv := !![1, 0; -1, 1]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

/-- A representation whose image contains both unipotent matrices is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_of_unipotents (φ : π →* (Matrix (Fin 2) (Fin 2) ℝ)ˣ) {a b : π}
    (ha : φ a = upper) (hb : φ b = lower) : IsAbsolutelyIrreducible φ := by
  rw [isAbsolutelyIrreducible_iff]
  refine ⟨two_pos, fun W hW => ?_⟩
  by_cases h0 : W = ⊥
  · exact Or.inl h0
  refine Or.inr (eq_top_iff.2 ?_)
  obtain ⟨v, hv, hv0⟩ := W.exists_mem_ne_zero_of_ne_bot h0
  have hA : ∀ w ∈ W, (![w 1, 0] : Fin 2 → ℂ) ∈ W := fun w hw => by
    have h := W.sub_mem (hW a w hw) hw
    rw [complexAction_apply_real, ha] at h
    convert h using 1
    ext i
    fin_cases i <;> simp [upper, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hB : ∀ w ∈ W, (![0, w 0] : Fin 2 → ℂ) ∈ W := fun w hw => by
    have h := W.sub_mem (hW b w hw) hw
    rw [complexAction_apply_real, hb] at h
    convert h using 1
    ext i
    fin_cases i <;> simp [lower, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hkey : ∃ c : ℂ, c ≠ 0 ∧ (![c, 0] : Fin 2 → ℂ) ∈ W := by
    by_cases h1 : v 1 = 0
    · refine ⟨v 0, fun h => hv0 (funext fun i => ?_), by simpa using hA _ (hB v hv)⟩
      fin_cases i <;> simp [h, h1]
    · exact ⟨v 1, h1, hA v hv⟩
  obtain ⟨c, hc, hcW⟩ := hkey
  have hdW : (![0, c] : Fin 2 → ℂ) ∈ W := by simpa using hB _ hcW
  intro w _
  have hw : w = (w 0 / c) • ![c, 0] + (w 1 / c) • ![0, c] := by
    ext i
    fin_cases i <;> simp [div_mul_cancel₀ _ hc]
  rw [hw]
  exact W.add_mem (W.smul_mem _ hcW) (W.smul_mem _ hdW)

end AbsolutelyIrreducibleSanity

end Goldman

end
