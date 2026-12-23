import Canon.AlgebraicGeometry.FlagVariety.Schubert

open MvPolynomial Equiv

namespace Equiv.Perm

private theorem isReducedWord_of_forall_le_schubert (n : ℕ) (l : List (Fin n))
    (h : ∀ l' : List (Fin n), (l'.map (coxeterGen n)).prod = (l.map (coxeterGen n)).prod →
      l.length ≤ l'.length) : IsReducedWord n l := by
  show sInf {m | ∃ l' : List (Fin n), l'.length = m ∧
    (l'.map (coxeterGen n)).prod = (l.map (coxeterGen n)).prod} = l.length
  have hl : l.length ∈ {m | ∃ l' : List (Fin n), l'.length = m ∧
      (l'.map (coxeterGen n)).prod = (l.map (coxeterGen n)).prod} := ⟨l, rfl, rfl⟩
  obtain ⟨l', hl', hp⟩ := Nat.sInf_mem ⟨_, hl⟩
  refine le_antisymm (Nat.sInf_le hl) ?_
  rw [← hl']
  exact h l' hp

private theorem reducedWord_eq_schubert (n : ℕ) (w : Perm (Fin (n + 1))) (l : List (Fin n))
    (hw : (l.map (coxeterGen n)).prod = w) (hred : IsReducedWord n l)
    (huniq : ∀ l' : List (Fin n), l'.length = l.length → (l'.map (coxeterGen n)).prod = w →
      l' = l) : reducedWord n w = l := by
  have hspec : IsReducedWord n (reducedWord n w) ∧
      ((reducedWord n w).map (coxeterGen n)).prod = w :=
    reducedWord_spec n w
  refine huniq _ ?_ hspec.2
  have h1 := hspec.1
  have h2 : coxeterLength n (l.map (coxeterGen n)).prod = l.length := hred
  unfold IsReducedWord at h1
  rw [hspec.2] at h1
  rw [hw] at h2
  exact h1.symm.trans h2

private theorem coxeterLength_le_schubert (n : ℕ) (l : List (Fin n)) :
    coxeterLength n (l.map (coxeterGen n)).prod ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, rfl⟩

/-- In `S_2`, `w₀ = s_1`. -/
private theorem longestElement_one_schubert : longestElement 1 = coxeterGen 1 0 := by
  have hmax : coxeterLength 1 (coxeterGen 1 0) ≤ coxeterLength 1 (longestElement 1) :=
    Classical.choose_spec (Finite.exists_max (coxeterLength 1)) _
  have h1 : 1 ≤ coxeterLength 1 (coxeterGen 1 0) := by
    refine le_csInf ⟨1, [0], rfl, by simp⟩ ?_
    rintro m ⟨l, rfl, hl⟩
    rcases l with _ | ⟨a, l⟩
    · exact absurd hl (by decide)
    · simp
  have h0 : coxeterLength 1 1 = 0 :=
    Nat.le_zero.1 (coxeterLength_le_schubert 1 [])
  have key : ∀ w : Perm (Fin 2), w = 1 ∨ w = coxeterGen 1 0 := by decide
  rcases key (longestElement 1) with h | h
  · rw [h, h0] at hmax
    omega
  · exact h

/-- In `S_3`, `w₀ = Fin.revPerm`. -/
private theorem longestElement_two_schubert : longestElement 2 = Fin.revPerm := by
  have hmax : coxeterLength 2 Fin.revPerm ≤ coxeterLength 2 (longestElement 2) :=
    Classical.choose_spec (Finite.exists_max (coxeterLength 2)) _
  have h3 : 3 ≤ coxeterLength 2 Fin.revPerm := by
    refine le_csInf ⟨3, [0, 1, 0], rfl, by decide⟩ ?_
    rintro m ⟨l, rfl, hl⟩
    match l, hl with
    | [], hl => exact absurd hl (by decide)
    | [a], hl => revert hl; fin_cases a <;> decide
    | [a, b], hl => revert hl; fin_cases a <;> fin_cases b <;> decide
    | _ :: _ :: _ :: _, _ => simp
  have key : ∀ w : Perm (Fin 3), w = Fin.revPerm ∨
      w ∈ ([[], [0], [1], [0, 1], [1, 0]] : List (List (Fin 2))).map
        fun l ↦ (l.map (coxeterGen 2)).prod := by decide
  rcases key (longestElement 2) with h | h
  · exact h
  · obtain ⟨l, hl, hle⟩ := List.mem_map.1 h
    rw [← hle] at hmax
    have := coxeterLength_le_schubert 2 l
    have hl2 : l.length ≤ 2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp
    omega

private theorem isReducedWord_single_schubert (n : ℕ) (i : Fin n) : IsReducedWord n [i] := by
  refine isReducedWord_of_forall_le_schubert n [i] fun l' hl' => ?_
  rcases l' with _ | ⟨a, l'⟩
  · have h := congrArg (fun σ : Perm (Fin (n + 1)) => σ i.castSucc) hl'
    simp [coxeterGen_eq_swap] at h
    exact absurd h (Fin.castSucc_lt_succ (i := i)).ne
  · simp

private theorem reducedWord_coxeterGen_schubert (n : ℕ) (i : Fin n) :
    reducedWord n (coxeterGen n i) = [i] := by
  refine reducedWord_eq_schubert n _ [i] (by simp) (isReducedWord_single_schubert n i)
    fun l' hlen hp => ?_
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hp
  have := congrArg (fun σ : Perm (Fin (n + 1)) => σ a.castSucc) hp
  simp only [coxeterGen_eq_swap, swap_apply_left, swap_apply_def] at this
  congr 1
  split_ifs at this with h1 h2 <;>
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;> omega

private theorem reducedWord_one_schubert (n : ℕ) : reducedWord n 1 = [] :=
  reducedWord_eq_schubert n 1 [] rfl
    (isReducedWord_of_forall_le_schubert n [] fun _ _ => Nat.zero_le _)
    fun _ h _ => List.eq_nil_of_length_eq_zero h

end Equiv.Perm

namespace MvPolynomial

/-- `∂_i f` is the quotient of `f - s_i f` by `x_i - x_{i+1}` (in this sign: `∂_i x_i = 1`). -/
theorem divDiff_int_eq_of_mul_eq {n : ℕ} {i : Fin n} {f g : MvPolynomial (Fin (n + 1)) ℤ}
    (h : (X i.castSucc - X i.succ) * g = f - rename (swap i.castSucc i.succ) f) :
    divDiff ℤ i f = g := by
  have hd : (X i.succ - X i.castSucc : MvPolynomial (Fin (n + 1)) ℤ) ≠ 0 :=
    sub_ne_zero.mpr (X_injective.ne (Fin.castSucc_lt_succ (i := i)).ne')
  have h' : (X i.succ - X i.castSucc) * -g = f - rename (Perm.coxeterGen n i) f := by
    rw [Perm.coxeterGen, ← h]; ring
  have hs : (X i.succ - X i.castSucc) * demazure ℤ i f = f - rename (Perm.coxeterGen n i) f :=
    Classical.epsilon_spec (p := fun Q => (X i.succ - X i.castSucc) * Q =
      f - rename (Perm.coxeterGen n i) f) ⟨-g, h'⟩
  rw [divDiff, LinearMap.neg_apply, mul_left_cancel₀ hd (hs.trans h'.symm), neg_neg]

/-- If `l₀` is the only reduced word of `w`, then `∂_w = ∂_{i₁} ∘ ⋯ ∘ ∂_{iₘ}` along `l₀`
(in this order: `∂_{iₘ}` is applied first). -/
theorem divDiffOfPerm_int_eq_foldr {n : ℕ} {w : Perm (Fin (n + 1))} (l₀ : List (Fin n))
    (hw : (l₀.map (Perm.coxeterGen n)).prod = w) (hred : Perm.IsReducedWord n l₀)
    (huniq : ∀ l : List (Fin n), l.length = l₀.length →
      (l.map (Perm.coxeterGen n)).prod = w → l = l₀) (f : MvPolynomial (Fin (n + 1)) ℤ) :
    divDiffOfPerm ℤ w f = l₀.foldr (fun i ↦ divDiff ℤ i) f := by
  rw [divDiffOfPerm, Perm.reducedWord_eq_schubert n w l₀ hw hred huniq]
  clear hw hred huniq
  induction l₀ with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih]; rfl

/-- In `S_2`: `X_id = 𝔖_{id} = ∂_{w₀} x_0 = 1` (`∂_w X_{w⁻¹} = X_id = 1` at `w = w₀`). -/
theorem schubertPolynomial_int_inv_one_two : schubertPolynomial ℤ (1 : Perm (Fin 2))⁻¹ = 1 := by
  rw [schubertPolynomial, inv_inv, one_mul, Perm.longestElement_one_schubert, divDiffOfPerm,
    Perm.reducedWord_coxeterGen_schubert]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  apply divDiff_int_eq_of_mul_eq
  simp [Fin.prod_univ_two]

/-- In `S_2`: the Schubert class `X_id` is the unit `1` of the coinvariant ring. -/
theorem schubertClass_one_two : schubertClass (1 : Perm (Fin 2)) = 1 := by
  rw [schubertClass, schubertPolynomial_int_inv_one_two, map_one]

/-- In `S_3`: `X_{w₀} = 𝔖_{w₀⁻¹} = x_0² x_1` (the normalisation `X_{w₀} = x_1^{n-1} ⋯ x_{n-1}`). -/
theorem schubertPolynomial_int_inv_revPerm_three :
    schubertPolynomial ℤ (Fin.revPerm : Perm (Fin 3))⁻¹ = X 0 ^ 2 * X 1 := by
  rw [schubertPolynomial, inv_inv, Perm.longestElement_two_schubert,
    show (Fin.revPerm : Perm (Fin 3)) * Fin.revPerm = 1 by decide, divDiffOfPerm,
    Perm.reducedWord_one_schubert]
  simp [Fin.prod_univ_three]

/-- In `S_3`: `X_{s_1} = 𝔖_{s_1} = ∂_1 ∂_2 X_{w₀} = x_0`. -/
private theorem schubertPolynomial_int_inv_swap_three :
    schubertPolynomial ℤ (swap 0 1 : Perm (Fin 3))⁻¹ = X 0 := by
  have hred : Perm.IsReducedWord 2 [1, 0] := by
    refine Perm.isReducedWord_of_forall_le_schubert 2 _ fun l hl ↦ ?_
    match l, hl with
    | [], hl => exact absurd hl (by decide)
    | [a], hl => revert hl; fin_cases a <;> decide
    | _ :: _ :: _, _ => simp
  have huniq : ∀ l : List (Fin 2), l.length = [1, 0].length →
      (l.map (Perm.coxeterGen 2)).prod = swap 0 1 * Fin.revPerm → l = [1, 0] := by
    intro l hlen hl
    match l, hlen, hl with
    | [a, b], _, hl => revert hl; fin_cases a <;> fin_cases b <;> decide
  rw [schubertPolynomial, inv_inv, Perm.longestElement_two_schubert,
    divDiffOfPerm_int_eq_foldr [1, 0] (by decide) hred huniq]
  have h0 : divDiff ℤ (0 : Fin 2) (∏ j : Fin 3, X j ^ (2 - (j : ℕ))) = X 0 * X 1 := by
    apply divDiff_int_eq_of_mul_eq
    simp [Fin.prod_univ_three]
    ring
  have h1 : divDiff ℤ (1 : Fin 2) (X 0 * X 1) = X 0 := by
    apply divDiff_int_eq_of_mul_eq
    simp [show (swap (1 : Fin 3) 2) 0 = 0 from by decide]
    ring
  simp only [List.foldr_cons, List.foldr_nil, h0, h1]

/-- In `S_3`: `∂_{s_1} X_{s_1} = 1` (the identity `∂_w X_{w⁻¹} = X_id = 1` at `w = s_1`). -/
theorem divDiff_schubertPolynomial_int_inv_swap_three :
    divDiff ℤ 0 (schubertPolynomial ℤ (swap 0 1 : Perm (Fin 3))⁻¹) = 1 := by
  rw [schubertPolynomial_int_inv_swap_three]
  apply divDiff_int_eq_of_mul_eq
  simp

/-- In `S_3`: `X_{s_1 s_2} = 𝔖_{s_2 s_1} = ∂_2 X_{w₀} = x_0²` (the other labelling gives
`𝔖_{s_1 s_2} = x_0 x_1`). -/
private theorem schubertPolynomial_int_inv_cycle_three :
    schubertPolynomial ℤ (swap 0 1 * swap 1 2 : Perm (Fin 3))⁻¹ = X 0 ^ 2 := by
  rw [schubertPolynomial, inv_inv, Perm.longestElement_two_schubert,
    show (swap 0 1 * swap 1 2 : Perm (Fin 3)) * Fin.revPerm = Perm.coxeterGen 2 1 by decide,
    divDiffOfPerm, Perm.reducedWord_coxeterGen_schubert]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  apply divDiff_int_eq_of_mul_eq
  simp [Fin.prod_univ_three, show (swap (1 : Fin 3) 2) 0 = 0 from by decide]
  ring

/-- Williamson's labelling `X_w = ∂_{w w₀} X_{w₀} = 𝔖_{w⁻¹}`: `X_id = 1` (in `S_2`), and in `S_3`
`X_{s_1} = x_1` and `X_{s_1 s_2} = x_1²` (here `x_1 = X 0`; `𝔖_{s_1 s_2} = x_1 x_2`). -/
theorem schubertClass_labelling :
    schubertClass (1 : Perm (Fin 2)) = 1 ∧
      schubertClass (swap 0 1 : Perm (Fin 3)) = Ideal.Quotient.mk _ (X 0) ∧
      schubertClass (swap 0 1 * swap 1 2 : Perm (Fin 3)) = Ideal.Quotient.mk _ (X 0 ^ 2) :=
  ⟨schubertClass_one_two, by rw [schubertClass, schubertPolynomial_int_inv_swap_three],
    by rw [schubertClass, schubertPolynomial_int_inv_cycle_three]⟩

/-- The coinvariant ring is not the zero ring: `1 = X_id ≠ 0` in `C` (`I⁺` is proper). -/
theorem coinvariantRing_one_ne_zero (n : ℕ) : (1 : CoinvariantRing n) ≠ 0 := by
  intro h
  have h1 := Ideal.Quotient.eq_zero_iff_mem.1 ((map_one (Ideal.Quotient.mk _)).trans h)
  have h2 := (Ideal.span_le (I := RingHom.ker
    (constantCoeff : MvPolynomial (Fin (n + 1)) ℤ →+* ℤ))).2 (fun f hf ↦ hf.2) h1
  simp at h2

end MvPolynomial

namespace FlagVariety

/-- Test group `GL(ℚ²)` acting on `ℚ²`. -/
noncomputable abbrev toyRep : Representation ℚ ((Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ)) (Fin 2 → ℚ) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom

/-- The coordinate swap of `ℚ²`. -/
noncomputable abbrev toySwap : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearEquiv.funCongrLeft ℚ ℚ (Equiv.swap 0 1)

/-- The coordinate line `ℚ eᵢ`. -/
abbrev toyLine (i : Fin 2) : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ {Pi.single i 1}

theorem toy_out_swap :
    Quotient.out (toySwap : FlagVariety (⊥ : Subgroup ((Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ)))) =
      toySwap := by
  have := QuotientGroup.eq.1
    (QuotientGroup.out_eq' (toySwap : FlagVariety (⊥ : Subgroup ((Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ)))))
  rwa [Subgroup.mem_bot, inv_mul_eq_one] at this

/-- With `𝔫 = ℚ e₀`, `x = e₁*` lies over the base point `1·B` of `g̃*` but not over `s·B`:
the condition is `x|_{g·𝔫} = 0`, twisted by the point. -/
theorem grothendieckSpringer_toy :
    ((LinearMap.proj 1 : Module.Dual ℚ (Fin 2 → ℚ)), ((1 : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ)) :
      FlagVariety (⊥ : Subgroup ((Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ))))) ∈
        grothendieckSpringer toyRep (toyLine 0) ⊥ ∧
    ((LinearMap.proj 1 : Module.Dual ℚ (Fin 2 → ℚ)), (toySwap :
      FlagVariety (⊥ : Subgroup ((Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ))))) ∉
        grothendieckSpringer toyRep (toyLine 0) ⊥ := by
  constructor
  · refine ⟨1, rfl, fun y hy ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    simp
  · rintro ⟨g, hg, h⟩
    have hg' : g = toySwap := by
      have := QuotientGroup.eq.1 hg
      rwa [Subgroup.mem_bot, inv_mul_eq_one] at this
    subst hg'
    have := h (Pi.single 0 1) (Submodule.mem_span_singleton_self _)
    simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply] at this

/-- Over the base point the fibre of `g̃* → G/B` is `(𝔟/𝔫)^* ⊆ g*`, i.e. `{x | x|_𝔫 = 0}`, when `B`
stabilises `𝔫`. -/
theorem mem_grothendieckSpringer_one_iff {k 𝔤 G : Type*} [Field k] [AddCommGroup 𝔤]
    [Module k 𝔤] [Group G] (ρ : Representation k G 𝔤) (𝔫 : Submodule k 𝔤) (B : Subgroup G)
    (hB : ∀ b ∈ B, ∀ y ∈ 𝔫, ρ b y ∈ 𝔫) (x : Module.Dual k 𝔤) :
    (x, ((1 : G) : FlagVariety B)) ∈ grothendieckSpringer ρ 𝔫 B ↔ ∀ y ∈ 𝔫, x y = 0 := by
  constructor
  · rintro ⟨g, hg, h⟩ y hy
    have hgB : g⁻¹ ∈ B := by simpa using QuotientGroup.eq.1 hg
    simpa [Representation.self_inv_apply] using h _ (hB _ hgB y hy)
  · intro h
    exact ⟨1, rfl, fun y hy ↦ by simpa using h y hy⟩

/-- `pr₂` reads `x|_{g𝔟}` on `𝔥` through `g`: at `(e₀*, s·B)`, `pr₂(e₁) = e₀*(s e₁) = 1`. -/
theorem grothendieckSpringerPr_toy :
    ∃ hp : ((LinearMap.proj 0 : Module.Dual ℚ (Fin 2 → ℚ)), (toySwap :
      FlagVariety (⊥ : Subgroup ((Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ))))) ∈
        grothendieckSpringer toyRep (toyLine 0) ⊥,
      (grothendieckSpringerPr toyRep (toyLine 0) (toyLine 1) ⟨_, hp⟩).2
        ⟨Pi.single 1 1, Submodule.mem_span_singleton_self _⟩ = 1 := by
  refine ⟨⟨toySwap, rfl, fun y hy ↦ ?_⟩, ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  · simp [grothendieckSpringerPr, toy_out_swap, LinearEquiv.funCongrLeft_apply,
      LinearMap.funLeft_apply]

end FlagVariety
