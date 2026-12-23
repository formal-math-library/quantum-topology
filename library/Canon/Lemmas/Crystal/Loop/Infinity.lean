/-
The negative part in Kashiwara's grand loop: from the modules `V(λ)` to `f`.
-/
import Canon.Lemmas.Crystal.Loop.LargeWeight
import Canon.Lemmas.Crystal.Loop.TensorModule
import Canon.Lemmas.Crystal.Infinity
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage

/-!
# The crystal lattice of the negative part, from the integrable modules

The grand loop proves that every `(L(λ), B(λ))` is a crystal basis of `V(λ)` and that the
projections `p : V(λ + μ) → V(λ)` are compatible with Kashiwara's operators modulo `q`
(`QuantumGroup.IntegrableModule.RootForm.LoopOutput`).  This file deduces the properties of the lattice
`L(∞)` of the negative part `f`, by comparing `f` with `V(λ)` for large `λ`.

## Main definitions

* `QuantumGroup.LusztigAlgebraB.mono C w`: the monomial `f̃_{w₁} ⋯ f̃_{w_r} 1` of a word `w`.
* `QuantumGroup.LusztigAlgebraB.latticePart C ξ`: the `A₀`-span of the monomials of weight `ξ`.
* `QuantumGroup.IntegrableModule.RootForm.LoopOutput C`: the results on the modules `V(λ)` that are used.
* `QuantumGroup.IntegrableModule.RootForm.pullbackLattice C`: the elements `P` of `f` with `P • v_λ` in
  `L(λ)` for all `λ`.

## Main results

For `h : LoopOutput C`:

* `h.proj_mem`, `h.exists_proj_eq`: `p` maps `L(λ + μ)` into `L(λ)`, and onto it in each weight.
* `h.mem_pullbackLattice_of_smul_vector_mem`: for `P` in `f_ξ`, the condition `P • v_λ ∈ L(λ)`
  does not depend on `λ`, as soon as `⟨h_j, λ⟩ ≥ ξ_j` for all `j`.
* `h.kashiwaraF_smul_vector_sub_mem`: `(f̃_i P) • v_λ ≡ f̃_i (P • v_λ)` modulo `q L(λ)`.
* `h.mono_smul_vector_sub_mem`: the monomial of a word in `f` is sent to the monomial of the
  same word in `V(λ)`, modulo `q L(λ)`.
* `h.mem_latticePart_of_smul_vector_mem`: `P` in `f_ξ` with `P • v_λ` in `L(λ)`, for `λ` above
  `ξ`, is an `A₀`-combination of monomials of weight `ξ`.
* `h.kashiwaraE_mem_crystalLattice`, `h.kashiwaraE_mono`: `L(∞)` is stable under `ẽ_i`, which
  sends a monomial to a monomial or into `q L(∞)`, modulo `q L(∞)`.
-/

namespace QuantumGroup

open scoped Pointwise

open Crystal (regularAtZero)

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- The monomial `f̃_{w₁} ⋯ f̃_{w_r} 1` of a word `w = [w₁, …, w_r]` in the negative part. -/
noncomputable def mono (w : List I) : LusztigAlgebraB C :=
  (w.map (kashiwaraF C)).prod 1

/-- The monomial of the empty word is `1`. -/
@[simp]
theorem mono_nil : mono C [] = 1 := by
  rw [mono, List.map_nil, List.prod_nil, Module.End.one_apply]

/-- The monomial of `i :: w` is `f̃_i` of the monomial of `w`. -/
@[simp]
theorem mono_cons (i : I) (w : List I) : mono C (i :: w) = kashiwaraF C i (mono C w) := by
  rw [mono, List.map_cons, List.prod_cons, Module.End.mul_apply, mono]

/-- The monomials lie in `L(∞)`. -/
theorem mono_mem_crystalLattice (w : List I) : mono C w ∈ crystalLattice C :=
  Submodule.subset_span ⟨w, rfl⟩

/-- The monomial of a word `w` has the weight of `w`. -/
theorem mono_mem_weightSpace (w : List I) : mono C w ∈ weightSpace C (LusztigFree.weight w) :=
  kashiwaraF_monomial_mem_weightSpace C w

/-- `L(∞)` is stable under `f̃_i`. -/
theorem kashiwaraF_mem_crystalLattice (i : I) {x : LusztigAlgebraB C}
    (hx : x ∈ crystalLattice C) : kashiwaraF C i x ∈ crystalLattice C :=
  Crystal.apply_mem_monomialSpan (kashiwaraF C) 1 i hx

/-- The part `L(∞)_ξ` of `L(∞)` of weight `ξ`: the `A₀`-span of the monomials of weight `ξ`. -/
noncomputable def latticePart (ξ : I →₀ ℕ) : Submodule regularAtZero (LusztigAlgebraB C) :=
  Submodule.span regularAtZero (mono C '' {w : List I | LusztigFree.weight w = ξ})

/-- The monomial of a word `w` lies in the part of `L(∞)` of the weight of `w`. -/
theorem mono_mem_latticePart (w : List I) : mono C w ∈ latticePart C (LusztigFree.weight w) :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

/-- `L(∞)_ξ` lies in `L(∞)`. -/
theorem latticePart_le_crystalLattice (ξ : I →₀ ℕ) : latticePart C ξ ≤ crystalLattice C :=
  Submodule.span_le.mpr (by
    rintro _ ⟨w, -, rfl⟩
    exact mono_mem_crystalLattice C w)

variable {C} in
/-- `L(∞)_ξ` lies in the weight space `f_ξ`. -/
theorem mem_weightSpace_of_mem_latticePart {ξ : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ latticePart C ξ) : x ∈ weightSpace C ξ := by
  have hle : latticePart C ξ ≤ (weightSpace C ξ).restrictScalars regularAtZero := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw' : LusztigFree.weight w = ξ := hw
    rw [← hw']
    exact mono_mem_weightSpace C w
  exact hle hx

/-- `L(∞)_ξ` is a finitely generated `A₀`-module. -/
theorem latticePart_fg (ξ : I →₀ ℕ) : (latticePart C ξ).FG :=
  Submodule.fg_span ((LusztigFree.finite_setOf_weight_eq ξ).image _)

/-- `ẽ_i` maps `f_ξ` into `f_(ξ - α_i)`; it kills `f_ξ` if `α_i` does not occur in `ξ`. -/
theorem kashiwaraE_mem_weightSpace_sub (i : I) {ξ : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C ξ) : kashiwaraE C i x ∈ weightSpace C (ξ - Finsupp.single i 1) := by
  rcases Nat.eq_zero_or_pos (ξ i) with h0 | h0
  · rw [kashiwaraE_eq_zero_of_mem_weightSpace C i hx h0]
    exact zero_mem _
  · have h1 : ξ - Finsupp.single i 1 + Finsupp.single i 1 = ξ :=
      Finsupp.sub_add_single_one_cancel (by omega)
    rw [← h1] at hx
    exact kashiwaraE_mem_weightSpace C i hx

/-- The class of `x` modulo `q L(∞)` is a member of `B(∞)` if and only if `x` is not in
`q L(∞)` and is congruent to a monomial modulo `q L(∞)`. -/
theorem mk_mem_crystalImage_iff {x : LusztigAlgebraB C} :
    (Submodule.Quotient.mk x :
        LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∈ crystalImage C ↔
      x ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C ∧
        ∃ w : List I, x - mono C w ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
  constructor
  · rintro ⟨h0, w, hw⟩
    exact ⟨fun hx => h0 ((Submodule.Quotient.mk_eq_zero _).mpr hx), w,
      (Submodule.Quotient.eq _).mp hw⟩
  · rintro ⟨h0, w, hw⟩
    exact ⟨fun hx => h0 ((Submodule.Quotient.mk_eq_zero _).mp hx), w,
      (Submodule.Quotient.eq _).mpr hw⟩

/-- `f̃_i` preserves `q L(∞)`. -/
theorem kashiwaraF_mem_X_smul (i : I) {x : LusztigAlgebraB C}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C) :
    kashiwaraF C i x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C :=
  Crystal.apply_mem_X_smul (kashiwaraF C i) (fun _ h => kashiwaraF_mem_crystalLattice C i h) hx

end LusztigAlgebraB

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I)

/-- The results on the integrable modules `V(λ)` from which the crystal basis of the negative
part is deduced: every `(L(λ), B(λ))` is a crystal basis, and the projections
`p : V(λ + μ) → V(λ)`, `P • v ↦ P • v_λ`, commute modulo `q L(λ)` with `f̃_i` on `L(λ + μ)` and
with `ẽ_i` on the monomials whose image is not in `q L(λ)`. -/
structure LoopOutput : Prop where
  /-- `(L(λ), B(λ))` is a crystal basis of `V(λ)`. -/
  basis : ∀ n : I → ℕ, Crystal.IsCrystalBasis (weightSpace C n) (kashiwaraE C n)
    (kashiwaraF C n) (crystalLattice C n) (crystalImage C n)
  /-- `p f̃_i ≡ f̃_i p` modulo `q L(λ)` on `L(λ + μ)`. -/
  proj_lower : ∀ (n m : I → ℕ) (i : I), ∀ x ∈ crystalLattice C (n + m),
    weightProj C n m (kashiwaraF C (n + m) i x) - kashiwaraF C n i (weightProj C n m x) ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n
  /-- `p ẽ_i ≡ ẽ_i p` modulo `q L(λ)` on the monomials that `p` does not send into `q L(λ)`. -/
  proj_raise : ∀ (n m : I → ℕ) (i : I) (w : List I),
    mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
    weightProj C n m (kashiwaraE C (n + m) i (mono C (n + m) w)) -
        kashiwaraE C n i (mono C n w) ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n

variable {C}

/-- `p` sends the monomial of a word to the monomial of the same word, modulo `q L(λ)`. -/
theorem LoopOutput.proj_mono (h : LoopOutput C) (n m : I → ℕ) (w : List I) :
    weightProj C n m (mono C (n + m) w) - mono C n w ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  induction w with
  | nil =>
    rw [mono_nil, mono_nil, weightProj_vector, sub_self]
    exact zero_mem _
  | cons i w ih =>
    rw [mono_cons, mono_cons]
    have h1 := h.proj_lower n m i _ (mono_mem_crystalLattice C (n + m) w)
    have h2 := kashiwaraF_mem_X_smul C n i ih
    rw [map_sub] at h2
    have h3 := add_mem h1 h2
    rwa [sub_add_sub_cancel] at h3

/-- `p` maps `L(λ + μ)` into `L(λ)`. -/
theorem LoopOutput.proj_mem (h : LoopOutput C) (n m : I → ℕ) {x : IntegrableModule.RootForm C (n + m)}
    (hx : x ∈ crystalLattice C (n + m)) : weightProj C n m x ∈ crystalLattice C n := by
  have hle : crystalLattice C (n + m) ≤
      (crystalLattice C n).comap ((weightProj C n m).restrictScalars regularAtZero) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩
    have h1 := Crystal.X_smul_le _ (h.proj_mono n m w)
    have h2 := add_mem h1 (mono_mem_crystalLattice C n w)
    rw [sub_add_cancel] at h2
    exact h2
  exact hle hx

/-- `p` maps `q L(λ + μ)` into `q L(λ)`. -/
theorem LoopOutput.proj_mem_X_smul (h : LoopOutput C) (n m : I → ℕ)
    {x : IntegrableModule.RootForm C (n + m)}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C (n + m)) :
    weightProj C n m x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  rw [Crystal.mem_X_smul_iff] at hx ⊢
  rw [← map_smul]
  exact h.proj_mem n m hx

/-- `p` maps the part of `L(λ + μ)` of weight `λ + μ - ξ` onto the part of `L(λ)` of weight
`λ - ξ`. -/
theorem LoopOutput.exists_proj_eq (h : LoopOutput C) (n m : I → ℕ) {ξ : I →₀ ℕ}
    {y : IntegrableModule.RootForm C n} (hy : y ∈ latticePart C n ξ) :
    ∃ x ∈ latticePart C (n + m) ξ, weightProj C n m x = y := by
  have hle : latticePart C n ξ ≤ (latticePart C (n + m) ξ).map
      ((weightProj C n m).restrictScalars regularAtZero) := by
    refine Crystal.le_of_le_sup_X_smul (latticePart_fg C n ξ) ?_
    conv_lhs => rw [latticePart_eq_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw' : LusztigFree.weight w = ξ := hw
    have h1 : weightProj C n m (mono C (n + m) w) ∈ (latticePart C (n + m) ξ).map
        ((weightProj C n m).restrictScalars regularAtZero) :=
      Submodule.mem_map_of_mem (f := (weightProj C n m).restrictScalars regularAtZero)
        (hw' ▸ mono_mem_latticePart C (n + m) w)
    have h2 : weightProj C n m (mono C (n + m) w) - mono C n w ∈
        (RatFunc.X : RatFunc ℚ) • latticePart C n ξ :=
      mem_X_smul_latticePart C n (h.proj_mono n m w)
        (sub_mem (weightProj_mem_weightSpace C n m (hw' ▸ mono_mem_weightSpace C (n + m) w))
          (hw' ▸ mono_mem_weightSpace C n w))
    have h3 := Submodule.sub_mem_sup h1 h2
    rwa [sub_sub_cancel] at h3
  obtain ⟨x, hx, rfl⟩ := hle hy
  exact ⟨x, hx, rfl⟩

variable (C)

/-- The elements `P` of `f` with `P • v_λ` in `L(λ)` for every `λ`; an `A₀`-submodule of `f`. -/
noncomputable def pullbackLattice : Submodule regularAtZero (LusztigAlgebraB C) :=
  ⨅ n : I → ℕ, (crystalLattice C n).comap ((toVector C n).restrictScalars regularAtZero)

variable {C}

/-- Membership in the pullback of the lattices `L(λ)`. -/
theorem mem_pullbackLattice {P : LusztigAlgebraB C} :
    P ∈ pullbackLattice C ↔ ∀ n : I → ℕ, P • vector C n ∈ crystalLattice C n := by
  rw [pullbackLattice, Submodule.mem_iInf]
  rfl

/-- An element `P` of `f_ξ` with `P • v_λ` in `L(λ)` for one `λ` with `⟨h_j, λ⟩ ≥ ξ_j` for all
`j` has `P • v_μ` in `L(μ)` for every `μ`. -/
theorem LoopOutput.mem_pullbackLattice_of_smul_vector_mem (h : LoopOutput C) {ξ : I →₀ ℕ}
    {P : LusztigAlgebraB C} (hP : P ∈ LusztigAlgebraB.weightSpace C ξ) {n : I → ℕ}
    (hn : ∀ j, ξ j ≤ n j) (hPn : P • vector C n ∈ crystalLattice C n) :
    P ∈ pullbackLattice C := by
  rw [mem_pullbackLattice]
  intro n'
  have h1 : P • vector C (n + n') ∈ crystalLattice C (n + n') := by
    obtain ⟨x, hx, hxP⟩ := h.exists_proj_eq n n' (ξ := ξ)
      ⟨hPn, smul_vector_mem_weightSpace C n hP⟩
    obtain ⟨P', hP', rfl⟩ := exists_smul_vector_of_mem_weightSpace C (n + n') hx.2
    rw [weightProj_smul_vector] at hxP
    have h2 : (P' - P) • vector C n = 0 := by rw [sub_smul, hxP, sub_self]
    have h3 := (smul_vector_eq_zero_iff_of_le C n hn (sub_mem hP' hP)).mp h2
    rw [sub_eq_zero] at h3
    rw [← h3]
    exact hx.1
  rw [add_comm] at h1
  have h4 := h.proj_mem n' n h1
  rwa [weightProj_smul_vector] at h4

/-- Every element of `f` is brought by one power of `q` into all the lattices `L(λ)`. -/
theorem LoopOutput.exists_X_pow_smul_mem_pullbackLattice (h : LoopOutput C)
    (Q : LusztigAlgebraB C) :
    ∃ c : ℕ, (RatFunc.X : RatFunc ℚ) ^ c • Q ∈ pullbackLattice C := by
  have hQ : Q ∈ ⨆ ν : I →₀ ℕ, LusztigAlgebraB.weightSpace C ν := by
    rw [LusztigAlgebraB.iSup_weightSpace]
    trivial
  have hpow : ∀ (M : ℕ) {y : LusztigAlgebraB C}, y ∈ pullbackLattice C →
      (RatFunc.X : RatFunc ℚ) ^ M • y ∈ pullbackLattice C := fun M y hy =>
    Submodule.smul_mem _
      (⟨RatFunc.X ^ M, pow_mem Crystal.X_mem_regularAtZero M⟩ : regularAtZero) hy
  refine Submodule.iSup_induction _ (motive := fun Q => ∃ c : ℕ,
    (RatFunc.X : RatFunc ℚ) ^ c • Q ∈ pullbackLattice C) hQ ?_ ?_ ?_
  · intro ξ Q hQ
    obtain ⟨S, -, hS, hL⟩ := (h.basis (fun j => ξ j)).lattice
    obtain ⟨c, hc⟩ := Crystal.exists_X_pow_smul_mem_span hS (Q • vector C (fun j => ξ j))
    refine ⟨c, h.mem_pullbackLattice_of_smul_vector_mem (Submodule.smul_mem _ _ hQ)
      (n := fun j => ξ j) (fun j => le_rfl) ?_⟩
    rw [smul_assoc, hL]
    exact hc
  · exact ⟨0, by rw [smul_zero]; exact zero_mem _⟩
  · rintro a b ⟨ca, ha⟩ ⟨cb, hb⟩
    refine ⟨ca + cb, ?_⟩
    have e : (RatFunc.X : RatFunc ℚ) ^ (ca + cb) • (a + b) =
        (RatFunc.X : RatFunc ℚ) ^ cb • ((RatFunc.X : RatFunc ℚ) ^ ca • a) +
          (RatFunc.X : RatFunc ℚ) ^ ca • ((RatFunc.X : RatFunc ℚ) ^ cb • b) := by
      rw [smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm cb ca]
    rw [e]
    exact add_mem (hpow cb ha) (hpow ca hb)

/-- For large `⟨h_i, λ⟩`, Kashiwara's operators of `f` and of `V(λ)` agree modulo `q L(λ)` on
`P • v_λ`. -/
theorem LoopOutput.exists_forall_sub_mem (h : LoopOutput C) (i : I) (P : LusztigAlgebraB C) :
    ∃ N : ℕ, ∀ n : I → ℕ, N ≤ n i →
      LusztigAlgebraB.kashiwaraF C i P • vector C n - kashiwaraF C n i (P • vector C n) ∈
          (RatFunc.X : RatFunc ℚ) • crystalLattice C n ∧
        LusztigAlgebraB.kashiwaraE C i P • vector C n - kashiwaraE C n i (P • vector C n) ∈
          (RatFunc.X : RatFunc ℚ) • crystalLattice C n :=
  exists_forall_kashiwara_smul_vector_sub_mem C (fun n i => (h.basis n).stable_e i)
    (fun Q => by
      obtain ⟨c, hc⟩ := h.exists_X_pow_smul_mem_pullbackLattice Q
      refine ⟨c, fun n => ?_⟩
      have h1 := mem_pullbackLattice.mp hc n
      rwa [smul_assoc] at h1) i P

/-- For `P` in the pullback of the lattices, `(f̃_i P) • v_λ ≡ f̃_i (P • v_λ)` modulo `q L(λ)`,
for every `λ`. -/
theorem LoopOutput.kashiwaraF_smul_vector_sub_mem (h : LoopOutput C) (i : I)
    {P : LusztigAlgebraB C} (hP : P ∈ pullbackLattice C) (n : I → ℕ) :
    LusztigAlgebraB.kashiwaraF C i P • vector C n - kashiwaraF C n i (P • vector C n) ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  obtain ⟨N, hN⟩ := h.exists_forall_sub_mem i P
  have h1 := (hN (n + fun _ => N) (Nat.le_add_left N (n i))).1
  have h2 := h.proj_mem_X_smul n (fun _ => N) h1
  rw [map_sub, weightProj_smul_vector] at h2
  have h3 := h.proj_lower n (fun _ => N) i _ (mem_pullbackLattice.mp hP _)
  rw [weightProj_smul_vector] at h3
  have h4 := add_mem h2 h3
  rwa [sub_add_sub_cancel] at h4

/-- The pullback of the lattices `L(λ)` is stable under `f̃_i`. -/
theorem LoopOutput.kashiwaraF_mem_pullbackLattice (h : LoopOutput C) (i : I)
    {P : LusztigAlgebraB C} (hP : P ∈ pullbackLattice C) :
    LusztigAlgebraB.kashiwaraF C i P ∈ pullbackLattice C := by
  rw [mem_pullbackLattice]
  intro n
  have h1 := Crystal.X_smul_le _ (h.kashiwaraF_smul_vector_sub_mem i hP n)
  have h2 := kashiwaraF_mem_crystalLattice C n i (mem_pullbackLattice.mp hP n)
  have h3 := add_mem h1 h2
  rwa [sub_add_cancel] at h3

/-- The pullback of the lattices `L(λ)` is stable under `ẽ_i`. -/
theorem LoopOutput.kashiwaraE_mem_pullbackLattice (h : LoopOutput C) (i : I)
    {P : LusztigAlgebraB C} (hP : P ∈ pullbackLattice C) :
    LusztigAlgebraB.kashiwaraE C i P ∈ pullbackLattice C := by
  rw [mem_pullbackLattice]
  intro n
  obtain ⟨N, hN⟩ := h.exists_forall_sub_mem i P
  have h1 := Crystal.X_smul_le _ (hN (n + fun _ => N) (Nat.le_add_left N (n i))).2
  have h2 := (h.basis (n + fun _ => N)).stable_e i _ (mem_pullbackLattice.mp hP _)
  have h3 := add_mem h1 h2
  rw [sub_add_cancel] at h3
  have h4 := h.proj_mem n (fun _ => N) h3
  rwa [weightProj_smul_vector] at h4

/-- `L(∞)` lies in the pullback of the lattices `L(λ)`. -/
theorem LoopOutput.crystalLattice_le_pullbackLattice (h : LoopOutput C) :
    LusztigAlgebraB.crystalLattice C ≤ pullbackLattice C := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, rfl⟩
  change LusztigAlgebraB.mono C w ∈ pullbackLattice C
  induction w with
  | nil =>
    rw [LusztigAlgebraB.mono_nil, mem_pullbackLattice]
    intro n
    rw [one_smul]
    exact vector_mem_crystalLattice C n
  | cons i w ih =>
    rw [LusztigAlgebraB.mono_cons]
    exact h.kashiwaraF_mem_pullbackLattice i ih

/-- The map `P ↦ P • v_λ` sends `L(∞)` into `L(λ)`. -/
theorem LoopOutput.smul_vector_mem (h : LoopOutput C) {P : LusztigAlgebraB C}
    (hP : P ∈ LusztigAlgebraB.crystalLattice C) (n : I → ℕ) :
    P • vector C n ∈ crystalLattice C n :=
  mem_pullbackLattice.mp (h.crystalLattice_le_pullbackLattice hP) n

/-- The map `P ↦ P • v_λ` sends `q L(∞)` into `q L(λ)`. -/
theorem LoopOutput.smul_vector_mem_X_smul (h : LoopOutput C) {P : LusztigAlgebraB C}
    (hP : P ∈ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) (n : I → ℕ) :
    P • vector C n ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  rw [Crystal.mem_X_smul_iff] at hP ⊢
  rw [← smul_assoc]
  exact h.smul_vector_mem hP n

/-- The map `P ↦ P • v_λ` sends the monomial of a word in `f` to the monomial of the same word
in `V(λ)`, modulo `q L(λ)`. -/
theorem LoopOutput.mono_smul_vector_sub_mem (h : LoopOutput C) (n : I → ℕ) (w : List I) :
    LusztigAlgebraB.mono C w • vector C n - mono C n w ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  induction w with
  | nil =>
    rw [LusztigAlgebraB.mono_nil, mono_nil, one_smul, sub_self]
    exact zero_mem _
  | cons i w ih =>
    rw [LusztigAlgebraB.mono_cons, mono_cons]
    have h1 := h.kashiwaraF_smul_vector_sub_mem i
      (h.crystalLattice_le_pullbackLattice (LusztigAlgebraB.mono_mem_crystalLattice C w)) n
    have h2 := kashiwaraF_mem_X_smul C n i ih
    rw [map_sub] at h2
    have h3 := add_mem h1 h2
    rwa [sub_add_sub_cancel] at h3

/-- An element `P` of `f_ξ` with `P • v_λ` in `L(λ)`, for one `λ` with `⟨h_j, λ⟩ ≥ ξ_j` for all
`j`, lies in the `A₀`-span of the monomials of weight `ξ`. -/
theorem LoopOutput.mem_latticePart_of_smul_vector_mem (h : LoopOutput C) {ξ : I →₀ ℕ}
    {P : LusztigAlgebraB C} (hP : P ∈ LusztigAlgebraB.weightSpace C ξ) {n : I → ℕ}
    (hn : ∀ j, ξ j ≤ n j) (hPn : P • vector C n ∈ crystalLattice C n) :
    P ∈ LusztigAlgebraB.latticePart C ξ := by
  have hle : latticePart C n ξ ≤ (LusztigAlgebraB.latticePart C ξ).map
      ((toVector C n).restrictScalars regularAtZero) := by
    refine Crystal.le_of_le_sup_X_smul (latticePart_fg C n ξ) ?_
    conv_lhs => rw [latticePart_eq_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw' : LusztigFree.weight w = ξ := hw
    have h1 : LusztigAlgebraB.mono C w • vector C n ∈ (LusztigAlgebraB.latticePart C ξ).map
        ((toVector C n).restrictScalars regularAtZero) :=
      Submodule.mem_map_of_mem (f := (toVector C n).restrictScalars regularAtZero)
        (hw' ▸ LusztigAlgebraB.mono_mem_latticePart C w)
    have h2 : LusztigAlgebraB.mono C w • vector C n - mono C n w ∈
        (RatFunc.X : RatFunc ℚ) • latticePart C n ξ :=
      mem_X_smul_latticePart C n (h.mono_smul_vector_sub_mem n w)
        (sub_mem (smul_vector_mem_weightSpace C n (hw' ▸ LusztigAlgebraB.mono_mem_weightSpace C w))
          (hw' ▸ mono_mem_weightSpace C n w))
    have h3 := Submodule.sub_mem_sup h1 h2
    rwa [sub_sub_cancel] at h3
  obtain ⟨P', hP', hPP'⟩ := hle ⟨hPn, smul_vector_mem_weightSpace C n hP⟩
  have h2 : (P' - P) • vector C n = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr hPP'
  have h3 := (smul_vector_eq_zero_iff_of_le C n hn
    (sub_mem (LusztigAlgebraB.mem_weightSpace_of_mem_latticePart hP') hP)).mp h2
  rw [sub_eq_zero] at h3
  rwa [← h3]

/-- An element `P` of `f_ξ` with `P • v_λ` in `q L(λ)`, for one `λ` with `⟨h_j, λ⟩ ≥ ξ_j` for
all `j`, lies in `q` times the `A₀`-span of the monomials of weight `ξ`. -/
theorem LoopOutput.mem_X_smul_latticePart_of_smul_vector_mem (h : LoopOutput C) {ξ : I →₀ ℕ}
    {P : LusztigAlgebraB C} (hP : P ∈ LusztigAlgebraB.weightSpace C ξ) {n : I → ℕ}
    (hn : ∀ j, ξ j ≤ n j)
    (hPn : P • vector C n ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    P ∈ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.latticePart C ξ := by
  rw [Crystal.mem_X_smul_iff] at hPn ⊢
  refine h.mem_latticePart_of_smul_vector_mem (Submodule.smul_mem _ _ hP) hn ?_
  rwa [smul_assoc]

/-- An element `P` of `f_ξ` with `P • v_λ` in `q L(λ)`, for one `λ` with `⟨h_j, λ⟩ ≥ ξ_j` for
all `j`, lies in `q L(∞)`. -/
theorem LoopOutput.mem_X_smul_crystalLattice_of_smul_vector_mem (h : LoopOutput C)
    {ξ : I →₀ ℕ} {P : LusztigAlgebraB C} (hP : P ∈ LusztigAlgebraB.weightSpace C ξ) {n : I → ℕ}
    (hn : ∀ j, ξ j ≤ n j)
    (hPn : P • vector C n ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    P ∈ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C := by
  have h1 := h.mem_X_smul_latticePart_of_smul_vector_mem hP hn hPn
  rw [Crystal.mem_X_smul_iff] at h1 ⊢
  exact LusztigAlgebraB.latticePart_le_crystalLattice C ξ h1

/-- The class of `x` modulo `q L(λ)` is a member of `B(λ)` if and only if `x` is not in
`q L(λ)` and is congruent to a monomial modulo `q L(λ)`. -/
theorem mk_mem_crystalImage_iff {n : I → ℕ} {x : IntegrableModule.RootForm C n} :
    (Submodule.Quotient.mk x :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈
        crystalImage C n ↔
      x ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n ∧
        ∃ w : List I, x - mono C n w ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  constructor
  · rintro ⟨h0, w, hw⟩
    exact ⟨fun hx => h0 ((Submodule.Quotient.mk_eq_zero _).mpr hx), w,
      (Submodule.Quotient.eq _).mp hw⟩
  · rintro ⟨h0, w, hw⟩
    exact ⟨fun hx => h0 ((Submodule.Quotient.mk_eq_zero _).mp hx), w,
      (Submodule.Quotient.eq _).mpr hw⟩

/-- The weight of a word of length at most `K` is at most `K` at every index. -/
theorem weight_apply_le_of_length_le {w : List I} {K : ℕ} (hw : w.length ≤ K) (j : I) :
    LusztigFree.weight w j ≤ K :=
  (Finsupp.le_degree j _).trans ((degree_weight w).le.trans hw)

/-- For a word `w` whose weight is below `λ`, the monomial of `w` in `V(λ)` lies in `q L(λ)` if
and only if the monomial of `w` in `f` lies in `q L(∞)`. -/
theorem LoopOutput.mono_mem_X_smul_iff (h : LoopOutput C) {n : I → ℕ} {w : List I}
    (hn : ∀ j, LusztigFree.weight w j ≤ n j) :
    mono C n w ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n ↔
      LusztigAlgebraB.mono C w ∈ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C := by
  constructor
  · intro hw
    refine h.mem_X_smul_crystalLattice_of_smul_vector_mem
      (LusztigAlgebraB.mono_mem_weightSpace C w) hn ?_
    have h1 := add_mem (h.mono_smul_vector_sub_mem n w) hw
    rwa [sub_add_cancel] at h1
  · intro hw
    have h1 := h.smul_vector_mem_X_smul hw n
    have h2 := sub_mem h1 (h.mono_smul_vector_sub_mem n w)
    rwa [sub_sub_cancel] at h2

/-- `L(∞)` is stable under `ẽ_i`. -/
theorem LoopOutput.kashiwaraE_mem_crystalLattice (h : LoopOutput C) (i : I)
    {x : LusztigAlgebraB C} (hx : x ∈ LusztigAlgebraB.crystalLattice C) :
    LusztigAlgebraB.kashiwaraE C i x ∈ LusztigAlgebraB.crystalLattice C := by
  have hle : LusztigAlgebraB.crystalLattice C ≤ (LusztigAlgebraB.crystalLattice C).comap
      ((LusztigAlgebraB.kashiwaraE C i).restrictScalars regularAtZero) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩
    change LusztigAlgebraB.kashiwaraE C i (LusztigAlgebraB.mono C w) ∈ LusztigAlgebraB.crystalLattice C
    have h1 := h.kashiwaraE_mem_pullbackLattice i
      (h.crystalLattice_le_pullbackLattice (LusztigAlgebraB.mono_mem_crystalLattice C w))
    have h2 := LusztigAlgebraB.kashiwaraE_mem_weightSpace_sub C i
      (LusztigAlgebraB.mono_mem_weightSpace C w)
    exact LusztigAlgebraB.latticePart_le_crystalLattice C _
      (h.mem_latticePart_of_smul_vector_mem h2
        (n := fun j => (LusztigFree.weight w - Finsupp.single i 1 : I →₀ ℕ) j) (fun j => le_rfl)
        (mem_pullbackLattice.mp h1 _))
  exact hle hx

/-- `ẽ_i` preserves `q L(∞)`. -/
theorem LoopOutput.kashiwaraE_mem_X_smul (h : LoopOutput C) (i : I) {x : LusztigAlgebraB C}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) :
    LusztigAlgebraB.kashiwaraE C i x ∈ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C :=
  Crystal.apply_mem_X_smul (LusztigAlgebraB.kashiwaraE C i)
    (fun _ hy => h.kashiwaraE_mem_crystalLattice i hy) hx

/-- `ẽ_i` preserves `q L(λ)`. -/
theorem LoopOutput.kashiwaraE_mem_X_smul_module (h : LoopOutput C) (n : I → ℕ) (i : I)
    {x : IntegrableModule.RootForm C n} (hx : x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    kashiwaraE C n i x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n :=
  Crystal.apply_mem_X_smul (kashiwaraE C n i) (fun y hy => (h.basis n).stable_e i y hy) hx

/-- In `f`, `ẽ_i` sends a monomial into `q L(∞)` or to a monomial modulo `q L(∞)`. -/
theorem LoopOutput.kashiwaraE_mono (h : LoopOutput C) (i : I) (w : List I) :
    LusztigAlgebraB.kashiwaraE C i (LusztigAlgebraB.mono C w) ∈
        (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C ∨
      ∃ w' : List I, LusztigAlgebraB.kashiwaraE C i (LusztigAlgebraB.mono C w) -
        LusztigAlgebraB.mono C w' ∈ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C := by
  by_cases hP : LusztigAlgebraB.mono C w ∈ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C
  · exact Or.inl (h.kashiwaraE_mem_X_smul i hP)
  obtain ⟨N, hN⟩ := h.exists_forall_sub_mem i (LusztigAlgebraB.mono C w)
  set n : I → ℕ := fun _ => max N w.length with hn_def
  have hn : ∀ j, LusztigFree.weight w j ≤ n j := fun j =>
    weight_apply_le_of_length_le (le_max_right N w.length) j
  have hη : ∀ j, (LusztigFree.weight w - Finsupp.single i 1 : I →₀ ℕ) j ≤ n j := fun j =>
    le_trans (by rw [Finsupp.tsub_apply]; exact Nat.sub_le _ _) (hn j)
  have hmw : mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n :=
    fun hc => hP ((h.mono_mem_X_smul_iff hn).mp hc)
  have hb : (Submodule.Quotient.mk (mono C n w) :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n :=
    mk_mem_crystalImage_iff.mpr ⟨hmw, w, by rw [sub_self]; exact zero_mem _⟩
  -- `(ẽ_i P) • v ≡ ẽ_i m_w` modulo `q L(λ)`
  have hcong : LusztigAlgebraB.kashiwaraE C i (LusztigAlgebraB.mono C w) • vector C n -
      kashiwaraE C n i (mono C n w) ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
    have h1 := (hN n (le_max_left N w.length)).2
    have h2 := h.kashiwaraE_mem_X_smul_module n i (h.mono_smul_vector_sub_mem n w)
    rw [map_sub] at h2
    have h3 := add_mem h1 h2
    rwa [sub_add_sub_cancel] at h3
  have hPη := LusztigAlgebraB.kashiwaraE_mem_weightSpace_sub C i
    (LusztigAlgebraB.mono_mem_weightSpace C w)
  rcases (h.basis n).e_basis i (mono C n w) (mono_mem_crystalLattice C n w) hb with hB | h0
  · obtain ⟨hne, w', hw'⟩ := mk_mem_crystalImage_iff.mp hB
    right
    refine ⟨w', ?_⟩
    -- the weights agree
    have hwt : LusztigFree.weight w - Finsupp.single i 1 = LusztigFree.weight w' :=
      eq_of_mk_eq_of_mem_weightSpace C n
        (kashiwaraE_mem_weightSpace_sub C n i (mono_mem_weightSpace C n w))
        (mono_mem_weightSpace C n w') ((Submodule.Quotient.eq _).mpr hw')
        (fun hc => hne ((Submodule.Quotient.mk_eq_zero _).mp hc))
    refine h.mem_X_smul_crystalLattice_of_smul_vector_mem (ξ := LusztigFree.weight w')
      (sub_mem (hwt ▸ hPη) (LusztigAlgebraB.mono_mem_weightSpace C w'))
      (fun j => hwt ▸ hη j) ?_
    rw [sub_smul]
    have h1 := add_mem hcong hw'
    rw [sub_add_sub_cancel] at h1
    have h2 := sub_mem h1 (h.mono_smul_vector_sub_mem n w')
    rwa [sub_sub_sub_cancel_right] at h2
  · left
    refine h.mem_X_smul_crystalLattice_of_smul_vector_mem hPη hη ?_
    have h1 := add_mem hcong ((Submodule.Quotient.mk_eq_zero _).mp h0)
    rwa [sub_add_cancel] at h1

end IntegrableModule.RootForm

end QuantumGroup
