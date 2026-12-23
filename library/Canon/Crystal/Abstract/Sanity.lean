import Canon.Crystal.Abstract
import Canon.Crystal.Witnesses.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for abstract crystals

Examples: the strings of `sl₂`, the crystal `B(∞)` of `sl₂`, the crystals `T_μ` and `B_i`, the
vector representation of `sl₃`. Non-examples, computed values and first properties of the crystal
graph, of normal and highest weight crystals and of isomorphisms.
-/

namespace AbstractCrystal

section Axioms

variable {I P : Type*} [AddCommGroup P] {α : I → P} {h : I → P →+ ℤ} {B : Type*}

/-- The axioms force `⟨h_i, α_i⟩ = 2` whenever some `ẽ_i b` is not zero. -/
theorem coroot_root_eq_two_of_e (C : AbstractCrystal α h B) {i : I} {b b' : B}
    (hb : C.e i b = some b') : h i (α i) = 2 :=
  C.apply_root_eq_two_of_e hb

/-- Over weight data with `⟨h, α⟩ = 1` every crystal has `ẽ = 0`. -/
theorem e_eq_none_of_root_one
    (C : AbstractCrystal (fun _ : Unit => (1 : ℤ)) (fun _ => AddMonoidHom.id ℤ) B) (b : B) :
    C.e () b = none := by
  cases hb : C.e () b with
  | none => rfl
  | some b' => exact absurd (C.apply_root_eq_two_of_e hb) (by simp)

/-- In a crystal of `sl₂` the weight is `φ - ε`. -/
theorem sl2_wt_eq_φ_sub_ε (C : AbstractCrystal sl2Root sl2Coroot B) (b : B) {a c : ℤ}
    (hε : C.ε () b = (a : WithBot ℤ)) (hφ : C.φ () b = (c : WithBot ℤ)) : C.wt b = c - a := by
  have := C.φ_eq_ε_add () b
  rw [hε, hφ, ← WithBot.coe_add, WithBot.coe_inj] at this
  simp only [sl2Coroot, AddMonoidHom.id_apply] at this
  omega

/-- The operator `f̃_i` is injective where it is not zero. -/
theorem f_injective (C : AbstractCrystal α h B) {i : I} {b₁ b₂ b' : B}
    (h₁ : C.f i b₁ = some b') (h₂ : C.f i b₂ = some b') : b₁ = b₂ := by
  have e₁ := (C.f_eq_some_iff i b₁ b').1 h₁
  have e₂ := (C.f_eq_some_iff i b₂ b').1 h₂
  rw [e₁, Option.some.injEq] at e₂
  exact e₂

/-- `ẽ_i` undoes `f̃_i`. -/
theorem e_of_f (C : AbstractCrystal α h B) {i : I} {b b' : B} (hb : C.f i b = some b') :
    C.e i b' = some b :=
  (C.f_eq_some_iff i b b').1 hb

/-- `f̃_i` lowers `⟨h_i, wt⟩` by two. -/
theorem coroot_wt_of_f (C : AbstractCrystal α h B) {i : I} {b b' : B}
    (hb : C.f i b = some b') : h i (C.wt b') = h i (C.wt b) - 2 :=
  let ⟨_, _, _, _, _, h5, _⟩ := C.exists_int_of_f hb
  h5

/-- Where `ẽ_i` is not zero, `ε_i` and `φ_i` are finite. -/
theorem ε_ne_bot_and_φ_ne_bot_of_e (C : AbstractCrystal α h B) {i : I} {b b' : B}
    (hb : C.e i b = some b') : C.ε i b ≠ ⊥ ∧ C.φ i b ≠ ⊥ :=
  ⟨C.ε_ne_bot_of_e hb, C.φ_ne_bot_of_e hb⟩

/-- `f̃` never fixes an element of a crystal of `sl₂`, and changes its weight. -/
theorem sl2_wt_ne_of_f (C : AbstractCrystal sl2Root sl2Coroot B) {b b' : B}
    (hb : C.f () b = some b') : C.wt b' ≠ C.wt b := by
  rw [C.wt_of_f () b b' hb]
  simp [sl2Root]

/-- There is a crystal of `sl₂` on two elements with an arrow from `0` to `1`. -/
theorem exists_sl2_arrow :
    ∃ C : AbstractCrystal sl2Root sl2Coroot (Fin 2), C.f () 0 = some 1 :=
  ⟨sl2String 1, rfl⟩

/-- The last axiom for `f̃_i` follows from the others: data that satisfy these are a crystal. -/
theorem exists_eq_of_forall_e_eq_none (wt : B → P) (ε φ : I → B → WithBot ℤ) (e f : I → B → Option B)
    (hφ : ∀ i b, φ i b = ε i b + ((h i (wt b) : ℤ) : WithBot ℤ))
    (hwe : ∀ i b b', e i b = some b' → wt b' = wt b + α i)
    (hεe : ∀ i b b', e i b = some b' → ε i b' + 1 = ε i b)
    (hφe : ∀ i b b', e i b = some b' → φ i b' = φ i b + 1)
    (hwf : ∀ i b b', f i b = some b' → wt b' = wt b - α i)
    (hεf : ∀ i b b', f i b = some b' → ε i b' = ε i b + 1)
    (hφf : ∀ i b b', f i b = some b' → φ i b' + 1 = φ i b)
    (hef : ∀ i b b', f i b = some b' ↔ e i b' = some b) (hbot : ∀ i b, φ i b = ⊥ → e i b = none) :
    ∃ C : AbstractCrystal α h B, C.wt = wt ∧ C.ε = ε ∧ C.φ = φ ∧ C.e = e ∧ C.f = f := by
  refine ⟨⟨wt, ε, φ, e, f, hφ, hwe, hεe, hφe, hwf, hεf, hφf, hef, hbot, fun i b hb => ?_⟩,
    rfl, rfl, rfl, rfl, rfl⟩
  refine Option.eq_none_iff_forall_ne_some.2 fun b' hb' => ?_
  have h1 := hφf i b b' hb'
  rw [hb, WithBot.add_eq_bot, or_iff_left WithBot.one_ne_bot] at h1
  exact Option.some_ne_none b (((hef i b b').1 hb').symm.trans (hbot i b' h1))

end Axioms

section Values

/-- The string of length two: `f̃ 0 = 1`, `f̃ 1 = 2`, `f̃ 2 = 0`. -/
theorem sl2String_two_f :
    (sl2String 2).f () 0 = some 1 ∧ (sl2String 2).f () 1 = some 2 ∧ (sl2String 2).f () 2 = none :=
  ⟨rfl, rfl, rfl⟩

/-- The string of length two: `ẽ 0 = 0`, `ẽ 1 = 0`, `ẽ 2 = 1`. -/
theorem sl2String_two_e :
    (sl2String 2).e () 0 = none ∧ (sl2String 2).e () 1 = some 0 ∧ (sl2String 2).e () 2 = some 1 :=
  ⟨rfl, rfl, rfl⟩

/-- The string of length two has weights `2, 0, -2`. -/
theorem sl2String_two_wt :
    (sl2String 2).wt 0 = 2 ∧ (sl2String 2).wt 1 = 0 ∧ (sl2String 2).wt 2 = -2 :=
  ⟨rfl, rfl, rfl⟩

/-- In the string of length two, `ε` takes the values `0, 1, 2` and `φ` the values `2, 1, 0`. -/
theorem sl2String_two_ε_φ :
    (sl2String 2).ε () 0 = 0 ∧ (sl2String 2).ε () 1 = 1 ∧ (sl2String 2).ε () 2 = 2 ∧
      (sl2String 2).φ () 0 = 2 ∧ (sl2String 2).φ () 1 = 1 ∧ (sl2String 2).φ () 2 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The crystal `B(∞)` of `sl₂`: `f̃` never vanishes, `φ` is negative below the top. -/
theorem sl2Infinity_values :
    sl2Infinity.f () 3 = some 4 ∧ sl2Infinity.e () 0 = none ∧ sl2Infinity.wt 3 = -6 ∧
      sl2Infinity.ε () 3 = 3 ∧ sl2Infinity.φ () 3 = ((-3 : ℤ) : WithBot ℤ) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The vector representation of `sl₃`: the arrows `0 → 1` of colour `0` and `1 → 2` of colour
`1`, and no others. -/
theorem sl3Vector_f :
    sl3Vector.f 0 0 = some 1 ∧ sl3Vector.f 1 1 = some 2 ∧ sl3Vector.f 1 0 = none ∧
      sl3Vector.f 0 1 = none ∧ sl3Vector.f 0 2 = none ∧ sl3Vector.f 1 2 = none := by
  decide

section General

variable {I P : Type*} [AddCommGroup P] (α : I → P) (h : I → P →+ ℤ)

/-- The crystal `T_μ`: weight `μ`, `ε_i = φ_i = -∞`, `ẽ_i = f̃_i = 0`. -/
theorem single_values (μ : P) (i : I) :
    (single α h μ).wt () = μ ∧ (single α h μ).ε i () = ⊥ ∧ (single α h μ).φ i () = ⊥ ∧
      (single α h μ).e i () = none ∧ (single α h μ).f i () = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The elementary crystal `B_i`: `b_i(n)` has weight `n α_i`, `ε_i = -n`, `φ_i = n`,
`ẽ_i b_i(n) = b_i(n + 1)` and `f̃_i b_i(n) = b_i(n - 1)`. -/
theorem elementary_values [DecidableEq I] (i : I) (hi : h i (α i) = 2) (n : ℤ) :
    (elementary α h i hi).wt n = n • α i ∧
      (elementary α h i hi).ε i n = ((-n : ℤ) : WithBot ℤ) ∧
      (elementary α h i hi).φ i n = (n : WithBot ℤ) ∧
      (elementary α h i hi).e i n = some (n + 1) ∧ (elementary α h i hi).f i n = some (n - 1) := by
  simp [elementary]

/-- The elementary crystal `B_i` at another index `j`: `ε_j = φ_j = -∞` and `ẽ_j = f̃_j = 0`. -/
theorem elementary_values_of_ne [DecidableEq I] (i j : I) (hi : h i (α i) = 2) (hj : j ≠ i)
    (n : ℤ) :
    (elementary α h i hi).ε j n = ⊥ ∧ (elementary α h i hi).φ j n = ⊥ ∧
      (elementary α h i hi).e j n = none ∧ (elementary α h i hi).f j n = none := by
  simp [elementary, hj]

end General

end Values

section Graph

variable {I P : Type*} [AddCommGroup P] {α : I → P} {h : I → P →+ ℤ} {B : Type*}

/-- In the string of length one there is an arrow from `0` to `1`. -/
theorem sl2String_arrow : Nonempty (@Quiver.Hom _ (sl2String 1).crystalGraph 0 1) :=
  ⟨⟨(), rfl⟩⟩

/-- In the string of length one there is no arrow from `1` to `0`. -/
theorem sl2String_no_arrow : IsEmpty (@Quiver.Hom _ (sl2String 1).crystalGraph 1 0) :=
  ⟨fun ⟨i, hi⟩ => by cases i; exact absurd hi (by decide)⟩

/-- In the vector representation of `sl₃` every arrow from `0` to `1` has colour `0`, and every
arrow from `1` to `2` has colour `1`. -/
theorem sl3Vector_arrow_colour :
    (∀ a : @Quiver.Hom _ sl3Vector.crystalGraph 0 1, a.1 = 0) ∧
      ∀ a : @Quiver.Hom _ sl3Vector.crystalGraph 1 2, a.1 = 1 := by
  constructor
  · rintro ⟨i, hi⟩
    revert hi
    fin_cases i <;> decide
  · rintro ⟨i, hi⟩
    revert hi
    fin_cases i <;> decide

/-- There is an arrow from `b` to `b'` exactly when `ẽ_i b' = b` for some `i`. -/
theorem arrow_iff_e (C : AbstractCrystal α h B) {b b' : B} :
    Nonempty (@Quiver.Hom B C.crystalGraph b b') ↔ ∃ i, C.e i b' = some b :=
  C.nonempty_arrow_iff

/-- The elements generated by `b₀` are the nonzero `f̃_{i_1} ⋯ f̃_{i_k} b₀`. -/
theorem mem_generatedBy_iff_word (C : AbstractCrystal α h B) {b₀ b : B} :
    b ∈ C.generatedBy b₀ ↔
      ∃ w : List I, w.foldr (fun i x => x.bind (C.f i)) (some b₀) = some b :=
  C.mem_generatedBy_iff

/-- In the string of length `n` the top element generates everything. -/
theorem sl2String_generatedBy_zero (n : ℕ) : (sl2String n).generatedBy 0 = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro k
  rw [sl2String_mem_generatedBy]
  exact Fin.zero_le k

/-- In the string of length `n` the bottom element generates only itself. -/
theorem sl2String_generatedBy_last (n : ℕ) :
    (sl2String n).generatedBy (Fin.last n) = {Fin.last n} := by
  ext k
  rw [sl2String_mem_generatedBy, Set.mem_singleton_iff]
  exact ⟨fun hk => le_antisymm (Fin.le_last k) hk, fun hk => hk ▸ le_rfl⟩

/-- In the string of length two, `1` generates `1` and `2`, and not `0`. -/
theorem sl2String_two_generatedBy_one : (sl2String 2).generatedBy 1 = {1, 2} := by
  ext k
  rw [sl2String_mem_generatedBy]
  revert k
  decide

/-- Every element is generated by itself, and the set it generates is stable under `f̃_i`. -/
theorem generatedBy_closed (C : AbstractCrystal α h B) (b₀ : B) :
    b₀ ∈ C.generatedBy b₀ ∧
      ∀ i b b', b ∈ C.generatedBy b₀ → C.f i b = some b' → b' ∈ C.generatedBy b₀ :=
  ⟨C.self_mem_generatedBy b₀, fun _ _ _ hb hf => C.f_mem_generatedBy hb hf⟩

/-- A crystal without arrows: every element generates only itself. -/
theorem discrete_generatedBy (wt : B → P) (b : B) : (discrete α h wt).generatedBy b = {b} := by
  ext b'
  rw [mem_generatedBy_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, hw⟩
    cases w with
    | nil => rw [fWord_nil, Option.some.injEq] at hw; exact hw.symm
    | cons i w =>
      rw [fWord_cons] at hw
      cases hw' : (discrete α h wt).fWord w b with
      | none => rw [hw'] at hw; exact absurd hw (by simp)
      | some c => rw [hw'] at hw; exact absurd hw (by simp [discrete])
  · rintro rfl
    exact ⟨[], rfl⟩

/-- The crystal graph of `cyclicPair` is a closed path: each element generates both. -/
theorem cyclicPair_generatedBy : cyclicPair.generatedBy 0 = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro k
  rw [mem_generatedBy_iff]
  fin_cases k
  · exact ⟨[], rfl⟩
  · exact ⟨[0], rfl⟩

/-- In the string of length `n` the arrows of the crystal graph are `j → j + 1`. -/
theorem sl2String_arrow_iff (n : ℕ) (j k : Fin (n + 1)) :
    Nonempty (@Quiver.Hom _ (sl2String n).crystalGraph j k) ↔ k.val = j.val + 1 := by
  constructor
  · rintro ⟨⟨_, hi⟩⟩
    simp only [sl2String] at hi
    split_ifs at hi with hj
    rw [Option.some.injEq] at hi
    rw [← hi]
  · intro hk
    refine ⟨⟨(), ?_⟩⟩
    have hj : j.val < n := by have := k.isLt; omega
    simp only [sl2String, dif_pos hj]
    congr 1
    ext
    exact hk.symm

/-- In the crystal `B(∞)` of `sl₂` the arrows of the crystal graph are `j → j + 1`. -/
theorem sl2Infinity_arrow_iff (j k : ℕ) :
    Nonempty (@Quiver.Hom _ sl2Infinity.crystalGraph j k) ↔ k = j + 1 :=
  ⟨fun ⟨⟨_, hi⟩⟩ => (Option.some.inj hi).symm, fun hk => ⟨⟨(), by rw [hk]; rfl⟩⟩⟩

/-- The crystal graph of a crystal in which every `f̃_i` is zero has no arrows. -/
theorem discrete_no_arrow (wt : B → P) (b b' : B) :
    IsEmpty (@Quiver.Hom _ (discrete α h wt).crystalGraph b b') :=
  ⟨fun ⟨_, hi⟩ => by simp [discrete] at hi⟩

/-- In the elementary crystal `B_i` the arrows are `b_i(n) → b_i(n - 1)`, all of colour `i`. -/
theorem elementary_arrow [DecidableEq I] (i : I) (hi : h i (α i) = 2) (n m : ℤ) :
    (Nonempty (@Quiver.Hom _ (elementary α h i hi).crystalGraph n m) ↔ m = n - 1) ∧
      ∀ a : @Quiver.Hom _ (elementary α h i hi).crystalGraph n m, a.1 = i := by
  constructor
  · constructor
    · rintro ⟨⟨j, hj⟩⟩
      simp only [elementary] at hj
      split_ifs at hj
      exact (Option.some.inj hj).symm
    · intro hm
      exact ⟨⟨i, by simp [elementary, hm]⟩⟩
  · rintro ⟨j, hj⟩
    simp only [elementary] at hj
    split_ifs at hj with hji
    exact hji

/-- The crystal graph of `cyclicPair` is the closed path `0 → 1 → 0`: one arrow of colour `0`
from `0` to `1`, one arrow of colour `1` back, and no loops. -/
theorem cyclicPair_arrows :
    (∀ a : @Quiver.Hom _ cyclicPair.crystalGraph 0 1, a.1 = 0) ∧
      (∀ a : @Quiver.Hom _ cyclicPair.crystalGraph 1 0, a.1 = 1) ∧
      Nonempty (@Quiver.Hom _ cyclicPair.crystalGraph 0 1) ∧
      Nonempty (@Quiver.Hom _ cyclicPair.crystalGraph 1 0) ∧
      ∀ b, IsEmpty (@Quiver.Hom _ cyclicPair.crystalGraph b b) := by
  refine ⟨?_, ?_, ⟨⟨0, rfl⟩⟩, ⟨⟨1, rfl⟩⟩, fun b => ⟨?_⟩⟩
  · rintro ⟨i, hi⟩
    revert hi
    fin_cases i <;> decide
  · rintro ⟨i, hi⟩
    revert hi
    fin_cases i <;> decide
  · rintro ⟨i, hi⟩
    revert hi
    fin_cases i <;> fin_cases b <;> decide

/-- An arrow of colour `i` from `b` to `b'` lowers the weight by `α_i`, raises `ε_i` by one and
lowers `φ_i` by one. -/
theorem arrow_wt (C : AbstractCrystal α h B) {b b' : B}
    (a : @Quiver.Hom B C.crystalGraph b b') :
    C.wt b' = C.wt b - α a.1 ∧ C.ε a.1 b' = C.ε a.1 b + 1 ∧ C.φ a.1 b' + 1 = C.φ a.1 b :=
  ⟨C.wt_of_f _ _ _ a.2, C.ε_of_f _ _ _ a.2, C.φ_of_f _ _ _ a.2⟩

/-- Two arrows of the same colour have the same source exactly when they have the same target:
each vertex has at most one arrow of each colour out of it and at most one into it. -/
theorem arrow_source_eq_iff (C : AbstractCrystal α h B) {b b' c c' : B}
    (a : @Quiver.Hom B C.crystalGraph b b') (a' : @Quiver.Hom B C.crystalGraph c c')
    (hi : a.1 = a'.1) : b = c ↔ b' = c' := by
  obtain ⟨i, ha⟩ := a
  obtain ⟨j, ha'⟩ := a'
  obtain rfl : i = j := hi
  constructor
  · rintro rfl
    rw [ha, Option.some.injEq] at ha'
    exact ha'
  · rintro rfl
    exact f_injective C ha ha'

/-- In the crystal `B(∞)` of `sl₂` the element `j` generates the elements `k ≥ j`. -/
theorem sl2Infinity_generatedBy (j : ℕ) : sl2Infinity.generatedBy j = Set.Ici j := by
  ext k
  rw [mem_generatedBy_iff, Set.mem_Ici]
  constructor
  · rintro ⟨w, hw⟩
    rw [eq_replicate_unit w, fWord_replicate, sl2Infinity_fIter, Option.some.injEq] at hw
    omega
  · intro hjk
    exact ⟨List.replicate (k - j) (), by
      rw [fWord_replicate, sl2Infinity_fIter, Option.some.injEq]; omega⟩

/-- In the vector representation of `sl₃` the middle element generates itself and the lowest
element, and not the highest one. -/
theorem sl3Vector_generatedBy_one : sl3Vector.generatedBy 1 = {1, 2} := by
  refine Set.Subset.antisymm
    (generatedBy_subset_of_forall _ (by simp) fun i b b' hb hf => ?_) ?_
  · revert hb hf
    fin_cases i <;> fin_cases b <;> fin_cases b' <;> simp [sl3Vector]
  · rintro k (rfl | rfl)
    · exact self_mem_generatedBy _ _
    · exact (mem_generatedBy_iff _).2 ⟨[1], rfl⟩

/-- What an element generated by `b₀` generates is generated by `b₀`. -/
theorem generatedBy_mono (C : AbstractCrystal α h B) {b₀ b : B} (hb : b ∈ C.generatedBy b₀) :
    C.generatedBy b ⊆ C.generatedBy b₀ :=
  C.generatedBy_subset hb

end Graph

section Normal

variable {I P : Type*} [AddCommGroup P] {α : I → P} {h : I → P →+ ℤ} {B : Type*}

/-- The strings of `sl₂` are normal. -/
theorem sl2String_normal (n : ℕ) : (sl2String n).IsNormal :=
  sl2String_isNormal n

/-- The crystal `B(∞)` of `sl₂` is upper normal. -/
theorem sl2Infinity_upperNormal : sl2Infinity.IsUpperNormal :=
  sl2Infinity_isUpperNormal

/-- The crystal `B(∞)` of `sl₂` is not lower normal. -/
theorem sl2Infinity_not_lowerNormal : ¬sl2Infinity.IsLowerNormal :=
  sl2Infinity_not_isLowerNormal

/-- The crystal `B(∞)` of `sl₂` is not normal. -/
theorem sl2Infinity_not_normal : ¬sl2Infinity.IsNormal :=
  fun hC => sl2Infinity_not_isLowerNormal hC.2

/-- The top of the string of length one, alone, is upper normal. -/
theorem sl2Top_upperNormal : sl2Top.IsUpperNormal :=
  sl2Top_isUpperNormal

/-- The top of the string of length one, alone, is not normal: it is upper normal and not lower
normal. -/
theorem sl2Top_not_normal : ¬sl2Top.IsNormal :=
  fun hC => sl2Top_not_isLowerNormal hC.2

/-- The crystal `T_μ` is neither upper nor lower normal, as soon as there is an index. -/
theorem single_not_normal (μ : P) (i : I) :
    ¬(single α h μ).IsUpperNormal ∧ ¬(single α h μ).IsLowerNormal := by
  constructor
  · intro hC
    obtain ⟨n, hn, -⟩ := hC.exists_nat i ()
    exact absurd hn (by simp [single, discrete])
  · intro hC
    obtain ⟨n, hn, -⟩ := hC.exists_nat i ()
    exact absurd hn (by simp [single, discrete])

/-- The elementary crystal `B_i` is neither upper nor lower normal: `ε_i` takes negative
values. -/
theorem elementary_not_normal [DecidableEq I] (i : I) (hi : h i (α i) = 2) :
    ¬(elementary α h i hi).IsUpperNormal ∧ ¬(elementary α h i hi).IsLowerNormal := by
  constructor
  · intro hC
    have := hC.zero_le_ε i 1
    simp [elementary] at this
  · intro hC
    have := hC.zero_le_φ i (-1)
    simp [elementary] at this

/-- The vector representation of `sl₃` is normal. -/
theorem sl3Vector_normal : sl3Vector.IsNormal := by
  have he : ∀ i b, ∃ n : Fin 2, sl3Vector.ε i b = ((n.val : ℤ) : WithBot ℤ) ∧
      sl3Vector.eIter i n.val b ≠ none ∧ sl3Vector.eIter i (n.val + 1) b = none := by decide
  have hf : ∀ i b, ∃ n : Fin 2, sl3Vector.φ i b = ((n.val : ℤ) : WithBot ℤ) ∧
      sl3Vector.fIter i n.val b ≠ none ∧ sl3Vector.fIter i (n.val + 1) b = none := by decide
  exact ⟨isUpperNormal_of_exists_nat _ fun i b => let ⟨n, hn⟩ := he i b; ⟨n.val, hn⟩,
    isLowerNormal_of_exists_nat _ fun i b => let ⟨n, hn⟩ := hf i b; ⟨n.val, hn⟩⟩

/-- In an upper normal crystal, `ẽ_i b = 0` exactly when `ε_i(b) = 0`; in a lower normal one,
`f̃_i b = 0` exactly when `φ_i(b) = 0`. -/
theorem normal_eq_none_iff (C : AbstractCrystal α h B) (i : I) (b : B) :
    (C.IsUpperNormal → (C.e i b = none ↔ C.ε i b = 0)) ∧
      (C.IsLowerNormal → (C.f i b = none ↔ C.φ i b = 0)) :=
  ⟨fun hC => hC.e_eq_none_iff i b, fun hC => hC.f_eq_none_iff i b⟩

/-- In a normal crystal `ε_i` and `φ_i` take natural numbers as values, and
`⟨h_i, wt b⟩ = φ_i(b) - ε_i(b)`. -/
theorem normal_coroot_wt (C : AbstractCrystal α h B) (hC : C.IsNormal) (i : I) (b : B) :
    ∃ m n : ℕ, C.ε i b = ((m : ℤ) : WithBot ℤ) ∧ C.φ i b = ((n : ℤ) : WithBot ℤ) ∧
      h i (C.wt b) = n - m := by
  obtain ⟨m, hm, -⟩ := hC.1.exists_nat i b
  obtain ⟨n, hn, -⟩ := hC.2.exists_nat i b
  refine ⟨m, n, hm, hn, ?_⟩
  have := C.φ_eq_ε_add i b
  rw [hm, hn, ← WithBot.coe_add, WithBot.coe_inj] at this
  omega

/-- In an upper normal crystal, `ẽ_i^k b ≠ 0` exactly when `k ≤ ε_i(b)`. -/
theorem upperNormal_eIter_ne_none_iff (C : AbstractCrystal α h B) (hC : C.IsUpperNormal) (i : I)
    (b : B) (k : ℕ) : C.eIter i k b ≠ none ↔ ((k : ℤ) : WithBot ℤ) ≤ C.ε i b := by
  obtain ⟨n, hε, hn, hn'⟩ := hC.exists_nat i b
  rw [hε, WithBot.coe_le_coe, Nat.cast_le]
  constructor
  · intro hk
    by_contra hlt
    exact hk (C.eIter_eq_none_of_le (by omega) hn')
  · intro hkn hk
    exact hn (C.eIter_eq_none_of_le hkn hk)

/-- In a lower normal crystal, `f̃_i^k b ≠ 0` exactly when `k ≤ φ_i(b)`. -/
theorem lowerNormal_fIter_ne_none_iff (C : AbstractCrystal α h B) (hC : C.IsLowerNormal) (i : I)
    (b : B) (k : ℕ) : C.fIter i k b ≠ none ↔ ((k : ℤ) : WithBot ℤ) ≤ C.φ i b := by
  obtain ⟨n, hφ, hn, hn'⟩ := hC.exists_nat i b
  rw [hφ, WithBot.coe_le_coe, Nat.cast_le]
  constructor
  · intro hk
    by_contra hlt
    exact hk (C.fIter_eq_none_of_le (by omega) hn')
  · intro hkn hk
    exact hn (C.fIter_eq_none_of_le hkn hk)

/-- A crystal in which some `ε_i(b)` is negative or `-∞` is not upper normal. -/
theorem not_upperNormal_of_ε_neg (C : AbstractCrystal α h B) {i : I} {b : B}
    (hb : C.ε i b < 0) : ¬C.IsUpperNormal :=
  fun hC => absurd (hC.zero_le_ε i b) (not_le.2 hb)

/-- A crystal in which some `φ_i(b)` is negative or `-∞` is not lower normal. -/
theorem not_lowerNormal_of_φ_neg (C : AbstractCrystal α h B) {i : I} {b : B}
    (hb : C.φ i b < 0) : ¬C.IsLowerNormal :=
  fun hC => absurd (hC.zero_le_φ i b) (not_le.2 hb)

/-- On a crystal of `sl₂` with one element both operators are zero. -/
theorem sl2_unit_e_f (C : AbstractCrystal sl2Root sl2Coroot Unit) :
    C.e () () = none ∧ C.f () () = none := by
  have he : C.e () () = none := by
    cases hb : C.e () () with
    | none => rfl
    | some b' =>
      have := C.wt_of_e () () b' hb
      simp [sl2Root] at this
  refine ⟨he, ?_⟩
  cases hb : C.f () () with
  | none => rfl
  | some b' => rw [(C.f_eq_some_iff () () b').1 hb] at he; exact absurd he (by simp)

/-- A crystal of `sl₂` with one element is upper normal exactly when `ε = 0`. -/
theorem sl2_unit_upperNormal_iff (C : AbstractCrystal sl2Root sl2Coroot Unit) :
    C.IsUpperNormal ↔ C.ε () () = 0 := by
  constructor
  · intro hC
    exact (hC.e_eq_none_iff () ()).1 (sl2_unit_e_f C).1
  · intro h0
    refine isUpperNormal_of_exists_nat _ fun _ _ => ⟨0, h0, by simp [eIter_zero], ?_⟩
    rw [zero_add, eIter_one]
    exact (sl2_unit_e_f C).1

/-- A crystal of `sl₂` with one element is lower normal exactly when `φ = 0`. -/
theorem sl2_unit_lowerNormal_iff (C : AbstractCrystal sl2Root sl2Coroot Unit) :
    C.IsLowerNormal ↔ C.φ () () = 0 := by
  constructor
  · intro hC
    exact (hC.f_eq_none_iff () ()).1 (sl2_unit_e_f C).2
  · intro h0
    refine isLowerNormal_of_exists_nat _ fun _ _ => ⟨0, h0, by simp [fIter_zero], ?_⟩
    rw [zero_add, fIter_one]
    exact (sl2_unit_e_f C).2

/-- A normal crystal of `sl₂` with one element has weight `0`. -/
theorem sl2_unit_wt_of_normal (C : AbstractCrystal sl2Root sl2Coroot Unit) (hC : C.IsNormal) :
    C.wt () = 0 := by
  have hε := (sl2_unit_upperNormal_iff C).1 hC.1
  have hφ := (sl2_unit_lowerNormal_iff C).1 hC.2
  have := sl2_wt_eq_φ_sub_ε C () (a := 0) (c := 0) hε hφ
  simpa using this

/-- The top of the string of length one, alone, is not lower normal: `φ = 1` and `f̃ = 0`. -/
theorem sl2Top_not_lowerNormal : ¬sl2Top.IsLowerNormal :=
  sl2Top_not_isLowerNormal

/-- There is a crystal that is lower normal and not upper normal: the bottom of the string of
length one, alone, of weight `-1` with `ε = 1` and `φ = 0`. -/
theorem exists_lowerNormal_not_upperNormal :
    ∃ C : AbstractCrystal sl2Root sl2Coroot Unit,
      C.wt () = -1 ∧ C.IsLowerNormal ∧ ¬C.IsUpperNormal := by
  refine ⟨{ wt := fun _ => -1, ε := fun _ _ => 1, φ := fun _ _ => 0, e := fun _ _ => none,
            f := fun _ _ => none, φ_eq_ε_add := ?_, wt_of_e := ?_, ε_of_e := ?_, φ_of_e := ?_,
            wt_of_f := ?_, ε_of_f := ?_, φ_of_f := ?_, f_eq_some_iff := ?_,
            e_eq_none_of_φ := ?_, f_eq_none_of_φ := ?_ }, rfl, ?_, ?_⟩
  · intro _ _
    simp only [sl2Coroot, AddMonoidHom.id_apply]
    rfl
  all_goals first
    | (intro _ _ _ hb; exact absurd hb (by simp))
    | (intro _ _ _; simp)
    | skip
  · exact (sl2_unit_lowerNormal_iff _).2 rfl
  · intro hC
    exact absurd ((sl2_unit_upperNormal_iff _).1 hC) (by decide)

/-- The crystal `cyclicPair`, whose graph is a closed path, is normal. -/
theorem cyclicPair_normal : cyclicPair.IsNormal := by
  have he : ∀ i b, ∃ n : Fin 2, cyclicPair.ε i b = ((n.val : ℤ) : WithBot ℤ) ∧
      cyclicPair.eIter i n.val b ≠ none ∧ cyclicPair.eIter i (n.val + 1) b = none := by decide
  have hf : ∀ i b, ∃ n : Fin 2, cyclicPair.φ i b = ((n.val : ℤ) : WithBot ℤ) ∧
      cyclicPair.fIter i n.val b ≠ none ∧ cyclicPair.fIter i (n.val + 1) b = none := by decide
  exact ⟨isUpperNormal_of_exists_nat _ fun i b => let ⟨n, hn⟩ := he i b; ⟨n.val, hn⟩,
    isLowerNormal_of_exists_nat _ fun i b => let ⟨n, hn⟩ := hf i b; ⟨n.val, hn⟩⟩

/-- In a normal crystal the weight is read off from the `i`-string through `b`: if `ẽ_i` can be
applied `m` times to `b` and `f̃_i` can be applied `n` times, then `⟨h_i, wt b⟩ = n - m`. -/
theorem normal_coroot_wt_of_iter (C : AbstractCrystal α h B) (hC : C.IsNormal) (i : I) (b : B)
    {m n : ℕ} (hm : C.eIter i m b ≠ none) (hm' : C.eIter i (m + 1) b = none)
    (hn : C.fIter i n b ≠ none) (hn' : C.fIter i (n + 1) b = none) :
    h i (C.wt b) = n - m := by
  obtain ⟨m₀, hε, h1, h2⟩ := hC.1.exists_nat i b
  obtain ⟨n₀, hφ, h3, h4⟩ := hC.2.exists_nat i b
  have hmm : m = m₀ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact h1 (C.eIter_eq_none_of_le (by omega) hm')
    · exact hm (C.eIter_eq_none_of_le (by omega) h2)
  have hnn : n = n₀ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact h3 (C.fIter_eq_none_of_le (by omega) hn')
    · exact hn (C.fIter_eq_none_of_le (by omega) h4)
  subst hmm hnn
  have := C.φ_eq_ε_add i b
  rw [hε, hφ, ← WithBot.coe_add, WithBot.coe_inj] at this
  omega

end Normal

section HighestWeight

variable {I P : Type*} [AddCommGroup P] {α : I → P} {h : I → P →+ ℤ} {B : Type*}

/-- The string of length `n` is a highest weight crystal of highest weight `n`. -/
theorem sl2String_highestWeight (n : ℕ) : (sl2String n).IsHighestWeight (n : ℤ) 0 :=
  sl2String_isHighestWeight n

/-- The crystal `B(∞)` of `sl₂` is a highest weight crystal of highest weight `0`. -/
theorem sl2Infinity_highestWeight : sl2Infinity.IsHighestWeight 0 0 :=
  sl2Infinity_isHighestWeight

/-- The vector representation of `sl₃` has highest weight the first fundamental weight. -/
theorem sl3Vector_highestWeight : sl3Vector.IsHighestWeight (1, 0) 0 := by
  refine ⟨rfl, by decide, ?_⟩
  rw [Set.eq_univ_iff_forall]
  intro k
  rw [mem_generatedBy_iff]
  fin_cases k
  · exact ⟨[], rfl⟩
  · exact ⟨[0], rfl⟩
  · exact ⟨[1, 0], rfl⟩

/-- The highest weight of a string is its length: the top element has no other weight. -/
theorem sl2String_not_highestWeight_of_ne : ¬(sl2String 1).IsHighestWeight 0 0 :=
  fun hC => absurd hC.1 (by decide)

/-- The bottom element of a string is not a highest weight element, whatever the weight. -/
theorem sl2String_not_highestWeight_last (μ : ℤ) : ¬(sl2String 1).IsHighestWeight μ 1 :=
  fun hC => absurd (hC.2.1 ()) (by decide)

/-- In a string the highest weight element is the top one, and the highest weight is the
length. -/
theorem sl2String_highestWeight_unique (n : ℕ) (μ : ℤ) (b : Fin (n + 1))
    (hC : (sl2String n).IsHighestWeight μ b) : b = 0 ∧ μ = n := by
  have hb : b = 0 := by
    have h0 : (0 : Fin (n + 1)) ∈ (sl2String n).generatedBy b := by
      rw [hC.2.2]
      exact Set.mem_univ _
    rw [sl2String_mem_generatedBy] at h0
    exact le_antisymm h0 (Fin.zero_le b)
  subst hb
  exact ⟨rfl, by rw [← hC.1]; simp [sl2String]⟩

/-- A crystal with two elements and no arrows has no highest weight element: none of its
elements generates the other. -/
theorem discrete_not_highestWeight (μ ν : P) (b : Bool) :
    ¬(discrete α h fun _ : Bool => μ).IsHighestWeight ν b := by
  intro hC
  have hb : (!b) ∈ (discrete α h fun _ : Bool => μ).generatedBy b := by
    rw [hC.2.2]; exact Set.mem_univ _
  rw [discrete_generatedBy, Set.mem_singleton_iff] at hb
  cases b <;> simp at hb

/-- The elementary crystal `B_i` has no highest weight element: `ẽ_i` kills nothing. -/
theorem elementary_not_highestWeight [DecidableEq I] (i : I) (hi : h i (α i) = 2) (μ : P)
    (n : ℤ) :
    ¬(elementary α h i hi).IsHighestWeight μ n :=
  fun hC => absurd (hC.2.1 i) (by simp [elementary])

/-- In `cyclicPair` the element `0` has weight `1` and generates everything, and yet it is not a
highest weight element, because `ẽ_1` does not kill it. -/
theorem cyclicPair_not_highestWeight : ¬cyclicPair.IsHighestWeight 1 0 :=
  fun hC => absurd (hC.2.1 1) (by decide)

/-- In a highest weight crystal every weight is the highest weight minus a sum of simple
roots. -/
theorem highestWeight_wt (C : AbstractCrystal α h B) {μ : P} {b₀ : B}
    (hC : C.IsHighestWeight μ b₀) (b : B) : ∃ w : List I, C.wt b = μ - (w.map α).sum := by
  have hb : b ∈ C.generatedBy b₀ := by rw [hC.2.2]; exact Set.mem_univ _
  obtain ⟨w, hw⟩ := C.mem_generatedBy_iff.1 hb
  exact ⟨w, by rw [C.wt_of_fWord hw, hC.1]⟩

end HighestWeight

section Iso

variable {I P : Type*} [AddCommGroup P] {α : I → P} {h : I → P →+ ℤ} {B B₁ B₂ B₃ : Type*}

/-- The identity is an isomorphism. -/
theorem isIso_id (C : AbstractCrystal α h B) : C.IsIso C (Equiv.refl B) :=
  isIso_refl C

/-- Isomorphisms can be inverted and composed. -/
theorem isIso_symm_trans {C₁ : AbstractCrystal α h B₁} {C₂ : AbstractCrystal α h B₂}
    {C₃ : AbstractCrystal α h B₃} {ψ : B₁ ≃ B₂} {χ : B₂ ≃ B₃} (hψ : C₁.IsIso C₂ ψ)
    (hχ : C₂.IsIso C₃ χ) : C₂.IsIso C₁ ψ.symm ∧ C₁.IsIso C₃ (ψ.trans χ) :=
  ⟨hψ.symm, hψ.trans hχ⟩

/-- Two crystals `T_μ` and `T_ν` are isomorphic only if `μ = ν`. -/
theorem single_isIso_iff (μ ν : P) (ψ : Unit ≃ Unit) :
    (single α h μ).IsIso (single α h ν) ψ ↔ μ = ν :=
  ⟨fun hψ => (hψ.1 ()).symm, fun hμ => by
    subst hμ
    exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- A bijection that permutes the elements of a crystal without arrows, and respects the
weights, is an isomorphism. -/
theorem discrete_isIso (wt : B₂ → P) (σ : B₁ ≃ B₂) :
    (discrete α h (wt ∘ σ)).IsIso (discrete α h wt) σ :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The bijection that exchanges the two elements of the string of length one is not an
isomorphism. -/
theorem sl2String_not_isIso_swap : ¬(sl2String 1).IsIso (sl2String 1) (Equiv.swap 0 1) :=
  fun hψ => absurd (hψ.1 0) (by decide)

/-- The string of length zero and the crystal `T_0` both have one element of weight `0`, and are
not isomorphic: `ε` is `0` on the first and `-∞` on the second. -/
theorem sl2String_zero_not_isIso_single (ψ : Fin 1 ≃ Unit) :
    ¬(sl2String 0).IsIso (single sl2Root sl2Coroot 0) ψ :=
  fun hψ => absurd (hψ.2.1 () 0) (by simp [single, discrete, sl2String])

/-- An isomorphism preserves normality and carries highest weight elements to highest weight
elements. -/
theorem isIso_invariants {C₁ : AbstractCrystal α h B₁} {C₂ : AbstractCrystal α h B₂}
    {ψ : B₁ ≃ B₂} (hψ : C₁.IsIso C₂ ψ) :
    (C₁.IsNormal → C₂.IsNormal) ∧
      ∀ μ b₀, C₁.IsHighestWeight μ b₀ → C₂.IsHighestWeight μ (ψ b₀) :=
  ⟨hψ.isNormal, fun _ _ hC => hψ.isHighestWeight hC⟩

/-- An isomorphism is an isomorphism of the crystal graphs: it carries arrows of colour `i` to
arrows of colour `i`. -/
theorem isIso_arrow {C₁ : AbstractCrystal α h B₁} {C₂ : AbstractCrystal α h B₂} {ψ : B₁ ≃ B₂}
    (hψ : C₁.IsIso C₂ ψ) (i : I) (b b' : B₁) :
    C₂.f i (ψ b) = some (ψ b') ↔ C₁.f i b = some b' := by
  rw [hψ.2.2.2.2, Option.map_eq_some_iff]
  constructor
  · rintro ⟨c, hc, hcb⟩
    rw [hc, ψ.injective hcb]
  · intro hb
    exact ⟨b', hb, rfl⟩

/-- An isomorphism is the same as a morphism of crystals with an inverse morphism: a bijection
`ψ` such that `ψ` and `ψ⁻¹` preserve `wt`, `ε_i`, `φ_i` and carry `f̃_i b = b'` to
`f̃_i ψ(b) = ψ(b')`. -/
theorem isIso_iff_morphism_and_inverse (C₁ : AbstractCrystal α h B₁)
    (C₂ : AbstractCrystal α h B₂) (ψ : B₁ ≃ B₂) :
    C₁.IsIso C₂ ψ ↔
      ((∀ b, C₂.wt (ψ b) = C₁.wt b ∧ ∀ i, C₂.ε i (ψ b) = C₁.ε i b ∧ C₂.φ i (ψ b) = C₁.φ i b) ∧
          ∀ i b b', C₁.f i b = some b' → C₂.f i (ψ b) = some (ψ b')) ∧
        (∀ b, C₁.wt (ψ.symm b) = C₂.wt b ∧
            ∀ i, C₁.ε i (ψ.symm b) = C₂.ε i b ∧ C₁.φ i (ψ.symm b) = C₂.φ i b) ∧
          ∀ i b b', C₂.f i b = some b' → C₁.f i (ψ.symm b) = some (ψ.symm b') := by
  constructor
  · intro hψ
    have hψ' := hψ.symm
    refine ⟨⟨fun b => ⟨hψ.1 b, fun i => ⟨hψ.2.1 i b, hψ.2.2.1 i b⟩⟩, fun i b b' hb => ?_⟩,
      fun b => ⟨hψ'.1 b, fun i => ⟨hψ'.2.1 i b, hψ'.2.2.1 i b⟩⟩, fun i b b' hb => ?_⟩
    · rw [hψ.2.2.2.2, hb]
      rfl
    · rw [hψ'.2.2.2.2, hb]
      rfl
  · rintro ⟨⟨h1, h2⟩, -, h4⟩
    refine isIso_of_f_iff ψ (fun b => (h1 b).1) (fun i b => ((h1 b).2 i).1)
      (fun i b => ((h1 b).2 i).2) fun i b b' => ⟨fun hb => ?_, h2 i b b'⟩
    have := h4 i _ _ hb
    rwa [ψ.symm_apply_apply, ψ.symm_apply_apply] at this

end Iso

end AbstractCrystal
