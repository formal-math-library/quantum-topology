/-
The even part of a simple metrized Lie superalgebra with zero Killing form has no centre.
-/
import Canon.Lemmas.ComparisonTheorems.BasicClassical.TopWeight

/-!
# The centre of the even part when the Killing form is zero

Let `g` be a finite-dimensional simple Lie superalgebra over an algebraically closed field of
characteristic zero, metrized by `B`, with a reductive even part, an odd part that is not zero and
zero Killing form.  Then the centre of the even part is zero.

Suppose it is not.  Its elements act nilpotently.  If the even part is commutative, Engel's theorem
gives an odd vector killed by it, which is central.  Otherwise take an even torus `T`, an
`sl₂`-triple `h`, `e`, `f` of a root `β` and an odd weight `α` that is extreme for it; let `E` and
`F` be the odd vectors of weights `α` and `-α`, and `c` a central element of the even part with
`[c, E] ≠ 0`.

* There is `u = [c, x]` in `E` with `[c, u] = 0`, hence `[u, u] = 0`.  It follows that `α` has
  length zero, so `2α` is not a root and `[E, E] = 0`.
* For `x` in `E` and `y` in `F` the even element `a = [x, y]` kills `x`.  The Jacobi identity for
  `x`, `y` and `[f, x']` shows that `a` acts on every `x'` in `E` with `[[f, x'], x] = 0` by a
  non-zero scalar up to multiples of `x`, so that `x'` is a multiple of `x`.
* Since the root space of `2α - β` is a line, `a` kills `E` when `[c, x] ≠ 0`.  So its central
  component is zero, and `B (c, a) = B ([c, x], y)` vanishes: a contradiction.

## Main results

* `ComparisonTheorems.BasicClassical.evenCenter_eq_bot`: the centre of the even part is zero.
-/

open LieSuperalgebraB

namespace ComparisonTheorems.BasicClassical

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]

/-- A nilpotent endomorphism has no eigenvalue other than zero. -/
theorem eq_zero_of_isNilpotent_of_apply_eq_smul {N : Module.End K L} (hN : IsNilpotent N) {μ : K}
    (hμ : μ ≠ 0) {v : L} (hv : N v = μ • v) : v = 0 := by
  obtain ⟨k, hk⟩ := hN
  have h1 : ∀ k : ℕ, (N ^ k) v = μ ^ k • v := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, one_smul, Module.End.one_apply]
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, pow_succ]
  have h2 := h1 k
  rw [hk, LinearMap.zero_apply] at h2
  exact (smul_eq_zero.mp h2.symm).resolve_left (pow_ne_zero k hμ)

variable [CharZero K] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}
  {T : Submodule K L}

/-- The centre of the even part is orthogonal to an even torus. -/
theorem IsEvenTorus.form_eq_zero (hT : IsEvenTorus g T) (h : g.IsMetrized B) {c : L}
    (hc : c ∈ evenCenter g) {t : L} (ht : t ∈ T) : B c t = 0 := by
  obtain ⟨d, rfl⟩ := hT.exists_eq_coe t ht
  let I : LieIdeal K (g.part 0) :=
    { LinearMap.ker (B c ∘ₗ (g.part 0).subtype) with
      lie_mem := fun {a b} _ => by
        change B c (g.bracket (a : L) (b : L)) = 0
        rw [← h.invariant, hc.2 a a.2, map_zero, LinearMap.zero_apply] }
  have h1 : LieAlgebra.derivedSeries K (g.part 0) 1 ≤ I := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
    intro a _ b _
    change B c (g.bracket (a : L) (b : L)) = 0
    rw [← h.invariant, hc.2 a a.2, map_zero, LinearMap.zero_apply]
  exact h1 d.2

/-- If `x` and `y` are odd and `[x, x] = 0`, then `[x, y]` commutes with `x`. -/
theorem bracket_bracket_left_eq_zero (g : LieSuperalgebraB K L) {x y : L} (hx : x ∈ g.part 1)
    (hy : y ∈ g.part 1) (hxx : g.bracket x x = 0) : g.bracket (g.bracket x y) x = 0 := by
  have hxy := g.bracket_mem_part_zero_of_mem_part_one hx hy
  have h1 : g.bracket (g.bracket x y) x = -g.bracket (g.bracket x y) x := by
    conv_lhs => rw [g.bracket_bracket_apply_of_mem_part_one hx hy, hxx, map_zero, add_zero,
      bracket_comm_of_mem_part_one g hy hx]
    rw [g.bracket_eq_neg_of_mem_part_zero hxy, neg_neg]
  have h2 : (2 : K) • g.bracket (g.bracket x y) x = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The bracket of an odd vector of weight `α` and an odd vector of weight `-α` is the sum of an
element of the torus and a central element of the even part. -/
theorem IsEvenTorus.exists_bracket_eq_add (hT : IsEvenTorus g T) {α : Module.Dual K T} {x y : L}
    (hx : x ∈ g.part 1) (hxα : x ∈ g.weightSpace T α) (hy : y ∈ g.part 1)
    (hyα : y ∈ g.weightSpace T (-α)) :
    ∃ t : T, ∃ c ∈ evenCenter g, g.bracket x y = t + c := by
  obtain ⟨t, ht, c, hc, h1⟩ := hT.exists_eq_add _ (g.bracket_mem_part_zero_of_mem_part_one hx hy)
    (by simpa using g.bracket_mem_weightSpace hT.le_part_zero hxα hyα)
  exact ⟨⟨t, ht⟩, c, hc, h1⟩

/-- The pairing of the bracket of an odd vector of weight `α` and one of weight `-α` with an
element of the torus. -/
theorem IsEvenTorus.form_bracket_coe (hT : IsEvenTorus g T) (h : g.IsMetrized B)
    {α : Module.Dual K T} {x y : L} (hyα : y ∈ g.weightSpace T (-α)) (t : T) :
    B (g.bracket x y) t = α t * B x y := by
  have h1 : g.bracket y (t : L) = α t • y := by
    rw [← neg_eq_iff_eq_neg.mpr (g.bracket_eq_neg_of_mem_part_zero (hT.le_part_zero t.2) y), hyα t,
      LinearMap.neg_apply, neg_smul, neg_neg]
  rw [h.invariant, h1, map_smul, smul_eq_mul]

section TopWeight

variable {α β : Module.Dual K T} {e f : L} {t₀ : T}

/-- The value of `β` on the component in the torus of the bracket of an odd vector `x` of weight
`α` and an odd vector `y` of weight `-α`. -/
theorem IsTopWeight.apply_mul_form (hα : IsTopWeight g T α β e f t₀) (hT : IsEvenTorus g T)
    (h : g.IsMetrized B) {x y c : L} {t : T} (hyα : y ∈ g.weightSpace T (-α))
    (hc : c ∈ evenCenter g) (hxy : g.bracket x y = t + c) : β t * B e f = α t₀ * B x y := by
  rw [← hT.form_bracket_coe h hyα t₀, hxy, map_add, LinearMap.add_apply,
    hT.form_eq_zero h hc t₀.2, add_zero, ← hα.bracket_e_f, ← h.invariant, hα.e_mem_weightSpace t,
    map_smul, LinearMap.smul_apply, smul_eq_mul]

end TopWeight

/-- Let `x` be a non-zero odd vector of weight `α` with `[x, x] = 0`, and `y` an odd vector of
weight `-α`.  If the central component of `[x, y]` acts nilpotently, then `α` vanishes on the
component of `[x, y]` in the torus. -/
theorem apply_eq_zero_of_bracket_self_eq_zero {α : Module.Dual K T} {x y c : L} {t : T}
    (hx : x ∈ g.part 1) (hxα : x ∈ g.weightSpace T α) (hx0 : x ≠ 0) (hxx : g.bracket x x = 0)
    (hy : y ∈ g.part 1) (hc : IsNilpotent (g.bracket c)) (hxy : g.bracket x y = t + c) :
    α t = 0 := by
  by_contra hne
  have h1 := bracket_bracket_left_eq_zero g hx hy hxx
  rw [hxy, map_add, LinearMap.add_apply, hxα t] at h1
  exact hx0 (eq_zero_of_isNilpotent_of_apply_eq_smul hc (neg_ne_zero.mpr hne)
    (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h1))

omit [CharZero K] in
/-- A subspace stable under a nilpotent endomorphism `N` on which `N` is not zero contains a vector
`v` with `N v ≠ 0` and `N (N v) = 0`. -/
theorem exists_apply_ne_zero_apply_apply_eq_zero {N : Module.End K L} (hN : IsNilpotent N)
    {E : Submodule K L} (hE : ∀ x ∈ E, N x ∈ E) {x : L} (hx : x ∈ E) (hx0 : N x ≠ 0) :
    ∃ v ∈ E, N v ≠ 0 ∧ N (N v) = 0 := by
  classical
  have hex : ∃ k : ℕ, (N ^ k) (N x) = 0 := by
    obtain ⟨k, hk⟩ := hN
    exact ⟨k, by rw [hk, LinearMap.zero_apply]⟩
  have hmem : ∀ k : ℕ, (N ^ k) x ∈ E := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact hE _ ih
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => hx0 (by
    have h1 := Nat.find_spec hex
    rwa [h0, pow_zero, Module.End.one_apply] at h1)
  have h1 : ∀ j : ℕ, N ((N ^ j) x) = (N ^ j) (N x) := fun j => by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ', ← pow_succ]
  refine ⟨(N ^ k) x, hmem k, fun h2 => ?_, ?_⟩
  · rw [h1] at h2
    exact Nat.find_min hex (hk ▸ Nat.lt_succ_self k) h2
  · have h2 := Nat.find_spec hex
    rw [hk, pow_succ', Module.End.mul_apply] at h2
    rw [h1, h2]

section TopWeight

variable {α β : Module.Dual K T} {e f : L} {t₀ : T}

/-- If an element of the centre of the even part does not kill the odd vectors of an extreme
weight `α`, then the brackets of two odd vectors of weight `α` vanish. -/
theorem IsTopWeight.bracket_eq_zero (hα : IsTopWeight g T α β e f t₀) (hT : IsEvenTorus g T)
    (h : g.IsMetrized B) (hnil : ∀ c ∈ evenCenter g, IsNilpotent (g.bracket c)) {c₀ x₀ : L}
    (hc₀ : c₀ ∈ evenCenter g) (hx₀ : x₀ ∈ g.part 1) (hx₀α : x₀ ∈ g.weightSpace T α)
    (hcx : g.bracket c₀ x₀ ≠ 0) {x₁ x₂ : L} (hx₁ : x₁ ∈ g.part 1) (hx₁α : x₁ ∈ g.weightSpace T α)
    (hx₂ : x₂ ∈ g.part 1) (hx₂α : x₂ ∈ g.weightSpace T α) : g.bracket x₁ x₂ = 0 := by
  have hcE : ∀ x ∈ g.part 1 ⊓ g.weightSpace T α, g.bracket c₀ x ∈ g.part 1 ⊓ g.weightSpace T α :=
    fun x hx => ⟨by simpa using g.bracket_mem 0 1 c₀ x hc₀.1 hx.1,
      hT.bracket_mem_weightSpace hc₀ hx.2⟩
  obtain ⟨v, hv, hv1, hv2⟩ := exists_apply_ne_zero_apply_apply_eq_zero (hnil c₀ hc₀) hcE
    ⟨hx₀, hx₀α⟩ hcx
  set u := g.bracket c₀ v with hu
  have hu1 := hcE v hv
  have huu : g.bracket u u = 0 := by
    conv_lhs => rw [hu]
    rw [g.bracket_bracket_of_mem_part_zero' hc₀.1, hv2, map_zero, sub_zero,
      hc₀.2 _ (g.bracket_mem_part_zero_of_mem_part_one hv.1 hu1.1)]
  obtain ⟨y, hy, hyα, huy⟩ := hT.exists_form_ne_zero h hu1.1 hu1.2 hv1
  obtain ⟨t, c, hc, htc⟩ := hT.exists_bracket_eq_add hu1.1 hu1.2 hy hyα
  have hαt := apply_eq_zero_of_bracket_self_eq_zero hu1.1 hu1.2 hv1 huu hy (hnil c hc) htc
  by_contra hne
  have h2α : α + α ≠ 0 := fun h0 => by
    have h1 := LinearMap.congr_fun h0 t₀
    rw [LinearMap.add_apply, LinearMap.zero_apply, ← two_mul] at h1
    exact hα.apply_ne_zero ((mul_eq_zero.mp h1).resolve_left two_ne_zero)
  have hz := g.bracket_mem_weightSpace hT.le_part_zero hx₁α hx₂α
  obtain ⟨f', -, -, t', ht', h2⟩ := hT.exists_triple (α + α) h2α _
    (g.bracket_mem_part_zero_of_mem_part_one hx₁ hx₂) hz hne
  have h3 : B (g.bracket u y) t' = 0 := by
    rw [htc, map_add, LinearMap.add_apply, hT.form_eq_zero h hc t'.2, add_zero, ← ht',
      ← h.invariant, hz t, LinearMap.add_apply, hαt, add_zero, zero_smul, map_zero,
      LinearMap.zero_apply]
  rw [hT.form_bracket_coe h hyα] at h3
  rcases mul_eq_zero.mp h3 with h4 | h4
  · rw [LinearMap.add_apply, h4, add_zero] at h2
    exact two_ne_zero h2.symm
  · exact huy h4

/-- Let `x` and `x'` be odd vectors of an extreme weight `α` with `[x, [f, x']] = 0`, and `y` an odd
vector of weight `-α`.  Then `[x, y]` acts on `x'`, up to a multiple of `x`, by the value of `β` on
its component in the torus. -/
theorem IsTopWeight.exists_bracket_bracket_eq (hα : IsTopWeight g T α β e f t₀)
    (hT : IsEvenTorus g T) {x x' y c : L} {t : T} (hx : x ∈ g.part 1)
    (hxα : x ∈ g.weightSpace T α) (hx' : x' ∈ g.part 1) (hx'α : x' ∈ g.weightSpace T α)
    (hy : y ∈ g.part 1) (hyα : y ∈ g.weightSpace T (-α)) (hc : c ∈ evenCenter g)
    (hxy : g.bracket x y = t + c) (h0 : g.bracket x (g.bracket f x') = 0) :
    ∃ r : K, g.bracket (g.bracket x y) x' = β t • x' - r • x := by
  have hβ : β ≠ 0 := fun h1 => by
    have h2 := hα.apply_h
    rw [h1, LinearMap.zero_apply] at h2
    exact two_ne_zero h2.symm
  have hf0 : f ≠ 0 := fun h1 => by
    have h2 := hα.bracket_e_f
    rw [h1, map_zero] at h2
    have h3 := hα.apply_h
    rw [ZeroMemClass.coe_eq_zero.mp h2.symm, map_zero] at h3
    exact two_ne_zero h3.symm
  have hfx' : g.bracket f x' ∈ g.part 1 := by simpa using g.bracket_mem 0 1 f x' hα.f_mem hx'
  have hxy0 := g.bracket_mem_part_zero_of_mem_part_one hx hy
  obtain ⟨r, hr⟩ := hT.exists_eq_smul (-β) (neg_ne_zero.mpr hβ) f hα.f_mem hα.f_mem_weightSpace hf0
    (g.bracket y (g.bracket f x')) (g.bracket_mem_part_zero_of_mem_part_one hy hfx') (by
      have h1 := g.bracket_mem_weightSpace hT.le_part_zero hyα
        (g.bracket_mem_weightSpace hT.le_part_zero hα.f_mem_weightSpace hx'α)
      rwa [add_comm (-β) α, neg_add_cancel_left] at h1)
  -- the difference of the two sides is killed by `f` and `e`
  set w := g.bracket (g.bracket x y) x' - β t • x' + r • x with hw
  have hw1 : w ∈ g.part 1 := add_mem (sub_mem (by simpa using g.bracket_mem 0 1 _ x' hxy0 hx')
    (Submodule.smul_mem _ _ hx')) (Submodule.smul_mem _ _ hx)
  have hwα : w ∈ g.weightSpace T α := by
    refine add_mem (sub_mem ?_ (Submodule.smul_mem _ _ hx'α)) (Submodule.smul_mem _ _ hxα)
    rw [hxy, map_add, LinearMap.add_apply, hx'α t]
    exact add_mem (Submodule.smul_mem _ _ hx'α) (hT.bracket_mem_weightSpace hc hx'α)
  have hfw : g.bracket f w = 0 := by
    have h1 := g.bracket_bracket_apply_of_mem_part_one hx hy (g.bracket f x')
    have h2 : g.bracket (g.bracket x y) f = -(β t • f) := by
      rw [hxy, map_add, LinearMap.add_apply, hc.2 f hα.f_mem, add_zero, hα.f_mem_weightSpace t,
        LinearMap.neg_apply, neg_smul]
    have h3 : g.bracket x f = -g.bracket f x := by
      rw [g.bracket_eq_neg_of_mem_part_zero hα.f_mem, neg_neg]
    rw [h0, map_zero, add_zero, hr, map_smul, h3,
      g.bracket_bracket_of_mem_part_zero hxy0 f x', h2, map_neg, map_smul, LinearMap.neg_apply,
      LinearMap.smul_apply] at h1
    rw [hw, map_add, map_sub, map_smul, map_smul, sub_eq_neg_add, h1, smul_neg, neg_add_cancel]
  have hw0 : w = 0 := by
    have h1 := g.bracket_bracket_of_mem_part_zero' hα.e_mem f w
    rw [hα.bracket_e_f, hfw, hα.bracket_e_eq_zero w hw1 hwα, map_zero, map_zero, sub_zero,
      hwα t₀] at h1
    exact (smul_eq_zero.mp h1).resolve_left hα.apply_ne_zero
  refine ⟨r, ?_⟩
  rw [hw0] at hw
  rw [← sub_eq_zero, ← sub_add, ← hw]

/-- The centre of the even part acts by zero on the odd vectors of an extreme weight, if it acts
nilpotently. -/
theorem IsTopWeight.bracket_evenCenter_eq_zero [FiniteDimensional K L]
    [LieAlgebra.HasCentralRadical K (g.part 0)] (hα : IsTopWeight g T α β e f t₀)
    (hT : IsEvenTorus g T) (h : g.IsMetrized B) (hs : g.IsSimple)
    (hnil : ∀ c ∈ evenCenter g, IsNilpotent (g.bracket c)) {c₀ x : L} (hc₀ : c₀ ∈ evenCenter g)
    (hx : x ∈ g.part 1) (hxα : x ∈ g.weightSpace T α) : g.bracket c₀ x = 0 := by
  by_contra hcx
  have hx0 : x ≠ 0 := fun h0 => hcx (by rw [h0, map_zero])
  have hcx1 : g.bracket c₀ x ∈ g.part 1 := by simpa using g.bracket_mem 0 1 c₀ x hc₀.1 hx
  have hcxα := hT.bracket_mem_weightSpace hc₀ hxα
  have hxx := hα.bracket_eq_zero hT h hnil hc₀ hx hxα hcx hx hxα hx hxα
  -- a vector `y` that is orthogonal neither to `x` nor to `[c₀, x]`
  obtain ⟨y, hy, hyα, hxy, hcxy⟩ : ∃ y ∈ g.part 1, y ∈ g.weightSpace T (-α) ∧ B x y ≠ 0 ∧
      B (g.bracket c₀ x) y ≠ 0 := by
    obtain ⟨y₁, hy₁, hy₁α, h1⟩ := hT.exists_form_ne_zero h hx hxα hx0
    obtain ⟨y₂, hy₂, hy₂α, h2⟩ := hT.exists_form_ne_zero h hcx1 hcxα hcx
    by_cases h3 : B (g.bracket c₀ x) y₁ = 0
    · by_cases h4 : B x y₂ = 0
      · refine ⟨y₁ + y₂, add_mem hy₁ hy₂, add_mem hy₁α hy₂α, ?_, ?_⟩
        · rwa [map_add, h4, add_zero]
        · rwa [map_add, h3, zero_add]
      · exact ⟨y₂, hy₂, hy₂α, h4, h2⟩
    · exact ⟨y₁, hy₁, hy₁α, h1, h3⟩
  obtain ⟨t, c, hc, htc⟩ := hT.exists_bracket_eq_add hx hxα hy hyα
  have hαt := apply_eq_zero_of_bracket_self_eq_zero hx hxα hx0 hxx hy (hnil c hc) htc
  have hβt : β t ≠ 0 := fun h0 => by
    have h1 := hα.apply_mul_form hT h hyα hc htc
    rw [h0, zero_mul] at h1
    exact mul_ne_zero hα.apply_ne_zero hxy h1.symm
  have hact : ∀ z ∈ g.weightSpace T α, g.bracket (g.bracket x y) z = g.bracket c z := fun z hz => by
    rw [htc, map_add, LinearMap.add_apply, hz t, hαt, zero_smul, zero_add]
  have hax := bracket_bracket_left_eq_zero g hx hy hxx
  -- a vector `z` with `[x, [f, z]] = 0` is a multiple of `x`
  have hmul : ∀ z ∈ g.part 1, z ∈ g.weightSpace T α → g.bracket x (g.bracket f z) = 0 →
      ∃ r : K, z = r • x := by
    intro z hz hzα hz0
    obtain ⟨r, hr⟩ := hα.exists_bracket_bracket_eq hT hx hxα hz hzα hy hyα hc htc hz0
    refine ⟨(β t)⁻¹ * r, sub_eq_zero.mp
      (eq_zero_of_isNilpotent_of_apply_eq_smul (hnil c hc) hβt ?_)⟩
    rw [hact z hzα] at hr
    rw [hact x hxα] at hax
    rw [map_sub, map_smul, hax, smul_zero, sub_zero, hr, smul_sub, smul_smul,
      mul_inv_cancel_left₀ hβt]
  -- so `[x, [f, [c₀, x]]]` is not zero
  have hφ : g.bracket x (g.bracket f (g.bracket c₀ x)) ≠ 0 := by
    intro h0
    obtain ⟨r, hr⟩ := hmul _ hcx1 hcxα h0
    by_cases hr0 : r = 0
    · rw [hr0, zero_smul] at hr
      exact hcx hr
    · exact hx0 (eq_zero_of_isNilpotent_of_apply_eq_smul (hnil c₀ hc₀) hr0 hr)
  have hφ0 : ∀ z ∈ g.part 1, g.bracket x (g.bracket f z) ∈ g.part 0 := fun z hz =>
    g.bracket_mem_part_zero_of_mem_part_one hx (by simpa using g.bracket_mem 0 1 f z hα.f_mem hz)
  have hφα : ∀ z ∈ g.weightSpace T α, g.bracket x (g.bracket f z) ∈
      g.weightSpace T (α + (-β + α)) := fun z hz =>
    g.bracket_mem_weightSpace hT.le_part_zero hxα
      (g.bracket_mem_weightSpace hT.le_part_zero hα.f_mem_weightSpace hz)
  have hne : α + (-β + α) ≠ 0 := fun h0 => by
    have h1 := LinearMap.congr_fun h0 t
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.neg_apply, hαt, zero_add, add_zero,
      LinearMap.zero_apply, neg_eq_zero] at h1
    exact hβt h1
  -- and `[x, y]` kills every odd vector of weight `α`
  have hkill : ∀ z ∈ g.part 1, z ∈ g.weightSpace T α → g.bracket c z = 0 := by
    intro z hz hzα
    obtain ⟨r, hr⟩ := hT.exists_eq_smul _ hne _ (hφ0 _ hcx1) (hφα _ hcxα) hφ _ (hφ0 z hz)
      (hφα z hzα)
    obtain ⟨r', hr'⟩ := hmul (z - r • g.bracket c₀ x) (sub_mem hz (Submodule.smul_mem _ _ hcx1))
      (sub_mem hzα (Submodule.smul_mem _ _ hcxα))
      (by rw [map_sub, map_smul, map_sub, map_smul, hr, sub_self])
    rw [← hact z hzα, sub_eq_iff_eq_add.mp hr', map_add, map_smul, map_smul, hax,
      ← bracket_bracket_comm_of_mem_evenCenter hc₀ (g.bracket_mem_part_zero_of_mem_part_one hx hy),
      hax, map_zero, smul_zero, smul_zero, add_zero]
  have hc0 := hT.eq_zero_of_mem_evenCenter h hs ⟨x, hx, hxα, hx0⟩ hc hkill
  rw [hc0, add_zero] at htc
  rw [h.invariant, htc, hT.form_eq_zero h hc₀ t.2] at hcxy
  exact hcxy rfl

end TopWeight

/-- **The centre of the even part is zero**: let `g` be a finite-dimensional simple Lie superalgebra
over an algebraically closed field of characteristic zero, metrized by `B`, with a reductive even
part, an odd part that is not zero and zero Killing form.  Then the centre of the even part is
zero. -/
theorem evenCenter_eq_bot [IsAlgClosed K] [FiniteDimensional K L]
    [LieAlgebra.HasCentralRadical K (g.part 0)] (h : g.IsMetrized B) (hs : g.IsSimple)
    (h1 : g.part 1 ≠ ⊥) (hK : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 0) :
    evenCenter g = ⊥ := by
  have hnil : ∀ c ∈ evenCenter g, IsNilpotent (g.bracket c) := fun c hc =>
    isNilpotent_bracket_of_mem_evenCenter h hs hK hc
  obtain ⟨T, hT⟩ := exists_isEvenTorus g
  by_cases hroot : ∃ β : Module.Dual K T, β ≠ 0 ∧ ∃ e ∈ g.part 0, e ∈ g.weightSpace T β ∧ e ≠ 0
  · obtain ⟨β, hβ, e, he, heβ, he0⟩ := hroot
    obtain ⟨α, f, t₀, hα⟩ := hT.exists_isTopWeight h hs h1 hβ he heβ he0
    exact eq_bot_iff.mpr fun c hc => hT.eq_zero_of_mem_evenCenter h hs hα.exists_ne_zero hc
      fun x hx hxα => hα.bracket_evenCenter_eq_zero hT h hs hnil hc hx hxα
  · -- the even part is commutative
    push Not at hroot
    have hcomm : ∀ a ∈ g.part 0, a ∈ evenCenter g := by
      have h0 : ∀ a ∈ g.part 0, a ∈ g.weightSpace T 0 := by
        intro a ha t
        have h2 : ∀ v : L, g.bracket (t : L) v ∈ g.part 1 := by
          intro v
          have hv : v ∈ ⨆ α : Module.Dual K T, g.weightSpace T α := by
            rw [hT.iSup_weightSpace]
            exact Submodule.mem_top
          refine Submodule.iSup_induction _ (motive := fun v => g.bracket (t : L) v ∈ g.part 1) hv
            (fun α w hw => ?_) (by rw [map_zero]; exact zero_mem _)
            fun y z hy hz => by rw [map_add]; exact add_mem hy hz
          obtain ⟨w₀, hw₀, w₁, hw₁, rfl⟩ :=
            Submodule.mem_sup.mp (weightSpace_le_inf_part_sup_inf_part hT.le_part_zero α hw)
          have h3 : g.bracket (t : L) w₀ = 0 := by
            rw [hw₀.1 t]
            by_cases hα : α = 0
            · rw [hα, LinearMap.zero_apply, zero_smul]
            · rw [hroot α hα w₀ hw₀.2 hw₀.1, smul_zero]
          rw [map_add, h3, zero_add]
          simpa using g.bracket_mem 0 1 _ w₁ (hT.le_part_zero t.2) hw₁.2
        have h5 : g.bracket (t : L) a ∈ g.part 0 ⊓ g.part 1 :=
          ⟨by simpa using g.bracket_mem 0 0 _ a (hT.le_part_zero t.2) ha, h2 a⟩
        rw [g.isCompl.inf_eq_bot, Submodule.mem_bot] at h5
        rw [h5, LinearMap.zero_apply, zero_smul]
      intro a ha
      obtain ⟨t, ht, c, hc, rfl⟩ := hT.exists_eq_add a ha (h0 a ha)
      refine ⟨ha, fun b hb => ?_⟩
      rw [map_add, LinearMap.add_apply, hc.2 b hb, add_zero, h0 b hb ⟨t, ht⟩,
        LinearMap.zero_apply, zero_smul]
    -- so it has an invariant vector in the odd part
    have hN : LieModule.IsNilpotent (g.part 0) (g.partLieSubmodule 1) := by
      rw [LieModule.isNilpotent_iff_forall' (R := K)]
      intro a
      obtain ⟨k, hk⟩ := hnil a (hcomm a a.2)
      refine ⟨k, LinearMap.ext fun x => Subtype.ext ?_⟩
      have h2 : ∀ k : ℕ, (((LieModule.toEnd K (g.part 0) (g.partLieSubmodule 1) a ^ k) x :
          g.partLieSubmodule 1) : L) = (g.bracket (a : L) ^ k) (x : L) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
          rfl
      rw [h2, hk]
      rfl
    have hnt : Nontrivial (g.partLieSubmodule 1) := Submodule.nontrivial_iff_ne_bot.mpr h1
    have := LieModule.nontrivial_max_triv_of_isNilpotent K (g.part 0) (g.partLieSubmodule 1)
    obtain ⟨x, hx⟩ := exists_ne (0 : LieModule.maxTrivSubmodule K (g.part 0) (g.partLieSubmodule 1))
    refine absurd (Subtype.ext (Subtype.ext ?_)) hx
    refine eq_zero_of_forall_bracket_part_zero_eq_zero h hs (x : g.partLieSubmodule 1).2
      fun a ha => ?_
    exact congrArg Subtype.val ((LieModule.mem_maxTrivSubmodule K (g.part 0) (g.partLieSubmodule 1)
      x).1 x.2 ⟨a, ha⟩)

end ComparisonTheorems.BasicClassical
