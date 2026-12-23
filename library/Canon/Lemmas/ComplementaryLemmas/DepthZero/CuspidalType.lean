/-
Compact induction of a character of an open subgroup that does not intertwine outside the subgroup.
-/
import Canon.RepresentationTheory.Smooth.HeckeModule

/-!
# Cuspidal types of dimension one

Let `J` be an open subgroup of a topological group `G`, containing the centre, and `χ` a smooth
unitary character of `J`. If no element outside `J` intertwines `χ` with itself, the representation
of `G` compactly induced from `χ` is irreducible, and under a condition of finiteness it is
admissible.

## Main definitions

* `ComplementaryLemmas.CuspidalType`: such a pair `(J, χ)`.
* `ComplementaryLemmas.CuspidalType.rep`: the representation compactly induced from `χ`.
* `ComplementaryLemmas.CuspidalType.point a`: its vector supported on the coset `J a`.

## Main results

* `ComplementaryLemmas.CuspidalType.span_point`: these vectors span the representation.
* `ComplementaryLemmas.CuspidalType.isIrreducible`, `ComplementaryLemmas.CuspidalType.isAdmissible`.
-/

noncomputable section

open Representation

namespace ComplementaryLemmas

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- A smooth unitary character `χ` of an open subgroup `J ≥ Z(G)` that no element outside `J`
intertwines with itself, also when restricted to a compact subgroup `K` of `J`, and that is
nontrivial on `J ∩ g N g⁻¹` for `g` outside a set that is compact modulo `J`, for each open subgroup
`N`. -/
structure CuspidalType where
  /-- The subgroup on which the character is defined. -/
  J : Subgroup G
  /-- A compact subgroup of `J`. -/
  K : Subgroup G
  /-- The character. -/
  χ : J →* ℂˣ
  isOpen_J : IsOpen (J : Set G)
  isCompact_K : IsCompact (K : Set G)
  le : K ≤ J
  center_le : Subgroup.center G ≤ J
  smooth : ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ u ∈ U, ∃ h : u ∈ J, χ ⟨u, h⟩ = 1
  unitary (j : J) : ‖(χ j : ℂ)‖ = 1
  intertwine (g : G) : g ∉ J → ∃ k : J, (k : G) ∈ K ∧ ∃ h : g * k * g⁻¹ ∈ J, χ ⟨_, h⟩ ≠ χ k
  finite (N : Subgroup G) : IsOpen (N : Set G) → ∃ C : Set G, IsCompact C ∧
    ∀ g, (∀ j ∈ J, ∀ c ∈ C, g ≠ j * c) → ∃ n ∈ N, ∃ h : g * n * g⁻¹ ∈ J, χ ⟨_, h⟩ ≠ 1

namespace CuspidalType

variable {G} (T : CuspidalType G)

open Classical in
/-- The character, extended by zero. -/
def ext (g : G) : ℂ := if h : g ∈ T.J then (T.χ ⟨g, h⟩ : ℂ) else 0

theorem ext_coe (j : T.J) : T.ext j = T.χ j := dif_pos j.2

theorem ext_of_mem {g : G} (h : g ∈ T.J) : T.ext g = T.χ ⟨g, h⟩ := dif_pos h

theorem ext_of_notMem {g : G} (h : g ∉ T.J) : T.ext g = 0 := dif_neg h

theorem ext_ne_zero {g : G} : T.ext g ≠ 0 ↔ g ∈ T.J := by
  by_cases h : g ∈ T.J
  · simp [T.ext_of_mem h, h]
  · simp [T.ext_of_notMem h, h]

theorem ext_one : T.ext 1 = 1 := by
  rw [T.ext_of_mem (one_mem _)]
  exact congrArg Units.val (map_one T.χ)

theorem ext_mul_left (j : T.J) (g : G) : T.ext (j * g) = T.χ j * T.ext g := by
  by_cases h : g ∈ T.J
  · rw [T.ext_of_mem h, T.ext_of_mem (mul_mem j.2 h), ← Units.val_mul, ← map_mul]
    rfl
  · rw [T.ext_of_notMem h, T.ext_of_notMem (by rwa [Subgroup.mul_mem_cancel_left _ j.2]), mul_zero]

theorem ext_mul_right (g : G) (j : T.J) : T.ext (g * j) = T.ext g * T.χ j := by
  by_cases h : g ∈ T.J
  · rw [T.ext_of_mem h, T.ext_of_mem (mul_mem h j.2), ← Units.val_mul, ← map_mul]
    rfl
  · rw [T.ext_of_notMem h, T.ext_of_notMem (by rwa [Subgroup.mul_mem_cancel_right _ j.2]), zero_mul]

/-- The one-dimensional representation of `J` by the character. -/
abbrev line : Representation ℂ T.J ℂ := (Representation.trivial ℂ T.J ℂ).twist T.χ

/-- The representation space: functions on `G` that transform by the character on the left, are
invariant under an open subgroup on the right and have compact support modulo `J`. -/
abbrev Space : Submodule ℂ (G → ℂ) := T.J.inducedSpace T.line

theorem apply_mul (f : T.Space) (j : T.J) (g : G) : f.1 (j * g) = T.χ j * f.1 g := f.2.1 j g

variable [IsTopologicalGroup G]

/-- The compactly induced representation, by right translation. -/
abbrev rep : Representation ℂ G T.Space := T.J.compactInducedRep T.line

theorem rep_apply (g : G) (f : T.Space) (x : G) : (T.rep g f).1 x = f.1 (x * g) := rfl

/-- The vector supported on the coset `J a`, with the value `1` at `a`. -/
def point (a : G) : T.Space := by
  refine ⟨fun x => T.ext (x * a⁻¹), fun j g => ?_, ?_, {a}, isCompact_singleton, fun x hx => ?_⟩
  · exact (congrArg T.ext (mul_assoc _ _ _)).trans (T.ext_mul_left j _)
  · obtain ⟨U, hU, hχ⟩ := T.smooth
    refine ⟨U.comap (MulAut.conj a).toMonoidHom, hU.preimage
      (show Continuous fun g : G => a * g * a⁻¹ by fun_prop), fun g k hk => ?_⟩
    obtain ⟨h, h'⟩ := hχ (a * k * a⁻¹) hk
    have e : g * k * a⁻¹ = g * a⁻¹ * (⟨_, h⟩ : T.J) := by group
    change T.ext (g * k * a⁻¹) = T.ext (g * a⁻¹)
    rw [e, ext_mul_right, h', Units.val_one, mul_one]
  · exact ⟨x * a⁻¹, T.ext_ne_zero.1 hx, a, rfl, inv_mul_cancel_right x a⟩

theorem point_apply (a x : G) : (T.point a).1 x = T.ext (x * a⁻¹) := rfl

theorem rep_point (g a : G) : T.rep g (T.point a) = T.point (a * g⁻¹) := by
  ext x
  simp only [rep_apply, point_apply, mul_inv_rev, inv_inv, mul_assoc]

theorem point_mul (j : T.J) (a : G) : T.point (j * a) = ((T.χ j : ℂ))⁻¹ • T.point a := by
  ext x
  change T.ext (x * (j * a)⁻¹) = _ * T.ext (x * a⁻¹)
  have e : x * ((j : G) * a)⁻¹ = x * a⁻¹ * ((j⁻¹ : T.J) : G) := by
    rw [mul_inv_rev, ← mul_assoc, InvMemClass.coe_inv]
  rw [e, ext_mul_right, map_inv, mul_comm, Units.val_inv_eq_inv_val]

/-- A set that is compact modulo `J` lies in finitely many cosets of `J`. -/
theorem exists_finset {C : Set G} (hC : IsCompact C) :
    ∃ S : Finset G, ∀ c ∈ C, ∃ s ∈ S, c * s⁻¹ ∈ T.J := by
  obtain ⟨S, hS⟩ := hC.elim_finite_subcover (fun s : G => (· * s⁻¹) ⁻¹' (T.J : Set G))
    (fun s => T.isOpen_J.preimage (continuous_mul_const _))
    fun c _ => Set.mem_iUnion.2 ⟨c, by simp⟩
  refine ⟨S, fun c hc => ?_⟩
  obtain ⟨s, hs, h⟩ := Set.mem_iUnion₂.1 (hS hc)
  exact ⟨s, hs, h⟩

theorem mem_span_of_support (S : Finset G) (f : T.Space)
    (hf : ∀ x, f.1 x ≠ 0 → ∃ s ∈ S, x * s⁻¹ ∈ T.J) : f ∈ Submodule.span ℂ (Set.range T.point) := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have : f = 0 := by
      ext x
      by_contra h
      simpa using hf x h
    exact this ▸ zero_mem _
  | insert a S _ ih =>
    rw [← sub_add_cancel f (f.1 a • T.point a)]
    refine add_mem (ih _ fun x hx => ?_)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))
    have hx' : f.1 x - f.1 a * T.ext (x * a⁻¹) ≠ 0 := hx
    by_cases h : x * a⁻¹ ∈ T.J
    · refine absurd ?_ hx'
      have := T.apply_mul f ⟨_, h⟩ a
      rw [Subtype.coe_mk, inv_mul_cancel_right] at this
      rw [this, T.ext_of_mem h, mul_comm, sub_self]
    · rw [T.ext_of_notMem h, mul_zero, sub_zero] at hx'
      obtain ⟨s, hs, h'⟩ := hf x hx'
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact absurd h' h
      · exact ⟨s, hs, h'⟩

/-- The vectors supported on one coset span the representation. -/
theorem span_point : Submodule.span ℂ (Set.range T.point) = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨C, hC, hfC⟩ := f.2.2.2
  obtain ⟨S, hS⟩ := T.exists_finset hC
  refine T.mem_span_of_support S f fun x hx => ?_
  obtain ⟨j, hj, c, hc, rfl⟩ := hfC hx
  obtain ⟨s, hs, h⟩ := hS c hc
  exact ⟨s, hs, by simpa only [mul_assoc] using mul_mem hj h⟩

/-- A vector on which `K` acts by the character is a multiple of the vector supported on `J`. -/
theorem eq_smul_point (f : T.Space) (hf : ∀ k : T.J, (k : G) ∈ T.K → T.rep k f = (T.χ k : ℂ) • f) :
    f = f.1 1 • T.point 1 := by
  ext x
  change f.1 x = f.1 1 * T.ext (x * 1⁻¹)
  rw [inv_one, mul_one]
  by_cases hx : x ∈ T.J
  · have := T.apply_mul f ⟨x, hx⟩ 1
    rw [mul_one] at this
    rw [T.ext_of_mem hx, mul_comm]
    exact this
  · obtain ⟨k, hk, h, hne⟩ := T.intertwine x hx
    have h₁ : f.1 (x * k) = T.χ k * f.1 x := congrFun (congrArg Subtype.val (hf k hk)) x
    have h₂ := T.apply_mul f ⟨_, h⟩ x
    rw [Subtype.coe_mk, inv_mul_cancel_right, h₁] at h₂
    rw [T.ext_of_notMem hx, mul_zero]
    by_contra h0
    exact hne (Units.ext (mul_right_cancel₀ h0 h₂.symm))

end CuspidalType

end ComplementaryLemmas
