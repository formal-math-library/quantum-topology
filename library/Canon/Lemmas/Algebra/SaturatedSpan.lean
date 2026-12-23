/-
Saturated subgroups: torsion-free quotients of modules over the integers, and the span of
differences of basis elements in a free abelian group.
-/
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Saturated subgroups

A subgroup `N` of an abelian group `M` is saturated when `n • x ∈ N` with `n ≠ 0` forces `x ∈ N`;
this says that the quotient `M ⧸ N` is torsion free.  Over a commutative ring the regular
elements take the place of the non-zero integers.

## Main statements

* `Submodule.isTorsionFree_quotient_iff`: over a commutative ring, the quotient `M ⧸ N` is
  torsion free exactly when `r • x ∈ N` with `r` regular forces `x ∈ N`.
* `Submodule.isTorsionFree_quotient_submoduleOf_iff`: the same for the quotient of a submodule
  `A` by its intersection with `B`.
* `Submodule.isTorsionFree_int_quotient_iff`: the quotient `M ⧸ N` is torsion free exactly when
  `N` is saturated.
* `Submodule.isTorsionFree_int_quotient_submoduleOf_iff`: the quotient of a subgroup `A` by its
  intersection with `B` is torsion free exactly when `n • x ∈ B` with `n ≠ 0` and `x ∈ A` forces
  `x ∈ B`.
* `Finsupp.span_sub_single_eq_ker`: in the free abelian group on a set, the subgroup generated
  by a set of differences of two basis elements is the kernel of the map to the free abelian
  group on a quotient of the set.
* `Finsupp.mem_span_sub_single_of_zsmul_mem`: such a subgroup is saturated.
* `Finsupp.single_sub_single_mem_span_iff`: it contains the difference of two basis elements
  exactly when they are related by the equivalence relation which the given differences
  generate.
* `Finsupp.eq_and_eq_of_single_sub_single_eq`: a difference of two distinct basis elements
  determines its two terms.
-/

namespace Submodule

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The quotient of a module over a commutative ring by a submodule `N` is torsion free exactly
when `r • x ∈ N` with `r` regular forces `x ∈ N`. -/
theorem isTorsionFree_quotient_iff (N : Submodule R M) :
    Module.IsTorsionFree R (M ⧸ N) ↔ ∀ (r : R) (x : M), IsRegular r → r • x ∈ N → x ∈ N := by
  constructor
  · intro h r x hr hx
    have h1 : r • (Submodule.Quotient.mk x : M ⧸ N) = r • (0 : M ⧸ N) := by
      rw [smul_zero, ← Submodule.Quotient.mk_smul]
      exact (Submodule.Quotient.mk_eq_zero N).2 hx
    exact (Submodule.Quotient.mk_eq_zero N).1 (h.isSMulRegular hr h1)
  · intro h
    refine ⟨fun r hr y z hyz => ?_⟩
    induction y using Submodule.Quotient.induction_on with
    | H x =>
      induction z using Submodule.Quotient.induction_on with
      | H x' =>
        have h1 : r • (x - x') ∈ N := by
          rw [smul_sub]
          exact (Submodule.Quotient.eq N).1 hyz
        exact (Submodule.Quotient.eq N).2 (h r _ hr h1)

/-- The quotient of a submodule `A` by its intersection with a submodule `B` is torsion free
exactly when `r • x ∈ B` with `r` regular and `x ∈ A` forces `x ∈ B`. -/
theorem isTorsionFree_quotient_submoduleOf_iff (A B : Submodule R M) :
    Module.IsTorsionFree R (↥A ⧸ B.submoduleOf A) ↔
      ∀ (r : R) (x : M), IsRegular r → x ∈ A → r • x ∈ B → x ∈ B := by
  rw [isTorsionFree_quotient_iff]
  constructor
  · intro h r x hr hxA hx
    exact h r ⟨x, hxA⟩ hr hx
  · intro h r x hr hx
    exact h r x hr x.2 hx

end CommRing

variable {M : Type*} [AddCommGroup M]

/-- The quotient of an abelian group by a subgroup `N` is torsion free exactly when `N` is
saturated: `n • x ∈ N` with `n ≠ 0` forces `x ∈ N`. -/
theorem isTorsionFree_int_quotient_iff (N : Submodule ℤ M) :
    Module.IsTorsionFree ℤ (M ⧸ N) ↔ ∀ (n : ℤ) (x : M), n ≠ 0 → n • x ∈ N → x ∈ N := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  constructor
  · intro h n x hn hx
    have h1 : n • (Submodule.Quotient.mk x : M ⧸ N) = 0 := by
      rw [← Submodule.Quotient.mk_smul]
      exact (Submodule.Quotient.mk_eq_zero N).2 hx
    rcases h n _ h1 with h0 | h0
    · exact absurd h0 hn
    · exact (Submodule.Quotient.mk_eq_zero N).1 h0
  · intro h n y hy
    induction y using Submodule.Quotient.induction_on with
    | H x =>
      by_cases hn : n = 0
      · exact Or.inl hn
      · rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hy
        exact Or.inr ((Submodule.Quotient.mk_eq_zero N).2 (h n x hn hy))

/-- The quotient of a subgroup `A` by its intersection with a subgroup `B` is torsion free
exactly when `n • x ∈ B` with `n ≠ 0` and `x ∈ A` forces `x ∈ B`. -/
theorem isTorsionFree_int_quotient_submoduleOf_iff (A B : Submodule ℤ M) :
    Module.IsTorsionFree ℤ (↥A ⧸ B.submoduleOf A) ↔
      ∀ (n : ℤ) (x : M), n ≠ 0 → x ∈ A → n • x ∈ B → x ∈ B := by
  rw [isTorsionFree_int_quotient_iff]
  constructor
  · intro h n x hn hxA hx
    exact h n ⟨x, hxA⟩ hn hx
  · intro h n x hn hx
    exact h n x hn x.2 hx

end Submodule

namespace Finsupp

variable {ι : Type*}

/-- In the free abelian group on a set, the subgroup generated by a set `G` of differences of
two basis elements is the kernel of the map to the free abelian group on the quotient of the set
by the relation which relates `a` and `b` when the difference of their basis elements lies in
`G`. -/
theorem span_sub_single_eq_ker {G : Set (ι →₀ ℤ)}
    (hG : ∀ x ∈ G, ∃ a b, x = single a 1 - single b 1) :
    Submodule.span ℤ G = LinearMap.ker
      (lmapDomain ℤ ℤ (Quot.mk fun a b => single a (1 : ℤ) - single b 1 ∈ G)) := by
  classical
  let r : ι → ι → Prop := fun a b => single a (1 : ℤ) - single b 1 ∈ G
  let φ : (ι →₀ ℤ) →ₗ[ℤ] (Quot r →₀ ℤ) := lmapDomain ℤ ℤ (Quot.mk r)
  let ψ : (ι →₀ ℤ) →ₗ[ℤ] (ι →₀ ℤ) := lmapDomain ℤ ℤ fun a => (Quot.mk r a).out
  have hgen : ∀ a b, Relation.EqvGen r a b →
      single a (1 : ℤ) - single b 1 ∈ Submodule.span ℤ G := by
    intro a b h
    induction h with
    | rel a b h => exact Submodule.subset_span h
    | refl a => simp
    | symm a b _ ih => simpa using neg_mem ih
    | trans a b c _ _ ih1 ih2 => simpa using add_mem ih1 ih2
  have hsub : ∀ y : ι →₀ ℤ, y - ψ y ∈ Submodule.span ℤ G := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz =>
      have h1 : y + z - ψ (y + z) = (y - ψ y) + (z - ψ z) := by
        rw [map_add, add_sub_add_comm]
      rw [h1]
      exact add_mem hy hz
    | single a m =>
      have h1 : single a m - ψ (single a m) =
          m • (single a (1 : ℤ) - single (Quot.mk r a).out 1) := by
        simp [ψ, lmapDomain_apply, mapDomain_single, smul_sub]
      rw [h1]
      exact Submodule.smul_mem _ _
        (hgen _ _ (Quot.eqvGen_exact (Quot.out_eq (Quot.mk r a)).symm))
  have hψ : ∀ y : ι →₀ ℤ, φ y = 0 → ψ y = 0 := by
    intro y hy
    have h1 : ψ y = mapDomain Quot.out (φ y) := by
      simp only [ψ, φ, lmapDomain_apply]
      rw [← mapDomain_comp]
      rfl
    rw [h1, hy, mapDomain_zero]
  refine le_antisymm (Submodule.span_le.2 fun y hy => ?_) fun y hy => ?_
  · obtain ⟨a, b, rfl⟩ := hG y hy
    have hab : Quot.mk r a = Quot.mk r b := Quot.sound hy
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    simp only [lmapDomain_apply, mapDomain_single]
    rw [hab]
  · have h2 := hsub y
    rwa [hψ y (LinearMap.mem_ker.1 hy), sub_zero] at h2

/-- In the free abelian group on a set, the subgroup generated by a set of differences of two
basis elements is saturated: it is the kernel of a map to a free abelian group. -/
theorem mem_span_sub_single_of_zsmul_mem {G : Set (ι →₀ ℤ)}
    (hG : ∀ x ∈ G, ∃ a b, x = single a 1 - single b 1) {n : ℤ} (hn : n ≠ 0) {x : ι →₀ ℤ}
    (hx : n • x ∈ Submodule.span ℤ G) : x ∈ Submodule.span ℤ G := by
  rw [span_sub_single_eq_ker hG, LinearMap.mem_ker] at hx ⊢
  rw [map_smul] at hx
  exact (smul_eq_zero.1 hx).resolve_left hn

/-- In the free abelian group on a set, the difference of two basis elements lies in the
subgroup generated by a set `G` of such differences exactly when the two elements are related by
the equivalence relation generated by the pairs whose difference lies in `G`. -/
theorem single_sub_single_mem_span_iff {G : Set (ι →₀ ℤ)}
    (hG : ∀ x ∈ G, ∃ a b, x = single a 1 - single b 1) (a b : ι) :
    single a (1 : ℤ) - single b 1 ∈ Submodule.span ℤ G ↔
      Relation.EqvGen (fun a b => single a (1 : ℤ) - single b 1 ∈ G) a b := by
  rw [span_sub_single_eq_ker hG, LinearMap.mem_ker, map_sub, sub_eq_zero]
  simp only [lmapDomain_apply, mapDomain_single]
  rw [(single_left_injective (one_ne_zero : (1 : ℤ) ≠ 0)).eq_iff]
  exact ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

/-- Two differences of two distinct basis elements of a free abelian group are equal only if
they have the same terms. -/
theorem eq_and_eq_of_single_sub_single_eq {a b m w : ι} (hab : a ≠ b)
    (h : single a (1 : ℤ) - single b 1 = single m 1 - single w 1) : a = m ∧ b = w := by
  classical
  have ha := DFunLike.congr_fun h a
  have hb := DFunLike.congr_fun h b
  simp only [Finsupp.coe_sub, Pi.sub_apply, single_apply, if_true, if_neg hab.symm, if_neg hab,
    sub_zero, zero_sub] at ha hb
  constructor
  · by_contra hne
    rw [if_neg (Ne.symm hne)] at ha
    split_ifs at ha <;> omega
  · by_contra hne
    rw [if_neg (Ne.symm hne)] at hb
    split_ifs at hb <;> omega

end Finsupp
