/-
Leading terms of lifts: the centre lies in a submodule with the radical leading terms.
-/
import Canon.Lemmas.Algebra.LeadingCentre
import Canon.Lemmas.Algebra.LeadingCommutator
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# The centre by leading terms of lifts: the descent

In the setting of `Canon.Lemmas.Algebra.LeadingLift`, with the products of the family known in
both orders up to a commutation factor `χ`, the centre of the algebra lies in every submodule of
central elements that is stable under the inverses of the automorphisms of the setting and
contains, for every member whose commutation factors with the members with vectors in `M` are
all one, an element with this member as its leading term.

* `Skein.GradedDomain.center_le_of_leading_lift`: the statement, by descent on the top degree of
  the lifts of the support.
-/

open Submodule

namespace Skein.GradedDomain

section Centre

variable {R A ι L V D Λ : Type*} [CommRing R] [NoZeroDivisors R] [Ring A] [Algebra R A]
  [AddCommMonoid V] [PartialOrder V] [IsOrderedCancelAddMonoid V]
  [AddCommMonoid D] [LinearOrder D] [IsOrderedCancelAddMonoid D]
  [AddCommMonoid Λ] [LinearOrder Λ] [IsOrderedCancelAddMonoid Λ]

/-- **The centre by leading terms of lifts.** In the setting of `noZeroDivisors_of_leading_lift`,
let the product `c s' * c s` be `χ (vec s) (vec s')` times the leading term of `c s * c s'`, up to
essential members with smaller vectors, and let the degrees be well ordered. Let `Z₀` be a
submodule of central elements such that

* for every member `c t` with vector in `M'` whose factors `χ (vec t) (vec s')` with the members
  with vectors in `M` are all one, `Z₀` contains an element that is `c t` up to members with
  vectors in `M'` of smaller degree;
* every finite set of members of the basis is carried into the classes of members with vectors
  in `M'` by an algebra automorphism that carries the members of the basis to multiples of
  members of the basis and whose inverse preserves `Z₀`.

Then `Z₀` contains the centre of the algebra. -/
theorem center_le_of_leading_lift [WellFoundedLT D] (b : Module.Basis ι R A) (c : L → A)
    (vec : L → V) (ess : Set L) (cls : L → ι) (hc : ∀ t ∈ ess, c t = b (cls t))
    (hess : ∀ s, ∃ t ∈ ess, vec t ≤ vec s ∧ ∃ r : R, c s = r • c t)
    (χ : V → V → R)
    (hprod : ∀ s s', ∃ s'', vec s'' = vec s + vec s' ∧ ∃ a : R, a ≠ 0 ∧
      c s * c s' - a • c s'' ∈ span R (c '' {t | t ∈ ess ∧ vec t < vec s + vec s'}) ∧
      c s' * c s - (χ (vec s) (vec s') * a) • c s'' ∈
        span R (c '' {t | t ∈ ess ∧ vec t < vec s + vec s'}))
    (deg : V → D) (hdeg : ∀ s s', deg (vec s + vec s') = deg (vec s) + deg (vec s'))
    (hlt : ∀ t s, vec t < vec s → deg (vec t) < deg (vec s))
    (d : ι → D) (hd : ∀ t ∈ ess, d (cls t) ≤ deg (vec t))
    (M M' : Set V) (hMM' : M ⊆ M') (hM : ∀ k ∈ M, ∀ k' ∈ M, k + k' ∈ M)
    (htaut : ∀ s, vec s ∈ M' → s ∈ ess) (hmin : ∀ s, vec s ∈ M → deg (vec s) ≤ d (cls s))
    (κ : V → Λ) (hκ : ∀ k k', κ (k + k') = κ k + κ k')
    (hκM : ∀ s s', vec s ∈ M → vec s' ∈ M → cls s = cls s' → κ (vec s) = κ (vec s'))
    (hκM' : ∀ s s', vec s ∈ M' → vec s' ∈ M' → κ (vec s) = κ (vec s') → cls s = cls s')
    (sω : L)
    (hω : ∀ g ∈ M', ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → N • vec sω + g ∈ M)
    (Z₀ : Submodule R A) (hZ₀ : ∀ y ∈ Z₀, ∀ a, y * a = a * y)
    (hZ : ∀ t, vec t ∈ M' → (∀ s', vec s' ∈ M → χ (vec t) (vec s') = 1) →
      ∃ y ∈ Z₀, y - c t ∈ span R (c '' {u | vec u ∈ M' ∧ deg (vec u) < deg (vec t)}))
    (hT : ∀ s : Finset ι, ∃ (e : A ≃ₐ[R] A) (σ : ι → ι),
      (∀ i, ∃ r : R, e (b i) = r • b (σ i)) ∧ (∀ i ∈ s, ∃ t, vec t ∈ M' ∧ cls t = σ i) ∧
        ∀ y ∈ Z₀, e.symm y ∈ Z₀)
    {z : A} (hz : z ∈ Subalgebra.center R A) : z ∈ Z₀ := by
  classical
  have hprod₁ : ∀ s s', ∃ s'', vec s'' = vec s + vec s' ∧ ∃ a : R, a ≠ 0 ∧
      c s * c s' - a • c s'' ∈ span R (c '' {t | t ∈ ess ∧ vec t < vec s + vec s'}) := by
    intro s s'
    obtain ⟨s'', hv, a, ha, h1, -⟩ := hprod s s'
    exact ⟨s'', hv, a, ha, h1⟩
  -- the classes with a lift in `M'`, a lift of each, and its degree
  let T' : Set ι := {i | ∃ s, vec s ∈ M' ∧ cls s = i}
  have hTl : ∀ i, ∃ s, i ∈ T' → vec s ∈ M' ∧ cls s = i := fun i => by
    by_cases h : i ∈ T'
    · obtain ⟨s, hs, e⟩ := h
      exact ⟨s, fun _ => ⟨hs, e⟩⟩
    · exact ⟨sω, fun h' => absurd h' h⟩
  choose lift hlift using hTl
  let δ : ι → D := fun i => deg (vec (lift i))
  have hδ : ∀ u, vec u ∈ M' → δ (cls u) = deg (vec u) := by
    intro u hu
    have hmem : cls u ∈ T' := ⟨u, hu, rfl⟩
    exact (deg_eq_and_key_eq_of_cls_eq b c vec ess cls hc hess hprod₁ deg hdeg hlt d hd M M' hMM'
      htaut hmin κ hκ hκM sω hω (hlift _ hmem).1 hu (hlift _ hmem).2).1
  have hlow : ∀ t, vec t ∈ M' →
      span R (c '' {u | vec u ∈ M' ∧ deg (vec u) < deg (vec t)}) ≤
        span R (b '' {l | l ∈ T' ∧ δ l < deg (vec t)}) := by
    intro t _
    refine span_mono ?_
    rintro _ ⟨u, ⟨hu, hlt_u⟩, rfl⟩
    refine ⟨cls u, ⟨⟨u, hu, rfl⟩, ?_⟩, (hc u (htaut u hu)).symm⟩
    rw [hδ u hu]
    exact hlt_u
  have hmax : ∀ x : A, x ≠ 0 →
      ∃ i₁ ∈ (b.repr x).support, ∀ j ∈ (b.repr x).support, δ j ≤ δ i₁ := by
    intro x hx0
    have hne : (b.repr x).support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      exact fun h => hx0 (b.repr.map_eq_zero_iff.1 h)
    exact Finset.exists_max_image _ δ hne
  -- the descent: an element that commutes with the members with vectors in `M`, supported in
  -- the classes with a lift in `M'`, lies in `Z₀`
  have key : ∀ D₀ : D, ∀ x : A, (∀ s', vec s' ∈ M → x * c s' = c s' * x) →
      (↑(b.repr x).support : Set ι) ⊆ T' → (∀ i ∈ (b.repr x).support, δ i ≤ D₀) → x ∈ Z₀ := by
    intro D₀
    refine WellFoundedLT.induction (motive := fun D₀ => ∀ x : A,
      (∀ s', vec s' ∈ M → x * c s' = c s' * x) → (↑(b.repr x).support : Set ι) ⊆ T' →
        (∀ i ∈ (b.repr x).support, δ i ≤ D₀) → x ∈ Z₀) D₀ ?_
    intro D₀ ih x hx hsupp hle
    set top : Finset ι := (b.repr x).support.filter fun i => δ i = D₀
    have hy : ∀ i, ∃ y, i ∈ top →
        y ∈ Z₀ ∧ y - b i ∈ span R (b '' {l | l ∈ T' ∧ δ l < D₀}) := by
      intro i
      by_cases hi : i ∈ top
      · obtain ⟨his, hiD⟩ := Finset.mem_filter.1 hi
        have hiT : i ∈ T' := hsupp his
        have hχ : ∀ s', vec s' ∈ M → χ (vec (lift i)) (vec s') = 1 := fun s' hs' =>
          commutator_eq_one_of_forall_deg_le b c vec ess cls hc hess χ hprod deg hdeg hlt d hd M
            M' hMM' hM htaut hmin κ hκ hκM hκM' sω hω hx lift
            (fun j hj => hlift j (hsupp hj)) his
            (fun j hj => (hle j hj).trans hiD.ge) hs'
        obtain ⟨y, hyZ, hy⟩ := hZ (lift i) (hlift i hiT).1 hχ
        refine ⟨y, fun _ => ⟨hyZ, ?_⟩⟩
        have h1 := hlow (lift i) (hlift i hiT).1 hy
        rw [hc _ (htaut _ (hlift i hiT).1), (hlift i hiT).2] at h1
        rw [← hiD]
        exact h1
      · exact ⟨0, fun h => absurd h hi⟩
    choose y hy using hy
    have hsumZ : ∑ i ∈ top, b.repr x i • y i ∈ Z₀ :=
      sum_mem fun i hi => Z₀.smul_mem _ (hy i hi).1
    -- the remainder is supported below `D₀`
    have hx' : x - ∑ i ∈ top, b.repr x i • y i ∈ span R (b '' {l | l ∈ T' ∧ δ l < D₀}) := by
      have e : x - ∑ i ∈ top, b.repr x i • y i =
          (x - ∑ i ∈ top, b.repr x i • b i) - ∑ i ∈ top, b.repr x i • (y i - b i) := by
        simp only [smul_sub, Finset.sum_sub_distrib]
        abel
      rw [e]
      refine sub_mem ?_ (sum_mem fun i hi => smul_mem _ _ (hy i hi).2)
      rw [b.mem_span_image]
      intro l hl
      have hl' := Finsupp.mem_support_iff.1 hl
      have hcoef : b.repr (x - ∑ i ∈ top, b.repr x i • b i) l =
          if l ∈ top then 0 else b.repr x l := by
        rw [map_sub, map_sum, Finsupp.sub_apply, Finsupp.finsetSum_apply]
        simp only [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
        split_ifs <;> simp
      rw [hcoef] at hl'
      have hlt_l : l ∉ top := fun h => hl' (if_pos h)
      rw [if_neg hlt_l] at hl'
      have hls : l ∈ (b.repr x).support := Finsupp.mem_support_iff.2 hl'
      refine ⟨hsupp hls, lt_of_le_of_ne (hle l hls) fun h => hlt_l ?_⟩
      exact Finset.mem_filter.2 ⟨hls, h⟩
    have hcomm : ∀ s', vec s' ∈ M →
        (x - ∑ i ∈ top, b.repr x i • y i) * c s' = c s' * (x - ∑ i ∈ top, b.repr x i • y i) := by
      intro s' hs'
      rw [sub_mul, mul_sub, hx s' hs', hZ₀ _ hsumZ]
    have hsub := b.mem_span_image.1 hx'
    have hrem : x - ∑ i ∈ top, b.repr x i • y i ∈ Z₀ := by
      by_cases h0 : x - ∑ i ∈ top, b.repr x i • y i = 0
      · rw [h0]
        exact Z₀.zero_mem
      · obtain ⟨i₁, hi₁, hmax₁⟩ := hmax _ h0
        exact ih (δ i₁) (hsub hi₁).2 _ hcomm (fun l hl => (hsub hl).1) hmax₁
    have e : x = (x - ∑ i ∈ top, b.repr x i • y i) + ∑ i ∈ top, b.repr x i • y i := by abel
    rw [e]
    exact Z₀.add_mem hrem hsumZ
  -- a central element is carried into the classes with a lift in `M'`
  obtain ⟨e, σ, he, hs, hZe⟩ := hT (b.repr z).support
  have hez : ∀ a, e z * a = a * e z := by
    intro a
    have h1 := (Subalgebra.mem_center_iff.1 hz) (e.symm a)
    have h2 := congrArg e h1
    rw [map_mul, map_mul, e.apply_symm_apply] at h2
    exact h2.symm
  have hsupp : (↑(b.repr (e z)).support : Set ι) ⊆ T' := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := support_repr_map_subset b e.toLinearMap σ he z hl
    exact hs i hi
  have hmem : e z ∈ Z₀ := by
    by_cases h0 : e z = 0
    · rw [h0]
      exact Z₀.zero_mem
    · obtain ⟨i₁, -, hmax₁⟩ := hmax _ h0
      exact key (δ i₁) _ (fun s' _ => hez _) hsupp hmax₁
  have := hZe _ hmem
  rwa [e.symm_apply_apply] at this

end Centre

end Skein.GradedDomain
