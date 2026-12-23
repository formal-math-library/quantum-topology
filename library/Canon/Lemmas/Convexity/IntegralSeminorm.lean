import Canon.Lemmas.Convexity.IntegralSublinear
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Seminorms with integral values on a lattice

Let `V` and `W` be finite-dimensional real vector spaces with a pairing `P`.  A seminorm on `V`
is determined by its values on a full lattice.  If these values are natural numbers, and every
integral functional on the lattice is the pairing with an element of a set `Λ ⊆ W`, then the
seminorm is `x ↦ max |P x β|` over a finite subset of `Λ`, and its dual unit ball is the convex
hull of that subset and its negative.

## Main results

* `Seminorm.eq_of_eqOn_span_int`: uniqueness from the values on a lattice.
* `IntegralSublinear.existsUnique_seminorm`: a subadditive homogeneous function with natural
  values on a lattice extends uniquely, and the extension is a maximum over a finite set.
* `Seminorm.setOf_pairing_le_eq_convexHull`: the dual ball of a maximum of finitely many absolute
  values of functionals.
-/

open scoped Pointwise

namespace Seminorm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]

/-- Two seminorms on a finite-dimensional real vector space that agree on the lattice spanned by a
basis are equal: a multiple of any vector is within bounded seminorm of the lattice. -/
theorem eq_of_eqOn_span_int (b : Module.Basis ι ℝ V) {p p' : Seminorm ℝ V}
    (h : ∀ z ∈ Submodule.span ℤ (Set.range b), p z = p' z) : p = p' := by
  have hb : ∀ (q : Seminorm ℝ V) (c : ι → ℝ), (∀ i, |c i| ≤ 1) →
      q (∑ i, c i • b i) ≤ ∑ i, q (b i) := fun q c hc ↦ by
    refine le_trans (Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) _ _)
      (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [map_smul_eq_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (apply_nonneg q _) (hc i)
  refine Seminorm.ext fun x ↦ ?_
  by_contra hx
  have hpos : 0 < |p x - p' x| := abs_pos.2 (sub_ne_zero.2 hx)
  obtain ⟨n, hn⟩ := exists_nat_gt ((∑ i, p (b i) + ∑ i, p' (b i)) / |p x - p' x|)
  rw [div_lt_iff₀ hpos] at hn
  set z := ∑ i, ⌊(n : ℝ) * b.repr x i⌋ • b i with hz
  have hzmem : z ∈ Submodule.span ℤ (Set.range b) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hd : (n : ℝ) • x - z = ∑ i, Int.fract ((n : ℝ) * b.repr x i) • b i := by
    conv_lhs => enter [1, 2]; rw [← b.sum_repr x]
    rw [hz, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Int.fract, sub_smul, smul_smul, Int.cast_smul_eq_zsmul]
  have hf : ∀ i, |Int.fract ((n : ℝ) * b.repr x i)| ≤ 1 := fun i ↦ by
    rw [abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le
  have hq : ∀ q : Seminorm ℝ V, |(n : ℝ) * q x - q z| ≤ ∑ i, q (b i) := fun q ↦ by
    have h' : |q ((n : ℝ) • x) - q z| ≤ q ((n : ℝ) • x - z) := abs_sub_map_le_sub q _ _
    rw [map_smul_eq_mul, Real.norm_natCast, hd] at h'
    exact h'.trans (hb q _ hf)
  have h1 := hq p
  have h2 := hq p'
  rw [← h z hzmem] at h2
  have h3 : (n : ℝ) * |p x - p' x| = |((n : ℝ) * p x - p z) - ((n : ℝ) * p' x - p z)| := by
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_mul,
      abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    congr 1
    ring
  have h4 := abs_sub ((n : ℝ) * p x - p z) ((n : ℝ) * p' x - p z)
  linarith

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The seminorm `x ↦ max |P x β|` over a finite nonempty set of vectors `β`. -/
theorem exists_eq_sup'_abs (P : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) {B : Finset W} (hB : B.Nonempty) :
    ∃ p : Seminorm ℝ V, ∀ x, p x = B.sup' hB fun β ↦ |P x β| := by
  refine ⟨Seminorm.of (fun x ↦ B.sup' hB fun β ↦ |P x β|) (fun x y ↦ ?_) fun a x ↦ ?_, fun x ↦ rfl⟩
  · refine Finset.sup'_le _ _ fun β hβ ↦ ?_
    rw [map_add, LinearMap.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (Finset.le_sup' (fun β ↦ |P x β|) hβ)
      (Finset.le_sup' (fun β ↦ |P y β|) hβ))
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs]
    rw [← Finset.mul₀_sup' (abs_nonneg a)]

/-- The unit ball of a maximum of absolute values of functionals is cut out by finitely many
inequalities. -/
theorem setOf_le_one_eq_of_eq_sup'_abs (P : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) {B : Finset W} (hB : B.Nonempty)
    {p : Seminorm ℝ V} (hp : ∀ x, p x = B.sup' hB fun β ↦ |P x β|) :
    {x | p x ≤ 1} = {x | ∀ β ∈ B, |P x β| ≤ 1} := by
  ext x
  simp [hp]

/-- The dual unit ball of `x ↦ max |P x β|` is the convex hull of the vectors `± β`, provided that
every functional on `W` is given by `P`. -/
theorem setOf_pairing_le_eq_convexHull [FiniteDimensional ℝ W] (P : V →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hP : Function.Surjective P) {B : Finset W} (hB : B.Nonempty) {p : Seminorm ℝ V}
    (hp : ∀ x, p x = B.sup' hB fun β ↦ |P x β|) :
    {y | ∀ x, P x y ≤ p x} = convexHull ℝ ((B : Set W) ∪ -(B : Set W)) := by
  apply Set.Subset.antisymm
  · intro y hy
    by_contra hn
    let e := (Module.finBasis ℝ W).equivFun
    have hne : e y ∉ e '' convexHull ℝ ((B : Set W) ∪ -(B : Set W)) := fun ⟨_, hw, he⟩ ↦
      hn (e.injective he ▸ hw)
    have himg : e '' convexHull ℝ ((B : Set W) ∪ -(B : Set W))
        = convexHull ℝ (e '' ((B : Set W) ∪ -(B : Set W))) := e.toLinearMap.image_convexHull _
    rw [himg] at hne
    have hclosed : IsClosed (convexHull ℝ (e '' ((B : Set W) ∪ -(B : Set W)))) :=
      (Set.Finite.isClosed_convexHull ℝ
        ((B.finite_toSet.union B.finite_toSet.neg).image _))
    obtain ⟨f, u, hfu, huy⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hclosed hne
    obtain ⟨x, hx⟩ := hP (f.toLinearMap ∘ₗ e.toLinearMap)
    have hval : ∀ w, P x w = f (e w) := fun w ↦ LinearMap.congr_fun hx w
    have hlt : ∀ w ∈ (B : Set W) ∪ -(B : Set W), P x w < u := fun w hw ↦
      hval w ▸ hfu _ (subset_convexHull ℝ _ ⟨w, hw, rfl⟩)
    have hpu : p x < u := by
      rw [hp, Finset.sup'_lt_iff]
      intro β hβ
      have := hlt (-β) (Or.inr (by simpa using hβ))
      rw [map_neg] at this
      exact abs_lt.2 ⟨by linarith, hlt β (Or.inl hβ)⟩
    have := hy x
    rw [hval] at this
    linarith
  · refine convexHull_min ?_ ?_
    · rintro y (hy | hy) x <;> rw [hp]
      · exact (le_abs_self _).trans (Finset.le_sup' (fun β ↦ |P x β|) hy)
      · refine le_trans ?_ (Finset.le_sup' (fun β ↦ |P x β|) (Set.mem_neg.1 hy))
        rw [map_neg, abs_neg]
        exact le_abs_self _
    · intro y hy z hz a c ha hc hac x
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left (hy x) ha, mul_le_mul_of_nonneg_left (hz x) hc,
        congrArg (· * p x) hac]

/-- The vertices of the dual unit ball lie in every symmetric set that contains the vectors. -/
theorem extremePoints_setOf_pairing_le_subset [FiniteDimensional ℝ W] (P : V →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hP : Function.Surjective P) {B : Finset W} (hB : B.Nonempty) {p : Seminorm ℝ V}
    (hp : ∀ x, p x = B.sup' hB fun β ↦ |P x β|) (Λ : AddSubgroup W) (hΛ : ∀ β ∈ B, β ∈ Λ) :
    Set.extremePoints ℝ {y | ∀ x, P x y ≤ p x} ⊆ Λ := by
  rw [setOf_pairing_le_eq_convexHull P hP hB hp]
  refine extremePoints_convexHull_subset.trans ?_
  rintro y (hy | hy)
  · exact hΛ y hy
  · simpa using Λ.neg_mem (hΛ _ (Set.mem_neg.1 hy))

end Seminorm

namespace IntegralSublinear

variable {A V W : Type*} [AddCommGroup A] [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
  [Module ℝ W] {ι : Type*} [Fintype ι]

/-- **Thurston's polyhedron lemma.**  Let `j : A → V` map a finitely generated group onto the
lattice spanned by a basis, and let every homomorphism `A → ℤ` be the pairing with an element of
`Λ`.  A function `q` on `A` with natural values that is subadditive and absolutely homogeneous
over `ℤ` is `a ↦ max |P (j a) β|` over a finite nonempty subset of `Λ`, and this maximum is the
only seminorm on `V` that agrees with `q`. -/
theorem existsUnique_seminorm [AddGroup.FG A] (j : A →+ V) (b : Module.Basis ι ℝ V)
    (hj : Set.range j = (Submodule.span ℤ (Set.range b) : Set V))
    (P : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) {Λ : Set W}
    (hΛ : ∀ f : A →+ ℤ, ∃ β ∈ Λ, ∀ a, P (j a) β = f a) {q : A → ℕ}
    (hadd : ∀ a b, q (a + b) ≤ q a + q b) (hsmul : ∀ (n : ℤ) a, q (n • a) = n.natAbs * q a) :
    ∃ (B : Finset W) (hB : B.Nonempty) (p : Seminorm ℝ V), (∀ β ∈ B, β ∈ Λ) ∧
      (∀ x, p x = B.sup' hB fun β ↦ |P x β|) ∧ (∀ a, p (j a) = q a) ∧
      ∀ p' : Seminorm ℝ V, (∀ a, p' (j a) = q a) → p' = p := by
  classical
  obtain ⟨F, hF, hq⟩ := exists_finset_sup_natAbs hadd hsmul
  choose β hβ hβa using hΛ
  obtain ⟨p, hp⟩ := Seminorm.exists_eq_sup'_abs P (hF.image β)
  have hpq : ∀ a, p (j a) = q a := fun a ↦ by
    rw [hp, Finset.sup'_image, hq]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun f hf ↦ ?_
      simp only [Function.comp_apply, hβa, ← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast Finset.le_sup (f := fun f ↦ (f a).natAbs) hf
    · obtain ⟨f, hf, hfa⟩ := Finset.exists_mem_eq_sup F hF fun f ↦ (f a).natAbs
      refine le_trans (le_of_eq ?_) (Finset.le_sup' _ hf)
      simp only [Function.comp_apply, hβa, hfa, Nat.cast_natAbs, Int.cast_abs]
  refine ⟨F.image β, hF.image β, p, ?_, hp, hpq, fun p' hp' ↦ ?_⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨f, -, rfl⟩
    exact hβ f
  · refine Seminorm.eq_of_eqOn_span_int b fun z hz ↦ ?_
    obtain ⟨a, rfl⟩ : z ∈ Set.range j := hj ▸ hz
    rw [hp', hpq]

end IntegralSublinear
