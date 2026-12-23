/-
The bimodules of crossed red strands as the strips between orders.
-/
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidBase
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidTensor
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidTriangle
import Canon.Lemmas.FloerLinks.Webster.Moves.CrossingBraid

/-!
# `B_σ` is the strip between two orders

By induction on the inversions of `σ`. For every first crossing the products with it are the
strip; two first crossings give the same products, as they begin a square or a triangle of
crossings, and every diagram has a first crossing.

## Main statements

* `FloerLinks.Webster.RedStrip.braidingStrip_bijective`: the map to the strip is bijective.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedStrip

universe u v

open KLR KLR.StendhalTriple BalancedTensorProduct
open KLR.WStendhalDiagram (inversions)
open KLRAlgebra (lo hi)
open FurtherTheory.Webster (inversions_of_descent descent_of_inversions exists_descent_of_inversions
  eq_one_of_inversions mul_redSwap_mul_redSwap mulRange_congr mulRange_le_of_far ProductsSpan)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} {l : ℕ} {ν : Multiset I}

/-- The span of the products is the image of their tensor product. -/
theorem mem_mulRange_iff_exists {σ τ : Equiv.Perm (Fin l)} {lam : Fin l → I → ℕ}
    (hlen : inversions (τ * σ) = inversions σ + inversions τ)
    {x : BraidingBimodule Q lam (τ * σ) ν} :
    x ∈ mulRange Q ν rfl lam hlen ↔ ∃ z, composeBraidingTensor Q hlen z = x := by
  constructor
  · intro hx
    rw [mulRange, Submodule.map₂] at hx
    refine Submodule.iSup_induction _ (motive := fun x => ∃ z, composeBraidingTensor Q hlen z = x)
      hx (fun a z hz => ?_) ⟨0, map_zero _⟩ ?_
    · obtain ⟨y, -, rfl⟩ := hz
      exact ⟨tmulHom _ _ _ a.1 y, rfl⟩
    · rintro _ _ ⟨z, rfl⟩ ⟨z', rfl⟩
      exact ⟨z + z', map_add _ _ _⟩
  · rintro ⟨z, rfl⟩
    induction z using tmul_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul x y => exact braidingMul_mem_mulRange Q rfl rfl hlen x y
    | add a b ha hb => rw [map_add]; exact add_mem ha hb

section Induction

variable [Fintype I] (hQ : IsParameterPolynomials C Q) {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν)

variable (l) in
/-- The map to the strip is bijective below `N` inversions. -/
def StripsBelow (N : ℕ) : Prop :=
  ∀ (lam : Fin l → I → ℕ) (ρ : Equiv.Perm (Fin l))
    (h : lam = lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹), inversions ρ < N →
      Function.Bijective (braidingStrip hQ lam hν 1 ρ h (mul_one ρ).symm)

variable {hQ hν} {N : ℕ} (hb : StripsBelow l hQ hν N)

include hb

omit [Fintype I] in
/-- Below `N` inversions the map is bijective from every order. -/
theorem StripsBelow.bijective (lam : Fin l → I → ℕ) {lam' : Fin l → I → ℕ}
    {π ρ π' : Equiv.Perm (Fin l)} (h : lam' = lam ∘ ⇑π⁻¹) (hπ : π' = ρ * π)
    (hρ : inversions ρ < N) : Function.Bijective (braidingStrip hQ lam hν π ρ h hπ) := by
  subst h
  exact braidingStrip_bijective_of_one_order hQ lam hν π ρ rfl (by simp) hπ
    (hb _ ρ (by simp) hρ)

variable {lam : Fin l → I → ℕ} {σ τ π : Equiv.Perm (Fin l)} (e : τ * σ = π)
  (hlen : inversions π = inversions σ + inversions τ) (hσ : inversions σ < N)
  (hτ : inversions τ < N) (h : lam = lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹)

include hσ hτ

/-- **On the products of smaller ones the map to the strip is bijective.** -/
theorem bijOn_mulRange {π' : Equiv.Perm (Fin l)} (hπ : π' = π * 1) :
    Set.BijOn (braidingStrip hQ lam hν 1 π h hπ) (mulRange Q ν e lam hlen : Set _) Set.univ := by
  subst e hπ
  have hG := bijective_braidingStrip_comp_composeBraidingTensor hQ lam hν (π := 1) (π₂ := σ * 1)
    (π₃ := τ * σ * 1) (h := h) (hπ := rfl) (h₂ := by rw [mul_one]) (hπ₃ := mul_assoc τ σ 1)
    (hb.bijective lam h rfl hσ) (hb.bijective lam _ _ hτ) hlen rfl
    (hasExactProduct_blockUnit 1 σ τ hlen)
  refine ⟨fun x _ => trivial, fun x hx y hy hxy => ?_, fun y _ => ?_⟩
  · obtain ⟨z, rfl⟩ := (mem_mulRange_iff_exists hlen).1 hx
    obtain ⟨w, rfl⟩ := (mem_mulRange_iff_exists hlen).1 hy
    exact congrArg _ (hG.1 hxy)
  · obtain ⟨z, hz⟩ := hG.2 y
    exact ⟨_, (mem_mulRange_iff_exists hlen).2 ⟨z, rfl⟩, hz⟩

/-- The products of smaller ones are all of a bimodule that is a strip. -/
theorem mulRange_eq_top_of_bijective (hπ : inversions π < N) :
    mulRange Q ν e lam hlen = ⊤ := by
  have h : lam = lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹ := by simp
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨w, hw, hwx⟩ := (bijOn_mulRange hb e hlen hσ hτ h (mul_one π).symm).surjOn
    (Set.mem_univ (braidingStrip hQ lam hν 1 π h (mul_one π).symm x))
  exact (hb lam π h hπ).1 hwx ▸ hw

omit hσ hτ

/-- Below `N` inversions the products span. -/
theorem StripsBelow.productsSpan : ProductsSpan Q l ν N := fun _ _ _ _ e hlen hπ =>
  mulRange_eq_top_of_bijective hb e hlen (by omega) (by omega) hπ

/-- **The triangle**: the products below either first crossing are everything. -/
theorem mulRange_eq_top_of_triangle (hN : 3 ≤ N) {a b : Fin (l - 1)} (hab : hi a = lo b)
    {ρ : Equiv.Perm (Fin l)} (ea : redSwap a * redSwap b * redSwap a = ρ)
    (eb : redSwap b * redSwap a * redSwap b = ρ)
    (hla : inversions ρ = inversions (redSwap a) + inversions (redSwap a * redSwap b))
    (hlb : inversions ρ = inversions (redSwap b) + inversions (redSwap b * redSwap a))
    (hρ : inversions ρ = 3) :
    mulRange Q ν ea lam hla = ⊤ ∧ mulRange Q ν eb lam hlb = ⊤ := by
  have h : lam = lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹ := by simp
  have hπ : ρ = ρ * 1 := (mul_one ρ).symm
  have h1 := inversions_redSwap a
  have h2 := inversions_redSwap b
  have key : ∀ {σ τ : Equiv.Perm (Fin l)} (e : τ * σ = ρ)
      (hl : inversions ρ = inversions σ + inversions τ), inversions σ < N → inversions τ < N →
      mulRange Q ν ea lam hla ⊓ mulRange Q ν eb lam hlb ≤ mulRange Q ν e lam hl →
      mulRange Q ν e lam hl ≤ mulRange Q ν ea lam hla ⊓ mulRange Q ν eb lam hlb := by
    intro σ τ e hl hs ht hle x hx
    obtain ⟨w, hw, hwx⟩ := exists_mem_inf_mulRange hQ hν hab ea eb hla hlb hρ h hπ
      (braidingStrip hQ lam hν 1 ρ h hπ x)
    exact (bijOn_mulRange hb e hl hs ht h hπ).injOn (hle hw) hx hwx ▸ hw
  have hA := key ea hla (by omega) (by omega) inf_le_left
  have hB := key eb hlb (by omega) (by omega) inf_le_right
  have hb' : (b : ℕ) = a + 1 := (congrArg Fin.val hab).symm
  have htop : mulRange Q ν ea lam hla ⊓ mulRange Q ν eb lam hlb = ⊤ := by
    refine eq_top_of_forall_descent Q (by omega) fun m e hl => ?_
    have hm := descent_of_inversions hl
    have hcases : m = a ∨ m = b := by
      rw [← ea, mul_assoc, crossingPerm_mul_mul_left hb', Equiv.swap_apply_def,
        Equiv.swap_apply_def] at hm
      simp only [Fin.ext_iff, Fin.lt_def, KLRAlgebra.lo_val, KLRAlgebra.hi_val] at hm ⊢
      split_ifs at hm <;> simp only [KLRAlgebra.lo_val, KLRAlgebra.hi_val] at hm <;> omega
    rcases hcases with rfl | rfl
    · refine le_trans (le_of_eq (mulRange_congr ?_ e ea lam hl hla)) hA
      rw [← ea, mul_redSwap_mul_redSwap]
    · refine le_trans (le_of_eq (mulRange_congr ?_ e eb lam hl hlb)) hB
      rw [← eb, mul_redSwap_mul_redSwap]
  exact ⟨top_unique (htop.ge.trans inf_le_left), top_unique (htop.ge.trans inf_le_right)⟩

variable {π₀ : Equiv.Perm (Fin l)} (hN : inversions π₀ = N) {m m' : Fin (l - 1)}
  (hlm : inversions π₀ = inversions (redSwap m) + inversions (π₀ * redSwap m))
  (hlm' : inversions π₀ = inversions (redSwap m') + inversions (π₀ * redSwap m'))

include hN

/-- Two neighbouring first crossings: they begin a triangle. -/
theorem mulRange_le_of_adjacent (hadj : (m' : ℕ) = m + 1 ∨ (m : ℕ) = m' + 1) :
    mulRange Q ν (mul_redSwap_mul_redSwap π₀ m') lam hlm' ≤
      mulRange Q ν (mul_redSwap_mul_redSwap π₀ m) lam hlm :=
  FurtherTheory.Webster.mulRange_le_of_adjacent hb.productsSpan hN hlm hlm' hadj fun h3 ht => by
    have e1 := inversions_redSwap m
    have e2 := inversions_redSwap m'
    have hbr : redSwap m' * redSwap m * redSwap m' = redSwap m * redSwap m' * redSwap m := by
      rw [mul_assoc, mul_assoc]
      rcases hadj with hm | hm
      · exact (crossingPerm_braid hm).symm
      · exact crossingPerm_braid hm
    have p1 : inversions (redSwap m * redSwap m') =
        inversions (redSwap m') + inversions (redSwap m) :=
      inversions_crossingPerm_mul_adjacent hadj.symm
    have p2 : inversions (redSwap m' * redSwap m) =
        inversions (redSwap m) + inversions (redSwap m') :=
      inversions_crossingPerm_mul_adjacent hadj
    rcases hadj with hm | hm
    · exact (mulRange_eq_top_of_triangle hb h3 (Fin.ext hm.symm) rfl hbr
        (by omega) (by omega) (by omega)).1
    · exact (mulRange_eq_top_of_triangle hb h3 (Fin.ext hm.symm) hbr rfl
        (by omega) (by omega) (by omega)).2

/-- The step of the induction. -/
theorem bijective_of_stripsBelow (h2 : 2 ≤ N) :
    Function.Bijective (braidingStrip hQ lam hν 1 π₀ h (mul_one π₀).symm) := by
  obtain ⟨m₀, hm₀⟩ := exists_descent_of_inversions (π := π₀) (by omega)
  have hl₀ := inversions_of_descent hm₀
  have e1 := inversions_redSwap m₀
  have htop : mulRange Q ν (mul_redSwap_mul_redSwap π₀ m₀) lam hl₀ = ⊤ := by
    refine eq_top_of_forall_descent Q (by omega) fun m e hl => ?_
    rcases (by omega : m = m₀ ∨ ((m₀ : ℕ) + 2 ≤ m ∨ (m : ℕ) + 2 ≤ m₀) ∨
      ((m : ℕ) = m₀ + 1 ∨ (m₀ : ℕ) = m + 1)) with rfl | hfar | hadj
    · exact le_rfl
    · exact mulRange_le_of_far hb.productsSpan hN hl₀ hl hfar
    · exact mulRange_le_of_adjacent hb hN hl₀ hl hadj
  have hB := bijOn_mulRange hb (mul_redSwap_mul_redSwap π₀ m₀) hl₀ (by omega) (by omega) h
    (mul_one π₀).symm
  rw [htop, Submodule.top_coe] at hB
  exact Set.bijOn_univ.1 hB

omit hb hN

variable (hQ hν)

/-- The map to the strip is bijective below any number of inversions. -/
theorem stripsBelow : ∀ N, StripsBelow l hQ hν N
  | 0 => fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  | N + 1 => fun lam ρ h hρ => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hρ with hlt | hN
    · exact stripsBelow N lam ρ h hlt
    rcases Nat.lt_or_ge N 2 with hsmall | h2
    swap
    · exact bijective_of_stripsBelow (stripsBelow N) h hN h2
    by_cases h0 : inversions ρ = 0
    · obtain rfl := eq_one_of_inversions h0
      exact braidingStrip_bijective_one hQ lam hν h
    · obtain ⟨m, hm⟩ := exists_descent_of_inversions h0
      have hl := inversions_of_descent hm
      rw [inversions_redSwap] at hl
      obtain rfl : ρ = redSwap m := by
        rw [← mul_redSwap_mul_redSwap ρ m, eq_one_of_inversions (π := ρ * redSwap m) (by omega),
          one_mul]
      exact braidingStrip_bijective_crossing hQ lam hν m h

end Induction

/-- **`B_σ` is the strip between the orders `π` and `σ * π`.** -/
theorem braidingStrip_bijective [Fintype I] (hQ : IsParameterPolynomials C Q)
    (lam : Fin l → I → ℕ) {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)
    {lam' : Fin l → I → ℕ} (π σ : Equiv.Perm (Fin l)) (h : lam' = lam ∘ ⇑π⁻¹)
    {π' : Equiv.Perm (Fin l)} (hπ : π' = σ * π) :
    Function.Bijective (braidingStrip hQ lam hν π σ h hπ) :=
  (stripsBelow hQ hν (inversions σ + 1)).bijective lam h hπ (Nat.lt_succ_self _)

end FloerLinks.Webster.RedStrip

end
