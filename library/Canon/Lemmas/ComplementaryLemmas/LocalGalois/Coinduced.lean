import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Irreducible

/-!
# Coinduced representations of a subgroup of finite index

A function in the representation coinduced from a subgroup `N` of `G` is given by its values on
representatives of the cosets `N g`, so the coinduced representation has dimension
`[G : N] dim A` (`finrank_coindV`). If `N` is normal and acts on a line through a character whose
conjugates under `G / N` are pairwise different, the coinduced representation is irreducible
(`isIrreducible_coind`).
-/

open Module Representation QuotientGroup

noncomputable section

namespace ComplementaryLemmas.LocalGalois

section Cosets

variable {G : Type*} [Group G] (N : Subgroup G)

/-- The element `n` of `N` with `g = n s`, `s` the chosen representative of `N g`. -/
def cosetFactor (g : G) : N :=
  ⟨g * (Quotient.mk (rightRel N) g).out⁻¹,
    rightRel_apply.1 (Quotient.exact (Quotient.out_eq (Quotient.mk (rightRel N) g)))⟩

variable {N}

/-- `g = n s`. -/
theorem cosetFactor_mul_out (g : G) :
    (cosetFactor N g : G) * (Quotient.mk (rightRel N) g).out = g := inv_mul_cancel_right _ _

/-- `N (h g) = N g` for `h ∈ N`. -/
theorem mk_mul_eq (h : N) (g : G) :
    Quotient.mk (rightRel N) ((h : G) * g) = Quotient.mk (rightRel N) g :=
  Quotient.sound (rightRel_apply.2 (by simp))

/-- The factor of `h g` is `h` times that of `g`, for `h ∈ N`. -/
theorem cosetFactor_mul (h : N) (g : G) : cosetFactor N ((h : G) * g) = h * cosetFactor N g :=
  Subtype.ext (by
    show (h : G) * g * (Quotient.mk (rightRel N) ((h : G) * g)).out⁻¹ =
      h * (g * (Quotient.mk (rightRel N) g).out⁻¹)
    rw [mk_mul_eq, mul_assoc])

/-- The factor of a representative is `1`. -/
theorem cosetFactor_out (q : Quotient (rightRel N)) : cosetFactor N q.out = 1 :=
  Subtype.ext (by
    show q.out * (Quotient.mk (rightRel N) q.out).out⁻¹ = 1
    rw [Quotient.out_eq, mul_inv_cancel])

/-- The number of cosets `N g` is the index of `N`. -/
theorem card_rightRel (N : Subgroup G) : Nat.card (Quotient (rightRel N)) = N.index :=
  Nat.card_congr (quotientRightRelEquivQuotientLeftRel N)

/-- A subgroup of finite index has finitely many cosets `N g`. -/
theorem finite_rightRel (N : Subgroup G) [N.FiniteIndex] : Finite (Quotient (rightRel N)) :=
  Nat.finite_of_card_ne_zero (by rw [card_rightRel]; exact Subgroup.FiniteIndex.index_ne_zero)

end Cosets

variable {E G A : Type*} [Field E] [Group G] [AddCommGroup A] [Module E A] {N : Subgroup G}
  (ρ : Representation E N A)

/-- An element of the coinduced representation is given by its values on representatives of the
cosets `N g`. -/
def coindVEquiv : coindV N.subtype ρ ≃ₗ[E] (Quotient (rightRel N) → A) where
  toFun f q := f.1 q.out
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun F := ⟨fun g => ρ (cosetFactor N g) (F (Quotient.mk _ g)), fun h g => by
    show ρ (cosetFactor N ((h : G) * g)) (F (Quotient.mk _ ((h : G) * g))) = _
    rw [cosetFactor_mul, map_mul, mk_mul_eq]
    rfl⟩
  left_inv f := Subtype.ext (funext fun g => by
    have h := f.2 (cosetFactor N g) (Quotient.mk (rightRel N) g).out
    rw [Subgroup.subtype_apply, cosetFactor_mul_out] at h
    exact h.symm)
  right_inv F := funext fun q => by
    show ρ (cosetFactor N q.out) (F (Quotient.mk _ q.out)) = F q
    rw [cosetFactor_out, map_one, Quotient.out_eq]
    rfl

/-- The representation coinduced from a subgroup `N` of finite index has dimension
`[G : N] dim A`. -/
theorem finrank_coindV [N.FiniteIndex] [FiniteDimensional E A] :
    finrank E (coindV N.subtype ρ) = N.index * finrank E A := by
  have := finite_rightRel N
  have := Fintype.ofFinite (Quotient (rightRel N))
  rw [(coindVEquiv ρ).finrank_eq, finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, card_rightRel, smul_eq_mul]

/-- A function in the coinduced representation vanishes at `g` iff it vanishes at the representative
of `N g`. -/
theorem apply_out_eq_zero_iff (f : coindV N.subtype ρ) (g : G) :
    f.1 (Quotient.mk (rightRel N) g).out = 0 ↔ f.1 g = 0 := by
  have h := f.2 (cosetFactor N g) (Quotient.mk (rightRel N) g).out
  rw [Subgroup.subtype_apply, cosetFactor_mul_out] at h
  refine ⟨fun h0 => by rw [h, h0, map_zero], fun h0 => ?_⟩
  rw [h0] at h
  rw [← ρ.inv_self_apply (cosetFactor N g) (f.1 _), ← h, map_zero]

section Irreducible

variable {ρ} [hN : N.Normal] {χ : N → E} (hχ : ∀ n a, ρ n a = χ n • a)
include hχ

/-- An element `n` of the normal subgroup `N` multiplies the value at `g` by `χ(g n g⁻¹)`. -/
theorem coind_apply_of_mem (f : coindV N.subtype ρ) (n : N) (g : G) :
    (coind N.subtype ρ n f).1 g = χ ⟨g * n * g⁻¹, hN.conj_mem n n.2 g⟩ • f.1 g := by
  rw [← hχ]
  have h := f.2 ⟨g * n * g⁻¹, hN.conj_mem n n.2 g⟩ g
  rw [Subgroup.subtype_apply, inv_mul_cancel_right] at h
  exact h

/-- A nonzero subrepresentation contains a nonzero function that is supported on one coset, if the
conjugates of `χ` under `G / N` are pairwise different. -/
theorem exists_mem_support_subset [N.FiniteIndex]
    (h : ∀ x ∉ N, ∃ n : N, χ ⟨x * n * x⁻¹, hN.conj_mem n n.2 x⟩ ≠ χ n)
    (W : Subrepresentation (coind N.subtype ρ)) (m : ℕ) : ∀ f ∈ W.toSubmodule, f ≠ 0 →
      {q : Quotient (rightRel N) | f.1 q.out ≠ 0}.ncard = m →
      ∃ f' ∈ W.toSubmodule, ∃ x : G, f'.1 x ≠ 0 ∧ ∀ g, f'.1 g ≠ 0 → g * x⁻¹ ∈ N := by
  have := finite_rightRel N
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro f hf hf0 hm
    by_cases hS : ∃ x y : G, f.1 x ≠ 0 ∧ f.1 y ≠ 0 ∧ y * x⁻¹ ∉ N
    · obtain ⟨x, y, hx, hy, hxy⟩ := hS
      obtain ⟨n', hn'⟩ := h _ hxy
      have hmem : x⁻¹ * n' * x ∈ N := by
        simpa using hN.conj_mem n' n'.2 x⁻¹
      obtain ⟨f', hf', hf'g⟩ : ∃ f' ∈ W.toSubmodule, ∀ g, f'.1 g =
          (χ ⟨g * (x⁻¹ * n' * x) * g⁻¹, hN.conj_mem _ hmem g⟩ - χ n') • f.1 g :=
        ⟨coind N.subtype ρ (⟨x⁻¹ * n' * x, hmem⟩ : N) f - χ n' • f,
          W.toSubmodule.sub_mem (W.apply_mem_toSubmodule _ hf) (W.toSubmodule.smul_mem _ hf),
          fun g => by rw [sub_smul, ← coind_apply_of_mem hχ f ⟨x⁻¹ * n' * x, hmem⟩ g]; rfl⟩
      have hx' : f'.1 x = 0 := by
        have e : (⟨x * (x⁻¹ * n' * x) * x⁻¹, hN.conj_mem _ hmem x⟩ : N) = n' :=
          Subtype.ext (by group)
        rw [hf'g, e, sub_self, zero_smul]
      have hy' : f'.1 y ≠ 0 := by
        have e : (⟨y * (x⁻¹ * n' * x) * y⁻¹, hN.conj_mem _ hmem y⟩ : N) =
            ⟨y * x⁻¹ * n' * (y * x⁻¹)⁻¹, hN.conj_mem n' n'.2 _⟩ := Subtype.ext (by group)
        rw [hf'g, e]
        exact smul_ne_zero (sub_ne_zero.2 hn') hy
      refine ih _ ?_ f' hf' (fun h0 => hy' (by rw [h0]; rfl)) rfl
      rw [← hm]
      refine Set.ncard_lt_ncard ⟨fun q hq hq0 => hq (by rw [hf'g, hq0, smul_zero]), fun hle => ?_⟩
      exact hle (a := Quotient.mk _ x) (fun h0 => hx ((apply_out_eq_zero_iff ρ f x).1 h0))
        ((apply_out_eq_zero_iff ρ f' x).2 hx')
    · push Not at hS
      obtain ⟨x, hx⟩ : ∃ x, f.1 x ≠ 0 := by
        by_contra! h0
        exact hf0 (Subtype.ext (funext h0))
      exact ⟨f, hf, x, hx, fun g hg => hS x g hx hg⟩

/-- If a normal subgroup `N` of finite index acts on a line through a character whose conjugates
under `G / N` are pairwise different, the coinduced representation is irreducible. -/
theorem isIrreducible_coind [N.FiniteIndex] (hA : finrank E A = 1)
    (h : ∀ x ∉ N, ∃ n : N, χ ⟨x * n * x⁻¹, hN.conj_mem n n.2 x⟩ ≠ χ n) :
    (coind N.subtype ρ).IsIrreducible := by
  have := finite_rightRel N
  have := Fintype.ofFinite (Quotient (rightRel N))
  have : FiniteDimensional E A := .of_finrank_pos (by omega)
  have hpos : 0 < finrank E (coindV N.subtype ρ) := by
    rw [finrank_coindV, hA, mul_one]
    exact Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have : Nontrivial (coindV N.subtype ρ) := nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : coindV N.subtype ρ)
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h0 => hv ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · have h1 := congrArg Subrepresentation.toSubmodule h0
    exact (Submodule.eq_bot_iff _).1 h1.symm _ Submodule.mem_top
  · by_cases hW : ∀ f ∈ W.toSubmodule, f = 0
    · exact Or.inl (Subrepresentation.ext ((Submodule.eq_bot_iff _).2 hW))
    refine Or.inr (Subrepresentation.ext (eq_top_iff.2 fun F _ => ?_))
    push Not at hW
    obtain ⟨f₀, hf₀, hf₀0⟩ := hW
    obtain ⟨f, hf, x, hx, hfx⟩ := exists_mem_support_subset hχ h W _ f₀ hf₀ hf₀0 rfl
    choose c hc using fun q : Quotient (rightRel N) =>
      (finrank_eq_one_iff_of_nonzero' (f.1 x) hx).1 hA (F.1 q.out)
    have hF : F = ∑ q, c q • coind N.subtype ρ (q.out⁻¹ * x) f := by
      refine (coindVEquiv ρ).injective (funext fun q' => ?_)
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single q']
      · rw [map_smul]
        show F.1 q'.out = c q' • f.1 (q'.out * (q'.out⁻¹ * x))
        rw [mul_inv_cancel_left, hc]
      · intro q _ hq
        rw [map_smul]
        show c q • f.1 (q'.out * (q.out⁻¹ * x)) = 0
        by_contra h0
        have h1 := hfx _ (right_ne_zero_of_smul h0)
        refine hq ?_
        rw [← Quotient.out_eq q, ← Quotient.out_eq q']
        exact Quotient.sound (rightRel_apply.2 (by simpa [mul_assoc] using h1))
      · exact fun h0 => absurd (Finset.mem_univ _) h0
    rw [hF]
    exact sum_mem fun q _ => W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule _ hf)

end Irreducible

end ComplementaryLemmas.LocalGalois
