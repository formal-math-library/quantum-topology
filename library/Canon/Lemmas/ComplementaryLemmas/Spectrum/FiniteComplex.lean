import Canon.AlgebraicTopology.EllipticCohomology.TMF.AdamsSpectralSequence.FiniteComplex
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Homotopy groups of finite spectra

If the stable homotopy groups of spheres are finitely generated, then so are those of all finite
complexes. In the localisation of such a complex at a prime `p`, a homotopy class that is divisible
by all powers of `p` is zero.
-/

open CategoryTheory Limits MonoidalCategory Pretriangulated

namespace ComplementaryLemmas.FiniteComplex

variable {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]

section cells

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- If the stable homotopy groups `[Sᵏ, Sⁿ]` of spheres are finitely generated, then so are the
homotopy groups of all finite complexes. -/
theorem isNoetherian_of_hasCells (hS : ∀ k n : ℤ, IsNoetherian ℤ ((𝟙_ C)⟦k⟧ ⟶ (𝟙_ C)⟦n⟧)) (k : ℤ) :
    ∀ (l : List ℤ) {X : C}, HasCells l X → IsNoetherian ℤ ((𝟙_ C)⟦k⟧ ⟶ X)
  | [], X, hX =>
    have : Subsingleton ((𝟙_ C)⟦k⟧ ⟶ X) := ⟨hX.eq_of_tgt⟩
    inferInstance
  | n :: l, X, ⟨Y, i, q, a, hl, h⟩ => by
    have := isNoetherian_of_hasCells hS k l hl
    have := hS k n
    refine isNoetherian_of_range_eq_ker
      (Preadditive.rightComp ((𝟙_ C)⟦k⟧) i).toIntLinearMap
      (Preadditive.rightComp ((𝟙_ C)⟦k⟧) q).toIntLinearMap (SetLike.ext fun f => ?_)
    constructor
    · rintro ⟨g, rfl⟩
      show (g ≫ i) ≫ q = 0
      rw [Category.assoc]
      exact (congrArg (g ≫ ·) (comp_distTriang_mor_zero₁₂ _ h)).trans comp_zero
    · intro hf
      obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ h f hf
      exact ⟨g, hg.symm⟩

end cells

variable {p : ℕ}

/-- Let `p` be a prime and `N` an abelian group on which the integers prime to `p` act
injectively, finitely generated up to such integers. An element divisible by all powers of `p` is
zero. -/
theorem eq_zero_of_forall_dvd {N : Type*} [AddCommGroup N]
    (hN : ∀ q : ℕ, q.Coprime p → Function.Injective fun x : N => q • x)
    (hs : ∃ s : Finset N, ∀ x, ∃ q : ℕ, q.Coprime p ∧ q • x ∈ AddSubgroup.closure (s : Set N))
    (x : N) (hx : ∀ m : ℕ, ∃ y, p ^ m • y = x) : x = 0 := by
  obtain ⟨s, hs⟩ := hs
  simp only [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup] at hs
  obtain ⟨q, hq, hg⟩ := hs x
  have hI : (⟨q • x, hg⟩ : Submodule.span ℤ (s : Set N)) ∈
      (⨅ m : ℕ, Ideal.span {(p : ℤ)} ^ m • ⊤ : Submodule ℤ (Submodule.span ℤ (s : Set N))) := by
    refine (Submodule.mem_iInf _).2 fun m => ?_
    obtain ⟨y, rfl⟩ := hx m
    obtain ⟨r, hr, hy⟩ := hs y
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 (hr.pow_right m)
    have h : (⟨q • p ^ m • y, hg⟩ : Submodule.span ℤ (s : Set N)) =
        ((p : ℤ) ^ m) • (b • ⟨q • p ^ m • y, hg⟩ + (a * q) • ⟨r • y, hy⟩) := by
      ext
      simp only [Submodule.coe_smul, Submodule.coe_add, ← natCast_zsmul, smul_smul, ← add_smul]
      congr 1
      push_cast at hab ⊢
      linear_combination -(q * p ^ m : ℤ) * hab
    rw [h]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m) trivial
  obtain ⟨⟨r, hr⟩, h⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff _ _).1 hI
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hr
  have hn : (1 - p * c : ℤ).natAbs.Coprime p :=
    Int.isCoprime_iff_gcd_eq_one.1 (⟨1, c, by ring⟩ : IsCoprime (1 - p * c : ℤ) p)
  have h₀ : (1 - p * c : ℤ).natAbs • (q • x) = 0 := by
    have h₁ : (1 - p * c : ℤ) • (q • x) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact (congrArg Subtype.val h).symm
    rw [← natCast_zsmul]
    obtain h₂ | h₂ := Int.natAbs_eq (1 - p * c)
    · rw [← h₂, h₁]
    · rw [← neg_eq_zero, ← neg_smul, ← h₂, h₁]
  exact hN q hq ((hN _ hn (h₀.trans (smul_zero _).symm)).trans (smul_zero q).symm)

variable [Fact p.Prime] {F X : C} {f : F ⟶ X}

/-- The homotopy group `π_k X` of the localisation `X` of `F` at `p` is finitely generated
over `ℤ_(p)` if `π_k F` is finitely generated. -/
theorem exists_finset_of_isLocalizationAt (hf : IsLocalizationAt p f) {k : ℤ}
    (hF : IsNoetherian ℤ ((𝟙_ C)⟦k⟧ ⟶ F)) : ∃ s : Finset ((𝟙_ C)⟦k⟧ ⟶ X), ∀ y, ∃ q : ℕ,
      q.Coprime p ∧ q • y ∈ AddSubgroup.closure (s : Set ((𝟙_ C)⟦k⟧ ⟶ X)) := by
  classical
  have := hf k
  obtain ⟨s, hs⟩ := hF.noetherian ⊤
  refine ⟨s.image (· ≫ f), fun y => ?_⟩
  obtain ⟨⟨a, n⟩, hy⟩ := IsLocalizedModule.surj (Ideal.span {(p : ℤ)}).primeCompl
    (Preadditive.rightComp ((𝟙_ C)⟦k⟧) f).toIntLinearMap y
  have ha : (n : ℤ) • y ∈ AddSubgroup.closure (s.image (· ≫ f) : Set ((𝟙_ C)⟦k⟧ ⟶ X)) := by
    have h := Submodule.mem_map_of_mem
      (f := (Preadditive.rightComp ((𝟙_ C)⟦k⟧) f).toIntLinearMap) (hs ▸ Submodule.mem_top (x := a))
    rw [Submodule.map_span] at h
    rw [← Submodule.span_int_eq_addSubgroupClosure, Finset.coe_image]
    exact hy.symm ▸ h
  refine ⟨(n : ℤ).natAbs, (((Fact.out : p.Prime).coprime_iff_not_dvd).2 fun h =>
    n.2 (Ideal.mem_span_singleton.2 (Int.natCast_dvd.2 h))).symm, ?_⟩
  rw [← natCast_zsmul]
  obtain h | h := Int.natAbs_eq (n : ℤ)
  · exact h ▸ ha
  · rw [← neg_mem_iff, ← neg_smul, ← h]
    exact ha

/-- Let `X` be the localisation at `p` of a spectrum with finitely generated homotopy groups. A
homotopy class of `X` that is divisible by all powers of `p` is zero. -/
theorem eq_zero_of_isLocalizationAt (hf : IsLocalizationAt p f) {k : ℤ}
    (hF : IsNoetherian ℤ ((𝟙_ C)⟦k⟧ ⟶ F)) (x : (𝟙_ C)⟦k⟧ ⟶ X) (hx : ∀ m : ℕ, ∃ y, p ^ m • y = x) :
    x = 0 := by
  have := hf k
  refine eq_zero_of_forall_dvd (fun q hq a b hab => ?_) (exists_finset_of_isLocalizationAt hf hF)
    x hx
  have hp : (q : ℤ) ∈ (Ideal.span {(p : ℤ)}).primeCompl := fun h =>
    (Fact.out : p.Prime).one_lt.ne' (Nat.eq_one_of_dvd_coprimes hq
      (Int.natCast_dvd_natCast.1 (Ideal.mem_span_singleton.1 h)) dvd_rfl)
  exact IsLocalizedModule.smul_injective (Preadditive.rightComp ((𝟙_ C)⟦k⟧) f).toIntLinearMap
    ⟨q, hp⟩ ((natCast_zsmul a q).trans (hab.trans (natCast_zsmul b q).symm))

end ComplementaryLemmas.FiniteComplex
