/-
The spread of the first elementary ideal along a fibred class.
-/
import Canon.Lemmas.Alexander.McMullen.FibredMatrix
import Canon.Lemmas.Alexander.McMullen.Inequality
import Canon.Lemmas.RingTheory.FittingMatrix
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The spread along a fibred class

Let `pr` map a group `G` onto a free abelian group `H` of rank at least two and let the kernel of
the class `φ ∘ pr`, `φ` onto `ℤ`, be given by generators `α` and one relator `R` with exponent
sums zero.  Then every greatest common divisor of the first elementary ideal of the universal
target of crossed homomorphisms over `pr` has two exponents `h`, `h'` with
`|α| - 2 ≤ φ h - φ h'`, and with `|α| - 1 ≤ φ h - φ h'` if `R` is trivial.

## Main results

* `Alexander.McMullen.exists_breadth_specialize_le_sub`
* `Alexander.McMullen.mapDomainRingHom_multiRow_eq_zero`
* `Alexander.McMullen.exists_card_le_sub`
-/

open LaurentPolynomial

namespace Alexander.McMullen

/-- The breadth of a specialisation is at most the difference of the values at two exponents. -/
theorem exists_breadth_specialize_le_sub {H : Type*} [AddCommGroup H] (φ : H →+ ℤ)
    (f : AddMonoidAlgebra ℤ H) (h0 : specialize φ f ≠ 0) :
    ∃ h ∈ f.coeff.support, ∃ h' ∈ f.coeff.support, ∀ d : ℕ,
      (d : WithBot ℕ) ≤ breadth (specialize φ f) → (d : ℤ) ≤ φ h - φ h' := by
  classical
  obtain ⟨r, s, hrs, hr, hs, -, hb⟩ := exists_extremes_breadth h0
  have hex : ∀ n, (specialize φ f).coeff n ≠ 0 → ∃ h ∈ f.coeff.support, φ h = n := fun n hn => by
    rw [specialize, RingHom.comp_apply, AddMonoidAlgebra.coeff_mapRingHom,
      AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain] at hn
    have hmem : n ∈ (Finsupp.mapDomain φ f.coeff).support :=
      Finsupp.mem_support_iff.2 fun h1 => hn (by rw [h1]; simp)
    obtain ⟨h, hh, he⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hmem)
    exact ⟨h, hh, he⟩
  obtain ⟨h, hh, rfl⟩ := hex s hs
  obtain ⟨h', hh', rfl⟩ := hex r hr
  refine ⟨h, hh, h', hh', fun d hd => ?_⟩
  rw [hb] at hd
  have hd' : d ≤ (φ h - φ h').toNat := WithBot.coe_le_coe.1 hd
  omega

/-- The free differential of a word in the commutator subgroup has coefficient sums zero. -/
theorem mapDomainRingHom_multiRow_eq_zero {α K : Type*} [AddCommGroup K] [DecidableEq α]
    (χ : FreeGroup α →* Multiplicative K) {R : FreeGroup α} (hR : R ∈ commutator (FreeGroup α))
    (b : α) : AddMonoidAlgebra.mapDomainRingHom ℤ (0 : K →+ Unit) (multiRow χ R b) = 0 := by
  set ε := AddMonoidAlgebra.mapDomainRingHom ℤ (0 : K →+ Unit) with hε
  have hone : ∀ k : K, ε (AddMonoidAlgebra.single k 1) = 1 := fun k => by
    rw [hε, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
    rfl
  let d : FreeGroup α →* Multiplicative (AddMonoidAlgebra ℤ Unit) :=
    MonoidHom.mk' (fun w => Multiplicative.ofAdd (ε (multiRow χ w b))) fun u v => by
      rw [multiRow_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, hone, one_mul,
        ofAdd_add]
  exact Multiplicative.ofAdd.injective (Abelianization.commutator_subset_ker d hR)

section Spread

variable {H : Type} [AddCommGroup H] [Module.Free ℤ H] {G : Type} [Group G]
  {pr : G →* Multiplicative H} {A : Type*} [AddCommGroup A]
  [_root_.Module (AddMonoidAlgebra ℤ H) A] {c : G → A} {α : Type} [Fintype α] [DecidableEq α]

/-- **The spread along a fibred class.** -/
theorem exists_card_le_sub (hH : 2 ≤ Module.finrank ℤ H) (hpr : Function.Surjective pr)
    (hc : ∀ g h, c (g * h) = c g + AddMonoidAlgebra.single (pr g).toAdd (1 : ℤ) • c h)
    (hspan : Submodule.span (AddMonoidAlgebra ℤ H) (Set.range c) = ⊤)
    (huniv : ∀ (M : Type) [AddCommGroup M] [_root_.Module (AddMonoidAlgebra ℤ H) M] (f : G → M),
      (∀ g h, f (g * h) = f g + AddMonoidAlgebra.single (pr g).toAdd (1 : ℤ) • f h) →
      ∃ L : A →ₗ[AddMonoidAlgebra ℤ H] M, ∀ g, L (c g) = f g)
    {n ι : Type*} [Fintype n] (B : Matrix ι n (AddMonoidAlgebra ℤ H))
    (P : (n → AddMonoidAlgebra ℤ H) →ₗ[AddMonoidAlgebra ℤ H] A) (hP : Function.Surjective P)
    (hker : LinearMap.ker P = Submodule.span (AddMonoidAlgebra ℤ H) (Set.range B))
    {Δ : AddMonoidAlgebra ℤ H} (hΔ : B.elementaryIdeal 1 ≤ Ideal.span {Δ})
    (hgcd : ∀ d, B.elementaryIdeal 1 ≤ Ideal.span {d} → d ∣ Δ)
    {φ : H →+ ℤ} (hφ : Function.Surjective φ) (f : FreeGroup α →* G)
    (hrange : f.range = (composite φ pr).ker) {R : FreeGroup α}
    (hkerf : f.ker = Subgroup.normalClosure {R}) (hR : R ∈ commutator (FreeGroup α)) :
    ∃ h ∈ Δ.coeff.support, ∃ h' ∈ Δ.coeff.support,
      (Fintype.card α : ℤ) ≤ φ h - φ h' + 2 ∧
        (R = 1 → (Fintype.card α : ℤ) ≤ φ h - φ h' + 1) := by
  classical
  have : UniqueSums H :=
    (Module.Free.chooseBasis ℤ H).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
  have : IsDomain (AddMonoidAlgebra ℤ H) := NoZeroDivisors.to_isDomain _
  obtain ⟨m, hm⟩ := composite_surjective hφ hpr (Multiplicative.ofAdd 1)
  have hmem : ∀ w, φ (pr (f w)).toAdd = 0 := fun w =>
    congrArg Multiplicative.toAdd (MonoidHom.mem_ker.1 (hrange.le ⟨w, rfl⟩))
  let χ : FreeGroup α →* Multiplicative φ.ker :=
    MonoidHom.mk' (fun w => Multiplicative.ofAdd ⟨(pr (f w)).toAdd, hmem w⟩) fun u v =>
      Multiplicative.toAdd.injective (Subtype.ext (by simp))
  have hχ : ∀ w, ((χ w).toAdd : H) = (pr (f w)).toAdd := fun _ => rfl
  have hconj : ∀ (g : G) (a : α), ∃ w, f w = g * f (FreeGroup.of a) * g⁻¹ := fun g a =>
    hrange.ge ((MonoidHom.normal_ker (composite φ pr)).conj_mem _
      (hrange.le ⟨FreeGroup.of a, rfl⟩) g)
  choose θ hθ using hconj m
  choose θ' hθ' using hconj m⁻¹
  have hχeq : ∀ (g : G) (a : α) (w : FreeGroup α), f w = g * f (FreeGroup.of a) * g⁻¹ →
      χ w = χ (FreeGroup.of a) := fun g a w hw => Multiplicative.toAdd.injective (Subtype.ext (by
    rw [hχ, hχ, hw, map_mul pr, map_mul pr, map_inv pr, mul_inv_cancel_comm]))
  have hlift : ∀ (g : G) (s : α → FreeGroup α), (∀ a, f (s a) = g * f (FreeGroup.of a) * g⁻¹) →
      ∀ w, f (FreeGroup.lift s w) = g * f w * g⁻¹ := fun g s hs w =>
    DFunLike.congr_fun (FreeGroup.ext_hom (f.comp (FreeGroup.lift s))
      ((MulAut.conj g).toMonoidHom.comp f) fun a => by simp [hs]) w
  have hfR : f R = 1 := MonoidHom.mem_ker.1 (hkerf ▸ Subgroup.subset_normalClosure rfl)
  have hne : ∃ a, χ (FreeGroup.of a) ≠ 1 := by
    by_contra hall
    push Not at hall
    have hχ1 : χ = 1 := FreeGroup.ext_hom _ _ fun a => by simp [hall]
    have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun k hk => by
      obtain ⟨g, hg⟩ := hpr (Multiplicative.ofAdd k)
      obtain ⟨w, rfl⟩ := hrange.ge (show g ∈ (composite φ pr).ker from
        Multiplicative.toAdd.injective (by simp [composite, hg, hk]))
      have h1 := congrArg (fun x : Multiplicative φ.ker => (x.toAdd : H)) (DFunLike.congr_fun hχ1 w)
      rw [hχ, hg] at h1
      exact h1
    have h1 := LinearMap.finrank_le_finrank_of_injective (f := φ.toIntLinearMap) hinj
    rw [Module.finrank_self] at h1
    omega
  obtain ⟨p, hp, hpker⟩ :=
    exists_fibred_presentation φ hc hspan huniv (ψ := composite φ pr) hm f hrange hkerf χ hχ θ hθ
  obtain ⟨⟨x, hx, hx0⟩, δ, d, hδ, hd, hcard, hcard1⟩ :=
    exists_fibred_divisor φ (congrArg Multiplicative.toAdd hm) χ θ θ' R hne
      (fun a => hχeq _ _ _ (hθ a)) (fun a => hχeq _ _ _ (hθ' a))
      (Multiplicative.toAdd.injective (Subtype.ext (by rw [hχ, hfR, map_one]; rfl)))
      (by rw [← hkerf, MonoidHom.mem_ker, hlift m θ hθ, hfR, mul_one, mul_inv_cancel])
      (fun a => by
        rw [← hkerf, MonoidHom.mem_ker, map_mul, map_inv, hlift m⁻¹ θ' hθ', hθ]
        group)
      (mapDomainRingHom_multiRow_eq_zero χ hR)
  have hE := Matrix.elementaryIdeal_eq_of_surjective _ B p P hp hP hpker hker 1
  rw [hE] at hx hδ
  obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton.1 (hΔ hx)
  obtain ⟨e', he'⟩ := hgcd δ hδ
  have hΔ0 : specialize φ Δ ≠ 0 := fun h => hx0 (by rw [map_mul, h, zero_mul])
  have hbr : (d : WithBot ℕ) ≤ breadth (specialize φ Δ) := by
    rw [← hd]
    exact breadth_le_of_dvd hΔ0 ⟨specialize φ e', by rw [← map_mul, ← he']⟩
  obtain ⟨h, hh, h', hh', hle⟩ := exists_breadth_specialize_le_sub φ Δ hΔ0
  have hdle := hle d hbr
  refine ⟨h, hh, h', hh', by omega, fun hR1 => ?_⟩
  have := hcard1 hR1
  omega

end Spread

end Alexander.McMullen
