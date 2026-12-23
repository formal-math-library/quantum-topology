/-
The Alexander module of a free product, and of the group of a split link, has order zero.
-/
import Canon.Lemmas.Alexander.CrossedHom
import Canon.Lemmas.Alexander.FoxCrowell
import Canon.Lemmas.Knot.KnotGroupPresentation
import Canon.Lemmas.Knot.SphereComplementGroup
import Canon.Lemmas.Knot.SplitFreeProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.SplitClosure
import Mathlib.GroupTheory.Coprod.Basic

/-!
# Split links have Alexander polynomial zero

Let a group `G` be the free product of two groups that both map onto the integers.  For every
homomorphism `φ` of `G` onto the integers the Alexander module of `(G, φ)` is not a torsion module:
a crossed homomorphism on the free product can be prescribed on the two factors, and there is one
that does not vanish on the kernel of `φ`.  So `0` is the only order of the module.  By the theorem
of Seifert and van Kampen this applies to the group of a split link, for which both factors are
groups of sublinks.

* `ComparisonTheorems.LinkPolynomial.eq_zero_of_isOrder_of_crossedHom`: a crossed homomorphism that does
  not vanish on the kernel of `φ`.
* `ComparisonTheorems.LinkPolynomial.eq_zero_of_isOrder_of_coprod`: free products.
* `ComparisonTheorems.LinkPolynomial.exists_mulEquiv_complement_of_isotopicB_toSphere`: the groups of a
  link of `ℝ³` and of a link of the 3-sphere that is isotopic to its image.
* `ComparisonTheorems.LinkPolynomial.eq_zero_of_isOrder_of_isSplitLink`: split links.
* `ComparisonTheorems.LinkPolynomial.isSplitLink_of_isClosure_one`: the closure of the trivial braid on
  two strands is a split link.
-/

open scoped Manifold
open LaurentPolynomial Metric

namespace ComparisonTheorems.LinkPolynomial

/-! ### Crossed homomorphisms and orders -/

section Crossed

variable {G : Type*} [Group G] (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)

/-- The Alexander module of a group with a crossed homomorphism to the Laurent polynomials that
does not vanish on the kernel of `φ` has no order other than `0`. -/
theorem eq_zero_of_isOrder_of_crossedHom (c : G → ℤ[T;T⁻¹])
    (hc : ∀ g h, c (g * h) = c g + (T (Multiplicative.toAdd (φ g)) : ℤ[T;T⁻¹]) • c h)
    {k : G} (hk : φ k = 1) (hck : c k ≠ 0) {d : ℤ[T;T⁻¹]}
    (hd : _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) d) : d = 0 := by
  have h1 : c 1 = 0 := by
    have h := hc 1 1
    rw [mul_one, map_one, toAdd_one, T_zero, one_smul] at h
    exact left_eq_add.mp h
  by_contra h0
  obtain ⟨a, ha, hann⟩ := hd.exists_ne_zero_forall_smul_eq_zero h0
  let f : φ.ker →* Multiplicative ℤ[T;T⁻¹] :=
    { toFun := fun x => Multiplicative.ofAdd (c x)
      map_one' := congrArg Multiplicative.ofAdd h1
      map_mul' := fun x y => by
        rw [← ofAdd_add]
        change Multiplicative.ofAdd (c (x * y)) = _
        rw [hc, MonoidHom.mem_ker.1 x.2, toAdd_one, T_zero, one_smul] }
  have hf : ∀ (g : G) (x : φ.ker),
      (f ⟨g * x * g⁻¹, (MonoidHom.normal_ker φ).conj_mem x x.2 g⟩).toAdd =
        (T (φ g).toAdd : ℤ[T;T⁻¹]) • (f x).toAdd := fun g x => by
    have h2 := hc (g * x * g⁻¹) g
    have h3 : φ (g * x * g⁻¹) = 1 := (MonoidHom.normal_ker φ).conj_mem x x.2 g
    rw [inv_mul_cancel_right, hc g x, h3, toAdd_one, T_zero, one_smul, add_comm] at h2
    exact (add_right_cancel h2).symm
  have h3 := congrArg (Alexander.Module.liftLinear φ hφ f hf)
    (hann (Alexander.Module.mk φ hφ ⟨k, hk⟩))
  rw [map_smul, map_zero, Alexander.Module.liftLinear_mk, smul_eq_mul, mul_eq_zero] at h3
  exact h3.elim ha hck

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

/-- Let `G` be the free product of `G₁` and `G₂`, and let `c₁` and `c₂` be crossed homomorphisms on
the two factors.  If they do not cancel at elements `x` of `G₁` and `y` of `G₂` whose product lies
in the kernel of `φ`, the Alexander module of `(G, φ)` has no order other than `0`. -/
theorem eq_zero_of_isOrder_of_crossedHom_coprod (E : G ≃* Monoid.Coprod G₁ G₂)
    {ψ₁ : G₁ →* Multiplicative ℤ} {ψ₂ : G₂ →* Multiplicative ℤ}
    (hψ₁ : ∀ g, ψ₁ g = φ (E.symm (Monoid.Coprod.inl g)))
    (hψ₂ : ∀ g, ψ₂ g = φ (E.symm (Monoid.Coprod.inr g)))
    (c₁ : G₁ → ℤ[T;T⁻¹]) (c₂ : G₂ → ℤ[T;T⁻¹])
    (h₁ : ∀ g h, c₁ (g * h) = c₁ g + (T (Multiplicative.toAdd (ψ₁ g)) : ℤ[T;T⁻¹]) • c₁ h)
    (h₂ : ∀ g h, c₂ (g * h) = c₂ g + (T (Multiplicative.toAdd (ψ₂ g)) : ℤ[T;T⁻¹]) • c₂ h)
    {x : G₁} {y : G₂} (hxy : ψ₁ x * ψ₂ y = 1)
    (hne : c₁ x + (T (Multiplicative.toAdd (ψ₁ x)) : ℤ[T;T⁻¹]) • c₂ y ≠ 0) {d : ℤ[T;T⁻¹]}
    (hd : _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) d) : d = 0 := by
  let F : Monoid.Coprod G₁ G₂ →* Multiplicative ℤ[T;T⁻¹] ⋊[Alexander.tAut ℤ[T;T⁻¹]]
      Multiplicative ℤ :=
    Monoid.Coprod.lift (Alexander.semiHom ψ₁ c₁ h₁) (Alexander.semiHom ψ₂ c₂ h₂)
  have hF : ∀ g, (F g).right = φ (E.symm g) := by
    have h : SemidirectProduct.rightHom.comp F = φ.comp E.symm.toMonoidHom :=
      Monoid.Coprod.hom_ext (MonoidHom.ext fun g => (hψ₁ g)) (MonoidHom.ext fun g => (hψ₂ g))
    exact fun g => DFunLike.congr_fun h g
  refine eq_zero_of_isOrder_of_crossedHom φ hφ (fun g => (F (E g)).left.toAdd) (fun g h => ?_)
    (k := E.symm (Monoid.Coprod.inl x * Monoid.Coprod.inr y)) ?_ ?_ hd
  · rw [map_mul, map_mul, SemidirectProduct.mul_left, hF, E.symm_apply_apply]
    rfl
  · rw [map_mul, map_mul, ← hψ₁, ← hψ₂, hxy]
  · rw [E.apply_symm_apply, map_mul, SemidirectProduct.mul_left]
    exact hne

/-- **Free products of groups that map onto the integers.**  Let `G` be the free product of two
groups that both have a homomorphism to the integers with the value `1`.  Then the Alexander module
of `(G, φ)` has no order other than `0`, for every homomorphism `φ` of `G` onto the integers. -/
theorem eq_zero_of_isOrder_of_coprod (E : G ≃* Monoid.Coprod G₁ G₂)
    (χ₁ : G₁ →* Multiplicative ℤ) {g₁ : G₁} (hg₁ : χ₁ g₁ = Multiplicative.ofAdd 1)
    (χ₂ : G₂ →* Multiplicative ℤ) {g₂ : G₂} (hg₂ : χ₂ g₂ = Multiplicative.ofAdd 1) {d : ℤ[T;T⁻¹]}
    (hd : _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) d) : d = 0 := by
  let ψ₁ : G₁ →* Multiplicative ℤ := (φ.comp E.symm.toMonoidHom).comp Monoid.Coprod.inl
  let ψ₂ : G₂ →* Multiplicative ℤ := (φ.comp E.symm.toMonoidHom).comp Monoid.Coprod.inr
  have key := @eq_zero_of_isOrder_of_crossedHom_coprod G _ φ hφ G₁ G₂ _ _ E ψ₁ ψ₂
    (fun _ => rfl) (fun _ => rfl)
  by_cases h1 : ∀ g, ψ₁ g = 1
  · -- `φ` is trivial on the first factor
    refine key (fun g => C (χ₁ g).toAdd) 0 (fun g h => ?_) (fun g h => by simp) (x := g₁) (y := 1)
      (by rw [h1, map_one, one_mul]) ?_ hd
    · rw [h1, toAdd_one, T_zero, one_smul, map_mul, toAdd_mul, map_add]
    · rw [Pi.zero_apply, smul_zero, add_zero, hg₁, toAdd_ofAdd, map_one]
      exact one_ne_zero
  by_cases h2 : ∀ g, ψ₂ g = 1
  · -- `φ` is trivial on the second factor
    refine key 0 (fun g => C (χ₂ g).toAdd) (fun g h => by simp) (fun g h => ?_) (x := 1) (y := g₂)
      (by rw [h2, map_one, one_mul]) ?_ hd
    · rw [h2, toAdd_one, T_zero, one_smul, map_mul, toAdd_mul, map_add]
    · rw [Pi.zero_apply, zero_add, map_one, toAdd_one, T_zero, one_smul, hg₂, toAdd_ofAdd, map_one]
      exact one_ne_zero
  · -- `φ` is trivial on neither factor
    push Not at h1 h2
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    have hx : (ψ₁ (a ^ (ψ₂ b).toAdd)).toAdd = (ψ₂ b).toAdd * (ψ₁ a).toAdd := by
      rw [map_zpow, Int.toAdd_zpow, mul_comm]
    refine key (fun g => Alexander.geom (ψ₁ g).toAdd) 0 (fun g h => ?_) (fun g h => by simp)
      (x := a ^ (ψ₂ b).toAdd) (y := b ^ (-(ψ₁ a).toAdd)) ?_ ?_ hd
    · rw [map_mul, toAdd_mul, Alexander.geom_add, smul_eq_mul]
    · apply Multiplicative.toAdd.injective
      rw [toAdd_mul, hx, map_zpow, Int.toAdd_zpow, toAdd_one]
      ring
    · rw [Pi.zero_apply, smul_zero, add_zero, hx]
      intro h0
      have h3 := Alexander.geom_mul ((ψ₂ b).toAdd * (ψ₁ a).toAdd)
      rw [h0, zero_mul, eq_comm, sub_eq_zero, ← T_zero] at h3
      rcases mul_eq_zero.1 (T_injective h3) with h4 | h4
      · exact hb (Multiplicative.toAdd.injective h4)
      · exact ha (Multiplicative.toAdd.injective h4)

end Crossed

/-! ### Split links -/

section Links

variable {μ : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ}
  {k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) μ}

/-- The group of a link of the 3-sphere that is isotopic to the image of a link `k` of `ℝ³` is
isomorphic to the group of `k`. -/
theorem exists_mulEquiv_complement_of_isotopicB_toSphere (hL : L.IsotopicB k.toSphere)
    (x : L.complement) :
    ∃ y : k.complement,
      Nonempty (FundamentalGroup L.complement x ≃* FundamentalGroup k.complement y) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hpc : IsPathConnected k.carrierᶜ := by
    obtain ⟨T⟩ := Knot.Tube.nonempty k
    have h := T.isPathConnected_complementOf Finset.univ
    rwa [k.complementOf_univ] at h
  obtain ⟨-, hW⟩ :=
    Knot.nonempty_mulEquiv_fundamentalGroup_compl_stereoInv k.isCompact_carrier hpc
  obtain ⟨Φ, hΦ⟩ := hL.exists_homeomorph_sphere
  have hΦ' : Knot.stereoInv '' k.carrier = Φ '' L.carrier := by
    rw [Knot.Link.image_carrier_eq_of_forall hΦ, Knot.Link.carrier_toSphere]
  obtain ⟨y, hy⟩ := hpc.nonempty
  obtain ⟨E₁⟩ := Knot.nonempty_mulEquiv_fundamentalGroup_compl_image Φ hΦ' x
  obtain ⟨E₂⟩ := hW ⟨y, hy⟩ (Knot.complHomeomorph Φ hΦ' x)
  exact ⟨⟨y, hy⟩, ⟨E₁.trans E₂⟩⟩

/-- **Split links have Alexander polynomial zero.**  Let the link `L` of the 3-sphere be isotopic to
the image of a split link of `ℝ³`, and `φ` a homomorphism of its group onto the integers.  Then the
Alexander module of `φ` has no order other than `0`. -/
theorem eq_zero_of_isOrder_of_isSplitLink (hL : L.IsotopicB k.toSphere) (hk : k.IsSplitLink)
    (x : L.complement) (φ : FundamentalGroup L.complement x →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) {d : ℤ[T;T⁻¹]}
    (hd : _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) d) : d = 0 := by
  obtain ⟨y, ⟨E⟩⟩ := exists_mulEquiv_complement_of_isotopicB_toSphere hL x
  obtain ⟨S, hS, hS', hiso⟩ := hk.exists_mulEquiv_coprod
  obtain ⟨T⟩ := Knot.Tube.nonempty k
  obtain ⟨a, ha⟩ := (T.isPathConnected_complementOf S).nonempty
  obtain ⟨b, hb⟩ := (T.isPathConnected_complementOf Sᶜ).nonempty
  obtain ⟨E'⟩ := hiso y ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨χ₁, g₁, hg₁⟩ := T.exists_monoidHom_complementOf_eq_ofAdd_one hS ⟨a, ha⟩
  obtain ⟨χ₂, g₂, hg₂⟩ := T.exists_monoidHom_complementOf_eq_ofAdd_one hS' ⟨b, hb⟩
  exact eq_zero_of_isOrder_of_coprod φ hφ (E.trans E') χ₁ hg₁ χ₂ hg₂ hd

end Links

/-- The closure of the trivial braid on two strands is a split link. -/
theorem isSplitLink_of_isClosure_one {μ : ℕ}
    {k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) μ}
    (h : Braid.IsClosure (1 : Braid.BraidGroup 2) k) : k.IsSplitLink :=
  FurtherProofs.InstantonKnot.isSplitLink_of_isClosure_inclSucc (n := 0) 1
    (by rwa [map_one])

end ComparisonTheorems.LinkPolynomial
