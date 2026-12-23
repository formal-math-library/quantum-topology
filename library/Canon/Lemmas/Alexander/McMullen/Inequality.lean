/-
The algebra of the inequality between the Alexander norm and a seminorm.
-/
import Canon.Lemmas.Alexander.McMullen.Genericity

/-!
# The spread of a common divisor of the first elementary ideal

Let a module over `ℤ[H]`, `H` free abelian of rank at least two, receive a universal crossed
homomorphism of `G` over `pr`, and let `Δ` be a common divisor of its first elementary ideal,
zero when the ideal is.  If for every primitive class `φ` the rational rank of the kernel of
`φ ∘ pr`, when finite, is at most `q φ` plus a constant for a seminorm `q`, then
`v h - v h' ≤ q v` for all real classes `v` and all exponents `h`, `h'` of `Δ`.

* `Alexander.McMullen.composite φ pr`: the class `φ ∘ pr` of `G`.
* `Alexander.McMullen.sub_le_seminorm_of_finrank_le`: the inequality.
-/

open LaurentPolynomial

universe u

namespace Alexander.McMullen

variable {H : Type*} [AddCommGroup H] {G : Type u} [Group G]

/-- The class `φ ∘ pr` of `G`. -/
def composite (φ : H →+ ℤ) (pr : G →* Multiplicative H) : G →* Multiplicative ℤ :=
  (AddMonoidHom.toMultiplicative φ).comp pr

/-- The composite of two surjections is onto. -/
theorem composite_surjective {φ : H →+ ℤ} (hφ : Function.Surjective φ)
    {pr : G →* Multiplicative H} (hpr : Function.Surjective pr) :
    Function.Surjective (composite φ pr) := fun a => by
  obtain ⟨h, hh⟩ := hφ a.toAdd
  obtain ⟨g, hg⟩ := hpr (Multiplicative.ofAdd h)
  exact ⟨g, Multiplicative.toAdd.injective (by simp [composite, hg, hh])⟩

/-- **The inequality.**  A seminorm that bounds, up to a constant, the rational ranks of the
kernels of the primitive classes bounds the spread of every common divisor of the first
elementary ideal that vanishes with the ideal. -/
theorem sub_le_seminorm_of_finrank_le [Module.Free ℤ H] [Module.Finite ℤ H]
    (hH : 2 ≤ Module.finrank ℤ H) {pr : G →* Multiplicative H} (hpr : Function.Surjective pr)
    {A : Type*} [AddCommGroup A] [_root_.Module (AddMonoidAlgebra ℤ H) A] {c : G → A}
    (hc : ∀ g h, c (g * h) = c g + AddMonoidAlgebra.single (pr g).toAdd (1 : ℤ) • c h)
    (hspan : Submodule.span (AddMonoidAlgebra ℤ H) (Set.range c) = ⊤)
    (huniv : ∀ (M : Type u) [AddCommGroup M] [_root_.Module (AddMonoidAlgebra ℤ H) M] (f : G → M),
      (∀ g h, f (g * h) = f g + AddMonoidAlgebra.single (pr g).toAdd (1 : ℤ) • f h) →
      ∃ L : A →ₗ[AddMonoidAlgebra ℤ H] M, ∀ g, L (c g) = f g)
    {s : ℕ} {ι : Type*} (B : Matrix ι (Fin s) (AddMonoidAlgebra ℤ H))
    (p : (Fin s → AddMonoidAlgebra ℤ H) →ₗ[AddMonoidAlgebra ℤ H] A) (hp : Function.Surjective p)
    (hker : LinearMap.ker p = Submodule.span (AddMonoidAlgebra ℤ H) (Set.range B))
    {Δ : AddMonoidAlgebra ℤ H} (hΔ : B.elementaryIdeal 1 ≤ Ideal.span {Δ})
    (hne : Δ ≠ 0 → B.elementaryIdeal 1 ≠ ⊥) (q : Seminorm ℝ (H →+ ℝ)) (C : ℝ)
    (hrank : ∀ (φ : H →+ ℤ) (hφ : Function.Surjective φ),
      FiniteDimensional ℚ (Alexander.Module _ (composite_surjective hφ hpr) →+ ℚ) →
      (Module.finrank ℚ (Alexander.Module _ (composite_surjective hφ hpr) →+ ℚ) : ℝ) ≤
        q ((Int.castAddHom ℝ).comp φ) + C)
    (v : H →+ ℝ) {h h' : H} (hh : h ∈ Δ.coeff.support) (hh' : h' ∈ Δ.coeff.support) :
    v h - v h' ≤ q v := by
  classical
  refine sub_le_seminorm q (fun φ => ?_) v
  have hΔ0 : Δ ≠ 0 := fun h0 => by simp [h0] at hh
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hne hΔ0)
  refine sub_le_of_forall_primitive hH Δ (fun φ => q ((Int.castAddHom ℝ).comp φ))
    (fun a b => ?_) (fun k a => ?_) C
    (((x.coeff.support ×ˢ x.coeff.support).image fun y => y.1 - y.2).erase 0)
    (Finset.notMem_erase _ _) (fun φ hφ hgen => ?_) φ hh hh'
  · rw [AddMonoidHom.comp_add]
    exact map_add_le_add q _ _
  · rw [show (Int.castAddHom ℝ).comp (k • a) = (k : ℝ) • (Int.castAddHom ℝ).comp a by
        ext w
        change ((k • a w : ℤ) : ℝ) = (k : ℝ) * (a w : ℝ)
        simp,
      map_smul_eq_mul, Real.norm_natCast]
  · have hinj : Set.InjOn φ x.coeff.support := fun a ha b hb hab => by
      by_contra hne'
      refine hgen (a - b) (Finset.mem_erase.2 ⟨sub_ne_zero.2 hne',
        Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩⟩) ?_
      rw [map_sub, hab, sub_self]
    have hxφ : specialize φ x ≠ 0 := fun h0 => by
      obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.2 (fun h1 : x.coeff = 0 =>
        hx0 (AddMonoidAlgebra.coeff_injective (by simpa using h1)))
      have h1 := sub_le_breadth_specialize φ x hinj ha ha
      rw [h0] at h1
      simp [LaurentPolynomial.breadth] at h1
    obtain ⟨hfin, hb⟩ := finiteDimensional_and_breadth_le (composite φ pr)
      (composite_surjective hφ hpr) (fun g => rfl) hc hspan huniv B p hp hker hx hxφ
    exact ⟨_, hb Δ hΔ, hrank φ hφ hfin⟩

end Alexander.McMullen
