/-
The symmetry of the twisted Alexander polynomials of a 3-manifold bounded by tori.
-/
import Canon.Bridge.Proofs.TwistedAlexander.Symmetry
import Canon.Lemmas.Alexander.Homology
import Canon.Lemmas.LaurentPolynomial.AssociatedMonic
import Canon.Lemmas.TwistedAlexander.IndexFactor
import Canon.Lemmas.TwistedAlexander.PowerClass
import Canon.Lemmas.TwistedAlexander.RegularKernel
import Canon.Lemmas.TwistedAlexander.SurjectivePower

/-!
# The symmetry of twisted Alexander polynomials

By Shapiro's lemma the twisted module of a class and a surjection onto a finite group is the
module of the class on the finite cover, which is a positive multiple of a class onto the
integers; both steps keep symmetric orders, so the symmetry of the Alexander polynomial of the
finite covers gives that of the twisted polynomials.

## Main results

* `TwistedAlexanderB.associated_invert_of_isOrderB_regularRep`
* `TwistedAlexanderB.associated_invert_of_boundaryTori`: for the polynomials of the space.
* `TwistedAlexanderB.isMonic_invert_of_boundaryTori`: a monic one has a unit bottom coefficient.
-/

open LaurentPolynomial Module
open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

namespace TwistedAlexanderB

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

/-- **The symmetry in degree one**, for the homology of the group with coefficients in the group
ring of the finite group. -/
theorem associated_invert_of_isOrderB_regularRep (o : Manifold.Orientation (𝓡∂ 3) N) {k : ℕ}
    (τ : Manifold3.BoundaryTori N k) {x₀ : N} {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (hφ : φ ≠ 1) {G : Type} [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G)
    (hα : Function.Surjective α) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Module.IsOrderB ℤ[T;T⁻¹] (groupHomology (Rep.of (regularRep ℤ φ α)) 1) Δ)
    (h0 : Δ ≠ 0) : Associated (invert Δ) Δ := by
  have : α.ker.FiniteIndex := Subgroup.finiteIndex_ker α
  obtain ⟨d, ψ, hd, hψ, hd'⟩ := exists_surjective_pow_eq (comp_subtype_ne_one hφ α.ker)
  -- the module of the kernel
  let e := (homologyEquivRegular φ α
    (coefficientRep φ ((Representation.leftRegular ℤ G).comp α))
    (fun g p v => coefficientRep_apply_tmul φ _ g p v) 1).symm ≪≫ₗ
      groupModuleLeftRegularEquiv φ α hα 1
  have h1 := hΔ.map_linearEquiv e
  rw [hd'] at h1
  obtain ⟨F, hF⟩ := exists_semilinearMap_groupModule_pow ψ
    (Representation.trivial ℤ ↥α.ker ℤ) hd 1
  refine h1.associated_invert_of_bijective_residueSum hd hF (fun d₀ hd₀ hd₀0 => ?_) h0
  have h2 := (Alexander.isOrder_H1_iff ψ hψ (A := Rep.of (weightRep (R := ℤ) ψ))
    (fun g a => rfl) (LinearEquiv.refl _ _) d₀).1
    (hd₀.map_linearEquiv (groupModuleTrivialEquiv ψ 1))
  -- the finite cover
  obtain ⟨N', _, _, _, p, y, hy, hcon, hcpt, ht2, hsc, hp, -, hfin, hloc, hrange, hinj⟩ :=
    Manifold3.exists_finite_cover_of_normal x₀ α.ker
  obtain ⟨k', τ', -⟩ := Manifold3.exists_boundaryTori
    (Manifold3.hasToroidalBoundary_of_isCoveringMap hp hfin τ.hasToroidalBoundary)
  obtain ⟨o'⟩ := Manifold.nonempty_orientation_of_isLocalDiffeomorph hloc o
  let ε : FundamentalGroup N' y ≃* α.ker :=
    (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)
  have h3 := (Alexander.isOrder_congr (ψ.comp ε.toMonoidHom) (hψ.comp ε.surjective) ψ hψ ε rfl
    (invert d₀)).2 h2
  have h4 := τ'.associated_invert_of_isOrder o' _ _ h3
    ((map_ne_zero_iff _ (AlgEquiv.injective _)).2 hd₀0)
  rw [LaurentPolynomial.involutive_invert d₀] at h4
  exact h4.symm

/-- **Twisted Alexander polynomials are symmetric.**  Let `N` be a compact connected oriented
3-manifold whose boundary is empty or a union of tori, `φ` a non-trivial class and `α` a
surjection onto a finite group.  A non-zero twisted Alexander polynomial of `(N, φ, α)` is
unchanged by `T ↦ T⁻¹` up to a unit. -/
theorem associated_invert_of_boundaryTori (o : Manifold.Orientation (𝓡∂ 3) N) {k : ℕ}
    (τ : Manifold3.BoundaryTori N k) {x₀ : N} {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (hφ : φ ≠ 1) {G : Type} [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G)
    (hα : Function.Surjective α) {Δ : ℤ[T;T⁻¹]}
    (hΔ : IsModuleOrder φ ((Representation.leftRegular ℤ G).comp α) 1 Δ)
    (h0 : Δ ≠ 0) : Associated (invert Δ) Δ :=
  associated_invert_of_isOrderB_regularRep o τ hφ α hα
    ((isModuleOrder_leftRegular_iff_isOrderB_regularRep φ α Δ).1 hΔ) h0

/-- A monic twisted Alexander polynomial has a unit bottom coefficient: with `T` inverted it is
monic again. -/
theorem isMonic_invert_of_boundaryTori (o : Manifold.Orientation (𝓡∂ 3) N) {k : ℕ}
    (τ : Manifold3.BoundaryTori N k) {x₀ : N} {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (hφ : φ ≠ 1) {G : Type} [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G)
    (hα : Function.Surjective α) {Δ : ℤ[T;T⁻¹]}
    (hΔ : IsModuleOrder φ ((Representation.leftRegular ℤ G).comp α) 1 Δ)
    (hmon : Δ.IsMonic) : (invert Δ).IsMonic := by
  have h0 : Δ ≠ 0 := by
    rintro rfl
    obtain ⟨n, -, hn⟩ := hmon
    exact hn.ne_zero rfl
  exact hmon.of_associated (associated_invert_of_boundaryTori o τ hφ α hα hΔ h0).symm

end TwistedAlexanderB
