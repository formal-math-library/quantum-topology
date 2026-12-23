/-
The Alexander polynomial and the Alexander norm of a 3-manifold, from the homology of its maximal
free abelian cover.
-/
import Canon.Lemmas.Alexander.Multivariable
import Canon.Lemmas.Covering.InfiniteCyclic
import Canon.Lemmas.RingTheory.ModuleOrderTransport
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Manifold3.AlexanderNorm
import Mathlib.Analysis.Convex.Hull

/-!
# The Alexander polynomial, the maximal free abelian cover and the Alexander norm

Kitayama (*A survey of the Thurston norm*, Section 3.1) takes the first singular homology `H₁(M)`
of a 3-manifold `M`, its free quotient `H₁(M)_f`, the cover of `M` that belongs to the projection
`π₁(M) → H₁(M)_f`, and defines the Alexander polynomial as the order of the first homology of this
cover over `ℤ[H₁(M)_f]`, the group `H₁(M)_f` acting by deck transformations. Dunfield (*Alexander
and Thurston norms*, Section 1) describes the Alexander norm as the norm dual to the Newton polytope
of this polynomial. The definitions of `Manifold3` are made from the fundamental group and from
pairs of coefficients; they say the same.

* `Checks.AlexanderNorm.exists_addEquiv_homology`: `Manifold3.FreeFirstHomology` is first singular
  homology modulo torsion, the class of a loop being the same in both.
* `Checks.AlexanderNorm.exists_isAddQuotientCoveringMap`: the maximal free abelian cover exists.
* `Checks.AlexanderNorm.isAlexanderPolynomial_iff_isOrderB_homology`: the Alexander polynomials are
  the orders of its first homology.
* `Checks.AlexanderNorm.isLUB_alexanderNorm`, `Checks.AlexanderNorm.alexanderNorm_le_one_iff`: the
  Alexander norm of a class is its width on the Newton polytope, and the unit ball is the dual of
  the differences of points of this polytope.
-/

open AlgebraicTopology Manifold3 TensorProduct

namespace Checks.AlexanderNorm

/-- The first singular homology of a space, with integer coefficients. -/
noncomputable abbrev H₁ (X : Type) [TopologicalSpace X] : ModuleCat ℤ :=
  ((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)

/-- The class of a loop in first homology modulo torsion. -/
noncomputable def classOf {X : Type*} [TopologicalSpace X] {x₀ : X} (γ : FundamentalGroup X x₀) :
    FreeFirstHomology X x₀ :=
  freeClass (Additive.ofMul (Abelianization.of γ))

/-- The group `Manifold3.FreeFirstHomology X x₀` is the first singular homology of the space `X`
divided by its torsion subgroup, and the class of a loop in the one is its class in the other. -/
theorem exists_addEquiv_homology {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X) :
    ∃ e : FreeFirstHomology X x₀ ≃+ H₁ X ⧸ AddCommGroup.torsion (H₁ X),
      ∀ γ, e (classOf γ) = QuotientAddGroup.mk
        (Hurewicz.loopClass (LinearEquiv.refl ℤ ℤ) x₀ (Additive.ofMul γ)) := by
  let f : Additive (Abelianization (FundamentalGroup X x₀)) ≃+ H₁ X :=
    Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) x₀
  refine ⟨QuotientAddGroup.congr _ _ f ?_, fun γ => ?_⟩
  · ext y
    obtain ⟨x, rfl⟩ := f.surjective y
    refine (AddSubgroup.mem_map_equiv (f := f)).trans ?_
    rw [AddEquiv.symm_apply_apply]
    exact (Function.Injective.isOfFinAddOrder_iff (f := f.toAddMonoidHom) f.injective).symm
  · exact congrArg _ (Hurewicz.hurewiczAddEquiv_apply (B₀ := ModuleCat.of ℤ ℤ)
      (LinearEquiv.refl ℤ ℤ) x₀ γ)

/-- **The maximal free abelian cover exists.** A path-connected, locally path-connected and
semilocally simply connected space `X` is the quotient of a path-connected space `E` by a covering
space action of `H₁(X)` modulo torsion, such that the lift of every loop `γ` that starts at a point
`e` over `x₀` ends at the translate of `e` by the class of `γ`. -/
theorem exists_isAddQuotientCoveringMap {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X) (x₀ : X) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : AddAction (FreeFirstHomology X x₀) E) (p : E → X)
      (hp : IsAddQuotientCoveringMap p (FreeFirstHomology X x₀)) (e : p ⁻¹' {x₀}),
      PathConnectedSpace E ∧ ∀ γ : FundamentalGroup X x₀,
        (hp.isCoveringMap.monodromy (FundamentalGroup.toPath γ) e : E) = classOf γ +ᵥ (e : E) := by
  let β : FundamentalGroup X x₀ →* (Multiplicative (FreeFirstHomology X x₀))ᵐᵒᵖ :=
    MulOpposite.opMulEquiv.toMonoidHom.comp
      (AddMonoidHom.toMultiplicativeRight (freeClass.comp (MonoidHom.toAdditive Abelianization.of)))
  obtain ⟨E, _, act, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq β hX
  let : AddAction (FreeFirstHomology X x₀) E :=
    { vadd := fun h a => Multiplicative.ofAdd h • a
      zero_vadd := fun a => one_smul _ a
      add_vadd := fun h k a => mul_smul (Multiplicative.ofAdd h) (Multiplicative.ofAdd k) a }
  have hpa : IsAddQuotientCoveringMap p (FreeFirstHomology X x₀) :=
    { toIsQuotientMap := hp.toIsQuotientMap
      continuous_const_vadd := fun h => hp.continuous_const_smul (Multiplicative.ofAdd h)
      apply_eq_iff_mem_orbit := hp.apply_eq_iff_mem_orbit
      disjoint := hp.disjoint }
  refine ⟨E, inferInstance, inferInstance, p, hpa, e, ?_, fun γ => ?_⟩
  · refine hp.pathConnectedSpace_of_surjective e (he ▸ fun g => ?_)
    obtain ⟨γ, hγ⟩ := deckClass_surjective (X := X) (x₀ := x₀) g.unop⁻¹
    exact ⟨γ, MulOpposite.unop_injective (inv_injective hγ)⟩
  · have h := hp.unop_fundamentalGroupToMulOpposite_smul (e := e) (γ := γ)
    rw [he] at h
    exact h.symm

/-- **The first homology of the maximal free abelian cover, from the fundamental group.** Let `H` be
the first homology of `X` modulo torsion and `p : E → X` its maximal free abelian cover: a
path-connected quotient covering for an action of `H`, in which the lift of a loop `γ` from the
point `e` ends at the translate of `e` by the class of `γ`. The first homology `N` of `E`, on which
each `h` in `H` acts by its deck transformation, is as a module over `ℤ[H]` the abelianised kernel
of `π₁(X) → H`. -/
theorem nonempty_linearEquiv_homology {E X : Type} [TopologicalSpace E]
    [TopologicalSpace X] [PathConnectedSpace E] {p : E → X} {e : E}
    [AddAction (FreeFirstHomology X (p e)) E]
    (hp : IsAddQuotientCoveringMap p (FreeFirstHomology X (p e)))
    (he : ∀ γ : FundamentalGroup X (p e),
      (hp.isCoveringMap.monodromy (FundamentalGroup.toPath γ) ⟨e, rfl⟩ : E) = classOf γ +ᵥ e)
    {N : Type*} [AddCommGroup N] [Module (AddMonoidAlgebra ℤ (FreeFirstHomology X (p e))) N]
    (Φ : N ≃+ H₁ E)
    (hΦ : ∀ h m, Φ ((AddMonoidAlgebra.single h 1 :
        AddMonoidAlgebra ℤ (FreeFirstHomology X (p e))) • m) =
      (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨fun y : E => h +ᵥ y, hp.continuous_const_vadd h⟩)).hom (Φ m)) :
    Nonempty (Alexander.MultiModule (deckClass X (p e)) deckClass_surjective
      ≃ₗ[AddMonoidAlgebra ℤ (FreeFirstHomology X (p e))] N) := by
  have hdeck (γ : FundamentalGroup X (p e)) :
      deckClass X (p e) γ = Multiplicative.ofAdd (-classOf γ) := rfl
  have hhol (γ : FundamentalGroup X (p e)) : hp.fundamentalGroupToMulOpposite ⟨e, rfl⟩ γ =
      MulOpposite.op (Multiplicative.ofAdd (classOf γ)) :=
    hp.fundamentalGroupToMulOpposite_apply_eq_Iff.2 (he γ).symm
  have hN : (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range = (deckClass X (p e)).ker := by
    rw [Hurewicz.range_map_eq_ker hp.toMultiplicative e]
    ext γ
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hdeck, ofAdd_eq_one, neg_eq_zero]
    refine (Eq.congr (hhol γ) rfl).trans ?_
    rw [MulOpposite.op_eq_one_iff, ofAdd_eq_one]
  let Ψ := Hurewicz.coveringHomologyEquiv (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ)
    hp.toMultiplicative e (deckClass X (p e)).ker hN
  let Φ₀ : Alexander.MultiModule (deckClass X (p e)) deckClass_surjective ≃+ H₁ E :=
    (TensorProduct.lid ℤ (Additive (Abelianization (deckClass X (p e)).ker))).symm.toAddEquiv.trans
      Ψ.symm.toAddEquiv
  have hΦ₀ (h : FreeFirstHomology X (p e))
      (m : Alexander.MultiModule (deckClass X (p e)) deckClass_surjective) :
      Φ₀ ((AddMonoidAlgebra.single h 1 :
        AddMonoidAlgebra ℤ (FreeFirstHomology X (p e))) • m) =
      (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨fun y : E => h +ᵥ y, hp.continuous_const_vadd h⟩)).hom (Φ₀ m) := by
    obtain ⟨γ, hγ⟩ := hp.fundamentalGroupToMulOpposite_surjective ⟨e, rfl⟩
      (MulOpposite.op (Multiplicative.ofAdd h))
    have hγ' : (deckClass X (p e) γ⁻¹).toAdd = h := by
      rw [map_inv, hdeck, ← ofAdd_neg, neg_neg, toAdd_ofAdd]
      exact Multiplicative.ofAdd.injective (MulOpposite.op_injective ((hhol γ).symm.trans hγ))
    induction m using Alexander.MultiModule.induction_on with
    | h k =>
      have h1 := Alexander.single_smul_mk (deckClass X (p e)) deckClass_surjective γ⁻¹ k
      rw [hγ'] at h1
      rw [h1]
      apply Ψ.injective
      refine Eq.trans ?_ (Hurewicz.coveringHomologyEquiv_vadd (A₀ := ModuleCat.of ℤ ℤ)
        (LinearEquiv.refl ℤ ℤ) hp e (deckClass X (p e)).ker hN h γ hγ _).symm
      refine (LinearEquiv.apply_symm_apply Ψ _).trans ?_
      refine Eq.trans ?_ (congrArg _ (LinearEquiv.apply_symm_apply Ψ
        ((1 : ℤ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of k))).symm)
      rw [LinearMap.baseChange_tmul]
      rfl
  have key (a : AddMonoidAlgebra ℤ (FreeFirstHomology X (p e)))
      (m : Alexander.MultiModule (deckClass X (p e)) deckClass_surjective) :
      (Φ₀.trans Φ.symm) (a • m) = a • (Φ₀.trans Φ.symm) m :=
    Alexander.MultiModule.map_smul_of_single _ _ (RingHom.id (AddMonoidAlgebra ℤ
      (FreeFirstHomology X (p e)))) (Φ₀.trans Φ.symm).toAddMonoidHom
      (fun h k => Φ.injective (by simp [hΦ₀, hΦ])) a m
  exact ⟨{ Φ₀.trans Φ.symm with map_smul' := key }⟩

/-- **The Alexander polynomials are the orders of the first homology of the maximal free abelian
cover.** Let `H` be the first homology of `X` modulo torsion and `p : E → X` its maximal free
abelian cover: a path-connected quotient covering for an action of `H`, in which the lift of a loop
`γ` from the point `e` ends at the translate of `e` by the class of `γ`. Let `N` be the first
homology of `E` as a module over `ℤ[H]`, each `h` in `H` acting by its deck transformation. Then
`Δ` is an Alexander polynomial of `X` if and only if it is an order of `N`. -/
theorem isAlexanderPolynomial_iff_isOrderB_homology {E X : Type} [TopologicalSpace E]
    [TopologicalSpace X] [PathConnectedSpace E] {p : E → X} {e : E}
    [AddAction (FreeFirstHomology X (p e)) E]
    (hp : IsAddQuotientCoveringMap p (FreeFirstHomology X (p e)))
    (he : ∀ γ : FundamentalGroup X (p e),
      (hp.isCoveringMap.monodromy (FundamentalGroup.toPath γ) ⟨e, rfl⟩ : E) = classOf γ +ᵥ e)
    {N : Type*} [AddCommGroup N] [Module (AddMonoidAlgebra ℤ (FreeFirstHomology X (p e))) N]
    (Φ : N ≃+ H₁ E)
    (hΦ : ∀ h m, Φ ((AddMonoidAlgebra.single h 1 :
        AddMonoidAlgebra ℤ (FreeFirstHomology X (p e))) • m) =
      (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨fun y : E => h +ᵥ y, hp.continuous_const_vadd h⟩)).hom (Φ m))
    (Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X (p e))) :
    IsAlexanderPolynomial (p e) Δ ↔
      Module.IsOrderB (AddMonoidAlgebra ℤ (FreeFirstHomology X (p e))) N Δ := by
  obtain ⟨L⟩ := nonempty_linearEquiv_homology hp he Φ hΦ
  exact ⟨fun h => h.map_linearEquiv L, fun h => h.map_linearEquiv L.symm⟩

section Norm

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

/-- The Newton polytope, in first homology with real coefficients, of an element `Δ` of `ℤ[H]`, for
`H` first homology modulo torsion: the convex hull of the classes with a coefficient that is not
zero. -/
def newtonPolytope (Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)) :
    Set (RealFirstHomology X x₀) :=
  convexHull ℝ {v | ∃ c, freeClass c ∈ Δ.coeff.support ∧ (1 : ℝ) ⊗ₜ[ℤ] c = v}

/-- **The Alexander norm is the width on the Newton polytope.** If the Alexander polynomial `Δ` is
not zero, the Alexander norm of a real class `φ` is the least upper bound of the values of `φ` on
the differences of two points of the Newton polytope of `Δ`. -/
theorem isLUB_alexanderNorm {Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)}
    (hΔ : IsAlexanderPolynomial x₀ Δ) (h0 : Δ ≠ 0) (φ : RealFirstCohomology X x₀) :
    IsLUB {r | ∃ x ∈ newtonPolytope Δ, ∃ y ∈ newtonPolytope Δ, kroneckerPairing φ (x - y) = r}
      (alexanderNorm hΔ φ) := by
  have hs : Δ.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.2 fun h => h0 (AddMonoidAlgebra.coeff_injective h)
  have hval (c : Additive (Abelianization (FundamentalGroup X x₀))) :
      kroneckerPairing φ ((1 : ℝ) ⊗ₜ[ℤ] c) = freeEval φ (freeClass c) := by
    simp [kroneckerPairing, freeEval, freeClass]
  have hnorm : alexanderNorm hΔ φ = (Δ.coeff.support ×ˢ Δ.coeff.support).sup' (hs.product hs)
      fun p => freeEval φ p.1 - freeEval φ p.2 := dif_pos hs
  refine ⟨?_, fun b hb => hnorm.trans_le (Finset.sup'_le _ _ fun p hp => ?_)⟩
  · rintro - ⟨x, hx, y, hy, rfl⟩
    have hhalf (N : ℝ) (ψ : RealFirstCohomology X x₀) (H : ∀ c, freeClass c ∈ Δ.coeff.support →
        kroneckerPairing ψ ((1 : ℝ) ⊗ₜ[ℤ] c) ≤ N) (z) (hz : z ∈ newtonPolytope Δ) :
        kroneckerPairing ψ z ≤ N :=
      convexHull_min (t := {z | kroneckerPairing ψ z ≤ N}) (by rintro - ⟨c, hc, rfl⟩; exact H c hc)
        (convex_halfSpace_le (kroneckerPairing ψ).isLinear N) hz
    have hx' := hhalf (alexanderNorm hΔ φ + kroneckerPairing φ y) φ (fun c hc => ?_) x hx
    · rw [map_sub]
      linarith
    have hy' := hhalf (alexanderNorm hΔ φ - kroneckerPairing φ ((1 : ℝ) ⊗ₜ[ℤ] c)) (-φ)
      (fun c' hc' => ?_) y hy
    · rw [map_neg, LinearMap.neg_apply] at hy'
      linarith
    have h := Finset.le_sup' (fun p => freeEval φ p.1 - freeEval φ p.2)
      (b := (freeClass c, freeClass c')) (Finset.mem_product.2 ⟨hc, hc'⟩)
    rw [← hnorm] at h
    rw [map_neg, LinearMap.neg_apply, hval, hval]
    linarith
  · obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk'_surjective _ p.1
    obtain ⟨c', hc'⟩ := QuotientAddGroup.mk'_surjective _ p.2
    refine hb ⟨_, subset_convexHull ℝ _ ⟨c, ?_, rfl⟩, _, subset_convexHull ℝ _ ⟨c', ?_, rfl⟩, ?_⟩
    · exact hc ▸ hp1
    · exact hc' ▸ hp2
    · rw [map_sub, hval, hval]
      exact congrArg₂ (fun a b => freeEval φ a - freeEval φ b) hc hc'

/-- **The unit ball of the Alexander norm** of a polynomial `Δ` that is not zero is the dual of the
set of differences of two points of the Newton polytope of `Δ`. -/
theorem alexanderNorm_le_one_iff {Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)}
    (hΔ : IsAlexanderPolynomial x₀ Δ) (h0 : Δ ≠ 0) (φ : RealFirstCohomology X x₀) :
    alexanderNorm hΔ φ ≤ 1 ↔
      ∀ x ∈ newtonPolytope Δ, ∀ y ∈ newtonPolytope Δ, kroneckerPairing φ (x - y) ≤ 1 := by
  rw [isLUB_le_iff (isLUB_alexanderNorm hΔ h0 φ)]
  exact ⟨fun h x hx y hy => h ⟨x, hx, y, hy, rfl⟩, fun h r ⟨x, hx, y, hy, hr⟩ => hr ▸ h x hx y hy⟩

end Norm

end Checks.AlexanderNorm
