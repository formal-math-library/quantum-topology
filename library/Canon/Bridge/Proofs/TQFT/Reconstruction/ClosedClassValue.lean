/-
Numbers of closed classes of weighted bordisms from an invariant of closed manifolds.
-/
import Canon.Bridge.Proofs.TQFT.Reconstruction.Dagger
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ClosedSides
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaValue

/-!
# An invariant of closed manifolds on the closed classes

An invariant of closed oriented 3-manifolds that is multiplicative for disjoint unions and is
conjugated by reversal gives, with a phase `κ`, the number `κ ^ weight` times the invariant of a
closed class of weighted bordisms; it is multiplicative for composition and conjugated by the
dagger.

## Main results

* `Canon.Bordism.areOrientedHomeomorphic_of_models`: the closed manifold of a bordism without
  ends is unique.
* `Canon.Bordism.areOrientedHomeomorphic_model_comp`: that of a composite is the disjoint union.
* `Canon.ExtendedSurface.exists_closedClassValue`: the numbers.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

namespace Bordism

variable {E E' E'' : ClosedOrientedManifold 2}

/-- The closed manifolds of equivalent bordisms without ends are oriented homeomorphic. -/
theorem areOrientedHomeomorphic_of_models {W W' : Bordism E E'} (h : W.IsEquivalent W')
    {C C' : ClosedOrientedManifold 3} (κ : C.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ W.carrier)
    (hκ : IsOrientationPreserving C.orientation W.orientation κ)
    (κ' : C'.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ W'.carrier)
    (hκ' : IsOrientationPreserving C'.orientation W'.orientation κ') :
    AreOrientedHomeomorphic C.orientation C'.orientation := by
  obtain ⟨φ, hφ, -, -⟩ := h
  let ψ := (κ.trans φ).trans κ'.symm
  exact ⟨ψ.toHomeomorph, isTopologicallyOrientationPreserving_of_mdifferentiable
    (ψ.mdifferentiable (by simp)) (hκ'.symm_diffeomorph.comp
      (hφ.comp hκ (φ.mdifferentiable (by simp)) (κ.mdifferentiable (by simp)))
      (κ'.symm.mdifferentiable (by simp))
      ((φ.mdifferentiable (by simp)).comp (κ.mdifferentiable (by simp))))⟩

variable [IsEmpty E.carrier] [IsEmpty E'.carrier] [IsEmpty E''.carrier]

omit [IsEmpty E.carrier] [IsEmpty E''.carrier] in
/-- The closed manifold of a composite along a surface without points is the disjoint union. -/
theorem areOrientedHomeomorphic_model_comp (W₁ : Bordism E E') (W₂ : Bordism E' E'')
    {C₁ C₂ C : ClosedOrientedManifold 3} (κ₁ : C₁.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ W₁.carrier)
    (hκ₁ : IsOrientationPreserving C₁.orientation W₁.orientation κ₁)
    (κ₂ : C₂.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ W₂.carrier)
    (hκ₂ : IsOrientationPreserving C₂.orientation W₂.orientation κ₂)
    (κ : C.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ (W₁.comp W₂).carrier)
    (hκ : IsOrientationPreserving C.orientation (W₁.comp W₂).orientation κ) :
    AreOrientedHomeomorphic (C₁.disjointUnion C₂).orientation C.orientation := by
  let G := W₁.gluing W₂
  have h₁ : ∀ q, q ∈ G.away₁ := fun q ⟨s, _⟩ => isEmptyElim s
  have h₂ : ∀ q, q ∈ G.away₂ := fun q ⟨s, _⟩ => isEmptyElim s
  have hd₁ : MDifferentiable (collarModel 2) (collarModel 2) G.inl := fun q =>
    (G.isLocalDiffeomorphAt_inl (h₁ q)).mdifferentiableAt (by simp)
  have hd₂ : MDifferentiable (collarModel 2) (collarModel 2) G.inr := fun q =>
    (G.isLocalDiffeomorphAt_inr (h₂ q)).mdifferentiableAt (by simp)
  let f₁ : C₁.carrier → C.carrier := κ.symm ∘ G.inl ∘ κ₁
  let f₂ : C₂.carrier → C.carrier := κ.symm ∘ G.inr ∘ κ₂
  have hf₁d : MDifferentiable (𝓡 3) (𝓡 3) f₁ :=
    (κ.symm.mdifferentiable (by simp)).comp (hd₁.comp (κ₁.mdifferentiable (by simp)))
  have hf₂d : MDifferentiable (𝓡 3) (𝓡 3) f₂ :=
    (κ.symm.mdifferentiable (by simp)).comp (hd₂.comp (κ₂.mdifferentiable (by simp)))
  have c₁ := W₁.isOrientationPreserving_gluing₁ W₂
  have c₂ := W₁.isOrientationReversing_gluing₂ W₂
  have ho₁ : IsOrientationPreserving W₁.orientation (W₁.comp W₂).orientation G.inl := fun q =>
    G.preservesOrientationAt_inl (hc₁ := c₁) (hc₂ := c₂) (h₁ q)
  have ho₂ : IsOrientationPreserving W₂.orientation (W₁.comp W₂).orientation G.inr := fun q =>
    G.preservesOrientationAt_inr (hc₁ := c₁) (hc₂ := c₂) (h₂ q)
  have hf₁o : IsOrientationPreserving C₁.orientation C.orientation f₁ :=
    hκ.symm_diffeomorph.comp (ho₁.comp hκ₁ hd₁ (κ₁.mdifferentiable (by simp)))
      (κ.symm.mdifferentiable (by simp)) (hd₁.comp (κ₁.mdifferentiable (by simp)))
  have hf₂o : IsOrientationPreserving C₂.orientation C.orientation f₂ :=
    hκ.symm_diffeomorph.comp (ho₂.comp hκ₂ hd₂ (κ₂.mdifferentiable (by simp)))
      (κ.symm.mdifferentiable (by simp)) (hd₂.comp (κ₂.mdifferentiable (by simp)))
  have hbij : Function.Bijective (Sum.elim f₁ f₂) := by
    refine ⟨?_, fun z => ?_⟩
    · rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (κ₁.injective (G.inl_injective (κ.symm.injective h)))
      · exact absurd (κ.symm.injective h) (G.inl_ne_inr (h₁ _))
      · exact absurd (κ.symm.injective h).symm (G.inl_ne_inr (h₁ _))
      · exact congrArg Sum.inr (κ₂.injective (G.inr_injective (κ.symm.injective h)))
    · rcases G.exists_inl_or_inr (κ z) with ⟨w, hw⟩ | ⟨w, hw⟩
      · refine ⟨.inl (κ₁.symm w), ?_⟩
        show κ.symm (G.inl (κ₁ (κ₁.symm w))) = z
        rw [κ₁.apply_symm_apply, hw, κ.symm_apply_apply]
      · refine ⟨.inr (κ₂.symm w), ?_⟩
        show κ.symm (G.inr (κ₂ (κ₂.symm w))) = z
        rw [κ₂.apply_symm_apply, hw, κ.symm_apply_apply]
  have hdiff : MDifferentiable (𝓡 3) (𝓡 3) (Sum.elim f₁ f₂) :=
    mdifferentiable_sumElim hf₁d hf₂d
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij) hdiff.continuous,
    isTopologicallyOrientationPreserving_of_mdifferentiable hdiff
      (IsOrientationPreserving.sumElim hf₁o hf₂o hf₁d hf₂d)⟩

end Bordism

namespace ExtendedSurface

/-- **The numbers of closed classes.**  An invariant `t` of closed oriented 3-manifolds up to
oriented homeomorphism, multiplicative for disjoint unions, `1` on empty manifolds and conjugated
by reversal, and a phase `c` of absolute value one give `τ f = c ^ weight * t` of the closed
manifold of `f`, which is multiplicative for composition and conjugated by the dagger. -/
theorem exists_closedClassValue (t : ClosedOrientedManifold 3 → ℂ) (c : ℂ) (hc : c * conj c = 1)
    (hiso : ∀ M N : ClosedOrientedManifold 3,
      AreOrientedHomeomorphic M.orientation N.orientation → t M = t N)
    (hsum : ∀ M N : ClosedOrientedManifold 3, t (M.disjointUnion N) = t M * t N)
    (hempty : ∀ M : ClosedOrientedManifold 3, IsEmpty M.carrier → t M = 1)
    (hrev : ∀ M : ClosedOrientedManifold 3, t M.reverse = conj (t M)) :
    ∃ τ : (𝟙_ ExtendedSurface ⟶ 𝟙_ ExtendedSurface) → ℂ,
      (∀ (W : Bordism ExtendedSurface.empty.surface ExtendedSurface.empty.surface) (n : ℤ)
          (C : ClosedOrientedManifold 3) (κ : C.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ W.carrier),
        IsOrientationPreserving C.orientation W.orientation κ →
          τ ((⟨W, n⟩ : WeightedBordism ExtendedSurface.empty ExtendedSurface.empty).homMk) =
            c ^ n * t C) ∧
      τ (𝟙 _) = 1 ∧ (∀ f g, τ (f ≫ g) = τ f * τ g) ∧ ∀ f, τ (dag f) = conj (τ f) := by
  classical
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  let E := ExtendedSurface.empty
  have hE : IsEmpty E.surface.carrier := inferInstanceAs (IsEmpty Empty)
  choose R hR using fun f : E ⟶ E => Bord.homMk_surjective f.bordism
  choose C κ hκ using fun f : E ⟶ E => Bordism.exists_closedOrientedManifold_diffeomorph (R f)
  let τ : (E ⟶ E) → ℂ := fun f => c ^ f.weight * t (C f)
  have key : ∀ (W : Bordism E.surface E.surface) (n : ℤ) (D : ClosedOrientedManifold 3)
      (η : D.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ W.carrier),
      IsOrientationPreserving D.orientation W.orientation η →
        τ ((⟨W, n⟩ : WeightedBordism E E).homMk) = c ^ n * t D := fun W n D η hη => by
    show c ^ n * _ = _
    rw [hiso _ D (Bordism.areOrientedHomeomorphic_of_models
      (Bord.homMk_eq_iff.1 (hR ((⟨W, n⟩ : WeightedBordism E E).homMk))) (κ _) (hκ _) η hη)]
  refine ⟨τ, key, ?_, fun f g => ?_, fun f => ?_⟩
  · let W : Bordism E.surface E.surface :=
      Bordism.cylinder (Diffeomorph.refl _ _ _) (isOrientationPreserving_id _)
    obtain ⟨D, η, hη⟩ := W.exists_closedOrientedManifold_diffeomorph
    have : IsEmpty W.carrier := inferInstanceAs (IsEmpty (E.surface.carrier × Set.Icc (0 : ℝ) 1))
    have : IsEmpty D.carrier := η.toEquiv.isEmpty
    refine (key W 0 D η hη).trans ?_
    rw [hempty D this, zpow_zero, one_mul]
  · obtain ⟨b, n⟩ := f
    obtain ⟨b', n'⟩ := g
    obtain ⟨W, rfl⟩ : ∃ W : Bordism E.surface E.surface, Bord.homMk W = b :=
      Bord.homMk_surjective b
    obtain ⟨W', rfl⟩ : ∃ W : Bordism E.surface E.surface, Bord.homMk W = b' :=
      Bord.homMk_surjective b'
    obtain ⟨D, η, hη⟩ := W.exists_closedOrientedManifold_diffeomorph
    obtain ⟨D', η', hη'⟩ := W'.exists_closedOrientedManifold_diffeomorph
    obtain ⟨P, ρ, hρ⟩ := (W.comp W').exists_closedOrientedManifold_diffeomorph
    let X : WeightedBordism E E := ⟨W, n⟩
    let X' : WeightedBordism E E := ⟨W', n'⟩
    have hw : (X.comp X').weight = n + n' := by
      show n + n' - maslovIndex E.surface.cupForm (W.pushLagrangian E.lagrangian) E.lagrangian
        (W'.pullLagrangian E.lagrangian) = _
      rw [Subsingleton.elim (W.pushLagrangian E.lagrangian) E.lagrangian,
        maslovIndex_self E.surface.cupForm_isAlt, sub_zero]
    show τ ((⟨W.comp W', (X.comp X').weight⟩ : WeightedBordism E E).homMk) =
      τ X.homMk * τ X'.homMk
    rw [key _ _ P ρ hρ, key _ _ D η hη, key _ _ D' η' hη', hw,
      ← hiso _ P (Bordism.areOrientedHomeomorphic_model_comp W W' η hη η' hη' ρ hρ),
      hsum, zpow_add₀ hc0]
    ring
  · obtain ⟨b, n⟩ := f
    obtain ⟨W, rfl⟩ : ∃ W : Bordism E.surface E.surface, Bord.homMk W = b :=
      Bord.homMk_surjective b
    obtain ⟨D, η, hη⟩ := W.exists_closedOrientedManifold_diffeomorph
    let X : WeightedBordism E E := ⟨W, n⟩
    show τ ((⟨W.reverse, -n⟩ : WeightedBordism E E).homMk) = conj (τ X.homMk)
    rw [key W.reverse (-n) D.reverse η (isOrientationPreserving_neg_neg_iff.2 hη),
      key W n D η hη, hrev, map_mul, map_zpow₀, zpow_neg]
    congr 1
    rw [← inv_zpow, inv_eq_of_mul_eq_one_right hc]

end ExtendedSurface

end Canon

end
