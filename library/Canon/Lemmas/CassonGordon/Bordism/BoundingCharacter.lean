/-
Bounding pairs of Casson and Gordon, with characters on first homology.
-/
import Canon.Knot.CassonGordonSignature
import Canon.Lemmas.CassonGordon.Bordism.CharacterCocycle
import Canon.Lemmas.Checks.Knot.LiftMeridian

/-!
# The pair of a 4-manifold and a character

For the 0-surgery `N` of a branched cover `M` along the lift of the knot, a character `χ` of
`H₁(M)` with values in `ℤ/m` gives a character of `H₁(N)` with values in `ℤ/m ⊕ ℤ`.  Casson and
Gordon bound a multiple `r N` with this character by a 4-manifold `W` with a character `η` of
`H₁(W)`.  `Knot.IsCassonGordonBoundingPair` has a cocycle of `W` in the place of `η` and reads it on
the cycles of the complement of the lift; by the evaluation of cocycles on `H₁(W)` this is the same.

## Main definition

* `Knot.CassonGordon.BoundsCharacter K o p χ oW r z η`: the pair `(W, η)` of the source.

## Main results

* `Knot.isCassonGordonBoundingPair_iff_boundsCharacter`: a cocycle gives a bounding pair exactly
  when the character of `H₁(W)` that it defines does.
* `Knot.boundsCharacter_iff`: all pairs `(W, η)` of the source arise in this way.
-/

open SingularHomology AlgebraicTopology Set
open scoped Manifold ContDiff

noncomputable section

namespace Knot

open IsZeroSurgeryOfLift (chainImage chainClass)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
  (o : Manifold.Orientation (𝓡 3) M) (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  {m : ℕ} (χ : integralH1 M →+ ZMod m)
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] (oW : Manifold.Orientation (𝓡∂ 4) W) (r : ℕ) (z : singularChain W 4)

namespace CassonGordon

/-- The pair `(W, η)` of a compact oriented 4-manifold, with fundamental chain `z`, and a character
`η` of `H₁(W)` **bounds** `r > 0` copies of the pair `(N, ψ)`.  Here `N` is the 0-surgery of `M`
along the lift of `K`, and `ψ` is the character of `H₁(N)` with values in `ℤ/m ⊕ ℤ` which extends
the character `χ` of `H₁(M)` and takes the value `(0, 1)` on the meridian of the lift.

See more: livingston-survey-knot-concordance p.9 -/
def BoundsCharacter (η : integralH1 W →+ ZMod m × ℤ) : Prop :=
  0 < m ∧ 0 < r ∧ T2Space W ∧ CompactSpace W ∧
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N)
      (f : C(↥((p ⁻¹' K.carrier)ᶜ), N)) (μ : integralH1 N) (ψ : integralH1 N →+ ZMod m × ℤ)
      (g : Fin r → C(N, W)) (zN : singularChain N 3) (b : singularChain W 4),
      IsLiftMeridian K o p oN f μ ∧ ψ μ = (0, 1) ∧
      (∀ y, (ψ (integralH1.map f y)).1 =
        χ (integralH1.map ⟨Subtype.val, continuous_subtype_val⟩ y)) ∧
      Function.Injective (fun x : Fin r × N => g x.1 x.2) ∧
      range (fun x : Fin r × N => g x.1 x.2) = (𝓡∂ 4).boundary W ∧
      (∀ j, ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (g j) ∧
        ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡∂ 4) (g j) x)) ∧
      Manifold.IsFundamentalCycle oW z ∧ Manifold.IsFundamentalCycle oN zN ∧
      b ∈ singularChainsIn W ((𝓡∂ 4).boundary W) 4 ∧
      singularChainBoundary W 4 z = (∑ j, chainImage (g j) zN) + singularChainBoundary W 4 b ∧
      ∀ j y, η (integralH1.map (g j) y) = ψ y

/-- Every class is the class of a cycle. -/
theorem exists_chainClass_eq {X : Type} [TopologicalSpace X] (x : integralH1 X) :
    ∃ c : singularChain X 1, singularChainBoundary X 1 c = 0 ∧ chainClass c = x := by
  obtain ⟨y, hy, rfl⟩ := exists_cycleClass ℤ 1 x
  refine ⟨singularChainLinearEquivFinsupp ℤ X 1 y, singularChainBoundary_eq_zero_of_isCycle _ hy,
    ?_⟩
  unfold chainClass
  rw [LinearEquiv.symm_apply_apply]

variable {K o p} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N} {f : C(↥((p ⁻¹' K.carrier)ᶜ), N)}
  {μ : integralH1 N}

/-- The first homology of the surgery comes from the complement of the lift. -/
theorem surjective_map_of_isLiftMeridian (hN : IsLiftMeridian K o p oN f μ) :
    Function.Surjective (integralH1.map f) := by
  obtain ⟨q, -, hq⟩ := hN.1
  obtain ⟨Φ, hμ, hΦ⟩ := hq.exists_addEquiv_zeroSurgery hN
  obtain ⟨m, hm⟩ := Checks.LiftMeridian.exists_map_eq_meridian hN
  intro z
  obtain ⟨y, hy⟩ := hq.surjective_map_inclusion_compl (Φ z).1
  refine ⟨y + ((Φ z).2 - (Φ (integralH1.map f y)).2) • m, ?_⟩
  rw [map_add, map_zsmul, hm]
  refine Φ.injective (Prod.ext ?_ ?_)
  · rw [map_add, map_zsmul, hμ, Prod.fst_add, hΦ, Prod.smul_fst, zsmul_zero, add_zero]
    exact hy
  · rw [map_add, map_zsmul, hμ]
    simp

/-- The condition on a cocycle `a` of `W`, read on the cycles of the complement of the lift, says
that the character of `a` restricts to the given one on the surgery. -/
theorem isRestriction_iff (hN : IsLiftMeridian K o p oN f μ) {m : ℕ} {χ : integralH1 M →+ ZMod m}
    {ψ : integralH1 N →+ ZMod m × ℤ}
    (hψ : ∀ y, (ψ (integralH1.map f y)).1 =
      χ (integralH1.map ⟨Subtype.val, continuous_subtype_val⟩ y))
    {W : Type} [TopologicalSpace W] (g : C(N, W)) (a : singularCocyclesB ℤ W (ZMod m × ℤ) 1) :
    IsCassonGordonBoundingPair.IsRestriction χ ((AddMonoidHom.snd _ _).comp ψ)
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥((p ⁻¹' K.carrier)ᶜ), M)) f g a.1 ↔
      ∀ y, singularCocycleEval ℤ 1 a (integralH1.map g y) = ψ y := by
  have key : ∀ c : singularChain ↥((p ⁻¹' K.carrier)ᶜ) 1, singularChainBoundary _ 1 c = 0 →
      (Finsupp.linearCombination ℤ a.1 (chainImage (g.comp f) c) =
        (χ (chainClass (chainImage ⟨Subtype.val, continuous_subtype_val⟩ c)),
          (AddMonoidHom.snd _ _).comp ψ (chainClass (chainImage f c))) ↔
      singularCocycleEval ℤ 1 a (integralH1.map g (integralH1.map f (chainClass c))) =
        ψ (integralH1.map f (chainClass c))) := fun c hc => by
    have hb : singularChainBoundary W 1 (chainImage (g.comp f) c) = 0 := by
      change singularChainBoundary W 1 (singularChainPush 1 (g.comp f) c) = 0
      rw [singularChainBoundary_singularChainPush, hc, map_zero]
    have h : singularCocycleEval ℤ 1 a (integralH1.map g (integralH1.map f (chainClass c))) =
        Finsupp.linearCombination ℤ a.1 (chainImage (g.comp f) c) := by
      rw [← integralH1.map_comp_apply, map_chainClass_eq _ hc]
      exact kronecker_mk_cycleClass_symm a _ hb
    rw [h, ← map_chainClass_eq f hc, ← map_chainClass_eq _ hc, ← hψ]
    exact Iff.rfl
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := surjective_map_of_isLiftMeridian hN y
    obtain ⟨c, hc, rfl⟩ := exists_chainClass_eq x
    exact (key c hc).1 (h c hc)
  · exact fun h c hc => (key c hc).2 (h _)

end CassonGordon

/-- **Bounding pairs have cocycles in the place of characters.**  A cocycle `a` of `W` gives a
bounding pair exactly when `(W, η)` is the pair of the source, for the character `η` of `H₁(W)` that
the cocycle defines. -/
theorem isCassonGordonBoundingPair_iff_boundsCharacter (a : singularCocyclesB ℤ W (ZMod m × ℤ) 1) :
    IsCassonGordonBoundingPair K o p χ oW r z a.1 ↔
      CassonGordon.BoundsCharacter K o p χ oW r z (singularCocycleEval ℤ 1 a).toAddMonoidHom := by
  constructor
  · rintro ⟨hm, hr, hT, hC, -, N, i₁, i₂, i₃, oN, f, μ, d, g, zN, b, hN, hd, h₁, h₂, h₃, h₄, h₅,
      h₆, h₇, h⟩
    obtain ⟨χ', hχ', -⟩ := Checks.LiftMeridian.existsUnique_extension hN χ
    have h0 : χ' μ = 0 := (Checks.LiftMeridian.apply_meridian_eq_zero_iff hN χ').2 ⟨χ, hχ'⟩
    exact ⟨hm, hr, hT, hC, N, i₁, i₂, i₃, oN, f, μ, χ'.prod d, g, zN, b, hN,
      Prod.ext h0 hd, hχ', h₁, h₂, h₃, h₄, h₅, h₆, h₇,
      fun j => (CassonGordon.isRestriction_iff hN (ψ := χ'.prod d) hχ' (g j) a).1 (h j)⟩
  · rintro ⟨hm, hr, hT, hC, N, i₁, i₂, i₃, oN, f, μ, ψ, g, zN, b, hN, hμ, hψ, h₁, h₂, h₃, h₄, h₅,
      h₆, h₇, h⟩
    exact ⟨hm, hr, hT, hC, a.2, N, i₁, i₂, i₃, oN, f, μ, (AddMonoidHom.snd _ _).comp ψ, g, zN, b,
      hN, congrArg Prod.snd hμ, h₁, h₂, h₃, h₄, h₅, h₆, h₇,
      fun j => (CassonGordon.isRestriction_iff hN hψ (g j) a).2 (h j)⟩

/-- **The pairs `(W, η)` of the source are the bounding pairs**: every character `η` of `H₁(W)`
comes from a cocycle, and `(W, η)` bounds exactly when the cocycle gives a bounding pair. -/
theorem boundsCharacter_iff (η : integralH1 W →+ ZMod m × ℤ) :
    CassonGordon.BoundsCharacter K o p χ oW r z η ↔
      ∃ a : singularCocyclesB ℤ W (ZMod m × ℤ) 1,
        (singularCocycleEval ℤ 1 a).toAddMonoidHom = η ∧
          IsCassonGordonBoundingPair K o p χ oW r z a.1 := by
  constructor
  · intro h
    obtain ⟨φ, hφ, hη⟩ := CassonGordon.exists_cocycle_chainClass η
    have he : (singularCocycleEval ℤ 1 ⟨φ, hφ⟩).toAddMonoidHom = η := AddMonoidHom.ext fun x => by
      obtain ⟨c, hc, rfl⟩ := CassonGordon.exists_chainClass_eq x
      exact (kronecker_mk_cycleClass_symm ⟨φ, hφ⟩ c hc).trans (hη c hc)
    exact ⟨⟨φ, hφ⟩, he,
      (isCassonGordonBoundingPair_iff_boundsCharacter K o p χ oW r z _).2 (he ▸ h)⟩
  · rintro ⟨a, rfl, h⟩
    exact (isCassonGordonBoundingPair_iff_boundsCharacter K o p χ oW r z a).1 h

end Knot
