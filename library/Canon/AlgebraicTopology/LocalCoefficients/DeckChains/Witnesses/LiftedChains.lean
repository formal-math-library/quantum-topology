/-
The chains of a universal covering space and the lifted chains of the base.
-/
import Canon.AlgebraicTopology.LocalCoefficients.DeckChains.Witnesses.Basic
import Canon.Lemmas.TwistedAlexander.LiftedCovering

/-!
# Comparison with the lifted chains of the base

The library has a second model of the singular chains of the universal cover of a pointed space
`(X, x₀)`, which needs no covering space: `AlgebraicTopology.universalCoverChains`, the free
modules on the lifted simplices `(σ, c)`, where `σ` is a singular simplex of `X` and `c` a path
class from `x₀` to the image of the vertex `0`, with the left action `g • (σ, c) = (σ, g⁻¹ · c)`
of the fundamental group.  For a universal covering `p : E → X` the two models agree: the chain
of a singular simplex `τ` of `E` corresponds to the lifted simplex `(p ∘ τ, c)`, where `c` is
the image of a path from the base point to the vertex `0` of `τ`; the differentials correspond,
and the right action of `g` on the chains of `E` corresponds to the left action of `g⁻¹`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology

noncomputable section

namespace IsUniversalCovering

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {e₀ : E}

/-- The bijection from the singular `n`-simplices of the total space of a universal covering
onto the lifted `n`-simplices of the base. -/
def liftedSimplexEquiv (h : IsUniversalCovering p e₀ (p e₀)) (n : ℕ) :
    C(stdSimplex ℝ (Fin (n + 1)), E) ≃ LiftedSimplex X (p e₀) (op ⦋n⦌) :=
  haveI := h.2.1
  (((TopCat.of E).toSSetObjEquiv (op ⦋n⦌)).symm).trans
    (singularEquivLiftedSimplex h.1 e₀ (op ⦋n⦌))

/-- The lifted simplex of a singular simplex of the total space, in the terms of the lemmas on
lifted simplices. -/
theorem liftedSimplexEquiv_eq_ofSingular (h : IsUniversalCovering p e₀ (p e₀))
    [SimplyConnectedSpace E] (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), E)) :
    h.liftedSimplexEquiv n σ = LiftedSimplex.ofSingular (n := op ⦋n⦌) h.1.continuous e₀ σ := by
  rw [liftedSimplexEquiv, Equiv.trans_apply, singularEquivLiftedSimplex_apply,
    Equiv.apply_symm_apply]

/-- The lifted simplex of a singular simplex `σ` of the total space is `p ∘ σ` with the image of
any path from the base point to the vertex `0` of `σ`. -/
theorem liftedSimplexEquiv_apply (h : IsUniversalCovering p e₀ (p e₀)) (n : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), E)) (γ : Path e₀ (σ (stdSimplex.vertex 0))) :
    h.liftedSimplexEquiv n σ =
      (⟨((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm ((⟨p, h.1.continuous⟩ : C(E, X)).comp σ),
        Path.Homotopic.Quotient.mk (γ.map h.1.continuous)⟩ :
          LiftedSimplex X (p e₀) (op ⦋n⦌)) := by
  have := h.2.1
  rw [h.liftedSimplexEquiv_eq_ofSingular]
  exact congrArg (Sigma.mk _) (imageClass_eq h.1.continuous (Path.Homotopic.Quotient.mk γ))

variable [LocallyPathConnectedSpace X]

/-- The class of the image of the paths from the point to which the covering transformation of
`g` moves the base point back to the base point is `g⁻¹`. -/
theorem fibreClass_deck (h : IsUniversalCovering p e₀ (p e₀)) [SimplyConnectedSpace E]
    (g : FundamentalGroup X (p e₀)) :
    fibreClass h.1.continuous e₀ (h.deck g e₀) (congrFun (h.comp_deck g) e₀) = g⁻¹ := by
  have hc : imageClass h.1.continuous e₀ (h.deck g e₀) =
      (FundamentalGroup.toPath g).cast rfl (congrFun (h.comp_deck g) e₀) := by
    refine imageClass_eq_of_monodromy h.1 e₀ (h.deck g e₀) _ ?_
    rw [h.1.monodromy_cast]
    exact (h.deck_base g).symm
  rw [← inv_inj, inv_inv, fibreClass_inv, hc]
  exact congrArg FundamentalGroup.fromPath ((Path.Homotopic.Quotient.cast_cast _ _ _ _ _).trans
    (Path.Homotopic.Quotient.cast_rfl_rfl _))

/-- The composite of a singular simplex with the covering transformation of `g` corresponds to
the image of its lifted simplex under `g⁻¹`. -/
theorem liftedSimplexEquiv_deck_comp (h : IsUniversalCovering p e₀ (p e₀)) (n : ℕ)
    (g : FundamentalGroup X (p e₀)) (σ : C(stdSimplex ℝ (Fin (n + 1)), E)) :
    h.liftedSimplexEquiv n ((h.deck g : C(E, E)).comp σ) = g⁻¹ • h.liftedSimplexEquiv n σ := by
  have := h.2.1
  have h1 := h.liftedSimplexEquiv_eq_ofSingular n ((h.deck g : C(E, E)).comp σ)
  have h2 := h.liftedSimplexEquiv_eq_ofSingular n σ
  have h3 := LiftedSimplex.ofSingular_comp (n := op ⦋n⦌) h.1.continuous e₀ (h.deck g : C(E, E))
    (congrFun (h.comp_deck g)) σ
  rw [h1, h2, h3]
  exact congrArg (· • LiftedSimplex.ofSingular (n := op ⦋n⦌) h.1.continuous e₀ σ)
    (h.fibreClass_deck g)

/-- Additive maps on the chains of degree `n` that agree on the chains of the simplices are
equal. -/
theorem addMonoidHom_ext (h : IsUniversalCovering p e₀ (p e₀)) (n : ℕ) {A : Type*}
    [AddCommGroup A] {φ ψ : h.deckChains.X n →+ A}
    (hφ : ∀ σ, φ (h.simplexChain n σ) = ψ (h.simplexChain n σ)) : φ = ψ := by
  have key : φ.comp (h.chainsAddEquiv n).symm.toAddMonoidHom =
      ψ.comp (h.chainsAddEquiv n).symm.toAddMonoidHom := by
    refine Finsupp.addHom_ext fun σ r => ?_
    have h1 : (h.chainsAddEquiv n).symm (Finsupp.single σ 1) = h.simplexChain n σ :=
      (AddEquiv.symm_apply_eq _).2 (h.chainsAddEquiv_simplexChain n σ).symm
    have h2 : Finsupp.single σ r = r • Finsupp.single σ (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    change φ ((h.chainsAddEquiv n).symm (Finsupp.single σ r)) =
      ψ ((h.chainsAddEquiv n).symm (Finsupp.single σ r))
    rw [h2, map_zsmul, map_zsmul, map_zsmul, h1, hφ]
  ext c
  have := congrArg (fun f => f (h.chainsAddEquiv n c)) key
  simpa using this

/-- The chains of degree `n` of the total space of a universal covering, as an abelian group:
the free abelian group on the lifted `n`-simplices of the base. -/
def liftedChainsAddEquiv (h : IsUniversalCovering p e₀ (p e₀)) (n : ℕ) :
    h.deckChains.X n ≃+ MonoidAlgebra ℤ (LiftedSimplex X (p e₀) (op ⦋n⦌)) :=
  (h.chainsAddEquiv n).trans
    ((Finsupp.domCongr (h.liftedSimplexEquiv n)).trans MonoidAlgebra.coeffAddEquiv.symm)

/-- The chain of a simplex corresponds to its lifted simplex. -/
theorem liftedChainsAddEquiv_simplexChain (h : IsUniversalCovering p e₀ (p e₀)) (n : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), E)) :
    h.liftedChainsAddEquiv n (h.simplexChain n σ) =
      MonoidAlgebra.single (h.liftedSimplexEquiv n σ) 1 := by
  rw [liftedChainsAddEquiv, AddEquiv.trans_apply, chainsAddEquiv_simplexChain,
    AddEquiv.trans_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
  rfl

/-- The right action of a loop class `g` on the chains of the total space corresponds to the
left action of `g⁻¹` on the lifted chains of the base. -/
theorem liftedChainsAddEquiv_op_of_smul (h : IsUniversalCovering p e₀ (p e₀)) (n : ℕ)
    (g : FundamentalGroup X (p e₀)) (c : h.deckChains.X n) :
    h.liftedChainsAddEquiv n
        (MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup X (p e₀)) g) • c) =
      ((universalCoverChains ℤ X (p e₀)).X n).ρ g⁻¹ (h.liftedChainsAddEquiv n c) := by
  have key : (h.liftedChainsAddEquiv n).toAddMonoidHom.comp (DistribSMul.toAddMonoidHom _
        (MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup X (p e₀)) g))) =
      (AddMonoidHomClass.toAddMonoidHom
        (((universalCoverChains ℤ X (p e₀)).X n).ρ g⁻¹)).comp
          (h.liftedChainsAddEquiv n).toAddMonoidHom := by
    refine h.addMonoidHom_ext n fun σ => ?_
    change h.liftedChainsAddEquiv n
        (MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup X (p e₀)) g) • h.simplexChain n σ) =
      ((universalCoverChains ℤ X (p e₀)).X n).ρ g⁻¹ (h.liftedChainsAddEquiv n (h.simplexChain n σ))
    rw [h.op_of_smul_simplexChain, liftedChainsAddEquiv_simplexChain,
      liftedChainsAddEquiv_simplexChain, h.liftedSimplexEquiv_deck_comp]
    exact (universalCoverChains_ρ_single ℤ n g⁻¹ _ 1).symm
  exact congrArg (fun f => f c) key

/-- The differential of the chains of the total space corresponds to the differential of the
lifted chains of the base. -/
theorem liftedChainsAddEquiv_d (h : IsUniversalCovering p e₀ (p e₀)) (n : ℕ)
    (c : h.deckChains.X (n + 1)) :
    h.liftedChainsAddEquiv n ((h.deckChains.d (n + 1) n).hom c) =
      ((universalCoverChains ℤ X (p e₀)).d (n + 1) n).hom (h.liftedChainsAddEquiv (n + 1) c) := by
  have := h.2.1
  have key : (h.liftedChainsAddEquiv n).toAddMonoidHom.comp
        (AddMonoidHomClass.toAddMonoidHom (h.deckChains.d (n + 1) n).hom) =
      (AddMonoidHomClass.toAddMonoidHom
        ((universalCoverChains ℤ X (p e₀)).d (n + 1) n).hom).comp
          (h.liftedChainsAddEquiv (n + 1)).toAddMonoidHom := by
    refine h.addMonoidHom_ext (n + 1) fun σ => ?_
    change h.liftedChainsAddEquiv n ((h.deckChains.d (n + 1) n).hom (h.simplexChain (n + 1) σ)) =
      ((universalCoverChains ℤ X (p e₀)).d (n + 1) n).hom
        (h.liftedChainsAddEquiv (n + 1) (h.simplexChain (n + 1) σ))
    rw [h.d_simplexChain, liftedChainsAddEquiv_simplexChain, map_sum]
    refine Eq.trans ?_
      (universalCoverChains_d_single ℤ n (h.liftedSimplexEquiv (n + 1) σ) 1).symm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, liftedChainsAddEquiv_simplexChain, mul_one,
      h.liftedSimplexEquiv_eq_ofSingular, h.liftedSimplexEquiv_eq_ofSingular,
      LiftedSimplex.map_ofSingular]
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rfl
  exact congrArg (fun f => f c) key

end IsUniversalCovering
