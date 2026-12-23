/-
Sanity checks for the chains of a universal covering space as right modules over the group ring.
-/
import Canon.AlgebraicTopology.LocalCoefficients.DeckChains
import Canon.AlgebraicTopology.LocalCoefficients.DeckChains.Witnesses.Basic
import Canon.AlgebraicTopology.LocalCoefficients.DeckChains.Witnesses.Circle
import Canon.AlgebraicTopology.LocalCoefficients.DeckChains.Witnesses.Independence
import Canon.AlgebraicTopology.LocalCoefficients.DeckChains.Witnesses.LiftedChains
import Canon.AlgebraicTopology.LocalCoefficients.DeckChains.Witnesses.Orbits

/-!
# Sanity checks for `IsUniversalCovering.deckChains`

Covering transformations: the homeomorphism over the base that moves the base point to a given
point of its fibre exists and is unique; the transformation of a loop class is read off from a
lift of a loop; the transformation of a product.  The complex: its terms are the free abelian
groups on the singular simplices, its differential is the alternating sum of the faces and is
linear over the group ring.  The action: a loop class sends a simplex to its composite with the
covering transformation found by lifting a loop; acting by a product `g * g'` is acting by `g`
and then by `g'`; the action is free; its orbits are the simplices with one image in the base;
up to isomorphism the complex does not depend on the universal covering.  Example: the
exponential map `ℝ → S¹` is a universal covering of the circle, over which the loop that runs
`k` times counterclockwise sends a simplex `σ` of the real line to `σ + 2πk`, so the loop that
runs once fixes no simplex, and the boundary of the lift of that loop is `t - 1` times the chain
of its starting point, `t` being the class of the loop.  Comparison: the complex agrees with the
complex of lifted chains of the base, the right action of `g` being the left action of `g⁻¹`.
-/

namespace IsUniversalCovering

universe u

open CategoryTheory

section CoveringTransformations

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {p : E → X} {e₀ : E} {x₀ : X}

/-- Exactly one homeomorphism of the total space over the base moves the base point to a given
point of its fibre. -/
theorem existsUnique_homeomorph_apply_base (h : IsUniversalCovering p e₀ x₀) {e₁ : E}
    (h₁ : p e₁ = x₀) : ∃! φ : E ≃ₜ E, p ∘ φ = p ∧ φ e₀ = e₁ := by
  obtain ⟨φ, hφ, hφ₀⟩ := h.exists_homeomorph_apply_base h₁
  exact ⟨φ, ⟨hφ, hφ₀⟩, fun ψ hψ => h.homeomorph_ext hψ.1 hφ (hψ.2.trans hφ₀.symm)⟩

/-- The covering transformation of the class of a loop `γ` at the base point is the
homeomorphism over the base that moves `e₀` to the end point of a lift of `γ` starting at
`e₀`. -/
theorem deck_eq_of_lift (h : IsUniversalCovering p e₀ x₀) (γ : Path x₀ x₀)
    {Γ : unitInterval → E} (hΓ : Continuous Γ) (hΓp : ∀ t, p (Γ t) = γ t) (hΓ₀ : Γ 0 = e₀)
    {φ : E ≃ₜ E} (hφ : p ∘ φ = p) (hφ₀ : φ e₀ = Γ 1) :
    h.deck (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = φ :=
  h.deck_fromPath_mk γ hΓ hΓp hΓ₀ hφ hφ₀

/-- The covering transformation of the constant loop is the identity, and that of a product
`g * g'` is the transformation of `g` followed by the transformation of `g'`. -/
theorem deck_one_and_deck_mul (h : IsUniversalCovering p e₀ x₀) (g g' : FundamentalGroup X x₀)
    (a : E) : h.deck 1 a = a ∧ h.deck (g * g') a = h.deck g' (h.deck g a) :=
  ⟨by rw [h.deck_one]; rfl, by rw [h.deck_mul]; rfl⟩

/-- Loop classes with the same covering transformation are equal, and every homeomorphism of
the total space over the base is the covering transformation of a loop class. -/
theorem deck_injective_and_surjective (h : IsUniversalCovering p e₀ x₀) :
    Function.Injective h.deck ∧ ∀ φ : E ≃ₜ E, p ∘ φ = p → ∃ g, h.deck g = φ := by
  refine ⟨h.deck_injective, fun φ hφ => ?_⟩
  obtain ⟨g, hg⟩ := h.exists_deck_apply_eq (a := e₀) (b := φ e₀) (congrFun hφ e₀).symm
  exact ⟨g, h.homeomorph_ext (h.comp_deck g) hφ hg⟩

end CoveringTransformations

section Complex

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {p : E → X} {e₀ : E} {x₀ : X}

/-- The chains of degree `n` form the free abelian group on the singular `n`-simplices of the
total space, the chain of a simplex being its generator. -/
theorem exists_addEquiv_apply_simplexChain (h : IsUniversalCovering p e₀ x₀) (n : ℕ) :
    ∃ e : h.deckChains.X n ≃+ (C(stdSimplex ℝ (Fin (n + 1)), E) →₀ ℤ),
      ∀ σ, e (h.simplexChain n σ) = Finsupp.single σ 1 :=
  ⟨h.chainsAddEquiv n, h.chainsAddEquiv_simplexChain n⟩

/-- The differential of the chain of a simplex is the alternating sum of the chains of its
faces. -/
theorem deckChains_d_simplexChain (h : IsUniversalCovering p e₀ x₀) (n : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n + 2)), E)) :
    (h.deckChains.d (n + 1) n).hom (h.simplexChain (n + 1) σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        h.simplexChain n (σ.comp (AlgebraicTopology.stdFace i)) :=
  h.d_simplexChain n σ

/-- The boundary of the chain of a path is the chain of its end point minus the chain of its
starting point. -/
theorem deckChains_d_simplexChain_one (h : IsUniversalCovering p e₀ x₀)
    (σ : C(stdSimplex ℝ (Fin 2), E)) :
    (h.deckChains.d 1 0).hom (h.simplexChain 1 σ) =
      h.simplexChain 0 (σ.comp (AlgebraicTopology.stdFace 0)) -
        h.simplexChain 0 (σ.comp (AlgebraicTopology.stdFace 1)) := by
  rw [h.d_simplexChain 0 σ, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- The differentials commute with the action of the group ring. -/
theorem deckChains_d_smul (h : IsUniversalCovering p e₀ x₀) (i j : ℕ)
    (r : (MonoidAlgebra ℤ (FundamentalGroup X x₀))ᵐᵒᵖ) (c : h.deckChains.X i) :
    (h.deckChains.d i j).hom (r • c) = r • (h.deckChains.d i j).hom c :=
  map_smul _ r c

end Complex

section Action

variable {E E' X : Type u} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  [LocallyPathConnectedSpace X] {p : E → X} {p' : E' → X} {e₀ : E} {e₀' : E'} {x₀ : X}

/-- The rule of the source: the class of a loop `γ` at the base point sends a simplex `σ` to
`φ ∘ σ`, where `φ` is the homeomorphism over the base that moves `e₀` to the end point of a lift
of `γ` starting at `e₀`. -/
theorem smul_simplexChain_of_lift (h : IsUniversalCovering p e₀ x₀) (γ : Path x₀ x₀)
    {Γ : unitInterval → E} (hΓ : Continuous Γ) (hΓp : ∀ t, p (Γ t) = γ t) (hΓ₀ : Γ 0 = e₀)
    {φ : E ≃ₜ E} (hφ : p ∘ φ = p) (hφ₀ : φ e₀ = Γ 1) (n : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), E)) :
    MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup X x₀)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) • h.simplexChain n σ =
      h.simplexChain n ((φ : C(E, E)).comp σ) := by
  rw [h.op_of_smul_simplexChain, h.deck_fromPath_mk γ hΓ hΓp hΓ₀ hφ hφ₀]

/-- The module is a right module: acting by a product `g * g'` is acting by `g` and then by
`g'`. -/
theorem op_of_mul_smul (h : IsUniversalCovering p e₀ x₀) (g g' : FundamentalGroup X x₀) (n : ℕ)
    (c : h.deckChains.X n) :
    MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup X x₀) (g * g')) • c =
      MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup X x₀) g') •
        MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup X x₀) g) • c := by
  rw [map_mul, MulOpposite.op_mul, mul_smul]

/-- On a simplex `σ`, the product `g * g'` first applies the covering transformation of `g` and
then that of `g'`. -/
theorem op_of_mul_smul_simplexChain (h : IsUniversalCovering p e₀ x₀)
    (g g' : FundamentalGroup X x₀) (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), E)) :
    MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup X x₀) (g * g')) • h.simplexChain n σ =
      h.simplexChain n ((h.deck g' : C(E, E)).comp ((h.deck g : C(E, E)).comp σ)) := by
  rw [h.op_of_smul_simplexChain, h.deck_mul]
  rfl

/-- The fundamental group acts freely on the singular simplices of the universal covering
space: only the trivial loop class fixes the chain of a simplex. -/
theorem smul_simplexChain_eq_self_iff (h : IsUniversalCovering p e₀ x₀) (n : ℕ)
    (g : FundamentalGroup X x₀) (σ : C(stdSimplex ℝ (Fin (n + 1)), E)) :
    MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup X x₀) g) • h.simplexChain n σ =
      h.simplexChain n σ ↔ g = 1 :=
  h.op_of_smul_simplexChain_eq_self_iff n g σ

/-- A loop class is determined by where it sends the chain of one simplex. -/
theorem smul_simplexChain_injective (h : IsUniversalCovering p e₀ x₀) (n : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), E)) :
    Function.Injective fun g : FundamentalGroup X x₀ =>
      MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup X x₀) g) • h.simplexChain n σ :=
  h.op_of_smul_simplexChain_injective n σ

/-- The orbits of the fundamental group on the singular simplices of the universal covering
space are the sets of simplices with one image in the base. -/
theorem comp_eq_comp_iff_exists_smul (h : IsUniversalCovering p e₀ x₀) (n : ℕ)
    (σ τ : C(stdSimplex ℝ (Fin (n + 1)), E)) :
    p ∘ σ = p ∘ τ ↔ ∃ g : FundamentalGroup X x₀,
      MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup X x₀) g) • h.simplexChain n σ =
        h.simplexChain n τ :=
  h.comp_eq_comp_iff_exists_op_of_smul n σ τ

/-- The complex does not depend on the universal covering: a homeomorphism `Φ` over the base
between two universal coverings of a pointed space that matches the base points induces an
isomorphism of complexes of right modules over the group ring, which sends the chain of a
simplex `σ` to the chain of `Φ ∘ σ`. -/
theorem exists_iso_deckChains_of_homeomorph (h : IsUniversalCovering p e₀ x₀)
    (h' : IsUniversalCovering p' e₀' x₀) {Φ : E ≃ₜ E'} (hΦ : p' ∘ Φ = p) (hΦ₀ : Φ e₀ = e₀') :
    ∃ e : h.deckChains ≅ h'.deckChains, ∀ (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), E)),
      (e.hom.f n).hom (h.simplexChain n σ) = h'.simplexChain n ((Φ : C(E, E')).comp σ) :=
  ⟨h.deckChainsIso h' hΦ hΦ₀, h.deckChainsIso_hom_f_simplexChain h' hΦ hΦ₀⟩

end Action

section Circle

open Real

attribute [local instance] Circle.locallyPathConnectedSpace

/-- The exponential map of the circle, with the base point `0` of the real line, is a universal
covering. -/
theorem circle_exp_zero : IsUniversalCovering Circle.exp 0 (Circle.exp 0) :=
  ⟨Circle.isCoveringMap_exp, inferInstance, rfl⟩

/-- The exponential map `ℝ → S¹`, with the base point `0` of the real line, is a universal
covering of the circle, and over it the class of the loop `t ↦ exp (2πkt)`, which runs `k`
times counterclockwise, sends a singular simplex `σ` of the real line to `σ + 2πk`. -/
theorem circle_loop_smul_simplexChain :
    ∃ h : IsUniversalCovering Circle.exp 0 (Circle.exp 0),
      ∀ (k : ℤ) (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), ℝ)),
        MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup Circle (Circle.exp 0))
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 k)))) •
            h.simplexChain n σ =
          h.simplexChain n ((Homeomorph.addRight ((k : ℝ) * (2 * π)) : C(ℝ, ℝ)).comp σ) :=
  ⟨circle_exp_zero, circle_exp_zero.op_of_loop_smul_simplexChain_circle⟩

/-- The exponential map is a universal covering of the circle, and over it a loop class sends a
singular simplex `σ` of the real line to `σ + 2πk`, where `k` is its winding number. -/
theorem circle_smul_simplexChain :
    ∃ h : IsUniversalCovering Circle.exp 0 (Circle.exp 0),
      ∀ (g : FundamentalGroup Circle (Circle.exp 0)) (n : ℕ)
        (σ : C(stdSimplex ℝ (Fin (n + 1)), ℝ)),
        MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup Circle (Circle.exp 0)) g) •
            h.simplexChain n σ =
          h.simplexChain n ((Homeomorph.addRight
            (((Circle.fundamentalGroupEquiv (Circle.exp 0) g).toAdd : ℤ) * (2 * π)) :
              C(ℝ, ℝ)).comp σ) :=
  ⟨circle_exp_zero, circle_exp_zero.op_of_smul_simplexChain_circle⟩

/-- The exponential map is a universal covering of the circle, and over it the class of the
loop that runs once counterclockwise fixes the chain of no singular simplex of the real line:
the module structure is not the trivial one. -/
theorem circle_loop_one_smul_simplexChain_ne :
    ∃ h : IsUniversalCovering Circle.exp 0 (Circle.exp 0),
      ∀ (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), ℝ)),
        MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup Circle (Circle.exp 0))
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)))) •
            h.simplexChain n σ ≠ h.simplexChain n σ :=
  ⟨circle_exp_zero, circle_exp_zero.op_of_loop_one_smul_simplexChain_circle_ne⟩

/-- The singular `1`-simplex `s ↦ 2π s₁` of the real line: the lift, starting at `0`, of the loop
that runs once counterclockwise around the circle. -/
noncomputable def circleLoopLift : C(stdSimplex ℝ (Fin 2), ℝ) :=
  ⟨fun s => 2 * π * s 1,
    continuous_const.mul ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)⟩

/-- The exponential map is a universal covering of the circle, and over it a singular
`1`-simplex `σ` of the real line that ends `2π` above its starting point, a lift of a loop that
runs once counterclockwise, has boundary `t - 1` times the chain of its starting point, where
`t` is the class of that loop in the group ring. -/
theorem circle_d_simplexChain_of_lift :
    ∃ h : IsUniversalCovering Circle.exp 0 (Circle.exp 0),
      ∀ σ : C(stdSimplex ℝ (Fin 2), ℝ),
        σ (stdSimplex.vertex 1) = σ (stdSimplex.vertex 0) + 2 * π →
        (h.deckChains.d 1 0).hom (h.simplexChain 1 σ) =
          (MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup Circle (Circle.exp 0))
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)))) - 1) •
            h.simplexChain 0 (σ.comp (AlgebraicTopology.stdFace 1)) := by
  refine ⟨circle_exp_zero, fun σ hσ => ?_⟩
  rw [deckChains_d_simplexChain_one, sub_smul, one_smul,
    circle_exp_zero.op_of_loop_smul_simplexChain_circle]
  congr 2
  ext s
  have hs : s = stdSimplex.vertex 0 := Subsingleton.elim _ _
  subst hs
  simp [AlgebraicTopology.stdFace, stdSimplex.map_vertex, hσ]

/-- The exponential map is a universal covering of the circle, and over it the boundary of the
lift `s ↦ 2π s₁` of the loop that runs once counterclockwise is `t - 1` times the chain of the
point `0` of the real line, where `t` is the class of that loop: the differential of the
complex `ℤ[t, t⁻¹] → ℤ[t, t⁻¹]` of the real line over the circle is multiplication by
`t - 1`. -/
theorem circle_d_simplexChain_circleLoopLift :
    ∃ h : IsUniversalCovering Circle.exp 0 (Circle.exp 0),
      (h.deckChains.d 1 0).hom (h.simplexChain 1 circleLoopLift) =
        (MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup Circle (Circle.exp 0))
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)))) - 1) •
          h.simplexChain 0 (ContinuousMap.const _ 0) := by
  obtain ⟨h, hd⟩ := circle_d_simplexChain_of_lift
  refine ⟨h, ?_⟩
  rw [hd circleLoopLift (by simp [circleLoopLift])]
  congr 2
  ext s
  have hs : s = stdSimplex.vertex 0 := Subsingleton.elim _ _
  subst hs
  simp [circleLoopLift, AlgebraicTopology.stdFace, stdSimplex.map_vertex]

end Circle

section LiftedChains

open AlgebraicTopology Simplicial Opposite

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {p : E → X} {e₀ : E}

/-- The complex agrees with the complex of lifted chains of the base,
`AlgebraicTopology.universalCoverChains`, which uses no covering space: the free abelian groups
on the pairs `(σ, c)` of a singular simplex `σ` of the base and a path class `c` from the base
point to the vertex `0` of `σ`, on which a loop class `g` acts on the left by
`(σ, c) ↦ (σ, g⁻¹ · c)`.  The chain of a simplex `τ` of the total space corresponds to `p ∘ τ`
with the image of any path from `e₀` to the vertex `0` of `τ`, the differentials correspond, and
the right action of a loop class `g` corresponds to the left action of `g⁻¹`. -/
theorem exists_addEquiv_universalCoverChains (h : IsUniversalCovering p e₀ (p e₀)) :
    ∃ e : ∀ n, h.deckChains.X n ≃+ MonoidAlgebra ℤ (LiftedSimplex X (p e₀) (op ⦋n⦌)),
      (∀ (n : ℕ) (τ : C(stdSimplex ℝ (Fin (n + 1)), E)) (γ : Path e₀ (τ (stdSimplex.vertex 0))),
        e n (h.simplexChain n τ) = MonoidAlgebra.single
          (⟨((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm
              ((⟨p, h.1.continuous⟩ : C(E, X)).comp τ),
            Path.Homotopic.Quotient.mk (γ.map h.1.continuous)⟩ :
              LiftedSimplex X (p e₀) (op ⦋n⦌)) 1) ∧
      (∀ (n : ℕ) (g : FundamentalGroup X (p e₀)) (c : h.deckChains.X n),
        e n (MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup X (p e₀)) g) • c) =
          ((universalCoverChains ℤ X (p e₀)).X n).ρ g⁻¹ (e n c)) ∧
      ∀ (n : ℕ) (c : h.deckChains.X (n + 1)),
        e n ((h.deckChains.d (n + 1) n).hom c) =
          ((universalCoverChains ℤ X (p e₀)).d (n + 1) n).hom (e (n + 1) c) :=
  ⟨h.liftedChainsAddEquiv, fun n τ γ => (h.liftedChainsAddEquiv_simplexChain n τ).trans
      (congrArg (fun s => MonoidAlgebra.single s (1 : ℤ)) (h.liftedSimplexEquiv_apply n τ γ)),
    h.liftedChainsAddEquiv_op_of_smul, h.liftedChainsAddEquiv_d⟩

end LiftedChains

end IsUniversalCovering
