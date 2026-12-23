import Canon.Lemmas.ComplementaryLemmas.Clutching.Winding
import Canon.Lemmas.ChernSimons.Universal.Classifying
import Canon.Lemmas.FurtherTheory.ChernSimons.FirstChernClass

/-!
# The total curvature of a circle bundle that is glued from two sections

Let a smooth principal circle bundle with a connection have continuous sections `s` over `A` and
`s · g` over `A'`. The integral of the curvature over a smooth cycle that is homologous to the sum
of a chain in `A` and a chain `d` in `A'` is the turn of `g` along the boundary of `d`. In
particular it does not depend on the connection.
-/

open Set CategoryTheory Simplicial AlgebraicTopology CircleLevel Manifold MulOpposite
  FurtherTheory.FirstChernClass
open scoped Real ContDiff

noncomputable section

namespace ComplementaryLemmas.Clutching

variable {B : Type} [TopologicalSpace B] {g : B → Circle}
  {e : (TopCat.toSSet.obj (TopCat.of B)) _⦋1⦌}

/-- The negative of an argument is an argument of the inverse. -/
theorem IsArgument.neg {θ : (Fin 1 → ℝ) → ℝ} (h : IsArgument g e θ) : IsArgument g⁻¹ e (-θ) :=
  ⟨h.1.neg, fun x hx => by rw [Pi.neg_apply, Circle.exp_neg, h.2 x hx, Pi.inv_apply]⟩

/-- The turn of the inverse of a circle-valued function. -/
theorem turn_inv (g : B → Circle) (e : (TopCat.toSSet.obj (TopCat.of B)) _⦋1⦌) :
    turn g⁻¹ e = -turn g e := by
  by_cases h : ∃ θ, IsArgument g e θ
  · obtain ⟨θ, hθ⟩ := h
    rw [turn_eq hθ, turn_eq hθ.neg]
    simp only [increment, Pi.neg_apply]
    ring
  · rw [turn, dif_neg fun ⟨θ, hθ⟩ => h ⟨-θ, by simpa using hθ.neg⟩, turn, dif_neg h, neg_zero]

variable {X : Type} [TopologicalSpace X] {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [ChartedSpace HX X] [IsManifold IX ∞ X]
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} Circle X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX (𝓡 1) IP}
  {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra (𝓡 1) Circle}

/-- **The total curvature of a glued circle bundle.** The integral of the curvature over a smooth
cycle that is homologous to the sum of a chain `c` in the domain of `s` and a chain `d` in the
domain of `s · g` is the turn of `g` along the boundary of `d`. -/
theorem chainIntegral_eq_turn (hΘ : P.IsConnection (𝓡 1) IP hP Θ)
    {Ω : (x : X) → TangentSpace IX x [⋀^Fin 2]→L[ℝ] ℝ}
    (hΩ : Manifold.pullback IP IX P.proj Ω =
      LieGroup.invariantForms.chernWeilForm (𝓡 1) IP chernForm Θ)
    {A A' : Set X} {s t : X → P.E} (hs : ContinuousOn s A) (hqs : ∀ x ∈ A, P.proj (s x) = x)
    (ht : ContinuousOn t A') (hqt : ∀ x ∈ A', P.proj (t x) = x) {g : X → Circle}
    (hg : ∀ x ∈ A ∩ A', t x = op (g x) • s x) {z : SmoothSimplex IX X 2 →₀ ℤ}
    (hz : chainBoundary 1 z = 0) {c d : singularChain X 2} (hc : c ∈ singularChainsIn X A 2)
    (hd : d ∈ singularChainsIn X A' 2) {w : singularChain X 3}
    (hw : singularChainBoundary X 3 w = toSingularChain 2 z - (c + d)) :
    2 * π * chainIntegral IX Ω z =
      Finsupp.linearCombination ℤ (turn g) (singularChainBoundary X 2 d) := by
  let : MulAction Circle P.E := MulAction.compHom P.E (MulEquiv.inv' Circle).toMonoidHom
  have hact (a : Circle) (p : P.E) : a • p = op a⁻¹ • p := rfl
  have : ContinuousSMul Circle P.E :=
    ⟨(continuous_op.comp continuous_fst.inv).smul continuous_snd⟩
  have hq : IsPrincipalBundle Circle P.proj := P.isPrincipalBundle_inv
  obtain ⟨u, hu⟩ := exists_fluxPotential (γ := .id X) (f := .id P.E) hΘ hq hq (fun p => rfl)
    (fun a p => by rw [hact, inv_inv]; rfl)
  have h1 (z : SmoothSimplex IX X 2 →₀ ℤ) : 2 * π * chainIntegral IX Ω z = 2 * π *
      Finsupp.linearCombination ℤ (fun σ => (windingNumber hq σ : ℝ)) (toSingularChain 2 z) +
        Finsupp.linearCombination ℤ u (chainBoundary 1 z) := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd =>
      simp only [map_add, mul_add, hc, hd]
      ring
    | single σ n =>
      obtain ⟨l, hl⟩ := exists_isSmoothLift (hP := hP) hq σ
      have hσ : 2 * π * σ.integral IX Ω = 2 * π * windingNumber hq σ.toSingular +
          ∑ i : Fin 3, (-1 : ℝ) ^ (i : ℕ) * u (σ.comap i.succAbove) := by
        rw [integral_eq_triangleFlux hΘ hΩ hl, ← mul_assoc, mul_one_div_cancel (by positivity),
          one_mul, hu σ l hl]
        rfl
      rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, map_smul, map_smul,
        chainIntegral_single, Int.cast_one, one_mul, toSingularChain_single,
        Finsupp.linearCombination_single, one_smul, chainBoundary_single, mul_smul_comm, hσ]
      simp [Finset.smul_sum, mul_left_comm]
  have hcd : singularChainBoundary X 2 (c + d) = 0 := by
    have h := singularChainBoundary_singularChainBoundary 1 w
    rwa [hw, map_sub, singularChainBoundary_toSingularChain, hz, map_zero, zero_sub, neg_eq_zero]
      at h
  have h2 := linearCombination_windingNumber_add hq hs hqs ht hqt (g := g⁻¹)
    (fun x hx => by rw [hg x hx, hact, Pi.inv_apply, inv_inv]) hc hd hcd
  have h3 := linearCombination_windingNumber_boundary hq w
  rw [hw, map_sub, sub_eq_zero] at h3
  have h4 : turn g⁻¹ = -turn g := funext fun e => turn_inv g e
  rw [h1, hz, map_zero, add_zero, h3, h2, h4,
    eq_neg_of_add_eq_zero_left ((map_add (singularChainBoundary X 2) c d).symm.trans hcd), map_neg]
  simp [Finsupp.linearCombination_apply, Finsupp.sum]

end ComplementaryLemmas.Clutching
