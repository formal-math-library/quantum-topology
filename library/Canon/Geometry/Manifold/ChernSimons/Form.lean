import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal
import Canon.AlgebraicTopology.HQFT.XManifold
import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Geometry.Manifold.ChernSimons.Volume
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Chern–Weil and Chern–Simons forms

Let `G` be a Lie group with Lie algebra `𝔤` and let `⟨ ⟩` be a symmetric multilinear form of
degree `p` on `𝔤` that is invariant under the adjoint action (`LieGroup.invariantForms`).  A
one-form `Θ` with values in `𝔤` on a manifold has the curvature `Ω = dΘ + ½[Θ ∧ Θ]`
(`LieGroup.curvatureForm`), and the form `⟨Ω ∧ ⋯ ∧ Ω⟩` of degree `2p` is its Chern–Weil form.
Two such forms `Θ₀` and `Θ₁` are joined by a segment, and integrating the Chern–Weil form of the
tautological form on the product of the segment with the manifold over the segment gives a form
of degree `2p - 1`, the Chern–Simons form of the pair.  For a connection `Θ` on a smooth
principal bundle `π : P → M` the pair of connections `Θ_Δ` and `π^*Θ` on the pullback of `P` to
its own total space gives the Chern–Simons form of `Θ`, a form on `P`.

## Main definitions

* `LieGroup.invariantForms.chernWeilForm I J pol Θ`: the Chern–Weil form of a one-form `Θ`.
* `LieGroup.chernSimonsForm pol Θ₀ Θ₁`: the Chern–Simons form of a pair of one-forms.
* `PrincipalBundle.chernSimonsForm I I' P pol Θ`: the Chern–Simons form of a connection on a
  smooth principal bundle, a form on the total space.

## Implementation notes

Differential forms are given by their values, continuous alternating maps on the tangent spaces,
and exterior derivatives are taken in the preferred chart at each point, as for the curvature.
The forms of a principal bundle are written on its total space: a form on the base is known from
its pullback to the total space.
-/

open Bundle MulOpposite Set MeasureTheory
open scoped Manifold ContDiff

noncomputable section

universe u

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HX : Type*}
  [TopologicalSpace HX] (J : ModelWithCorners ℝ F HX) {X : Type*} [TopologicalSpace X]
  [ChartedSpace HX X] (𝒜 : AffineSubspace ℝ (∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G))

/-- The tautological form on the product `𝒜 × X` of an affine space `𝒜` of one-forms on `X`
with values in the Lie algebra and `X`: its value at `(Θ, x)` on the tangent vector `(a, v)` is
`Θ_x (v)`.  For the space of connections of a principal bundle this is the universal connection
`PrincipalBundle.universalConnection`. -/
def universalConnection (Θ : 𝒜) (x : X) :
    𝒜.direction × TangentSpace J x →ₗ[ℝ] GroupLieAlgebra I G :=
  (Θ.1 x : TangentSpace J x →ₗ[ℝ] GroupLieAlgebra I G) ∘ₗ
    LinearMap.snd ℝ 𝒜.direction (TangentSpace J x)

variable {I J 𝒜}

/-- The pullback of the tautological form on `𝒜 × X` to `ℝ × X` by the affine line
`s ↦ (1 - s) Θ₀ + s Θ₁` through two forms of `𝒜`, which is at `Θ₀` for `s = 0` and at `Θ₁` for
`s = 1`, times the identity of `X`: a one-form on `ℝ × X` whose value at `(s, x)` on `(τ, v)` is
`(1 - s) Θ₀ (v) + s Θ₁ (v)`. -/
def universalConnectionSegment (Θ₀ Θ₁ : 𝒜) (y : ℝ × X) :
    TangentSpace (𝓘(ℝ, ℝ).prod J) y →L[ℝ] GroupLieAlgebra I G where
  toLinearMap := universalConnection I J 𝒜
      ⟨AffineMap.lineMap Θ₀.1 Θ₁.1 y.1, AffineMap.lineMap_mem y.1 Θ₀.2 Θ₁.2⟩ y.2 ∘ₗ
    ((LinearMap.fst ℝ ℝ F).smulRight
      (⟨Θ₁.1 -ᵥ Θ₀.1, AffineSubspace.vsub_mem_direction Θ₁.2 Θ₀.2⟩ : 𝒜.direction)).prod
      (LinearMap.snd ℝ ℝ F)
  cont := ((AffineMap.lineMap Θ₀.1 Θ₁.1 y.1 : ∀ x : X, TangentSpace J x →L[ℝ] _) y.2 ∘L
    ContinuousLinearMap.snd ℝ ℝ F).continuous

variable (I J) in
/-- The product `(v₀, …, v₂ₚ₋₁) ↦ ⟨Ω(v₀, v₁), …, Ω(v₂ₚ₋₂, v₂ₚ₋₁)⟩` of `p` copies of the curvature
`Ω(v, w) = dΘ(v, w) + [Θ v, Θ w]` of a one-form `Θ` with values in the Lie algebra, combined by a
symmetric invariant form of degree `p`: a continuous multilinear form of degree `2p` on the
tangent space at `x`.  Its alternation is the Chern–Weil form. -/
def chernWeilProduct [FiniteDimensional ℝ E] {p : ℕ} (pol : invariantForms I G p)
    (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (x : X) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (2 * p) ↦ TangentSpace J x) ℝ where
  toMultilinearMap :=
    let Ω : MultilinearMap ℝ (fun _ : Fin 2 ↦ TangentSpace J x) (GroupLieAlgebra I G) :=
      (show MultilinearMap ℝ (fun _ : Fin 2 ↦ TangentSpace J x) (GroupLieAlgebra I G) from
        (extDerivWithin (formInChart I J Θ x) (range J) (extChartAt J x x)).1.1) +
      { toFun := fun w ↦ ⁅Θ x (w 0), Θ x (w 1)⁆
        map_update_add' := fun w i a b ↦ by
          have : CompleteSpace E := FiniteDimensional.complete ℝ E
          have : LieGroup I (minSmoothness ℝ 3) G :=
            LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ne_eq, one_ne_zero,
            zero_ne_one, not_false_eq_true, Function.update_self, Function.update_of_ne, map_add,
            lie_add, add_lie]
        map_update_smul' := fun w i c a ↦ by
          have : CompleteSpace E := FiniteDimensional.complete ℝ E
          have : LieGroup I (minSmoothness ℝ 3) G :=
            LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ne_eq, one_ne_zero,
            zero_ne_one, not_false_eq_true, Function.update_self, Function.update_of_ne, map_smul,
            lie_smul, smul_lie] }
    (MultilinearMap.compMultilinearMap (β := fun _ : Fin p ↦ Fin 2)
      (N := fun _ _ ↦ TangentSpace J x) pol.1 fun _ ↦ Ω).domDomCongr
      ((Equiv.sigmaEquivProd (Fin p) (Fin 2)).trans
        (finProdFinEquiv.trans (finCongr (Nat.mul_comm p 2))))
  cont := by
    classical
    have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
    have : T2Space (GroupLieAlgebra I G) := inferInstanceAs (T2Space E)
    let _ : NormedAddCommGroup (GroupLieAlgebra I G) := inferInstanceAs (NormedAddCommGroup E)
    let _ : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    have : LieGroup I (minSmoothness ℝ 3) G :=
      LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
    let b := Module.finBasis ℝ (GroupLieAlgebra I G)
    have hpol : Continuous (pol.1 : (Fin p → GroupLieAlgebra I G) → ℝ) := by
      have h (m : Fin p → GroupLieAlgebra I G) : pol.1 m =
          ∑ r : Fin p → Fin (Module.finrank ℝ (GroupLieAlgebra I G)),
            (∏ i, b.coord (r i) (m i)) * pol.1 fun i ↦ b (r i) := by
        conv_lhs => rw [show m = fun i ↦ ∑ j, b.coord j (m i) • b j from
          funext fun i ↦ (b.sum_repr (m i)).symm]
        rw [MultilinearMap.map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [MultilinearMap.map_smul_univ, smul_eq_mul]
      rw [show (pol.1 : (Fin p → GroupLieAlgebra I G) → ℝ) = _ from funext h]
      exact continuous_finsetSum _ fun r _ ↦ (continuous_finsetProd _ fun i _ ↦
        (LinearMap.continuous_of_finiteDimensional _).comp (continuous_apply i)).mul
          continuous_const
    have hbr : Continuous fun q : GroupLieAlgebra I G × GroupLieAlgebra I G ↦ ⁅q.1, q.2⁆ :=
      (LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
        LinearMap.mk₂ ℝ (fun a b : GroupLieAlgebra I G ↦ ⁅a, b⁆) add_lie smul_lie lie_add
          lie_smul)).continuous₂
    have hbr₂ (f g : (Fin (2 * p) → TangentSpace J x) → GroupLieAlgebra I G)
        (hf : Continuous f) (hg : Continuous g) : Continuous fun a ↦ ⁅f a, g a⁆ :=
      hbr.comp (hf.prodMk hg)
    refine hpol.comp (continuous_pi fun i ↦ ?_)
    dsimp only
    exact ((extDerivWithin (formInChart I J Θ x) (range J) (extChartAt J x x)).cont.comp
      (continuous_pi fun j ↦ continuous_apply _)).add (hbr₂ _ _
        ((Θ x).continuous.comp (continuous_apply _)) ((Θ x).continuous.comp (continuous_apply _)))

variable (I J) in
/-- The **Chern–Weil form** `ω(Θ) = ⟨Ω ∧ ⋯ ∧ Ω⟩`, with `p` factors, of a one-form `Θ` with values
in the Lie algebra of a Lie group, for a symmetric invariant form `⟨ ⟩` of degree `p` on the Lie
algebra and the curvature `Ω = dΘ + ½[Θ ∧ Θ]` of `Θ`.  It is the differential form of degree `2p`
whose value at `x` on the tangent vectors `v₀, …, v₂ₚ₋₁` is
`2⁻ᵖ ∑ sign σ ⟨Ω(v_σ(0), v_σ(1)), …, Ω(v_σ(2p-2), v_σ(2p-1))⟩`,
the sum being over all permutations `σ` of the `2p` indices.  For `p = 1` it is `⟨Ω⟩`.

See more: freed-remarks-chern-simons p.29
See more: freed-remarks-chern-simons p.28

Convention: `Θ` may be any one-form on any manifold `X`; for a connection on a principal bundle `X` is the total space, and the form given here is the one to which the source's form on the base pulls back; the wedge product of one-forms is `(α ∧ β)(v, w) = α(v) β(w) - α(w) β(v)`, whence the factor `2⁻ᵖ`; at a point where the chart expression of `Θ` is not differentiable the term `dΘ` of the curvature is `0`. -/
def invariantForms.chernWeilForm [FiniteDimensional ℝ E] {p : ℕ} (pol : invariantForms I G p)
    (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (x : X) :
    TangentSpace J x [⋀^Fin (2 * p)]→L[ℝ] ℝ :=
  { (2 ^ p : ℝ)⁻¹ • MultilinearMap.alternatization (chernWeilProduct I J pol Θ x).1 with
    cont := by
      have h : ⇑(MultilinearMap.alternatization (chernWeilProduct I J pol Θ x).1) =
          ⇑(ContinuousMultilinearMap.alternatization (chernWeilProduct I J pol Θ x)) := by
        rw [← ContinuousMultilinearMap.alternatization_apply_toAlternatingMap]
        rfl
      have hc : Continuous fun v ↦ (2 ^ p : ℝ)⁻¹ •
          MultilinearMap.alternatization (chernWeilProduct I J pol Θ x).1 v := by
        rw [h]
        exact (ContinuousMultilinearMap.alternatization
          (chernWeilProduct I J pol Θ x)).cont.const_smul (2 ^ p : ℝ)⁻¹
      exact hc }

/-- The **Chern–Simons form** `α(Θ₀, Θ₁)` of a pair of one-forms of an affine space `𝒜` of
one-forms with values in the Lie algebra, such as the space of connections of a principal bundle,
for a symmetric invariant form of degree `k + 1`: the integral over the segment `[0, 1]` of the
Chern–Weil form of the tautological form on `[0, 1] × X`, pulled back from `𝒜 × X` by the segment
from `Θ₀` to `Θ₁`.  Its value at `x` on `v₁, …, v₂ₖ₊₁` is the integral over `s ∈ [0, 1]` of the
value of that Chern–Weil form at `(s, x)` on the unit vector of the segment followed by
`v₁, …, v₂ₖ₊₁`.  For `k = 0` and smooth forms it is `⟨Θ₁ - Θ₀⟩`.

See more: freed-remarks-chern-simons p.29
See more: freed-remarks-chern-simons p.30
See more: freed-remarks-chern-simons p.29

Convention: `𝒜` may be any affine space of one-forms on any manifold `X`; for the connections of a principal bundle `X` is the total space, and the form given here is the one to which the source's form on the base pulls back; the segment is `s ↦ (1 - s) Θ₀ + s Θ₁`, with `s` the first coordinate of `[0, 1] × X` and its unit vector in the first slot; wedge products are normalised as for `LieGroup.invariantForms.chernWeilForm`; where the integrand is not integrable the value is `0`. -/
def chernSimonsForm [FiniteDimensional ℝ E] {k : ℕ} (pol : invariantForms I G (k + 1))
    (Θ₀ Θ₁ : 𝒜) (x : X) : TangentSpace J x [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ :=
  (∫ s in (0 : ℝ)..1, ((invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod J) pol
    (universalConnectionSegment Θ₀ Θ₁)
    (s, x)).curryLeft ((1, 0) : ℝ × F)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ F) :
      F [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ)

end LieGroup

namespace PrincipalBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*} [TopologicalSpace M]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [ChartedSpace HM M] [IsManifold IM ∞ M]
  (P : PrincipalBundle.{u} G M) [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

/-- The canonical trivial connection `Θ_Δ` on the pullback `π^*P → P` of a principal bundle
along its own projection, written on `P × G` through `(p, g) ↦ (p, p · g)`: the Maurer–Cartan
form of the factor `G`, whose value at `(p, g)` on `(v, w)` is the left translate of `w` to the
identity of the group.  It vanishes along the diagonal section `p ↦ (p, 1)`. -/
def diagonalConnection (q : P.E × G) : TangentSpace (I'.prod I) q →L[ℝ] GroupLieAlgebra I G :=
  (mfderiv I I (fun h : G ↦ q.2⁻¹ * h) q.2 : E →L[ℝ] E) ∘L ContinuousLinearMap.snd ℝ E' E

variable {I I' P} in
/-- The pullback `π^*Θ` of a one-form `Θ` on the total space of a principal bundle to the
pullback `π^*P → P` of the bundle along its own projection, written on `P × G` through
`(p, g) ↦ (p, p · g)`: the pullback of `Θ` by the action map `(p, g) ↦ p · g`. -/
def pullbackConnection (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G)
    (q : P.E × G) : TangentSpace (I'.prod I) q →L[ℝ] GroupLieAlgebra I G :=
  Θ (op q.2 • q.1) ∘L mfderiv (I'.prod I) I' (fun q : P.E × G ↦ op q.2 • q.1) q

/-- The **Chern–Simons form** `α(Θ)` of a connection `Θ` on a smooth principal `G`-bundle
`π : P → M`, for a symmetric invariant form `⟨ ⟩` of degree `k + 1` on the Lie algebra: the
differential form of degree `2k + 1` on the total space `P` given by `α(Θ) = α(Θ_Δ, π^*Θ)`, the
Chern–Simons form of the pair made of the canonical trivial connection `Θ_Δ` and of the pullback
`π^*Θ`, two connections on the pullback bundle `π^*P → P`, which the diagonal section `Δ`
trivialises.  For `k = 0` it is `⟨Θ⟩`, and for `k = 1` it is `⟨Θ ∧ Ω⟩ - ⅙ ⟨Θ ∧ [Θ ∧ Θ]⟩`, with
`Ω` the curvature of `Θ`.

See more: freed-remarks-chern-simons p.29
See more: freed-remarks-chern-simons p.30
See more: freed-remarks-chern-simons p.29
See more: freed-remarks-chern-simons p.30

Convention: `π^*P` is written as `P × G` through `(p, g) ↦ (p, p · g)`, so that `Δ p = (p, 1)`, `Θ_Δ` is the Maurer–Cartan form of the factor `G` and `π^*Θ` is the pullback of `Θ` by the action map; the form on the base `P` of `π^*P` is read from the form on the total space `P × G` along `Δ`; the segment runs from `Θ_Δ` to `π^*Θ` and is the first factor of `Δ¹ × P`; wedge products are normalised as for `LieGroup.invariantForms.chernWeilForm`; the group may have any number of components. -/
def chernSimonsForm [FiniteDimensional ℝ E]
    {hP : P.IsSmooth IM I I'} {k : ℕ}
    (pol : LieGroup.invariantForms I G (k + 1)) (Θ : P.connections I I' hP) (p : P.E) :
    TangentSpace I' p [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ :=
  (LieGroup.chernSimonsForm (𝒜 := ⊤) pol ⟨P.diagonalConnection I I', AffineSubspace.mem_top _ _ _⟩
    ⟨pullbackConnection Θ.1, AffineSubspace.mem_top _ _ _⟩ (p, 1)).compContinuousLinearMap
      (ContinuousLinearMap.inl ℝ E' E)

end PrincipalBundle
