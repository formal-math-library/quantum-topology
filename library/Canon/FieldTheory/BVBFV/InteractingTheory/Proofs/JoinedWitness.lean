/-
The pushforward of a state in the coordinates of two pieces.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.ReducedWitness
import Canon.Lemmas.StatementNotions.BVBFV.WitnessState

/-!
# The witness of gluing from joined forms

Let forms on the glued manifold be given in the coordinates of both pieces.  The pushforward of the
exponential of the seam times their state is the state of combined forms up to an exact term.
Where these are a constant times the state of the reduced space up to exact terms, the pushforward
is that constant times the sum over graphs of a gauge fixing of the glued manifold.

## Main results

* `QuantisationTheory.BVBFV.exists_fixing_of_joinedForms`
-/

open scoped Manifold ContDiff Classical
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {ι : Type} [Fintype ι] [Nonempty ι] {U : ResidualSpace P}
  {σ : U.Res ≃ c₁.gaugeData.Res ⊕ c₂.gaugeData.Res}
  {hσ : ∀ r, U.deg r = joinedDegree c₁ c₂ (σ r)}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : P.PairForm n}
  {chi0 : (r : U.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (U.deg r)]→L[ℝ] ℝ}
  {chiDual0 : (r : U.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - U.deg r)]→L[ℝ] ℝ}
  {gf : GaugeFixing P} {c : ResidualBases gf} {V : Interaction n P.M ι}

/-- **The pushforward through joined forms is the state of a gauge fixing** of the glued manifold,
times a constant and up to an exact term, where the combined forms give the state of the reduced
space in that way. -/
theorem exists_fixing_of_joinedForms (hn : n ≠ 0) (hV : V.IsUnimodular)
    (hconv : FeynmanStateConverges V (joinedData c₁ c₂ G chi chiDual eta) P.orientation
      P.boundaryOrientation)
    (hD : ∀ r s, U.differential r s = chiDifferential G c₁ c₂ (σ r) (σ s))
    (hA₁ : ∀ k x (v : Fin (U.deg (σ.symm (Sum.inl k))) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl)
          (U.chi (σ.symm (Sum.inl k))).1 x v =
        c₁.gaugeData.chi k x (v ∘ Fin.cast (by simp [hσ, joinedDegree])))
    (hA₀ : ∀ k, Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl)
          (U.chi (σ.symm (Sum.inr k))).1 = 0)
    (hA₂ : ∀ k x (v : Fin (U.deg (σ.symm (Sum.inr k))) → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr)
          (U.chi (σ.symm (Sum.inr k))).1 x v =
        c₂.gaugeData.chi k x (v ∘ Fin.cast (by simp [hσ, joinedDegree])))
    (hchi : ∀ r x (v : Fin (U.deg r) → EuclideanSpace ℝ (Fin (n + 1))),
      chi0 r x v = chi (σ r) x (v ∘ Fin.cast (hσ r).symm))
    (hchiDual : ∀ r x (v : Fin (n + 1 - U.deg r) → EuclideanSpace ℝ (Fin (n + 1))),
      chiDual0 r x v = chiDual (σ r) x (v ∘ Fin.cast (by rw [hσ r])))
    (hmaster : feynmanMaster V U (comap (pairCoordinates G c₁ c₂ U σ hσ)
      (feynmanState V (joinedData c₁ c₂ G chi chiDual eta) P.orientation
        P.boundaryOrientation)) = 0)
    {S : Set (GaugeFixing P)} {z : StateRing}
    (hS : ∀ (M : Bool → c.gaugeData.Res → U.Res → ℝ) (K : U.Res → U.Res → ℝ)
      (hM : IsResidualReduction U (ResidualSpace.ofBases c) M)
      (hK : IsReducedKernel U (ResidualSpace.ofBases c) M K),
      GluedState.reducedFixing hM hK ∈ S)
    (hreduced : ∀ (M : Bool → c.gaugeData.Res → U.Res → ℝ) (K : U.Res → U.Res → ℝ)
      (hM : IsResidualReduction U (ResidualSpace.ofBases c) M)
      (hK : IsReducedKernel U (ResidualSpace.ofBases c) M K) (μ : P.PairForm n)
      (χ : (t : c.gaugeData.Res) → (x : P.M) →
        TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (c.gaugeData.deg t)]→L[ℝ] ℝ)
      (χ' : (t : c.gaugeData.Res) → (x : P.M) →
        TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - c.gaugeData.deg t)]→L[ℝ] ℝ),
      (∀ t x (v : Fin (c.gaugeData.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
        χ t x v = ∑ r, if h : U.deg r = c.gaugeData.deg t then
          M true t r * chi0 r x (v ∘ Fin.cast h) else 0) →
      (∀ t x (v : Fin (n + 1 - c.gaugeData.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
        χ' t x v = ∑ r, if h : U.deg r = c.gaugeData.deg t then
          M false t r * chiDual0 r x (v ∘ Fin.cast (by rw [h])) else 0) →
      (∀ (p : P.M × P.M)
          (u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))),
        μ p u = ∑ s : NeighbourPair U, K s.1.1 s.1.2 * (-1) ^ (U.deg s.1.1 + 1) *
          _root_.BVBFV.crossValue (chi0 s.1.1 p.1) (chiDual0 s.1.2 p.2) u) →
      ∃ ξ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing,
        IsWordSymmetric c.gaugeData ξ ∧ HasDegree (-1) ξ ∧
        ∀ l, masterOperator V { c.gaugeData with eta := U.propagator } P.boundaryOrientation ξ l =
          feynmanState V ((ResidualSpace.ofBases c).gaugeData.withForms (eta + μ) χ χ')
              P.orientation P.boundaryOrientation l -
            z * feynmanState V (reducedSpace hM hK).gaugeData P.orientation
              P.boundaryOrientation l)
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}
    (hΨ : IsResidualPushforward G c₁ c₂ c (mul (exp (seamQuadratic G c₁ c₂))
      (feynmanState V (joinedData c₁ c₂ G chi chiDual eta) P.orientation P.boundaryOrientation))
        Ψ₀) :
    ∃ g' ∈ S, ∃ ξ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing,
      IsWordSymmetric c.gaugeData ξ ∧ HasDegree (-1) ξ ∧
      masterOperator V { c.gaugeData with eta := g'.propagator } P.boundaryOrientation ξ =
        HSub.hSub (α := List (c.gaugeData.variables ι).Point → StateRing)
          (β := List (c.gaugeData.variables ι).Point → StateRing) Ψ₀
          (z • feynmanState V (transportedBases c g').gaugeData P.orientation
            P.boundaryOrientation) := by
  obtain ⟨M, K, χ, χ', μ, hM, hK, hχ, hχ', hμ, -, ξ₁, hξ₁, hd₁, hw₁, h₁⟩ :=
    StatementNotions.BVBFV.exists_primitive_feynmanState_of_witness (c := c) (hσ := hσ) hn hV hconv
      hD hA₁ hA₀ hA₂ hchi hchiDual hmaster hΨ
  obtain ⟨ξ₂, hξ₂, hw₂, hd₂, h₂⟩ := hreduced M K hM hK μ χ χ' hχ hχ' hμ
  obtain ⟨ξ, hξ, hw, hd, he⟩ :=
    exists_primitive_reducedFixing hM hK hn hξ₁ hw₁ hd₁ hξ₂ hw₂ hd₂ h₁ h₂
  exact ⟨_, hS M K hM hK, ξ, hξ, hw, hd, he⟩

end QuantisationTheory.BVBFV

end
