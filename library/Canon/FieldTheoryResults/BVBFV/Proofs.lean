/-
Proof that perturbed BF theories are gluing-compatible theories on manifolds with boundary.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.ReflectedGaugeFixings
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryClauses
import Canon.Lemmas.StatementNotions.BVBFV.LocalConditions
import Canon.Lemmas.StatementNotions.BVBFV.SymmetricGerm
import Canon.Lemmas.FieldTheoryResults.BVBFV.HiddenFaces
import Canon.Lemmas.FieldTheoryResults.BVBFV.ProductState
import Canon.Lemmas.FieldTheoryResults.BVBFV.Proofs.SameSingularity
import Canon.Lemmas.FieldTheoryResults.BVBFV.Proofs.WithoutConstants
import Canon.Lemmas.FieldTheoryResults.BVBFV.State
import Canon.FieldTheoryResults.BVBFV.Proofs.ExactGluing
import Canon.FieldTheoryResults.BVBFV.Proofs.FramingFactor
import Canon.FieldTheoryResults.BVBFV.Proofs.ModelStates
import Canon.FieldTheoryResults.BVBFV.Proofs.SeamMatching
import Canon.FieldTheoryResults.BVBFV.Proofs.SymmetricChange
import Canon.FieldTheoryResults.BVBFV.Proofs.TwoChanges
import Canon.FieldTheoryResults.BVBFV.Statements

/-!
# Proof that BF and split Chern–Simons theories are theories of Atiyah–Segal type

The clauses on boundary spaces, boundary operators and states, changes of data, disjoint unions and
gluing are put together.

## Main results

* `FieldTheoryResults.BVBFV.bfLikeModel_isAtiyahSegalTheory_proved`
-/

open scoped Manifold ContDiff Topology
open Module QuantisationTheory.BVBFV StatementNotions.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

/-- **The product of two states** is a state of the disjoint union. -/
theorem isSummedState_productState {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : ∀ P : PolarisedManifold n, BFLikeTheory n P.M (1 : ι → ℤ)}
    {S : ∀ P : PolarisedManifold n, Set (ResidualSpace P)} {C : Set (LaurentSeries ℂ)}
    (h : IsBFOrSplitChernSimons (fun P => (V P).toInteraction) S C) {Q R : PolarisedManifold n}
    {W₁ : ResidualSpace Q} {W₂ : ResidualSpace R}
    {ψ₁ : List (W₁.fields ι).Point → LaurentSeries ℂ}
    {ψ₂ : List (W₂.fields ι).Point → LaurentSeries ℂ}
    (h₁ : W₁.IsSummedState (V Q) ψ₁) (h₂ : W₂.IsSummedState (V R) ψ₂) :
    (W₁.disjointUnion W₂).IsSummedState (V (Q.disjointUnion R)) (productState ψ₁ ψ₂) := by
  have key := Union.isNormalisedState_productState (ψ₁ := ψ₁) (ψ₂ := ψ₂) h
    (fun _ b => exists_isRelativeTorsion_of_bases b) (isSummedState_iff.1 h₁)
    (isSummedState_iff.1 h₂)
  exact (isSummedState_iff (W := W₁.disjointUnion W₂) (V := V (Q.disjointUnion R))
    (ψ := productState ψ₁ ψ₂)).2 key

/-- **Propagators with the same singularity** are symmetric up to smooth forms together. -/
theorem isSymmetricUpToSmooth_of_agreeUpToSmooth {n : ℕ} {P : PolarisedManifold n}
    {η η₁ : P.PairForm n} (h : AgreeUpToSmooth η η₁) (h₁ : IsSymmetricUpToSmooth η₁) :
    IsSymmetricUpToSmooth η := by
  obtain ⟨γ, hγ, he⟩ := h.exists_eq_add
  obtain ⟨D, hD, hv⟩ := isSymmetricUpToSmooth_add h₁ hγ
  exact ⟨D, hD, fun x hx w => (hv x hx w).trans (by rw [he x hx, he x.swap hx.symm]; rfl)⟩

/-- **Perturbative BF and split Chern–Simons theories are theories of Atiyah–Segal type.**

Route: the tensor products and pairings of the spaces of boundary states are `boundaryClauses`; the
boundary operator with square zero, and the modified quantum master equation by Stokes on
compactified configuration spaces, are `boundaryOperator_and_summedState_model`; the change of data
and of residual fields is `areEquivalentUpTo_reducedSpace_of_change`, with the framing factors of
`exists_framingFactor_model`, and `StatementNotions.BVBFV.exists_localised` gives the data between two
propagators, without hidden faces between tame ones; disjoint unions are
`isSummedState_productState`; the gluing proposition is `exists_gluingFactor_model`, for the glued
states of `exists_isGluedState`, which `isGraphGluedState_of_isGluedState` expands in graphs.
Departures: the propagators of the pieces are made with a reflection at the seam
(`exists_reflected_gaugeFixings`), and in place of the glued propagator, singular at the seam, their
joined forms are limits of regularised propagators with a width there, to which the master equation
passes (`exists_exactWitness`), up to a constant that is the same for all of them
(`exists_seamFactor`).  On manifolds with boundary constants are conjugations of `Ω`
(`areEquivalentUpTo_of_changeConstants`), which BF theory does not need. -/
theorem bfLikeModel_isAtiyahSegalTheory_proved :
    (∀ (n : ℕ) (ι : Type) [Fintype ι] (N : Type) [TopologicalSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N]
      [CompactSpace N] (o : Manifold.Orientation (𝓡 n) N) (A : Set N),
      1 ≤ n → IsClopen A →
      let H := supportedStates ι Empty A Empty.elim o
      let H' := stateSpace ι Aᶜ Empty Empty.elim (-o)
      (∀ s, IsClopen s → IsDenseTensorProduct (H s) (H sᶜ) (H Set.univ) mul ∧
        ∀ F ∈ H Set.univ, ∃ (f : ℕ → H s) (g : ℕ → H sᶜ), ∀ l e,
          HasSum (fun i => (mul (f i).1 (g i).1 l).coeff e) ((F l).coeff e)) ∧
      ∀ F ∈ H Set.univ, (∀ G ∈ H', ∃! z, IsGaussianPairing o F G z) ∧
        ((∀ G ∈ H', IsGaussianPairing o F G 0) → HasNoPrincipalPart o F)) ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℝ 𝔤],
      let Claims := fun {m : ℕ}
          (V : ∀ P : PolarisedManifold (m + 1), BFLikeTheory (m + 1) P.M (1 : ι → ℤ)) (CS : Prop) =>
        let n := m + 1
        let 𝓜 := PolarisedManifold n
        let 𝓦 : 𝓜 → Type 1 := ResidualSpace
        let Res := fun {P : 𝓜} (W : 𝓦 P) => W.Res
        let 𝓗 := fun {P : 𝓜} (W : 𝓦 P) =>
          List (compositeSpace n P.N ι (Res W) P.aPart W.deg).Point → LaurentSeries ℂ
        let J := 𝓡∂ (n + 1)
        let I := J.prod J
        let X := fun P : 𝓜 => P.M
        let Form := fun (k : ℕ) (P : 𝓜) => (x : X P × X P) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ
        let Coh := fun {P : 𝓜} {g : GaugeFixing P} (c : ResidualBases g) =>
          (ResidualSpace.ofBases c : 𝓦 P)
        let H := fun P : 𝓜 =>
          supportedStates ι Empty P.aPart Empty.elim P.boundaryOrientation
        let η : ∀ {P : 𝓜}, 𝓦 P → Form n P := fun W => W.propagator
        let Agree := fun {P : 𝓜} (s : Set (X P)) (θ κ : Form n P) =>
          ∃ U ∈ 𝓝ˢ s, ∃ γ : Form n P, Manifold.IsSmoothForm I γ ∧
            ∀ x ∈ U ×ˢ U, x.1 ≠ x.2 → θ x = κ x + γ x
        let Tame := fun P : 𝓜 => {W : 𝓦 P | CS → ∃ k : Form n P, AreTSymmetric (η W) k ∧
          ∀ x, J.IsInteriorPoint x → Agree {x} (η W) k}
        let Hidden := fun {P : 𝓜} (W : 𝓦 P) => ∀ (j : ℕ) (E : Fin (j + 3) → Fin (j + 3) → ℕ)
          (w : List (ι ⊕ ι)) (place : Fin w.length → Fin (j + 3)) (x : X P) (q : ℕ)
          (v : Fin q → TangentSpace J x), W.bulkFace (V P) (j := j + 1) E w place x v = 0
        let Joined := fun {P : 𝓜} (s : 𝓦 P → Prop) (W W' : 𝓦 P) =>
          ∃ θ : Form m P, IsSmoothOnTwoPoints P θ ∧
            Agree Set.univ (η W') (η W + Manifold.extDeriv I θ) ∧
            ∀ f : X P → ℝ, ContMDiff J 𝓘(ℝ) ∞ f →
              ∃ U, s U ∧ η U = η W + Manifold.extDeriv I fun x => f x.1 • θ x
        let Related := fun {P : 𝓜} (W U : 𝓦 P) => W ∈ Tame P ∧ U ∈ Tame P ∨ Joined Hidden W U
        let State := fun {P : 𝓜} (W : 𝓦 P) (ψ : 𝓗 W) => W.IsSummedState (V P) ψ
        let Push := fun {P : 𝓜} (W W' : 𝓦 P) (M : Bool → Res W' → Res W → ℝ)
            (φ : 𝓗 W') =>
          ∃ L : Submodule ℝ (Bool × ι × Res W → ℝ), W.IsPushforwardState (V P) W' M L φ
        let One := {z : LaurentSeries ℂ | z = 1 ∨ CS ∧ 0 < (z - 1).order}
        let Equiv := fun {P : 𝓜} (W W' : 𝓦 P) (z : LaurentSeries ℂ) (φ : 𝓗 W') =>
          ∃ ψ : 𝓗 W', State W' ψ ∧ AreEquivalentBy (V P) W W'
            (⨅ _ : ¬CS, excessRaising P ι W'.deg) φ (z • ψ)
        let Exact := fun {P : 𝓜} (W : 𝓦 P) (χ : 𝓗 W) =>
          ∃ ξ ∈ boundedOrderStates ι (Res W) P.aPart W.deg P.boundaryOrientation,
            HasDegree (-1) ξ ∧ IsFormalImage (W.masterOperator (V P)) ξ χ
        let Pull := fun {Y P : 𝓜} (k : 𝓦 P) (f g : X Y → X P) =>
          (fun x => (η k (Prod.map f g x)).compContinuousLinearMap
            (mfderiv I I (Prod.map f g) x) : Form n Y)
        let Near := fun {Y P : 𝓜} (k : 𝓦 P) (σ : Set (X P)) (f : X Y → X P)
            (a b : X P → X P) =>
          {U ∈ Tame Y | Agree (f ⁻¹' σ) (η U) (Pull k f f - Pull k (a ∘ f) (b ∘ f))}
        ∃ F : ∀ P : 𝓜, 𝓦 P → LaurentSeries ℂ,
        let Reached := fun {P : 𝓜} (T : Set (𝓦 P)) => ∀ W : 𝓦 P, ∀ W₀ ∈ Tame P, Related W W₀ →
          ∃ U ∈ T, U.differential = 0 ∧ ∃ M φ, Push W U M φ ∧ Equiv W U (F P U / F P W) φ
        (∀ P : 𝓜, (Tame P).Nonempty ∧ (V P).IsUnimodular ∧
          (∀ W U : 𝓦 P, Joined ⊤ W U ∧
            F P W ∈ One ∧ (Agree Set.univ (η W) (η U) → F P W = F P U)) ∧
          ∀ W : 𝓦 P, (W ∈ Tame P ∨ Hidden W →
            IsCoboundaryOperator (W.boundaryOperator (V P)) (H P Set.univ) ∧
            (∀ s, IsClopen s → ∃ (Ω₁ : Module.End _ (H P s)) (Ω₂ : Module.End _ (H P sᶜ)),
              IsTensorProductDifferential (W.boundaryOperator (V P)) Ω₁ Ω₂) ∧
            Exists (State W) ∧ ∀ ψ : 𝓗 W, State W ψ → W.IsClosedState (V P) ψ) ∧
          ∀ (W' : 𝓦 P) (M : Bool → Res W' → Res W → ℝ), IsResidualReduction W W' M →
            Exists (Push W W' M) ∧
              (Related W W' → ∀ φ, Push W W' M φ → Equiv W W' (F P W' / F P W) φ ∧
                (Agree Set.univ (η W') (η W) → ∀ ψ, State W' ψ → Exact W' (ψ - φ)))) ∧
        ∀ Q R : 𝓜,
          (∀ (W₁ : 𝓦 Q) (W₂ : 𝓦 R) (ψ₁ : 𝓗 W₁) (ψ₂ : 𝓗 W₂), State W₁ ψ₁ → State W₂ ψ₂ →
            State (W₁.disjointUnion W₂) (productState ψ₁ ψ₂)) ∧
          ∀ (P : 𝓜) (G : BoundaryGluing Q R P), ∃ (σ : Set (X P)) (k : 𝓦 P) (r : X P → X P)
              (T₁ : Set (𝓦 Q)) (T₂ : Set (𝓦 R)) (E : 𝓦 Q → 𝓦 R → LaurentSeries ℂ),
            σ = Set.range G.seam ∧ T₁ = Near k σ (G.fold ∘ Sum.inl) id r ∧
            T₂ = Near k σ (G.fold ∘ Sum.inr) r id ∧
            (∀ᶠ x in 𝓝ˢ σ, ContMDiffAt J J ∞ r x ∧ r (r x) = x ∧ (r x = x ↔ x ∈ σ)) ∧
            (∀ (U₁ W₁ : 𝓦 Q) (U₂ W₂ : 𝓦 R), E U₁ U₂ ∈ One ∧ (Agree Set.univ (η U₁) (η W₁) →
              Agree Set.univ (η U₂) (η W₂) → E U₁ U₂ = E W₁ W₂)) ∧ Reached T₁ ∧ Reached T₂ ∧
            ∀ (g : GaugeFixing P) (c : ResidualBases g), (Coh c ∈ Tame P → Reached {Coh c}) ∧
              ∀ U₁ ∈ T₁, ∀ U₂ ∈ T₂, (∃ φ : 𝓗 (Coh c), IsGluedState G c (V Q) (V R) U₁ U₂ φ) ∧
                ((∀ W ∈ Tame P, Related W (Coh c)) →
                  ∀ φ : 𝓗 (Coh c), IsGluedState G c (V Q) (V R) U₁ U₂ φ →
                    ∃ W ∈ Tame P, Equiv W (Coh c) (E U₁ U₂ * F P (Coh c)) φ)
      (∀ (m : ℕ) (b : Basis ι ℝ 𝔤),
        (∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0) →
        Claims (fun P : PolarisedManifold (m + 1) => BFLikeTheory.bf (m + 1) P.M b) False) ∧
      ∀ (B : LinearMap.BilinForm ℝ 𝔤) (e : Basis (ι ⊕ ι) ℝ 𝔤) (hB : B.lieInvariant 𝔤)
        (he : LinearMap.BilinForm.toMatrix e B = Matrix.fromBlocks 0 1 1 0),
        (∀ x : 𝔤, ∑ i, e.repr ⁅x, e (Sum.inl i)⁆ (Sum.inl i) = 0) →
        Claims (fun P : PolarisedManifold 2 => BFLikeTheory.splitChernSimons P.M B e hB he) True := by
  refine ⟨fun n ι _ N _ _ _ _ _ o A hn hA => ⟨(boundaryClauses hn hA o).1, fun F hF => ?_⟩,
    fun ι _ hd 𝔤 _ _ => ?_⟩
  · obtain ⟨h, hz⟩ := (boundaryClauses hn hA o).2 F hF
    exact ⟨h, fun h₀ => hz fun G hG _ hG' => (h G hG).unique hG' (h₀ G hG)⟩
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  intro Claims
  have key : ∀ (m : ℕ)
      (V : ∀ P : PolarisedManifold (m + 1), BFLikeTheory (m + 1) P.M (1 : ι → ℤ)) (CS : Prop)
      (C : Set (LaurentSeries ℂ)) (S : ∀ P : PolarisedManifold (m + 1), Set (ResidualSpace P)),
      IsBFOrSplitChernSimons (fun P => (V P).toInteraction) S C →
      (∀ P W, W ∈ S P ↔ (CS → IsSymmetricUpToSmooth W.propagator)) →
      (C = signConstants ∨ CS) → (¬CS → ∀ P, HasMoreA (V P).field) → Claims V CS := by
    intro m V CS C S h hsym hC hA
    have hV := isUnimodular_of_isBFOrSplitChernSimons h
    have h3 := three_le_arity_of_isBFOrSplitChernSimons h
    unfold Claims
    intro n 𝓜 𝓦 Res 𝓗 J I X Form Coh H η Agree Tame Hidden Joined Related State Push One
      Equiv Exact Pull Near
    have hS : ∀ P W, W ∈ S P ↔ W ∈ Tame P := fun P W => (hsym P W).trans
      (forall_congr' fun _ => StatementNotions.isSymmetricUpToSmooth_iff W.smooth_propagator)
    have hmem : ∀ {P : 𝓜} {W : 𝓦 P}, IsSymmetricUpToSmooth (η W) → W ∈ Tame P :=
      fun {P W} hW => (hS P W).1 ((hsym P W).2 fun _ => hW)
    have hZ : ∀ z ∈ framingConstants, z.coeff 0 = 1 → (C = signConstants → z = 1) → z ∈ One :=
      fun z hz hz₁ hone => hC.elim (fun h => Or.inl (hone h)) fun h => (eq_one_or_order_sub_one_pos
        (ne_zero_and_order_eq_zero hz).2 hz₁).imp_right fun hz => ⟨h, hz⟩
    have hV' : ∀ P, (V P).IsUnimodular := fun P => (V P).isUnimodular_toInteraction.1 (hV P)
    have hfaces : ∀ {P : 𝓜} {W : 𝓦 P}, Hidden W →
        HiddenFacesVanish (V P).toInteraction W.gaugeData := fun {P W} hW =>
      W.hiddenFacesVanish_of_bulkFace (Nat.le_add_left 1 m) (hV' P) hW
    have hState : ∀ {P : 𝓜} {W : 𝓦 P} {ψ : 𝓗 W},
        State W ψ ↔ IsNormalisedState (V P).toInteraction W ψ := isSummedState_iff
    have hEquiv : ∀ {P : 𝓜} {W W' : 𝓦 P} {z : LaurentSeries ℂ} {φ : 𝓗 W'},
        (∃ ψ, IsNormalisedState (V P).toInteraction W' ψ ∧
          AreEquivalentUpTo (V P).toInteraction W.propagator W' {z} φ ψ) → Equiv W W' z φ :=
      fun {P _ W' _ _} ⟨ψ, hψ, _, ⟨rfl, _⟩, h⟩ => by
        have hle : (⨅ _ : HasMoreA (V P).field, excessRaising P ι W'.deg) ≤
            ⨅ _ : ¬CS, excessRaising P ι W'.deg := le_iInf fun hc => iInf_le _ (hA hc P)
        obtain ⟨Ω, τ, Ψ, χ, h₀, h₁, hp, hφ, hψ', ht⟩ := h.areEquivalentBy
        exact ⟨ψ, hState.2 hψ, Ω, τ, Ψ, χ, h₀, h₁, hp, hφ, hψ', fun t h =>
          hle (ht t h)⟩
    choose F hF hpush using exists_framingFactor_model h
    have hjoin : ∀ {P : 𝓜} (W W' : 𝓦 P), ∃ s, Joined s W W' ∧
        (W ∈ S P → W' ∈ S P → ∀ U, s U → Hidden U) := fun {P} W W' => by
      obtain ⟨θ, hθ, hη, hloc⟩ := exists_localised h W W'
      exact ⟨fun U => W ∈ S P → W' ∈ S P →
          HiddenFacesVanishBeyondTwo (V P).toInteraction U.gaugeData, ⟨θ, hθ, hη, hloc⟩,
        fun hW hW' U hU =>
          (U.hiddenFacesVanishBeyondTwo_iff_bulkFace (V P)).1 (hU hW hW')⟩
    have hmono : ∀ {P : 𝓜} {W W' : 𝓦 P} {s t : 𝓦 P → Prop}, Joined s W W' → (∀ U, s U → t U) →
        Joined t W W' := fun ⟨θ, hθ, hη, hloc⟩ hst =>
      ⟨θ, hθ, hη, fun f hf => (hloc f hf).imp fun U hU => ⟨hst U hU.1, hU.2⟩⟩
    have htame : ∀ {P : 𝓜} {W W' : 𝓦 P}, W ∈ S P → W' ∈ S P → Joined Hidden W W' :=
      fun {P W W'} hW hW' => (hjoin W W').elim fun s hs => hmono hs.1 (hs.2 hW hW')
    have hfree : ∀ {P : 𝓜} {W W' : 𝓦 P}, Related W W' →
        HiddenFacesVanish (V P).toInteraction W.gaugeData ∧
          HiddenFacesVanish (V P).toInteraction W'.gaugeData ∧
            ChangesTo (V P).toInteraction W (η W') := by
      intro P W W' hW
      obtain ⟨θ, hθ, hη, hloc⟩ : Joined Hidden W W' :=
        hW.elim (fun h => htame ((hS P W).2 h.1) ((hS P W').2 h.2)) id
      have hloc' := fun f hf => (hloc f hf).imp fun U hU => And.imp_left hfaces hU
      have hend : ∀ (r : ℝ) (U : 𝓦 P), AgreeUpToSmooth (η U) (η W + r • Manifold.extDeriv I θ) →
          HiddenFacesVanish (V P).toInteraction U.gaugeData := fun r U hU => by
        obtain ⟨U', hgood, hU'⟩ := hloc' (fun _ => r) contMDiff_const
        refine hiddenFacesVanish_of_agree h hgood ?_
        rwa [show U'.propagator = η W + r • Manifold.extDeriv I θ from
          hU'.trans (congrArg (η W + ·) (Manifold.extDeriv_smul r θ))]
      refine ⟨hend 0 W ?_, hend 1 W' ?_, θ, hθ,
        vanishesOnParts_of_localised hθ fun f hf => (hloc f hf).imp fun _ h => h.2,
        localFacesVanish_of_exists hloc', hη⟩
      · rw [zero_smul, add_zero]
        exact .refl _
      · rwa [one_smul]
    have hexists : ∀ {P : 𝓜} {W W' : 𝓦 P} {M : Bool → Res W' → Res W → ℝ},
        IsResidualReduction W W' M → Exists (Push W W' M) := fun {P _ _ _} hM =>
      (exists_isPushforwardState (fun _ b => exists_isRelativeTorsion_of_bases b)
        (V P).toInteraction (h3 P) hM).imp fun φ hφ => isPushforwardState_iff.2 hφ
    have hreach : ∀ {P : 𝓜} {g : GaugeFixing P} (c : ResidualBases g), Coh c ∈ Tame P →
        ∀ W : 𝓦 P, ∀ W₀ ∈ Tame P, Related W W₀ → ∃ M φ, Push W (Coh c) M φ ∧
          Equiv W (Coh c) (F P (Coh c) / F P W) φ := fun {P g} c hc W W₀ hW₀ hW => by
      obtain ⟨M, hM⟩ := exists_isResidualReduction_ofBases W c
      obtain ⟨φ, hφ⟩ := hexists hM
      refine ⟨M, φ, hφ, hEquiv (exists_areEquivalentUpTo_of_changes h (fun W => (hF P W).1)
        (hpush P) (hfree hW).1 (hfree (Or.inl ⟨hc, hc⟩)).1 (hfree hW).2.2
        (hfree (Or.inl ⟨hc, hW₀⟩)).2.2 (fun R hR => (hfree (Or.inl ⟨?_, hc⟩)).2.2)
        (isPushforwardState_iff.1 hφ))⟩
      exact (hS P R).1 ((hsym P R).2 fun hCS =>
        isSymmetricUpToSmooth_of_agreeUpToSmooth hR ((hsym P W₀).1 ((hS P W₀).2 hW₀) hCS))
    refine ⟨F, fun P => ⟨?_, hV' P, fun W U => ⟨?_, hZ _ (hF P W).1 (hF P W).2.1 fun hP =>
            (hF P W).2.2.1 (Or.inl hP), (hF P W).2.2.2 U⟩,
        fun W => ⟨fun hW => ?_, fun W' M hM => ⟨hexists hM, fun hW φ hφ =>
          ⟨hEquiv (hpush P W W' M φ (hfree hW).1 (hfree hW).2.1 (hfree hW).2.2
            (isPushforwardState_iff.1 hφ)), fun ⟨U, hU, γ, hγ, he⟩ ψ hψ => by
              rw [nhdsSet_univ, Filter.mem_top] at hU
              subst hU
              obtain ⟨ξ, hξ, hd, hx⟩ := isExactState_pushforward_of_smooth h (hfree hW).1
                (hfree hW).2.1 hγ (fun x hx => he x ⟨trivial, trivial⟩ hx)
                (isPushforwardState_iff.1 hφ) (hState.1 hψ)
              exact ⟨ξ, hξ, hd, (isFormalImage_masterOperator_iff_master hξ.1.1).2 hx⟩⟩⟩⟩⟩,
      fun Q R => ⟨fun _ _ _ _ => isSummedState_productState h, fun P G => ?_⟩⟩
    · exact (exists_isSymmetricUpToSmooth_propagator P).imp fun _ => hmem
    · obtain ⟨s, hs, -⟩ := hjoin W U
      exact hmono hs fun _ _ => trivial
    · exact boundaryOperator_and_summedState_model h W
        (hW.elim (fun hW => (hfree (Or.inl ⟨hW, hW⟩)).1) hfaces)
    · obtain ⟨k, -, r, hr, ⟨g₁, hg₁, hU₁⟩, ⟨g₂, hg₂, hU₂⟩, hI⟩ := exists_reflected_gaugeFixings G
      obtain ⟨E, hE, hglue⟩ := exists_gluingFactor_model (G := G) (R := fun g₁ g₂ => _ ∧ _) h
        (fun hne => (hI hne).imp fun K hK g₁ g₂ hR => hK g₁ g₂ hR.1 hR.2) (hF P)
      obtain ⟨d⟩ := nonempty_residualBases k
      obtain ⟨d₁⟩ := nonempty_residualBases g₁
      obtain ⟨d₂⟩ := nonempty_residualBases g₂
      have hr' := hr.mono fun _ h => h.1
      have hid : ∀ᶠ x in 𝓝ˢ (Set.range G.seam), ContMDiffAt J J ∞ (id : X P → X P) x :=
        Filter.Eventually.of_forall fun _ => contMDiffAt_id
      obtain ⟨O₁, hO₁, e₁⟩ :=
        exists_mem_nhdsSet_pullPair (b := r) G.contMDiff_fold_inl hid hr' k.propagator
      obtain ⟨O₂, hO₂, e₂⟩ :=
        exists_mem_nhdsSet_pullPair (a := r) G.contMDiff_fold_inr hr' hid k.propagator
      rw [← preimage_seam_fst] at hU₁
      rw [← preimage_seam_snd] at hU₂
      refine ⟨_, Coh d, r, _, _, E, rfl, rfl, rfl, hr, fun U₁ W₁ U₂ W₂ =>
          ⟨hZ _ (hE U₁ U₂).1 (hE U₁ U₂).2.1 fun hP => (hE U₁ U₂).2.2.1 (Or.inl hP),
            (hE U₁ U₂).2.2.2 W₁ W₂⟩,
        fun W W₀ hW₀ hW => ⟨Coh d₁, ⟨hmem hg₁, exists_smooth_sub_congr hO₁
          (fun x hx => (e₁ x hx).symm) hU₁⟩, rfl, hreach d₁ (hmem hg₁) W W₀ hW₀ hW⟩,
        fun W W₀ hW₀ hW => ⟨Coh d₂, ⟨hmem hg₂, exists_smooth_sub_congr hO₂
          (fun x hx => (e₂ x hx).symm) hU₂⟩, rfl, hreach d₂ (hmem hg₂) W W₀ hW₀ hW⟩,
        fun g c => ⟨fun hc W W₀ hW₀ hW => ⟨Coh c, rfl, rfl, hreach c hc W W₀ hW₀ hW⟩,
          fun U₁ h₁ U₂ h₂ => ⟨exists_isGluedState m.succ_ne_zero hV h3 U₁ U₂ c,
            fun hc φ hφ => ?_⟩⟩⟩
      obtain ⟨κ, hκ⟩ := exists_isTorsionFactor (fun _ b => exists_isRelativeTorsion_of_bases b)
        (Coh c) g ι
      obtain ⟨W, hW, hφ'⟩ := hglue U₁ ((hS Q _).2 h₁.1) U₂ ((hS R _).2 h₂.1)
        (fun g₁ g₂ hg₁ hg₂ => ⟨preimage_seam_fst G ▸
            exists_smooth_sub_congr hO₁ e₁ (exists_smooth_sub_add hg₁ h₁.2),
          preimage_seam_snd G ▸
            exists_smooth_sub_congr hO₂ e₂ (exists_smooth_sub_add hg₂ h₂.2)⟩)
        (fun W hW M φ => (hfree (hc W ((hS P W).1 hW))).elim fun h₀ h₁ =>
          hpush P W (Coh c) M φ h₀ h₁.1 h₁.2) hκ
        (isGraphGluedState_of_isGluedState m.succ_ne_zero hV hφ hκ)
      exact ⟨W, (hS P W).1 hW, hEquiv hφ'⟩
  refine ⟨fun m b htr => key m _ False signConstants _ (.bf (Nat.le_add_left 1 m) b htr)
    (fun P W => ⟨fun _ h => h.elim, fun _ => trivial⟩) (Or.inl rfl)
    fun _ _ => hasMoreA_bf b, fun B e hB he htr => ?_⟩
  have he' : ∀ i j, B (e i) (e j) = Matrix.fromBlocks (0 : Matrix ι ι ℝ) 1 1 0 i j :=
    fun i j => by rw [← he, LinearMap.BilinForm.toMatrix_apply]
  have hsymm : ∀ x y, B x y = B y x := LinearMap.BilinForm.isSymm_def.1
    ((LinearMap.BilinForm.isSymm_iff_basis e).2 fun i j => by
      rw [he', he']
      rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply, eq_comm])
  refine key 1 _ True framingConstants _ (.splitChernSimons B e (fun x y z => ⟨hsymm x y, ?_⟩)
    (fun i j => ⟨by simp [he'], by simp [he'], by simp [he', Matrix.one_apply]⟩) fun x => ?_)
    (fun P W => ⟨fun h _ => h, fun h => h trivial⟩) (Or.inr trivial) fun h => (h trivial).elim
  · rw [← lie_skew, map_neg, LinearMap.neg_apply, hB, neg_neg]
  · rw [LinearMap.trace_eq_matrix_trace ℝ e, Matrix.trace, Fintype.sum_sum_type]
    simpa [LinearMap.toMatrix_apply] using htr x

end FieldTheoryResults.BVBFV
