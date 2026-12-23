/-
Changes of data without constants.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.ReflectedGaugeFixings
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualTensor
import Canon.Lemmas.StatementNotions.BVBFV.LocalConditions
import Canon.Lemmas.StatementNotions.BVBFV.LocalFaces
import Canon.Lemmas.FieldTheoryResults.BVBFV.State
import Canon.Lemmas.FieldTheoryResults.BVBFV.UnitFunctional
import Canon.FieldTheoryResults.BVBFV.Proofs.ExactGluing
import Canon.FieldTheoryResults.BVBFV.Proofs.FramingFactor
import Canon.FieldTheoryResults.BVBFV.Proofs.SeamMatching
import Canon.FieldTheoryResults.BVBFV.Proofs.SymmetricChange

/-!
# Changes of data without constants

On manifolds with boundary constants are conjugations of the boundary operator.  In BF theory the
changes of data and the gluing need none of them: their operators raise the number of letters `𝔸`
over that of letters `𝔹`, which no constant but zero does.

## Main definitions

* `StatementNotions.BVBFV.IsCompatibleAtSeam`: data of a piece made with a reflection at the seam.

## Main results

* `StatementNotions.BVBFV.smul_one_mem_excessRaising_iff`: constants do not raise the excess.
* `StatementNotions.BVBFV.exists_areEquivalentBy_pushforward_bf`: **pushforwards in BF theory.**
* `StatementNotions.BVBFV.exists_areEquivalentBy_glued_bf`: **gluing in BF theory.**
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

/-- **Constants do not raise the excess**, except for zero. -/
theorem smul_one_mem_excessRaising_iff {n : ℕ} {P : PolarisedManifold n} {ι ρ : Type}
    {deg : ρ → ℕ} {z : LaurentSeries ℂ} :
    z • (1 : StateOperator P ι deg) ∈ excessRaising P ι deg ↔ z = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]; exact zero_mem _⟩
  have hone : (one : List (compositeSpace n P.N ι ρ P.aPart deg).Point → LaurentSeries ℂ) ∈
      stateSpace ι P.aPart ρ deg P.boundaryOrientation := by
    rw [← IntervalWitness.comap_one fieldProjection, ← one_mul' (comap _ _)]
    refine withResidual_mem_stateSpace one_mem (fun l ⟨x, hx, _⟩ => ?_) one_mem_stateSpace
    exact if_neg (List.length_pos_of_mem hx).ne'
  refine (mul_one z).symm.trans (h 0 ⟨one, hone, 0, fun l e he => ?_⟩ (fun l hl => ?_) [] le_rfl)
  · rcases l with _ | ⟨x, l⟩
    · exact (HahnSeries.coeff_one).trans (if_neg fun h => by simp [h, listWeight] at he)
    · rfl
  · rcases l with _ | ⟨x, l⟩
    · exact absurd hl (lt_irrefl _)
    · rfl

section Seam

variable {n : ℕ} {Q P : PolarisedManifold n}

/-- The data `U` of a piece are **compatible with the seam** `s`: near it their propagator is, up to
a smooth form, `η (x, y) - η (a x, b y)`, where `η` is the propagator of the data `k` of the whole
and `f` maps the piece to the whole. -/
def IsCompatibleAtSeam (s : Set P.M) (k : ResidualSpace P) (f : Q.M → P.M) (a b : P.M → P.M)
    (U : ResidualSpace Q) : Prop :=
  ∃ O ∈ 𝓝ˢ (f ⁻¹' s), ∃ γ : Q.PairForm n,
    Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧ ∀ x ∈ O ×ˢ O, x.1 ≠ x.2 →
      U.propagator x =
        (pullPair f f k.propagator - pullPair (a ∘ f) (b ∘ f) k.propagator) x + γ x

end Seam

section Models

variable {m : ℕ} {ι : Type} [Fintype ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (b : Basis ι ℝ 𝔤)
  {Q R P : PolarisedManifold (m + 1)} {W W' : ResidualSpace P}

/-- Every vertex of BF theory has two `A` and one `B`. -/
theorem hasMoreA_bf : HasMoreA (BFLikeTheory.bf (m + 1) P.M b).field := fun v => by
  have h : vertexExcess ((BFLikeTheory.bf (m + 1) P.M b).field v) = 1 :=
    (Fin.sum_univ_three (M := ℤ) _).trans rfl
  exact h.symm ▸ one_pos

/-- Changes of states of BF theory are equivalences by operators that raise the excess. -/
theorem areEquivalentBy_of_areEquivalentUpTo
    {φ ψ : List (W'.gaugeData.variables ι).Point → LaurentSeries ℂ} {z : LaurentSeries ℂ}
    (hz : z = 1) (h : AreEquivalentUpTo (BFLikeTheory.bf (m + 1) P.M b).toInteraction W.propagator
      W' {z} φ ψ) :
    AreEquivalentBy (BFLikeTheory.bf (m + 1) P.M b) W W' (excessRaising P ι W'.deg) φ ψ := by
  subst hz
  have h' := ((areEquivalentUpTo_singleton one_mem_framingConstants).1 h).areEquivalentBy
  rwa [one_smul, iInf_pos (hasMoreA_bf b)] at h'

variable (htr : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0)

include htr

/-- BF theory is the first of the two models. -/
theorem isBFOrSplitChernSimons_bf : IsBFOrSplitChernSimons
    (fun P : PolarisedManifold (m + 1) => (BFLikeTheory.bf (m + 1) P.M b).toInteraction)
    (fun _ => univ) signConstants :=
  .bf (Nat.le_add_left 1 m) b htr

variable [hd : DecidableEq ι]

/-- Any two data of BF theory are joined by a change of the singularity of the propagator. -/
theorem changesTo_bf (W W' : ResidualSpace P) :
    ChangesTo (BFLikeTheory.bf (m + 1) P.M b).toInteraction W W'.propagator := by
  obtain ⟨θ, hθ, hη, hloc⟩ := exists_localised (isBFOrSplitChernSimons_bf b htr) W W'
  exact ⟨θ, hθ, vanishesOnParts_of_localised hθ fun f hf => (hloc f hf).imp fun _ h => h.2,
    localFacesVanish_of_exists fun f hf => (hloc f hf).imp fun U h =>
      ⟨hiddenFacesVanish_bf U.smooth_propagator b, h.2⟩, hη⟩

/-- **Pushforwards in BF theory**: every pushforward of the state to other residual fields and data
is equivalent to the state there by operators that raise the number of letters `𝔸` over that of
letters `𝔹`, so that none of them is a constant. -/
theorem exists_areEquivalentBy_pushforward_bf {M : Bool → W'.Res → W.Res → ℝ}
    {L : Submodule ℝ (Bool × ι × W.Res → ℝ)}
    {φ : List (compositeSpace (m + 1) P.N ι W'.Res P.aPart W'.deg).Point → LaurentSeries ℂ}
    (hφ : W.IsPushforwardState (BFLikeTheory.bf (m + 1) P.M b) W' M L φ) :
    ∃ ψ, W'.IsSummedState (BFLikeTheory.bf (m + 1) P.M b) ψ ∧
      AreEquivalentBy (BFLikeTheory.bf (m + 1) P.M b) W W' (excessRaising P ι W'.deg) φ ψ := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  obtain ⟨F, hF, hpush⟩ := exists_framingFactor_model (isBFOrSplitChernSimons_bf b htr) P
  obtain ⟨ψ, hψ, he⟩ := hpush W W' M φ (hiddenFacesVanish_bf W.smooth_propagator b)
    (hiddenFacesVanish_bf W'.smooth_propagator b) (changesTo_bf b htr W W')
    (isPushforwardState_iff.1 ⟨L, hφ⟩)
  exact ⟨ψ, isSummedState_iff.2 hψ, areEquivalentBy_of_areEquivalentUpTo b
    (by rw [(hF W).2.2.1 (Or.inl rfl), (hF W').2.2.1 (Or.inl rfl), div_one]) he⟩

/-- **Gluing in BF theory**: at every seam there are a propagator of the whole and a reflection such
that the pieces have compatible data on cohomology and any two states with compatible data glue to
one equivalent to the state of the whole, by operators that raise the number of letters `𝔸` over
that of letters `𝔹`, so that none of them is a constant. -/
theorem exists_areEquivalentBy_glued_bf (G : BoundaryGluing Q R P) :
    ∃ (k : ResidualSpace P) (r : P.M → P.M),
      (∀ᶠ x in 𝓝ˢ (range G.seam), ContMDiffAt (𝓡∂ (m + 2)) (𝓡∂ (m + 2)) ∞ r x ∧ r (r x) = x ∧
        (r x = x ↔ x ∈ range G.seam)) ∧
      (∃ U₁, U₁.differential = 0 ∧
        IsCompatibleAtSeam (range G.seam) k (G.fold ∘ Sum.inl) id r U₁) ∧
      (∃ U₂, U₂.differential = 0 ∧
        IsCompatibleAtSeam (range G.seam) k (G.fold ∘ Sum.inr) r id U₂) ∧
      ∀ U₁ U₂, IsCompatibleAtSeam (range G.seam) k (G.fold ∘ Sum.inl) id r U₁ →
        IsCompatibleAtSeam (range G.seam) k (G.fold ∘ Sum.inr) r id U₂ →
        ∀ {g : GaugeFixing P} (c : ResidualBases g)
          (φ : List ((ResidualSpace.ofBases c).fields ι).Point → LaurentSeries ℂ),
          IsGluedState G c (BFLikeTheory.bf (m + 1) Q.M b) (BFLikeTheory.bf (m + 1) R.M b)
            U₁ U₂ φ →
          ∃ (W : ResidualSpace P) (ψ : _),
            (ResidualSpace.ofBases c).IsSummedState (BFLikeTheory.bf (m + 1) P.M b) ψ ∧
              AreEquivalentBy (BFLikeTheory.bf (m + 1) P.M b) W (ResidualSpace.ofBases c)
                (excessRaising P ι (ResidualSpace.ofBases c).deg) φ ψ := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  have h := isBFOrSplitChernSimons_bf b htr (m := m)
  obtain ⟨F, hF, hpush⟩ := exists_framingFactor_model h P
  obtain ⟨k, -, r, hr, ⟨g₁, -, hU₁⟩, ⟨g₂, -, hU₂⟩, hI⟩ := exists_reflected_gaugeFixings G
  obtain ⟨E, hE, hglue⟩ := exists_gluingFactor_model (G := G) (R := fun g₁ g₂ => _ ∧ _) h
    (fun hne => (hI hne).imp fun K hK g₁ g₂ hR => hK g₁ g₂ hR.1 hR.2) hF
  obtain ⟨d⟩ := nonempty_residualBases k
  obtain ⟨d₁⟩ := nonempty_residualBases g₁
  obtain ⟨d₂⟩ := nonempty_residualBases g₂
  rw [← preimage_seam_fst] at hU₁
  rw [← preimage_seam_snd] at hU₂
  refine ⟨.ofBases d, r, hr, ⟨.ofBases d₁, rfl, hU₁⟩, ⟨.ofBases d₂, rfl, hU₂⟩,
    fun U₁ U₂ h₁ h₂ g c φ hφ => ?_⟩
  obtain ⟨κ, hκ⟩ := exists_isTorsionFactor (fun _ b => exists_isRelativeTorsion_of_bases b)
    (.ofBases c) g ι
  obtain ⟨W, -, ψ, hψ, he⟩ := hglue U₁ trivial U₂ trivial
    (fun g₁ g₂ hg₁ hg₂ => ⟨preimage_seam_fst G ▸ exists_smooth_sub_add hg₁ h₁,
      preimage_seam_snd G ▸ exists_smooth_sub_add hg₂ h₂⟩)
    (fun W _ M φ => hpush W _ M φ (hiddenFacesVanish_bf W.smooth_propagator b)
      (hiddenFacesVanish_bf (ResidualSpace.ofBases c).smooth_propagator b) (changesTo_bf b htr W _))
    hκ (isGraphGluedState_of_isGluedState (V := fun P => BFLikeTheory.bf (m + 1) P.M b)
      m.succ_ne_zero (isUnimodular_of_isBFOrSplitChernSimons h) hφ hκ)
  exact ⟨W, ψ, isSummedState_iff.2 hψ, areEquivalentBy_of_areEquivalentUpTo b
    (by rw [(hE U₁ U₂).2.2.1 (Or.inl rfl), (hF _).2.2.1 (Or.inl rfl), mul_one]) he⟩

end Models

end StatementNotions.BVBFV
