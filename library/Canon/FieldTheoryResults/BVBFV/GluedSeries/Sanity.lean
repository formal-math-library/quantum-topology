/-
Tests for the gluing of states.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.MasterEquationFree
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.Redshirts
import Canon.Lemmas.FieldTheoryResults.BVBFV.GluedIntervals.AnyFields
import Canon.Lemmas.FieldTheoryResults.BVBFV.GluedIntervals.ConstantVertex
import Canon.Lemmas.FieldTheoryResults.BVBFV.GluedIntervals.RedshirtFields
import Canon.Lemmas.FieldTheoryResults.BVBFV.GluedIntervals.SegmentStates
import Canon.Lemmas.FieldTheoryResults.BVBFV.GluedSeries
import Canon.Lemmas.FieldTheoryResults.BVBFV.RestrictedTheory
import Canon.FieldTheoryResults.BVBFV.GluedSeries

/-!
# Tests for the gluing of states

The states of any two pieces of dimension two or more can be glued, and for cohomological residual
fields the glued state is the series glued from the states.  On intervals the values are computed:

* two segments with one `A`-end each: their edges are joined at the seam, with the value of the
  state of the whole segment;
* with the interaction `∫ dt` on one of them, `K` vertices count with `(i/ħ) ^ K / K!`, and as these
  have no sum there is no glued state;
* residual fields of the pieces that do not survive are integrated out, odd ones included;
* a residual field that extends to the whole is carried over, with the factor of a half-density.

The last section says what the intervals and fields of these examples are.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff
open BVBFV IntervalModel IntervalPropagator QuantisationTheory.BVBFV
  QuantisationTheory.BVBFV.SegmentGluing

set_option maxSynthPendingDepth 3

namespace FieldTheoryResults.BVBFV.GluedSeriesSanity

open ResidualSpace GluedIntervals
open Supplements.ResidualTorsion (ne_zero_of_isTorsionFactor)

section General

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M}
  {gf₁ : GaugeFixing M₁} {gf₂ : GaugeFixing M₂} {gf : GaugeFixing M}
  {c₂ : ResidualBases gf₂} {c₁ : ResidualBases gf₁} {c : ResidualBases gf} {ι : Type} [Fintype ι]
  [DecidableEq ι] {V₂ : BFLikeTheory n M₂.M (1 : ι → ℤ)} {V₁ : BFLikeTheory n M₁.M (1 : ι → ℤ)}
  {Ψ₂ : List ((ofBases c₂).fields ι).Point → StateRing}
  {Ψ₁ : List ((ofBases c₁).fields ι).Point → StateRing}

/-- **In dimension two and more the states of any two pieces can be glued.** -/
theorem exists_isGluedSeries_of_isState (hn : n ≠ 0) (h₂ : (ofBases c₂).IsState V₂ Ψ₂)
    (h₁ : (ofBases c₁).IsState V₁ Ψ₁) : ∃ Ψ, IsGluedSeries G c₂ c₁ c Ψ₂ Ψ₁ Ψ := by
  obtain ⟨z₂, e₂, hz₂, rfl⟩ := isState_iff.1 h₂
  obtain ⟨z₁, e₁, hz₁, rfl⟩ := isState_iff.1 h₁
  rw [MasterEquationFree.state_eq_feynmanState _ _ fun _ _ => rfl,
    MasterEquationFree.state_eq_feynmanState _ _ fun _ _ => rfl]
  exact exists_isGluedSeries hn (ne_zero_of_isTorsionFactor hz₂) (ne_zero_of_isTorsionFactor hz₁)

omit [Fintype ι] [DecidableEq ι] in
/-- The zero subspace is the same for every component. -/
theorem componentSubspace_bot (ρ : Type) :
    componentSubspace ι (fun _ => (⊥ : Submodule ℝ (ρ → ℝ))) = ⊥ :=
  componentSubspace_eq_bot ρ

omit [DecidableEq ι] in
/-- **The redshirt fields are those of the seam**: for a splitting along the seam they are the zero
section `L^×`, in every component the `a₂` in `σ₂(L₂^×)` and the `b₁` in `σ₁(L₁^×)`. -/
theorem _root_.Supplements.mem_redshirtFields_splitting (C : SeamSplitting G)
    (f₂ : GaugeFixing M₂) (f₁ : GaugeFixing M₁)
    {x : Bool × ι × ((ofBases c₂).Res ⊕ (ofBases c₁).Res) → ℝ} :
    x ∈ Supplements.redshirtFields n (Sum.elim (ofBases c₂).deg (ofBases c₁).deg)
        (componentMatrix ι (reductionMatrix c₂ c₁ c (C.embedding f₂ f₁))) ↔
      ∀ i, (∀ r, x (false, i, Sum.inl r) = 0) ∧ (∀ r, x (true, i, Sum.inr r) = 0) ∧
        (∀ p : Fin (n + 2), ∑ j, x (true, i, Sum.inl ⟨p, j⟩) • c₂.basisA p j ∈
          (C.crossA p).map (C.sectionA p)) ∧
        ∀ p : Fin (n + 2), ∑ j, x (false, i, Sum.inr ⟨p, j⟩) • c₁.basisB p j ∈
          (C.crossB (n + 1 - p)).map (C.sectionB (n + 1 - p)) :=
  Supplements.mem_redshirtFields_iff f₂ f₁

/-- A state on cohomological residual fields is its own pushforward. -/
theorem exists_isPushforward_self {P : PolarisedManifold n} {gf : GaugeFixing P}
    (c : ResidualBases gf) {V : BFLikeTheory n P.M (1 : ι → ℤ)}
    {Ψ : List ((ofBases c).fields ι).Point → StateRing} (h : (ofBases c).IsState V Ψ) :
    ∃ R, (ofBases c).IsPushforward (ofBases c) R (componentSubspace ι fun _ => ⊥) Ψ Ψ :=
  h.exists_isPushforward_refl

/-- **On cohomological residual fields the glued state is the series glued from the states**:
nothing is integrated out before. -/
theorem isGluedState_of_isGluedSeries (h₂ : (ofBases c₂).IsState V₂ Ψ₂)
    (h₁ : (ofBases c₁).IsState V₁ Ψ₁) {Φ φ} (h : IsGluedSeries G c₂ c₁ c Ψ₂ Ψ₁ Φ)
    (hφ : IsValueAtOne Φ φ) : IsGluedState G c V₂ V₁ (ofBases c₂) (ofBases c₁) φ := by
  obtain ⟨R₂, hp₂⟩ := exists_isPushforward_self c₂ h₂
  obtain ⟨R₁, hp₁⟩ := exists_isPushforward_self c₁ h₁
  exact ⟨gf₂, gf₁, c₂, c₁, R₂, R₁, _, _, Ψ₂, Ψ₁, Ψ₂, Ψ₁, Φ, h₂, hp₂, h₁, hp₁, h, hφ⟩

/-- **The definition for cohomological residual fields.**  In dimension two and more `φ` is the
glued state exactly when the states of the two pieces are paired along the seam (`F`), the redshirt
fields alone are integrated out, which leaves a series `Φ` on the reduced space, and the vertex
variable is set to one. -/
theorem isGluedState_iff_integrate_redshirtFields (hn : n ≠ 0)
    {φ : List ((ofBases c).fields ι).Point → LaurentSeries ℂ} :
    IsGluedState G c V₂ V₁ (ofBases c₂) (ofBases c₁) φ ↔
      ∃ (Ψ₂ : _) (Ψ₁ : _) (E : _) (F : _) (Φ : _),
        (ofBases c₂).IsState V₂ Ψ₂ ∧ (ofBases c₁).IsState V₁ Ψ₁ ∧ IsSeriesSeamPairing G Ψ₂ Ψ₁ F ∧
        IsReducedEmbedding G E ∧
        (let deg := Sum.elim (ofBases c₂).deg (ofBases c₁).deg
        let R := componentMatrix ι (reductionMatrix c₂ c₁ c E)
        IsSeriesPushforward n M.aPart deg (ofBases c).deg R (Supplements.redshirtFields n deg R)
          F Φ) ∧
        IsValueAtOne Φ φ := by
  rw [isGluedState_ofBases_iff hn]
  constructor
  · rintro ⟨Ψ₂, Ψ₁, Φ, h₂, h₁, ⟨E, F, hE, hF, h⟩, hφ⟩
    exact ⟨Ψ₂, Ψ₁, E, F, Φ, h₂, h₁, hF, hE, h, hφ⟩
  · rintro ⟨Ψ₂, Ψ₁, E, F, Φ, h₂, h₁, hF, hE, h, hφ⟩
    exact ⟨Ψ₂, Ψ₁, Φ, h₂, h₁, ⟨E, F, hE, hF, h⟩, hφ⟩

/-- **The definition for any residual fields of the pieces.**  In dimension two and more `φ` is the
glued state exactly when the states on the given `W₂` and `W₁` are paired along the seam (`F`), the
redshirt fields alone are integrated out (`F₁`), then the acyclic residual fields of the pieces,
which the whole does not have (`Φ`), and the vertex variable is set to one.  The redshirt fields are
the closed fields of `W₂` and `W₁`, given by `R₂` and `R₁`, whose classes are redshirts. -/
theorem isGluedState_iff_redshirts_first (hn : n ≠ 0) {W₂ : ResidualSpace M₂}
    {W₁ : ResidualSpace M₁} {φ : List ((ofBases c).fields ι).Point → LaurentSeries ℂ} :
    IsGluedState G c V₂ V₁ W₂ W₁ φ ↔
      ∃ (gf₂ : GaugeFixing M₂) (gf₁ : GaugeFixing M₁) (c₂ : ResidualBases gf₂)
        (c₁ : ResidualBases gf₁) (R₂ : Bool → (ofBases c₂).Res → W₂.Res → ℝ)
        (R₁ : Bool → (ofBases c₁).Res → W₁.Res → ℝ) (K₂ : _) (K₁ : _) (E : _) (Ψ₂ : _) (Ψ₁ : _)
        (F : _) (k : ℕ) (deg : Fin k → ℕ)
        (Q : Matrix (Bool × ι × Fin k) (Bool × ι × (W₂.Res ⊕ W₁.Res)) ℝ)
        (Q₁ : Matrix (Bool × ι × (ofBases c).Res) (Bool × ι × Fin k) ℝ) (L₁ : _) (F₁ : _) (Φ : _),
        (∃ E₂, W₂.IsPushforward (ofBases c₂) R₂ (componentSubspace ι K₂)
          (exponential _ (W₂.freeAction_nil ι)) E₂) ∧
        (∃ E₁, W₁.IsPushforward (ofBases c₁) R₁ (componentSubspace ι K₁)
          (exponential _ (W₁.freeAction_nil ι)) E₁) ∧
        IsReducedEmbedding G E ∧
        W₂.IsState V₂ Ψ₂ ∧ W₁.IsState V₁ Ψ₁ ∧ IsSeriesSeamPairing G Ψ₂ Ψ₁ F ∧
        (let R := Matrix.of (componentMatrix ι (reductionMatrix c₂ c₁ c E))
        let both := Matrix.of (componentMatrix ι fun b => Matrix.fromBlocks (R₂ b) 0 0 (R₁ b))
        let redshirts := (Supplements.redshirtFields n
          (Sum.elim (ofBases c₂).deg (ofBases c₁).deg) R).map both.vecMulLinear
        IsSeriesPushforward n M.aPart (Sum.elim W₂.deg W₁.deg) deg Q redshirts F F₁ ∧
        IsSeriesPushforward n M.aPart deg (ofBases c).deg Q₁ L₁ F₁ Φ ∧ Q₁ * Q = R * both ∧
        redshirts ⊔ L₁.map Q.vecMulLinear =
          (componentSubspace ι K₂).map (extendVector (.refl _)) ⊔
            (componentSubspace ι K₁).map (extendVector (.sumComm _ _)) ⊔ redshirts) ∧
        IsValueAtOne Φ φ :=
  isGluedState_iff_redshirtFields hn

/-- **The glued state by a single integral.**  In dimension two and more `φ` is the glued state
exactly when the states on the given `W₂` and `W₁` are paired along the seam (`F`), the residual
fields that the whole does not have are integrated out in one step (`Φ`), and the vertex variable is
set to one.  These fields are the acyclic ones of the two pieces, over subspaces `K₂` and `K₁` where
the free actions can be integrated, and the redshirt fields. -/
theorem isGluedState_iff_one_pushforward (hn : n ≠ 0) {W₂ : ResidualSpace M₂}
    {W₁ : ResidualSpace M₁} {φ : List ((ofBases c).fields ι).Point → LaurentSeries ℂ} :
    IsGluedState G c V₂ V₁ W₂ W₁ φ ↔
      ∃ (gf₂ : GaugeFixing M₂) (gf₁ : GaugeFixing M₁) (c₂ : ResidualBases gf₂)
        (c₁ : ResidualBases gf₁) (R₂ : Bool → (ofBases c₂).Res → W₂.Res → ℝ)
        (R₁ : Bool → (ofBases c₁).Res → W₁.Res → ℝ) (K₂ : _) (K₁ : _) (E : _) (Ψ₂ : _) (Ψ₁ : _)
        (F : _) (Φ : _),
        (∃ E₂, W₂.IsPushforward (ofBases c₂) R₂ (componentSubspace ι K₂)
          (exponential _ (W₂.freeAction_nil ι)) E₂) ∧
        (∃ E₁, W₁.IsPushforward (ofBases c₁) R₁ (componentSubspace ι K₁)
          (exponential _ (W₁.freeAction_nil ι)) E₁) ∧
        IsReducedEmbedding G E ∧
        W₂.IsState V₂ Ψ₂ ∧ W₁.IsState V₁ Ψ₁ ∧ IsSeriesSeamPairing G Ψ₂ Ψ₁ F ∧
        (let R := componentMatrix ι (reductionMatrix c₂ c₁ c E)
        let both := Matrix.of (componentMatrix ι fun b => Matrix.fromBlocks (R₂ b) 0 0 (R₁ b))
        let deg := Sum.elim (ofBases c₂).deg (ofBases c₁).deg
        IsSeriesPushforward n M.aPart (Sum.elim W₂.deg W₁.deg) (ofBases c).deg (Matrix.of R * both)
          ((componentSubspace ι K₂).map (extendVector (.refl _)) ⊔
            (componentSubspace ι K₁).map (extendVector (.sumComm _ _)) ⊔
            (Supplements.redshirtFields n deg R).map both.vecMulLinear) F Φ) ∧
        IsValueAtOne Φ φ :=
  isGluedState_iff hn

/-- **A theory on the whole gives theories on the pieces.**  The restrictions of non-abelian BF
theory are non-abelian BF theory, so the states of one theory on the whole are glued. -/
theorem isGluedState_restrictTheory_bf_iff {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (b : Basis ι ℝ 𝔤) {W₂ : ResidualSpace M₂} {W₁ : ResidualSpace M₁}
    {φ : List ((ofBases c).fields ι).Point → LaurentSeries ℂ} :
    IsGluedState G c (restrictTheory (BFLikeTheory.bf n M.M b) G.contMDiff_fold_inl)
        (restrictTheory (BFLikeTheory.bf n M.M b) G.contMDiff_fold_inr) W₂ W₁ φ ↔
      IsGluedState G c (BFLikeTheory.bf n M₂.M b) (BFLikeTheory.bf n M₁.M b) W₂ W₁ φ := by
  rw [restrictTheory_bf, restrictTheory_bf]

end General

/-- The theory without interaction. -/
def free {n : ℕ} (P : PolarisedManifold n) : BFLikeTheory n P.M (1 : Unit → ℤ) where
  Monomial := Empty
  arity t := t.elim
  field t := t.elim
  coeffDegree t := t.elim
  coeff t := t.elim
  degree_eq t := t.elim
  isSmooth t := t.elim
  closed t := t.elim
  masterEquation _ _ _ _ := rfl

section Segments

/-- Two segments, with the `A`-representation at the left end of each, glued at a point. -/
abbrev segments : BoundaryGluing (interval leftEnd) (interval leftEnd)
    (interval (gluedPart leftEnd leftEnd)) :=
  QuantisationTheory.CutInterval.cutBetween leftEnd leftEnd
    (by rintro ⟨_, h⟩; exact Sum.inl_ne_inr h) ⟨0, rfl⟩

/-- The bases of the segment, which has no residual fields. -/
abbrev noFields : ResidualBases mixedGauge := IntervalWitness.acyclicBases

/-- The sum over the graphs of the segment: its state, as its torsion is one. -/
abbrev segmentSum : List ((ofBases noFields).fields Unit).Point → StateRing :=
  (ofBases noFields).graphSum (free (interval leftEnd))

variable {gf : GaugeFixing (interval (gluedPart leftEnd leftEnd))} (c : ResidualBases gf)

/-- **Example:** the states of two segments can be glued at a point. -/
theorem exists_isGluedSeries_segments :
    ∃ Ψ, IsGluedSeries segments noFields noFields c segmentSum segmentSum Ψ := by
  have : Subsingleton segments.S := inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  obtain ⟨Φ, hΦ⟩ := exists_isReducedEmbedding segments
  obtain ⟨F, Ψ, -, hF, hI⟩ := Supplements.exists_series_segments noFields noFields noFields
    gluedPart_leftEnd segments c (componentMatrix Unit (reductionMatrix noFields noFields c Φ))
    (0 : EuclideanSpace ℝ (Fin 0))
  exact ⟨Ψ, Φ, F, hΦ, by rwa [segmentSum, graphSum_segment _ rfl], hI _⟩

/-- **The edges of the two segments are joined at the seam**: glued, their states are one on no
fields and `-i/ħ` times the values on a field at either end, as the state of the whole segment. -/
theorem isGluedSeries_segments {Ψ}
    (h : IsGluedSeries segments noFields noFields c segmentSum segmentSum Ψ)
    (α : sideForms 0 (interval (gluedPart leftEnd leftEnd)).N (gluedPart leftEnd leftEnd) 0)
    (β : sideForms 0 (interval (gluedPart leftEnd leftEnd)).N (gluedPart leftEnd leftEnd)ᶜ 0) :
    Ψ [] = 1 ∧ Ψ [boundaryField c.gaugeData true α, boundaryField c.gaugeData false β] =
      PowerSeries.C (hbarMonomial (-Complex.I *
        ((α.1 (Sum.inl 0 : Ends) ![] : ℂ) * (β.1 (Sum.inr 0 : Ends) ![] : ℂ))) (-1)) := by
  have : Subsingleton segments.S := inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  obtain ⟨Φ, F, -, hF, hI⟩ := h
  rw [segmentSum, graphSum_segment _ rfl] at hF
  exact series_segments_eq noFields noFields noFields gluedPart_leftEnd segments c _
    (y := (0 : EuclideanSpace ℝ (Fin 0))) rfl rfl (pointSign_euclidean _) rfl rfl hF hI α β

/-- **Example:** there is a state glued from those of the two segments, whatever residual fields the
segments have. -/
theorem exists_isGluedState_segments (W₂ W₁ : ResidualSpace (interval leftEnd)) :
    ∃ φ, IsGluedState segments c (free (interval leftEnd)) (free (interval leftEnd)) W₂ W₁ φ := by
  have : Subsingleton segments.S := inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  obtain ⟨R₂, K₂, Ψ₂, hΨ₂, hp₂⟩ :=
    exists_isPushforward_segment noFields (V := free (interval leftEnd)) rfl W₂
  obtain ⟨R₁, K₁, Ψ₁, hΨ₁, hp₁⟩ :=
    exists_isPushforward_segment noFields (V := free (interval leftEnd)) rfl W₁
  obtain ⟨Φ', hΦ'⟩ := exists_isReducedEmbedding segments
  obtain ⟨F, Φ, h0, hF, hI⟩ := Supplements.exists_series_segments noFields noFields noFields
    gluedPart_leftEnd segments c (componentMatrix Unit (reductionMatrix noFields noFields c Φ'))
    (0 : EuclideanSpace ℝ (Fin 0))
  exact ⟨_, mixedGauge, mixedGauge, noFields, noFields, R₂, R₁, K₂, K₁, Ψ₂, Ψ₁, _, _, Φ, hΨ₂, hp₂,
    hΨ₁, hp₁, ⟨Φ', F, hΦ', hF, hI _⟩, FreeModel.isValueAtOne_orderZero h0⟩

/-- **Every state glued from two segments joins their edges, and their residual fields leave no
trace**: it is one on no fields and `-i/ħ` times the values on a field at either end, as is the
state of the whole segment. -/
theorem isGluedState_segments {W₂ W₁ : ResidualSpace (interval leftEnd)} {φ}
    (h : IsGluedState segments c (free (interval leftEnd)) (free (interval leftEnd)) W₂ W₁ φ)
    (α : sideForms 0 (interval (gluedPart leftEnd leftEnd)).N (gluedPart leftEnd leftEnd) 0)
    (β : sideForms 0 (interval (gluedPart leftEnd leftEnd)).N (gluedPart leftEnd leftEnd)ᶜ 0) :
    φ [] = 1 ∧ φ [boundaryField c.gaugeData true α, boundaryField c.gaugeData false β] =
      HahnSeries.single (-1) (-Complex.I *
        ((α.1 (Sum.inl 0 : Ends) ![] : ℂ) * (β.1 (Sum.inr 0 : Ends) ![] : ℂ))) := by
  have : Subsingleton segments.S := inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  obtain ⟨gf₂, gf₁, c₂, c₁, R₂, R₁, K₂, K₁, Ψ₂, Ψ₁, Φ₂, Φ₁, Φ, hΨ₂, hΦ₂, hΨ₁, hΦ₁,
    ⟨Φ', F, -, hF, hI⟩, hφ⟩ := h
  obtain rfl := isPushforward_componentSubspace_eq noFields c₂ rfl hΨ₂ hΦ₂
  obtain rfl := isPushforward_componentSubspace_eq noFields c₁ rfl hΨ₁ hΦ₁
  obtain ⟨h0, h1⟩ := series_segments_eq noFields c₂ c₁ gluedPart_leftEnd segments c _
    (y := (0 : EuclideanSpace ℝ (Fin 0))) rfl rfl (pointSign_euclidean _) rfl rfl hF hI α β
  exact ⟨(valueAtOne_C hφ (h0.trans (C_hbarMonomial_eq_one HahnSeries.single_zero_one).symm)).trans
    HahnSeries.single_zero_one, valueAtOne_C hφ h1⟩

end Segments

section Vertex

open Manifold.IntervalForms

/-- The theory on the unit interval whose interaction is `∫ dt`, without fields. -/
abbrev constantTheory : BFLikeTheory 0 (interval leftEnd).M (1 : Unit → ℤ) where
  Monomial := Unit
  fintypeMonomial := inferInstance
  arity _ := 0
  field _ := Fin.elim0
  coeffDegree _ := 1
  coeff _ := dt
  degree_eq _ := by simp
  isSmooth _ := isSmoothForm_dt
  closed _ := extDeriv_dt
  masterEquation _ _ _ _ := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun a _ => a.elim0

/-- The pushforward of a state of this theory to cohomological residual fields is the sum over its
graphs. -/
theorem isPushforward_constant {gf : GaugeFixing (interval leftEnd)} (c : ResidualBases gf)
    {W : ResidualSpace (interval leftEnd)} {R K Ψ Φ} (hΨ : W.IsState constantTheory Ψ)
    (hΦ : W.IsPushforward (ofBases c) R (componentSubspace Unit K) Ψ Φ) :
    ∃ f : GaugeFixing (interval leftEnd), Φ = constantState (transportedBases c f) := by
  have hV : constantTheory.toInteraction.IsUnimodular := fun w x q v =>
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun a _ => a.elim0
  obtain ⟨f, z, e, -, ht, rfl⟩ :=
    StatementNotions.BVBFV.exists_feynmanState_of_isPushforward hV hΨ hΦ
  have h1 := (isTorsionFactor_segment_iff c).1 ((isTorsionFactor_ofBases_iff Unit).2 ht)
  exact ⟨f, by rw [constantCoefficient, C_hbarMonomial_eq_one h1, one_smul]; rfl⟩

variable {gf : GaugeFixing (interval (gluedPart leftEnd leftEnd))} (c : ResidualBases gf)

/-- **Example:** a segment with the interaction `∫ dt` can be glued to one without interaction, and
`K` vertices count with `(i/ħ) ^ K / K!`. -/
theorem exists_isGluedSeries_constant : ∃ Ψ, IsGluedSeries segments noFields noFields c
    ((ofBases noFields).graphSum constantTheory) segmentSum Ψ ∧
      ∀ K : ℕ, PowerSeries.coeff K (Ψ []) = hbarMonomial (Complex.I ^ K / K.factorial) (-K) := by
  have : Subsingleton segments.S := inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  obtain ⟨Φ, hΦ⟩ := exists_isReducedEmbedding segments
  obtain ⟨F, Ψ, hF, hI⟩ := exists_series_constantVertex segments (0 : EuclideanSpace ℝ (Fin 0))
    noFields noFields noFields gluedPart_leftEnd c
    (componentMatrix Unit (reductionMatrix noFields noFields c Φ))
  rw [graphSum_eq_feynmanState, segmentSum, graphSum_segment _ rfl]
  exact ⟨Ψ, ⟨Φ, F, hΦ, hF, hI _⟩, series_constantVertex_eq segments (0 : EuclideanSpace ℝ (Fin 0))
    noFields noFields noFields gluedPart_leftEnd c _ hF (hI ⊥)⟩

/-- **The vertex variable is set to one:** with the interaction `∫ dt` on one of the segments there
is no glued state, as `exp (i/ħ)` is no Laurent series in `ħ`. -/
theorem not_isGluedState_constant {W₂ W₁ : ResidualSpace (interval leftEnd)} {φ} :
    ¬ IsGluedState segments c constantTheory (free (interval leftEnd)) W₂ W₁ φ := by
  have : Subsingleton segments.S := inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  rintro ⟨gf₂, gf₁, c₂, c₁, R₂, R₁, K₂, K₁, Ψ₂, Ψ₁, Φ₂, Φ₁, Φ, hΨ₂, hΦ₂, hΨ₁, hΦ₁,
    ⟨Φ', F, -, hF, hI⟩, hφ⟩
  obtain rfl := isPushforward_componentSubspace_eq noFields c₁ rfl hΨ₁ hΦ₁
  obtain ⟨f, rfl⟩ := isPushforward_constant c₂ hΨ₂ hΦ₂
  have hc : ∀ K : ℕ, PowerSeries.coeff K (Φ []) = hbarMonomial (Complex.I ^ K / K.factorial) (-K) :=
    series_constantVertex_eq segments (0 : EuclideanSpace ℝ (Fin 0)) noFields
      (transportedBases c₂ f) c₁ gluedPart_leftEnd c _ hF hI
  have h : ∀ K : ℕ, (φ []).coeff (-K : ℤ) ≠ 0 := fun K => by
    rw [(hφ [] _).2, finsum_eq_single _ K fun K' hK => ?_]
    · rw [hc, coeff_hbarMonomial, if_pos rfl]
      exact div_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (Nat.cast_ne_zero.2 K.factorial_ne_zero)
    · rw [hc, coeff_hbarMonomial, if_neg]
      omega
  refine h (1 - (φ []).order).toNat (HahnSeries.coeff_eq_zero_of_lt_order ?_)
  have := Int.self_le_toNat (1 - (φ []).order)
  omega

end Vertex

section Coordinates

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N]
  [IsManifold (𝓡 0) ∞ N] {aPart : Set N} {ρ : Type} {deg : ρ → ℕ}

open Classical in
/-- The linear functional that takes the value of the residual coordinate `x`. -/
def coordinate (x : Bool × Unit × ρ) :
    List (compositeSpace 0 N Unit ρ aPart deg).Point → StateRing
  | [⟨Sum.inl y, v⟩] => if y = x then algebraMap ℝ StateRing (show ℝ from v) else 0
  | _ => 0

/-- It is the functional of the lemmas. -/
theorem residualValue_eq_coordinate (x : Bool × Unit × ρ) :
    ComplementPair.residualValue (W := compositeSpace 0 N Unit ρ aPart deg) (Sum.inl x)
      (LinearMap.id (R := ℝ) (M := ℝ)) = coordinate x := by
  classical
  funext l
  match l with
  | [] => rfl
  | [⟨Sum.inl y, v⟩] =>
    by_cases h : y = x
    · subst h
      exact (dif_pos rfl).trans (if_pos rfl).symm
    · exact (dif_neg fun e => h (Sum.inl.inj e)).trans (if_neg h).symm
  | [⟨Sum.inr y, v⟩] => exact dif_neg fun e => nomatch e
  | _ :: _ :: _ => simp [ComplementPair.residualValue, coordinate]

end Coordinates

section Redshirt

/-- The constant field `a` of the interval without an `A`-end, counted with one vertex. -/
abbrev constantA : List ((ofBases ComplementPair.left).fields Unit).Point → StateRing :=
  (PowerSeries.X : StateRing) •
    coordinate (true, (), ⟨(0 : Fin 2), (⟨0, Nat.one_pos⟩ : Fin 1)⟩)

/-- The constant field `b` of the interval with two `A`-ends. -/
abbrev constantB : List ((ofBases ComplementPair.right).fields Unit).Point → StateRing :=
  coordinate (false, (), ⟨(1 : Fin 2), (⟨0, Nat.one_pos⟩ : Fin 1)⟩)

variable {gf : GaugeFixing (interval (gluedPart (∅ : Set Ends) univ))} (c : ResidualBases gf)

/-- **Example:** two intervals glue to one without residual fields. -/
theorem exists_isGluedSeries_redshirt : ∃ Ψ, IsGluedSeries ComplementPair.gluing
    ComplementPair.left ComplementPair.right c constantA constantB Ψ := by
  obtain ⟨Φ, hΦ⟩ := exists_isReducedEmbedding ComplementPair.gluing
  obtain ⟨F, Ψ, hF, hI⟩ := Supplements.exists_series_redshirt c
    (componentMatrix Unit (reductionMatrix ComplementPair.left ComplementPair.right c Φ))
  exact ⟨Ψ, Φ, F, hΦ, by
    rwa [constantA, constantB, ← residualValue_eq_coordinate, ← residualValue_eq_coordinate], hI⟩

/-- **The residual fields that do not survive are integrated out**: the integral of the product of
the odd fields `a` and `b` of the pieces is one up to sign. -/
theorem isGluedSeries_redshirt {Ψ} (h : IsGluedSeries ComplementPair.gluing ComplementPair.left
    ComplementPair.right c constantA constantB Ψ) :
    ((PowerSeries.coeff 1 (Ψ [])).coeff 0) ^ 2 = 1 := by
  obtain ⟨Φ, F, -, hF, hI⟩ := h
  rw [constantA, constantB, ← residualValue_eq_coordinate, ← residualValue_eq_coordinate] at hF
  exact series_redshirt_sq c _ hF hI

end Redshirt

section Carried

open CarriedField

/-- The constant field `a` of the interval without an `A`-end. -/
abbrev fieldA : List ((ofBases CarriedField.left).fields Unit).Point → StateRing :=
  coordinate (true, (), ⟨(0 : Fin 2), (⟨0, Nat.one_pos⟩ : Fin 1)⟩)

variable {gf : GaugeFixing (interval (gluedPart (∅ : Set Ends) leftEnd))} (c : ResidualBases gf)

/-- The matrix of the reduced space, where the class of one is `t` times the basis. -/
theorem reductionMatrix_carried {j : Fin (c.rank 0)} {t : ℝ} (ht : c.basisA 0 j = t • wholeOne)
    {Φ} (hΦ : IsReducedEmbedding CarriedField.gluing Φ) (inA : Bool) :
    componentMatrix Unit (reductionMatrix left right c Φ) (inA, (), ⟨0, j⟩)
      (inA, (), Sum.inl constant) = bif inA then t else t⁻¹ := by
  rw [componentMatrix_reductionMatrix]
  exact matrix_entries c ht (isResidualPairing_residualPairing _)
    (isResidualPairing_residualPairing _) (isResidualPairing_residualPairing _)
    (hΦ.isCompatibleIdentification (isResidualPairing_residualPairing _)
      (isResidualPairing_residualPairing _) (isResidualPairing_residualPairing _)) inA

/-- **A residual field that extends to the whole is carried over**: where the basis of `H⁰(M)` is
`t` times one, the field `a` of the first piece becomes `t` times the coordinate, and the
half-density is multiplied by `|t|⁻¹`. -/
theorem isGluedSeries_carried {j : Fin (c.rank 0)} {t : ℝ} (ht : c.basisA 0 j = t • wholeOne) {Ψ}
    (h : IsGluedSeries CarriedField.gluing left right c fieldA one Ψ) :
    Ψ [⟨Sum.inl (true, (), ⟨0, j⟩), (1 : ℝ)⟩] = algebraMap ℝ StateRing (|t|⁻¹ * t) := by
  obtain ⟨Φ, F, hΦ, hF, hI⟩ := h
  rw [fieldA, ← residualValue_eq_coordinate] at hF
  exact series_carried_eq c (reductionMatrix_carried c ht hΦ) hF hI (scale_ne_zero c ht)

/-- Such series exist, for any bases of the whole. -/
theorem exists_isGluedSeries_carried : ∃ (j : _) (t : ℝ) (Ψ : _), c.basisA 0 j = t • wholeOne ∧
    IsGluedSeries CarriedField.gluing left right c fieldA one Ψ := by
  obtain ⟨j, -⟩ := exists_coordinate c
  obtain ⟨t, ht⟩ := bijective_smul_wholeOne.2 (c.basisA 0 j)
  obtain ⟨Φ, hΦ⟩ := exists_isReducedEmbedding CarriedField.gluing
  obtain ⟨F, Ψ, hF, hI⟩ := Supplements.exists_series_carried c
    (reductionMatrix_carried c ht.symm hΦ) (scale_ne_zero c ht.symm) fun inA x y => if_neg (by simp)
  exact ⟨j, t, Ψ, ht.symm, Φ, F, hΦ, by rwa [fieldA, ← residualValue_eq_coordinate], hI⟩

end Carried

section Explicit

/-- The manifold `P` is the unit interval with the left end `l` and the right end `r`. -/
def IsInterval (P : PolarisedManifold 0) (l r : P.N) : Prop :=
  (∃ e : P.M ≃ₜ unitInterval, e (P.incl l) = 0 ∧ e (P.incl r) = 1) ∧ ∀ x, x = l ∨ x = r

theorem isInterval_interval (s : Set Ends) :
    IsInterval (interval s) (Sum.inl 0 : Ends) (Sum.inr 0 : Ends) := by
  refine ⟨⟨Homeomorph.refl unitInterval, rfl, rfl⟩, ?_⟩
  rintro (x | x)
  exacts [Or.inl (congrArg Sum.inl (Subsingleton.elim x 0)),
    Or.inr (congrArg Sum.inr (Subsingleton.elim x 0))]

theorem leftEnd_eq : leftEnd = {(Sum.inl 0 : Ends)} :=
  Subset.antisymm (range_subset_iff.2 fun x => congrArg Sum.inl (Subsingleton.elim x 0))
    (singleton_subset_iff.2 ⟨0, rfl⟩)

/-- **Example:** a segment glued at a point to another one.  The state glued from theirs is one on
no fields, and `-i/ħ` times the values on a field at either end. -/
theorem exists_segments : ∃ (P P' : PolarisedManifold 0) (l r : P.N) (l' r' : P'.N)
    (G : BoundaryGluing P P P'), IsInterval P l r ∧ P.aPart = {l} ∧ IsInterval P' l' r' ∧
      P'.aPart = {l'} ∧ ∀ {gf : GaugeFixing P'} (c : ResidualBases gf) (W₂ W₁ : ResidualSpace P),
        (∃ φ, IsGluedState G c (free P) (free P) W₂ W₁ φ) ∧
        ∀ φ, IsGluedState G c (free P) (free P) W₂ W₁ φ → φ [] = 1 ∧
          ∀ (α : sideForms 0 P'.N P'.aPart 0) (β : sideForms 0 P'.N P'.aPartᶜ 0),
            φ [⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), α⟩,
              ⟨Sum.inr (false, ⟨[()], List.cons_ne_nil _ _⟩, 0), β⟩] =
                HahnSeries.single (-1) (-Complex.I * ((α.1 l' ![] : ℂ) * (β.1 r' ![] : ℂ))) :=
  ⟨interval leftEnd, interval (gluedPart leftEnd leftEnd), Sum.inl 0, Sum.inr 0, Sum.inl 0,
    Sum.inr 0, segments, isInterval_interval _, leftEnd_eq, isInterval_interval _,
    gluedPart_leftEnd.trans leftEnd_eq, fun c W₂ W₁ => ⟨exists_isGluedState_segments c W₂ W₁,
      fun _ h => ⟨(isGluedState_segments c h 0 0).1, fun α β => (isGluedState_segments c h α β).2⟩⟩⟩

/-- The residual field `a` of the interval without an `A`-end is the constant one. -/
theorem chi_left (x : (interval (∅ : Set Ends)).M) (v : Fin 0 → EuclideanSpace ℝ (Fin (0 + 1))) :
    ((ofBases ComplementPair.left).chi ⟨(0 : Fin 2), (⟨0, Nat.one_pos⟩ : Fin 1)⟩).1 x v = 1 := by
  have h : ComplementPair.left.basisA 0 (⟨0, Nat.one_pos⟩ : Fin 1) =
      IntervalModel.basisA 0 ⟨0, Nat.one_pos⟩ :=
    (Basis.unitsSMul_apply ..).trans (one_smul ℝˣ _)
  show (IntervalModel.gauge.repA 0
    (ComplementPair.left.basisA 0 (⟨0, Nat.one_pos⟩ : Fin 1))).1.1 x v = 1
  rw [h]
  exact congrArg (fun z => z.1.1 x v) (repA_basisA_zero _)

/-- **Example:** an interval without an `A`-end glued to one with two, with the constant fields `a`
of the first and `b` of the second.  Neither survives, and the integral of their product is one up
to sign. -/
theorem exists_redshirt : ∃ (P₂ P₁ P : PolarisedManifold 0) (l₂ r₂ : P₂.N) (l₁ r₁ : P₁.N)
    (G : BoundaryGluing P₂ P₁ P) (gf₂ : GaugeFixing P₂) (gf₁ : GaugeFixing P₁)
    (c₂ : ResidualBases gf₂) (c₁ : ResidualBases gf₁) (r : (ofBases c₂).Res) (s : (ofBases c₁).Res),
    IsInterval P₂ l₂ r₂ ∧ P₂.aPart = ∅ ∧ IsInterval P₁ l₁ r₁ ∧ P₁.aPart = univ ∧
      (∀ x v, ((ofBases c₂).chi r).1 x v = 1) ∧ (∀ x v, ((ofBases c₁).chiDual s).1 x v = 1) ∧
      ∀ {gf : GaugeFixing P} (c : ResidualBases gf),
        (∃ Ψ, IsGluedSeries G c₂ c₁ c ((PowerSeries.X : StateRing) • coordinate (true, (), r))
          (coordinate (false, (), s)) Ψ) ∧
        ∀ Ψ, IsGluedSeries G c₂ c₁ c ((PowerSeries.X : StateRing) • coordinate (true, (), r))
          (coordinate (false, (), s)) Ψ → ((PowerSeries.coeff 1 (Ψ [])).coeff 0) ^ 2 = 1 := by
  refine ⟨_, _, _, _, _, _, _, ComplementPair.gluing, _, _, ComplementPair.left,
    ComplementPair.right, ⟨(0 : Fin 2), (⟨0, Nat.one_pos⟩ : Fin 1)⟩,
    ⟨(1 : Fin 2), (⟨0, Nat.one_pos⟩ : Fin 1)⟩, isInterval_interval _, rfl, isInterval_interval _,
    rfl, ?_, ?_, fun c => ⟨exists_isGluedSeries_redshirt c, fun Ψ h => isGluedSeries_redshirt c h⟩⟩
  · exact chi_left
  · intro x v
    have h := lineRep_lineBasis _ bijective_classOne_compl (⟨0, Nat.one_pos⟩ : Fin 1)
    exact congrArg (fun z => z.1.1 x v) h

/-- **Example:** an interval without an `A`-end glued to one with an `A`-end at the seam, with the
constant field `a` of the first and no field of the second.  It is carried over: where the residual
field of the whole is the constant `t` it becomes `t` times its coordinate, and the half-density is
multiplied by `|t|⁻¹`. -/
theorem exists_carried : ∃ (P₂ P₁ P : PolarisedManifold 0) (l₂ r₂ : P₂.N) (l₁ r₁ : P₁.N)
    (G : BoundaryGluing P₂ P₁ P) (gf₂ : GaugeFixing P₂) (gf₁ : GaugeFixing P₁)
    (c₂ : ResidualBases gf₂) (c₁ : ResidualBases gf₁) (r : (ofBases c₂).Res),
    IsInterval P₂ l₂ r₂ ∧ P₂.aPart = ∅ ∧ IsInterval P₁ l₁ r₁ ∧ P₁.aPart = {l₁} ∧
      (∀ x v, ((ofBases c₂).chi r).1 x v = 1) ∧ ∀ {gf : GaugeFixing P} (c : ResidualBases gf),
        (∃ Ψ, IsGluedSeries G c₂ c₁ c (coordinate (true, (), r)) one Ψ) ∧
        ∀ Ψ, IsGluedSeries G c₂ c₁ c (coordinate (true, (), r)) one Ψ →
          ∀ (s : (ofBases c).Res) (t : ℝ), (∀ x v, ((ofBases c).chi s).1 x v = t) →
            Ψ [⟨Sum.inl (true, (), s), (1 : ℝ)⟩] = algebraMap ℝ StateRing (|t|⁻¹ * t) := by
  refine ⟨_, _, _, _, _, _, _, CarriedField.gluing, _, _, CarriedField.left, CarriedField.right,
    CarriedField.constant, isInterval_interval _, rfl, isInterval_interval _, leftEnd_eq, ?_,
    fun {gf} c => ⟨?_, fun Ψ h s t hs => ?_⟩⟩
  · exact chi_left
  · obtain ⟨-, -, Ψ, -, h⟩ := exists_isGluedSeries_carried c
    exact ⟨Ψ, h⟩
  · obtain ⟨j, hj⟩ := CarriedField.exists_coordinate c
    obtain rfl := hj s
    refine isGluedSeries_carried c ((gf.classA_repA 0 _).symm.trans ?_) h
    refine (congrArg _ (Subtype.ext (Subtype.ext (funext fun x => ?_)))).trans
      (((interval (gluedPart (∅ : Set Ends) leftEnd)).classA 0).map_smul t
        (Manifold.IntervalForms.closedOne CarriedField.gluedPart_eq))
    ext v
    exact (hs x v).trans (mul_one t).symm

end Explicit

end FieldTheoryResults.BVBFV.GluedSeriesSanity

end
