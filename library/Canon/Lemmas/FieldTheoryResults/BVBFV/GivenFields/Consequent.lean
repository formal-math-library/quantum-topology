/-
The glued state is the state of the glued manifold for a consequent gauge fixing.
-/
import Canon.Lemmas.Supplements.BVBFV.SeriesPushforward.Unique
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.ConsequentExistence
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.StateGluing
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.Cohomological
import Canon.Lemmas.FieldTheoryResults.BVBFV.RestrictedTheory
import Canon.FieldTheoryResults.BVBFV.Proofs.GraphGluedStates

/-!
# Gluing gives the state of the whole

The states of two pieces with a choice of residual fields and propagators are glued: the fields on
the seam are integrated out, and then the redshirt fields.  The first integral joins the graphs of
the pieces, which gives the state of the whole with the residual fields of both pieces.  The second
gives the state of the whole with the consequent choice of residual fields and propagators.

## Main results

* `FieldTheoryResults.BVBFV.isSeriesSeamPairing_iff_joined`: the integral over the fields on the seam.
* `FieldTheoryResults.BVBFV.isSeriesPushforward_iff_isState`: the integral over the redshirt fields.
* `FieldTheoryResults.BVBFV.isGluedState_ofBases_iff_consequent`: **the glued state is the state of the
  whole.**
* `FieldTheoryResults.BVBFV.isGluedState_iff_consequent`: so it is for any residual fields of the pieces.

This file contains lemmas only.
-/

open scoped Manifold ContDiff
open BVBFV QuantisationTheory.BVBFV FurtherTheorems.BVBFVGluing Supplements.ZeroSection

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open ResidualSpace

section Redshirts

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂}

/-- **A splitting along the seam has redshirts**: dual bases of `σ₁(L₁^×)` and `σ₂(L₂^×)`. -/
theorem exists_redshirts_of_splitting (C : SeamSplitting G) (g₁ : GaugeFixing P₁)
    (g₂ : GaugeFixing P₂) :
    ∃ (J : Type) (_ : Fintype J) (deg : J → ℕ) (e : ∀ j, P₁.cohomologyA (deg j))
      (f : ∀ j, P₂.cohomologyB (n - deg j)),
      (∀ i j, (i = j → seamProduct G g₁ g₂ (f i) (e j) = 1) ∧
        (i ≠ j → seamProduct G g₁ g₂ (f i) (e j) = 0)) ∧
      (∀ {p q : ℕ} (a : P₁.cohomologyA p) (b : P₂.cohomologyB q), seamProduct G g₁ g₂ b a =
        ∑ j, seamProduct G g₁ g₂ b (e j) * seamProduct G g₁ g₂ (f j) a) ∧
      (∀ j, ∃ x ∈ C.crossA (deg j), C.sectionA _ x = e j) ∧
      ∀ j, ∃ y ∈ C.crossB (n - deg j), C.sectionB _ y = f j := by
  have hfin := P₂.finiteDimensional_cohomologyB
  let s := fun p => (G.poincare (n - p) p).compl₁₂
    ((LinearMap.range (G.seamB (n - p))).subtype ∘ₗ (C.crossB (n - p)).subtype)
    ((LinearMap.range (G.seamA p)).subtype ∘ₗ (C.crossA p).subtype)
  choose r f e hef hs using fun p => exists_dual_families (s p)
  have h0 : ∀ {p q : ℕ} (a : P₁.cohomologyA p) (b : P₂.cohomologyB q), q + p ≠ n →
      G.classSeamPairing p q b a = 0 := fun a b h => by rw [G.classSeamPairing_eq_zero h]; rfl
  have hfe : ∀ p i j, G.classSeamPairing p (n - p) (C.sectionB _ (f p i).1)
      (C.sectionA _ (e p j).1) = if i = j then 1 else 0 := fun p i j => by
    rw [classSeamPairing_eq, C.seamB_sectionB, C.seamA_sectionA]
    exact hef p i j
  have key : ∀ p (a : P₁.cohomologyA p) (b : P₂.cohomologyB (n - p)),
      G.classSeamPairing p (n - p) b a = ∑ j, G.classSeamPairing p (n - p) b
        (C.sectionA _ (e p j).1) * G.classSeamPairing p (n - p) (C.sectionB _ (f p j).1) a := by
    intro p a b
    obtain ⟨x, hx, u, hu, ea⟩ := Submodule.mem_sup.1 ((codisjoint_iff.1 (C.isCompl_crossA p).2).ge
      (Submodule.mem_top (x := (⟨G.seamA p a, a, rfl⟩ : LinearMap.range (G.seamA p)))))
    obtain ⟨y, hy, v, hv, eb⟩ := Submodule.mem_sup.1
      ((codisjoint_iff.1 (C.isCompl_crossB (n - p)).2).ge
        (Submodule.mem_top (x := (⟨G.seamB _ b, b, rfl⟩ : LinearMap.range (G.seamB (n - p))))))
    simp only [Submodule.mem_comap, BoundaryGluing.orthogonalA, Submodule.mem_iInf,
      LinearMap.mem_ker, Submodule.subtype_apply] at hu
    simp only [Submodule.mem_comap, BoundaryGluing.orthogonalB, Submodule.mem_iInf,
      LinearMap.mem_ker, LinearMap.flip_apply, Submodule.subtype_apply] at hv
    have ha : ∀ z : LinearMap.range (G.seamB (n - p)),
        G.poincare (n - p) p z (G.seamA p a) = G.poincare (n - p) p z x := fun z => by
      obtain ⟨b', hb'⟩ := z.2
      rw [show G.seamA p a = x + u from congrArg Subtype.val ea.symm, map_add, ← hb', hu, add_zero]
    have hb : ∀ z : LinearMap.range (G.seamA p),
        G.poincare (n - p) p (G.seamB _ b) z = G.poincare (n - p) p y z := fun z => by
      obtain ⟨a', ha'⟩ := z.2
      rw [show G.seamB _ b = y + v from congrArg Subtype.val eb.symm, map_add, LinearMap.add_apply,
        ← ha', hv, add_zero]
    simp only [classSeamPairing_eq, C.seamB_sectionB, C.seamA_sectionA, ha, hb]
    rw [show G.poincare (n - p) p (G.seamB _ b) (G.seamA p a) = _ from hb ⟨_, a, rfl⟩]
    exact (ha y).trans (hs p ⟨y, hy⟩ ⟨x, hx⟩)
  simp only [seamProduct_eq]
  refine ⟨(p : Fin (n + 1)) × Fin (r p), inferInstance, fun j => j.1,
    fun j => C.sectionA _ (e j.1 j.2).1, fun j => C.sectionB _ (f j.1 j.2).1,
    fun i j => ⟨?_, fun hij => ?_⟩, fun {p q} a b => ?_, fun j => ⟨_, (e j.1 j.2).2, rfl⟩,
    fun j => ⟨_, (f j.1 j.2).2, rfl⟩⟩
  · rintro rfl
    exact (hfe _ _ _).trans (if_pos rfl)
  · obtain ⟨p, i⟩ := i
    obtain ⟨p', j⟩ := j
    by_cases hp : p = p'
    · subst hp
      exact (hfe _ _ _).trans (if_neg fun h => hij (congrArg (Sigma.mk p) h))
    · refine h0 _ _ fun h => hp (Fin.ext ?_)
      have := p.2
      dsimp only at h
      omega
  · by_cases hpq : q + p = n
    · obtain rfl : q = n - p := by omega
      rw [key, Fintype.sum_sigma]
      symm
      refine Finset.sum_eq_single (⟨p, by omega⟩ : Fin (n + 1)) (fun p' _ hp' => ?_)
        fun h => absurd (Finset.mem_univ _) h
      refine Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left (h0 _ _ fun h => hp' ?_) _
      exact Fin.ext (show (p' : ℕ) = p by dsimp only at h; omega)
    · rw [h0 _ _ hpq]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      by_cases h : q + j.1 = n
      · refine mul_eq_zero_of_right _ (h0 _ _ fun h' => hpq ?_)
        have := j.1.2
        dsimp only at h'
        omega
      · exact mul_eq_zero_of_left (h0 _ _ h) _

/-- **Every reduced embedding belongs to a consequent gauge fixing.** -/
theorem exists_consequentGaugeFixing (c₁ : ResidualBases g₁) (c₂ : ResidualBases g₂)
    {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g} (hΦ : IsReducedEmbedding G Φ) :
    ∃ k : ConsequentGaugeFixing G g₁ g₂, k.toPieces = Φ := by
  have hb := fun Q : PolarisedManifold n => isResidualPairing_residualPairing Q
  have hc := hΦ.isCompatibleIdentification (hb P₁) (hb P₂) (hb P)
  obtain ⟨C, f₁, f₂, rfl⟩ := hΦ
  obtain ⟨chi, chiDual, eta, hJ⟩ := exists_isJoinedForms G c₁ c₂
  obtain ⟨J, hJf, deg, e, f, hdual, hcomplete, he, hf⟩ := exists_redshirts_of_splitting C g₁ g₂
  exact ⟨{
    toPieces := C.embedding f₁ f₂
    isCompatible := ⟨_, _, _, hb P₁, hb P₂, hb P, hc⟩
    Redshirt := J
    deg := deg
    redshirtA := e
    redshirtB := f
    dual := hdual
    complete := hcomplete
    orthogonalA := fun j p x => by
      obtain ⟨y, hy, h⟩ := hf j
      rw [wedgeIntegral_rep, ← h]
      exact C.mem_annihilatorA.1 (C.splitA f₁ f₂ p _).2.2 _ y hy
    orthogonalB := fun j q y => by
      obtain ⟨x, hx, h⟩ := he j
      rw [wedgeIntegral_rep, ← h]
      exact C.mem_annihilatorB.1 (C.splitB f₁ f₂ q _).1.2 _ x hx
    repA := fun p x => ∑ r, pairCoordinateA c₁ c₂ _ _ r • degreeCast p (chi r)
    isGluedFieldA_repA := fun p x => isGluedFieldA_combination hJ _ _
    repB := fun q y => ∑ r, pairCoordinateB c₁ c₂ _ _ r • degreeCast q (chiDual r)
    isGluedFieldB_repB := fun q y => isGluedFieldB_combination hJ _ _
    propagator := eta + crossSum (fun j => -(-1 : ℝ) ^ (n * (deg j + 1)))
      (fun j => (∑ r, pairCoordinateA c₁ c₂ (e j) 0 r • degreeCast (deg j) (chi r) :
        Form P (deg j)))
      fun j => (∑ r, pairCoordinateB c₁ c₂ 0 (f j) r • degreeCast (n - deg j) (chiDual r) :
        Form P (n - deg j))
    isGlued_propagator := ⟨eta, _, _, isGluedPropagator_joined hJ,
      fun j => isGluedFieldA_combination hJ _ _, fun j => isGluedFieldB_combination hJ _ _,
      fun x u => by
        refine Eq.trans (congrArg (eta x u + ·) (crossSum_apply _ _ _ x u)) ?_
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => neg_mul _ _)⟩ }, rfl⟩

end Redshirts

/-- Monomials in `ħ` are multiplied one after the other. -/
theorem smul_monomials {α : Type*} (Ψ : α → StateRing) (z₁ z₂ z₀ : ℂ) (e₁ e₂ e₀ : ℤ) :
    constantCoefficient (z₁ * z₂ * z₀) (e₁ + e₂ + e₀) • Ψ =
      constantCoefficient z₀ e₀ • (constantCoefficient z₁ e₁ * constantCoefficient z₂ e₂) • Ψ := by
  rw [smul_smul]
  refine congrArg (· • Ψ) ?_
  rw [constantCoefficient_mul]
  exact (constantCoefficient_mul _ _ _ _).symm.trans (mul_comm _ _)

section States

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂} {g : GaugeFixing P} {c₁ : ResidualBases g₁}
  {c₂ : ResidualBases g₂} {c : ResidualBases g} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Interaction n P.M ι} {V₁ : Interaction n P₁.M ι} {V₂ : Interaction n P₂.M ι}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : (p : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}

omit [DecidableEq ι] in
/-- **The integral over the fields on the seam** of the states of the pieces is the state of the
glued manifold with the residual fields of both pieces: their torsions, the exponential of the form
of the seam on residual fields, and the sum over graphs with the joined forms. -/
theorem isSeriesSeamPairing_iff_joined (hn : n ≠ 0) (W : GluedInteraction G V V₁ V₂)
    (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta) {z₁ z₂ : ℂ} {e₁ e₂ : ℤ} (hz₁ : z₁ ≠ 0)
    (hz₂ : z₂ ≠ 0) {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing} :
    IsSeriesSeamPairing (deg₂ := (ofBases c₁).deg) (deg₁ := (ofBases c₂).deg) G
        (constantCoefficient z₁ e₁ •
          feynmanState V₁ c₁.gaugeData P₁.orientation P₁.boundaryOrientation)
        (constantCoefficient z₂ e₂ •
          feynmanState V₂ c₂.gaugeData P₂.orientation P₂.boundaryOrientation) F ↔
      F = (constantCoefficient z₁ e₁ * constantCoefficient z₂ e₂) •
        mul (exp (seamQuadratic G c₁ c₂)) (feynmanState V (joinedData c₁ c₂ G chi chiDual eta)
          P.orientation P.boundaryOrientation) := by
  have h := (isSeriesSeamPairing_feynmanState_iff hz₁ hz₂).2
    (GluedState.isCompositeSeamPairing_smul G
      (isCompositeSeamPairing_joined G c₁ c₂ (Nat.one_le_iff_ne_zero.2 hn) W hJ) z₁ z₂ e₁ e₂)
  exact ⟨fun hF => hF.eq h, fun hF => hF ▸ h⟩

/-- The lines of the redshirts are fields `A` of the first piece and `B` of the second. -/
theorem pairedLine_redshirts_eq_zero (k : ConsequentGaugeFixing G g₁ g₂)
    (y : Bool × ι × k.Redshirt) :
    let v := pairedLine (redshirtFst c₁ c₂ k) (redshirtSnd c₁ c₂ k) y
    (∀ i r, v (true, i, Sum.inr r) = 0) ∧ ∀ i r, v (false, i, Sum.inl r) = 0 := by
  obtain ⟨_ | _, j, l⟩ := y <;> refine ⟨fun i r => ?_, fun i r => ?_⟩ <;>
    simp only [pairedLine, componentVector, redshirtFst, redshirtSnd, pairCoordinateA,
      pairCoordinateB] <;> by_cases h : i = j <;> simp [h, coordinateA, coordinateB]

/-- So are all their combinations. -/
theorem eq_zero_of_mem_span_redshirts (k : ConsequentGaugeFixing G g₁ g₂)
    {v : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ}
    (hv : v ∈ Submodule.span ℝ (Set.range fun r =>
      pairedLine (redshirtFst c₁ c₂ k) (redshirtSnd c₁ c₂ k) (lineEquiv ι k.Redshirt r))) :
    (∀ i r, v (true, i, Sum.inr r) = 0) ∧ ∀ i r, v (false, i, Sum.inl r) = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨r, rfl⟩ := hv
    exact pairedLine_redshirts_eq_zero k _
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | add v w _ _ hv hw =>
    exact ⟨fun i r => by rw [Pi.add_apply, hv.1, hw.1, add_zero],
      fun i r => by rw [Pi.add_apply, hv.2, hw.2, add_zero]⟩
  | smul a v _ hv =>
    exact ⟨fun i r => by rw [Pi.smul_apply, hv.1, smul_zero],
      fun i r => by rw [Pi.smul_apply, hv.2, smul_zero]⟩

open Classical in
/-- **The integral over the redshirt fields** of the state with the residual fields of both pieces
is the state of the consequent gauge fixing. -/
theorem exists_isFibreIntegral_redshirts (k : ConsequentGaugeFixing G g₁ g₂) (hV : V.IsUnimodular)
    (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (hconv : FeynmanStateConverges V (joinedData c₁ c₂ G chi chiDual eta) P.orientation
      P.boundaryOrientation) :
    ∃ κ₀, IsFibreIntegral n P.aPart (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) c.gaugeData.deg
      (identificationMatrix c₁ c₂ c ι k.toPieces) (Submodule.span ℝ (Set.range fun r =>
        pairedLine (redshirtFst c₁ c₂ k) (redshirtSnd c₁ c₂ k) (lineEquiv ι k.Redshirt r)))
      (mul (exp (seamQuadratic G c₁ c₂))
        (feynmanState V (joinedData c₁ c₂ G chi chiDual eta) P.orientation P.boundaryOrientation))
      (consequentState c k V) κ₀ := by
  obtain ⟨b₁, b₂, b, hb₁, hb₂, hb, hΦ⟩ := k.isCompatible
  have hfam := isPairedFamily_redshirts c₁ c₂ c k
  have hD : ∀ r s, joinedDegree c₁ c₂ s ≠ joinedDegree c₁ c₂ r + 1 →
      chiDifferential G c₁ c₂ r s = 0 := fun r s h => by
    rcases r with r | r <;> rcases s with s | s <;> first | rfl | exact if_neg h
  obtain ⟨hdeg, horth, hdual, hspan⟩ := hfam.frame (n := n) (ι := ι) (deg' := c.gaugeData.deg) hD
    (sum_identificationRow_mul hb₁ hb₂ hb hΦ)
    (fun _ _ _ => identificationRow_eq_zero c₁ c₂ c k.toPieces)
    (fun t s => (sum_identificationRow_chiDifferential hb₁ hb₂ hΦ t s).1)
    (fun t s => (sum_identificationRow_chiDifferential hb₁ hb₂ hΦ t s).2)
  have hexp := isSeriesExpectation_consequentState c k hV hJ hconv
  rw [← identificationMatrix_eq_row] at hexp hspan horth
  refine Supplements.exists_isFibreIntegral_of_frame G hb₁ hb₂ hb hΦ
    (e := fun r => pairedLine (redshirtFst c₁ c₂ k) (redshirtSnd c₁ c₂ k)
      (lineEquiv ι k.Redshirt r))
    (f := fun r => pairedConjugate n (chiDifferential G c₁ c₂) k.deg (redshirtFst c₁ c₂ k)
      (redshirtSnd c₁ c₂ k) (lineEquiv ι k.Redshirt r))
    (fun r => hdeg _) (fun r => horth _) (fun r s => ⟨(hdual _ _).1, (hdual _ _).2.trans ?_⟩) ?_
    (Matrix.det_ne_zero_of_right_inverse (pairedForm_mul n k.deg)) (fun r s => ?_) ?_ ?_ hexp
  · by_cases h : r = s
    · rw [if_pos h, if_pos (congrArg _ h)]
    · rw [if_neg h, if_neg fun e => h ((lineEquiv ι k.Redshirt).injective e)]
  · have h : ∀ {E : Type} (φ : Bool × ι × k.Redshirt → E),
        Set.range (fun r => φ (lineEquiv ι k.Redshirt r)) = Set.range φ := fun φ =>
      (lineEquiv ι k.Redshirt).surjective.range_comp φ
    rw [h, h, hspan]
  · exact (seamMatrix_pairedLine G c₁ c₂ (redshirtFst_eq_zero c₁ c₂ k) (redshirtSnd_eq_zero c₁ c₂ k)
      hfam.dual _ _).symm
  · refine feynmanState_mem_formalFunctionals (G := joinedData c₁ c₂ G chi chiDual eta) ?_ hconv
    rintro (r | r) <;> exact Nat.le_of_lt_succ r.1.2
  · exact coeff_zero_joinedState.2

/-- **Integrating the redshirt fields out of the pairing of the states of the pieces gives the state
of the consequent gauge fixing**, with its torsion. -/
theorem isSeriesPushforward_iff_isState (hn : n ≠ 0) (W : GluedInteraction G V V₁ V₂)
    (hV : V.IsUnimodular) {k : ConsequentGaugeFixing G g₁ g₂} (hk : IsReducedEmbedding G k.toPieces)
    {z₁ z₂ : ℂ} {e₁ e₂ : ℤ}
    (ht₁ : FieldTheoryResults.BVBFV.IsTorsionFactor c₁ (Fintype.card ι) (HahnSeries.single e₁ z₁))
    (ht₂ : FieldTheoryResults.BVBFV.IsTorsionFactor c₂ (Fintype.card ι) (HahnSeries.single e₂ z₂))
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hF : IsSeriesSeamPairing (deg₂ := (ofBases c₁).deg) (deg₁ := (ofBases c₂).deg) G
        (constantCoefficient z₁ e₁ •
          feynmanState V₁ c₁.gaugeData P₁.orientation P₁.boundaryOrientation)
        (constantCoefficient z₂ e₂ •
          feynmanState V₂ c₂.gaugeData P₂.orientation P₂.boundaryOrientation) F)
    (h0 : PowerSeries.coeff 0 (F []) ≠ 0)
    {Ψ : List (c.gaugeData.variables ι).Point → StateRing} :
    (let deg := Sum.elim (ofBases c₁).deg (ofBases c₂).deg
      let R := componentMatrix ι (reductionMatrix c₁ c₂ c k.toPieces)
      IsSeriesPushforward n P.aPart deg (ofBases c).deg R (Supplements.redshirtFields n deg R)
        F Ψ) ↔ k.IsState c V Ψ := by
  classical
  have hb := fun Q : PolarisedManifold n => isResidualPairing_residualPairing Q
  have hΦ := hk.isCompatibleIdentification (hb P₁) (hb P₂) (hb P)
  obtain ⟨chi, chiDual, eta, hJ⟩ := exists_isJoinedForms G c₁ c₂
  have hconv := feynmanStateConverges_joinedData G c₁ c₂ (Nat.one_le_iff_ne_zero.2 hn) W hJ
  obtain ⟨κ₀, hκ₀⟩ := exists_isFibreIntegral_redshirts (c := c) k hV hJ hconv
  obtain ⟨e₀, z₀, rfl⟩ : ∃ e z, κ₀ = HahnSeries.single e z := by
    obtain ⟨m, de, e, f, σ, q, g, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hκ₀
    exact ⟨_, _, rfl⟩
  have hF' := (isSeriesSeamPairing_iff_joined hn W hJ hz₁ hz₂).1 hF
  have hmul : constantCoefficient z₁ e₁ * constantCoefficient z₂ e₂ =
      (PowerSeries.C (hbarMonomial (z₁ * z₂) (e₁ + e₂)) : StateRing) :=
    constantCoefficient_mul _ _ _ _
  set L := Submodule.span ℝ (Set.range fun r =>
    pairedLine (redshirtFst c₁ c₂ k) (redshirtSnd c₁ c₂ k) (lineEquiv ι k.Redshirt r)) with hLdef
  have hpush : IsSeriesPushforward n P.aPart (Sum.elim (ofBases c₁).deg (ofBases c₂).deg)
      (ofBases c).deg (identificationMatrix c₁ c₂ c ι k.toPieces) L F
      (constantCoefficient (z₁ * z₂ * z₀) (e₁ + e₂ + e₀) • consequentState c k V) := by
    have h := hκ₀.smul (hbarMonomial (z₁ * z₂) (e₁ + e₂))
    rw [← hmul, ← hF'] at h
    exact (isSeriesPushforward_identificationMatrix_iff hk).2
      ⟨hF.1, _, z₀, e₀, h, smul_monomials _ z₁ z₂ z₀ e₁ e₂ e₀⟩
  have hL : Supplements.redshirtFields n (Sum.elim (ofBases c₁).deg (ofBases c₂).deg)
      (identificationMatrix c₁ c₂ c ι k.toPieces) = L := by
    obtain ⟨-, -, m, de, e, f, -, -, -, -, -, -, h, -⟩ := id hpush
    exact Supplements.redshirtFields_eq h fun v hv => eq_zero_of_mem_span_redshirts k hv
  have hT : ∀ {κ}, FieldTheoryResults.BVBFV.IsTorsionFactor c (Fintype.card ι) κ →
      HahnSeries.single (e₁ + e₂ + e₀) (z₁ * z₂ * z₀) = κ := fun {κ} ht => by
    have h := GluedState.torsionFactor_mul_of_factor (hb P₁) (hb P₂) (hb P) hΦ
      coeff_zero_joinedState.2 (fun h => one_ne_zero (coeff_zero_joinedState.1.symm.trans h))
      ⟨_, hκ₀⟩ ht₁ ht₂ ht
    rwa [HahnSeries.single_mul_single, HahnSeries.single_mul_single] at h
  change IsSeriesPushforward n P.aPart (Sum.elim (ofBases c₁).deg (ofBases c₂).deg) (ofBases c).deg
    (componentMatrix ι (reductionMatrix c₁ c₂ c k.toPieces)) (Supplements.redshirtFields n
      (Sum.elim (ofBases c₁).deg (ofBases c₂).deg)
      (componentMatrix ι (reductionMatrix c₁ c₂ c k.toPieces))) F Ψ ↔ _
  have e := componentMatrix_reductionMatrix (c₂ := c₁) (c₁ := c₂) (c := c) (ι := ι) k.toPieces
  rw [show Supplements.redshirtFields n (Sum.elim (ofBases c₁).deg (ofBases c₂).deg)
    (componentMatrix ι (reductionMatrix c₁ c₂ c k.toPieces)) = L from
      (congrArg (Supplements.redshirtFields n _) e).trans hL, e]
  constructor
  · intro h
    obtain ⟨κ, r, b, t, hr, ht, rfl⟩ := exists_isTorsionFactor_ofBases
      (fun _ b => exists_isRelativeTorsion_of_bases b) c (Fintype.card ι)
    have hκ : FieldTheoryResults.BVBFV.IsTorsionFactor c (Fintype.card ι) _ := ⟨r, b, t, hr, ht, rfl⟩
    refine ⟨_, _, (hT hκ).symm ▸ hκ, ?_⟩
    exact Supplements.SeriesPushforward.eq_of_isSeriesPushforward h0 h hpush
  · rintro ⟨e, z, ht, rfl⟩
    have h := constantCoefficient_congr (hT ht)
    exact h ▸ hpush

end States

section Theory

variable {n : ℕ} {ι : Type}

/-- The restriction of a unimodular theory is unimodular. -/
theorem isUnimodular_restrictTheory {M N : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]
    [IsManifold (𝓡∂ (n + 1)) ∞ N] [Fintype ι] [DecidableEq ι]
    {V : BFLikeTheory n M (1 : ι → ℤ)} (hV : V.toInteraction.IsUnimodular) {f : N → M}
    (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) :
    (restrictTheory V hf).toInteraction.IsUnimodular := fun w x q v => by
  let A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f x
  have key : ∀ t, wedgeValue [V.toInteraction.coeffAt t (f x)] (A ∘ v) =
      wedgeValue [(restrictTheory V hf).toInteraction.coeffAt t x] v := fun t =>
    (wedgeValue_map_comp [V.toInteraction.coeffAt t (f x)] A v).symm
  refine Eq.trans ?_ (hV w (f x) q (A ∘ v))
  unfold Interaction.loopCoefficient
  simp only [key]
  rfl

variable {P : PolarisedManifold n} [Fintype ι] [hd : DecidableEq ι] {W : ResidualSpace P}
  {V : BFLikeTheory n P.M (1 : ι → ℤ)} {g : GaugeFixing P}

open Classical in
/-- **The pushforward of a state to cohomological residual fields is the state there** for the gauge
fixing that is left. -/
theorem exists_isState_of_isPushforward (hV : V.toInteraction.IsUnimodular)
    {c : ResidualBases g} {M : Bool → (ofBases c).Res → W.Res → ℝ}
    {K : Bool → Submodule ℝ (W.Res → ℝ)} {Ψ : List (W.fields ι).Point → StateRing}
    (hΨ : W.IsState V Ψ) {Φ : List ((ofBases c).fields ι).Point → StateRing}
    (hΦ : W.IsPushforward (ofBases c) M (componentSubspace ι K) Ψ Φ) :
    ∃ f : GaugeFixing P,
      W.IsPushforward (ofBases (transportedBases c f)) M (componentSubspace ι K) Ψ Φ ∧
        (ofBases (transportedBases c f)).IsState V Φ := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨z, e, hz, rfl⟩ := isState_iff.1 hΨ
  obtain ⟨hM, -, Ψ₀, z₀, d₀, hL, rfl⟩ := isPushforward_iff.1 hΦ
  have hz0 := Supplements.ResidualTorsion.ne_zero_of_isTorsionFactor hz
  have hL' := hL.smul (hbarMonomial z⁻¹ (-e))
  rw [monomial_smul_cancel hz0] at hL'
  obtain ⟨K', hK', h⟩ := exists_state_reducedSpace_eq hV hM
    StatementNotions.BVBFV.mem_componentSubspace hL'
  refine ⟨GluedState.reducedFixing hM hK',
    ⟨GluedState.isResidualReduction_reducedBases hM hK', hΦ.2⟩,
    isState_iff.2 ⟨z * z₀, e + d₀, ?_, ?_⟩⟩
  · rw [← HahnSeries.single_mul_single]
    exact (isTorsionFactor_ofBases_iff (c := GluedState.reducedBases hM hK') ι).2
      ((isTorsionFactor_ofBases_iff (c := c) ι).1
        (isTorsionFactor_mul_fibreConstant hM hz ⟨_, hL'⟩))
  · have h' := h.trans (GluedState.feynmanState_reducedBases hM hK' V.toInteraction).symm
    have h2 : Ψ₀ = (PowerSeries.C (hbarMonomial z e) : StateRing) •
        (PowerSeries.C (hbarMonomial z⁻¹ (-e)) : StateRing) • Ψ₀ := by
      rw [monomial_smul_smul, inv_mul_cancel₀ hz0, neg_add_cancel]
      simp [hbarMonomial]
    rw [h2, monomial_smul_smul, MasterEquationFree.state_eq_feynmanState _ _ fun _ _ => rfl]
    exact congrArg ((PowerSeries.C (hbarMonomial (z * z₀) (e + d₀)) : StateRing) • ·) h'

end Theory

section Gluing

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M}
  {gf₁ : GaugeFixing M₁} {gf₂ : GaugeFixing M₂} {gf : GaugeFixing M} {c₂ : ResidualBases gf₂}
  {c₁ : ResidualBases gf₁} {c : ResidualBases gf} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : BFLikeTheory n M.M (1 : ι → ℤ)}

/-- **Gluing the states of the pieces on cohomological residual fields gives the state of the whole
with the consequent choice of residual fields and propagators.** -/
theorem isGluedSeries_iff_consequent (hn : n ≠ 0) (hV : V.toInteraction.IsUnimodular)
    {Ψ₂ : List ((ofBases c₂).fields ι).Point → StateRing}
    {Ψ₁ : List ((ofBases c₁).fields ι).Point → StateRing}
    {Ψ : List ((ofBases c).fields ι).Point → StateRing}
    (h₂ : (ofBases c₂).IsState (restrictTheory V G.contMDiff_fold_inl) Ψ₂)
    (h₁ : (ofBases c₁).IsState (restrictTheory V G.contMDiff_fold_inr) Ψ₁) :
    IsGluedSeries G c₂ c₁ c Ψ₂ Ψ₁ Ψ ↔ ∃ k : ConsequentGaugeFixing G gf₂ gf₁,
      IsReducedEmbedding G k.toPieces ∧ k.IsState c V.toInteraction Ψ := by
  have W : GluedInteraction G V.toInteraction
      (restrictTheory V G.contMDiff_fold_inl).toInteraction
      (restrictTheory V G.contMDiff_fold_inr).toInteraction :=
    gluedInteraction V.toInteraction (f₁ := ⟨_, G.contMDiff_fold_inl⟩)
      (f₂ := ⟨_, G.contMDiff_fold_inr⟩) rfl rfl
  have key : ∀ {k : ConsequentGaugeFixing G gf₂ gf₁} {F}, IsReducedEmbedding G k.toPieces →
      IsSeriesSeamPairing G Ψ₂ Ψ₁ F →
      ((let deg := Sum.elim (ofBases c₂).deg (ofBases c₁).deg
        let R := componentMatrix ι (reductionMatrix c₂ c₁ c k.toPieces)
        IsSeriesPushforward n M.aPart deg (ofBases c).deg R (Supplements.redshirtFields n deg R)
          F Ψ) ↔ k.IsState c V.toInteraction Ψ) := fun {k F} hk hF => by
    have h0 := coeff_zero_nil_ne_zero_of_seamPairing h₂ h₁ hF
    obtain ⟨z₂, e₂, ht₂, rfl⟩ := isState_iff.1 h₂
    obtain ⟨z₁, e₁, ht₁, rfl⟩ := isState_iff.1 h₁
    rw [MasterEquationFree.state_eq_feynmanState _ _ fun _ _ => rfl,
      MasterEquationFree.state_eq_feynmanState _ _ fun _ _ => rfl] at hF
    exact isSeriesPushforward_iff_isState hn W hV hk
      ((isTorsionFactor_ofBases_iff (c := c₂) ι).1 ht₂)
      ((isTorsionFactor_ofBases_iff (c := c₁) ι).1 ht₁)
      (Supplements.ResidualTorsion.ne_zero_of_isTorsionFactor ht₂)
      (Supplements.ResidualTorsion.ne_zero_of_isTorsionFactor ht₁) hF h0
  constructor
  · rintro ⟨Φ, F, hΦ, hF, h⟩
    obtain ⟨k, rfl⟩ := exists_consequentGaugeFixing c₂ c₁ hΦ
    exact ⟨k, hΦ, (key hΦ hF).1 h⟩
  · rintro ⟨k, hk, h⟩
    obtain ⟨F, hF⟩ := exists_isSeriesSeamPairing_state G h₂ h₁
    exact ⟨k.toPieces, F, hk, hF, (key hk hF).2 h⟩

/-- **The gluing of the states of two pieces is the state of the whole** with the consequent choice
of residual fields and propagators, as in the source's proposition. -/
theorem isGluedState_ofBases_iff_consequent (hn : n ≠ 0) (hV : V.toInteraction.IsUnimodular)
    {φ : List ((ofBases c).fields ι).Point → LaurentSeries ℂ} :
    IsGluedState G c (restrictTheory V G.contMDiff_fold_inl)
        (restrictTheory V G.contMDiff_fold_inr) (ofBases c₂) (ofBases c₁) φ ↔
      ∃ (k : ConsequentGaugeFixing G gf₂ gf₁) (Ψ : List ((ofBases c).fields ι).Point → StateRing),
        IsReducedEmbedding G k.toPieces ∧ k.IsState c V.toInteraction Ψ ∧ IsValueAtOne Ψ φ := by
  rw [isGluedState_ofBases_iff hn]
  constructor
  · rintro ⟨Ψ₂, Ψ₁, Ψ, h₂, h₁, h, hφ⟩
    obtain ⟨k, hk, h⟩ := (isGluedSeries_iff_consequent hn hV h₂ h₁).1 h
    exact ⟨k, Ψ, hk, h, hφ⟩
  · rintro ⟨k, Ψ, hk, h, hφ⟩
    obtain ⟨Ψ₂, h₂⟩ := exists_isState (W := ofBases c₂)
      (V := restrictTheory V G.contMDiff_fold_inl)
      (fun _ b => exists_isRelativeTorsion_of_bases b) gf₂
    obtain ⟨Ψ₁, h₁⟩ := exists_isState (W := ofBases c₁)
      (V := restrictTheory V G.contMDiff_fold_inr)
      (fun _ b => exists_isRelativeTorsion_of_bases b) gf₁
    exact ⟨Ψ₂, Ψ₁, Ψ, h₂, h₁, (isGluedSeries_iff_consequent hn hV h₂ h₁).2 ⟨k, hk, h⟩, hφ⟩

/-- **The glued state from any residual fields of the pieces** is the state of the whole with the
consequent choice of residual fields and propagators, once the acyclic residual fields of the pieces
are integrated out: this leaves the states of the pieces on cohomological residual fields. -/
theorem isGluedState_iff_consequent (hn : n ≠ 0) (hV : V.toInteraction.IsUnimodular)
    {W₂ : ResidualSpace M₂} {W₁ : ResidualSpace M₁}
    {φ : List ((ofBases c).fields ι).Point → LaurentSeries ℂ} :
    IsGluedState G c (restrictTheory V G.contMDiff_fold_inl)
        (restrictTheory V G.contMDiff_fold_inr) W₂ W₁ φ ↔
      ∃ (g₂ : GaugeFixing M₂) (g₁ : GaugeFixing M₁) (d₂ : ResidualBases g₂) (d₁ : ResidualBases g₁)
        (k : ConsequentGaugeFixing G g₂ g₁) (Ψ : List ((ofBases c).fields ι).Point → StateRing),
        (∃ R K Ψ₂ Φ₂, W₂.IsState (restrictTheory V G.contMDiff_fold_inl) Ψ₂ ∧
          W₂.IsPushforward (ofBases d₂) R (componentSubspace ι K) Ψ₂ Φ₂ ∧
          (ofBases d₂).IsState (restrictTheory V G.contMDiff_fold_inl) Φ₂) ∧
        (∃ R K Ψ₁ Φ₁, W₁.IsState (restrictTheory V G.contMDiff_fold_inr) Ψ₁ ∧
          W₁.IsPushforward (ofBases d₁) R (componentSubspace ι K) Ψ₁ Φ₁ ∧
          (ofBases d₁).IsState (restrictTheory V G.contMDiff_fold_inr) Φ₁) ∧
        IsReducedEmbedding G k.toPieces ∧ k.IsState c V.toInteraction Ψ ∧ IsValueAtOne Ψ φ := by
  constructor
  · rintro ⟨gf₂, gf₁, c₂, c₁, R₂, R₁, K₂, K₁, Ψ₂, Ψ₁, Φ₂, Φ₁, Φ, h₂, p₂, h₁, p₁, h, hφ⟩
    obtain ⟨g₂, q₂, s₂⟩ := exists_isState_of_isPushforward (isUnimodular_restrictTheory hV _) h₂ p₂
    obtain ⟨g₁, q₁, s₁⟩ := exists_isState_of_isPushforward (isUnimodular_restrictTheory hV _) h₁ p₁
    obtain ⟨k, hk, h⟩ := (isGluedSeries_iff_consequent hn hV s₂ s₁).1
      (StatementNotions.BVBFV.isGluedSeries_transported_iff.1 h)
    exact ⟨g₂, g₁, transportedBases c₂ g₂, transportedBases c₁ g₁, k, Φ,
      ⟨R₂, K₂, Ψ₂, Φ₂, h₂, q₂, s₂⟩, ⟨R₁, K₁, Ψ₁, Φ₁, h₁, q₁, s₁⟩, hk, h, hφ⟩
  · rintro ⟨g₂, g₁, d₂, d₁, k, Ψ, ⟨R₂, K₂, Ψ₂, Φ₂, h₂, p₂, s₂⟩, ⟨R₁, K₁, Ψ₁, Φ₁, h₁, p₁, s₁⟩, hk, h,
      hφ⟩
    exact ⟨g₂, g₁, d₂, d₁, R₂, R₁, K₂, K₁, Ψ₂, Ψ₁, Φ₂, Φ₁, Ψ, h₂, p₂, h₁, p₁,
      (isGluedSeries_iff_consequent hn hV s₂ s₁).2 ⟨k, hk, h⟩, hφ⟩

end Gluing

end FieldTheoryResults.BVBFV
