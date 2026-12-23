/-
A term of the boundary operator in terms of the faces of configuration spaces.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.Collapse.Constants
import Canon.Lemmas.FieldTheoryResults.BVBFV.Collapse.Face
import Canon.Lemmas.FieldTheoryResults.BVBFV.Collapse.Fields
import Canon.Lemmas.FieldTheoryResults.BVBFV.Collapse.Value
import Canon.FieldTheoryResults.BVBFV.BoundaryOperator

/-!
# A collapsing subgraph in the boundary operator

## Main results

* `FieldTheoryResults.BVBFV.boundaryFaceForm_eq_wedgeForm`: the form of a face is that of the subgraph times
  the composite fields.
* `FieldTheoryResults.BVBFV.collapseScalar_mul_collapsedValue`: so is its term in the boundary operator.

This file contains lemmas and auxiliary definitions only.
-/

open Filter MeasureTheory Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W : ResidualSpace P} {G : GaugeData n P.M P.N}
  {ι : Type} {V : BFLikeTheory n P.M (1 : ι → ℤ)} {inA : Bool} {S : List (G.variables ι).Point}
  {k : ℕ} (Γ : CollapsingGraph V inA k (blockWord S))

/-- The degree of a face. -/
theorem internalDegree_eq (hS : IsOnPart G inA S) :
    internalDegree V.toInteraction G Γ.monomial S Γ.partner = ((fieldData G S).map Prod.fst).sum +
      ((∑ v, V.coeffDegree (Γ.monomial v)) + Γ.edges.length * n) := by
  rw [length_edges Γ hS]
  exact internalDegree_eq_add (V := V.toInteraction) Γ.monomial Γ.partner

/-- The degree of the form of a face. -/
theorem boundaryFaceDegree_eq (hS : IsOnPart G inA S)
    (hdim : Γ.fibreDim ≤ (∑ v, V.coeffDegree (Γ.monomial v)) + Γ.edges.length * n) :
    boundaryFaceDegree V.toInteraction G S Γ.monomial Γ.partner =
      Γ.formDegree + ((fieldData G S).map Prod.fst).sum := by
  change internalDegree V.toInteraction G Γ.monomial S Γ.partner - Γ.fibreDim = _
  rw [internalDegree_eq Γ hS, CollapsingGraph.formDegree]
  omega

/-- The sign between a face and the product of the form of a subgraph with the fields. -/
def faceSign : ℤˣ :=
  Γ.sign * (sortingSign (actionOrder V.toInteraction G Γ.monomial S
      (collapsedRank V.toInteraction G Γ.monomial S Γ.partner HalfEdge.position)) *
    ((∑ v, V.coeffDegree (Γ.monomial v) : ℕ) * ((fieldData G S).map Prod.snd).sum +
      fieldExponent (fieldData G S) + ((∑ v, V.coeffDegree (Γ.monomial v) : ℕ) + Γ.formDegree) *
        (((fieldData G S).map Prod.fst).sum : ℕ) : ℤ).negOnePow)

/-- **A face is the form of the subgraph times the fields.** -/
theorem boundaryFaceForm_eq_wedgeForm (hincl : G.incl = P.incl) (hpart : G.aPart = P.aPart)
    (heta : G.eta = W.propagator) (hS : IsOnPart G inA S)
    (hdim : Γ.fibreDim ≤ (∑ v, V.coeffDegree (Γ.monomial v)) + Γ.edges.length * n) (y : P.N) :
    (⟨boundaryFaceDegree V.toInteraction G S Γ.monomial Γ.partner,
        boundaryFaceForm V.toInteraction G S Γ.monomial Γ.partner P.boundaryOrientation inA y⟩ :
      HomForm (EuclideanSpace ℝ (Fin n))) =
      ⟨Γ.formDegree + ((fieldData G S).map Prod.fst).sum, signValue (faceSign Γ) •
        wedgeForm _ (⟨Γ.formDegree, W.collapseForm Γ y⟩ ::
          (List.finRange (boundaryCount G S)).map fun b =>
            @boundaryForm _ _ _ _ _ _ _ _ _ G S ((boundaryPositions G S).get b) y)⟩ := by
  classical
  set B := (List.finRange (boundaryCount G S)).map fun b =>
    boundaryForm (G := G) ((boundaryPositions G S).get b) y
  set Q := ((fieldData G S).map Prod.fst).sum with hQ
  have hdeg := internalDegree_eq Γ hS
  have hf : Γ.fibreDim = k * (n + 1) + boundaryCount G S * n := rfl
  have hd := boundaryFaceDegree_eq Γ hS hdim
  refine Eq.trans (congrArg (Sigma.mk _) ?_) (congrArg (fun q =>
    (⟨q, signValue (faceSign Γ) • wedgeForm q (⟨Γ.formDegree, W.collapseForm Γ y⟩ :: B)⟩ :
      HomForm (EuclideanSpace ℝ (Fin n)))) hd)
  by_cases hy : y ∈ (bif inA then G.aPart else G.aPartᶜ)
  swap
  · have h0 : (⟨Γ.formDegree, W.collapseForm Γ y⟩ : HomForm (EuclideanSpace ℝ (Fin n))) =
        ⟨Γ.formDegree, (0 : ℝ) • 0⟩ := by
      rw [zero_smul]
      exact congrArg (Sigma.mk _) (if_neg (hpart ▸ hy))
    rw [h0, wedgeForm_smul_cons (E := EuclideanSpace ℝ (Fin n)), zero_smul, smul_zero]
    exact if_neg fun h => hy h.1
  have hη := fun _ : BVBFV.HalfEdge V.toInteraction G Γ.monomial S =>
    (heta ▸ W.smooth_propagator : IsSmoothOnTwoPoints P G.eta)
  obtain ⟨Γ', pos, hΓ'⟩ := exists_faceGraph (V := V.toInteraction) (τ := Γ.monomial)
    (η := fun _ => ⟨n, G.eta⟩) hη hS (isCollapsedGraph_partner hS Γ).1
  refine (boundaryFaceForm_eq hincl hΓ' P.boundaryOrientation inA y y).trans ?_
  rw [if_pos (hdeg ▸ hf ▸ (hdim.trans (Nat.le_add_left _ _)))]
  have hv := variedFaceForm_eq (W := W) Γ hincl hS P.boundaryOrientation hy (d := Γ.formDegree)
    ((Nat.add_comm _ _).trans hd.symm)
  refine (congrArg (_ • ·) ((congrArg (fun η => variedFaceForm (V := V.toInteraction)
    (τ := Γ.monomial) (fun _ => ⟨n, η⟩) Γ.partner P.boundaryOrientation inA _ y) heta).trans
      hv)).trans ?_
  have hc : (⟨Γ.formDegree, W.collapseForm Γ y⟩ : HomForm (EuclideanSpace ℝ (Fin n))) =
      ⟨Γ.formDegree, signValue Γ.sign •
        relativeSign P.boundaryOrientation y (k + boundaryCount G S) •
          ∫ u in relativeDomain (boundaryCount G S),
            fibreContraction Γ.formDegree relativeFrame (W.collapseFactors Γ y u)⟩ := by
    rw [smul_smul]
    exact congrArg (Sigma.mk _) (if_pos (hpart ▸ hy))
  rw [hc, wedgeForm_smul_cons (E := EuclideanSpace ℝ (Fin n)) _ (_ • _)]
  refine (smul_smul _ _ _).trans (Eq.trans (congrArg (· • _) ?_) (smul_smul _ _ _).symm)
  rw [← signValue_negOnePow]
  refine (signValue_mul _ _).symm.trans (Eq.trans (congrArg signValue ?_) (signValue_mul _ _))
  have hpar := internalParity_eq_negOnePow (V := V.toInteraction) (S := S) Γ.monomial Γ.partner y
  rw [faceSign, mul_comm (Γ.sign * _), ← mul_assoc, Int.units_mul_self, one_mul]
  refine (mul_assoc _ _ _).trans (congrArg (_ * ·) ((congrArg (· * _) hpar).trans ?_))
  rw [← Int.negOnePow_add]
  have hring : ∀ (r e : ℤ) (X d q : ℕ),
      X * r + e + ((X * q + d * q : ℕ) : ℤ) = X * r + e + (X + d) * q := by
    intros
    push_cast
    ring
  exact congrArg Int.negOnePow (hring _ _ _ _ _)

/-- The face of a subgraph with less degree than the dimension of its fibre is zero. -/
theorem boundaryFaceForm_eq_zero (hincl : G.incl = P.incl) (heta : G.eta = W.propagator)
    (hS : IsOnPart G inA S)
    (hdim : ¬Γ.fibreDim ≤ (∑ v, V.coeffDegree (Γ.monomial v)) + Γ.edges.length * n) (y : P.N) :
    boundaryFaceForm V.toInteraction G S Γ.monomial Γ.partner P.boundaryOrientation inA y = 0 := by
  have hdeg := internalDegree_eq Γ hS
  by_cases hfull : k * (n + 1) + boundaryCount G S * n ≤
      internalDegree V.toInteraction G Γ.monomial S Γ.partner
  swap
  · exact if_neg fun h => hfull h.2
  have hPj := (isCollapsedGraph_partner hS Γ).1
  have hη := fun _ : BVBFV.HalfEdge V.toInteraction G Γ.monomial S =>
    (heta ▸ W.smooth_propagator : IsSmoothOnTwoPoints P G.eta)
  obtain ⟨Γ', pos, hΓ'⟩ := exists_faceGraph (V := V.toInteraction) (τ := Γ.monomial)
    (η := fun _ => ⟨n, G.eta⟩) hη hS hPj
  refine (boundaryFaceForm_eq hincl hΓ' P.boundaryOrientation inA y y).trans
    ((congrArg (_ • ·) (variedFaceForm_eq_zero_of_lt (V := V.toInteraction) (τ := Γ.monomial) hincl
      hη hS hPj ?_ P.boundaryOrientation y)).trans (smul_zero _))
  change internalDegree V.toInteraction G Γ.monomial S Γ.partner - Γ.fibreDim < _
  change Γ.fibreDim ≤ _ at hfull
  omega

/-- The degrees of composite fields. -/
theorem sum_compositeDegree (hS : IsOnPart G inA S) :
    ∑ b, compositeDegree n inA (blockWord S b).length =
      ((fieldData G S).map Prod.snd).sum + (((fieldData G S).map Prod.fst).sum : ℕ) := by
  rw [sum_map_fieldData, sum_map_fieldData, Nat.cast_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have key : ∀ (x : CompositeIndex ι G.Res) {J : List ι}, CompositeIndex.block? x = some (inA, J) →
      compositeDegree n inA J.length =
        (G.variables ι).degree x + (variableFormDegree G x : ℤ) := by
    rintro (z | ⟨b, I, q⟩) J h
    · simp [CompositeIndex.block?] at h
    · obtain ⟨rfl, rfl⟩ : b = inA ∧ I.1 = J := by simpa [CompositeIndex.block?] using h
      exact (sub_add_cancel _ _).symm
  obtain ⟨J, hJ⟩ := hS (S.get ((boundaryPositions G S).get b)) (List.get_mem _ _)
  rw [← key _ hJ, blockWord, blockAt, hJ]
  rfl

/-- The signs of a term. -/
theorem sign_mul_faceSign (hS : IsOnPart G inA S)
    (hdim : Γ.fibreDim ≤ (∑ v, V.coeffDegree (Γ.monomial v)) + Γ.edges.length * n) :
    Γ.sign * (sortingSign (actionOrder V.toInteraction G Γ.monomial S
        (collapsedRank V.toInteraction G Γ.monomial S Γ.partner HalfEdge.position)) *
      ((n * Γ.edges.length + Γ.fibreDim : ℤ) *
        ∑ b, compositeDegree n inA (blockWord S b).length).negOnePow) * faceSign Γ =
      (Γ.formDegree * ((fieldData G S).map Prod.snd).sum + fieldExponent (fieldData G S) :
        ℤ).negOnePow := by
  have hd : (Γ.formDegree : ℤ) =
      (∑ v, V.coeffDegree (Γ.monomial v) : ℕ) + (Γ.edges.length : ℤ) * n - Γ.fibreDim := by
    rw [CollapsingGraph.formDegree, Nat.cast_sub hdim]
    push_cast
    rfl
  have hs : ∀ s t a b : ℤˣ, s * (t * a) * (s * (t * b)) = a * b := fun s t a b => by
    rw [show s * (t * a) * (s * (t * b)) = s * s * (t * t) * (a * b) by ac_rfl,
      Int.units_mul_self, Int.units_mul_self, one_mul, one_mul]
  rw [faceSign, hs, ← Int.negOnePow_add, Int.negOnePow_eq_iff, sum_compositeDegree hS, hd]
  exact ⟨Γ.fibreDim * ((fieldData G S).map Prod.snd).sum + (n * Γ.edges.length +
    (∑ v, V.coeffDegree (Γ.monomial v) : ℕ)) * (((fieldData G S).map Prod.fst).sum : ℕ), by ring⟩

/-- A subgraph with less degree than the dimension of its fibre has no form. -/
theorem collapseForm_eq_zero {m : ℕ} {I : Fin m → List ι} (Γ : CollapsingGraph V inA k I)
    (hdim : ¬Γ.fibreDim ≤ (∑ v, V.coeffDegree (Γ.monomial v)) + Γ.edges.length * n) :
    W.collapseForm Γ = 0 := by
  have hdeg : ∀ y u, degreeSum (W.collapseFactors Γ y u) =
      (∑ v, V.coeffDegree (Γ.monomial v)) + Γ.edges.length * n := fun y u => by
    refine (degreeSum_append _ _).trans (congrArg₂ (· + ·) ((degreeSum_map _ _ _).trans
      (Fin.sum_univ_def _).symm) ((degreeSum_map _ (fun _ => n) _).trans ?_))
    simp
  refine funext fun y => ?_
  by_cases hy : y ∈ (bif inA then P.aPart else P.aPartᶜ)
  swap
  · exact if_neg hy
  have hint : ∫ u in relativeDomain m, fibreContraction Γ.formDegree relativeFrame
      (W.collapseFactors Γ y u) = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun u => ContinuousAlternatingMap.ext fun v => ?_)
    refine (fibreContraction_apply _ _ _).trans (wedgeValue_of_degreeSum_ne ?_ _)
    rw [hdeg, CollapsingGraph.formDegree]
    change _ ≠ _ - Γ.fibreDim + Γ.fibreDim
    omega
  exact (if_pos hy).trans ((congrArg (_ • ·) hint).trans (smul_zero
    (A := EuclideanSpace ℝ (Fin n) [⋀^Fin Γ.formDegree]→L[ℝ] ℝ) _))

/-- The signs of a constant and of a value. -/
theorem constantCoefficient_mul_signValue_smul (c : ℂ) (e : ℤ) {s t u : ℤˣ} (h : s * t = u)
    (v : StateRing) : constantCoefficient (c * ((s : ℤ) : ℂ)) e * signValue t • v =
      hbarPower c e * (((u : ℤ) : StateRing) * v) := by
  rw [← h, mul_comm c, ← unit_mul_constantCoefficient, signValue, Int.cast_smul_eq_zsmul,
    zsmul_eq_mul, Units.val_mul, Int.cast_mul, hbarPower, constantCoefficient]
  ring

/-- The data of the faces with the propagator of `W` and any forms for the residual fields. -/
abbrev ResidualSpace.dataWith (W : ResidualSpace P) {ρ : Type} [Fintype ρ] {deg : ρ → ℕ}
    (chi : (r : ρ) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (deg r)]→L[ℝ] ℝ)
    (chiDual : (r : ρ) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - deg r)]→L[ℝ] ℝ) :
    GaugeData n P.M P.N where
  incl := P.incl
  aPart := P.aPart
  Res := ρ
  deg := deg
  chi := chi
  chiDual := chiDual
  eta := W.propagator

section Term

variable {ρ : Type} [Fintype ρ] {deg : ρ → ℕ}
  {chi : (r : ρ) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (deg r)]→L[ℝ] ℝ}
  {chiDual : (r : ρ) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - deg r)]→L[ℝ] ℝ}
  {S : List ((W.dataWith chi chiDual).variables ι).Point}
  (Γ : CollapsingGraph V inA k (blockWord S))
  {F : List ((W.dataWith chi chiDual).variables ι).Point → StateRing}
  {rest : List ((W.dataWith chi chiDual).variables ι).Point}

/-- **A term of the boundary operator** in terms of a face. -/
theorem collapseScalar_mul_collapsedValue (hS : IsOnPart (W.dataWith chi chiDual) inA S)
    (hF : ∀ i (c : ℝ) v, F (⟨i, c • v⟩ :: rest) = c • F (⟨i, v⟩ :: rest)) :
    collapseScalar V.toInteraction (W.dataWith chi chiDual) inA Γ.monomial S Γ.partner *
      collapsedValue (W.dataWith chi chiDual) P.boundaryOrientation inA
        (externalWord V.toInteraction (W.dataWith chi chiDual) Γ.monomial S Γ.partner) _
        (boundaryFaceForm V.toInteraction (W.dataWith chi chiDual) S Γ.monomial Γ.partner
          P.boundaryOrientation inA) F rest =
      hbarPower (((k + 1).factorial : ℂ)⁻¹ * (-Complex.I) ^ Γ.loops *
          ((-1) ^ (n + 1) * Complex.I) ^ Γ.derivatives) (Γ.loops + Γ.derivatives) *
        valueAtField P.boundaryOrientation inA Γ.word (S.foldl timesField (1, W.sideForm Γ)) F
          rest := by
  obtain ⟨h1, h2, h3⟩ := foldl_timesField (R := StateRing) (1, W.sideForm Γ) hS
  generalize S.foldl timesField ((1 : StateRing), W.sideForm Γ) = L at h1 h2 h3 ⊢
  obtain ⟨a, σ⟩ := L
  have hL : valueAtField P.boundaryOrientation inA Γ.word (a, σ) F rest =
      a * valueAtField P.boundaryOrientation inA Γ.word (1, σ) F rest := by
    rw [valueAtField, valueAtField, one_mul]
  rw [hL, word_eq Γ hS]
  generalize externalWord V.toInteraction (W.dataWith chi chiDual) Γ.monomial S Γ.partner = J
  by_cases hdim : Γ.fibreDim ≤ (∑ v, V.coeffDegree (Γ.monomial v)) + Γ.edges.length * n
  · have hface := boundaryFaceForm_eq_wedgeForm (W := W) Γ rfl rfl rfl hS hdim
    have hα := collapsedValue_eq_smul (oN := P.boundaryOrientation) (inA := inA) (J := J) hF
      (c := signValue (faceSign Γ)) (σ := σ) ((boundaryFaceDegree_eq Γ hS hdim).trans h2.symm)
      fun y => (hface y).trans (congrArg (fun b : HomForm (EuclideanSpace ℝ (Fin n)) =>
          (⟨b.1, signValue (faceSign Γ) • b.2⟩ : HomForm _)) (h3 y)).symm
    refine (congrArg₂ (· * ·) (collapseScalar_eq Γ hS) hα).trans ?_
    generalize valueAtField P.boundaryOrientation inA J (1, σ) F rest = v
    exact (constantCoefficient_mul_signValue_smul _ _ (sign_mul_faceSign Γ hS hdim) v).trans
      (congrArg (fun x => hbarPower _ _ * (x * v)) (h1.trans (one_mul _)).symm)
  · have hσ : σ = ⟨σ.1, 0⟩ := Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun y => ?_)))
    · rw [hσ, valueAtField_zero_of_smul hF, mul_zero, mul_zero]
      refine mul_eq_zero_of_right _ ((collapsedValue_eq_smul hF (c := 0) (σ := ⟨_, 0⟩) rfl fun y =>
        congrArg (Sigma.mk _) ?_).trans (zero_smul ℝ _))
      exact (boundaryFaceForm_eq_zero (W := W) Γ rfl rfl hS hdim y).trans (smul_zero _).symm
    · have h0 : (W.sideForm Γ).2.1 y = 0 := congrFun (collapseForm_eq_zero (W := W) Γ hdim) y
      have hz : ∀ {p q : ℕ} {α : EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ},
          (⟨p, α⟩ : HomForm (EuclideanSpace ℝ (Fin n))) = ⟨q, 0⟩ → α = 0 := by
        rintro p q α ⟨⟩
        rfl
      exact hz ((h3 y).trans (congrArg (Sigma.mk _) ((congrArg (fun a : EuclideanSpace ℝ (Fin n)
        [⋀^Fin Γ.formDegree]→L[ℝ] ℝ => wedgeForm _ (⟨_, a⟩ :: _)) h0).trans
          (wedgeForm_zero_cons _ _ _))))

end Term

end FieldTheoryResults.BVBFV
