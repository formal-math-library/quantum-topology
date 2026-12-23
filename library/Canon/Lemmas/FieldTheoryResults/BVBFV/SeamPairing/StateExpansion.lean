/-
States and their pushforwards as functions of fields on a part of the boundary.
-/
import Canon.Lemmas.Supplements.BVBFV.SeriesPushforward.Unique
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedRegular.PieceKernels
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Lagrangian.Value
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.Bounds
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPairing.Existence
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPairing.SeriesExpansion

/-!
# States as functions of boundary fields

On boundary fields followed by given variables the state on a space of residual fields is a finite
combination of sums over graphs on these fields followed by fewer variables.  At each order in the
vertices the same holds for its pushforward to smaller residual fields.  So at each order both are
finite sums of integrals of the fields in front of regular factors.  It follows that the states of
two pieces, on any residual fields, and their pushforwards have a pairing along the seam.

## Main definitions

* `FieldTheoryResults.BVBFV.ExpandsInFields`: formal functionals given by integrals of boundary fields.

## Main results

* `FieldTheoryResults.BVBFV.exists_state_append`: the combination.
* `FieldTheoryResults.BVBFV.expandsInFields_state`, `FieldTheoryResults.BVBFV.expandsInFields_pushforward`
* `FieldTheoryResults.BVBFV.exists_isSeriesSeamPairing_of_expandsInFields`: **the pairing.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {W : ResidualSpace P}
  {E F : List (W.gaugeData.variables ι).Point → StateRing}

/-- An even function of the residual fields alone leaves boundary fields in front to the other
factor. -/
theorem mul_append_of_isResidualOnly (hE : IsResidualOnly W.gaugeData E) (hd : HasDegree 0 E)
    {S : List (W.gaugeData.variables ι).Point} (hS : ∀ x ∈ S, CompositeIndex.block? x.1 ≠ none)
    (a : List (W.gaugeData.variables ι).Point) :
    mul E F (S ++ a) = mul E (fun l => F (S ++ l)) a := by
  induction S generalizing F with
  | nil => rfl
  | cons x S ih =>
    rw [List.cons_append, mul_cons, show insertion x E = 0 from
        funext fun l => hE _ ⟨x, List.mem_cons_self, hS x List.mem_cons_self⟩, zero_mul',
      Pi.zero_apply, zero_add, twist_eq_self_of_hasDegree hd,
      ih fun y hy => hS y (List.mem_cons_of_mem _ hy)]
    rfl

/-- A product with a function of the residual fields alone, without vertices, is a finite
combination of values of the other factor on all the boundary fields and some residual
variables. -/
theorem exists_mul_residualOnly_eq_sum (a : List (W.gaugeData.variables ι).Point)
    (hE : IsResidualOnly W.gaugeData E) (hC : ∀ l, ∃ x, E l = PowerSeries.C x) :
    ∃ L : List (LaurentPolynomial ℂ × List (W.gaugeData.variables ι).Point),
      (∀ t ∈ L, t.2.countP isFieldVariable = a.countP isFieldVariable) ∧
      ∀ F, mul E F a = (L.map fun t => PowerSeries.C t.1 * F t.2).sum := by
  induction a generalizing E with
  | nil =>
    obtain ⟨x, hx⟩ := hC []
    exact ⟨[(x, [])], by simp, fun F => by simp [mul_nil, hx]⟩
  | cons y a ih =>
    obtain ⟨L₂, hL₂, h₂⟩ := ih (E := twist ((W.gaugeData.variables ι).degree y.1) E)
      (fun l hl => by rw [twist, hE l hl, mul_zero]) fun l => by
        obtain ⟨x, hx⟩ := hC l
        exact ⟨koszulSign _ ((W.gaugeData.variables ι).degree y.1)
          ((W.gaugeData.variables ι).listDegree l) * x, by rw [twist, hx]; simp [koszulSign]⟩
    have hcons : ∀ F, mul (twist ((W.gaugeData.variables ι).degree y.1) E) (insertion y F) a =
        ((L₂.map fun t => (t.1, y :: t.2)).map fun t => PowerSeries.C t.1 * F t.2).sum :=
      fun F => by rw [h₂, List.map_map]; rfl
    by_cases hy : CompositeIndex.block? y.1 = none
    · obtain ⟨L₁, hL₁, h₁⟩ := ih (E := insertion y E)
        (fun l ⟨x, hx, hb⟩ => hE _ ⟨x, List.mem_cons_of_mem _ hx, hb⟩) fun l => hC _
      refine ⟨L₁ ++ L₂.map fun t => (t.1, y :: t.2), fun t ht => ?_, fun F => ?_⟩
      · have hy' : isFieldVariable y = false := by simp [isFieldVariable, hy]
        rcases List.mem_append.1 ht with ht | ht
        · rw [hL₁ t ht, List.countP_cons_of_neg (by simp [hy'])]
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
          simp [hL₂ u hu, hy']
      · rw [mul_cons, h₁, hcons, List.map_append, List.sum_append]
    · refine ⟨L₂.map fun t => (t.1, y :: t.2), fun t ht => ?_, fun F => ?_⟩
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
        simp [List.countP_cons, hL₂ u hu]
      · rw [mul_cons, hcons, show insertion y E = 0 from
          funext fun l => hE _ ⟨y, List.mem_cons_self, hy⟩, zero_mul', Pi.zero_apply, zero_add]

variable [Fintype ι] {W' : ResidualSpace P}

/-- Contractions are combinations of derivatives along residual coordinates. -/
theorem isDerivativeCombination_contractionExp
    (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) (N : ℕ) :
    IsDerivativeCombination fun X : List (W.gaugeData.variables ι).Point → StateRing =>
      contractionExp c N X := by
  have h : ∀ j, IsDerivativeCombination fun X : List (W.gaugeData.variables ι).Point → StateRing =>
      (scaledContraction c)^[j] X := fun j => by
    induction j with
    | zero => exact isDerivativeCombination_id
    | succ j ih =>
      simp only [Function.iterate_succ_apply']
      exact ih.scaledContraction c
  refine isDerivativeCombination_sum _ fun j _ => ?_
  simp only [algebraMap_eq_constantCoefficient, constantCoefficient]
  exact (h j).smul _

/-- Boundary fields in front of a substitution of residual coordinates. -/
theorem comap_substitutionMap_append {inA : Bool} {A : Set P.N} {k : ℕ}
    (hA : A ⊆ bif inA then P.aPart else P.aPartᶜ) (i : Fin k → ι) {u : Fin k → ℕ}
    (β : ∀ r, formsOn P A (u r)) (M : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ)
    (b : List (W'.gaugeData.variables ι).Point) :
    comap (substitutionMap M) F (List.ofFn (fun r => letterVariable W' hA (i r) (β r)) ++ b) =
      comap (substitutionMap M)
        (fun b' => F (List.ofFn (fun r => letterVariable W hA (i r) (β r)) ++ b')) b := by
  have h := comap_map_append (substitutionMap M)
    (fun r : Fin k => letterVariable W' hA (i r) (β r)) (fun r => letterVariable W hA (i r) (β r))
    (fun r => rfl) F (List.finRange k) b
  simpa only [List.map_ofFn, List.ofFn_eq_map] using h

variable [DecidableEq ι] {V : BFLikeTheory n P.M (1 : ι → ℤ)}
  {Ψ : List (W.fields ι).Point → StateRing} {M : Bool → W'.Res → W.Res → ℝ}
  {K₀ : Bool → Submodule ℝ (W.Res → ℝ)} {Φ : List (W'.fields ι).Point → StateRing}

/-- **A state on boundary fields followed by given variables** is a finite combination of sums over
graphs on these fields followed by the given fields and some of the given residual variables. -/
theorem exists_state_append (hΨ : W.IsState V Ψ) (a : List (W.gaugeData.variables ι).Point) :
    ∃ L : List (LaurentPolynomial ℂ × List (W.gaugeData.variables ι).Point),
      (∀ t ∈ L, t.2.countP isFieldVariable = a.countP isFieldVariable) ∧
      ∀ S, (∀ x ∈ S, CompositeIndex.block? x.1 ≠ none) → Ψ (S ++ a) =
        (L.map fun t => PowerSeries.C t.1 * feynmanState V.toInteraction W.gaugeData P.orientation
          P.boundaryOrientation (S ++ t.2)).sum := by
  obtain ⟨z, e, -, rfl⟩ := isState_iff.1 hΨ
  obtain ⟨z', hz'⟩ := (exists_exp_residualAction_eq_C (ι := ι) W).1
  obtain ⟨L, hL, h⟩ := exists_mul_residualOnly_eq_sum a (isResidualOnly_exp_residualAction W)
    fun l => ⟨z' l, hz' l⟩
  refine ⟨L.map fun t => (hbarMonomial z e * t.1, t.2), fun t ht => ?_, fun S hS => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact hL u hu
  · rw [Pi.smul_apply, smul_eq_mul, ResidualSpace.state,
      mul_append_of_isResidualOnly (isResidualOnly_exp_residualAction W)
        (hasDegree_exp_residualAction W) hS, h, ← List.sum_map_mul_left, List.map_map]
    simp [Function.comp_def, mul_assoc]

/-- **The dependence of a state on fields on a part of the boundary has an expansion.** -/
theorem hasFieldExpansion_state (hΨ : W.IsState V Ψ) {inA : Bool} {A : Set P.N}
    (hA : A ⊆ bif inA then P.aPart else P.aPartᶜ) (a : List (W.fields ι).Point) :
    HasFieldExpansion W.gaugeData A (fieldSeries inA Ψ a) := fun k i K => by
  obtain ⟨L, hL, h⟩ := exists_state_append hΨ a
  have h' := HasSeriesExpansion.list_sum (K := K) fun t ht =>
    (hasSeriesExpansion_feynmanState V.toInteraction W hA i (hL t ht)).C_mul t.1
  refine Submodule.subset_span ⟨K, _, ⟨_, h'⟩, fun e p β hβ =>
    congrArg (fun x => (PowerSeries.coeff K x).coeff e) (h _ ?_)⟩
  exact List.forall_mem_ofFn_iff.2 fun r => Option.some_ne_none _

/-- **The dependence of the pushforward of a state on fields on a part of the boundary has an
expansion.** -/
theorem hasFieldExpansion_pushforward (hΨ : W.IsState V Ψ)
    (h : W.IsPushforward W' M (componentSubspace ι K₀) Ψ Φ) {inA : Bool} {A : Set P.N}
    (hA : A ⊆ bif inA then P.aPart else P.aPartᶜ) (a : List (W'.fields ι).Point) :
    HasFieldExpansion W.gaugeData A (fieldSeries inA Φ a) := fun k i K => by
  obtain ⟨⟨c, T, -, -, hag⟩, -⟩ := exists_contraction_of_isPushforward hΨ h
  obtain ⟨N, hN⟩ := (hag (!inA) K (a.map (sideWeight (G := W'.gaugeData) !inA)).sum).exists
  obtain ⟨z', hz'⟩ := (exists_exp_residualAction_eq_C (ι := ι) W').1
  obtain ⟨L, hL, hmul⟩ := exists_mul_residualOnly_eq_sum a (isResidualOnly_exp_residualAction W')
    fun l => ⟨z' l, hz' l⟩
  obtain ⟨D, hD, hcon⟩ := isDerivativeCombination_contractionExp (W := W) (ι := ι) c N
  set F := feynmanState V.toInteraction W.gaugeData P.orientation P.boundaryOrientation
  set S : (u : Fin k → ℕ) → (∀ r, formsOn P A (u r)) → List (W.gaugeData.variables ι).Point :=
    fun _ β => List.ofFn fun r => letterVariable W hA (i r) (β r)
  have hterm : ∀ t ∈ L, ∀ b ∈ (substitutionMap (componentMatrix ι M)).choices t.2, ∀ d ∈ D,
      HasSeriesExpansion W.gaugeData inA A K
        (a.countP (isFieldVariable (G := W'.gaugeData))) fun u β => F (d.2 ++ (S u β ++ b)) := by
    intro t ht b hb d hd
    have hcount : (d.2 ++ b).countP (isFieldVariable (G := W.gaugeData)) =
        a.countP (isFieldVariable (G := W'.gaugeData)) := by
      have hmap := map_eq_of_mem_choices (f := isFieldVariable (G := W.gaugeData))
        (f' := isFieldVariable (G := W'.gaugeData)) _ (fun x y hy => by
          have h := (kind_of_mem_apply_substitutionMap _ x y hy).2
          simpa [isResidualVariable, isFieldVariable] using congrArg not h) hb
      rw [List.countP_append, List.countP_eq_zero.2 fun x hx => by
        simp [isFieldVariable, hD d hd x hx], zero_add, ← hL t ht]
      exact (List.countP_map (p := id) ..).symm.trans
        ((congrArg (List.countP id) hmap).trans (List.countP_map ..))
    refine ((hasSeriesExpansion_feynmanState V.toInteraction W hA i hcount).koszulSign_mul
      ((W.gaugeData.variables ι).listDegree d.2)
      fun s => (k : ℤ) * _root_.BVBFV.compositeDegree n inA 1 - s).congr fun u β => ?_
    refine congrArg _ ((GluedRegular.formalFunctionals_swap_blocks
      (feynmanState_mem_formalFunctionals W.deg_le (feynmanStateConverges W V.toInteraction))
      d.2 (S u β) b).trans (congrArg (fun s => koszulSign StateRing _ s * _) ?_))
    simp only [S, GradedSpace.listDegree, List.map_ofFn, List.sum_ofFn]
    show ∑ r, (_root_.BVBFV.compositeDegree n inA 1 - (u r : ℤ)) = _
    simp [Finset.sum_sub_distrib]
  have hexp := (HasSeriesExpansion.list_sum fun t ht => (HasSeriesExpansion.list_sum fun b hb =>
    HasSeriesExpansion.list_sum fun d hd => (hterm t ht b hb d hd).C_mul d.1).C_mul t.1).C_mul T
  refine Submodule.subset_span ⟨K, _, ⟨_, hexp⟩, fun e p β hβ =>
    congrArg (fun x : LaurentPolynomial ℂ => x.coeff e) ?_⟩
  refine (hN _ ?_ K le_rfl).trans (congrArg _ ?_)
  · have h0 : ((sideVariables W'.deg inA i β).map
        (sideWeight (G := W'.gaugeData) !inA)).sum = 0 := by
      rw [sideVariables, List.map_ofFn, List.sum_ofFn]
      simp [sideWeight, CompositeIndex.block?]
    rw [List.map_append, List.sum_append, h0, zero_add]
  · have hS : ∀ x ∈ sideVariables W'.deg inA i β, CompositeIndex.block? x.1 ≠ none :=
      List.forall_mem_ofFn_iff.2 fun r => Option.some_ne_none _
    refine congrArg (PowerSeries.C T * ·) ((mul_append_of_isResidualOnly
      (isResidualOnly_exp_residualAction W') (hasDegree_exp_residualAction W') hS a).trans
        ((hmul _).trans ?_))
    refine congrArg List.sum (List.map_congr_left fun t _ => congrArg (PowerSeries.C t.1 * ·) ?_)
    exact (comap_substitutionMap_append hA i (fun r => ⟨(β r).1, (β r).2.1, hβ r⟩) _ t.2).trans
      (congrArg List.sum (List.map_congr_left fun b _ => hcon F _))

/-- The functional `f` is formal, its dependence on fields on either part of the boundary has
expansions with the propagator of `W`, and at each order it vanishes on many of these fields. -/
structure ExpandsInFields (W : ResidualSpace P) {ρ : Type} {deg : ρ → ℕ}
    (f : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing) : Prop where
  mem : f ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) StateRing
  expansion {inA : Bool} {A : Set P.N} (hA : A ⊆ bif inA then P.aPart else P.aPartᶜ)
    (a : List (compositeSpace n P.N ι ρ P.aPart deg).Point) :
    HasFieldExpansion W.gaugeData A (fieldSeries inA f a)
  bound (inA : Bool) (a : List (compositeSpace n P.N ι ρ P.aPart deg).Point) (K : ℕ) :
    ∃ m, ∀ k, m < k → ∀ (i : Fin k → ι) (p : Fin k → Fin (n + 1)) β, ∀ K' ≤ K,
      PowerSeries.coeff K' (f (sideVariables deg inA i (p := p) β ++ a)) = 0

/-- **A state expands in boundary fields.** -/
theorem expandsInFields_state (hΨ : W.IsState V Ψ) : ExpandsInFields W Ψ where
  mem := by
    obtain ⟨z, e, -, rfl⟩ := isState_iff.1 hΨ
    exact Submodule.smul_mem _ _ (state_mem_formalFunctionals _ _)
  expansion := hasFieldExpansion_state hΨ
  bound := (hasLetterBound_of_isState hΨ).exists_forall_sideVariables

/-- **The pushforward of a state expands in boundary fields.** -/
theorem expandsInFields_pushforward (hΨ : W.IsState V Ψ)
    (h : W.IsPushforward W' M (componentSubspace ι K₀) Ψ Φ) : ExpandsInFields W Φ where
  mem := Supplements.SeriesPushforward.mem_of_isSeriesPushforward h.2
  expansion := hasFieldExpansion_pushforward hΨ h
  bound := (exists_contraction_of_isPushforward hΨ h).2.exists_forall_sideVariables

section Pairing

variable {M₁ M₂ M : PolarisedManifold n} (G : BoundaryGluing M₂ M₁ M) {W₂ : ResidualSpace M₂}
  {W₁ : ResidualSpace M₁}

omit [DecidableEq ι] in
/-- **Functionals that expand in boundary fields have a pairing along the seam.** -/
theorem exists_isSeriesSeamPairing_of_expandsInFields {ρ₂ ρ₁ : Type} {deg₂ : ρ₂ → ℕ}
    {deg₁ : ρ₁ → ℕ} {Ψ₂ : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing}
    {Ψ₁ : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing}
    (h₂ : ExpandsInFields W₂ Ψ₂) (h₁ : ExpandsInFields W₁ Ψ₁) :
    ∃ F, IsSeriesSeamPairing G Ψ₂ Ψ₁ F :=
  exists_isSeriesSeamPairing (gd₂ := W₂.gaugeData) (gd₁ := W₁.gaugeData) rfl W₂.smooth_propagator
    rfl W₁.smooth_propagator h₂.mem h₁.mem (h₂.expansion fun _ h => G.seam₁_spec.2.2.2.2 h)
    (h₁.expansion fun _ h => G.seam₂_spec.2.2.2.2 h) fun a K =>
      (h₂.bound false a K).imp fun _ hm k hk i p β _ => hm k hk i p β

/-- **The states of two pieces have a pairing along the seam**, on any residual fields. -/
theorem exists_isSeriesSeamPairing_state {V₂ : BFLikeTheory n M₂.M (1 : ι → ℤ)}
    {V₁ : BFLikeTheory n M₁.M (1 : ι → ℤ)} {Ψ₂ : List (W₂.fields ι).Point → StateRing}
    {Ψ₁ : List (W₁.fields ι).Point → StateRing} (h₂ : W₂.IsState V₂ Ψ₂) (h₁ : W₁.IsState V₁ Ψ₁) :
    ∃ F, IsSeriesSeamPairing G Ψ₂ Ψ₁ F :=
  exists_isSeriesSeamPairing_of_expandsInFields G (expandsInFields_state h₂)
    (expandsInFields_state h₁)

end Pairing

end FieldTheoryResults.BVBFV
