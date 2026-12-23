/-
The master equation for residual fields that are not closed.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.Assembly
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.GraphFaces
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.BoundaryFaceSum
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.InteriorFaceSum

/-!
# The master equation with residual fields that are not closed

If the forms carried by the residual variables are not closed, the differential of the integrand of
a graph has also the terms at the leaves.  When a linear field `L` on the residual coordinates
replaces a variable by one that carries the signed differential of its form, these terms are those
of the derivation by `L`, so the state satisfies the master equation with `(-1)^d i ħ` times this
derivation added.

## Main definitions

* `FieldTheoryResults.BVBFV.CarriesDifferential`: a variable that carries the signed differential.
* `FieldTheoryResults.BVBFV.leafSlotSet`: the places of the leaves among the factors.

## Main results

* `FieldTheoryResults.BVBFV.graphWeight_set_leaf`: one residual field differentiated.
* `FieldTheoryResults.BVBFV.coeff_leafDerivation_feynmanState`: the derivation on the state.
* `FieldTheoryResults.BVBFV.coeff_masterOperator_add_leafDerivation_eq_zero`: the master equation.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

/-- A derivation as a sum over the positions of the list. -/
theorem derivationAux_eq_sum {W : GradedSpace} {R : Type*} [CommRing R] {s : ℤ}
    (L : GradedMap W W s) (f : List W.Point → R) (pre l : List W.Point) :
    derivationAux L f pre l = ∑ a : Fin l.length,
      koszulSign R s (W.listDegree (pre ++ l.take a.1)) *
        ((L.apply (l.get a)).map fun y => f (pre ++ l.set a.1 y)).sum := by
  induction l generalizing pre with
  | nil => rfl
  | cons x l ih =>
    rw [derivationAux, ih]
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := l.length) _).symm
    simp [List.append_assoc]

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}

/-- The variable `z` belongs to the same component and side as the residual variable at `a`, has
one form degree more and a coordinate of one degree less, and carries the differential of its
field times the sign of its parameter. -/
def CarriesDifferential (a : Fin l.length) (z : (G.variables ι).Point) : Prop :=
  (∃ b j r r', (l.get a).1 = Sum.inl (b, j, r) ∧ z.1 = Sum.inl (b, j, r')) ∧
    variableFormDegree G z.1 = variableFormDegree G (l.get a).1 + 1 ∧
    (G.variables ι).degree z.1 = (G.variables ι).degree (l.get a).1 - 1 ∧
    ∀ x : M, residualForm (G := G) (l := [z]) 0 x =
      ⟨variableFormDegree G (l.get a).1 + 1,
        ((((G.variables ι).degree (l.get a).1).negOnePow : ℤ) : ℝ) •
          (show EuclideanSpace ℝ (Fin (n + 1))
              [⋀^Fin (variableFormDegree G (l.get a).1 + 1)]→L[ℝ] ℝ from
            Manifold.extDeriv (𝓡∂ (n + 1)) (residualFieldForm (G := G) a) x)⟩

/-- Both variables are residual. -/
theorem CarriesDifferential.block {a : Fin l.length} {z : (G.variables ι).Point}
    (h : CarriesDifferential a z) :
    CompositeIndex.block? z.1 = CompositeIndex.block? (l.get a).1 ∧
      CompositeIndex.block? (l.get a).1 = none := by
  obtain ⟨b, j, r, r', h₁, h₂⟩ := h.1
  exact ⟨by rw [h₁, h₂]; rfl, by rw [h₁]; rfl⟩

/-- The insertions may carry either variable. -/
theorem CarriesDifferential.isGraph_setPositions {a : Fin l.length} {z : (G.variables ι).Point}
    (h : CarriesDifferential a z) (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    IsGraph V G τ (l.set a.1 z) (graphTransport V (boundaryPositions_setPositions h.block.1)
      (block_setPositions h.block.1) τ P) ↔ IsGraph V G τ l P := by
  refine isGraph_graphTransport_of_canBeLeaf _ _ (fun g c => ?_) P
  simp only [HalfEdge.CanBeLeaf, field_relabel, get_setPositions]
  split
  next hc =>
    subst hc
    obtain ⟨b, j, r, r', h₁, h₂⟩ := h.1
    rw [h₁, h₂]
    constructor <;> rintro ⟨i, t, ⟨hf, e⟩ | ⟨hf, e⟩⟩ <;> cases e
    · exact ⟨j, r, Or.inl ⟨hf, rfl⟩⟩
    · exact ⟨j, r, Or.inr ⟨hf, rfl⟩⟩
    · exact ⟨j, r', Or.inl ⟨hf, rfl⟩⟩
    · exact ⟨j, r', Or.inr ⟨hf, rfl⟩⟩
  next => rfl

open Classical in
/-- The places of the leaves among the factors. -/
def leafSlotSet (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    Finset (Fin (graphSlots V G τ l P).length) :=
  Finset.univ.filter fun i => ∃ g a, (graphSlots V G τ l P).get i = Sum.inr g ∧ P g = Sum.inr a

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The leaves correspond to the residual variables. -/
theorem sum_leafSlotSet {A : Type*} [AddCommMonoid A]
    {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hP : IsGraph V G τ l P)
    (F : Fin (graphSlots V G τ l P).length → A) (W : Fin l.length → A)
    (hW : ∀ i g a, (graphSlots V G τ l P).get i = Sum.inr g → P g = Sum.inr a → W a = F i)
    (hW0 : ∀ a, CompositeIndex.block? (l.get a).1 ≠ none → W a = 0) :
    ∑ a, W a = ∑ i ∈ leafSlotSet P, F i := by
  classical
  rw [← Finset.sum_filter_of_ne (s := Finset.univ)
    (p := fun a => CompositeIndex.block? (l.get a).1 = none) fun a _ ha =>
      by_contra fun h => ha (hW0 a h)]
  symm
  have hget : ∀ i ∈ leafSlotSet P, ∃ g a,
      (graphSlots V G τ l P).get i = Sum.inr g ∧ P g = Sum.inr a := fun i hi =>
    (Finset.mem_filter.mp hi).2
  choose g a hg ha using hget
  refine Finset.sum_bij (fun i hi => a i hi) (fun i hi => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, block_eq_none_of_isGraph hP _ _ (ha i hi)⟩) ?_ ?_
    fun i hi => (hW i _ _ (hg i hi) (ha i hi)).symm
  · intro i hi i' hi' h
    have hgg : g i hi = g i' hi' :=
      (hP.2.2 _ (block_eq_none_of_isGraph hP _ _ (ha i hi))).unique (ha i hi) (h ▸ ha i' hi')
    exact List.nodup_iff_injective_get.mp (nodup_graphSlots P)
      ((hg i hi).trans (hgg ▸ (hg i' hi').symm))
  · intro c hc
    obtain ⟨u, hu, -⟩ := hP.2.2 c (Finset.mem_filter.mp hc).2
    have hmem : Sum.inr u ∈ graphSlots V G τ l P :=
      List.mem_append_right _ (List.mem_map.mpr ⟨u, List.mem_filter.mpr
        ⟨mem_insertionList u, by simp [HalfEdge.hasFactor, hu]⟩, rfl⟩)
    obtain ⟨i, hi⟩ := List.get_of_mem hmem
    have hi' : i ∈ leafSlotSet P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, u, c, hi, hu⟩
    have hgu : g i hi' = u := Sum.inr.inj ((hg i hi').symm.trans hi)
    exact ⟨i, hi', Sum.inr.inj ((ha i hi').symm.trans ((congrArg P hgu).trans hu))⟩

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

/-- **One residual field differentiated**: the weight on the list with `z` at `a`, with the sign
of the derivation, has the integral of the term of the differential at the leaf of `a`. -/
theorem graphWeight_set_leaf {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) {i : Fin (graphSlots V G τ l P).length} {g : HalfEdge V G τ l}
    (hi : (graphSlots V G τ l P).get i = Sum.inr g) {a : Fin l.length} (ha : P g = Sum.inr a)
    {z : (G.variables ι).Point} (hz : CarriesDifferential a z) :
    hbarMonomial ((((-1 * (G.variables ι).listDegree (l.take a.1)).negOnePow : ℤ) : ℂ)) 0 *
        graphWeight V G oM oN τ (l.set a.1 z)
          (graphTransport V (boundaryPositions_setPositions hz.block.1)
            (block_setPositions hz.block.1) τ P) =
      hbarMonomial (graphConstant P * configurationIntegral oM oN (differentialTerm P i))
        (graphExponent P) := by
  set hf := boundaryPositions_setPositions hz.block.1
  set hbl := block_setPositions hz.block.1
  set P' := graphTransport V hf hbl τ P
  have hP' : IsGraph V G τ (l.set a.1 z) P' := (hz.isGraph_setPositions P).mpr hP
  set u := ((G.variables ι).listDegree (l.take a.1)).negOnePow
  obtain ⟨-, hq, hD, hform⟩ := id hz
  have hzget : (l.set a.1 z).get (setPositions l a.1 z a) = z := by
    rw [get_setPositions, if_pos rfl]
  have hg' : P' (relabel V hf hbl τ g) = Sum.inr (setPositions l a.1 z a) :=
    (graphTransport_apply hf hbl P g).trans (by rw [ha]; rfl)
  have hterm : ∀ x y w, ((u : ℤ) : ℂ) * graphIntegrand V G τ (l.set a.1 z) P' x y w =
      differentialTerm P i x (y ∘ Fin.cast (boundaryCount_relabel hf).symm)
        (configurationCast n k (boundaryCount_relabel hf) ∘ w ∘
          Fin.cast (by rw [boundaryCount_relabel hf])) := by
    intro x y w
    have hd : slotDifferentialHom P x (y ∘ Fin.cast (boundaryCount_relabel hf).symm) (Sum.inr g) =
        ⟨variableFormDegree G (l.get a).1 + 1,
          (show EuclideanSpace ℝ (Fin (n + 1))
              [⋀^Fin (variableFormDegree G (l.get a).1 + 1)]→L[ℝ] ℝ from
            Manifold.extDeriv (𝓡∂ (n + 1)) (residualFieldForm (G := G) a)
              (g.point x (y ∘ Fin.cast (boundaryCount_relabel hf).symm))).compContinuousLinearMap
            (g.pointDeriv (y ∘ Fin.cast (boundaryCount_relabel hf).symm))⟩ := by
      show (⟨insertionDegree (P g) + 1, insertionDifferentialAt x _ g (P g)⟩ : HomForm _) = _
      rw [ha]
      rfl
    refine graphIntegrand_set_raised hz.block.1 hP hP' i hi (by simp [slotPosition, ha])
      (q := variableFormDegree G (l.get a).1) (D := (G.variables ι).degree (l.get a).1) ?_ ?_ x y hd
      ?_ w
    · simp [slotData, slotDegree, slotPosition, ha, insertionDegree, parameterDegree]
    · rw [show slotTransport V hf hbl τ (Sum.inr g) = Sum.inr (relabel V hf hbl τ g) from rfl]
      have hg'' := hg'
      simp only [P'] at hg''
      simp only [slotData, slotDegree, slotPosition, hg'', insertionDegree, Option.map_some,
        parameterDegree, hzget, hq, hD]
      refine Prod.ext (by push_cast; rfl) (congrArg some (Prod.ext rfl ?_))
      simp [setPositions]
    · rw [show slotTransport V hf hbl τ (Sum.inr g) = Sum.inr (relabel V hf hbl τ g) from rfl,
        slotHom_leaf hg' ((hbl a).trans (block_eq_none_of_isGraph hP g a ha)),
        residualForm_congr (l := [z]) (a := 0) hzget, hform, point_relabel hf hbl,
        pointDeriv_relabel hf hbl]
      exact congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun _ => rfl)
  have hval := BVBFV.configurationIntegral_mul_left oM oN ((u : ℤ) : ℂ)
    (graphIntegrand V G τ (l.set a.1 z) P')
  rw [funext fun x => funext fun y => funext fun w => hterm x y w,
    configurationIntegral_cast oM oN (boundaryCount_relabel hf)] at hval
  obtain ⟨hprod, hsum⟩ := prod_blockConstant_relabel hf hbl
  rw [graphWeight_eq, hbarMonomial_mul, hval, neg_one_mul, Int.negOnePow_neg, zero_add,
    graphConstant, graphConstant, graphExponent, graphExponent, edgeCount_graphTransport hf hbl,
    hprod, hsum]
  congr 1
  ring

variable {P : PolarisedManifold n}

open Classical in
/-- **The derivation on the state**: the terms of the differential at the leaves. -/
theorem coeff_leafDerivation_feynmanState {V : Interaction n P.M ι} {G : GaugeData n P.M P.N}
    (L : GradedMap (G.variables ι) (G.variables ι) (-1))
    (hL : ∀ (l : List (G.variables ι).Point) (a : Fin l.length),
      (∃ z, L.apply (l.get a) = [z] ∧ CarriesDifferential a z) ∨ (L.apply (l.get a) = [] ∧
        (CompositeIndex.block? (l.get a).1 = none →
          Manifold.extDeriv (𝓡∂ (n + 1)) (residualFieldForm (G := G) a) = 0)))
    (K : ℕ) (l : List (G.variables ι).Point) :
    PowerSeries.coeff K (constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
        derivation L (feynmanState V G P.orientation P.boundaryOrientation) l) =
      (K.factorial : ℂ)⁻¹ • ∑ τ : Fin K → V.Monomial,
        ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
          hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
            ∑ i ∈ leafSlotSet Γ, configurationIntegral P.orientation P.boundaryOrientation
              (differentialTerm Γ i))
            (graphExponent Γ + 1) := by
  set S := fun a : Fin l.length => ((L.apply (l.get a)).map fun z =>
    PowerSeries.coeff K (feynmanState V G P.orientation P.boundaryOrientation (l.set a.1 z))).sum
  set W : (τ : Fin K → V.Monomial) → (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) →
      Fin l.length → LaurentPolynomial ℂ := fun τ Γ a =>
    if h : ∃ z, L.apply (l.get a) = [z] ∧ CarriesDifferential a z then
      hbarMonomial (((-1 * (G.variables ι).listDegree (l.take a.1)).negOnePow : ℤ) : ℂ) 0 *
        graphWeight V G P.orientation P.boundaryOrientation τ (l.set a.1 h.choose)
          (graphTransport V (boundaryPositions_setPositions h.choose_spec.2.block.1)
            (block_setPositions h.choose_spec.2.block.1) τ Γ)
    else 0 with hW
  have hS : ∀ a, hbarMonomial
      (((-1 * (G.variables ι).listDegree (l.take a.1)).negOnePow : ℤ) : ℂ) 0 * S a =
      (K.factorial : ℂ)⁻¹ • ∑ τ : Fin K → V.Monomial,
        ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l), W τ Γ a := by
    intro a
    by_cases h : ∃ z, L.apply (l.get a) = [z] ∧ CarriesDifferential a z
    · have hSa : S a = PowerSeries.coeff K
          (feynmanState V G P.orientation P.boundaryOrientation (l.set a.1 h.choose)) := by
        refine (congrArg (fun t => (List.map (fun z => PowerSeries.coeff K
          (feynmanState V G P.orientation P.boundaryOrientation (l.set a.1 z))) t).sum)
          h.choose_spec.1).trans ?_
        rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hSa, coeff_feynmanState, mul_smul_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.mul_sum]
      refine (Finset.sum_equiv (graphTransport V
        (boundaryPositions_setPositions h.choose_spec.2.block.1)
        (block_setPositions h.choose_spec.2.block.1) τ)
        (fun Γ => by simp [h.choose_spec.2.isGraph_setPositions])
        fun Γ _ => ?_).symm
      simp only [W, dif_pos h]
    · have hSa : S a = 0 := by
        show (List.map _ (L.apply (l.get a))).sum = _
        rw [((hL l a).resolve_left h).1]
        rfl
      rw [hSa, mul_zero]
      refine (smul_eq_zero.mpr (Or.inr ?_)).symm
      exact Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Γ _ => by simp only [W, dif_neg h]
  have hterm : ∀ (τ : Fin K → V.Monomial), ∀ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
      hbarMonomial ((-1) ^ (n + 1) * Complex.I) 1 * ∑ a, W τ Γ a =
        hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
          ∑ i ∈ leafSlotSet Γ, configurationIntegral P.orientation P.boundaryOrientation
            (differentialTerm Γ i)) (graphExponent Γ + 1) := fun τ Γ hΓ => by
    have hΓ' := (Finset.mem_filter.mp hΓ).2
    have key : ∀ i g a, (graphSlots V G τ l Γ).get i = Sum.inr g → Γ g = Sum.inr a →
        W τ Γ a = hbarMonomial (graphConstant Γ *
          configurationIntegral P.orientation P.boundaryOrientation (differentialTerm Γ i))
          (graphExponent Γ) := by
      intro i g a hi ha
      by_cases h : ∃ z, L.apply (l.get a) = [z] ∧ CarriesDifferential a z
      · simp only [W, dif_pos h]
        exact graphWeight_set_leaf hΓ' hi ha h.choose_spec.2
      · simp only [W, dif_neg h]
        have hcl := ((hL l a).resolve_left h).2 (block_eq_none_of_isGraph hΓ' g a ha)
        rw [configurationIntegral_differentialTerm_eq_zero i ?_, mul_zero, hbarMonomial_zero]
        intro x y
        rw [hi]
        show insertionDifferentialAt x y g (Γ g) = 0
        rw [ha]
        show (show EuclideanSpace ℝ (Fin (n + 1))
            [⋀^Fin (variableFormDegree G (l.get a).1 + 1)]→L[ℝ] ℝ from
          Manifold.extDeriv (𝓡∂ (n + 1)) (residualFieldForm (G := G) a)
            (g.point x y)).compContinuousLinearMap (g.pointDeriv y) = 0
        rw [hcl]
        rfl
    have key0 : ∀ a, CompositeIndex.block? (l.get a).1 ≠ none → W τ Γ a = 0 := fun a ha => by
      have h : ¬∃ z, L.apply (l.get a) = [z] ∧ CarriesDifferential a z :=
        fun ⟨z, _, hz⟩ => ha hz.block.2
      simp only [W, dif_neg h]
    rw [sum_leafSlotSet hΓ' _ (W τ Γ) key key0, ← hbarMonomial_sum, ← Finset.mul_sum,
      hbarMonomial_mul, ← mul_assoc, add_comm (1 : ℤ) (graphExponent Γ)]
  rw [coeff_constantCoefficient_mul, derivation, derivationAux_eq_sum, map_sum]
  simp only [List.nil_append, coeff_koszulSign_mul, map_list_sum, List.map_map, Function.comp_def]
  rw [Finset.sum_congr rfl fun a _ => hS a, ← Finset.smul_sum, Finset.sum_comm, mul_smul_comm,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl (hterm τ)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- Every term of the differential is at an edge, at a boundary vertex or at a leaf, or
vanishes. -/
theorem configurationIntegral_differentialIntegrand_eq_three {V : Interaction n P.M ι}
    {G : GaugeData n P.M P.N} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hG : IsStokesGaugeData P G)
    (hΓ : IsGraph V G τ l Γ) :
    configurationIntegral P.orientation P.boundaryOrientation (differentialIntegrand Γ) =
      (∑ i ∈ edgeSlotSet Γ,
          configurationIntegral P.orientation P.boundaryOrientation (differentialTerm Γ i)) +
        (∑ i ∈ boundarySlotSet Γ,
          configurationIntegral P.orientation P.boundaryOrientation (differentialTerm Γ i)) +
        ∑ i ∈ leafSlotSet Γ,
          configurationIntegral P.orientation P.boundaryOrientation (differentialTerm Γ i) := by
  classical
  have h₁ : Disjoint (edgeSlotSet Γ) (boundarySlotSet Γ) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨g, g', hg, -⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hi').2
    exact absurd (hg.symm.trans hb) (by simp)
  have h₂ : Disjoint (edgeSlotSet Γ ∪ boundarySlotSet Γ) (leafSlotSet Γ) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨u, a, hu, ha⟩ := (Finset.mem_filter.mp hi').2
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨g, g', hg, hgg⟩ := (Finset.mem_filter.mp hi).2
      rw [Sum.inr.inj (hg.symm.trans hu), ha] at hgg
      cases hgg
    · obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hi).2
      exact absurd (hu.symm.trans hb) (by simp)
  rw [configurationIntegral_differentialIntegrand_eq_sum hG hΓ, ← Finset.sum_union h₁,
    ← Finset.sum_union h₂]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
    configurationIntegral_differentialTerm_eq_zero i fun x y => ?_).symm
  simp only [Finset.mem_union, not_or] at hi
  rcases hs : (graphSlots V G τ l Γ).get i with (v | b) | g
  · rfl
  · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, b, hs⟩) hi.1.2
  · rcases e : Γ g with g' | a
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, g, g', hs, e⟩) hi.1.1
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, g, a, hs, e⟩) hi.2

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
open Classical in
/-- **The master equation with residual fields that are not closed**: with `(-1)^d i ħ` times the
derivation by the differential of the residual fields added, the master operator kills the state. -/
theorem coeff_masterOperator_add_leafDerivation_eq_zero [Fintype ι] [DecidableEq ι]
    {V : Interaction n P.M ι} {G : GaugeData n P.M P.N} (hG : IsStokesGaugeData P G)
    (hB : IsBoundaryAdapted P G) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : HiddenFacesVanish V G) (L : GradedMap (G.variables ι) (G.variables ι) (-1))
    (hL : ∀ (l : List (G.variables ι).Point) (a : Fin l.length),
      (∃ z, L.apply (l.get a) = [z] ∧ CarriesDifferential a z) ∨ (L.apply (l.get a) = [] ∧
        (CompositeIndex.block? (l.get a).1 = none →
          Manifold.extDeriv (𝓡∂ (n + 1)) (residualFieldForm (G := G) a) = 0)))
    (K : ℕ) (l : List (G.variables ι).Point) :
    PowerSeries.coeff K (masterOperator V G P.boundaryOrientation
        (feynmanState V G P.orientation P.boundaryOrientation) l +
      constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
        derivation L (feynmanState V G P.orientation P.boundaryOrientation) l) = 0 := by
  have hconv := hG.feynmanStateConverges V
  have hsplit : ∀ (τ : Fin K → V.Monomial), ∀ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
      hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
          ∑ i ∈ edgeSlotSet Γ, configurationIntegral P.orientation P.boundaryOrientation
            (differentialTerm Γ i)) (graphExponent Γ + 1) +
        hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
          ∑ i ∈ boundarySlotSet Γ, configurationIntegral P.orientation P.boundaryOrientation
            (differentialTerm Γ i)) (graphExponent Γ + 1) +
        hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
          ∑ i ∈ leafSlotSet Γ, configurationIntegral P.orientation P.boundaryOrientation
            (differentialTerm Γ i)) (graphExponent Γ + 1) =
      hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
          ∑ T : BoundaryStratum K (boundaryCount G l), graphFaceValue Γ (Sum.inl T))
          (graphExponent Γ + 1) +
        hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
          ∑ T : InteriorStratum K, graphFaceValue Γ (Sum.inr T))
          (graphExponent Γ + 1) := fun τ Γ hΓ => by
    have hΓ := (Finset.mem_filter.mp hΓ).2
    have hstokes :
        configurationIntegral P.orientation P.boundaryOrientation (differentialIntegrand Γ) =
          (∑ T : BoundaryStratum K (boundaryCount G l), graphFaceValue Γ (Sum.inl T)) +
            ∑ T : InteriorStratum K, graphFaceValue Γ (Sum.inr T) := by
      by_cases hdeg :
          slotDegreeSum Γ (graphSlots V G τ l Γ) + 1 = K * (n + 1) + boundaryCount G l * n
      · rw [configurationIntegral_differentialIntegrand_eq_sum_graphFaceValue hG hΓ hdeg,
          Fintype.sum_sum_type]
      · rw [differentialIntegrand_of_degree_ne hdeg,
          Finset.sum_eq_zero fun T _ => graphFaceValue_of_degree_ne hdeg _,
          Finset.sum_eq_zero fun T _ => graphFaceValue_of_degree_ne hdeg _, add_zero]
        simp [configurationIntegral, configurationIntegrand]
    rw [configurationIntegral_differentialIntegrand_eq_three hG hΓ] at hstokes
    simp only [hbarMonomial, ← add_mul, ← map_add, ← mul_add, hstokes]
  have hsum : PowerSeries.coeff K (constantCoefficient 1 2 *
          residualLaplacian G (feynmanState V G P.orientation P.boundaryOrientation) l) +
        PowerSeries.coeff K
          (boundaryDeRhamOperator G (feynmanState V G P.orientation P.boundaryOrientation) l) +
        PowerSeries.coeff K (constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
          derivation L (feynmanState V G P.orientation P.boundaryOrientation) l) =
      boundaryFaceSum V K l + interiorFaceSum V K l := by
    rw [coeff_residualLaplacian_feynmanState hG.hasResidualKernel hconv,
      coeff_boundaryDeRhamOperator_feynmanState hG.isClopen_aPart.isClosed
        hG.isClopen_aPart.compl.isClosed hconv, coeff_leafDerivation_feynmanState L hL,
      Finset.sum_eq_zero (f := fun r => hbarMonomial ((laplacianSign G r : ℤ) : ℂ) 2 *
        loopRemainder V l P.orientation P.boundaryOrientation K r) fun r _ => by
          rw [loopRemainder_eq_zero hV hG.deg_le hconv, mul_zero],
      add_zero, boundaryFaceSum, interiorFaceSum, ← smul_add, ← smul_add, ← smul_add]
    refine congrArg (fun t => ((K.factorial : ℂ)⁻¹ • t : LaurentPolynomial ℂ)) ?_
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl (hsplit τ)
  have hb := boundaryFaceSum_eq (V := V) hG hB K l
  have hi := interiorFaceSum_eq_zero hG hcme hhidden K l
  simp only [masterOperator, boundaryOperator, Pi.add_apply, map_add]
  rw [← add_assoc, add_right_comm, hsum, hb, hi, add_zero, neg_add_cancel]

end FieldTheoryResults.BVBFV
