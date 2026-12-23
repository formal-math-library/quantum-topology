/-
The Laplacian of the residual fields on the state.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationChange
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationStokes
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.CutEdgeIntegrand
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.CutGraphs
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights

/-!
# The Laplacian on the state

Where the derivative of the propagator is the kernel of the representatives, the Laplacian turns
the integrals of graphs into those of the terms of their differential at the edges, up to the
graphs with the two new coordinates at one bulk vertex.

## Main definitions

* `BVBFV.HasResidualKernel`: the propagator off the diagonal has this derivative.
* `BVBFV.edgeSlotSet`: the places of the edges among the factors.
* `BVBFV.loopRemainder`: the graphs with the two coordinates at one vertex.

## Main results

* `BVBFV.edgeSlot_differentialTerm`
* `BVBFV.coeff_residualLaplacian_feynmanState`

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- Off the diagonal the derivative of the propagator is the signed kernel of the representatives,
and the boundary map is injective into the boundary. -/
structure HasResidualKernel (G : GaugeData n M N) : Prop where
  /-- The degrees of the representatives are at most the dimension. -/
  deg_le : ∀ r, G.deg r ≤ n + 1
  /-- The boundary map is injective. -/
  incl_injective : Injective G.incl
  /-- It takes values in the boundary. -/
  incl_boundary : ∀ y, ¬(𝓡∂ (n + 1)).IsInteriorPoint (G.incl y)
  /-- The derivative of the propagator. -/
  extDeriv_eta : ∀ p : M × M, p.1 ≠ p.2 →
    ∀ u : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) G.eta p u =
        ∑ r, (-1) ^ (n + (n + 1) * G.deg r) * crossValue (G.chi r p.1) (G.chiDual r p.2) u

variable {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The constants of a graph with a cut edge: one edge less. -/
theorem edgeCount_cutGraph {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    {g g' : HalfEdge V G τ l} {j : ι} (hc : IsCuttable P g g' j) (r : G.Res) :
    edgeCount V G τ (cutList l j r) (cutGraph P g g' j r) + 1 = edgeCount V G τ l P := by
  classical
  unfold edgeCount
  set A := Finset.univ.filter fun h => (P h).isLeft with hA
  set B := Finset.univ.filter fun h => (cutGraph P g g' j r h).isLeft with hB
  have hmap : B = ((A.erase g).erase g').map (cutRelabel V j r).toEmbedding := by
    ext u
    obtain ⟨h, rfl⟩ := (cutRelabel V j r).surjective u
    simp only [hA, hB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_apply_apply, Finset.mem_erase]
    rcases eq_or_ne h g with rfl | h₁
    · simp [cutGraph_left]
    rcases eq_or_ne h g' with rfl | h₂
    · simp [cutGraph_right hc.ne]
    rw [cutGraph_of_ne h₁ h₂]
    rcases P h with u | u <;> simp [h₁, h₂]
  have h₁ : g ∈ A := by simp [hA, hc.forward]
  have h₂ : g' ∈ A.erase g := Finset.mem_erase.mpr ⟨hc.ne, by simp [hA, hc.backward]⟩
  have c₁ := Finset.card_erase_add_one h₁
  have c₂ := Finset.card_erase_add_one h₂
  rw [hmap, Finset.card_map]
  omega

open Classical in
/-- The places of the edges among the factors. -/
def edgeSlotSet (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    Finset (Fin (graphSlots V G τ l P).length) :=
  Finset.univ.filter fun i => ∃ g g',
    (graphSlots V G τ l P).get i = Sum.inr g ∧ P g = Sum.inl g'

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An edge stands at its `A`-end. -/
theorem exists_edge_data {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) {i : Fin (graphSlots V G τ l P).length} (hi : i ∈ edgeSlotSet P) :
    ∃ j g g', (graphSlots V G τ l P).get i = Sum.inr g ∧ IsCuttable P g g' j := by
  classical
  obtain ⟨g, g', hget, hg⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨-, hj, -⟩ := hP.1 g g' hg
  rcases hj with ⟨j, h₁, -⟩ | ⟨j, h₁, -⟩
  · exact ⟨j, g, g', hget, isCuttable_of_isGraph hP hg h₁⟩
  · exfalso
    have hmem : Sum.inr g ∈ graphSlots V G τ l P := hget ▸ List.get_mem _ i
    simp [graphSlots, HalfEdge.hasFactor, hg, h₁] at hmem

/-- The two ends of an edge are two points. -/
theorem point_ne_point (hK : HasResidualKernel G)
    {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hP : IsGraph V G τ l P)
    {g g' : HalfEdge V G τ l} (hg : P g = Sum.inl g') {x : Fin k → M}
    {y : Fin (boundaryCount G l) → N} (hx : Injective x) (hy : Injective y)
    (hxi : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) : g.point x y ≠ g'.point x y := by
  obtain ⟨-, hf, hv⟩ := hP.1 g g' hg
  rcases g with ⟨v, p⟩ | ⟨b, p⟩ <;> rcases g' with ⟨v', p'⟩ | ⟨b', p'⟩ <;> intro e <;>
    simp only [HalfEdge.point] at e
  · exact hv _ _ rfl rfl (hx e)
  · exact hK.incl_boundary _ (e ▸ hxi v)
  · exact hK.incl_boundary _ (e.symm ▸ hxi v')
  · obtain rfl := hy (hK.incl_injective e)
    simp only [HalfEdge.field] at hf
    by_cases hb : (blockAt G l b).1 <;> simp [hb] at hf

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

/-- The coefficient `(-1)^(d-1)` times the degree of a coordinate and one, in the Laplacian. -/
def laplacianSign (G : GaugeData n M N) (r : G.Res) : ℤˣ :=
  (1 * (1 + (n : ℤ) * (1 - (G.deg r : ℤ)))).negOnePow

/-- One summand of the Laplacian at an edge of a graph. -/
theorem graphWeight_cutGraph (hdeg : ∀ r, G.deg r ≤ n + 1)
    (hconv : FeynmanStateConverges V G oM oN)
    {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hP : IsGraph V G τ l P)
    {g g' : HalfEdge V G τ l} {j : ι} (hc : IsCuttable P g g' j)
    {i : Fin (graphSlots V G τ l P).length} (hi : (graphSlots V G τ l P).get i = Sum.inr g)
    (r : G.Res) :
    IsConfigurationIntegrable oM oN (cutTerm P i g g' r) ∧
      hbarMonomial 1 2 * (hbarMonomial ((laplacianSign G r : ℤ) : ℂ) 0 *
          graphWeight V G oM oN τ (cutList l j r) (cutGraph P g g' j r)) =
        hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant P *
          configurationIntegral oM oN (cutTerm P i g g' r)) (graphExponent P + 1) := by
  set hb := boundaryCount_relabel (boundaryPositions_cutList (G := G) (l := l) (j := j) (r := r))
  set P' := cutGraph P g g' j r
  set u : ℂ := ((laplacianSign G r : ℤ) : ℂ) with hu
  have hint := ((hconv k τ (cutList l j r) P' (isGraph_cutGraph hc)).mul_left u).mul_left (-1)
  have heq : (fun x y w => -1 * (u * graphIntegrand V G τ (cutList l j r) P' x y w)) = _ :=
    funext fun x => funext fun y => funext fun w => by
      rw [hu, laplacianSign, one_mul,
        graphIntegrand_cutGraph hP hc.forward hc.field_left hdeg i hi x y w, neg_one_mul, neg_neg]
  have hval : configurationIntegral oM oN
      (fun x y w => -1 * (u * graphIntegrand V G τ (cutList l j r) P' x y w)) =
        -(u * configurationIntegral oM oN (graphIntegrand V G τ (cutList l j r) P')) := by
    rw [configurationIntegral_mul_left oM oN (-1)
      (fun x y w => u * graphIntegrand V G τ (cutList l j r) P' x y w),
      configurationIntegral_mul_left, neg_one_mul]
  rw [heq, configurationIntegral_cast oM oN hb] at hval
  rw [heq, isConfigurationIntegrable_cast oM oN hb] at hint
  refine ⟨hint, ?_⟩
  obtain ⟨hprod, hsum⟩ :=
    prod_blockConstant_relabel (boundaryPositions_cutList (j := j) (r := r))
      (block_cutList (l := l) (j := j) (r := r))
  have hE := edgeCount_cutGraph hc r
  rw [graphWeight_eq, hbarMonomial_mul, hbarMonomial_mul, graphConstant, graphExponent,
    graphConstant, graphExponent, hprod, hsum, ← hE]
  have hI : ((-1 : ℂ) ^ (n + 1) * Complex.I) * ((-1 : ℂ) ^ (n + 1) * Complex.I) = -1 := by
    rw [mul_mul_mul_comm, ← mul_pow, Complex.I_mul_I]
    norm_num
  congr 1
  · rw [pow_succ]
    linear_combination
      (Complex.I ^ k * (∏ b, blockConstant n (blockAt G l b).1 (blockAt G l b).2.length) *
        ((-1) ^ (n + 1) * Complex.I) ^ edgeCount V G τ (cutList l j r) P') * hval +
      (-(Complex.I ^ k * (∏ b, blockConstant n (blockAt G l b).1 (blockAt G l b).2.length) *
        ((-1) ^ (n + 1) * Complex.I) ^ edgeCount V G τ (cutList l j r) P' *
          configurationIntegral oM oN (cutTerm P i g g' r))) * hI
  · push_cast
    ring

/-- **The term of the differential at an edge**: it is integrable, and the summands of the
Laplacian give its integral. -/
theorem edgeSlot_differentialTerm (hK : HasResidualKernel G)
    (hconv : FeynmanStateConverges V G oM oN)
    {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hP : IsGraph V G τ l P)
    {g g' : HalfEdge V G τ l} {j : ι} (hc : IsCuttable P g g' j)
    {i : Fin (graphSlots V G τ l P).length} (hi : (graphSlots V G τ l P).get i = Sum.inr g) :
    IsConfigurationIntegrable oM oN (differentialTerm P i) ∧
      ∑ r, hbarMonomial 1 2 * (hbarMonomial ((laplacianSign G r : ℤ) : ℂ) 0 *
          graphWeight V G oM oN τ (cutList l j r) (cutGraph P g g' j r)) =
        hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant P *
          configurationIntegral oM oN (differentialTerm P i)) (graphExponent P + 1) := by
  have hr := graphWeight_cutGraph (oM := oM) (oN := oN) hK.deg_le hconv hP hc hi
  obtain ⟨hint, hsum⟩ := configurationIntegral_finsetSum (oM := oM) (oN := oN) Finset.univ
    (fun r => cutTerm P i g g' r) fun r _ => (hr r).1
  have hcongr := configurationIntegral_congr (oM := oM) (oN := oN)
    (F := fun x y w => ∑ r, cutTerm P i g g' r x y w) (F' := differentialTerm P i)
    fun x y hx hy hxi w => sum_cutTerm hc.forward i hi x y
      (fun v => hK.extDeriv_eta _ (point_ne_point hK hP hc.forward hx hy hxi) v) w
  refine ⟨hcongr.1.mp hint, ?_⟩
  rw [Finset.sum_congr rfl fun r _ => (hr r).2, ← hbarMonomial_sum, ← Finset.mul_sum, ← hsum,
    hcongr.2]

variable (oM oN V l) in
open Classical in
/-- The graphs with the coordinates of one basis element at one bulk vertex, for `K` vertices. -/
def loopRemainder [Fintype ι] (K : ℕ) (r : G.Res) : LaurentPolynomial ℂ :=
  ∑ τ : Fin K → V.Monomial, ∑ j : ι,
    ∑ t ∈ (cuttableEdges V τ l j).filter (fun t => ¬IsGraph V G τ l t.1),
      graphWeight V G oM oN τ (cutList l j r) (cutGraph t.1 t.2.1 t.2.2 j r)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
open Classical in
/-- The edges of the graphs, by their components or by their places. -/
theorem sum_edgeSlotSet [Fintype ι] {A : Type*} [AddCommMonoid A]
    (F : (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) →
      Fin (graphSlots V G τ l P).length → A)
    (W : ι → (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) × HalfEdge V G τ l ×
      HalfEdge V G τ l → A)
    (hW : ∀ P i j g g', IsGraph V G τ l P → IsCuttable P g g' j →
      (graphSlots V G τ l P).get i = Sum.inr g → W j (P, g, g') = F P i) :
    ∑ j, ∑ t ∈ (cuttableEdges V τ l j).filter (fun t => IsGraph V G τ l t.1), W j t =
      ∑ P ∈ Finset.univ.filter (IsGraph V G τ l), ∑ i ∈ edgeSlotSet P, F P i := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  symm
  have hd : ∀ a : (Σ P, Fin (graphSlots V G τ l P).length),
      a ∈ (Finset.univ.filter (IsGraph V G τ l)).sigma edgeSlotSet →
        IsGraph V G τ l a.1 ∧ ∃ j g g',
          (graphSlots V G τ l a.1).get a.2 = Sum.inr g ∧ IsCuttable a.1 g g' j := fun a ha => by
    obtain ⟨h₁, h₂⟩ := Finset.mem_sigma.mp ha
    exact ⟨(Finset.mem_filter.mp h₁).2, exists_edge_data (Finset.mem_filter.mp h₁).2 h₂⟩
  choose hgr j g g' hget hcut using hd
  refine Finset.sum_bij (fun a ha => ⟨j a ha, a.1, g a ha, g' a ha⟩) ?_ ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut a ha⟩, hgr a ha⟩⟩
  · intro a ha b hb e
    obtain ⟨-, hpair⟩ := Sigma.mk.inj_iff.mp e
    have hpair := eq_of_heq hpair
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨P, i⟩ := a
    obtain ⟨Q, i'⟩ := b
    obtain ⟨rfl, hgg, -⟩ := hpair
    have := List.nodup_iff_injective_get.mp (nodup_graphSlots P)
      ((hget _ ha).trans (hgg ▸ (hget _ hb).symm))
    exact congrArg (Sigma.mk P) this
  · rintro ⟨j₀, P, u, u'⟩ ht
    obtain ⟨-, ht⟩ := Finset.mem_sigma.mp ht
    obtain ⟨hc₀, hP⟩ := Finset.mem_filter.mp ht
    have hc₀ := (Finset.mem_filter.mp hc₀).2
    have hmem : Sum.inr u ∈ graphSlots V G τ l P :=
      List.mem_append_right _ (List.mem_map.mpr ⟨u, List.mem_filter.mpr
        ⟨mem_insertionList u, by simp [HalfEdge.hasFactor, hc₀.field_left]⟩, rfl⟩)
    obtain ⟨i, hi⟩ := List.get_of_mem hmem
    have ha : (⟨P, i⟩ : Σ P, Fin (graphSlots V G τ l P).length) ∈
        (Finset.univ.filter (IsGraph V G τ l)).sigma edgeSlotSet :=
      Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, u', hi, hc₀.forward⟩⟩
    refine ⟨⟨P, i⟩, ha, ?_⟩
    have hgu : g _ ha = u := Sum.inr.inj ((hget _ ha).symm.trans hi)
    have hgu' : g' _ ha = u' :=
      Sum.inl.inj ((hcut _ ha).forward.symm.trans ((congrArg P hgu).trans hc₀.forward))
    have hjj : j _ ha = j₀ := Sum.inl.inj
      ((hcut _ ha).field_left.symm.trans ((congrArg HalfEdge.field hgu).trans hc₀.field_left))
    simp only [hgu, hgu', hjj]
  · exact fun a ha => (hW a.1 a.2 _ _ _ (hgr a ha) (hcut a ha) (hget a ha)).symm

open Classical in
/-- **The Laplacian on the state**: the terms of the differential at the edges, with the constant
of the de Rham operator, and the graphs with the two coordinates at one vertex. -/
theorem coeff_residualLaplacian_feynmanState [Fintype ι] (hK : HasResidualKernel G)
    (hconv : FeynmanStateConverges V G oM oN) (K : ℕ) (l : List (G.variables ι).Point) :
    PowerSeries.coeff K
        (constantCoefficient 1 2 * residualLaplacian G (feynmanState V G oM oN) l) =
      (K.factorial : ℂ)⁻¹ • ((∑ τ : Fin K → V.Monomial,
        ∑ P ∈ Finset.univ.filter (IsGraph V G τ l),
          hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant P *
            ∑ i ∈ edgeSlotSet P, configurationIntegral oM oN (differentialTerm P i))
            (graphExponent P + 1)) +
        ∑ r, hbarMonomial ((laplacianSign G r : ℤ) : ℂ) 2 * loopRemainder V l oM oN K r) := by
  have hedge : ∀ τ : Fin K → V.Monomial,
      ∑ j, ∑ t ∈ (cuttableEdges V τ l j).filter (fun t => IsGraph V G τ l t.1),
        ∑ r, hbarMonomial 1 2 * (hbarMonomial ((laplacianSign G r : ℤ) : ℂ) 0 *
          graphWeight V G oM oN τ (cutList l j r) (cutGraph t.1 t.2.1 t.2.2 j r)) =
      ∑ P ∈ Finset.univ.filter (IsGraph V G τ l),
          hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant P *
            ∑ i ∈ edgeSlotSet P, configurationIntegral oM oN (differentialTerm P i))
            (graphExponent P + 1) := fun τ => by
    rw [sum_edgeSlotSet (fun P i => hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant P *
        configurationIntegral oM oN (differentialTerm P i)) (graphExponent P + 1)) _
      fun P i j g g' hP hc hi => (edgeSlot_differentialTerm hK hconv hP hc hi).2]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [← hbarMonomial_sum, Finset.mul_sum]
  have hsign : ∀ r, hbarMonomial ((laplacianSign G r : ℤ) : ℂ) 2 =
      hbarMonomial 1 2 * hbarMonomial ((laplacianSign G r : ℤ) : ℂ) 0 := fun r => by
    rw [hbarMonomial_mul, one_mul, add_zero]
  rw [coeff_constantCoefficient_mul, residualLaplacian, map_sum]
  simp only [map_sum, coeff_koszulSign_mul, coeff_feynmanState, sum_isGraph_cutList,
    mul_smul_comm, ← Finset.smul_sum]
  congr 1
  rw [← Finset.sum_congr rfl fun τ _ => hedge τ]
  simp only [loopRemainder, hsign, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (s := (Finset.univ : Finset G.Res)) (t := (Finset.univ : Finset (Fin K → _))),
    ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => Finset.sum_comm,
    Finset.sum_comm (s := (Finset.univ : Finset ι))]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset G.Res)) (t := (Finset.univ : Finset ι)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset G.Res))
      (t := (cuttableEdges V τ l j).filter fun t => ¬IsGraph V G τ l t.1),
    Finset.sum_filter_add_sum_filter_not, Finset.sum_comm]
  rfl

end BVBFV
