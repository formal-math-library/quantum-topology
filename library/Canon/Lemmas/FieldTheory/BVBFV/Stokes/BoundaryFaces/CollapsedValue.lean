/-
The value of the state after a collapse.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.EmptyWord
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.DeRham

/-!
# The state after a collapse

The value of the state after a collapse is the sum over the outer graphs on the other bulk vertices
and variables of the integrals of their products with the form of the collapse: for a word of
external fields the graphs with the new composite field in front, without external fields the
graphs on the other variables times the integral of the form, the point of collapse distinct from
theirs.

## Main definitions

* `BVBFV.outerGraphSum`: the weights of the outer graphs of a collapse.

## Main results

* `BVBFV.coeff_collapsedValue_feynmanState`: **the state after a collapse**.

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
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}

namespace ListSplit

variable {S R l : List (G.variables ι).Point} (L : ListSplit S R l)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include L in
/-- A product over the boundary vertices is that over the vertices of the parts. -/
theorem prod_blockAt {A : Type*} [CommMonoid A] (f : Bool × List ι → A) :
    ∏ b, f (blockAt G l b) = (∏ b, f (blockAt G S b)) * ∏ b, f (blockAt G R b) := by
  rw [← L.vertexEquiv.prod_comp fun b => f (blockAt G l b), Fintype.prod_sum_type]
  congr 1 <;> refine Finset.prod_congr rfl fun b _ => congrArg f ?_
  · exact L.inner.blockAt_vertex b
  · exact L.outer.blockAt_vertex b

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include L in
/-- A sum over the boundary vertices is that over the vertices of the parts. -/
theorem sum_blockAt {A : Type*} [AddCommMonoid A] (f : Bool × List ι → A) :
    ∑ b, f (blockAt G l b) = (∑ b, f (blockAt G S b)) + ∑ b, f (blockAt G R b) :=
  L.prod_blockAt (A := Multiplicative A) f

end ListSplit

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

open Classical in
/-- The weights of the outer graphs of a collapse with the external fields `w`, the form `σ` and
the other variables `R`: the constants of the graph on `R` with the new vertex in front times the
integral of the product. -/
def outerGraphSum {o r : ℕ} (τ : Fin o → V.Monomial) (w : Fin r → ι ⊕ ι) (inA : Bool) {q : ℕ}
    (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) (R : List (G.variables ι).Point) :
    LaurentPolynomial ℂ :=
  ∑ P ∈ Finset.univ.filter (IsOuterGraph (τ' := τ) (l := R) w),
    hbarMonomial (Complex.I ^ o * (∏ b, blockConstant n (blockAt G R b).1 (blockAt G R b).2.length) *
        blockConstant n inA r * ((-1) ^ (n + 1) * Complex.I) ^ outerEdgeCount P *
        configurationIntegral oM oN (fun x y v => (outerFaceIntegrand w P σ x y v : ℂ)))
      ((outerEdgeCount P : ℤ) - o - (∑ b, ((blockAt G R b).2.length : ℤ)) - r)

variable {oM oN} {inA : Bool} {J : List ι} {q : ℕ}
  {σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ} {R : List (G.variables ι).Point}
  {r : ℕ} {w : Fin r → ι ⊕ ι}

open Classical in
/-- The state on the new composite field followed by the other variables. -/
theorem coeff_feynmanState_collapsedPoint (hdeg : ∀ t, G.deg t ≤ n + 1) (hJ : J ≠ [])
    (hσ : σ ∈ sideForms n N (bif inA then G.aPart else G.aPartᶜ) q)
    (hw : List.ofFn w = J.map fun i => if inA then Sum.inr i else Sum.inl i) (o : ℕ) :
    PowerSeries.coeff o (feynmanState V G oM oN (collapsedPoint inA J hJ σ hσ :: R)) =
      (o.factorial : ℂ)⁻¹ • ∑ τ : Fin o → V.Monomial, outerGraphSum oM oN τ w inA σ R := by
  rw [coeff_feynmanState]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun τ _ => ?_)
  set x₀ := collapsedPoint inA J hJ σ hσ
  have hblock : ∀ b, blockAt G [x₀] b = (inA, J) := fun b => by
    unfold blockAt
    rw [List.mem_singleton.1 (List.get_mem [x₀] ((boundaryPositions G [x₀]).get b))]
    rfl
  have hcount : boundaryCount G [x₀] = 1 := boundaryCount_single (G := G) (J := J) (inA := inA) rfl
  have hr : J.length = r := by simpa using (congrArg List.length hw).symm
  simp only [graphWeight_eq, graphConstant, graphExponent]
  rw [(ListSplit.cons x₀ R).prod_blockAt fun z => blockConstant n z.1 z.2.length,
    (ListSplit.cons x₀ R).sum_blockAt fun z => (z.2.length : ℤ)]
  simp only [hblock, Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    hcount, pow_one, one_smul, hr]
  refine (sum_graphs_collapsedPoint oM oN hdeg inA J hJ σ hσ R τ w hw fun e z =>
    hbarMonomial (Complex.I ^ o * (blockConstant n inA r *
      ∏ b, blockConstant n (blockAt G R b).1 (blockAt G R b).2.length) *
        ((-1) ^ (n + 1) * Complex.I) ^ e * z)
      ((e : ℤ) - o - ((r : ℤ) + ∑ b, ((blockAt G R b).2.length : ℤ)))).trans ?_
  refine Finset.sum_congr rfl fun P _ => congrArg₂ hbarMonomial ?_ ?_ <;> ring

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- A field cut off at a point keeps its index. -/
theorem fst_offPoint (y : N) (p : (G.variables ι).Point) : (offPoint G y p).1 = p.1 := by
  rcases p with ⟨c | c, α⟩ <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- A residual variable is not cut off. -/
theorem offPoint_of_block_eq_none (y : N) {p : (G.variables ι).Point}
    (hp : CompositeIndex.block? p.1 = none) : offPoint G y p = p := by
  rcases p with ⟨c | c, α⟩
  · rfl
  · simp [CompositeIndex.block?] at hp

omit [T2Space N] [CompactSpace N] in
/-- On a manifold of dimension zero every family of forms is smooth. -/
theorem isSmoothForm_of_dim_zero {k : ℕ} (hn : n = 0)
    (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin k]→L[ℝ] ℝ) : Manifold.IsSmoothForm (𝓡 n) σ := by
  subst hn
  intro x₀
  rw [show Manifold.formInChartB (𝓡 0) x₀ σ = fun _ => Manifold.formInChartB (𝓡 0) x₀ σ 0 from
    funext fun z => congrArg _ (Subsingleton.elim z 0)]
  exact contDiffOn_const

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
open Classical in
/-- The form of a variable cut off at a point. -/
theorem boundaryForm_offPoint (hn : n = 0) (z : N) {l l' : List (G.variables ι).Point}
    {a : Fin l.length} {a' : Fin l'.length} (h : l'.get a' = offPoint G z (l.get a))
    (ha : (CompositeIndex.block? (l.get a).1).isSome) (y : N) :
    boundaryForm (G := G) a' y =
      if y = z then (⟨(boundaryForm (G := G) a y).1, 0⟩ : HomForm (EuclideanSpace ℝ (Fin n)))
      else boundaryForm (G := G) a y := by
  unfold boundaryForm
  rw [h]
  revert ha
  rcases hp : l.get a with ⟨c | ⟨b, I, k⟩, α⟩ <;> intro ha
  · simp [CompositeIndex.block?] at ha
  · have hmem : (fun x => if x = z then 0 else α.1 x) ∈
        sideForms n N (bif b then G.aPart else G.aPartᶜ) k :=
      ⟨isSmoothForm_of_dim_zero hn _, fun x hx => by
        show (if x = z then 0 else α.1 x) = 0
        rw [α.2.2 x hx, ite_self]⟩
    simp only [offPoint, dif_pos hmem]
    split_ifs <;> simp_all
    rfl

omit [T2Space M] [CompactSpace M] [T2Space N] in
/-- A compact manifold of dimension zero is finite. -/
theorem finite_of_dim_zero (hn : n = 0) : Finite N := by
  subst hn
  have : DiscreteTopology N := discreteTopology_iff_isOpen_singleton.2 fun e => by
    convert isOpen_extChartAt_source (I := 𝓡 0) e using 1
    refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_extChartAt_source e, fun x hx => ?_⟩ |>.symm
    exact (extChartAt (𝓡 0) e).injOn hx (mem_extChartAt_source e) (Subsingleton.elim _ _)
  exact finite_of_compact_of_discrete

open Classical in
/-- **The state on the other variables cut off at a point** in dimension zero: the graphs on them
without the configurations through that point. -/
theorem sum_graphWeight_offPoint (hn : n = 0) (z : N) {o : ℕ} (τ : Fin o → V.Monomial) :
    ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ (R.map (offPoint G z))),
        graphWeight V G oM oN τ (R.map (offPoint G z)) Γ =
      ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ R),
        hbarMonomial (graphConstant Γ * configurationIntegral oM oN (fun x ys v =>
          if z ∈ Set.range ys then 0 else graphIntegrand V G τ R Γ x ys v))
          (graphExponent Γ) := by
  set R' := R.map (offPoint G z)
  set e : Fin R.length ≃ Fin R'.length := finCongr (List.length_map _).symm
  have hget : ∀ a, R'.get (e a) = offPoint G z (R.get a) := fun a => by simp [R', e]
  have hblock : ∀ a, CompositeIndex.block? (R'.get (e a)).1 =
      CompositeIndex.block? (R.get a).1 := fun a => by rw [hget, fst_offPoint]
  have hf : boundaryPositions G R' = (boundaryPositions G R).map e := by
    unfold boundaryPositions
    rw [show List.finRange R'.length = (List.finRange R.length).map e from
      List.ext_getElem (by simp [R']) fun i _ _ => by simp [e], List.filter_map]
    exact congrArg (List.map e) (List.filter_congr fun a _ => by simp only [comp_apply, hblock])
  have hres : ∀ a j, (R'.get (e a)).1 = Sum.inl j ↔ (R.get a).1 = Sum.inl j := fun a j => by
    rw [hget, fst_offPoint]
  refine (Finset.sum_equiv (graphTransport V hf hblock τ) (fun Γ => ?_) fun Γ hΓ => ?_).symm
  · simp [isGraph_graphTransport hf hblock hres]
  have hΓ' : IsGraph V G τ R Γ := (Finset.mem_filter.1 hΓ).2
  set Γ' := graphTransport V hf hblock τ Γ
  have hΓ'' : IsGraph V G τ R' Γ' := (isGraph_graphTransport hf hblock hres Γ).2 hΓ'
  obtain ⟨hprod, hsum⟩ := prod_blockConstant_relabel hf hblock
  rw [graphWeight_eq, graphConstant, graphConstant, graphExponent, graphExponent, hprod, hsum,
    edgeCount_graphTransport hf hblock]
  congr 2
  have hdata : (graphSlots V G τ R' Γ').map (slotData Γ') =
      (graphSlots V G τ R Γ).map (slotData Γ) := by
    rw [graphSlots_graphTransport hf hblock, List.map_map]
    refine List.map_congr_left fun s _ => ?_
    rw [comp_apply, slotData_relabel hf hblock s
      (fun h _ => graphTransport_apply hf hblock Γ h) fun a _ => by rw [hget, fst_offPoint]]
    simp [slotData, e]
  have hsign : graphSign Γ' = graphSign Γ := by
    rw [graphSign, graphSign, hdata, actionOrder_graphTransport, boundaryCount_relabel hf]
  symm
  rw [← configurationIntegral_cast oM oN (boundaryCount_relabel hf)]
  refine congrArg (configurationIntegral oM oN)
    (funext fun x => funext fun ys => funext fun v => ?_)
  rw [graphIntegrand_eq_graphSign _ hΓ'', graphIntegrand_eq_graphSign _ hΓ', hsign,
    graphSlots_graphTransport hf hblock, List.map_map]
  set ys₀ := ys ∘ Fin.cast (boundaryCount_relabel hf).symm
  have hside : ∀ b, slotHom Γ' x ys (slotTransport V hf hblock τ (Sum.inl (Sum.inr b))) =
      HomForm.comp (if ys₀ b = z then
          (⟨(boundaryForm (G := G) ((boundaryPositions G R).get b) (ys₀ b)).1, 0⟩ :
            HomForm (EuclideanSpace ℝ (Fin n)))
        else boundaryForm (G := G) ((boundaryPositions G R).get b) (ys₀ b))
        (boundaryProjection n (Fin.cast (boundaryCount_relabel hf).symm b)) := fun b => by
    rw [show slotTransport V hf hblock τ (Sum.inl (Sum.inr b)) =
      Sum.inl (Sum.inr (Fin.cast (boundaryCount_relabel hf).symm b)) from rfl, slotHom_boundary]
    refine congrArg (fun f : HomForm (EuclideanSpace ℝ (Fin n)) => f.comp _) ?_
    exact boundaryForm_offPoint hn z
      ((congrArg R'.get (boundaryPositions_get_relabel hf b)).trans (hget _))
      (isSome_block_boundaryPositions b) (ys₀ b)
  split_ifs with hz
  · obtain ⟨b, hb⟩ := hz
    obtain ⟨i, hi⟩ := exists_slot_index (P := Γ) b
    rw [wedgeValue_eq_zero_of_mem
      (q := (boundaryForm (G := G) ((boundaryPositions G R).get b) (ys₀ b)).1)]
    · simp
    refine List.mem_map.2 ⟨_, List.get_mem _ i, ?_⟩
    rw [hi, comp_apply, hside, if_pos hb]
    rfl
  · congr 2
    rw [← wedgeValue_map_comp, List.map_map, ← wedgeValue_congr_cast]
    refine congrArg (fun L => wedgeValue L v) (List.map_congr_left fun s _ => ?_)
    simp only [comp_apply]
    rcases s with (i | b) | h
    · exact slotHom_relabel hf hblock (block_eq_none_of_isGraph hΓ') _ (by simp) (by simp [slotPosition]) x ys
    · rw [hside, if_neg fun hb => hz ⟨b, hb⟩, slotHom_boundary]
      rfl
    · refine slotHom_relabel hf hblock (block_eq_none_of_isGraph hΓ') _
        (fun g _ => graphTransport_apply hf hblock Γ g) (fun a ha => ?_) x ys
      rw [hget]
      refine offPoint_of_block_eq_none z ?_
      rcases hg : Γ h with g | a' <;> simp [slotPosition, hg] at ha
      subst ha
      exact block_eq_none_of_isGraph hΓ' h a' hg

open Classical in
/-- **The state after a collapse.** -/
theorem coeff_collapsedValue_feynmanState (hdeg : ∀ t, G.deg t ≤ n + 1)
    (hconv : FeynmanStateConverges V G oM oN)
    (hσ : σ ∈ sideForms n N (bif inA then G.aPart else G.aPartᶜ) q)
    (hw : List.ofFn w = J.map fun i => if inA then Sum.inr i else Sum.inl i) (o : ℕ) :
    PowerSeries.coeff o (collapsedValue G oN inA J q σ (feynmanState V G oM oN) R) =
      (o.factorial : ℂ)⁻¹ • ∑ τ : Fin o → V.Monomial, outerGraphSum oM oN τ w inA σ R := by
  rcases eq_or_ne J [] with rfl | hJ
  swap
  · rw [collapsedValue, dif_pos hJ, dif_pos hσ]
    exact coeff_feynmanState_collapsedPoint hdeg hJ hσ hw o
  obtain rfl : r = 0 := by simpa using congrArg List.length hw
  have h1 : blockConstant n inA 0 = 1 := by simp [blockConstant]
  rw [collapsedValue, dif_neg (not_not_intro rfl)]
  split_ifs with hn
  · have := finite_of_dim_zero (N := N) hn
    have := Fintype.ofFinite N
    rw [finsum_eq_sum_of_fintype, map_sum]
    simp only [coeff_constantCoefficient_mul, coeff_feynmanState, mul_smul_comm, Finset.mul_sum,
      sum_graphWeight_offPoint (oM := oM) (oN := oN) hn]
    rw [← Finset.smul_sum, Finset.sum_comm]
    refine congrArg (_ • ·) (Finset.sum_congr rfl fun τ _ => ?_)
    rw [Finset.sum_comm, outerGraphSum, ← sum_outerGraphs_empty w]
    refine Finset.sum_congr rfl fun P hP => ?_
    have hP' := (Finset.mem_filter.1 hP).2
    rw [configurationIntegral_outerFaceIntegrand_empty_of_dim_zero P oM oN hdeg hn hP'
      (hconv o τ R _ ((isOuterGraph_empty_iff w P).1 hP')) hσ.1.continuousInCharts,
      finsum_eq_sum_of_fintype, Finset.mul_sum, hbarMonomial_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hbarMonomial_mul, graphConstant, graphExponent, h1, outerEdgeCount_empty]
    congr 1 <;> push_cast <;> ring
  · rw [coeff_constantCoefficient_mul, coeff_feynmanState, mul_smul_comm, Finset.mul_sum]
    refine congrArg (_ • ·) (Finset.sum_congr rfl fun τ _ => ?_)
    rw [Finset.mul_sum, outerGraphSum, ← sum_outerGraphs_empty w]
    refine Finset.sum_congr rfl fun P hP => ?_
    have hP' := (Finset.mem_filter.1 hP).2
    rw [configurationIntegral_outerFaceIntegrand_empty P oM oN hdeg hn hP'
      (hconv o τ R _ ((isOuterGraph_empty_iff w P).1 hP')) hσ.1.continuousInCharts, graphWeight_eq,
      hbarMonomial_mul, graphConstant, graphExponent, h1, outerEdgeCount_empty]
    congr 1 <;> push_cast <;> ring

end BVBFV
