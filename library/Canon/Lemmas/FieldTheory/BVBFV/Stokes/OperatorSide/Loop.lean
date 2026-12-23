/-
Graphs with the coordinates of the Laplacian at one bulk vertex.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Laplacian
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.LoopSign

/-!
# The two coordinates at one vertex

For a unimodular interaction the graphs with `z` and `z⁺` of one component at one bulk vertex
cancel, pointwise for the changes to each of them and so in total.

## Main definitions

* `BVBFV.loopIntegrand`: the integrand of such a graph over configurations on the list itself.

## Main results

* `BVBFV.sum_loopIntegrand_eq_zero`
* `BVBFV.loopRemainder_eq_zero`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- Renaming the number of boundary points there and back does nothing. -/
theorem configurationCast_cast {n k m m' : ℕ} (h : m' = m) (h' : m = m') {D D' : ℕ} (e : D = D')
    (e' : D' = D) (w : Fin D → ConfigurationVector n k m') :
    (configurationCast n k h' ∘ configurationCast n k h ∘ w ∘ Fin.cast e') ∘ Fin.cast e = w := by
  subst h e
  rfl

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N} {k : ℕ}
  {V : Interaction n M ι} {l : List (G.variables ι).Point} {v : Fin k}

/-- The integrand of the cut loop, over configurations on the list itself. -/
def loopIntegrand (x : LoopConfiguration V l v) (r : G.Res) (z : Fin k → M)
    (y : Fin (boundaryCount G l) → N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) : ℂ :=
  graphIntegrand V G x.monomial (cutList l x.component r) (x.cut r) z
    (y ∘ Fin.cast (boundaryCount_relabel boundaryPositions_cutList))
    (configurationCast n k (boundaryCount_relabel boundaryPositions_cutList).symm ∘ w ∘
      Fin.cast (by rw [boundaryCount_relabel boundaryPositions_cutList]))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The integrand after a change**: a constant of the configuration changed to, the sign at the
vertex and the product with the coefficient at the vertex third. -/
theorem exists_loopIntegrand_change (hdeg : ∀ r, G.deg r ≤ n + 1) (y : LoopConfiguration V l v)
    (r : G.Res) :
    ∃ C : ℝ, ∀ (x : LoopConfiguration V l v) (c : VertexChange x y) (z : Fin k → M)
      (yb : Fin (boundaryCount G l) → N)
      (w : Fin (k * (n + 1) + boundaryCount G l * n) →
        ConfigurationVector n k (boundaryCount G l)),
      loopIntegrand x r z yb w = ((C * signValue c.loopSign * wedgeValue
        ([cutFormA z yb (Sum.inl ⟨v, y.start⟩ : HalfEdge V G y.monomial l) r,
            cutFormB z yb (Sum.inl ⟨v, y.finish⟩ : HalfEdge V G y.monomial l) r] ++
          ⟨V.coeffDegree (y.monomial v), (c.coeffForm (z v)).compContinuousLinearMap
            (bulkProjection n v)⟩ ::
          (restSlots y r).map (slotHom y.joins z yb)) w : ℝ) : ℂ) := by
  classical
  set φ : ℤ × Option (ℤ × ℕ) → ℤ × Option (ℤ × ℕ) :=
    fun d => (d.1, d.2.map fun p => (p.1, p.2 + 2))
  set D := k * (n + 1) + boundaryCount G l * n
  set data : List (ℤ × Option (ℤ × ℕ)) :=
    [((G.deg r : ℤ), some (1 - (G.deg r : ℤ), 1)),
      (((n + 1 - G.deg r : ℕ) : ℤ), some ((G.deg r : ℤ) - 2, 0)),
      ((V.coeffDegree (y.monomial v) : ℤ), none)] ++
      (restSlots y r).map fun s => φ (slotData y.joins s)
  set S₀ := (none :: (List.finRange (V.arity (y.monomial v))).map some).map
    (vertexItem (G := G) (l := l) y.monomial v)
  set S₁ := (some y.start :: some y.finish :: none :: (otherFields y.start y.finish).map some).map
    (vertexItem (G := G) (l := l) y.monomial v)
  refine ⟨signValue (sortingSign (keyed slotItemDegree (frontKey y r)
      (actionSlots V G y.monomial l)) * sortingSign (keyed slotItemDegree (frontKey y r) S₀) *
    sortingSign (keyed slotItemDegree (frontKey y r) S₁)) *
      signValue (dataSign (D : ℤ) data), fun x c z yb w => ?_⟩
  set hc := boundaryCount_relabel
    (boundaryPositions_cutList (G := G) (l := l) (j := x.component) (r := r))
  set E : GraphSlot V G y.monomial l → GraphSlot V G x.monomial (cutList l x.component r) :=
    fun s => cutSlot V x.component r (c.slotMap.symm s) with hE
  have hEinj : Function.Injective E := fun s t e => c.slotMap.symm.injective (cutSlot_injective e)
  have hnl : ∀ s, s ∉ y.loopSlots → c.slotMap.symm s ∉ x.loopSlots := fun s hs h =>
    hs (by simpa using (c.mem_loopSlots_iff (c.slotMap.symm s)).mpr h)
  have hl : ∀ s, s ∈ y.loopSlots → c.slotMap.symm s ∈ x.loopSlots := fun s hs =>
    (c.mem_loopSlots_iff (c.slotMap.symm s)).mp (by simpa using hs)
  set L := (y.loopSlots ++ restSlots y r).map E with hL
  have hflat : L.flatMap (slotBlock (x.cut r)) =
      (y.loopSlots ++ (restSlots y r).flatMap (slotBlock y.joins)).map E := by
    rw [hL, List.map_append, List.flatMap_append, List.map_append, List.flatMap_map,
      List.flatMap_map, List.map_flatMap,
      List.flatMap_congr fun s hs => x.slotBlock_cut_of_mem r (hl s hs)]
    congr 1
    refine List.flatMap_congr fun s hs => ?_
    have hblock := c.slotBlock_slotMap (c.slotMap.symm s)
    rw [Equiv.apply_symm_apply] at hblock
    rw [x.slotBlock_cut_of_notMem r (hnl s (mem_restSlots.mp hs).2), hblock, List.map_map]
    exact List.map_congr_left fun t _ => by simp [E]
  have hperm : L.Perm (graphSlots V G x.monomial (cutList l x.component r) (x.cut r)) := by
    refine (List.perm_ext_iff_of_nodup (List.Nodup.map hEinj ?_) (nodup_graphSlots _)).mpr
      fun s => ?_
    · refine List.Nodup.append ?_ ?_ ?_
      · have := y.cuttable.ne
        simp [LoopConfiguration.loopSlots, Ne.symm this]
      · exact (((nodup_graphSlots _).map (Equiv.injective _)).filter _)
      · exact fun s hs hs' => (mem_restSlots.mp hs').2 hs
    · obtain ⟨t, rfl⟩ := (cutSlotEquiv V x.monomial x.component r).surjective s
      rw [cutSlotEquiv_apply, ← c.mem_graphSlots_slotMap r t,
        show cutSlot V x.component r t = E (c.slotMap t) by simp [E],
        List.mem_map_of_injective hEinj, List.mem_append, mem_restSlots]
      constructor
      · rintro (h | h)
        · exact y.mem_graphSlots_cut_of_loopSlots r h
        · exact h.1
      · intro h
        by_cases hs : c.slotMap t ∈ y.loopSlots
        · exact Or.inl hs
        · exact Or.inr ⟨h, hs⟩
  have hkey : ∀ s, frontKey y r (c.slotMap ((cutSlotEquiv V x.monomial x.component r).symm
      (E s))) = frontKey y r s := fun s => by
    simp [E, ← cutSlotEquiv_apply]
  have hpair : (L.flatMap (slotBlock (x.cut r))).Pairwise fun s s' =>
      frontKey y r (c.slotMap ((cutSlotEquiv V x.monomial x.component r).symm s)) <
        frontKey y r (c.slotMap ((cutSlotEquiv V x.monomial x.component r).symm s')) := by
    rw [hflat, List.pairwise_map]
    simp only [hkey]
    exact pairwise_frontKey y r
  have hs' : ∀ t, t ∉ x.loopSlots → ∀ h, t = Sum.inr h →
      x.cut r (cutRelabel V x.component r h) =
        Sum.map (cutRelabel V x.component r) (cutPosition l x.component r) (x.joins h) :=
    fun t ht h e => cutGraph_of_ne
      (fun e' => ht (by rw [e, e']; simp [LoopConfiguration.loopSlots]))
      fun e' => ht (by rw [e, e']; simp [LoopConfiguration.loopSlots])
  set y' := yb ∘ Fin.cast hc with hy'
  have hy₀ : y' ∘ Fin.cast hc.symm = yb := funext fun b => by simp [y']
  have hloopE : y.loopSlots.map E = x.loopSlots.map (cutSlot V x.component r) := by
    rw [← c.map_loopSlots, List.map_map]
    exact List.map_congr_left fun t _ => by simp [E]
  have hdata : L.map (slotData (x.cut r)) = data := by
    rw [hL, List.map_append, List.map_append, hloopE]
    congr 1
    · simp only [LoopConfiguration.loopSlots, List.map_cons, List.map_nil]
      refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl))
      · simp only [slotData, cutSlot, slotTransport, Sum.map_inr, slotDegree, slotPosition]
        rw [show x.cut r (relabel V boundaryPositions_cutList block_cutList x.monomial _) =
          Sum.inr (Fin.succ 0) from cutGraph_left]
        rfl
      · simp only [slotData, cutSlot, slotTransport, Sum.map_inr, slotDegree, slotPosition]
        rw [show x.cut r (relabel V boundaryPositions_cutList block_cutList x.monomial _) =
          Sum.inr 0 from cutGraph_right x.cuttable.ne]
        rfl
      · exact Prod.ext (congrArg (fun q : ℕ => (q : ℤ)) c.coeffDegree_eq) rfl
    · rw [List.map_map]
      refine List.map_congr_left fun s hs => ?_
      have hn := hnl s (mem_restSlots.mp hs).2
      have hslot := (c.slotHom_slotMap hn z yb).2
      rw [Equiv.apply_symm_apply] at hslot
      show slotData (x.cut r) (slotTransport V boundaryPositions_cutList block_cutList x.monomial
        (c.slotMap.symm s)) = _
      rw [slotData_relabel _ _ _ (hs' _ hn) fun a _ => rfl, hslot]
      simp [φ, slotData, cutPosition, Function.comp_def]
  have hforms : (L.map (slotFactor (x.cut r) z y')).map Prod.fst =
      ([cutFormA z yb (Sum.inl ⟨v, y.start⟩ : HalfEdge V G y.monomial l) r,
          cutFormB z yb (Sum.inl ⟨v, y.finish⟩ : HalfEdge V G y.monomial l) r] ++
        ⟨V.coeffDegree (y.monomial v), (c.coeffForm (z v)).compContinuousLinearMap
          (bulkProjection n v)⟩ ::
        (restSlots y r).map (slotHom y.joins z yb)).map (·.comp (configurationCast n k hc)) := by
    rw [List.map_map, show Prod.fst ∘ slotFactor (x.cut r) z y' = slotHom (x.cut r) z y' from rfl,
      hL, List.map_append, List.map_append, hloopE, List.map_append, List.map_cons, List.map_map]
    simp only [LoopConfiguration.loopSlots, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]
    refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ ?_))
    · rw [Function.comp_apply, show cutSlot V x.component r (Sum.inr (Sum.inl ⟨v, x.start⟩)) =
          Sum.inr (cutRelabel V x.component r (Sum.inl ⟨v, x.start⟩)) from rfl,
        slotHom_leaf (P := x.cut r) cutGraph_left rfl, residualForm_cutList_one]
      rfl
    · rw [Function.comp_apply, show cutSlot V x.component r (Sum.inr (Sum.inl ⟨v, x.finish⟩)) =
          Sum.inr (cutRelabel V x.component r (Sum.inl ⟨v, x.finish⟩)) from rfl,
        slotHom_leaf (P := x.cut r) (cutGraph_right x.cuttable.ne) rfl]
      exact (congrArg (fun a : HomForm _ => a.comp _)
        (residualForm_cutList_zero x.component r _)).trans rfl
    · exact (congrArg (fun a : HomForm (ConfigurationVector n k (boundaryCount G l)) =>
        a.comp (configurationCast n k hc))
          (mk_castDegree_comp (V.coeffAt (x.monomial v) (z v)) c.coeffDegree_eq
            (bulkProjection n v))).symm
    · simp only [List.map_map]
      refine List.map_congr_left fun s hs => ?_
      have hn := hnl s (mem_restSlots.mp hs).2
      have hslot := (c.slotHom_slotMap hn z yb).1
      rw [Equiv.apply_symm_apply] at hslot
      show slotHom (x.cut r) z y' (slotTransport V boundaryPositions_cutList block_cutList
        x.monomial (c.slotMap.symm s)) = _
      rw [slotHom_relabel _ _ x.block_of_leaf _ (hs' _ hn) (fun a _ => rfl), hy₀,
        Function.comp_apply, hslot]
  have hdim : k * (n + 1) + boundaryCount G (cutList l x.component r) * n = D := by rw [hc]
  rw [loopIntegrand, graphIntegrand_eq_ofReal,
    graphIntegrand_eq_signedProduct (x.isGraph_cut r) hdeg _ hperm hpair z y' _ _,
    sortingSign_actionSlots_change c r, signedProduct, parameterSign_eq_dataSign, List.map_map,
    show factorData ∘ slotFactor (x.cut r) z y' = slotData (x.cut r) from rfl, hdata,
    show ((k * (n + 1) + boundaryCount G (cutList l x.component r) * n : ℕ) : ℤ) = (D : ℤ) from
      congrArg Nat.cast hdim,
    hforms, wedgeValue_map_comp, wedgeValue_congr_cast _ hdim.symm, configurationCast_cast]
  congr 1
  simp only [signValue_mul]
  ring

variable [Fintype ι] [DecidableEq ι]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The changes to one loop cancel.** -/
theorem sum_loopIntegrand_eq_zero (hV : V.IsUnimodular) (hdeg : ∀ r, G.deg r ≤ n + 1)
    (y : LoopConfiguration V l v) (r : G.Res) (z : Fin k → M) (yb : Fin (boundaryCount G l) → N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) :
    ∑ t : Σ x, VertexChange x y, loopIntegrand t.1 r z yb w = 0 := by
  obtain ⟨C, hC⟩ := exists_loopIntegrand_change hdeg y r
  set pre := [cutFormA z yb (Sum.inl ⟨v, y.start⟩ : HalfEdge V G y.monomial l) r,
    cutFormB z yb (Sum.inl ⟨v, y.finish⟩ : HalfEdge V G y.monomial l) r]
  set post := (restSlots y r).map (slotHom y.joins z yb)
  have hzero : ∑ t : Σ x, VertexChange x y, signValue t.2.loopSign •
      (t.2.coeffForm (z v)).compContinuousLinearMap (bulkProjection n v) =
        (0 : ConfigurationVector n k (boundaryCount G l)
          [⋀^Fin (V.coeffDegree (y.monomial v))]→L[ℝ] ℝ) := by
    refine ContinuousAlternatingMap.ext fun u => ?_
    have h := congrArg (fun T : EuclideanSpace ℝ (Fin (n + 1))
      [⋀^Fin (V.coeffDegree (y.monomial v))]→L[ℝ] ℝ => T (bulkProjection n v ∘ u))
      (sum_loopSign_smul_coeffForm hV y (z v))
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply] at h ⊢
    exact h
  rw [Finset.sum_congr rfl fun t _ => hC t.1 t.2 z yb w, ← Complex.ofReal_sum,
    Complex.ofReal_eq_zero]
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  simp only [← wedgeValue_smul]
  rw [← wedgeValue_sum, hzero]
  refine mul_eq_zero_of_right _
    (wedgeValue_eq_zero_of_mem (q := V.coeffDegree (y.monomial v)) ?_ w)
  exact List.mem_append_right _ List.mem_cons_self

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

open Classical in
/-- **The graphs with the two coordinates at one vertex sum to zero.** -/
theorem loopRemainder_eq_zero (hV : V.IsUnimodular) (hdeg : ∀ r, G.deg r ≤ n + 1)
    (hconv : FeynmanStateConverges V G oM oN) (K : ℕ) (r : G.Res) :
    loopRemainder V l oM oN K r = 0 := by
  rw [loopRemainder, sum_cuttableEdges_loop (fun τ j t =>
    graphWeight V G oM oN τ (cutList l j r) (cutGraph t.1 t.2.1 t.2.2 j r))]
  refine Finset.sum_eq_zero fun v _ => LoopConfiguration.sum_eq_zero _ fun y => ?_
  set Φ : LoopConfiguration V l v → (Fin K → M) → (Fin (boundaryCount G l) → N) →
      (Fin (K * (n + 1) + boundaryCount G l * n) →
        ConfigurationVector n K (boundaryCount G l)) → ℂ := fun x => loopIntegrand x r
  have hint : ∀ x, IsConfigurationIntegrable oM oN (Φ x) := fun x =>
    (isConfigurationIntegrable_cast oM oN
      (boundaryCount_relabel (boundaryPositions_cutList (j := x.component) (r := r))).symm _).mpr
      (hconv K x.monomial (cutList l x.component r) (x.cut r) (x.isGraph_cut r))
  have hweight : ∀ t : Σ x, VertexChange x y,
      graphWeight V G oM oN t.1.monomial (cutList l t.1.component r) (t.1.cut r) =
        hbarMonomial (graphConstant (y.cut r) * configurationIntegral oM oN (Φ t.1))
          (graphExponent (y.cut r)) := by
    rintro ⟨x, c⟩
    have hE : edgeCount V G x.monomial (cutList l x.component r) (x.cut r) =
        edgeCount V G y.monomial (cutList l y.component r) (y.cut r) := by
      have hx := edgeCount_cutGraph x.cuttable r
      have hy := edgeCount_cutGraph y.cuttable r
      have : edgeCount V G x.monomial l x.joins = edgeCount V G y.monomial l y.joins := by
        unfold edgeCount
        congr 1
        refine Finset.card_equiv (vertexwiseInsertion c.equiv) fun h => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c.joins_eq]
        rcases x.joins h with u | u <;> rfl
      simp only [LoopConfiguration.cut]
      omega
    obtain ⟨hpx, hsx⟩ := prod_blockConstant_relabel
      (boundaryPositions_cutList (j := x.component) (r := r))
      (block_cutList (l := l) (j := x.component) (r := r))
    obtain ⟨hpy, hsy⟩ := prod_blockConstant_relabel
      (boundaryPositions_cutList (j := y.component) (r := r))
      (block_cutList (l := l) (j := y.component) (r := r))
    rw [graphWeight_eq, ← configurationIntegral_cast oM oN
      (boundaryCount_relabel (boundaryPositions_cutList (j := x.component) (r := r))).symm
      (graphIntegrand V G x.monomial (cutList l x.component r) (x.cut r))]
    simp only [graphConstant, graphExponent, hE, hpx, hsx, hpy, hsy]
    rfl
  refine (Finset.sum_congr rfl fun t _ => hweight t).trans ?_
  obtain ⟨-, hsum⟩ := configurationIntegral_finsetSum (oM := oM) (oN := oN) Finset.univ
    (fun t : Σ x, VertexChange x y => Φ t.1) fun t _ => hint t.1
  have hz : (fun z yb w => ∑ t : Σ x, VertexChange x y, Φ t.1 z yb w) =
      fun z yb w => (0 : ℂ) * Φ y z yb w := funext fun z => funext fun yb => funext fun w => by
    rw [zero_mul]
    exact sum_loopIntegrand_eq_zero hV hdeg y r z yb w
  rw [hz, configurationIntegral_mul_left, zero_mul] at hsum
  rw [← hbarMonomial_sum, ← Finset.mul_sum, ← hsum, mul_zero, hbarMonomial_zero]

end BVBFV
