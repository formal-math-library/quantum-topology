import Canon.Lemmas.StringNet.CylinderBigonEntries

/-!
# The cylinder over the sphere with two edges averages over the group

For the graded vector spaces of a finite group `G` the state space of the sphere with two vertices
joined by two edges has one line for every element `g`, the first edge labelled `g` and the second
`g⁻¹`. The operator of the cylinder sends each of them to the average over all.

## Main result

* `StringNet.exists_basis_weightedCylinderSum_bigonSphere`: the operator in a basis of these lines.
-/

namespace StringNet

universe u v

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG CombinatorialMapB
open scoped TensorProduct

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type v} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} (o : Orientation bigonSphere)
  (ho0 : o.1 0 = true) (ho3 : o.1 3 = true)

/-- The labelling of the two edges by an element and its inverse. -/
noncomputable def inverseLabels (k : Type u) [Field k] {G : Type v} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) (g : G) : Fin 2 → SimpleClass (VecG k ω) :=
  ![simpleClassEquiv k ω g, simpleClassEquiv k ω g⁻¹]

include ho0 ho3 in
/-- **Averaging over the group**: on the sphere with two edges there is a basis of vectors with the
edges labelled by an element and its inverse of which each goes to the average of all. -/
theorem exists_basis_weightedCylinderSum_bigonSphere
    (r : {r : SimpleClass (VecG k ω) → k //
      ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = PivotalCategoryB.dim i.out}) :
    ∃ b : Module.Basis G k (labelSumSpace k (VecG k ω) bigonSphere o ![0, 1]),
      (∀ g, b g ∈ LinearMap.range
        (labelIncl k (VecG k ω) bigonSphere o ![0, 1] (inverseLabels k ω g))) ∧
      ∀ g, weightedCylinderSum k bigonSphere o ![0, 1] r.1 (b g) =
        (Nat.card G : k)⁻¹ • ∑ᶠ h, b h := by
  classical
  let _ : DecidableEq (Fin 2 → SimpleClass (VecG k ω)) := Classical.decEq _
  have hb : ∀ f, bigonSphere.face ((![0, 1] : Fin 2 → Fin 4) f) = f := by decide
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out := fun i =>
    sq_eq_scalarDim_of_smul_id_eq_dim k (r.2 i)
  have hr0 := ne_zero_of_sq_eq_scalarDim k r.1 hr
  let π := weightedDualGraphMap k (C := VecG k ω) bigonSphere o ![0, 1] r.1
  let A := weightedCylinderSum k (C := VecG k ω) bigonSphere o ![0, 1] r.1
  let P := (LinearEquiv.ofBijective π (bijective_weightedDualGraphMap k (C := VecG k ω)
    bigonSphere o ![0, 1] hb r.1 hr0))
  let T := fun s : G => P.symm.toLinearMap ∘ₗ
    loops k bigonSphere o ![0, 1] (loopAt (0 : Fin 2) (single k ω s)) ∘ₗ π
  let i := fun g : G => labelIncl k (VecG k ω) bigonSphere o ![0, 1] (inverseLabels k ω g)
  let q : ∀ n : Fin 2 → SimpleClass (VecG k ω),
      labelSumSpace k (VecG k ω) bigonSphere o ![0, 1] →ₗ[k]
        labelSpace k (VecG k ω) bigonSphere o ![0, 1] n :=
    fun n => DirectSum.component k (Fin 2 → SimpleClass (VecG k ω))
      (fun m => labelSpace k (VecG k ω) bigonSphere o ![0, 1] m) n
  let c := fun g : G => q (inverseLabels k ω g)
  have hdim : ∀ s : G, PivotalCategoryB.scalarDim k (single k ω s) = 1 := fun s => by
    obtain ⟨e⟩ := nonempty_out_simpleClassEquiv_iso k ω s
    rw [← PivotalCategoryB.scalarDim_eq_of_iso k e, VecG.scalarDim_out]
  -- loops are absorbed on both sides
  have hπ : ∀ L : List (Fin 2), L.Nodup → (∀ p, p ∈ L) → ∀ y, π (A y) =
      (L.map (plaquette k (C := VecG k ω) bigonSphere o ![0, 1])).prod (π y) := fun L hL hm =>
    LinearMap.congr_fun (weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp
      k bigonSphere o ![0, 1] hb r.1 hr L hL hm)
  have hTA : ∀ s y, T s (A y) = A y := fun s y => by
    have hB : loops k bigonSphere o ![0, 1] (loopAt (0 : Fin 2) (single k ω s)) *
          plaquette k (C := VecG k ω) bigonSphere o ![0, 1] 0 =
        PivotalCategoryB.scalarDim k (single k ω s) • plaquette k bigonSphere o ![0, 1] 0 :=
      mul_loopProjector' k (fun X => loops k bigonSphere o ![0, 1] (loopAt (0 : Fin 2) X))
        (loops_loopAt_eq_finsum k bigonSphere o ![0, 1] hb 0)
        (loops_loopAt_mul k bigonSphere o ![0, 1] 0) _
    rw [hdim, one_smul] at hB
    have hy := hπ [0, 1] (by decide) (by decide) y
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply] at hy
    refine P.symm_apply_eq.2 ?_
    change _ = π (A y)
    rw [LinearMap.comp_apply, hy]
    exact LinearMap.congr_fun hB _
  have hAT : ∀ s y, A (T s y) = A y := fun s y => P.injective <| by
    have hB := plaquette_mul_loops k (C := VecG k ω) bigonSphere o ![0, 1] hb 0 (single k ω s)
    rw [hdim, one_smul] at hB
    have hy := hπ [1, 0] (by decide) (by decide)
    change π (A (T s y)) = π (A y)
    rw [hy, hy, show π (T s y) = _ from P.apply_symm_apply _]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Module.End.mul_apply]
    exact congrArg _ (LinearMap.congr_fun hB _)
  have hinj : Function.Injective (inverseLabels k ω) := fun g h hgh =>
    (simpleClassEquiv k ω).injective (congrFun hgh 0)
  have hci : ∀ g x, c g (i g x) = x := fun g => DirectSum.component.lof_self k _
  have hqi : ∀ n h, inverseLabels k ω h ≠ n → ∀ x, q n (i h x) = 0 := fun n h hn x =>
    (DirectSum.component.of (R := k) (i := n) (j := inverseLabels k ω h) (b := x)).trans
      (dif_neg hn)
  -- a vector fixed by the operator with a component on every line
  obtain ⟨u, hAu, hu⟩ : ∃ u, A u = u ∧ ∀ g, c g u ≠ 0 := by
    obtain ⟨v, hv⟩ := @exists_ne _
      (nontrivial_stateSpace k (C := VecG k ω) bigonSphere o ![0, 1]) 0
    obtain ⟨m, hm⟩ : ∃ m, q m v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (DirectSum.ext_component k hall)
    refine ⟨A (labelIncl k (VecG k ω) bigonSphere o ![0, 1] m _), LinearMap.congr_fun
      (weightedCylinderSum_comp_weightedCylinderSum k bigonSphere o ![0, 1] hb r.1 hr) _,
      fun g => component_weightedCylinderSum_bigonSphere_vecG_ne_zero o ho0 ho3 r m _ ?_ _ hm⟩
    exact (classDeg_simpleClassEquiv _).trans (congrArg _ (classDeg_simpleClassEquiv g).symm)
  let e := fun g : G => i g (c g u)
  let _ := Fintype.ofFinite G
  have hsum : ∑ᶠ g, e g = u := by
    rw [finsum_eq_sum_of_fintype]
    refine DirectSum.ext_component k fun n => ?_
    change q n _ = q n u
    by_cases hn : ∃ g, inverseLabels k ω g = n
    · obtain ⟨g, rfl⟩ := hn
      rw [map_sum, Finset.sum_eq_single g (fun h _ hh => hqi _ h (hinj.ne hh) _)
        fun h => absurd (Finset.mem_univ g) h]
      exact hci g _
    · rw [map_sum, Finset.sum_eq_zero fun h _ => hqi n h (fun hh => hn ⟨h, hh⟩) _]
      by_contra hne
      have h1 := classDeg_eq_inv_of_ne_zero o ho0 ho3 n _ (Ne.symm hne)
      refine hn ⟨classDeg k ω (n 0), funext fun j => (simpleClassEquiv k ω).symm.injective ?_⟩
      fin_cases j
      · exact classDeg_simpleClassEquiv _
      · exact (classDeg_simpleClassEquiv _).trans h1.symm
  have hTe : ∀ s g, T s (e g) = e (s⁻¹ * g) := by
    intro s
    have hmove : ∀ g x, ∃ z, T s (i g x) = i (s⁻¹ * g) z := fun g x => by
      have hd : ∀ h : G, classDeg k ω (simpleClassEquiv k ω h) = h := classDeg_simpleClassEquiv
      obtain ⟨z, hz⟩ := exists_loops_loopAt_labelIncl_bigonSphere o ho0 ho3 r.1 hr0 s
        (inverseLabels k ω g) (inverseLabels k ω (s⁻¹ * g))
        (by rw [inverseLabels, inverseLabels]; simp [hd])
        (by rw [inverseLabels, inverseLabels]; simp [hd]) x
      exact ⟨z, P.symm_apply_eq.2 hz⟩
    intro g
    obtain ⟨z, hz⟩ := hmove g (c g u)
    refine hz.trans (congrArg (i (s⁻¹ * g)) ?_)
    have h1 : c (s⁻¹ * g) (T s u) = z := by
      rw [← hsum, finsum_eq_sum_of_fintype, map_sum, map_sum,
        Finset.sum_eq_single g (fun h _ hne => ?_) fun h => absurd (Finset.mem_univ g) h,
        show T s (e g) = _ from hz]
      · exact hci _ z
      · obtain ⟨w, hw⟩ := hmove h (c h u)
        rw [show T s (e h) = _ from hw]
        exact hqi _ _ (hinj.ne fun hh => hne (mul_left_cancel hh)) w
    rw [← h1, ← hAu, hTA]
  have hAe : ∀ g, A (e g) = (Nat.card G : k)⁻¹ • ∑ᶠ h, e h := by
    have h1 : ∀ g, A (e g) = A (e 1) := fun g => by
      rw [← hAT g, hTe, inv_mul_cancel]
    intro g
    have h2 : (Nat.card G : k) • A (e g) = u := by
      rw [← hAu, ← hsum, finsum_eq_sum_of_fintype, map_sum,
        Finset.sum_congr rfl fun h _ => (h1 h).trans (h1 g).symm, Finset.sum_const,
        Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
    rw [hsum, ← h2, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne'), one_smul]
  have hli : LinearIndependent k e := by
    refine Fintype.linearIndependent_iff.2 fun a ha g => ?_
    have h1 := congrArg (c g) ha
    rw [map_sum, map_zero, Finset.sum_eq_single g (fun h _ hne => ?_)
      fun h => absurd (Finset.mem_univ g) h, map_smul, hci] at h1
    · exact (smul_eq_zero.1 h1).resolve_right (hu g)
    · rw [map_smul, hqi _ _ (hinj.ne hne), smul_zero]
  have hcard : Fintype.card G =
      Module.finrank k (labelSumSpace k (VecG k ω) bigonSphere o ![0, 1]) := by
    rw [finrank_stateSpace_bigonSphere_vecG ω o ho0 ho3, Nat.card_eq_fintype_card]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hcard, fun g => ?_, fun g => ?_⟩
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact ⟨_, rfl⟩
  · rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact hAe g

end StringNet
