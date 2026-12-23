import Canon.Lemmas.BordismPresentation.StringNet.Closed.Absorb
import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopValue
import Canon.Lemmas.BordismPresentation.StringNet.Closed.PlaquetteExists
import Canon.Lemmas.BordismPresentation.StringNet.Forest.Central
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Class
import Canon.Lemmas.TensorCat.SphericalDimNeZero

/-!
# The operators of the punctures are commuting projectors

Loops round two punctures are drawn in disjoint discs, so their order does not matter.  The
operator of a puncture does not see a loop of colour `i` next to it but for the factor `d_i`, as
by absorption it takes one value on graphs with one value in a disc round the puncture; so it is
idempotent.

## Main results

* `BordismPresentation.StringNets.linearMap_ext_netClass`: classes of graphs span.
* `BordismPresentation.StringNets.commute_plaquette`: the operators commute.
* `BordismPresentation.StringNets.isIdempotentElem_plaquette`: they are idempotent.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] {S : Type s} [TopologicalSpace S]
  [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {U : Set S}

/-- **Classes of graphs span**: linear maps that agree on them are equal. -/
theorem linearMap_ext_netClass [MonoidalPreadditive C] [MonoidalLinear k C] {W : Type*}
    [AddCommGroup W] [Module k W] {f f' : NetSpace k C σ U →ₗ[k] W}
    (h : ∀ G, f (netClass k σ (Finsupp.single G 1)) = f' (netClass k σ (Finsupp.single G 1))) : f =
        f' :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext fun G a => by
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    exact congrArg (a • ·) (h G))

variable [MonoidalPreadditive C] [MonoidalLinear k C] [T2Space S] {P : Set S} {p q : S}
  {B B' : Module.End k (NetSpace k C σ Pᶜ)}

/-- **The operators of the punctures commute.** -/
theorem commute_plaquette [Finite (SimpleClass C)] (hP : P.Finite) (hp : p ∈ P) (hq : q ∈ P)
    (hB : IsPlaquette k P p B) (hB' : IsPlaquette k P q B') : Commute B B' := by
  have := Fintype.ofFinite (SimpleClass C)
  rcases eq_or_ne p q with rfl | hpq
  · have : B = B' := linearMap_ext_netClass fun G => by
      choose G' hG' using (hB G).1
      rw [(hB G).2 G' hG', (hB' G).2 G' hG']
    exact this ▸ Commute.refl B
  refine linearMap_ext_netClass fun G => ?_
  -- disjoint discs round the two points, off the graph
  obtain ⟨g, hg, rfl, hgP, hgO⟩ := exists_puncture_disc (σ := σ) hP hp
    ((isClosed_support G).isOpen_compl.mem_nhds (notMem_support (not_not.2 hp) G))
  have hcl : IsClosed (g '' unitSquare) :=
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hg)).isClosed
  obtain ⟨g', hg', rfl, hgP', hgO'⟩ := exists_puncture_disc (σ := σ) hP hq
    (((isClosed_support G).union hcl).isOpen_compl.mem_nhds (by
      rintro (h | h)
      · exact notMem_support (not_not.2 hq) G h
      · exact hpq (hgP.subset ⟨h, hq⟩).symm))
  have hoff : ∀ z ∈ unitSquare, g z ∉ G.support ∧ g z ∉ g' '' unitSquare := fun z hz =>
    ⟨hgO hz, fun ⟨w, hw, e⟩ => hgO' hw (.inr ⟨z, hz, e.symm⟩)⟩
  have hoff' : ∀ z ∈ unitSquare, g' z ∉ G.support ∧ g' z ∉ g '' unitSquare := fun z hz =>
    ⟨fun h => hgO' hz (.inl h), fun h => hgO' hz (.inr h)⟩
  choose L hLd hL using fun i : SimpleClass C =>
    exists_graph_loop hP i.out G hg hgP fun z hz => (hoff z hz).1
  choose L' hLd' hL' using fun i : SimpleClass C =>
    exists_graph_loop hP i.out G hg' hgP' fun z hz => (hoff' z hz).1
  choose K hKd hK using fun i j : SimpleClass C =>
    exists_graph_loop hP i.out (L' j) hg hgP fun z hz hm => by
      have hm : g z ∈ (loopData G.toGraphData (g' ∘ rim) j.out).support := hLd' j ▸ hm
      rw [support_loopData] at hm
      rcases hm with hm | ⟨t, ht, e⟩
      exacts [(hoff z hz).1 hm, (hoff z hz).2 (e ▸ mem_image_of_mem g' (RimLoop.rim_mem ht))]
  choose K' hKd' hK' using fun i j : SimpleClass C =>
    exists_graph_loop hP i.out (L j) hg' hgP' fun z hz hm => by
      have hm : g' z ∈ (loopData G.toGraphData (g ∘ rim) j.out).support := hLd j ▸ hm
      rw [support_loopData] at hm
      rcases hm with hm | ⟨t, ht, e⟩
      exacts [(hoff' z hz).1 hm, (hoff' z hz).2 (e ▸ mem_image_of_mem g (RimLoop.rim_mem ht))]
  have hswap : ∀ i j, netClass k σ (Finsupp.single (K i j) 1) = netClass k σ
      (Finsupp.single (K' j i) 1) := fun i j => by
    refine netClass_eq_of_agreeOutside_empty ?_
    rw [GraphData.AgreeOutside, hKd, hLd', hKd', hLd]
    exact ⟨occursOutside_loopData_comm _ _ _ _ _ _, occursOutside_loopData_comm _ _ _ _ _ _⟩
  show B (B' (netClass k σ (Finsupp.single G 1))) = B' (B (netClass k σ (Finsupp.single G 1)))
  rw [(hB' G).2 L' hL', (hB G).2 L hL]
  simp only [finsum_eq_sum_of_fintype, map_smul, map_sum, (hB (L' _)).2 _ fun i => hK i _,
    (hB' (L _)).2 _ fun i => hK' i _, hswap]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    congr 1
    ring

omit [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [T2Space S] in
/-- A vertex recoloured by its own colour gives the graph back. -/
theorem recolourGraph_self (G : ColouredGraph C σ U) (v : Fin G.numVertices) :
    recolourGraph G v (G.vertexColour v) = G :=
  colouredGraph_ext (recolour_self G.toGraphData v)

/-- **The operator of a puncture is idempotent.** -/
theorem isIdempotentElem_plaquette [IsAlgClosed k] [CharZero k] [IsFusion k C] [IsSpherical C]
    (hP : P.Finite) (hp : p ∈ P) (hB : IsPlaquette k P p B) :
    IsIdempotentElem B := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have hC : IsUnitCentral C :=
    isUnitCentral_of_surjective k (IsFusion.unit_end (k := k) (C := C)).surjective
  have hD : ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2 ≠ 0 := by
    have := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
    rwa [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at this
  refine linearMap_ext_netClass fun G => ?_
  obtain ⟨g, hg, rfl, hgP, hgO⟩ := exists_puncture_disc (σ := σ) hP hp
    ((isClosed_support G).isOpen_compl.mem_nhds (notMem_support (not_not.2 hp) G))
  have hdis : Disjoint G.support (g '' unitSquare) :=
    disjoint_right.2 fun x ⟨z, hz, e⟩ hx => hgO hz (e ▸ hx)
  have hGv : ∀ Q ⊆ unitSquare, HasValue G.toGraphData g Q [] (𝟙 (𝟙_ C)) := fun Q hQ =>
    .empty (hdis.mono_right (image_mono hQ))
  choose L _ hL hag hv hval ht₁ ht₂ hp₁ hp₂ using fun i : SimpleClass C =>
    exists_loop_value (k := k) ‹IsFusion k C› hP hg hgP i.out G hdis
  have key : ∀ i, B (netClass k σ (Finsupp.single (L i) 1)) =
      PivotalCategoryB.scalarDim k i.out • B (netClass k σ (Finsupp.single G 1)) := fun i => by
    obtain ⟨v, hvg⟩ := hv i
    set d := PivotalCategoryB.scalarDim k i.out
    have hd : d ≠ 0 := scalarDim_ne_zero_of_simple k ‹IsFusion k C› i.out
    obtain ⟨f, hf, hfv⟩ := exists_linear_value (k := k) (L i) hg (hval i) v isPiece_unitSquare hvg
    -- the loop with its vertex divided by the dimension
    let H := recolourGraph (L i) v (d⁻¹ • (L i).vertexColour v)
    have hH : netClass k σ (Finsupp.single H 1) = d⁻¹ • netClass k σ (Finsupp.single (L i) 1) := by
      have := sum_smul_netClass_recolour (L i) v ![(1 : k), -d⁻¹]
        ![d⁻¹ • (L i).vertexColour v, (L i).vertexColour v] (by simp [Fin.sum_univ_two])
      simpa [Fin.sum_univ_two, recolourGraph_self, ← sub_eq_add_neg, sub_eq_zero] using this
    have hHv : HasValue H.toGraphData g unitSquare [] (𝟙 (𝟙_ C)) := by
      have := hfv (d⁻¹ • (L i).vertexColour v)
      rwa [map_smul, hf, smul_smul, inv_mul_cancel₀ hd, one_smul] at this
    have hGH : G.AgreeOutside H.toGraphData (g '' unitSquare) :=
      AgreeOutside.trans (hag i) (by
        have := agreeOutside_recolour (L i) v ((L i).vertexColour v)
          (d⁻¹ • (L i).vertexColour v) (.inl hvg)
        rwa [recolour_self] at this)
    have hside : ∀ z, z.im = 1 / 2 → z.re = 0 ∨ z.re = 1 → g z ∉ G.support := fun z h h' =>
      hgO ⟨by rcases h' with h' | h' <;> constructor <;> linarith,
        by constructor <;> linarith⟩
    have := plaquette_netClass_eq_of_hasValue hC hP hB hg rfl hgP hGH (fun K hK => by
      rcases hK with rfl | rfl
      · exact ⟨isTransverse_of_hasLegs K hg (isPiece_unitSquare.inter_lowerSide _ _)
            ⟨⟨1 / 2, 1 / 4⟩, by
              rw [interior_inter, interior_unitSquare, interior_lowerSide Complex.I_ne_zero]
              exact ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩⟩
            (hasLegs_of_hasValue K hg (hGv _ inter_subset_left)
              (isPiece_unitSquare.inter_lowerSide _ _)),
          isTransverse_of_hasLegs K hg (isPiece_unitSquare.inter_upperSide _ _)
            ⟨⟨1 / 2, 3 / 4⟩, by
              rw [interior_inter, interior_unitSquare, interior_upperSide Complex.I_ne_zero]
              exact ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩⟩
            (hasLegs_of_hasValue K hg (hGv _ inter_subset_left)
              (isPiece_unitSquare.inter_upperSide _ _)),
          hside _ rfl (.inl rfl), hside _ rfl (.inr rfl)⟩
      · exact ⟨ht₁ i, ht₂ i, hp₁ i, hp₂ i⟩) (hGv _ Subset.rfl) hHv
    rw [this, hH, map_smul, smul_smul, mul_inv_cancel₀ hd, one_smul]
  show B (B (netClass k σ (Finsupp.single G 1))) = B (netClass k σ (Finsupp.single G 1))
  conv_lhs => rw [(hB G).2 L hL]
  simp only [finsum_eq_sum_of_fintype, map_smul, map_sum, key, smul_smul, ← sq]
  rw [← Finset.sum_smul, smul_smul, inv_mul_cancel₀ hD, one_smul]

end BordismPresentation.StringNets
