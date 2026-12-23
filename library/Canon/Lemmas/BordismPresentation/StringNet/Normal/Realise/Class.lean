import Canon.BordismPresentation.StringNet.Space
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarShrink
import Canon.Lemmas.BordismPresentation.StringNet.Value.Linear

/-!
# Equations between classes of coloured graphs

Values in one disc of graphs that agree outside it give equations between their classes.  Graphs
that agree everywhere have one class, and the class of a graph is linear in the colour of each
vertex.

## Main definitions and results

* `BordismPresentation.StringNets.inclusion_netClass`: inclusions on classes.
* `BordismPresentation.StringNets.sum_smul_netClass_eq_zero`, `netClass_eq_of_hasValue`.
* `BordismPresentation.StringNets.netClass_eq_of_agreeOutside_empty`: agreement everywhere.
* `BordismPresentation.StringNets.sum_smul_netClass_recolour`: linearity at a vertex.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

section Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- Agreement outside a set is agreement outside every larger one. -/
theorem agreeOutside_mono {G G' : GraphData C S} {K K' : Set S} (hK : K ⊆ K')
    (h : G.AgreeOutside G' K) : G.AgreeOutside G' K' :=
  have key : ∀ {H H' : GraphData C S}, H.OccursOutside H' K → H.OccursOutside H' K' :=
    fun h => ⟨fun e a ha b hb hab hn => h.1 e a ha b hb hab fun t ht hm => hn t ht (hK hm),
      fun v hv => h.2 v fun hm => hv (hK hm)⟩
  ⟨key h.1, key h.2⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S}

/-- Graphs that differ in the colour of one vertex in a set agree outside it. -/
theorem agreeOutside_recolour (G : ColouredGraph C σ U) (v : Fin G.numVertices)
    (a a' : 𝟙_ C ⟶ lineObj (G.ends v)) {K : Set S} (h : G.vertex v ∈ K ∨ a = a') :
    (recolour G.toGraphData v a).AgreeOutside (recolour G.toGraphData v a') K := by
  have key : ∀ d d' : 𝟙_ C ⟶ lineObj (G.ends v), G.vertex v ∈ K ∨ d = d' →
      (recolour G.toGraphData v d).OccursOutside (recolour G.toGraphData v d') K :=
    fun d d' hd => by
    refine ⟨fun e α hα β hβ _ _ => ⟨e, id, rfl, strictMono_id.strictMonoOn _, continuousOn_id,
        fun t ht => ⟨hα.1.trans ht.1, ht.2.trans hβ.2⟩, fun _ _ => rfl⟩,
      fun w hw => ⟨w, rfl, rfl, ?_, fun _ x hx =>
        ⟨x, hx, 1, ⟨one_pos, le_rfl⟩, id, rfl, strictMono_id.strictMonoOn _, continuousOn_id,
          mapsTo_id _, fun _ _ => rfl⟩⟩⟩
    refine (Category.comp_id _).trans ?_
    rcases hd with hd | rfl
    · have hne : w ≠ v := fun he => hw (Set.mem_of_eq_of_mem (congrArg G.vertex he) hd)
      simp [recolour, hne]
    · rfl
  exact ⟨key a a' h, key a' a (h.imp_right Eq.symm)⟩

/-- A graph agrees with itself. -/
theorem agreeOutside_self (G : ColouredGraph C σ U) (K : Set S) :
    G.AgreeOutside G.toGraphData K := by
  rcases isEmpty_or_nonempty (Fin G.numVertices) with hG | ⟨⟨v⟩⟩
  · have hE : ∀ e : Fin G.numEdges, False := fun e => hG.false (G.source e)
    exact ⟨⟨fun e => (hE e).elim, fun v => (hG.false v).elim⟩,
      ⟨fun e => (hE e).elim, fun v => (hG.false v).elim⟩⟩
  · simpa [recolour_self] using
      agreeOutside_recolour G v (G.vertexColour v) (G.vertexColour v) (K := K) (.inr rfl)

end Data

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The inclusion of a part carries the class of a graph to the class of the same graph. -/
theorem inclusion_netClass {U' : Set S} (hU : U ⊆ U') (G : ColouredGraph C σ U) :
    _root_.BordismPresentation.StringNet.inclusion k σ hU (netClass k σ (Finsupp.single G 1)) =
      netClass k σ (Finsupp.single (G.ofSubset hU) 1) := by
  refine (Submodule.mapQ_apply _ _ _ _).trans ?_
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **Null combinations**: values in a disc that cancel give classes that cancel. -/
theorem sum_smul_netClass_eq_zero (hd : IsEmbeddedDisc σ U h) {n : ℕ} (x : Fin n → k)
    (G : Fin n → ColouredGraph C σ U) {L : List (Leg C)} (y : Fin n → (𝟙_ C ⟶ legsObj L))
    (hy : ∀ i, HasValue (G i).toGraphData h unitSquare L (y i))
    (ha : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare))
    (h0 : ∑ i, x i • y i = 0) : ∑ i, x i • netClass k σ (Finsupp.single (G i) 1) = 0 := by
  have e : ∑ i, x i • netClass k σ (Finsupp.single (G i) 1) =
      (nullSubspace k C σ U).mkQ (∑ i, Finsupp.single (G i) (x i)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [netClass, ← map_smul, Finsupp.smul_single_one]
  rw [e]
  exact (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.subset_span ⟨n, x, G, L, h, y, hd, hy, ha, h0, rfl⟩)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **Graphs with one value in a disc and one outside have one class.** -/
theorem netClass_eq_of_hasValue (hd : IsEmbeddedDisc σ U h) {G G' : ColouredGraph C σ U}
    {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L} (hc : HasValue G.toGraphData h unitSquare L c)
    (hc' : HasValue G'.toGraphData h unitSquare L c)
    (ha : G.AgreeOutside G'.toGraphData (h '' unitSquare)) :
    netClass k σ (Finsupp.single G 1) = netClass k σ (Finsupp.single G' 1) := by
  have h0 := sum_smul_netClass_eq_zero hd ![(1 : k), -1] ![G, G'] ![c, c]
    (fun i => by fin_cases i <;> assumption)
    (fun i j => by
      fin_cases i <;> fin_cases j
      exacts [agreeOutside_self _ _, ha, ⟨ha.2, ha.1⟩, agreeOutside_self _ _])
    (by simp [Fin.sum_univ_two])
  simpa [Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] using h0

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] [Preadditive C] in
/-- In every star disc there is a disc off the graph, above the vertex. -/
theorem exists_disjointDisc (G : ColouredGraph C σ U) (v : Fin G.numVertices) :
    ∃ g : ℂ → S, IsEmbeddedDisc σ U g ∧ g '' unitSquare ⊆ G.support ᶜ := by
  obtain ⟨h, hd, hs⟩ := G.star v
  obtain ⟨-, hfr, -, hv, -, huniq, hedge⟩ := hs
  set R : ℂ → ℂ := fun w => ⟨1 / 2, 7 / 8⟩ + (1 / 8 : ℝ) • (w - squareCentre) with hR
  have hRre : ∀ w : ℂ, (R w).re = 1 / 2 + 1 / 8 * (w.re - 1 / 2) := fun w => by
    simp [hR, squareCentre]
  have hRim : ∀ w : ℂ, (R w).im = 7 / 8 + 1 / 8 * (w.im - 1 / 2) := fun w => by
    simp [hR, squareCentre]
  have hmap : MapsTo R unitSquare unitSquare := fun w hw => by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [hRre, hRim] <;>
      linarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2]
  refine ⟨h ∘ R, isEmbeddedDisc_comp hd (by fun_prop)
    (fun w w' e => sub_left_injective (smul_right_injective ℂ (by norm_num : (1 / 8 : ℝ) ≠ 0)
      (add_right_injective _ e))) hmap (fun w hw => ?_)
    (isSignedAffineSelectionAt_coneMap isPositiveConeMap_id (by norm_num) _ squareCentre), ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [hRre, hRim] <;>
      linarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2]
  · rintro _ ⟨w, hw, rfl⟩ (⟨u, hu⟩ | he)
    · obtain rfl := huniq u ⟨_, hmap hw, hu.symm⟩
      have h1 := congrArg Complex.im (hd.injOn (hmap hw)
        ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩ (hu.symm.trans hv))
      rw [hRim] at h1
      simp only at h1
      linarith [hw.2.1]
    · obtain ⟨e, t, ht, het⟩ := mem_iUnion.1 he
      obtain ⟨z, hz, y, hy, hye⟩ := hedge e t ht ⟨_, hmap hw, het.symm⟩
      obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i < (G.halfEdges v).length ∧
          z = ⟨(i + 1 : ℝ) / ((G.halfEdges v).length + 1), 0⟩ := by
        simpa [eq_comm] using hz
      have hyQ : y ∈ unitSquare := isPiece_unitSquare.segment_subset squareCentre_mem_interior
        (bottomPoint_mem_frontier hi) hy
      obtain rfl := hd.injOn hyQ (hmap hw) (hye.trans het)
      obtain ⟨a, b, ha, hb, hab, e1⟩ := hy
      have := congrArg Complex.im e1
      rw [hRim] at this
      simp at this
      nlinarith [hw.2.1]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **Graphs that agree everywhere have one class.** -/
theorem netClass_eq_of_agreeOutside_empty {G G' : ColouredGraph C σ U}
    (ha : G.AgreeOutside G'.toGraphData ∅) : netClass k σ (Finsupp.single G 1) = netClass k σ
        (Finsupp.single G' 1) := by
  rcases isEmpty_or_nonempty (Fin G.numVertices) with hG | ⟨⟨v⟩⟩
  · have hG' : IsEmpty (Fin G'.numVertices) :=
      ⟨fun w => (hG.false (ha.2.2 w (notMem_empty _)).choose).elim⟩
    have hE : IsEmpty (Fin G.numEdges) := ⟨fun e => hG.false (G.source e)⟩
    have hE' : IsEmpty (Fin G'.numEdges) := ⟨fun e => hG'.false (G'.source e)⟩
    obtain ⟨⟨n, m, vx, ed, so, tg, co, he, vc⟩, _, _, _, _, _, _, _, _, _, _, _⟩ := G
    obtain ⟨⟨n', m', vx', ed', so', tg', co', he', vc'⟩, _, _, _, _, _, _, _, _, _, _, _⟩ := G'
    have h0 : ∀ {a : ℕ}, IsEmpty (Fin a) → a = 0 := fun h => by
      by_contra hn
      exact h.false ⟨0, Nat.pos_of_ne_zero hn⟩
    obtain rfl : n = 0 := h0 hG
    obtain rfl : n' = 0 := h0 hG'
    obtain rfl : m = 0 := h0 hE
    obtain rfl : m' = 0 := h0 hE'
    obtain rfl : vx = vx' := funext fun i => i.elim0
    obtain rfl : ed = ed' := funext fun i => i.elim0
    obtain rfl : so = so' := funext fun i => i.elim0
    obtain rfl : tg = tg' := funext fun i => i.elim0
    obtain rfl : co = co' := funext fun i => i.elim0
    obtain rfl : he = he' := funext fun i => i.elim0
    obtain rfl : vc = vc' := funext fun i => i.elim0
    rfl
  · obtain ⟨g, hg, hdis⟩ := exists_disjointDisc G v
    refine netClass_eq_of_hasValue hg (.empty (disjoint_right.2 hdis)) (.empty ?_)
      (agreeOutside_mono (empty_subset _) ha)
    refine disjoint_right.2 fun x hx hx' => hdis hx ?_
    rcases hx' with ⟨w, rfl⟩ | hx'
    · obtain ⟨u, hu, -⟩ := ha.2.2 w (notMem_empty _)
      exact .inl ⟨u, hu⟩
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx'
      obtain ⟨e', ψ, -, -, -, hmaps, heq⟩ := ha.2.1 e 0 (left_mem_Icc.2 zero_le_one) 1
        (right_mem_Icc.2 zero_le_one) one_pos fun _ _ => notMem_empty _
      exact .inr (mem_iUnion.2 ⟨e', ψ t, hmaps ht, heq t ht⟩)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The class is linear in the colour of a vertex.** -/
theorem sum_smul_netClass_recolour (G : ColouredGraph C σ U) (v : Fin G.numVertices) {n : ℕ}
    (x : Fin n → k) (a : Fin n → (𝟙_ C ⟶ lineObj (G.ends v))) (h0 : ∑ i, x i • a i = 0) :
    ∑ i, x i • netClass k σ (Finsupp.single (recolourGraph G v (a i)) 1) = 0 := by
  obtain ⟨h, hd, hs⟩ := G.star v
  let q : List ℂ := (List.range (G.halfEdges v).length).map fun i =>
    ⟨(i + 1 : ℝ) / ((G.halfEdges v).length + 1), 0⟩
  have hq : q.length = (G.ends v).length := by simp [q, GraphData.ends]
  let L : List (Leg C) := (q.zip (G.ends v)).map fun p => ⟨p.1, p.2⟩
  have hp : L.map Leg.point = q := by
    simpa [L, Function.comp_def] using List.map_fst_zip hq.le
  have hcol : G.ends v = L.map Leg.colour := by
    simpa [L, Function.comp_def] using (List.map_snd_zip hq.ge).symm
  refine sum_smul_netClass_eq_zero hd x _ (L := L) (fun i => a i ≫ castLine hcol) (fun i => ?_)
    (fun i j => agreeOutside_recolour G v _ _
      (.inl ⟨_, openUnitSquare_subset (interior_unitSquare ▸ hs.1), hs.2.2.2.1.symm⟩)) ?_
  · have := HasValue.vertex (G := recolour G.toGraphData v (a i)) v _ hcol (by rw [hp]; exact hs)
    rwa [show (recolour G.toGraphData v (a i)).vertexColour v = a i from
      Function.update_self _ _ _] at this
  · simp only [← Linear.smul_comp, ← Preadditive.sum_comp, h0, Limits.zero_comp]

end BordismPresentation.StringNets
