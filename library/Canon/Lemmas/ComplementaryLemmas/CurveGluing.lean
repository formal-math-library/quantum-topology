import Canon.Lemmas.StableMappingClass.Moduli.Maps.Gluing

/-!
# The pattern of a gluing of stable curves

Along a gluing pattern every family of stable curves can be glued. Here is the converse: whenever a
stable curve is the gluing of a family, the pairs and labels form a gluing pattern. In particular
the arithmetic genus of the gluing is the sum of those of the curves plus the number of independent
cycles of the graph of the joins.
-/

open Function Set Topology StableMappingClass.Moduli
open scoped Manifold

namespace ComplementaryLemmas.CurveGluing

variable {g n : ℕ} {ι : Type} [Fintype ι] {gs ns : ι → ℕ} {C : StableNodalCurve g n}
  {Cs : ∀ v, StableNodalCurve (gs v) (ns v)} {joins : Set (Sym2 (Σ v, Fin (ns v)))}
  {leg : Fin n → Σ v, Fin (ns v)}

/-- **The pairs and labels of a gluing form a gluing pattern.** -/
theorem isGluingPattern_of_isGluing (h : C.IsGluing Cs joins leg) :
    IsGluingPattern gs ns g n joins leg := by
  classical
  obtain ⟨hcov, i, hi, hb, hn, hm⟩ := h
  have he : ∀ v, IsOpenEmbedding (i v) := fun v => (hi v).2
  set m : (Σ v, Fin (ns v)) → C.carrier := fun p => i p.1 ((Cs p.1).mark p.2) with hmdef
  have hinj : Injective m := fun p q hpq => injective_markOf Cs
    (hb.1 (a₁ := markOf Cs p) (a₂ := markOf Cs q) hpq)
  have hnew : ∀ z ∈ joins, Sym2.map m z ∈ C.nodePairs := fun z hz =>
    hn ▸ Or.inr (mem_image_of_mem _ hz)
  have hold : ∀ v, ∀ z ∈ (Cs v).nodePairs, Sym2.map (i v) z ∈ C.nodePairs := fun v z hz =>
    hn ▸ Or.inl (mem_iUnion.2 ⟨v, mem_image_of_mem _ hz⟩)
  refine ⟨?_, fun j k hjk => C.injective_mark ((hm j).trans ((congrArg m hjk).trans (hm k).symm)),
    fun z hz hd => ?_, fun z hz z' hz' p hp hp' => ?_, fun j z hz hj => ?_, hcov, fun v w => ?_,
    ?_⟩
  · obtain ⟨q⟩ := C.connected.toNonempty
    obtain ⟨⟨v, -⟩, -⟩ := hb.2 q.out
    exact ⟨v⟩
  · exact not_isDiag_of_mem_nodePairs (hnew z hz) ((Sym2.isDiag_map hinj).2 hd)
  · exact Sym2.map.injective hinj (eq_of_mem_nodePairs (hnew z hz) (hnew z' hz')
      (Sym2.mem_map.2 ⟨p, hp, rfl⟩) (Sym2.mem_map.2 ⟨p, hp', rfl⟩))
  · exact mark_notMem_branchSet C j (mem_branchSet_iff.2 ⟨_, hnew z hz, hm j ▸
      Sym2.mem_map.2 ⟨_, hj, rfl⟩⟩)
  · let R := Relation.EqvGen (fun a b => ∃ z ∈ joins, ∃ p ∈ z, ∃ q ∈ z, p.1 = a ∧ q.1 = b)
    let E := Equiv.ofBijective (fun p : Σ v, (Cs v).carrier => i p.1 p.2) hb
    have hE : ∀ u x, E.symm (i u x) = ⟨u, x⟩ := fun u x => E.symm_apply_eq.2 rfl
    have hm' : ∀ p, E.symm (m p) = markOf Cs p := fun p => hE _ _
    have hq := isOpenEmbedding_of_partition he hb.1
    let F : C(C.carrier, Bool) := ⟨fun y => decide (R v (E.symm y).1),
      (hq.isOpenMap.isQuotientMap hq.continuous hb.2).continuous_iff.2
        (continuous_sigma fun u => by
          refine (continuous_const (y := decide (R v u))).congr fun x => ?_
          simp only [comp_apply, hE])⟩
    have hF : ∀ z ∈ C.nodePairs, ∀ x ∈ z, ∀ y ∈ z, F x = F y := by
      intro z hz x hx y hy
      rw [hn] at hz
      rcases hz with hz | ⟨z, hz, rfl⟩
      · obtain ⟨u, z, -, rfl⟩ := mem_iUnion.1 hz
        obtain ⟨x, -, rfl⟩ := Sym2.mem_map.1 hx
        obtain ⟨y, -, rfl⟩ := Sym2.mem_map.1 hy
        simp only [F, ContinuousMap.coe_mk, hE]
      · obtain ⟨p, hp, rfl⟩ := Sym2.mem_map.1 hx
        obtain ⟨q, hq, rfl⟩ := Sym2.mem_map.1 hy
        simp only [F, ContinuousMap.coe_mk, hm', decide_eq_decide]
        exact ⟨fun h => h.trans _ _ _ (.rel _ _ ⟨z, hz, p, hp, q, hq, rfl, rfl⟩),
          fun h => h.trans _ _ _ (.rel _ _ ⟨z, hz, q, hq, p, hp, rfl, rfl⟩)⟩
    have := C.connected
    have hne : ∀ v, Nonempty (Cs v).carrier := fun v =>
      let ⟨q⟩ := (Cs v).connected.toNonempty
      ⟨q.out⟩
    have key : F (i v (hne v).some) = F (i w (hne w).some) :=
      PreconnectedSpace.constant (α := C.Glued) inferInstance
        (f := liftGlued C F fun k => hF _ ⟨k, rfl⟩ _ (Sym2.mem_mk_left _ _) _
          (Sym2.mem_mk_right _ _)) (ContinuousMap.continuous _) (x := C.toGlued _)
        (y := C.toGlued _)
    simp only [F, ContinuousMap.coe_mk, hE, decide_eq_decide] at key
    exact key.1 (.refl v)
  · have hfin : ∀ v, (Sym2.map (i v) '' (Cs v).nodePairs).Finite := fun v =>
      (finite_range _).image _
    have hbr : ∀ v, ∀ z ∈ Sym2.map (i v) '' (Cs v).nodePairs, ∀ y ∈ z,
        ∃ x ∈ (Cs v).branchSet, y = i v x := by
      rintro v _ ⟨z, hz, rfl⟩ y hy
      obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 hy
      exact ⟨x, mem_branchSet_iff.2 ⟨z, hz, hx⟩, rfl⟩
    have hnodes : C.nodes = (∑ v, (Cs v).nodes) + joins.ncard := by
      rw [← ncard_nodePairs, hn, ncard_union_eq ?_ (finite_iUnion hfin) ((toFinite joins).image _),
        ncard_image_of_injective _ (Sym2.map.injective hinj), ncard_iUnion_of_finite hfin ?_,
        finsum_eq_sum_of_fintype]
      · congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [ncard_image_of_injective _ (Sym2.map.injective (he v).injective), ncard_nodePairs]
      · intro v w hvw
        refine disjoint_left.2 fun z hz hz' => ?_
        induction z using Sym2.ind with
        | h a b =>
          obtain ⟨x, -, hx⟩ := hbr v _ hz a (Sym2.mem_mk_left a b)
          obtain ⟨y, -, hy⟩ := hbr w _ hz' a (Sym2.mem_mk_left a b)
          exact hvw (congrArg Sigma.fst (hb.1 (a₁ := ⟨v, x⟩) (a₂ := ⟨w, y⟩) (hx.symm.trans hy)))
      · refine disjoint_left.2 fun z hz hz' => ?_
        obtain ⟨v, hz⟩ := mem_iUnion.1 hz
        obtain ⟨z, hz'', rfl⟩ := hz'
        induction z using Sym2.ind with
        | h p q =>
          obtain ⟨x, hx, hx'⟩ := hbr v _ hz (m p) (Sym2.mem_map.2 ⟨p, Sym2.mem_mk_left p q, rfl⟩)
          obtain ⟨a, -, rfl⟩ := eq_markOf_of_apply_eq hb.1 hx'
          exact mark_notMem_branchSet _ _ hx
    have : ∀ v, CompactSpace (Cs v).carrier := fun v => (Cs v).compactSpace
    have : ∀ v, LocallyConnectedSpace (Cs v).carrier := fun v =>
      ChartedSpace.locallyConnectedSpace ℂ (Cs v).carrier
    obtain ⟨hsum, hcc⟩ := sum_genus_and_card_of_partition he hb
    have hgen : (∑ v, ∑ᶠ K : ConnectedComponents (Cs v).carrier,
        Surface.genus {x // ConnectedComponents.mk x = K}) + (∑ v, (Cs v).nodes) +
        Fintype.card ι = (∑ v, gs v) + ∑ v, Nat.card (ConnectedComponents (Cs v).carrier) := by
      rw [Fintype.card_eq_sum_ones, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => (Cs v).genus_eq
    have hC := C.genus_eq
    rw [hsum, hcc, hnodes] at hC
    omega

/-- **Along exactly the gluing patterns can stable curves be glued.** -/
theorem exists_isGluing_iff : (∃ C : StableNodalCurve g n, C.IsGluing Cs joins leg) ↔
    IsGluingPattern gs ns g n joins leg :=
  ⟨fun ⟨_, h⟩ => isGluingPattern_of_isGluing h, fun h => exists_isGluing h Cs⟩

end ComplementaryLemmas.CurveGluing
