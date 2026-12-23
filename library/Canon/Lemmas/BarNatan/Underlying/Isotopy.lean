/-
The cobordism underlying a curtain, and isotopic surfaces.
-/
import Canon.BarNatan.EmbeddedCob3
import Canon.Lemmas.BarNatan.Underlying.Euler

/-!
# Isotopic smooth surfaces

Smooth surfaces in the cylinder that an isotopy carries to each other are described by the same
abstract cobordism.  The isotopy may move the points of the side wall vertically.

## Main result

* `BarNatan.Underlying.of_boundaryIsotopic`
-/

open Set Metric Topology Function FurtherNotions AlgebraicTopology

noncomputable section

namespace BarNatan.Underlying

open CylinderCobordism EmbeddedCob3

/-- The components of a curtain are the curtains over the components of the curve. -/
theorem prod_mem_pieces_curtain {S K : Set ℂ} (hK : K ∈ pieces S) :
    K ×ˢ Icc (0 : ℝ) 1 ∈ pieces (curtain S) := by
  obtain ⟨z, hz, rfl⟩ := hK
  have h0 : ((z, 0) : ℂ × ℝ) ∈ curtain S := ⟨hz, by simp⟩
  refine ⟨(z, 0), h0, Subset.antisymm (fun p hp => ⟨?_, (connectedComponentIn_subset _ _ hp).2⟩)
    ((isPreconnected_connectedComponentIn.prod isPreconnected_Icc).subset_connectedComponentIn
      ⟨mem_connectedComponentIn hz, by simp⟩
      (prod_mono (connectedComponentIn_subset S z) subset_rfl))⟩
  refine (isPreconnected_connectedComponentIn.image Prod.fst
    continuous_fst.continuousOn).subset_connectedComponentIn ⟨_, mem_connectedComponentIn h0, rfl⟩
    (image_subset_iff.2 fun q hq => (connectedComponentIn_subset _ _ hq).1) (mem_image_of_mem _ hp)

variable {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ} {C C' : Set (ℂ × ℝ)}
  {hb : StrictMono fun i => (b i).arg} {hS : IsSmoothing (range b) S}
  {hS' : IsSmoothing (range b) S'}

/-- The component of a curtain at a port is the curtain over a part of the curve. -/
theorem component_curtain (x : Port (smoothing hb hS) (smoothing hb hS)) :
    component (curtain S) (edge hb hS hS x) =
      part hb hS (x.map id (Sum.elim id id)) ×ˢ Icc (0 : ℝ) 1 := by
  have hC := isCobordism_curtain hS
  have h := prod_mem_pieces_curtain (part_mem_pieces hb hS (x.map id (Sum.elim id id)))
  obtain ⟨p, hp, hp'⟩ : ∃ p ∈ edge hb hS hS x,
      p ∈ part hb hS (x.map id (Sum.elim id id)) ×ˢ Icc (0 : ℝ) 1 := by
    rcases x with i | K | K
    · exact ⟨(b i, 0), ⟨rfl, by simp⟩, mem_connectedComponentIn (mem_of_isSmoothing hS i).1,
        by simp⟩
    · obtain ⟨z, hz⟩ := nonempty_of_mem_pieces K.2.1
      exact ⟨(z, 1), ⟨hz, rfl⟩, hz, by simp⟩
    · obtain ⟨z, hz⟩ := nonempty_of_mem_pieces K.2.1
      exact ⟨(z, 0), ⟨hz, rfl⟩, hz, by simp⟩
  exact (eq_component (isConnected_edge hb hS hS x) (edge_subset hb hS hC x) h hp hp').symm

/-- Two ports are on one component of the identity exactly if they are on one part of the curve. -/
theorem id_rel_iff (x y : Port (smoothing hb hS) (smoothing hb hS)) :
    (Cobordism.id (smoothing hb hS)).rel.r x y ↔
      part hb hS (x.map id (Sum.elim id id)) = part hb hS (y.map id (Sum.elim id id)) := by
  rw [part_eq_part_iff]
  rcases x with i | K <;> rcases y with j | K'
  · rw [Cobordism.id_rel_inl_iff]
    simp [eq_comm]
  · refine iff_of_false (fun h => ?_) (by simp)
    rcases K' with K' | K' <;> exact Sum.inl_ne_inr h
  · refine iff_of_false (fun h => ?_) (by simp)
    rcases K with K | K <;> exact Sum.inr_ne_inl h
  · rw [Cobordism.id_rel_inr_iff]
    simp

/-- **The cobordism underlying a curtain** is the identity. -/
theorem isUnderlying_curtain :
    IsUnderlying hb hS hS (curtain S) (Cobordism.id (smoothing hb hS)) := by
  refine ⟨fun x y => ?_, fun x => ?_, fun g => ?_⟩
  · rw [component_curtain, component_curtain, id_rel_iff, prod_eq_prod_iff_of_nonempty
      ((nonempty_of_mem_pieces (part_mem_pieces hb hS _)).prod ⟨0, by simp⟩), and_iff_left rfl]
  · set K := part hb hS (x.map id (Sum.elim id id)) with hK
    set T : Finset (Fin k ⊕ (smoothing hb hS).Loop) :=
      Finset.univ.filter fun m => part hb hS m = K with hT
    have hTK : ⋃ m ∈ T, part hb hS m = K := Subset.antisymm
      (iUnion₂_subset fun m hm => (Finset.mem_filter.1 hm).2.subset)
      (subset_iUnion₂ (s := fun m (_ : m ∈ T) => part hb hS m) _ (by simp [hT, hK]))
    obtain ⟨⟨N, hN⟩, hχ⟩ := eulerCharacteristic_iUnion_part T fun i hi => by
      have h := (component_otherEnd (injective_of_strictMono_arg hb) hS i).trans
        (Finset.mem_filter.1 hi).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    rw [hTK] at hN hχ
    have : ContractibleSpace (Icc (0 : ℝ) 1) :=
      (convex_Icc 0 1).contractibleSpace ⟨0, by simp⟩
    have hw := Cobordism.weight_id (smoothing hb hS) x
    have hp : pointCount T = pointCount ((Cobordism.id (smoothing hb hS)).cls x) := by
      simp only [pointCount, hT, hK, Finset.mem_filter, Finset.mem_univ, true_and,
        Cobordism.mem_cls, id_rel_iff]
      exact congrArg Finset.card (Finset.filter_congr fun i _ => eq_comm)
    rw [component_curtain, eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.prod K (Icc 0 1)),
      hN.prod_of_contractibleSpace.2, hχ, hp]
    unfold Cobordism.weight partWeight at hw
    linarith
  · have h : closedPieces (curtain S) = ∅ := eq_empty_of_forall_notMem fun P hP => by
      obtain ⟨p, hp⟩ := nonempty_of_mem_pieces hP.1
      have hpS := subset_of_mem_pieces hP.1 hp
      have h1 := eq_of_mem_pieces hP.1 (prod_mem_pieces_curtain ⟨p.1, hpS.1, rfl⟩) hp
        ⟨mem_connectedComponentIn hpS.1, hpS.2⟩
      have h2 : (p.1, (0 : ℝ)) ∈ P := h1.symm.subset ⟨mem_connectedComponentIn hpS.1, by simp⟩
      exact lt_irrefl _ (hP.2 h2).2.1
    rw [h]
    simp [Cobordism.id]

/-- **Isotopic smooth surfaces** have the same underlying cobordism. -/
theorem IsUnderlying.of_boundaryIsotopic {X : Cobordism (smoothing hb hS) (smoothing hb hS')}
    (hX : IsUnderlying hb hS hS' C X) (hC : IsCobordism (range b) S' S C)
    (hC' : IsCobordism (range b) S' S C') (h : BoundaryIsotopic C C') :
    IsUnderlying hb hS hS' C' X := by
  obtain ⟨H, ε, hε, hH, hG, -, rfl⟩ := h
  obtain ⟨G, hGc, hHm, hGm, hG⟩ := hG 1 (right_mem_Icc.2 zero_le_one)
  have hCs := hC.2.2.2.1
  have hend : ∀ p ∈ solidCylinder, p.2 = 0 ∨ p.2 = 1 → H 1 p = p := fun p hp h =>
    (hG p hp).2.2.2 (h.imp (fun h => by rwa [h]) fun h => by linarith)
  have hend' : ∀ p ∈ solidCylinder, (H 1 p).2 = 0 ∨ (H 1 p).2 = 1 → H 1 p = p := fun p hp h => by
    have h1 := (hG _ (hHm hp)).1
    rw [hend _ (hHm hp) h, (hG p hp).1] at h1
    exact h1.symm
  have hwall : ∀ p ∈ solidCylinder, ‖(H 1 p).1‖ = 1 ↔ ‖p.1‖ = 1 := fun p hp => by
    constructor <;> intro h
    · have h1 := ((hG _ (hHm hp)).2.2.1 h).2
      rw [(hG p hp).1] at h1
      rwa [h1]
    · rwa [((hG p hp).2.2.1 h).1]
  have hmem : ∀ p ∈ solidCylinder, p ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 ↔
      ‖p.1‖ ≠ 1 ∧ ¬ (p.2 = 0 ∨ p.2 = 1) := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := mem_solidCylinder'.1 hp
    rw [mem_prod, mem_ball_zero_iff, mem_Ioo, not_or, h1.lt_iff_ne, h2.lt_iff_ne', h3.lt_iff_ne]
  have he := edge_subset hb hS (hS' := hS') hC
  refine hX.of_invOn hC hC' (f := H 1) (g := G) ?_ (hGc.continuousOn.mono hC'.2.2.2.1)
    (mapsTo_image _ _) ?_ ⟨fun p hp => (hG p (hCs hp)).1, fun q hq =>
      (hG q (hC'.2.2.2.1 hq)).2.1⟩ (fun x => ?_) fun p hp => ?_
  · exact hH.continuousOn.comp (f := fun p : ℂ × ℝ => ((1 : ℝ), p)) (by fun_prop)
      fun p hp => ⟨right_mem_Icc.2 zero_le_one, hCs hp⟩
  · rintro _ ⟨p, hp, rfl⟩
    rwa [(hG p (hCs hp)).1]
  · obtain ⟨p, hp, h⟩ : ∃ p ∈ edge hb hS hS' x, p.2 = 0 ∨ p.2 = 1 := by
      rcases x with i | K | K
      · exact ⟨(b i, 0), ⟨rfl, by simp⟩, Or.inl rfl⟩
      · obtain ⟨z, hz⟩ := nonempty_of_mem_pieces K.2.1
        exact ⟨(z, 1), ⟨hz, rfl⟩, Or.inr rfl⟩
      · obtain ⟨z, hz⟩ := nonempty_of_mem_pieces K.2.1
        exact ⟨(z, 0), ⟨hz, rfl⟩, Or.inl rfl⟩
    exact ⟨p, hp, (hend p (hCs (he x hp)) h).symm ▸ hp⟩
  · rw [hmem _ (hHm (hCs hp)), hmem p (hCs hp), ne_eq, hwall p (hCs hp)]
    refine and_congr_right fun _ => not_congr ⟨fun h => ?_, fun h => ?_⟩
    · rwa [← hend' p (hCs hp) h]
    · rwa [hend p (hCs hp) h]

end BarNatan.Underlying

end
