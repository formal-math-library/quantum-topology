/-
The pattern of a trace with a bad fill.
-/
import Canon.Bridge.Proofs.EquivariantSphere.TraceArcs
import Canon.Bridge.Proofs.EquivariantSphere.TraceNumbering

/-!
# Patterns of traces

A trace with a bad fill is made of arcs, so its numbered points on the edges,
paired by the arcs, make a pattern.  This pattern is connected since the trace is, and realised
by it, so it is bad.

## Main results

* `EquivariantSphere.Realises.isConnected`: a pattern realised by a connected trace of arcs is
  connected.
* `EquivariantSphere.exists_isBadPattern_of_hasBadFill`: the pattern.
-/

open Set

noncomputable section

namespace EquivariantSphere

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {T : Set (Finset V)} {τ : Set (V → ℝ)}

omit [LinearOrder V] in
/-- A point of a trace lies on a triangle. -/
theorem IsTrace.exists_triangle (hT : IsManifoldComplex T) (hτ : IsTrace T τ) {p : V → ℝ}
    (hp : p ∈ τ) : ∃ F : Finset V, F.card = 3 ∧ (∃ s ∈ T, F ⊆ s) ∧ p ∈ cell F := by
  obtain ⟨G, hG, ⟨s, hs, hGs⟩, hpG⟩ := hτ.subset_skeleton hp
  obtain ⟨F, hGF, hFs, hF⟩ := Finset.exists_subsuperset_card_eq hGs hG
    (show 3 ≤ s.card by rw [hT.card_eq s hs]; norm_num)
  exact ⟨F, hF, ⟨s, hs, hFs⟩, cell_mono hGF hpG⟩

variable {K : TetraComplex V} {P : K.Pattern} {u : Finset V × ℤ → ℝ}

/-- **A pattern realised by a connected trace of arcs is connected.** -/
theorem Realises.isConnected (hT : IsManifoldComplex T) (hτ : IsTrace T τ) (hc : IsConnected τ)
    (hfull : IsFull T P) (hu : IsPlacing P u) (hR : Realises T P u τ)
    (harc : ∀ F : Finset V, F.card = 3 → (∃ s ∈ T, F ⊆ s) → ∀ p ∈ τ ∩ cell F,
      IsArcPiece F (connectedComponentIn (τ ∩ cell F) p)) :
    P.IsConnected := by
  classical
  have htri : ∀ {F}, F ∈ K.triangles → F.card = 3 ∧ ∃ s ∈ T, F ⊆ s := fun {F} hF => by
    obtain ⟨s, hs, hFs, h3⟩ := K.mem_triangles.1 hF
    exact ⟨h3, s, hfull.subset s hs, hFs⟩
  have hmem : ∀ {F x}, P.IsIncidence F x → place u x ∈ τ ∩ cell F ∧ place u x ∈ rim F :=
    fun {F x} hi => by
      have hr := place_mem_rim hu hi.2.1 hi.2.2 (by rw [card_of_mem_triangles hi.1]; norm_num)
      exact ⟨⟨(hR.edge_points.ge (mem_image_of_mem _ hi.2.1)).1, hr.1⟩, hr⟩
  -- every point is on the arc at an incidence
  have hcover : ∀ {p}, p ∈ τ → ∃ F x, P.IsIncidence F x ∧
      p ∈ connectedComponentIn (τ ∩ cell F) (place u x) := fun {p} hp => by
    obtain ⟨F, hF, ⟨s, hs, hFs⟩, hpF⟩ := hτ.exists_triangle hT hp
    obtain ⟨y, hy, hyc, v, hv, hyv⟩ := hR.meets_rim F hF p ⟨hp, hpF⟩
    obtain ⟨x, hx, rfl⟩ := hR.edge_points.le ⟨(connectedComponentIn_subset _ _ hy).1, F.erase v,
      by rw [Finset.card_erase_of_mem hv, hF], ⟨s, hs, (Finset.erase_subset v F).trans hFs⟩,
      (mem_cell_erase_iff hyc).2 hyv⟩
    have hxF := subset_of_place_mem_cell hu hx hyc
    refine ⟨F, x, ⟨K.mem_triangles.2 ⟨s, hfull.complete x hx s hs (hxF.trans hFs), hFs, hF⟩, hx,
      hxF⟩, ?_⟩
    rw [← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn ⟨hp, hpF⟩
  refine ⟨?_, fun f hf x hx y hy => by_contra fun hfxy => ?_⟩
  · obtain ⟨p, hp⟩ := hc.nonempty
    obtain ⟨F, x, hi, -⟩ := hcover hp
    exact ⟨x, hi.2.1⟩
  -- an arc has no points of the pattern but its two ends
  have honly : ∀ {F w}, P.IsIncidence F w → ∀ v ∈ P.pts,
      place u v ∈ connectedComponentIn (τ ∩ cell F) (place u w) → f v = f w := by
    intro F w hi v hv hvm
    obtain ⟨hF, hFT⟩ := htri hi.1
    obtain ⟨γ, -, -, hγA, -, hγr⟩ := harc F hF hFT _ (hmem hi).1
    obtain ⟨t, ht, hte⟩ := hγA.ge hvm
    obtain ⟨s, hs, hse⟩ := hγA.ge (mem_connectedComponentIn (hmem hi).1)
    obtain ⟨s', hs', hse'⟩ := hγA.ge (hR.partner_mem F w hi)
    have hvF := subset_of_place_mem_cell hu hv (connectedComponentIn_subset _ _ hvm).2
    have het := (hγr t ht).1 (hte ▸ (hmem ⟨hi.1, hv, hvF⟩).2)
    have hes := (hγr s hs).1 (hse ▸ (hmem hi).2)
    have hes' := (hγr s' hs').1 (hse' ▸ (hmem hi.partner).2)
    have hss : s ≠ s' := fun h => hi.partner_ne
      (injOn_place hu hi.partner.2.1 hi.2.1 (hse'.symm.trans (h ▸ hse)))
    rcases (show t = s ∨ t = s' by
      rcases het with rfl | rfl <;> rcases hes with rfl | rfl <;> rcases hes' with rfl | rfl <;>
        simp_all) with rfl | rfl
    · exact congrArg f (injOn_place hu hv hi.2.1 (hte.symm.trans hse))
    · exact (congrArg f (injOn_place hu hv hi.partner.2.1 (hte.symm.trans hse'))).trans (hf F w hi)
  let arcsAt : ZMod 2 → Set (V → ℝ) := fun e =>
    ⋃ i ∈ {i ∈ P.incidences | f i.2 = e}, connectedComponentIn (τ ∩ cell i.1) (place u i.2)
  have hmemA : ∀ {e p}, p ∈ arcsAt e ↔ ∃ F z, P.IsIncidence F z ∧ f z = e ∧
      p ∈ connectedComponentIn (τ ∩ cell F) (place u z) := fun {e p} => by
    simp only [arcsAt, mem_iUnion, Finset.mem_filter, Pattern.mem_incidences, exists_prop,
      Prod.exists, and_assoc]
  have hclosed : ∀ e, IsClosed (arcsAt e) := fun e => isClosed_biUnion_finset fun i hi => by
    obtain ⟨hi, -⟩ := Finset.mem_filter.1 hi
    have hi := Pattern.mem_incidences.1 hi
    obtain ⟨γ, hγ, -, hγA, -⟩ := harc _ (htri hi.1).1 (htri hi.1).2 _ (hmem hi).1
    exact hγA ▸ (isCompact_Icc.image_of_continuousOn hγ).isClosed
  have hd : Disjoint (arcsAt (f x)) (arcsAt (f y)) := disjoint_left.2 fun p hp hp' => hfxy <| by
    obtain ⟨F, z, hi, hfz, hz⟩ := hmemA.1 hp
    obtain ⟨F', z', hi', hfz', hz'⟩ := hmemA.1 hp'
    rw [← hfz, ← hfz']
    -- the point is an end of both arcs, or they are the same
    rcases eq_or_ne F F' with rfl | hne
    · refine honly hi' z hi.2.1 ?_
      rw [connectedComponentIn_eq hz', ← connectedComponentIn_eq hz]
      exact mem_connectedComponentIn (hmem hi).1
    · obtain ⟨hF, s, hs, hFs⟩ := htri hi.1
      obtain ⟨v, hv, hv'⟩ := Finset.not_subset.1 fun h =>
        hne (Finset.eq_of_subset_of_card_le h (by rw [hF, (htri hi'.1).1]))
      have hpc := connectedComponentIn_subset _ _ hz
      obtain ⟨w, hw, rfl⟩ := hR.edge_points.le ⟨hpc.1, F.erase v,
        by rw [Finset.card_erase_of_mem hv, hF], ⟨s, hs, (Finset.erase_subset v F).trans hFs⟩,
        (mem_cell_erase_iff hpc.2).2 ((connectedComponentIn_subset _ _ hz').2.1 v hv')⟩
      exact (honly hi w hw hz).symm.trans (honly hi' w hw hz')
  have hin : ∀ v ∈ P.pts, place u v ∈ arcsAt (f v) := fun v hv => by
    obtain ⟨s, hs, hvs, -⟩ := K.mem_edges.1 (P.mem_edges v hv)
    obtain ⟨F, hvF, hFs, hF⟩ := Finset.exists_subsuperset_card_eq hvs
      (show v.1.card ≤ 3 by rw [P.card_fst hv]; norm_num)
      (show 3 ≤ s.card by rw [K.card_of_mem s hs]; norm_num)
    have hi : P.IsIncidence F v := ⟨K.mem_triangles.2 ⟨s, hs, hFs, hF⟩, hv, hvF⟩
    exact hmemA.2 ⟨F, v, hi, rfl, mem_connectedComponentIn (hmem hi).1⟩
  have hcov : τ ⊆ arcsAt (f x) ∪ arcsAt (f y) := fun p hp => by
    obtain ⟨F, z, hz, hpz⟩ := hcover hp
    have : f z = f x ∨ f z = f y := by
      revert hfxy
      generalize f x = α
      generalize f y = β
      generalize f z = γ
      decide +revert
    exact this.imp (fun h => hmemA.2 ⟨F, z, hz, h, hpz⟩) (fun h => hmemA.2 ⟨F, z, hz, h, hpz⟩)
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hc.isPreconnected) _ _ (hclosed _)
    (hclosed _) hcov (by rw [hd.inter_eq, inter_empty]) with h | h
  · exact disjoint_left.1 hd (h (hR.edge_points.ge (mem_image_of_mem _ hy)).1) (hin y hy)
  · exact disjoint_left.1 hd (hin x hx) (h (hR.edge_points.ge (mem_image_of_mem _ hx)).1)

/-- **The pattern of a trace** with a bad fill. -/
theorem exists_isBadPattern_of_hasBadFill (hT : IsManifoldComplex T) (hτ : IsTrace T τ)
    (hb : HasBadFill T τ) :
    ∃ (K : TetraComplex V) (P : K.Pattern) (u : Finset V × ℤ → ℝ), IsBadPattern T K P ∧
      IsPlacing P u ∧ Realises T P u τ ∧ P.weight = (τ ∩ skeleton T 2).ncard := by
  classical
  have hconn := hb.isConnected hT hτ
  obtain ⟨N, u, hN, hmono, hinj, himg⟩ := hτ.exists_numbering
  have hpos : ∀ {x}, x ∈ N → ∀ v, place u x v = 0 ↔ v ∉ x.1 := fun {x} hx v =>
    ⟨fun h hv => location_ne_zero (hN x hx).2.2 hv h, fun h => location_of_notMem _ h⟩
  have hcellx : ∀ {x}, x ∈ N → place u x ∈ cell x.1 := fun {x} hx =>
    location_mem_cell (hN x hx).1 (Ioo_subset_Icc_self (hN x hx).2.2)
  have hsubF : ∀ {x}, x ∈ N → ∀ {F : Finset V}, place u x ∈ cell F → x.1 ⊆ F :=
    fun {x} hx {F} h v hv => by_contra fun hF => (hpos hx v).1 (h.1 v hF) hv
  have hrim : ∀ {x}, x ∈ N → ∀ {F : Finset V}, F.card = 3 → x.1 ⊆ F →
      place u x ∈ τ ∩ cell F ∧ place u x ∈ rim F := fun {x} hx {F} hF hxF => by
    obtain ⟨v, hv, hvx⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show x.1.card < F.card by rw [(hN x hx).1, hF]; norm_num)
    have hc := cell_mono hxF (hcellx hx)
    exact ⟨⟨(himg.le (mem_image_of_mem _ hx)).1, hc⟩, hc, v, hv, (hpos hx v).2 hvx⟩
  have hend : ∀ {F : Finset V}, F.card = 3 → (∃ s ∈ T, F ⊆ s) → ∀ {w}, w ∈ τ → w ∈ rim F →
      ∃ x ∈ N, x.1 ⊆ F ∧ place u x = w := by
    rintro F hF ⟨s, hs, hFs⟩ w hw ⟨hwc, v, hv, hwv⟩
    obtain ⟨x, hx, rfl⟩ := himg.ge ⟨hw, F.erase v, (by rw [Finset.card_erase_of_mem hv, hF]),
      ⟨s, hs, (Finset.erase_subset v F).trans hFs⟩, (mem_cell_erase_iff hwc).2 hwv⟩
    exact ⟨x, hx, hsubF hx hwc, rfl⟩
  -- the complex of the tetrahedra at the points
  have hKfin : {s ∈ T | ∃ x ∈ N, x.1 ⊆ s}.Finite :=
    ((hτ.finite_tetrahedra hT).subset fun s ⟨hs, x, hx, hxs⟩ =>
      ⟨hs, place u x, (himg.le (mem_image_of_mem _ hx)).1, cell_mono hxs (hcellx hx)⟩)
  let K : TetraComplex V := ⟨hKfin.toFinset, fun s hs => hT.card_eq s (hKfin.mem_toFinset.1 hs).1⟩
  have hKm : ∀ {s}, s ∈ K.tets ↔ s ∈ T ∧ ∃ x ∈ N, x.1 ⊆ s := fun {s} => hKfin.mem_toFinset
  have htri : ∀ {F}, F ∈ K.triangles → F.card = 3 ∧ ∃ s ∈ T, F ⊆ s := fun {F} hF => by
    obtain ⟨s, hs, hFs, hc⟩ := K.mem_triangles.1 hF
    exact ⟨hc, s, (hKm.1 hs).1, hFs⟩
  -- partners
  have hother : ∀ F x, ∃ z, F ∈ K.triangles → x ∈ N → x.1 ⊆ F → z ∈ N ∧ z.1 ⊆ F ∧ z ≠ x ∧
      place u z ∈ connectedComponentIn (τ ∩ cell F) (place u x) ∧
      ∀ w ∈ N, place u w ∈ connectedComponentIn (τ ∩ cell F) (place u x) → w = x ∨ w = z := by
    intro F x
    by_cases h : F ∈ K.triangles ∧ x ∈ N ∧ x.1 ⊆ F
    swap
    · exact ⟨x, fun h₁ h₂ h₃ => absurd ⟨h₁, h₂, h₃⟩ h⟩
    obtain ⟨hFK, hx, hxF⟩ := h
    obtain ⟨hF, hFT⟩ := htri hFK
    obtain ⟨hxm, hxr⟩ := hrim hx hF hxF
    obtain ⟨γ, -, hγi, hγA, -, hγr⟩ := hτ.isArcPiece_component hT hb hF hFT hxm
    have hmem : ∀ w ∈ N, place u w ∈ connectedComponentIn (τ ∩ cell F) (place u x) →
        place u w = γ 0 ∨ place u w = γ 1 := fun w hw hwm => by
      obtain ⟨s, hs, hse⟩ := hγA.ge hwm
      have hwF := hsubF hw (connectedComponentIn_subset _ _ hwm).2
      rcases (hγr s hs).1 (hse ▸ (hrim hw hF hwF).2) with rfl | rfl
      exacts [Or.inl hse.symm, Or.inr hse.symm]
    have h01 : γ 0 ≠ γ 1 := fun h => zero_ne_one (α := ℝ)
      (hγi (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h)
    have hget : ∀ {s}, s ∈ Icc (0 : ℝ) 1 → γ s ∈ rim F →
        ∃ z ∈ N, z.1 ⊆ F ∧ place u z = γ s := fun {s} hs hr =>
      hend hF hFT (connectedComponentIn_subset _ _ (hγA.le (mem_image_of_mem γ hs))).1 hr
    obtain ⟨e₀, he₀, he₀F, h₀⟩ := hget (left_mem_Icc.2 zero_le_one)
      ((hγr 0 (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl))
    obtain ⟨e₁, he₁, he₁F, h₁⟩ := hget (right_mem_Icc.2 zero_le_one)
      ((hγr 1 (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl))
    have hall' : ∀ w ∈ N, place u w ∈ connectedComponentIn (τ ∩ cell F) (place u x) →
        w = e₀ ∨ w = e₁ := fun w hw hwm => (hmem w hw hwm).imp
      (fun h => hinj hw he₀ (h.trans h₀.symm)) (fun h => hinj hw he₁ (h.trans h₁.symm))
    have hm₀ : place u e₀ ∈ connectedComponentIn (τ ∩ cell F) (place u x) :=
      h₀ ▸ hγA.le (mem_image_of_mem γ (left_mem_Icc.2 zero_le_one))
    have hm₁ : place u e₁ ∈ connectedComponentIn (τ ∩ cell F) (place u x) :=
      h₁ ▸ hγA.le (mem_image_of_mem γ (right_mem_Icc.2 zero_le_one))
    have hne : e₀ ≠ e₁ := fun h => h01 (h₀.symm.trans ((congrArg (place u) h).trans h₁))
    rcases hall' x hx (mem_connectedComponentIn hxm) with rfl | rfl
    · exact ⟨e₁, fun _ _ _ => ⟨he₁, he₁F, hne.symm, hm₁, hall'⟩⟩
    · exact ⟨e₀, fun _ _ _ => ⟨he₀, he₀F, hne, hm₀, fun w hw hwm => (hall' w hw hwm).symm⟩⟩
  choose partner hpartner using hother
  have hcompeq : ∀ {F x}, F ∈ K.triangles → x ∈ N → x.1 ⊆ F →
      connectedComponentIn (τ ∩ cell F) (place u (partner F x)) =
        connectedComponentIn (τ ∩ cell F) (place u x) := fun {F x} hF hx hxF =>
    (connectedComponentIn_eq (hpartner F x hF hx hxF).2.2.2.1).symm
  let P : K.Pattern :=
    { pts := N
      partner := partner
      mem_edges := fun x hx => by
        obtain ⟨h2, ⟨s, hs, hxs⟩, -⟩ := hN x hx
        exact K.mem_edges.2 ⟨s, hKm.2 ⟨hs, x, hx, hxs⟩, hxs, h2⟩
      partner_mem := fun F hF x hx hxF => (hpartner F x hF hx hxF).1
      partner_subset := fun F hF x hx hxF => (hpartner F x hF hx hxF).2.1
      partner_partner := fun F hF x hx hxF => by
        obtain ⟨hz, hzF, hzne, -, honly⟩ := hpartner F x hF hx hxF
        obtain ⟨hw, -, hwne, hwm, -⟩ := hpartner F _ hF hz hzF
        exact (honly _ hw (hcompeq hF hx hxF ▸ hwm)).resolve_right hwne
      partner_ne := fun F hF x hx hxF => (hpartner F x hF hx hxF).2.2.1
      noncrossing := fun F hFK x hx hxF z hz hzF hzx hzx' => by
        obtain ⟨hF, hFT⟩ := htri hFK
        obtain ⟨hx', hx'F, hxne, hxm, hxonly⟩ := hpartner F x hFK hx hxF
        obtain ⟨hz', hz'F, hzne, hzm, -⟩ := hpartner F z hFK hz hzF
        have hxx := hrim hx hF hxF
        have hzz := hrim hz hF hzF
        refine sum_before_eq_zero hF (fun y hy => ⟨(hN y hy).1, (hN y hy).2.2⟩) hmono hinj
          (hτ.isArcPiece_component hT hb hF hFT hxx.1)
          (hτ.isArcPiece_component hT hb hF hFT hzz.1)
          (disjoint_left.2 fun w hwx hwz => ?_) hx hx' hz hz'
          ⟨mem_connectedComponentIn hxx.1, hxx.2⟩ ⟨hxm, (hrim hx' hF hx'F).2⟩
          ⟨mem_connectedComponentIn hzz.1, hzz.2⟩ ⟨hzm, (hrim hz' hF hz'F).2⟩ hxne.symm hzne.symm
        have he := (connectedComponentIn_eq hwx).trans (connectedComponentIn_eq hwz).symm
        rcases hxonly z hz (he ▸ mem_connectedComponentIn hzz.1) with h | h
        exacts [hzx h, hzx' h] }
  have hplc : IsPlacing P u :=
    ⟨fun x hx => (hN x hx).2.2.1, fun x hx => (hN x hx).2.2.2, hmono⟩
  have hfull : IsFull T P :=
    ⟨fun s hs => (hKm.1 hs).1, fun x hx s hs hxs => hKm.2 ⟨hs, x, hx, hxs⟩⟩
  have hreal : Realises T P u τ := by
    refine ⟨himg.symm, fun F x hi => (hpartner F x hi.1 hi.2.1 hi.2.2).2.2.2.1, fun F hF p hp => ?_⟩
    by_cases hpr : p ∈ rim F
    · exact ⟨p, mem_connectedComponentIn hp, hpr⟩
    obtain ⟨G, hG, ⟨s, hs, hGs⟩, hpG⟩ := hτ.subset_skeleton hp.1
    obtain ⟨γ, -, -, hγA, -, hγr⟩ := hτ.isArcPiece_component hT hb hF
      ⟨s, hs, (carrier_eq_of_notMem_rim hp.2 hpr ▸ carrier_subset hpG).trans hGs⟩ hp
    exact ⟨γ 0, hγA.le (mem_image_of_mem γ (left_mem_Icc.2 zero_le_one)),
      (hγr 0 (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl)⟩
  refine ⟨K, P, u, ⟨hfull, hreal.isConnected hT hτ hconn hfull hplc fun F hF hFT p hp =>
    hτ.isArcPiece_component hT hb hF hFT hp, u, τ, hplc, hτ, hreal, hb⟩, hplc, hreal, ?_⟩
  rw [← himg, hinj.ncard_image, ncard_coe_finset]
  rfl

end EquivariantSphere

end
