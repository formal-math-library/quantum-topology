/-
Compression of radial spheres to fills of parts of their traces.
-/
import Canon.Bridge.Proofs.EquivariantSphere.CapSurgery
import Canon.Bridge.Proofs.EquivariantSphere.Star
import Canon.Lemmas.Manifold3.EquivariantSphere.Reparametrise

/-!
# Compression

A bad sphere which is radial near the rims of the tetrahedra over a trace has, after surgeries
along caps, an open and closed part of the trace with a bad fill, for any markers and depths.
Hence if one fill of a trace is bad all are.

## Main results

* `EquivariantSphere.exists_isBadSphere_fill_of_isRadialNear`: compression.
* `EquivariantSphere.isBadSphere_fill`: badness of a trace does not depend on the data.
-/

open Set Metric Topology

noncomputable section

namespace EquivariantSphere

variable {V : Type*} {T : Set (Finset V)} {τ S : Set (V → ℝ)} {q : Finset V → V → ℝ}
  {r : Finset V → Set (V → ℝ) → ℝ} {ρ : Finset V → ℝ} {Q : Set (Finset V × Set (V → ℝ))}
  {s : Finset V} {x : V → ℝ}

/-- The tetrahedra with the curves of the trace on their rims. -/
def curvePairs (T : Set (Finset V)) (τ : Set (V → ℝ)) : Set (Finset V × Set (V → ℝ)) :=
  {a | a.1 ∈ T ∧ ∃ x ∈ τ ∩ rim a.1, curveAt τ a.1 x = a.2}

/-- A bad sphere is connected. -/
theorem IsBadSphere.isPreconnected (hS : IsBadSphere T S) : IsPreconnected S := by
  obtain ⟨c, hc, rfl, -⟩ := hS
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPreconnected_iff_preconnectedSpace.1
      (isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) 0 1)
  exact (isPreconnected_range (hc.continuous.comp (by fun_prop))).image _
    continuous_subtype_val.continuousOn

/-- A bad sphere lies in the polyhedron. -/
theorem IsBadSphere.subset_polyhedron (hS : IsBadSphere T S) : S ⊆ polyhedron T := by
  obtain ⟨c, -, rfl, -⟩ := hS
  rintro _ ⟨p, -, rfl⟩
  exact p.2

/-- A bad sphere is compact. -/
theorem IsBadSphere.isCompact (hS : IsBadSphere T S) : IsCompact S := by
  obtain ⟨c, hc, rfl, -⟩ := hS
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  exact (isCompact_range (hc.continuous.comp (by fun_prop))).image continuous_subtype_val

/-- A bad sphere meets the triangles. -/
theorem IsBadSphere.nonempty_inter_skeleton (hT : IsManifoldComplex T) (hS : IsBadSphere T S) :
    (S ∩ skeleton T 3).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  obtain ⟨c, hc, hcS, hb⟩ := id hS
  have hpre := hS.isPreconnected
  have hsub := hS.subset_polyhedron
  obtain ⟨v₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hv₀ : (c (v₀, 0) : V → ℝ) ∈ S := hcS.subset ⟨_, ⟨v₀, rfl⟩, rfl⟩
  obtain ⟨s, hs, hp⟩ := mem_iUnion₂.1 (c (v₀, 0)).2
  have hnr : ∀ p ∈ S, ∀ s' ∈ T, p ∈ cell s' → p ∉ rim s' := fun p hpS s' hs' _ hr =>
    hne.subset ⟨hpS, rim_subset_skeleton hT hs' hr⟩
  have hin : S ⊆ {p | ∀ v ∈ s, 0 < p v} := by
    refine (isPreconnected_iff_subset_of_disjoint.1 hpre {p | ∀ v ∈ s, 0 < p v} (cell s)ᶜ
      ?_ (isClosed_cell s).isOpen_compl (fun p hpS => ?_) ?_).resolve_right fun h => h hv₀ hp
    · simp only [ofPred_forall]
      exact isOpen_biInter_finset fun v _ => isOpen_lt continuous_const (continuous_apply v)
    · exact (em (p ∈ cell s)).imp (fun h v hv => pos_of_notMem_rim h (hnr p hpS s hs h) hv) id
    · refine eq_empty_of_forall_notMem fun p ⟨hpS, hpu, hpn⟩ => ?_
      obtain ⟨s', hs', hps'⟩ := mem_iUnion₂.1 (hsub hpS)
      obtain rfl : s = s' := Finset.eq_of_subset_of_card_le (fun v hv => by
        by_contra h
        exact (hpu v hv).ne' (hps'.1 v h)) (by rw [hT.card_eq s hs, hT.card_eq s' hs'])
      exact hpn hps'
  have hne' := nonempty_of_mem_cell hp
  have hint : centre s ∈ interiorPart T := by
    refine ⟨cell_subset_polyhedron hs (centre_mem_cell hne'), fun F hF _ hcF => ?_⟩
    obtain ⟨v, hv, hvF⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show F.card < s.card by rw [hF, hT.card_eq s hs]; norm_num)
    have := hcF.1 v hvF
    rw [centre_of_mem hv] at this
    exact absurd this (inv_ne_zero (by exact_mod_cast (Finset.card_pos.2 hne').ne'))
  exact hb (boundsBall_of_subset_star hT hne' ⟨s, hs, subset_rfl⟩ hint hc fun u =>
    hin (hcS.subset ⟨_, ⟨u, rfl⟩, rfl⟩))

/-- A fill is radial near the rims over its trace. -/
theorem IsTrace.isRadialNear_fill (hT : IsManifoldComplex T) (hτ : IsTrace T τ)
    (hd : IsFillData T τ q r) : IsRadialNear T (fill T τ q r) τ := by
  classical
  refine ⟨Subset.antisymm ?_ fun z hz => ⟨hτ.subset_fill hT hd hz, hτ.subset_skeleton hz⟩,
    fun s hs => ?_⟩
  · rintro p ⟨hp, hk⟩
    obtain ⟨s, hs, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨t, ht, z, hz, rfl, hc⟩ := exists_radial_of_mem_piece hd hs hx hp
    obtain ⟨h0, h1⟩ := hd.depth_mem s hs x hx
    rcases ht.2.lt_or_eq with h | rfl
    · exact absurd hk (radial_notMem_skeleton hT hs hz (h0.le.trans ht.1) h)
    · rw [radial_one]
      exact (curveAt_subset _ _ _ (hc.resolve_right fun h => h1.ne h.1.symm)).1
  let A := insert (0 : ℝ) ((hτ.finite_curves hT hs).toFinset.image (r s))
  have hmax : ∀ y ∈ τ ∩ rim s, r s (curveAt τ s y) ≤ A.max' (Finset.insert_nonempty _ _) :=
    fun y hy => Finset.le_max' A _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      ((hτ.finite_curves hT hs).mem_toFinset.2 ⟨y, hy, rfl⟩)))
  refine ⟨A.max' (Finset.insert_nonempty _ _), ⟨Finset.le_max' A _ (Finset.mem_insert_self _ _),
    (Finset.max'_lt_iff _ _).2 ?_⟩, fun t ht x hx => ?_⟩
  · simp only [A, Finset.forall_mem_insert, Finset.forall_mem_image, Set.Finite.mem_toFinset]
    refine ⟨zero_lt_one, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (hd.depth_mem s hs y hy).2
  have ht0 : t ∈ Ioc (0 : ℝ) 1 :=
    ⟨(Finset.le_max' A _ (Finset.mem_insert_self _ _)).trans_lt ht.1, ht.2⟩
  constructor
  · intro hp
    obtain ⟨s', hs', hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨y, hy, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨t', ht', z, hz, he, hc⟩ := exists_radial_of_mem_piece hd hs' hy hp
    obtain ⟨h0, h1⟩ := hd.depth_mem s' hs' y hy
    rcases radial_eq_radial (hT.card_eq s' hs') (hT.card_eq s hs) hz hx
      ⟨h0.trans_le ht'.1, ht'.2⟩ ht0 he with ⟨rfl, -, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact (curveAt_subset _ _ _ (hc.resolve_right fun h => h1.ne h.1.symm)).1
    · exact (curveAt_subset _ _ _
        (hc.resolve_right fun h => ((hmax y hy).trans_lt ht.1).ne h.1.symm)).1
  · intro h
    exact mem_fill_of_mem_piece hs ⟨h, hx⟩ ((radial_mem_piece_iff hT hd hs ⟨h, hx⟩ ht0 hx).2
      (Or.inl ⟨mem_curveAt ⟨h, hx⟩, ((hmax x ⟨h, hx⟩).trans_lt ht.1).le⟩))

namespace IsPartlyFilled

/-- A sphere with all curves filled is the fill. -/
theorem eq_fill (hP : IsPartlyFilled T τ q r ρ Q S) (hT : IsManifoldComplex T)
    (hτ : IsTrace T τ) (hd : IsFillData T τ q r) (hQ : curvePairs T τ ⊆ Q) :
    fill T τ q r = S := by
  have hsub : fill T τ q r ⊆ S := fun p hp => by
    obtain ⟨s, hs, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 hp
    exact hP.piece_subset hd hs hx (hQ ⟨hs, x, hx, rfl⟩) hp
  refine hsub.antisymm ?_
  set K := ⋃ s ∈ {s ∈ T | (cell s ∩ S).Nonempty}, cell s ∩ {p | radius s p ≤ ρ s}
  have hK : IsClosed K :=
    (finite_cells_of_isCompact hT hP.bad.isCompact hP.bad.subset_polyhedron).isClosed_biUnion
      fun s _ => (isClosed_cell s).inter (isClosed_le (continuous_radius s) continuous_const)
  have hcov : S ⊆ fill T τ q r ∪ K := fun p hp => by
    obtain ⟨s, hs, hps⟩ := mem_iUnion₂.1 (hP.bad.subset_polyhedron hp)
    by_cases hr : radius s p ≤ ρ s
    · exact Or.inr (mem_iUnion₂.2 ⟨s, ⟨hs, p, hps, hp⟩, hps, hr⟩)
    left
    have hr0 : ρ s < radius s p := not_le.1 hr
    have hz := rimPoint_mem_rim hps ((hP.rho_mem s hs).1.trans_lt hr0).ne'
    rcases (hP.mem_iff s hs _ ⟨hr0, radius_le_one hps⟩ _ hz).1
      (by rwa [radial_rimPoint hps]) with ⟨h, hn⟩ | ⟨y, hy, -, hy'⟩
    · exact absurd (hQ ⟨hs, _, ⟨h, hz⟩, rfl⟩) hn
    · rw [radial_rimPoint hps] at hy'
      exact mem_fill_of_mem_piece hs hy hy'
  have hdisj : ∀ p ∈ fill T τ q r, p ∉ K := fun p hp hpK => by
    obtain ⟨s, hs, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨s', hs', hps', hr'⟩ := mem_iUnion₂.1 hpK
    obtain ⟨t, ht, z, hz, rfl, -⟩ := exists_radial_of_mem_piece hd hs hx hp
    have ht0 : 0 ≤ t := (hd.depth_mem s hs x hx).1.le.trans ht.1
    have hnr : radial s t z ∉ rim s' := fun h => by
      rw [mem_ofPred_eq, radius_eq_one_of_mem_rim h] at hr'
      exact hr'.not_gt (hP.rho_mem s' hs'.1).2
    obtain rfl : s' = s := eq_of_mem_cell_of_notMem_rim hT hs'.1 hs hps' hnr
      (radial_mem_cell hz.1 ht0 ht.2)
    rw [mem_ofPred_eq, radius_radial (nonempty_of_mem_cell hz.1) ht0,
      radius_eq_one_of_mem_rim hz, mul_one] at hr'
    exact (hr'.trans_lt (hP.rho_lt _ hs x hx)).not_ge ht.1
  obtain ⟨p, hp⟩ := hP.bad.nonempty_inter_skeleton hT
  rw [hP.skeleton_eq] at hp
  exact (isPreconnected_iff_subset_of_disjoint_closed.1 hP.bad.isPreconnected _ K
    (hτ.isCompact_fill hT hd).isClosed hK hcov
    (eq_empty_of_forall_notMem fun z hz => hdisj z hz.2.1 hz.2.2)).resolve_right fun h =>
      hdisj p (hτ.subset_fill hT hd hp) (h (hP.skeleton_eq.superset hp).1)

/-- Surgeries along caps leave a smaller trace or fill all curves. -/
theorem exists_part_or_fill (hP : IsPartlyFilled T τ q r ρ Q S) (hT : IsManifoldComplex T)
    (hτ : IsTrace T τ) (hd : IsFillData T τ q r) :
    (∃ σ ⊆ τ, σ ≠ τ ∧ IsClosed σ ∧ IsClosed (τ \ σ) ∧
      ∃ S', IsBadSphere T S' ∧ IsRadialNear T S' σ) ∨ IsBadSphere T (fill T τ q r) := by
  have hfin : (curvePairs T τ).Finite := hτ.finite_pairs hT
  induction hn : (curvePairs T τ \ Q).ncard using Nat.strong_induction_on generalizing Q S with
  | _ n ih =>
    rcases (curvePairs T τ \ Q).eq_empty_or_nonempty with he | hne
    · right
      rw [hP.eq_fill hT hτ hd (sdiff_eq_empty.1 he)]
      exact hP.bad
    obtain ⟨⟨s, c⟩, ⟨⟨hs, x, hx, hc⟩, hcQ⟩, hmax⟩ :=
      (hfin.subset sdiff_subset).exists_maximalFor (fun a => r a.1 a.2) _ hne
    obtain rfl : curveAt τ s x = c := hc
    rcases hP.exists_step hT hτ hd hs hx hcQ (fun y hy hyx => by_contra fun hyQ =>
        (hd.depth_lt s hs y hy x hx hyx).not_ge
          (hmax (show (s, curveAt τ s y) ∈ curvePairs T τ \ Q from ⟨⟨hs, y, hy, rfl⟩, hyQ⟩) (hd.depth_lt s hs y hy x hx hyx).le)) with h | ⟨S', hS'⟩
    · exact Or.inl h
    refine ih _ ?_ hS' rfl
    rw [← hn]
    refine ncard_lt_ncard ⟨sdiff_subset_sdiff_right (subset_insert _ _), fun h => ?_⟩
      (hfin.subset sdiff_subset)
    exact (h ⟨⟨hs, x, hx, rfl⟩, hcQ⟩).2 (mem_insert _ _)

end IsPartlyFilled

/-- **Compression**: a bad sphere radial near the rims over a trace gives an open and closed part
of the trace with a bad fill. -/
theorem exists_isBadSphere_fill_of_isRadialNear (hT : IsManifoldComplex T) (hS : IsBadSphere T S)
    (hrad : IsRadialNear T S τ) (hτ : IsTrace T τ) (hd : IsFillData T τ q r) :
    ∃ σ ⊆ τ, σ.Nonempty ∧ IsClosed σ ∧ IsClosed (τ \ σ) ∧ IsBadSphere T (fill T σ q r) := by
  classical
  induction hn : (curvePairs T τ).ncard using Nat.strong_induction_on generalizing τ S r with
  | _ n ih =>
    obtain ⟨hskel, hρ⟩ := hrad
    choose ρ' hρ' hiff using hρ
    let ρ : Finset V → ℝ := fun s => if h : s ∈ T then ρ' s h else 0
    obtain ⟨z, hzS, hzk⟩ := hS.nonempty_inter_skeleton hT
    have hz : z ∈ τ := hskel.subset ⟨hzS, hzk⟩
    obtain ⟨s₀, hs₀, hzs₀⟩ := exists_mem_rim_of_mem_skeleton hT hzk
    have hfin : (curvePairs T τ).Finite := hτ.finite_pairs hT
    have hne : (curvePairs T τ).Nonempty := ⟨(s₀, curveAt τ s₀ z), hs₀, z, ⟨hz, hzs₀⟩, rfl⟩
    obtain ⟨⟨s₁, c₁⟩, ⟨hs₁, x₁, hx₁, hc₁⟩, hmin⟩ :=
      hfin.exists_minimalFor (fun a => r a.1 a.2) _ hne
    obtain rfl : curveAt τ s₁ x₁ = c₁ := hc₁
    obtain ⟨⟨s₂, c₂⟩, ⟨hs₂, -⟩, hmax⟩ := hfin.exists_maximalFor (fun a => ρ a.1) _ hne
    have hρmem : ∀ s ∈ T, ρ s ∈ Ico (0 : ℝ) 1 := fun s hs => by
      simpa [ρ, hs] using hρ' s hs
    obtain ⟨k, hk, hbend⟩ :=
      exists_bend_gt (hd.depth_mem s₁ hs₁ x₁ hx₁).1 (hρmem s₂ hs₂).2
    have hdk := hd.bend hk
    have hP : IsPartlyFilled T τ q (fun s c => bend k (r s c)) ρ ∅ S :=
      { bad := hS
        skeleton_eq := hskel
        rho_mem := hρmem
        rho_lt := fun s hs x hx => by
          have hp : (s, curveAt τ s x) ∈ curvePairs T τ := ⟨hs, x, hx, rfl⟩
          exact ((le_total _ _).elim (fun h => hmax hp h) id).trans_lt
            (hbend _ ((le_total _ _).elim (fun h => hmin hp h) id) (hd.depth_mem s hs x hx).2.le)
        mem_iff := fun s hs t ht x hx => by
          simp only [ρ, dif_pos hs] at ht
          simp [hiff s hs t ht x hx] }
    obtain ⟨H, -, hH⟩ := exists_homeomorph_bend hT hk
    -- pulling back from the pushed depths
    have back : ∀ σ ⊆ τ, IsClosed σ → IsClosed (τ \ σ) →
        IsBadSphere T (fill T σ q fun s c => bend k (r s c)) →
          IsBadSphere T (fill T σ q r) := by
      intro σ hsub hσ hσ' hb
      have h := isBadSphere_image H.symm hb
      rw [← hH σ q r (IsTrace.isFillData_part hd hsub hσ hσ'),
        preimage_image_eq _ Subtype.val_injective, ← Homeomorph.preimage_symm, Homeomorph.symm_symm,
        H.preimage_image, Subtype.image_preimage_coe] at h
      rwa [inter_eq_self_of_subset_right] at h
      intro p hp
      obtain ⟨s, hs, hp⟩ := mem_iUnion₂.1 hp
      obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 hp
      obtain ⟨t, ht, w, hw, rfl, -⟩ :=
        exists_radial_of_mem_piece (IsTrace.isFillData_part hd hsub hσ hσ') hs hx hp
      exact cell_subset_polyhedron hs (radial_mem_cell hw.1
        (((IsTrace.isFillData_part hd hsub hσ hσ').depth_mem s hs x hx).1.le.trans ht.1) ht.2)
    rcases hP.exists_part_or_fill hT hτ hdk with ⟨σ, hsub, hne', hσ, hσ', S', hS', hrad'⟩ | h
    · have hlt : (curvePairs T σ).ncard < n := by
        rw [← hn]
        refine ncard_lt_ncard ⟨?_, fun h => ?_⟩ hfin
        · rintro ⟨s, c⟩ ⟨hs, x, hx, hc⟩
          exact ⟨hs, x, ⟨hsub hx.1, hx.2⟩, ((curveAt_part hsub hσ hσ' hx).2.symm.trans hc :)⟩
        · obtain ⟨w, hw, hwσ⟩ := not_subset.1 fun h' => hne' (hsub.antisymm h')
          obtain ⟨s, hs, hws⟩ := exists_mem_rim_of_mem_skeleton hT (hτ.subset_skeleton hw)
          obtain ⟨-, x, hx, hc⟩ := h (show (s, curveAt τ s w) ∈ curvePairs T τ from
            ⟨hs, w, ⟨hw, hws⟩, rfl⟩)
          have hc' : curveAt σ s x = curveAt τ s w := hc
          exact hwσ (curveAt_subset σ s x (hc' ▸ mem_curveAt ⟨hw, hws⟩)).1
      obtain ⟨σ', hsub', hne'', hc, hc', hb⟩ := ih _ hlt hS' hrad' (hτ.isTrace_part hsub hσ hσ')
        (IsTrace.isFillData_part hdk hsub hσ hσ') rfl
      have hclosed : IsClosed (τ \ σ') := by
        have : τ \ σ' = (τ \ σ) ∪ (σ \ σ') := (sdiff_union_sdiff_cancel hsub hsub').symm
        rw [this]
        exact hσ'.union hc'
      exact ⟨σ', hsub'.trans hsub, hne'', hc, hclosed,
        back σ' (hsub'.trans hsub) hc hclosed hb⟩
    · exact ⟨τ, subset_rfl, ⟨z, hz⟩, hτ.isCompact.isClosed, by simp,
        back τ subset_rfl hτ.isCompact.isClosed (by simp) h⟩

/-- **Badness of a trace does not depend on markers and depths**: if one of its fills is a bad
sphere, all are. -/
theorem isBadSphere_fill (hT : IsManifoldComplex T) (hτ : IsTrace T τ) (hb : HasBadFill T τ)
    (hd : IsFillData T τ q r) : IsBadSphere T (fill T τ q r) := by
  obtain ⟨q₀, r₀, hd₀, hS⟩ := hb
  obtain ⟨σ, hsub, hne, hσ, hσ', hbad⟩ :=
    exists_isBadSphere_fill_of_isRadialNear hT hS (hτ.isRadialNear_fill hT hd₀) hτ hd
  rwa [hτ.eq_of_isPreconnected_fill hT hd₀ hS.isPreconnected hsub hσ hσ' hne] at hbad

end EquivariantSphere
