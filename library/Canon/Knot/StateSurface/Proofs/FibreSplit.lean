/-
The marked corners of a drawing in the split of the sphere.
-/
import Canon.Knot.StateSurface.Proofs.FibreRegions
import Canon.Knot.StateSurface.Proofs.FibreUnder
import Canon.Knot.StateSurface.Proofs.FibreWhite
import Canon.Lemmas.Knot.SphereBridge

/-!
# The marked corners in the split of the sphere

In the sphere the marked corners of a drawing are white points of the planar split.  The corners
of one face of the diagram lie in one white component and every white component, that of the
point at infinity too, has a corner; the piece below a corner is the lower region under it, so
two corners have the same piece below exactly when they are of one face of the all-`A` state.

## Main results

* `SkeinStructure.StateSurface.Drawing.exists_splitCorners`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold
open Metric (sphere)

namespace SkeinStructure.StateSurface

variable {n : ℕ} {D : Diagram.PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- A white point of the split is one of the plane or is joined to one by white points. -/
theorem exists_stereoInv_mem_white_component (hF : D.IsAllAStateSurface L F)
    {y : ↥(Knot.stereoInv '' F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ}
    (hy : y ∈ (planarSplit hF).white) :
    ∃ r : EuclideanSpace ℝ (Fin 3), r 2 = 0 ∧ ∃ hr : Knot.stereoInv r ∈ (Knot.stereoInv '' F)ᶜ,
      y ∈ connectedComponentIn (planarSplit hF).white ⟨Knot.stereoInv r, hr⟩ := by
  have hmem : ∀ (r : EuclideanSpace ℝ (Fin 3)),
      (Knot.stereoInv r : EuclideanSpace ℝ (Fin 4)) 2 = 0 → r 2 = 0 := fun r h => by
    rw [stereoInv_apply_two, div_eq_zero_iff] at h
    rcases h with h | h
    · linarith
    · nlinarith [sq_nonneg ‖r‖]
  by_cases hp : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.spherePole
  swap
  · obtain ⟨r, hr⟩ : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range Knot.stereoInv := by
      rw [Knot.range_stereoInv_eq_compl_pole]
      exact hp
    refine ⟨r, hmem r ?_, hr ▸ y.2, ?_⟩
    · rw [hr]
      exact (mem_white_planarSplit_iff hF).1 hy
    · rw [show (⟨Knot.stereoInv r, hr ▸ y.2⟩ : ↥(Knot.stereoInv '' F)ᶜ) = y from Subtype.ext hr]
      exact mem_connectedComponentIn hy
  -- a short arc from infinity along the first axis
  let c : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun θ =>
    ⟨!₂[Real.sin θ, 0, 0, Real.cos θ], by
      rw [mem_sphere_zero_iff_norm]
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]⟩
  have hc : Continuous c := by fun_prop
  have hc0 : c 0 = Knot.spherePole := Subtype.ext (by
    ext i
    fin_cases i <;> simp [c, Knot.spherePole])
  have hev : ∀ᶠ θ in 𝓝 (0 : ℝ), c θ ∈ (Knot.stereoInv '' F)ᶜ :=
    hc.continuousAt.preimage_mem_nhds ((isClosed_image_stereoInv hF).isOpen_compl.mem_nhds
      (by rw [hc0, ← hp]; exact y.2))
  obtain ⟨ε, hε, hεF⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨θ, hθ0, hθ⟩ := exists_between (lt_min hε Real.pi_pos)
  have hne : c θ ≠ Knot.spherePole := fun h => by
    have := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (z : EuclideanSpace ℝ (Fin 4)) 0) h
    simp [c, Knot.spherePole] at this
    exact (Real.sin_pos_of_pos_of_lt_pi hθ0 (hθ.trans_le (min_le_right _ _))).ne' this
  obtain ⟨r, hr⟩ : c θ ∈ range Knot.stereoInv := by
    rw [Knot.range_stereoInv_eq_compl_pole]
    exact hne
  have hin : ∀ t ∈ Icc 0 θ, c t ∈ (Knot.stereoInv '' F)ᶜ := fun t ht => hεF (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 (hθ.trans_le (min_le_left _ _)))
  refine ⟨r, hmem r (by rw [hr]; simp [c]), hr ▸ hin θ ⟨hθ0.le, le_rfl⟩, ?_⟩
  let cY : Icc 0 θ → ↥(Knot.stereoInv '' F)ᶜ := fun t => ⟨c t, hin t t.2⟩
  have : PreconnectedSpace (Icc 0 θ) := Subtype.preconnectedSpace isPreconnected_Icc
  have hsub : range cY ⊆ (planarSplit hF).white := by
    rintro _ ⟨t, rfl⟩
    exact (mem_white_planarSplit_iff hF).2 (by simp [cY, c])
  refine (isPreconnected_range (show Continuous cY by fun_prop)).subset_connectedComponentIn
    ⟨⟨θ, hθ0.le, le_rfl⟩, Subtype.ext hr.symm⟩ hsub ⟨⟨0, le_rfl, hθ0.le⟩, Subtype.ext ?_⟩
  rw [hp, ← hc0]

namespace Drawing

variable {P : Diagram.PD} {o : P.Orientation} {V : (P.toLinkDiagram o).Visits L.toPeriodOne}

/-- **The marked corners in the split.** They are white; the corners of a face of the diagram are
in one white component and these components are all; two corners have one piece below exactly
when they are of one face of the all-`A` state; faces, regions under corners and the two sides of
the plane go to the components, pieces and sides of the split. -/
theorem exists_splitCorners (hc : P.IsConnected) (hn : P.numCrossings ≠ 0)
    (hF : D.IsAllAStateSurface L F) (d : Drawing L F V) :
    ∃ (pt : Fin (P.toLinkDiagram o).numCrossings × Fin 4 →
        ↥(Knot.stereoInv '' F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ)
      (hpt : ∀ x, pt x ∈ (planarSplit hF).white),
      (∀ x y, (P.toLinkDiagram o).leftFace Finset.univ x =
          (P.toLinkDiagram o).leftFace Finset.univ y →
        pt y ∈ connectedComponentIn (planarSplit hF).white (pt x)) ∧
      (∀ p ∈ (planarSplit hF).white, ∃ x,
        p ∈ connectedComponentIn (planarSplit hF).white (pt x)) ∧
      (∀ x y, PlanarSplit.below (hpt x) = PlanarSplit.below (hpt y) →
        (P.toLinkDiagram o).leftFace ∅ x = (P.toLinkDiagram o).leftFace ∅ y) ∧
      (∀ x y, (P.toLinkDiagram o).leftFace ∅ x = (P.toLinkDiagram o).leftFace ∅ y →
        PlanarSplit.below (hpt x) = PlanarSplit.below (hpt y)) ∧
      (∀ x (q : ↥(Knot.stereoInv '' F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ) p,
        (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv p →
          (p ∈ d.whiteFace x → q ∈ connectedComponentIn (planarSplit hF).white (pt x)) ∧
          (d.IsUnder x p → q ∈ PlanarSplit.below (hpt x)) ∧
          (0 < p 2 → q ∈ (planarSplit hF).upper) ∧ (p 2 < 0 → q ∈ (planarSplit hF).lower)) := by
  have cornerPoint_mem : ∀ x, d.cornerPoint x ∈ {p : EuclideanSpace ℝ (Fin 3) | p 2 = 0} \ F :=
    fun x => ⟨(Canon.groundPoint_planeHeightHomeomorph _).2, cornerPoint_notMem x⟩
  let toS : ↥Fᶜ → ↥(Knot.stereoInv '' F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ :=
    fun p => ⟨Knot.stereoInv p, fun ⟨_, h, e⟩ => p.2 (Knot.stereoInv_injective e ▸ h)⟩
  let pt : Fin (P.toLinkDiagram o).numCrossings × Fin 4 →
      ↥(Knot.stereoInv '' F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ :=
    fun x => toS ⟨d.cornerPoint x, (cornerPoint_mem x).2⟩
  have hpt : ∀ x, pt x ∈ (planarSplit hF).white := fun x => by
    rw [mem_white_planarSplit_iff]
    show (Knot.stereoInv (d.cornerPoint x) : EuclideanSpace ℝ (Fin 4)) 2 = 0
    rw [stereoInv_apply_two, show d.cornerPoint x 2 = 0 from (cornerPoint_mem x).1, mul_zero,
      zero_div]
  have hnotF : ∀ {q : ↥(Knot.stereoInv '' F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ}
      {p}, (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv p → p ∉ F :=
    fun {q p} e h => q.2 ⟨p, h, e.symm⟩
  have hface : ∀ x (q : ↥(Knot.stereoInv '' F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ)
      p, (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv p →
      p ∈ d.whiteFace x → q ∈ connectedComponentIn (planarSplit hF).white (pt x) := by
    intro x q p e hp
    let j : d.whiteFace x → ↥(Knot.stereoInv '' F : Set (sphere _ (1 : ℝ)))ᶜ :=
      fun w => toS ⟨w, (connectedComponentIn_subset _ _ w.2).2⟩
    have : PreconnectedSpace (d.whiteFace x) :=
      Subtype.preconnectedSpace isPreconnected_connectedComponentIn
    refine (isPreconnected_range (show Continuous j from
      (Knot.continuous_stereoInv.comp continuous_subtype_val).subtype_mk
        _)).subset_connectedComponentIn ?_ ?_ ⟨⟨p, hp⟩, Subtype.ext e.symm⟩
    · exact ⟨⟨_, mem_connectedComponentIn (cornerPoint_mem x)⟩, rfl⟩
    · rintro _ ⟨⟨w, hw⟩, rfl⟩
      rw [mem_white_planarSplit_iff]
      show (Knot.stereoInv w : EuclideanSpace ℝ (Fin 4)) 2 = 0
      rw [stereoInv_apply_two, show w 2 = 0 from (connectedComponentIn_subset _ _ hw).1, mul_zero,
        zero_div]
  -- the piece below a corner is the component of the lower points under it
  have hunder : ∀ x (q : ↥(Knot.stereoInv '' F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ)
      p, (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv p →
      d.IsUnder x p → q ∈ (planarSplit hF).lower ∧
        PlanarSplit.below (hpt x) = connectedComponentIn (planarSplit hF).lower q := by
    intro x q p e hp
    have hlow : q ∈ (planarSplit hF).lower := by
      show (q : EuclideanSpace ℝ (Fin 4)) 2 < 0
      rw [e, stereoInv_apply_two]
      exact div_neg_of_neg_of_pos (by linarith [show p 2 < 0 from hp.1.1]) (by positivity)
    refine ⟨hlow, ?_⟩
    obtain ⟨U, hU, hBU⟩ := isOpen_induced_iff.1 (PlanarSplit.box_spec (hpt x)).1
    have hx : Knot.stereoInv (d.cornerPoint x) ∈ U := by
      have := (PlanarSplit.box_spec (hpt x)).2.1
      rwa [← hBU] at this
    have himg : Knot.stereoInv (d.cornerPoint x) ∈
        closure (Knot.stereoInv '' connectedComponentIn ({q | q 2 < 0} \ F) p) :=
      image_closure_subset_closure_image Knot.continuous_stereoInv ⟨_, hp.2, rfl⟩
    rw [← image_val_connectedComponentIn_lower (p := q) e.symm] at himg
    obtain ⟨_, hzU, z, hz, rfl⟩ := mem_closure_iff.1 himg U hU hx
    exact (PlanarSplit.component_eq (T := planarSplit hF) (hpt x)
      (PlanarSplit.box_inter_lower_subset (T := planarSplit hF) (hpt x)
        ⟨by rw [← hBU]; exact hzU, connectedComponentIn_subset _ _ hz⟩)).symm.trans
      (connectedComponentIn_eq hz).symm
  refine ⟨pt, hpt, fun x y h => ?_, fun q hq => ?_, fun x y h => ?_, fun x y h => ?_,
    fun x q p e => ⟨hface x q p e, fun hp => ?_, fun h => ?_, fun h => ?_⟩⟩
  · refine hface x (pt y) (d.cornerPoint y) rfl ?_
    rw [whiteFace_eq_of_leftFace_eq hc d h]
    exact mem_connectedComponentIn (cornerPoint_mem y)
  · obtain ⟨r, hr0, hr, hqr⟩ := exists_stereoInv_mem_white_component hF hq
    obtain ⟨x, hx⟩ := exists_mem_whiteFace hc hn d
      (p := r) ⟨hr0, hnotF (q := ⟨_, hr⟩) rfl⟩
    exact ⟨x, connectedComponentIn_eq (hface x ⟨_, hr⟩ r rfl hx) ▸ hqr⟩
  · obtain ⟨p, hp⟩ := exists_isUnder d x
    obtain ⟨p', hp'⟩ := exists_isUnder d y
    refine leftFace_empty_eq_of_isUnder (hc.toLinkDiagram o) d hp ?_
    obtain ⟨hl, hbx⟩ := hunder x (toS ⟨p, hp.1.2⟩) p rfl hp
    obtain ⟨hl', hby⟩ := hunder y (toS ⟨p', hp'.1.2⟩) p' rfl hp'
    have e : Knot.stereoInv '' connectedComponentIn ({q | q 2 < 0} \ F) p =
        Knot.stereoInv '' connectedComponentIn ({q | q 2 < 0} \ F) p' := by
      rw [← image_val_connectedComponentIn_lower (x := p) (p := toS ⟨p, hp.1.2⟩) rfl,
        ← image_val_connectedComponentIn_lower (x := p') (p := toS ⟨p', hp'.1.2⟩) rfl]
      exact congrArg (Subtype.val '' ·) (hbx.symm.trans (h.trans hby))
    exact ⟨hp.1, (Knot.stereoInv_injective.image_injective e).symm ▸ hp'.2⟩
  · obtain ⟨p, hp⟩ := exists_isUnder d x
    have hy : d.IsUnder y p := (isUnder_iff_of_leftFace_empty_eq d
      (fun a b hab => whiteFace_eq_of_leftFace_eq hc d hab) h p).1 hp
    rw [(hunder x (toS ⟨p, hp.1.2⟩) p rfl hp).2, (hunder y (toS ⟨p, hp.1.2⟩) p rfl hy).2]
  · obtain ⟨hl, hb⟩ := hunder x q p e hp
    rw [hb]
    exact mem_connectedComponentIn hl
  · show 0 < (q : EuclideanSpace ℝ (Fin 4)) 2
    rw [e, stereoInv_apply_two]
    positivity
  · show (q : EuclideanSpace ℝ (Fin 4)) 2 < 0
    rw [e, stereoInv_apply_two]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)

end Drawing

end SkeinStructure.StateSurface
