/-
The upper faces of a plane system.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Edges
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Sides
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.UpperFaces.Face
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.UpperFaces.Reading
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.PrimedLabels
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.StateMap

/-!
# The upper faces of a plane system

A face has one node at a circle, that of the slots whose collars it meets there, and the free side
of a wall has that of the parent.  This gives a node reading, and on the side `false` the corners at
which the edges start see the nodes of their slots.  So two slots whose edges are on one upper face
have nodes joined along the bands.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.reachable_of_upperFace_eq`
-/

open Set Filter Topology Metric Manifold3
open scoped Manifold

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D} {r R : ℝ} {S : X.StateDiscs}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {Y : Type} [TopologicalSpace Y] {π : Y → E}
  {m : ℕ}

/-- An edge cannot end at a point next to which the rim is all edge. -/
theorem im_pos_of_eventually_mem_edges {P : Set Y} {Ds : DiscSystem P m} {i : Fin m}
    (hk : Ds.sides i ≠ 0) {z : closedBall (0 : ℂ) 1} (hz : z ∈ Ds.edges i)
    (h : ∀ᶠ w : closedBall (0 : ℂ) 1 in 𝓝 z, ‖(w : ℂ)‖ = 1 → w ∈ Ds.edges i) :
    0 < ((z : ℂ) ^ Ds.sides i).im := by
  refine hz.2.lt_of_ne fun h0 => ?_
  set k := Ds.sides i
  let f : ℝ → closedBall (0 : ℂ) 1 := fun ε => ⟨(z : ℂ) * (Circle.exp ε : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, hz.1, Circle.norm_coe, one_mul]⟩
  have hfc : Continuous f :=
    (continuous_const.mul (continuous_subtype_val.comp Circle.exp.continuous)).subtype_mk _
  have hf0 : f 0 = z := Subtype.ext (by simp [f])
  have him : ∀ ε, ((f ε : ℂ) ^ k).im = ((z : ℂ) ^ k).re * Real.sin (k * ε) := fun ε => by
    have : ((Circle.exp ε : ℂ)) ^ k = Complex.exp (((k * ε : ℝ) : ℂ) * Complex.I) := by
      rw [Circle.coe_exp, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    simp only [f, mul_pow, this, Complex.mul_im, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re, ← h0, zero_mul, add_zero]
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 ≤ ((z : ℂ) ^ k).re * Real.sin (k * ε) := by
    have h' := (hfc.tendsto 0).eventually (hf0.symm ▸ h)
    filter_upwards [h'] with ε hε
    rw [← him]
    exact (hε (by simp [f, hz.1])).2
  have hsin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Real.sin (k * ε) := by
    have hk' : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
    filter_upwards [Ioo_mem_nhdsGT (div_pos Real.pi_pos hk')] with ε hε
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hk' hε.1) ?_
    rw [mul_comm]
    exact (lt_div_iff₀ hk').1 hε.2
  have hneg : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 ≤ ((z : ℂ) ^ k).re * Real.sin (k * -ε) :=
    ((continuous_neg (G := ℝ)).tendsto 0).eventually (by simpa using hev)
  obtain ⟨ε, h1, h2, h3⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    ((hneg.filter_mono nhdsWithin_le_nhds).and hsin)).exists
  rw [mul_neg, Real.sin_neg, mul_neg, neg_nonneg] at h2
  have hre : ((z : ℂ) ^ k).re = 0 := by
    rcases mul_eq_zero.1 (le_antisymm h2 h1) with h' | h'
    · exact h'
    · exact absurd h' h3.ne'
  have hn : ‖(z : ℂ) ^ k‖ = 1 := by rw [norm_pow, hz.1, one_pow]
  have he : (z : ℂ) ^ k = 0 := Complex.ext hre h0.symm
  simp [he] at hn

variable {Ds : SkeinStructure.Guts.DiscSystem
    (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos))) m}
  {face : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
  (hPS : X.IsPlaneSystem (fun v => (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) r R Ds face)
  (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) E)
  (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
    (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖))
  (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) π)
  (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R) (hdeep : S.IsDeep R)
  (hfr : frontier (X.underBody r R 0) ⊆
    S.canSurface (1 / 4) one_pos ∪ X.plugs r ∪ ⋃ K, ⋃ (_ : X.IsFace K), X.levelSet K r R 0)
  (hflat : ∀ i ρ, (∀ x : D.crossings, D i ρ ∉ X.box x '' square) → L i ρ = lift (D i ρ) 0)
  (hbox : ∀ x : D.crossings, IsCrossingBox L.carrier x (X.box x) bandProfile
    fun u => -bandProfile u)
  {C : Diagram.PD} {o : C.Orientation} (hC : C.Presents o D) (hc : C.IsConnected)
  {U : Canon.UnorientedDiagram} {d : StateMap.Slot U ≃ D.crossings × Bool}
  {ν : Set (EuclideanSpace ℝ (Fin 2)) → Fin S.count →
    Quotient (Equiv.Perm.SameCycle.setoid (StateMap.facePerm U)) × U.Side}
  (hν : ∀ K, X.IsFace K → ∀ j,
    (∀ y, d y ∈ X.sideSet K → X.nearCorner (d y) ∈ S.circle j → ν K j = StateMap.node U y) ∧
    (∀ y, d y ∈ X.sideSet K → X.farCorner (d y) ∈ S.circle j →
      ν K j = StateMap.node U (StateMap.faceWalk U y)) ∧
    ∀ x b, X.boxPlane x (2 * StripFigure.sign b, 0) ∈ K →
      X.boxPlane x (StripFigure.sign b, 0) ∈ S.circle j →
      ν K j = StateMap.parent U (d.symm (x, !b)))
  (slot : (Σ i, Fin (Ds.sides i)) ≃ StateMap.Slot U)
  (hside : ∀ p, d (slot p) ∈ X.sideSet (face p.1))
  (hslot : ∀ p t, ∃ z ∈ Ds.edgeArc p.1 p.2,
    (π (Ds.slab p.1 (z, t)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv
      (X.levelMap (face p.1) r (slabLevel t) (X.nearCorner (d (slot p)))))

include hPS hπ hr hR hC hc hside hslot in
/-- The rim of a level carries the edge of a slot onto the edge of the face at its corner. -/
theorem IsPlaneSystem.exists_rim_corner (i : Fin m) (t : ℝ) :
    ∃ φ : closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 2), Continuous φ ∧
      BijOn φ {z | ‖(z : ℂ)‖ = 1} (frontier (face i)) ∧
      (∀ z : closedBall (0 : ℂ) 1, z ∈ Ds.edges i ↔
        ‖(z : ℂ)‖ = 1 ∧ φ z ∉ X.window (face i)) ∧
      ∀ j, ∃ z ∈ Ds.edgeArc i j, φ z = X.nearCorner (d (slot ⟨i, j⟩)) ∧
        (π (Ds.slab i (z, t)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv
          (X.levelMap (face i) r (slabLevel t) (X.nearCorner (d (slot ⟨i, j⟩)))) := by
  have hπc : Continuous fun v => (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    continuous_subtype_val.comp hπ.2.2.1
  obtain ⟨φ, hφc, hφ, hlev, hedge⟩ :=
    hPS.exists_rim hπc S (fun _ => Iff.rfl) hR hr hC hc i t
  refine ⟨φ, hφc, hφ, hedge, fun j => ?_⟩
  obtain ⟨z, hz, hzq⟩ := hslot ⟨i, j⟩ t
  have hk := hside ⟨i, j⟩
  have hp : |StripFigure.sign (d (slot ⟨i, j⟩)).2| = 1 := by
    cases (d (slot ⟨i, j⟩)).2 <;> simp [StripFigure.sign]
  obtain ⟨u, hu, huq⟩ := hφ.surjOn
    ((hPS.isFace i).endPoint_mem_frontier hk (abs_le.1 hp.le))
  refine ⟨z, hz, ?_, hzq⟩
  obtain rfl : z = u := hPS.injOn_level i t (mem_univ _) (mem_univ _) (by
    show (π (Ds.slab i (z, t)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = π (Ds.slab i (u, t))
    rw [hzq, hlev u hu, huq, straighten_endPoint _ hk hp]
    rfl)
  exact huq

include hPS hπ hr hR hC hc hside hslot in
/-- The near corner of a slot is inside the edge of that slot, on the side `false`. -/
theorem IsPlaneSystem.exists_nearCorner_side (p : Σ i, Fin (Ds.sides i)) :
    ∃ z ∈ Ds.edgeArc p.1 p.2, 0 < ((z : ℂ) ^ Ds.sides p.1).im ∧
      (π (Ds.side p.1 false z) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv
        (X.boxSpace (d (slot p)).1 (levelPoint bandProfile r crossingWidth (1 / 2)
          (StripFigure.sign (d (slot p)).2) (StripFigure.sign (d (slot p)).2 * (3 / 2)))) := by
  obtain ⟨i, j⟩ := p
  obtain ⟨φ, hφc, hφ, hedge, hcor⟩ :=
    hPS.exists_rim_corner hπ hr hR hC hc slot hside hslot i (DiscSystem.height false)
  obtain ⟨z, hz, hzq, hlev⟩ := hcor j
  set k := d (slot ⟨i, j⟩)
  have hk : (k.1, k.2) ∈ X.sideSet (face i) := hside ⟨i, j⟩
  have hp : |StripFigure.sign k.2| = 1 := by cases k.2 <;> simp [StripFigure.sign]
  have hw : 0 < crossingWidth / 4 := div_pos crossingWidth_mem.1 four_pos
  refine ⟨z, hz, im_pos_of_eventually_mem_edges j.pos.ne'
    (DiscSystem.edgeArc_subset_edges i j hz) ?_, ?_⟩
  · set W : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ l : D.crossings × Bool,
      X.endPoint l '' Icc (-(crossingWidth / 4)) (crossingWidth / 4)
    have hWc : IsClosed W := (isCompact_iUnion fun l => isCompact_Icc.image
      (show Continuous (X.endPoint l) from (X.continuous_stripPlane l.1).comp
        (continuous_id.prodMk continuous_const))).isClosed
    have hzW : φ z ∉ W := fun h => by
      rw [hzq] at h
      obtain ⟨l, p', hp', e⟩ := mem_iUnion.1 h
      obtain ⟨h1, h2⟩ := crossingWidth_mem
      obtain ⟨-, e2⟩ := X.stripPlane_end_inj
        (show p' ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hp'.1], by linarith [hp'.2]⟩)
        (abs_le.1 hp.le) e
      have := abs_le.2 hp'
      rw [e2, hp] at this
      linarith
    filter_upwards [hφc.continuousAt.preimage_mem_nhds (hWc.isOpen_compl.mem_nhds hzW)]
      with w hwW hw1
    refine (hedge w).2 ⟨hw1, fun h => hwW ?_⟩
    obtain ⟨l, -, p', hp', e⟩ := mem_iUnion₂.1 h
    exact mem_iUnion.2 ⟨l, p', Ioo_subset_Icc_self hp', e⟩
  · show (π (Ds.slab i (z, DiscSystem.height false)) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
    have hs : slabLevel (DiscSystem.height false) = 1 / 2 := by
      norm_num [slabLevel, DiscSystem.height]
    rw [hlev, hs]
    show Knot.stereoInv (X.levelMap _ r _ (X.stripPlane k.1
      (StripFigure.sign k.2, StripFigure.sign k.2 * (3 / 2)))) = _
    rw [X.levelMap_of_isCollar (p := StripFigure.sign k.2) (t := StripFigure.sign k.2 * (3 / 2))
      ⟨enters_of_side hk, abs_le.1 hp.le, by
        rw [abs_mul, hp]
        norm_num [BoxLeaf.reach], rfl⟩]

include hPS hE hround hπ hr hR hdeep hfr hflat hbox hC hc hν hside hslot in
/-- **Two slots whose edges are on one upper face have nodes joined along the bands.** -/
theorem IsPlaneSystem.reachable_of_upperFace_eq (x y : StateMap.Slot U)
    (h : Ds.slotFace slot (fun _ => false) x = Ds.slotFace slot (fun _ => false) y) :
    (SimpleGraph.fromRel fun u v =>
      ∃ a, u = StateMap.node U a ∧ v = StateMap.parent U a).Reachable
        (StateMap.node U x) (StateMap.node U y) := by
  classical
  set G := SimpleGraph.fromRel fun u v => ∃ a, u = StateMap.node U a ∧ v = StateMap.parent U a
  set v : StateMap.Slot U → G.ConnectedComponent :=
    fun y => G.connectedComponentMk (StateMap.node U y)
  set reg : StateMap.Slot U → Set (EuclideanSpace ℝ (Fin 2)) := fun y => face (slot.symm y).1
  have : Nonempty G.ConnectedComponent := ⟨v x⟩
  have hmem : ∀ y, d y ∈ X.sideSet (reg y) := fun y => by
    have := hside (slot.symm y)
    rwa [slot.apply_symm_apply] at this
  obtain ⟨Φ, val, N, hΦ, hval⟩ := S.exists_isNodeReading
    (ν := fun K j => G.connectedComponentMk (ν K j)) (wN := fun k => v (d.symm k))
    (wF := fun k => v (StateMap.faceWalk U (d.symm k)))
    (fun K hK k hk j hj => by
      simp only [v]
      rw [(hν K hK j).1 (d.symm k) (by rwa [d.apply_symm_apply]) (by rwa [d.apply_symm_apply])])
    (fun K hK k hk j hj => by
      simp only [v]
      rw [(hν K hK j).2.1 (d.symm k) (by rwa [d.apply_symm_apply]) (by rwa [d.apply_symm_apply])])
    fun K hK x b j hx hj => by
      simp only [v]
      rw [(hν K hK j).2.2 x b hx hj, SimpleGraph.ConnectedComponent.eq]
      by_cases hne : StateMap.parent U (d.symm (x, !b)) = StateMap.node U (d.symm (x, !b))
      · rw [hne]
      · exact (show G.Adj _ _ from ⟨hne, Or.inr ⟨_, rfl, rfl⟩⟩).reachable
  have hπc : Continuous fun v => (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    continuous_subtype_val.comp hπ.2.2.1
  have hpick : ∀ y, ∃ z : closedBall (0 : ℂ) 1,
      (‖(z : ℂ)‖ = 1 ∧ 0 < ((z : ℂ) ^ Ds.sides (slot.symm y).1).im) ∧
      (π (Ds.side (slot.symm y).1 false z) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        Knot.stereoInv (X.boxSpace (d y).1 (levelPoint bandProfile r crossingWidth (1 / 2)
          (StripFigure.sign (d y).2) (StripFigure.sign (d y).2 * (3 / 2)))) ∧
      Ds.face (Ds.side (slot.symm y).1 false z) = Ds.slotFace slot (fun _ => false) y := fun y => by
    obtain ⟨z, hz, him, hzq⟩ :=
      hPS.exists_nearCorner_side hπ hr hR hC hc slot hside hslot (slot.symm y)
    rw [slot.apply_symm_apply] at hzq
    refine ⟨z, ⟨(DiscSystem.edgeArc_subset_edges _ _ hz).1, him⟩, hzq,
      Ds.face_side_eq false (Ds.edgePoint_mem_edges _ (slot.symm y).2) ?_⟩
    rwa [DiscSystem.connectedComponentIn_edgePoint]
  obtain ⟨z, hz, hzc, hzf⟩ := hpick x
  obtain ⟨z', hz', hzc', hzf'⟩ := hpick y
  have hsign : ∀ e, StripFigure.sign e = 1 ∨ StripFigure.sign e = -1 := fun e => by
    cases e <;> simp [StripFigure.sign]
  have hdec : ∀ e, decide (0 < StripFigure.sign e) = e := fun e => by
    cases e <;> norm_num [StripFigure.sign]
  have hcol : ∀ y, ∃ p ∈ Ioo (-1 : ℝ) 1, ∃ t, |t| ∈ Ioc (3 / 2) BoxLeaf.reach ∧
      0 < StripFigure.sign (d y).2 * t ∧ X.stripPlane (d y).1 (p, t) ∈ reg y := fun y => by
    refine ⟨0, by norm_num, StripFigure.sign (d y).2 * 2, ?_, ?_, hmem y (mem_image_of_mem _ ?_)⟩
    · cases (d y).2 <;> norm_num [StripFigure.sign, BoxLeaf.reach]
    · rw [← mul_assoc, StripFigure.sign_mul_sign]
      norm_num
    · cases (d y).2 <;> norm_num [StripFigure.region, StripFigure.window, StripFigure.sign]
  have hside' := range_side_subset_sideBall hπ (slot.symm x).1 false
    (Set.mem_range_self (f := Ds.side (slot.symm x).1 false) z)
  have hout : ∀ v ∈ connectedComponentIn Ds.cut (Ds.side (slot.symm x).1 false z),
      v ∉ TopManifold.boundary 3 Y → (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉
        Knot.stereoInv '' (S.canSurface (1 / 4) one_pos ∪ X.underBody r R 0 ∪ X.plugs r) :=
    fun v hv => (hPS.sideBall_over_or_outside hE hround hπ hr hR hfr (slot.symm x).1).2 v
      (show v ∈ connectedComponentIn _ _ from connectedComponentIn_eq hside' ▸ hv)
  have key := S.node_eq_of_upperFace_eq (E := E) hflat hbox hE hr hdeep hΦ hPS hπ.2.1 hπc
    (fun v => (π v).2) (fun v hv => hv) hz hz' (hsign _) (hsign _) (hcol x) (hcol y) hzc hzc'
    hout (hzf.trans (h.trans hzf'.symm))
  rw [hdec, hdec, hval, hval, d.symm_apply_apply, d.symm_apply_apply] at key
  exact SimpleGraph.ConnectedComponent.exact key

end SkeinStructure.StateSurface.BoxSystem

end
