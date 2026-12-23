/-
The boundary classes of the double of the join.
-/
import Canon.Bridge.Proofs.Manifold.BoundaryJoin.Collapse
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationEnds
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationLagrangian
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris
import Canon.Other.Proofs.TQFT.BordismReversal

/-!
# The double of the join relates a class only to itself

Each of the two surfaces is a retract of the join, by pinching the disc on the top of its cylinder
and sending the other cylinder to the centre.  So every class of the two surfaces extends to the
join, and the double of the join has the boundary relation of the identity.

## Main results

* `Canon.BoundaryJoin.boundaryRelation_double`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon

/-- A constant map is zero on first cohomology. -/
theorem RealFirstCohomology.map_const {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y : Y) (u : RealFirstCohomology Y) :
    RealFirstCohomology.map (ContinuousMap.const X y) u = 0 := by
  have : Subsingleton (singularHomology 1 PUnit.{1}) :=
    ModuleCat.subsingleton_of_isZero
      (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat.{0} ℤ) 1 (ModuleCat.of ℤ ℤ) (TopCat.of PUnit) one_ne_zero)
  refine AddMonoidHom.ext fun a => ?_
  show u (singularHomologyMap 1 (ContinuousMap.const X y) a) = 0
  rw [show ContinuousMap.const X y =
      (ContinuousMap.const PUnit.{1} y).comp (ContinuousMap.const X PUnit.unit) from rfl,
    singularHomologyMap_comp,
    Subsingleton.elim (singularHomologyMap 1 (ContinuousMap.const X PUnit.unit) a) 0,
    map_zero, map_zero]

/-- Pullback along a composite is the composite of the pullbacks on first real cohomology. -/
theorem RealFirstCohomology.map_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (u : RealFirstCohomology Z) :
    RealFirstCohomology.map (g.comp f) u =
      RealFirstCohomology.map f (RealFirstCohomology.map g u) :=
  AddMonoidHom.ext fun a => congrArg u (singularHomologyMap_comp g f a)

namespace BoundaryJoin

open Canon.Manifold

variable {X X' F : ClosedOrientedManifold 2} {o : ManifoldOrientation (𝓡 2) X.carrier}
  {i : Plane → X.carrier}

/-- The factor of the radius under pinching: `1` at the bottom, and from the middle on `0` in the
disc of radius `2`. -/
def pinchFactor (t r : ℝ) : ℝ :=
  1 - min 1 (2 * t) * (1 - min 1 (max 0 (r - 2)))

/-- At the bottom of the cylinder nothing is pinched. -/
theorem pinchFactor_zero (r : ℝ) : pinchFactor 0 r = 1 := by
  simp [pinchFactor]

/-- Outside the disc of radius `3` nothing is pinched. -/
theorem pinchFactor_of_three_le (t : ℝ) {r : ℝ} (h : 3 ≤ r) : pinchFactor t r = 1 := by
  rw [pinchFactor, max_eq_right (by linarith : (0 : ℝ) ≤ r - 2),
    min_eq_left (by linarith : (1 : ℝ) ≤ r - 2)]
  ring

/-- From height `1 / 2` on, the disc of radius `2` is pinched to its centre. -/
theorem pinchFactor_of_le_two {t r : ℝ} (ht : 1 / 2 ≤ t) (h : r ≤ 2) : pinchFactor t r = 0 := by
  rw [pinchFactor, max_eq_left (by linarith), min_eq_right zero_le_one,
    min_eq_left (by linarith)]
  ring

/-- The pinching factor is continuous in the height and the radius together. -/
theorem continuous_pinchFactor : Continuous fun x : ℝ × ℝ => pinchFactor x.1 x.2 := by
  unfold pinchFactor
  fun_prop

open Classical in
/-- The projection of the cylinder to the surface that pinches the disc as the height grows. -/
def pinch (i : Plane → X.carrier) (c : Cyl X) : X.carrier :=
  if c.1 ∈ range i then i (pinchFactor c.2 ‖invFun i c.1‖ • invFun i c.1) else c.1

/-- On the disc the pinching scales the disc coordinate by the pinching factor. -/
theorem pinch_disc (hi : IsOrientedDisc o i) (v : Plane) (t : Icc (0 : ℝ) 1) :
    pinch i (i v, t) = i (pinchFactor t ‖v‖ • v) := by
  rw [pinch, if_pos (mem_range_self v), leftInverse_invFun hi.isOpenEmbedding.injective v]

/-- Outside the image of the disc of radius `3` pinching is the projection. -/
theorem pinch_eq_fst (hi : IsOrientedDisc o i) {c : Cyl X} (hc : c.1 ∉ i '' closedBall 0 3) :
    pinch i c = c.1 := by
  by_cases h : c.1 ∈ range i
  · obtain ⟨v, hv⟩ := h
    obtain ⟨a, t⟩ := c
    obtain rfl : i v = a := hv
    rw [pinch_disc hi, pinchFactor_of_three_le _
      (not_le.1 fun h => hc ⟨v, mem_closedBall_zero_iff.2 h, rfl⟩).le, one_smul]
  · rw [pinch, if_neg h]

/-- Pinching is the identity on the bottom of the cylinder. -/
theorem pinch_bottom (hi : IsOrientedDisc o i) (a : X.carrier) :
    pinch i (cylinderCollarBot X.carrier (a, 0)) = a := by
  have h0 : ((cylinderCollarBot X.carrier (a, 0)).2 : ℝ) = 0 := by
    rw [cylinderCollarBot_zero]
  by_cases h : a ∈ range i
  · obtain ⟨v, rfl⟩ := h
    show pinch i (i v, (cylinderCollarBot X.carrier (i v, 0)).2) = _
    rw [pinch_disc hi, h0, pinchFactor_zero, one_smul]
  · exact if_neg h

/-- Pinching is continuous. -/
theorem continuous_pinch (hi : IsOrientedDisc o i) : Continuous (pinch i) := by
  refine continuous_iff_continuousAt.2 fun c => ?_
  by_cases h : c.1 ∈ range i
  · obtain ⟨v, hv⟩ := h
    obtain ⟨a, t⟩ := c
    obtain rfl : i v = a := hv
    have he : IsOpenEmbedding (Prod.map i (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)) :=
      hi.isOpenEmbedding.prodMap IsOpenEmbedding.id
    have e : pinch i ∘ Prod.map i id = fun p => i (pinchFactor p.2 ‖p.1‖ • p.1) :=
      funext fun p => pinch_disc hi p.1 p.2
    refine (he.continuousAt_iff (x := (v, t))).1 ?_
    rw [e]
    exact (hi.isOpenEmbedding.continuous.comp ((continuous_pinchFactor.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst.norm)).smul
        continuous_fst)).continuousAt
  · refine continuous_fst.continuousAt.congr ?_
    filter_upwards [(((isCompact_closedBall (0 : Plane) 3).image
      hi.isOpenEmbedding.continuous).isClosed.isOpen_compl.preimage continuous_fst).mem_nhds
      fun ⟨v, _, e⟩ => h ⟨v, e⟩] with d hd using (pinch_eq_fst hi hd).symm

/-- Pinching sends the small half ball at the top to the centre of the disc. -/
theorem pinch_topChart (hi : IsOrientedDisc o i) {p : Half} (hp : gauge (toSpace p) ≤ 1 / 2) :
    pinch i (topChart i p) = i 0 := by
  have h1 : ‖p.1‖ ≤ 2 := by
    have h := sqrt_sqLen_le (toSpace p)
    have : ‖p.1‖ ≤ √(sqLen (toSpace p)) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    linarith
  show pinch i (i p.1, (topChart i p).2) = _
  rw [pinch_disc hi, pinchFactor_of_le_two (half_lt_topChart i p).le h1, zero_smul]

variable {iL : Plane → X.carrier} {iR : Plane → X'.carrier}
  {ψ₁ : puncturedAt (𝓡 2) (iL 0) → F.carrier} {ψ₂ : puncturedAt (𝓡 2) (iR 0) → F.carrier}
  (h : IsOrientedConnectedSumBy X.orientation X'.orientation F.orientation iL iR ψ₁ ψ₂)

/-- A map of the two cylinders that agrees on corresponding points of the hemispheres descends to
the join. -/
theorem exists_descent {Z : Type} [TopologicalSpace Z] (g : C(Cyl X ⊕ Cyl X', Z))
    (hg : ∀ b p, gauge (toSpace p) = 1 / 2 →
      g (twin iL iR b p) = g (twin iL iR (!b) p)) :
    ∃ r : C((join h).carrier, Z), ∀ a : (X.disjointUnion X').carrier,
      r (FiniteGauge.inInclusion (join h) a) = g ((unjoined X X').inCollar (a, 0)) := by
  have := t2Space h
  have := compactSpace h
  have : CompactSpace (outside iL iR) := isCompact_iff_compactSpace.1 (isClosed_outside h).isCompact
  let κ : C(outside iL iR, Space h) :=
    ⟨(outside iL iR).domRestrict (collapse h), (continuousOn_collapse h).domRestrict⟩
  have hs : Surjective κ := fun x =>
    let ⟨c, hc, e⟩ := exists_outside_collapse_eq h x
    ⟨⟨c, hc⟩, e⟩
  have hq : IsQuotientMap κ := κ.continuous.isClosedMap.isQuotientMap κ.continuous hs
  let g' : C(outside iL iR, Z) := g.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hf : FactorsThrough g' κ := fun c c' e => by
    rcases (collapse_eq_iff h c.2 c'.2).1 e with e | ⟨b, p, hp, ec, ec'⟩
    · rw [Subtype.ext e]
    · show g c.1 = g c'.1
      rw [ec, ec']
      exact hg b p hp
  refine ⟨hq.lift g' hf, fun a => ?_⟩
  have e : κ ⟨(unjoined X X').inCollar (a, 0), inCollar_mem_outside (a, 0)⟩ =
      FiniteGauge.inInclusion (join h) a :=
    collapse_inCollar h (a, 0)
  rw [← e]
  exact DFunLike.congr_fun (hq.lift_comp g' hf) _

/-- The first surface is a retract of the join, the second going to the centre. -/
theorem exists_retraction_left :
    ∃ r : C((join h).carrier, X.carrier),
      r.comp ((FiniteGauge.inInclusion (join h)).comp inlMap) = ContinuousMap.id _ ∧
      r.comp ((FiniteGauge.inInclusion (join h)).comp inrMap) =
        ContinuousMap.const _ (iL 0) := by
  obtain ⟨r, hr⟩ := exists_descent h
    ⟨Sum.elim (pinch iL) (fun _ => iL 0), (continuous_pinch h.disc₁).sumElim continuous_const⟩
    fun b p hp => by
      cases b
      · exact (pinch_topChart h.disc₁ hp.le).symm
      · exact pinch_topChart h.disc₁ hp.le
  exact ⟨r, ContinuousMap.ext fun a => (hr (Sum.inl a)).trans (pinch_bottom h.disc₁ a),
    ContinuousMap.ext fun a => hr (Sum.inr a)⟩

/-- The second surface is a retract of the join, the first going to the centre. -/
theorem exists_retraction_right :
    ∃ r : C((join h).carrier, X'.carrier),
      r.comp ((FiniteGauge.inInclusion (join h)).comp inlMap) =
        ContinuousMap.const _ (iR 0) ∧
      r.comp ((FiniteGauge.inInclusion (join h)).comp inrMap) = ContinuousMap.id _ := by
  obtain ⟨r, hr⟩ := exists_descent h
    ⟨Sum.elim (fun _ => iR 0) (pinch iR), continuous_const.sumElim (continuous_pinch h.disc₂)⟩
    fun b p hp => by
      cases b
      · exact pinch_topChart h.disc₂ hp.le
      · exact (pinch_topChart h.disc₂ hp.le).symm
  exact ⟨r, ContinuousMap.ext fun a => hr (Sum.inl a),
    ContinuousMap.ext fun a => (hr (Sum.inr a)).trans (pinch_bottom h.disc₂ a)⟩

/-- Every class of the two surfaces extends to the join. -/
theorem exists_mem_boundaryRelation (v : RealFirstCohomology (X.disjointUnion X').carrier) :
    ∃ w, (v, w) ∈ (join h).boundaryRelation := by
  obtain ⟨r, hr₁, hr₂⟩ := exists_retraction_left h
  obtain ⟨r', hr₁', hr₂'⟩ := exists_retraction_right h
  let u : RealFirstCohomology (join h).carrier :=
    RealFirstCohomology.map r (RealFirstCohomology.map inlMap v) +
      RealFirstCohomology.map r' (RealFirstCohomology.map inrMap v)
  refine ⟨_, Bordism.mem_boundaryRelation.2 ⟨u, ?_, rfl⟩⟩
  refine RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap ?_ ?_
  · simp only [u, map_add, ← RealFirstCohomology.map_comp_apply, ContinuousMap.comp_assoc, hr₁,
      hr₁', ContinuousMap.comp_id]
    simp only [RealFirstCohomology.map_comp_apply, RealFirstCohomology.map_const, add_zero]
  · simp only [u, map_add, ← RealFirstCohomology.map_comp_apply, ContinuousMap.comp_assoc, hr₂,
      hr₂', ContinuousMap.comp_id]
    simp only [RealFirstCohomology.map_comp_apply, RealFirstCohomology.map_const, zero_add]

/-- The relation of the double of the join is the diagonal. -/
theorem boundaryRelation_double
    (p : RealFirstCohomology (X.disjointUnion X').carrier ×
      RealFirstCohomology (X.disjointUnion X').carrier) :
    p ∈ ((join h).comp (join h).reverse).boundaryRelation ↔ p.1 = p.2 := by
  have hdiag : ∀ v, (v, v) ∈ ((join h).comp (join h).reverse).boundaryRelation := fun v => by
    obtain ⟨w, hw⟩ := exists_mem_boundaryRelation h v
    obtain ⟨u, hu₁, hu₂⟩ := Bordism.mem_boundaryRelation.1 hw
    rw [Bordism.boundaryRelation_comp, mem_relationComp]
    exact ⟨w, hw, Bordism.mem_boundaryRelation.2 ⟨u, hu₂, hu₁⟩⟩
  refine ⟨fun hp => ?_, fun e => by
    obtain ⟨v, w⟩ := p
    obtain rfl : v = w := e
    exact hdiag v⟩
  refine sub_eq_zero.1
    ((ClosedOrientedManifold.cupForm_nondegenerate (X.disjointUnion X')).1 _ fun v => ?_)
  have := Bordism.boundaryRelation_le_orthogonal _ hp (v, v) (hdiag v)
  rw [relationForm_apply] at this
  rw [map_sub, LinearMap.sub_apply]
  have hs : ∀ u w, -(X.disjointUnion X').cupForm u w = (X.disjointUnion X').cupForm w u :=
    fun u w =>
      LinearMap.IsAlt.neg (X.disjointUnion X').cupForm_isAlt u w
  linarith [hs p.1 v, hs p.2 v]

end BoundaryJoin

end Canon

end
