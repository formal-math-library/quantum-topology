import Canon.Bridge.Proofs.MullerSkein.EdgeNonzero.Slide
import Canon.Bridge.Proofs.MullerSkein.Lift
import Canon.Lemmas.Skein.MullerShift

/-!
# The plus lift of an arc is isotopic to the tangle over the slid arc

Let `V` be an open subset of a marked surface which contains the interior, the marked points and
the landing pieces of the boundary, and has no two marked points on one boundary component.  The
lift of a link with a single arc and without crossing, with all states `+`, is isotopic in the
thickening of `V` to the vertical band with the same heights over the slid arc, which has no
double point: the family of the slide does it.

## Main results

* `Canon.MarkedSurface.IsLiftHeight.exists_slidTangle`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open ShiftBoxes (loopOf arcOf loopOf_isArc arcOf_isArc LoopIndex ArcIndex)

variable {S : MarkedSurface}

/-- A point of an open subset of the surface is on its boundary exactly when it is on that of the
surface. -/
lemma mem_boundary_opens {V : TopologicalSpace.Opens S.carrier} (x : V) :
    x ∈ (𝓡∂ 2).boundary V ↔ (x : S.carrier) ∈ S.boundary := by
  change (𝓡∂ 2).IsBoundaryPoint x ↔ (𝓡∂ 2).IsBoundaryPoint (x : S.carrier)
  rw [ModelWithCorners.isBoundaryPoint_iff, ModelWithCorners.isBoundaryPoint_iff]
  rfl

namespace ShiftBoxes

variable (B : ShiftBoxes S) {V : TopologicalSpace.Opens S.carrier}

/-- A point of the landing piece of a marked point is on the boundary component of the point in
an open subset which contains the piece. -/
lemma connectedComponentIn_tailPath (htail : ∀ p, ∀ y ∈ Icc (0 : ℝ) (1 / 5), B.tailPath p y ∈ V)
    (p : S.marked) (hp : (p : S.carrier) ∈ V) {x : V} {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1 / 5))
    (hx : (x : S.carrier) = B.tailPath p y) :
    connectedComponentIn ((𝓡∂ 2).boundary V) x =
      connectedComponentIn ((𝓡∂ 2).boundary V) ⟨p, hp⟩ := by
  have h01 : Icc (0 : ℝ) (1 / 5) ⊆ Icc (0 : ℝ) 2 := Icc_subset_Icc_right (by norm_num)
  set g : Icc (0 : ℝ) (1 / 5) → V := fun z => ⟨B.tailPath p z, htail p z z.2⟩
  have hg : Continuous g := Continuous.subtype_mk
    (continuousOn_iff_continuous_domRestrict.1 ((B.continuousOn_tailPath p).mono h01)) _
  have : PreconnectedSpace (Icc (0 : ℝ) (1 / 5)) := Subtype.preconnectedSpace isPreconnected_Icc
  have hsub : range g ⊆ (𝓡∂ 2).boundary V := by
    rintro _ ⟨z, rfl⟩
    exact (mem_boundary_opens _).2 (B.tailPath_mem_boundary p (h01 z.2))
  refine (connectedComponentIn_eq ?_).symm
  exact (isPreconnected_range hg).subset_connectedComponentIn
    ⟨⟨0, le_rfl, by norm_num⟩, Subtype.ext (B.tailPath_zero p)⟩ hsub
    ⟨⟨y, hy⟩, Subtype.ext hx.symm⟩

/-- The place of an end on the line of the edge, scaled, lies on the landing piece. -/
lemma mul_endCoord_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (p : S.marked)
    (w : EuclideanSpace ℝ (Fin 2)) : (1 - u) * B.endCoord p w ∈ Icc (0 : ℝ) (1 / 5) := by
  obtain ⟨h1, h2⟩ := Skein.Shift.shiftAngle_mem (differential (𝓡∂ 2) (𝓡 2) (B.box p).coord p w 1 /
    differential (𝓡∂ 2) (𝓡 2) (B.box p).coord p w 0)
  exact ⟨mul_nonneg (by linarith [hu.2]) h1.le, by simp only [endCoord]; nlinarith [hu.1, hu.2]⟩

/-- The slide read in an open subset containing the interior, the marked points and the landing
pieces. -/
theorem exists_slideFamily
    (hV : ∀ x, (𝓡∂ 2).IsInteriorPoint x → x ∈ V)
    (hPV : (S.marked : Set S.carrier) ⊆ V)
    (htail : ∀ p, ∀ y ∈ Icc (0 : ℝ) (1 / 5), B.tailPath p y ∈ V) (D : CurveDiagram S)
    {j : Fin D.numCurves} (hj : D.isArc j = true) :
    ∃ (f : ℝ → ℝ) (Γ : ℝ → ℝ → V), f 0 = 1 ∧ f 1 = 0 ∧ (∀ u, f u ∈ Icc (0 : ℝ) 1) ∧
      (∀ u, ∀ t ∈ Icc (0 : ℝ) 1, (Γ u t : S.carrier) = B.unslideSegment D j (f u, t)) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q : ℝ × ℝ => Γ q.1 q.2) (univ ×ˢ Icc 0 1) ∧
      (∀ u, ∀ t ∈ Icc (0 : ℝ) 1,
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (Γ u) (Icc 0 1) t ≠ 0) ∧
      ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, (Γ u t ∈ (𝓡∂ 2).boundary V ↔ t = 0 ∨ t = 1) := by
  classical
  set f : ℝ → ℝ := fun u => 1 - Real.smoothTransition u with hf
  have hfI : ∀ u, f u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨by simp [f, Real.smoothTransition.le_one], by simp [f, Real.smoothTransition.nonneg]⟩
  have hf0 : f 0 = 1 := by simp [f]
  have hf1 : f 1 = 0 := by simp [f]
  have hmem : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, B.unslideSegment D j (f u, t) ∈ V := by
    intro u t ht
    by_cases hb : B.unslideSegment D j (f u, t) ∈ S.boundary
    · obtain ⟨b, rfl⟩ : ∃ b, endParam b = t := by
        rcases (B.unslideSegment_mem_boundary_iff D hj (hfI u) ht).1 hb with rfl | rfl
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      rw [B.unslideSegment_end D hj]
      exact htail _ _ (B.mul_endCoord_mem (hfI u) _ _)
    · exact hV _ (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 hb)
  let Γ : ℝ → ℝ → V := fun u t =>
    if ht : B.unslideSegment D j (f u, t) ∈ V then ⟨_, ht⟩
    else ⟨D.curve j 0, hPV (D.isTransverse.end_mem_marked hj false)⟩
  have hΓ : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, (Γ u t : S.carrier) = B.unslideSegment D j (f u, t) :=
    fun u t ht => by simp only [Γ, dif_pos (hmem u t ht)]
  have hΓs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q : ℝ × ℝ => Γ q.1 q.2)
      (univ ×ˢ Icc 0 1) := fun q hq => by
    refine (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1 ?_
    have hc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞
        (fun q : ℝ × ℝ => B.unslideSegment D j (f q.1, q.2)) (univ ×ˢ Icc 0 1) :=
      (B.contMDiffOn_unslideSegment D).comp
        (((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst))).prodMk
          contDiff_snd).contMDiff.contMDiffOn fun q hq =>
            ⟨hfI _, mem_paramDomain_of_mem_Icc D hj hq.2⟩
    exact (hc q hq).congr (fun q' hq' => hΓ q'.1 q'.2 hq'.2) (hΓ q.1 q.2 hq.2)
  have hΓt : ∀ u, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (Γ u) (Icc 0 1) := fun u =>
    hΓs.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      fun t ht => ⟨mem_univ _, ht⟩
  have hΓv : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1,
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (Γ u) (Icc 0 1) t ≠ 0 := by
    intro u t ht h0
    refine B.mfderivWithin_unslideSegment_ne_zero D (hfI u)
      (mem_paramDomain_of_mem_Icc D hj ht) ?_
    rw [show paramDomain (D.isArc j) = Icc 0 1 by rw [hj]; rfl]
    have hd := ((hΓt u t ht).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    rw [h0] at hd
    have hval := ((contMDiff_subtype_val (I := 𝓡∂ 2) (n := ∞) (U := V)).mdifferentiable
      (by simp) (Γ u t)).hasMFDerivAt.comp_hasMFDerivWithinAt t hd
    refine ((HasMFDerivWithinAt.congr_of_eventuallyEq hval
      (eventually_nhdsWithin_of_forall fun s hs => (hΓ u s hs).symm) (hΓ u t ht).symm).mfderivWithin
        (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt).trans ?_
    exact ContinuousLinearMap.comp_zero _
  have hΓb : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, (Γ u t ∈ (𝓡∂ 2).boundary V ↔ t = 0 ∨ t = 1) :=
    fun u t ht => by
      rw [mem_boundary_opens, hΓ u t ht, B.unslideSegment_mem_boundary_iff D hj (hfI u) ht]
  exact ⟨f, Γ, hf0, hf1, hfI, hΓ, hΓs, hΓv, hΓb⟩

end ShiftBoxes

/-- **The slide as an isotopy.**  The plus lift of the lift of a link with a single arc and
without crossing is isotopic to a vertical band, with all states `+` and with the same heights,
over the slid arc, which is embedded. -/
theorem IsLiftHeight.exists_slidTangle (hS : S.BoundaryMarked) (B : ShiftBoxes S)
    {V : TopologicalSpace.Opens S.carrier} (hV : ∀ x, (𝓡∂ 2).IsInteriorPoint x → x ∈ V)
    (hPV : (S.marked : Set S.carrier) ⊆ V)
    (hcomp : ∀ x y : V, (x : S.carrier) ∈ S.marked → (y : S.carrier) ∈ S.marked →
      connectedComponentIn ((𝓡∂ 2).boundary V) x = connectedComponentIn ((𝓡∂ 2).boundary V) y →
        x = y)
    (htail : ∀ p, ∀ y ∈ Icc (0 : ℝ) (1 / 5), B.tailPath p y ∈ V) {L : Link S}
    (hn : L.numCurves = 1) (hcl : L.toCurveDiagram.IsCrossingless) {j : Fin L.numCurves}
    (hj : L.isArc j = true) {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ} (H : IsLiftHeight L h r)
    {U : _root_.Skein.StatedSurfaceTangle (𝓡∂ 2) V}
    (hU : (liftTangle hS H).IsPlusLift V U) :
    ∃ (γ : ℝ → V) (T : _root_.Skein.StatedSurfaceTangle (𝓡∂ 2) V), U.IsotopicB T ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (γ t : S.carrier) = B.slideCurve L.toCurveDiagram j t) ∧
      InjOn γ (Icc 0 1) ∧ ContinuousOn γ (Icc 0 1) ∧
      T.1.1 = _root_.Skein.verticalBand γ (h j) r '' _root_.Skein.bandRect ∧ T.1.2 (-1) = ∅ := by
  classical
  have : Subsingleton (Fin L.numCurves) := hn ▸ inferInstance
  have harc : ∀ i, L.isArc i = true := fun i => Subsingleton.elim i j ▸ hj
  have : IsEmpty (LoopIndex L) := ⟨fun i => by simpa [i.2] using harc i.1⟩
  have : IsEmpty (Fin (Fintype.card (LoopIndex L))) := by
    rw [Fintype.card_eq_zero]
    infer_instance
  have hsub : Subsingleton (Fin (Fintype.card (ArcIndex L))) :=
    (IsLiftHeight.arcOf_injective L).subsingleton
  obtain ⟨f, Γ, hf0, hf1, hfI, hΓ, hΓs, hΓv, hΓb⟩ :=
    B.exists_slideFamily hV hPV htail L.toCurveDiagram hj
  have hΓt : ∀ u, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (Γ u) (Icc 0 1) := fun u =>
    hΓs.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      fun t ht => ⟨mem_univ _, ht⟩
  have hend : ∀ u (b : Bool), connectedComponentIn ((𝓡∂ 2).boundary V) (Γ u (endParam b)) =
      connectedComponentIn ((𝓡∂ 2).boundary V)
        ⟨L.curve j (endParam b), hPV (L.isTransverse.end_mem_marked hj b)⟩ := fun u b =>
    B.connectedComponentIn_tailPath htail ⟨_, L.isTransverse.end_mem_marked hj b⟩ _
      (B.mul_endCoord_mem (hfI u) _ _)
      (by rw [hΓ u _ (by cases b <;> simp [endParam]), B.unslideSegment_end L.toCurveDiagram hj])
  have hgap : ∀ a b : Bool, a ≠ b → L.curve j (endParam a) = L.curve j (endParam b) →
      r + r < |h j (endParam a) - h j (endParam b)| := fun a b hab e => by
    have := H.end_gap j hj a j hj b e fun h' => hab h'.2
    linarith
  have hpar : ∀ u, _root_.Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary V)
      (fun i : Fin (Fintype.card (LoopIndex L)) => isEmptyElim i)
      (fun _ : Fin (Fintype.card (ArcIndex L)) => _root_.Skein.verticalBand (Γ u) (h j) r) := by
    intro u
    refine _root_.Skein.isTangleParam_verticalArcs (γ := fun _ => Γ u) (η := fun _ => h j)
      (r := fun _ => r) ⟨isEmptyElim, isEmptyElim, isEmptyElim, fun i => isEmptyElim i,
        isEmptyElim⟩ ?_ (fun _ => hΓt u) (fun _ => hΓv u) (fun _ => ?_) (fun _ => H.width_pos)
      ?_ (fun _ => hΓb u) (fun _ => ?_) ?_
    · exact Set.disjoint_left.2 fun x ⟨i, _⟩ => isEmptyElim i
    · have := H.contDiffOn j
      rwa [hj] at this
    · intro k k' t ht t' ht' e
      have e' := congrArg Subtype.val e
      rw [hΓ u t ht, hΓ u t' ht'] at e'
      rcases B.unslideSegment_meet L.toCurveDiagram (hfI u)
          (ShiftBoxes.mem_paramDomain_of_mem_Icc L.toCurveDiagram hj ht)
          (ShiftBoxes.mem_paramDomain_of_mem_Icc L.toCurveDiagram hj ht') e' with
        ⟨-, h1⟩ | ⟨h1, h2, h3⟩ | ⟨-, -, -, a, b, hab, rfl, rfl, h3⟩
      · exact .inl ⟨Subsingleton.elim _ _, h1⟩
      · obtain ⟨-, m, hm⟩ := hcl j j t h1 t' h2 h3
        rw [hj] at h1 h2
        have a1 : (-1 : ℝ) < m := by linarith [h1.2, h2.1]
        have a2 : (m : ℝ) < 1 := by linarith [h1.1, h2.2]
        have : (-1 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
        obtain rfl : m = 0 := by omega
        exact .inl ⟨Subsingleton.elim _ _, by simp [hm]⟩
      · exact .inr (hgap a b (fun h => hab ⟨rfl, h⟩) h3)
    · exact ⟨(hΓb u 0 ⟨le_rfl, zero_le_one⟩).2 (.inl rfl),
        (hΓb u 1 ⟨zero_le_one, le_rfl⟩).2 (.inr rfl)⟩
    · intro k k' t ht t' ht' e
      obtain ⟨a, rfl⟩ : ∃ a, endParam a = t := by
        rcases ht with rfl | rfl
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      obtain ⟨b, rfl⟩ : ∃ b, endParam b = t' := by
        rcases ht' with rfl | rfl
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      by_cases hab : a = b
      · exact .inl ⟨Subsingleton.elim _ _, by rw [hab]⟩
      refine .inr (hgap a b hab ?_)
      exact congrArg Subtype.val
        (hcomp ⟨_, hPV (L.isTransverse.end_mem_marked hj a)⟩
          ⟨_, hPV (L.isTransverse.end_mem_marked hj b)⟩
          (L.isTransverse.end_mem_marked hj a) (L.isTransverse.end_mem_marked hj b)
          ((hend u a).symm.trans (e.trans (hend u b))))
  let T : ℝ → _root_.Skein.StatedSurfaceTangle (𝓡∂ 2) V := fun u =>
    _root_.Skein.StatedTangle.ofParam (hpar u) fun _ _ => (1 : ℤˣ)
  -- at the start it is the plus lift
  have h0 : ∀ k, ∀ p ∈ _root_.Skein.bandRect,
      (((_root_.Skein.verticalBand (Γ 0) (h j) r p).1 : S.carrier),
        (_root_.Skein.verticalBand (Γ 0) (h j) r p).2) = liftArc L h r k p := fun k p hp => by
    simp only [liftArc, _root_.Skein.verticalBand, hΓ 0 p.1 hp.1, hf0,
      B.unslideSegment_one, Subsingleton.elim (arcOf L k) j]
  have hlift : (liftTangle hS H).IsPlusLift V (T 0) := by
    refine ⟨?_, ?_, _root_.Skein.bandEnds_const_one_neg _⟩
    · exact (_root_.Skein.image_bandSystemSet_of_eqOn (fun i => isEmptyElim i) h0).symm
    · show _ = Prod.map Subtype.val id ''
        _root_.Skein.bandEnds _ (fun _ _ => (1 : ℤˣ)) 1
      rw [_root_.Skein.image_bandEnds_of_eqOn h0,
        _root_.Skein.bandEnds_const_one (liftArc L h r) fun _ _ => ()]
      rfl
  refine ⟨Γ 1, T 1, hU.unique hlift ▸ ?_, fun t ht => ?_, ?_, (hΓt 1).continuousOn, ?_,
    _root_.Skein.bandEnds_const_one_neg _⟩
  · refine ⟨_, _, fun _ i => isEmptyElim i,
      fun u _ => _root_.Skein.verticalBand (Γ u) (h j) r, fun _ _ => 1,
      ⟨fun i => isEmptyElim i, fun _ => ?_⟩, fun u _ => hpar u, rfl, rfl⟩
    have hη : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => h j p.2.1 + r * p.2.2)
        (univ ×ˢ _root_.Skein.bandRect) := by
      have := H.contDiffOn j
      rw [hj] at this
      exact (this.comp (contDiff_fst.comp contDiff_snd).contDiffOn fun p hp => hp.2.1).add
        (contDiff_const.mul (contDiff_snd.comp contDiff_snd)).contDiffOn
    exact (hΓs.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contMDiff.contMDiffOn
      fun p hp => ⟨mem_univ _, hp.2.1⟩).prodMk hη.contMDiffOn
  · rw [hΓ 1 t ht, hf1, B.unslideSegment_zero L.toCurveDiagram hj ht]
  · intro t ht t' ht' e
    have e' := congrArg Subtype.val e
    rw [hΓ 1 t ht, hΓ 1 t' ht', hf1] at e'
    rcases B.unslideSegment_meet L.toCurveDiagram ⟨le_rfl, zero_le_one⟩
        (ShiftBoxes.mem_paramDomain_of_mem_Icc L.toCurveDiagram hj ht)
        (ShiftBoxes.mem_paramDomain_of_mem_Icc L.toCurveDiagram hj ht') e' with
      ⟨-, h1⟩ | ⟨h1, h2, h3⟩ | ⟨h1, -⟩
    · exact h1
    · obtain ⟨-, m, hm⟩ := hcl j j t h1 t' h2 h3
      rw [hj] at h1 h2
      have a1 : (-1 : ℝ) < m := by linarith [h1.2, h2.1]
      have a2 : (m : ℝ) < 1 := by linarith [h1.1, h2.2]
      have : (-1 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
      obtain rfl : m = 0 := by omega
      simp [hm]
    · exact absurd h1 zero_ne_one
  · show _root_.Skein.bandSystemSet _ _ = _
    ext x
    constructor
    · rintro (⟨i, -⟩ | hx)
      · exact isEmptyElim i
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
        exact hk
    · intro hx
      have : Nonempty (ArcIndex L) := ⟨⟨j, hj⟩⟩
      exact Or.inr (mem_iUnion.2 ⟨⟨0, Fintype.card_pos⟩, hx⟩)

end Canon.MarkedSurface

end
