/-
A record shows the plane diagram of a frame exactly when it is the record of the frame renumbered.
-/
import Canon.BarNatan.PlaneRecord
import Canon.Lemmas.BarNatan.FrameDrawing
import Canon.Lemmas.Diagram.Raw.Drawing.Component
import Canon.Lemmas.Diagram.Raw.Drawing.FreeSides
import Canon.Lemmas.Diagram.Raw.Drawing.RegionMap

/-!
# The records of the plane diagram of a frame

The regions of the drawing of a frame, known by their winding numbers, are the connected
components of the plane without the diagram.  Hence a record shows the plane diagram of a frame
exactly when it differs from the record of the frame by a numbering of the regions.

## Main results

* `BarNatan.OrientedTangleDiagram.isPlaneRecord_iff`;
* `BarNatan.OrientedTangleDiagram.isPlaneRecord_ofFrame`;
* `BarNatan.OrientedTangleDiagram.eventually_rightPoint_loop`: the right of a free curve.
-/

open Set Filter Diagram Diagram.RawPD Diagram.RawPD.ComplexDrawing ComplexCurve Bornology
open scoped Topology

noncomputable section

namespace Knot.Frame

open BarNatan

variable {X : OrientedTangleDiagram []} (F : Frame X.toCode)

/-- The Euclidean plane and the complex plane, homeomorphic by `Diagram.planeToComplex`. -/
private def planeHomeo : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ where
  toFun := planeToComplex
  invFun z := !₂[z.re, z.im]
  left_inv v := by
    ext i
    fin_cases i <;> simp [planeToComplex_re, planeToComplex_im]
  right_inv z := Complex.ext (by simp [planeToComplex_re]) (by simp [planeToComplex_im])
  continuous_toFun := planeToComplex.continuous
  continuous_invFun := by fun_prop

private theorem planeToComplex_leftOf (v : EuclideanSpace ℝ (Fin 2)) :
    planeToComplex (leftOf v) = planeToComplex v * Complex.I :=
  Complex.ext (by simp [leftOf, planeToComplex_re, planeToComplex_im])
    (by simp [leftOf, planeToComplex_re, planeToComplex_im])

private theorem cross_mul_I (v : ℂ) : cross v (v * Complex.I) = Complex.normSq v := by
  simp [cross, Complex.normSq_apply]

/-- The plane without the diagram. -/
private abbrev offDiagram : Set (EuclideanSpace ℝ (Fin 2)) :=
  (⋃ i, range (F.diagram i))ᶜ

/-- The winding numbers about the parts at a point of the plane. -/
private abbrev windingAt (q : EuclideanSpace ℝ (Fin 2)) :=
  fun i => F.partData.partWinding i (planeToComplex q)

private theorem image_offDiagram :
    planeHomeo '' F.offDiagram = F.complexDrawing.supportᶜ := by
  rw [offDiagram, planeHomeo.image_compl, image_iUnion]
  congr 1
  ext z
  simp only [mem_iUnion, mem_image, mem_range, support, mem_ofPred_eq]
  constructor
  · rintro ⟨i, _, ⟨t, rfl⟩, rfl⟩
    exact ⟨i, t, F.complexDrawing_curve i t⟩
  · rintro ⟨i, t, rfl⟩
    exact ⟨i, _, ⟨t, rfl⟩, (F.complexDrawing_curve i t).symm⟩

private theorem mem_offDiagram_iff {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ F.offDiagram ↔ planeToComplex q ∉ F.complexDrawing.support := by
  rw [← mem_compl_iff, ← F.image_offDiagram]
  exact (planeHomeo.injective.mem_set_image).symm

private theorem notMem_partSet {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ F.offDiagram) (i) :
    planeToComplex q ∉ F.partData.partSet i := fun h =>
  F.mem_offDiagram_iff.1 hq (F.partData.partSet_subset_support i h)

private theorem notMem_support_iff {z : ℂ} :
    z ∉ F.complexDrawing.support ↔ ∀ i, z ∉ F.partData.partSet i :=
  ⟨fun hz i h => hz (F.partData.partSet_subset_support i h), fun h hz =>
    (F.exists_partSet hz).elim fun i hi => h i hi⟩

/-- Two points are in one component off the diagram exactly when their winding numbers agree. -/
private theorem mem_component_iff {q q' : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ F.offDiagram)
    (hq' : q' ∈ F.offDiagram) :
    q' ∈ connectedComponentIn F.offDiagram q ↔ F.windingAt q' = F.windingAt q := by
  classical
  rw [← planeHomeo.injective.mem_set_image, planeHomeo.image_connectedComponentIn hq,
    F.image_offDiagram]
  constructor
  · intro h
    funext i
    exact F.partData.isPieceFamily.eq_of_isPreconnected i _ isPreconnected_connectedComponentIn
      (disjoint_left.2 fun y hy hyi =>
        (connectedComponentIn_subset _ _ hy : y ∈ F.complexDrawing.supportᶜ)
          (F.partData.partSet_subset_support i hyi)) _ h _
      (mem_connectedComponentIn (F.mem_offDiagram_iff.1 hq))
  · intro h
    have hU : (⋃ i, F.partData.partSet i)ᶜ = F.complexDrawing.supportᶜ :=
      Set.ext fun z => by simpa using F.notMem_support_iff.symm
    exact hU ▸ F.partData.mem_connectedComponentIn_of_partWinding_eq (F.notMem_partSet hq)
      (F.notMem_partSet hq') fun i => (congrFun h i).symm

/-- Far out one is off the diagram, with winding numbers zero. -/
private theorem exists_radius : ∃ R : ℝ, ∀ q, R < ‖planeToComplex q‖ →
    q ∈ F.offDiagram ∧ F.windingAt q = 0 := by
  obtain ⟨R, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1
    ((eventually_all.2 fun i => F.partData.isPieceFamily.eventually_eq_zero i).and
      (eventually_all.2 fun i => (F.partData.isPieceFamily.isCompact i).isBounded))
  refine ⟨R, fun q hq => ?_⟩
  have h := hR.2 (x := planeToComplex q) (by simpa using hq)
  exact ⟨F.mem_offDiagram_iff.2 (F.notMem_support_iff.2 h.2), funext h.1⟩

/-- The point to the right of a dart, a little way along it, in the complex plane. -/
private theorem eventually_rightPoint (d : X.toCode.1.Dart) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      let s : ℝ := if X.toCode.2.out d = true then 1 else -1
      let t : ℝ := F.par d + s * θ
      let q := F.diagram (F.comp d) t - ε • leftOf (s • deriv (F.diagram (F.comp d)) t)
      q ∈ F.offDiagram ∧ F.windingAt q = F.partData.sideValue d := by
  filter_upwards [Ioo_mem_nhdsGT (F.complexDrawing.len_pos d)] with θ hθ
  have hw : cross (X.toCode.2.toRaw.sgn d *
      F.complexDrawing.velocity (F.complexDrawing.comp d)
        (F.complexDrawing.par d + X.toCode.2.toRaw.sgn d * θ))
      (-(X.toCode.2.toRaw.sgn d * F.complexDrawing.velocity (F.complexDrawing.comp d)
        (F.complexDrawing.par d + X.toCode.2.toRaw.sgn d * θ) * Complex.I)) < 0 := by
    rw [cross_neg_right, cross_mul_I, neg_lt_zero, Complex.normSq_pos]
    refine mul_ne_zero ?_ (F.complexDrawing.velocity_ne_zero _ _)
    rcases X.toCode.2.toRaw.sgn_eq_or d with h | h <;> rw [h] <;> norm_num
  filter_upwards [F.partData.eventually_partWinding_eq_sideValue hθ hw] with ε hε
  intro s t q
  have hsgn : X.toCode.2.toRaw.sgn d = s := rfl
  have e : planeToComplex q = F.complexDrawing.curve (F.complexDrawing.comp d)
      (F.complexDrawing.par d + X.toCode.2.toRaw.sgn d * θ) +
        ε * (-(X.toCode.2.toRaw.sgn d * F.complexDrawing.velocity (F.complexDrawing.comp d)
          (F.complexDrawing.par d + X.toCode.2.toRaw.sgn d * θ) * Complex.I)) := by
    rw [hsgn, F.complexDrawing_comp, F.complexDrawing_par, F.complexDrawing_curve,
      F.complexDrawing_velocity]
    simp only [q, t, map_sub, map_smul, planeToComplex_leftOf, Complex.real_smul]
    ring
  refine ⟨F.mem_offDiagram_iff.2 (F.notMem_support_iff.2 ?_), funext fun i => ?_⟩
  · rw [e]; exact hε.1
  · show F.partData.partWinding i (planeToComplex q) = _
    rw [e]; exact hε.2 i

open Classical in
/-- The winding numbers of the region on the left of a free curve. -/
private def leftValue (l : Fin X.arcs.loops) :=
  if ∀ᶠ ε : ℝ in 𝓝[>] 0, F.complexDrawing.curve (F.partData.free l) 0 +
      ε * (F.complexDrawing.velocity (F.partData.free l) 0 * Complex.I) ∈
        Jordan.inside (F.partData.loopSet l)
  then F.partData.innerValue l else F.partData.outerValue l

open Classical in
/-- All along a free curve the region on its left is the same. -/
private theorem eventually_leftPoint (l : Fin X.arcs.loops) (t : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      let q := F.diagram (F.loop l).1 t + ε • leftOf (deriv (F.diagram (F.loop l).1) t)
      q ∈ F.offDiagram ∧ F.windingAt q = F.leftValue l := by
  set A := F.complexDrawing with hA
  set i := F.partData.free l with hi
  have hpos : ∀ u, 0 < (1 : ℝ) * cross (A.velocity i u) (A.velocity i u * Complex.I) :=
      fun u => by
    rw [one_mul, cross_mul_I, Complex.normSq_pos]
    exact A.velocity_ne_zero i u
  have hside : ∀ u u' : ℝ,
      (∀ᶠ ε : ℝ in 𝓝[>] 0, A.curve i u + ε * (A.velocity i u * Complex.I) ∈
        Jordan.inside (F.partData.loopSet l)) →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, A.curve i u' + ε * (A.velocity i u' * Complex.I) ∈
        Jordan.inside (F.partData.loopSet l) := fun u u' h => by
    refine A.eventually_mem_iff_of_simple (a := min u u' - 1) (b := max u u' + 1)
      (fun v _ => F.partData.isSimple_free l v) (fun S hS hsub x hx y hy hxs => ?_)
      ?_ ?_ (hpos u) (hpos u') h
    · exact Jordan.connectedComponentIn_subset_inside hxs (hS.subset_connectedComponentIn hx
        (fun z hz hzl => hsub hz (F.partData.partSet_subset_support (.inr l) hzl)) hy)
    all_goals constructor <;>
      linarith [min_le_left u u', min_le_right u u', le_max_left u u', le_max_right u u']
  filter_upwards [F.partData.eventually_partWinding_eq_ite l t (w := A.velocity i t * Complex.I)
    (by simpa using (hpos t).ne')] with ε hε
  intro q
  have e : planeToComplex q = A.curve i t + ε * (A.velocity i t * Complex.I) := by
    simp only [hA, F.complexDrawing_curve, F.complexDrawing_velocity, q, map_add, map_smul,
      planeToComplex_leftOf, Complex.real_smul]
    rfl
  refine ⟨F.mem_offDiagram_iff.2 (F.notMem_support_iff.2 (e ▸ hε.1)), ?_⟩
  show (fun j => F.partData.partWinding j (planeToComplex q)) = _
  rw [e, hε.2]
  exact if_congr ⟨hside t 0, hside 0 t⟩ rfl rfl

open Classical in
/-- The other side of a free curve from the one on its left. -/
private def otherValue (l : Fin X.arcs.loops) :=
  if F.leftValue l = F.partData.innerValue l then F.partData.outerValue l
  else F.partData.innerValue l

private theorem otherValue_ne (l : Fin X.arcs.loops) : F.otherValue l ≠ F.leftValue l := by
  classical
  unfold otherValue
  split_ifs with h
  · rw [h]; exact (F.partData.innerValue_ne_outerValue l).symm
  · exact Ne.symm h

private theorem sym2_leftValue (l : Fin X.arcs.loops) :
    s(F.leftValue l, F.otherValue l) = s(F.partData.innerValue l, F.partData.outerValue l) := by
  classical
  unfold otherValue leftValue
  split_ifs with h h' h'
  · rfl
  · exact absurd rfl h'
  · exact absurd h' (F.partData.innerValue_ne_outerValue l).symm
  · exact Sym2.eq_swap

/-- A free curve lies in the boundary of the region on its other side. -/
private theorem exists_near_otherValue (l : Fin X.arcs.loops) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z, dist z (F.complexDrawing.curve (F.partData.free l) t) < δ ∧
      z ∉ F.complexDrawing.support ∧ (fun i => F.partData.partWinding i z) = F.otherValue l := by
  classical
  unfold otherValue
  split_ifs
  · obtain ⟨z, hz, -, hoff, hv⟩ := F.partData.exists_dist_lt_partWinding_eq_outerValue l t hδ
    exact ⟨z, hz, F.notMem_support_iff.2 hoff, funext hv⟩
  · obtain ⟨z, hz, -, hoff, hv⟩ := F.partData.exists_dist_lt_partWinding_eq_innerValue l t hδ
    exact ⟨z, hz, F.notMem_support_iff.2 hoff, funext hv⟩

/-- Every region has a point. -/
private theorem exists_windingAt {v : _} (hv : v ∈ F.partData.values) :
    ∃ q ∈ F.offDiagram, F.windingAt q = v := by
  classical
  suffices ∃ z ∉ F.complexDrawing.support, (fun i => F.partData.partWinding i z) = v by
    obtain ⟨z, hz, hv⟩ := this
    have e : planeToComplex (planeHomeo.symm z) = z := planeHomeo.apply_symm_apply z
    refine ⟨planeHomeo.symm z, F.mem_offDiagram_iff.2 (by rwa [e]), ?_⟩
    show (fun i => F.partData.partWinding i (planeToComplex _)) = v
    rwa [e]
  rcases hv with rfl | (⟨d, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩
  · obtain ⟨R, hR⟩ := F.exists_radius
    obtain ⟨z, hz⟩ := NormedSpace.exists_lt_norm ℝ ℂ R
    have e : planeToComplex (planeHomeo.symm z) = z := planeHomeo.apply_symm_apply z
    obtain ⟨h1, h2⟩ := hR (planeHomeo.symm z) (by rwa [e])
    rw [F.mem_offDiagram_iff, e] at h1
    refine ⟨z, h1, ?_⟩
    show (fun i => F.partData.partWinding i z) = 0
    rw [← e]
    exact h2
  · obtain ⟨θ, hθ⟩ := (F.eventually_rightPoint d).exists
    obtain ⟨ε, h1, h2⟩ := hθ.exists
    exact ⟨_, F.mem_offDiagram_iff.1 h1, h2⟩
  · obtain ⟨z, -, -, hoff, h⟩ :=
      F.partData.exists_dist_lt_partWinding_eq_innerValue l 0 one_pos
    exact ⟨z, F.notMem_support_iff.2 hoff, funext h⟩
  · obtain ⟨z, -, -, hoff, h⟩ :=
      F.partData.exists_dist_lt_partWinding_eq_outerValue l 0 one_pos
    exact ⟨z, F.notMem_support_iff.2 hoff, funext h⟩

/-- Near a free curve one is in one of the two regions next to it. -/
private theorem eventually_near_loop (l : Fin X.arcs.loops) (t : ℝ) :
    ∀ᶠ q in 𝓝 (F.diagram (F.loop l).1 t), q ∈ F.offDiagram →
      F.windingAt q = F.leftValue l ∨ F.windingAt q = F.otherValue l := by
  classical
  have h := F.partData.eventually_nhds_partWinding_eq_ite l t
  rw [F.complexDrawing_curve] at h
  filter_upwards [planeToComplex.continuous.continuousAt.eventually h] with q hq hoff
  have hmem : F.windingAt q = F.partData.innerValue l ∨
      F.windingAt q = F.partData.outerValue l := by
    have := hq (F.notMem_partSet hoff)
    split_ifs at this
    exacts [.inl this, .inr this]
  have hpair := F.sym2_leftValue l
  rw [Sym2.eq_iff] at hpair
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> tauto

end Knot.Frame

namespace BarNatan.OrientedTangleDiagram

variable (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode)

open Knot.Frame

/-- A numbering of the regions of the drawing by the regions of the record that carries the
record to the record of the frame. -/
private def IsNumbering (g : Fin X.regions ≃ F.partData.values) : Prop :=
  (∀ x, (g (X.region x)).1 = F.partData.sideValue (dartOf x)) ∧
  (g (X.base none)).1 = 0 ∧
  (∀ l, (X.sides l).map (fun r => (g r).1) =
    s(F.partData.innerValue l, F.partData.outerValue l)) ∧
  ∀ l, (g (X.left l)).1 = F.leftValue l

private theorem relabel_zero {n : ℕ} (x : ArcEnd (Fin n) (fun _ => 4) ([] : List Bool).length) :
    TangleDiagram.relabel (Equiv.refl _) (fun _ => 0) x = x := by
  rcases x with q | ⟨c, p⟩
  · rfl
  · simp [TangleDiagram.relabel]

/-- The winding numbers of a region of the record of a frame. -/
private def regionValue (r : Fin (X.ofFrame F).regions) : F.partData.values :=
  (X.frameRegionEquiv F).symm r

private theorem regionValue_injective : Function.Injective fun r => (X.regionValue F r).1 :=
  Subtype.val_injective.comp (X.frameRegionEquiv F).symm.injective

private theorem regionValue_frameRegion {v : _} (hv : v ∈ F.partData.values) :
    (X.regionValue F (X.frameRegion F hv)).1 = v :=
  congrArg Subtype.val (Equiv.symm_apply_apply _ _)

private theorem regionValue_left (l : Fin X.arcs.loops) :
    (X.regionValue F ((X.ofFrame F).left l)).1 = F.leftValue l := by
  simp only [ofFrame, leftValue]
  split_ifs <;> exact X.regionValue_frameRegion F _

private theorem isRelabelling_iff :
    X.IsRelabelling (X.ofFrame F) (Equiv.refl _) (fun _ => 0) (Equiv.refl _) ↔
      ∃ g, X.IsNumbering F g := by
  constructor
  · rintro ⟨-, -, -, eR, hreg, hbase, hsides, hl⟩
    refine ⟨eR.trans (X.frameRegionEquiv F).symm, fun x => ?_, ?_, fun l => ?_, fun l => ?_⟩
    · refine (congrArg (fun r => (X.regionValue F r).1)
        ((congrArg (X.ofFrame F).region (relabel_zero x).symm).trans (hreg x))).symm.trans ?_
      exact X.regionValue_frameRegion F (F.partData.sideValue_mem (dartOf x))
    · exact (congrArg (fun r => (X.regionValue F r).1) hbase).symm.trans
        (X.regionValue_frameRegion F (Set.mem_insert _ _))
    · refine Eq.trans ?_ ((congrArg (Sym2.map fun r => (X.regionValue F r).1) (hsides l)).symm.trans
        (congrArg₂ (fun a b => s(a, b)) (X.regionValue_frameRegion F (F.partData.innerValue_mem l))
          (X.regionValue_frameRegion F (F.partData.outerValue_mem l))))
      rw [Sym2.map_map]
      rfl
    · exact (congrArg (fun r => (X.regionValue F r).1) (hl l)).symm.trans (X.regionValue_left F l)
  · rintro ⟨g, hreg, hbase, hsides, hl⟩
    have hg : ∀ r, (X.regionValue F ((g.trans (X.frameRegionEquiv F)) r)).1 = (g r).1 := fun r =>
      congrArg Subtype.val (Equiv.symm_apply_apply _ _)
    refine ⟨fun x => ?_, fun c => ?_, fun x => ?_, g.trans (X.frameRegionEquiv F), fun x => ?_, ?_,
      fun l => ?_, fun l => ?_⟩
    · exact (congrArg _ (relabel_zero x)).trans (relabel_zero _).symm
    · show X.oddOver c = (X.oddOver c != decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3))
      simp
    · exact congrArg _ (relabel_zero x)
    · refine (congrArg _ (relabel_zero x)).trans (X.regionValue_injective F ?_)
      exact (X.regionValue_frameRegion F (F.partData.sideValue_mem (dartOf x))).trans
        ((hg _).trans (hreg x)).symm
    · exact X.regionValue_injective F ((X.regionValue_frameRegion F (Set.mem_insert _ _)).trans
        ((hg _).trans hbase).symm)
    · apply Sym2.map.injective (X.regionValue_injective F)
      refine Eq.trans ?_ (Sym2.map_map _).symm
      refine Eq.trans ?_ (congrArg (fun f => Sym2.map f (X.sides l)) (funext hg).symm)
      exact (congrArg₂ (fun a b => s(a, b))
        (X.regionValue_frameRegion F (F.partData.innerValue_mem l))
        (X.regionValue_frameRegion F (F.partData.outerValue_mem l))).trans (hsides l).symm
    · exact X.regionValue_injective F ((X.regionValue_left F l).trans ((hg _).trans (hl l)).symm)

/-- **The records of the plane diagram of a frame** are the record of the frame with its regions
renumbered. -/
theorem isPlaneRecord_iff :
    X.IsPlaneRecord F ↔
      X.IsRelabelling (X.ofFrame F) (Equiv.refl _) (fun _ => 0) (Equiv.refl _) := by
  classical
  rw [X.isRelabelling_iff F]
  obtain ⟨R, hR⟩ := F.exists_radius
  constructor
  · rintro ⟨C, hinj, hcomp, hcov, hbase, hside, hloop⟩
    choose q hq hC using hcomp
    have hmem : ∀ r y, y ∈ C r → y ∈ F.offDiagram ∧ F.windingAt y = F.windingAt (q r) :=
      fun r y hy => by
        rw [hC] at hy
        have hy' := connectedComponentIn_subset _ _ hy
        exact ⟨hy', (F.mem_component_iff (hq r) hy').1 hy⟩
    let g₀ : Fin X.regions → F.partData.values := fun r =>
      ⟨F.windingAt (q r), F.partData.partWinding_mem_values (F.notMem_partSet (hq r))⟩
    have hg : Function.Bijective g₀ := by
      refine ⟨fun r r' h => hinj ?_, fun v => ?_⟩
      · rw [hC r, hC r', connectedComponentIn_eq
          ((F.mem_component_iff (hq r) (hq r')).2 (congrArg Subtype.val h).symm)]
      · obtain ⟨y, hy, hv⟩ := F.exists_windingAt v.2
        obtain ⟨r, hr⟩ := mem_iUnion.1 (hcov hy)
        exact ⟨r, Subtype.ext ((hmem r y hr).2.symm.trans hv)⟩
    have hleft : ∀ l, (g₀ (X.left l)).1 = F.leftValue l := fun l => by
      obtain ⟨ε, h1, h2⟩ := ((hloop l 0).1.and (F.eventually_leftPoint l 0)).exists
      exact (hmem _ _ h1).2.symm.trans h2.2
    refine ⟨Equiv.ofBijective g₀ hg, fun x => ?_, ?_, fun l => ?_, hleft⟩
    · show (g₀ (X.region x)).1 = _
      rcases x with p | ⟨c, p⟩
      · exact p.elim0
      obtain ⟨θ, h1, h2⟩ := ((hside c p).and (F.eventually_rightPoint (c, p))).exists
      obtain ⟨ε, e1, e2⟩ := (h1.and h2).exists
      exact (hmem _ _ e1).2.symm.trans e2.2
    · show (g₀ (X.base none)).1 = 0
      obtain ⟨y, hy, hyR⟩ : ∃ y ∈ C (X.base none), R < ‖planeToComplex y‖ := by
        by_contra! h
        refine hbase (((planeHomeo.isCompact_preimage).2
          (isCompact_closedBall (0 : ℂ) R)).isBounded.subset fun y hy => ?_)
        exact mem_closedBall_zero_iff.2 (h y hy)
      exact (hmem _ _ hy).2.symm.trans (hR y hyR).2
    · show (X.sides l).map (fun r => (g₀ r).1) = _
      obtain ⟨r, hr, hs, hcl⟩ := (hloop l 0).2
      obtain ⟨y, hy, hyC⟩ := mem_closure_iff_nhds.1 hcl _ (F.eventually_near_loop l 0)
      rw [hs, Sym2.map_mk, hleft l, ← F.sym2_leftValue l]
      refine congrArg (fun v => s(F.leftValue l, v)) ?_
      refine ((hmem r y hyC).2.symm.trans ?_)
      refine (hy (hmem r y hyC).1).resolve_left fun h => hr (hg.1 (Subtype.ext ?_))
      exact ((hmem r y hyC).2.symm.trans h).trans (hleft l).symm
  · rintro ⟨g, hreg, hbase, hsides, hl⟩
    let C : Fin X.regions → Set (EuclideanSpace ℝ (Fin 2)) := fun r =>
      {y | y ∈ F.offDiagram ∧ F.windingAt y = (g r).1}
    have hne : ∀ r, ∃ y, y ∈ C r := fun r => by
      obtain ⟨y, hy, hv⟩ := F.exists_windingAt (g r).2
      exact ⟨y, hy, hv⟩
    refine ⟨C, fun r r' h => g.injective (Subtype.ext ?_), fun r => ?_, fun y hy => ?_, ?_,
      fun c p => ?_, fun l t => ⟨?_, ?_⟩⟩
    · obtain ⟨y, hy⟩ := hne r
      have hy' : y ∈ C r' := h ▸ hy
      exact hy.2.symm.trans hy'.2
    · obtain ⟨y, hy, hv⟩ := hne r
      refine ⟨y, hy, Set.ext fun z => ⟨fun hz => (F.mem_component_iff hy hz.1).2
        (hz.2.trans hv.symm), fun hz => ?_⟩⟩
      have hz' := connectedComponentIn_subset _ _ hz
      exact ⟨hz', ((F.mem_component_iff hy hz').1 hz).trans hv⟩
    · exact mem_iUnion.2 ⟨g.symm ⟨_, F.partData.partWinding_mem_values (F.notMem_partSet hy)⟩,
        hy, by rw [Equiv.apply_symm_apply]⟩
    · intro hb
      have hsub : (Metric.closedBall (0 : ℂ) R)ᶜ ⊆ planeToComplex '' C (X.base none) :=
          fun z hz => by
        have e : planeToComplex (planeHomeo.symm z) = z := planeHomeo.apply_symm_apply z
        obtain ⟨h1, h2⟩ := hR (planeHomeo.symm z) (by rw [e]; simpa using hz)
        exact ⟨_, ⟨h1, h2.trans hbase.symm⟩, e⟩
      refine NormedSpace.unbounded_univ ℝ ℂ ?_
      rw [← union_compl_self (Metric.closedBall (0 : ℂ) R)]
      exact Metric.isBounded_closedBall.union
        ((planeToComplex.lipschitz.isBounded_image hb).subset hsub)
    · filter_upwards [F.eventually_rightPoint (c, p)] with θ hθ
      filter_upwards [hθ] with ε hε
      exact ⟨hε.1, hε.2.trans (hreg (Sum.inr ⟨c, p⟩)).symm⟩
    · filter_upwards [F.eventually_leftPoint l t] with ε hε
      exact ⟨hε.1, hε.2.trans (hl l).symm⟩
    · have hmemv : F.otherValue l ∈ F.partData.values := by
        unfold Knot.Frame.otherValue
        split_ifs
        exacts [F.partData.outerValue_mem l, F.partData.innerValue_mem l]
      refine ⟨g.symm ⟨_, hmemv⟩, fun h => F.otherValue_ne l ?_, ?_, ?_⟩
      · rw [← hl l, ← h, Equiv.apply_symm_apply]
      · refine Sym2.map.injective (Subtype.val_injective.comp g.injective) ?_
        show Sym2.map (fun r => (g r).1) _ = Sym2.map (fun r => (g r).1) _
        rw [hsides l, Sym2.map_mk, hl l, Equiv.apply_symm_apply, F.sym2_leftValue l]
      · rw [planeHomeo.isInducing.closure_eq_preimage_closure_image, mem_preimage,
          Metric.mem_closure_iff]
        intro δ hδ
        obtain ⟨z, hz, hoff, hv⟩ := F.exists_near_otherValue l t hδ
        have e : planeToComplex (planeHomeo.symm z) = z := planeHomeo.apply_symm_apply z
        refine ⟨z, ⟨planeHomeo.symm z, ⟨F.mem_offDiagram_iff.2 (by rwa [e]), ?_⟩, e⟩, ?_⟩
        · rw [Equiv.apply_symm_apply]
          show (fun i => F.partData.partWinding i (planeToComplex (planeHomeo.symm z))) = _
          rwa [e]
        · rw [dist_comm]
          rwa [F.complexDrawing_curve] at hz

/-- **On the right of a curve without crossings lies one region, not the one on its left.**  Of
the regions of a record that shows the plane diagram, a component of the plane that holds points
near the curve other than those on its left is on its right all along. -/
theorem eventually_rightPoint_loop {C : Fin X.regions → Set (EuclideanSpace ℝ (Fin 2))}
    (hinj : Function.Injective C)
    (hcomp : ∀ r, ∃ q ∉ ⋃ i, range (F.diagram i),
      C r = connectedComponentIn (⋃ i, range (F.diagram i))ᶜ q)
    (l : Fin X.arcs.loops) {t : ℝ} {r r' : Fin X.regions} (hne : r' ≠ r)
    (hleft : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F.diagram (F.loop l).1 t +
      ε • leftOf (deriv (F.diagram (F.loop l).1) t) ∈ C r)
    (hcl : F.diagram (F.loop l).1 t ∈ closure (C r')) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), F.diagram (F.loop l).1 t -
      ε • leftOf (deriv (F.diagram (F.loop l).1) t) ∈ C r' := by
  classical
  choose q hq hC using hcomp
  have hmem : ∀ r y, y ∈ C r → y ∈ F.offDiagram ∧ F.windingAt y = F.windingAt (q r) :=
    fun r y hy => by
      rw [hC] at hy
      have hy' := connectedComponentIn_subset _ _ hy
      exact ⟨hy', (F.mem_component_iff (hq r) hy').1 hy⟩
  have hl : F.windingAt (q r) = F.leftValue l := by
    obtain ⟨ε, h1, h2⟩ := (hleft.and (F.eventually_leftPoint l t)).exists
    exact (hmem _ _ h1).2.symm.trans h2.2
  have ho : F.windingAt (q r') = F.otherValue l := by
    obtain ⟨y, hy, hyC⟩ := mem_closure_iff_nhds.1 hcl _ (F.eventually_near_loop l t)
    refine (hmem r' y hyC).2.symm.trans ((hy (hmem r' y hyC).1).resolve_left fun h => hne ?_)
    refine hinj ?_
    rw [hC r', hC r, connectedComponentIn_eq ((F.mem_component_iff (hq r') (hq r)).2
      (hl.trans (h.symm.trans (hmem r' y hyC).2)))]
  set A := F.complexDrawing with hA
  set i := F.partData.free l with hi
  have hw : 0 < cross (A.velocity i t) (A.velocity i t * Complex.I) := by
    rw [cross_mul_I, Complex.normSq_pos]
    exact A.velocity_ne_zero i t
  have hR := F.partData.eventually_partWinding_eq_ite l t (w := -(A.velocity i t * Complex.I))
    (by rw [cross_neg_right, neg_ne_zero]; exact hw.ne')
  have hL := F.partData.eventually_partWinding_eq_ite l t (w := A.velocity i t * Complex.I) hw.ne'
  have hcov : ∀ i, (∃ d, A.comp d = i) ∨ ∃ j, F.partData.free j = i := fun i =>
    or_iff_not_imp_left.2 fun hno => F.exists_free i fun d hd => hno ⟨d, hd⟩
  have hsides := (F.partData.eq_sides_of_free hcov l hw hR hL).1
  have hLv : (if ∀ᶠ ε : ℝ in 𝓝[>] 0, A.curve i t + ε * (A.velocity i t * Complex.I) ∈
      Jordan.inside (F.partData.loopSet l) then F.partData.innerValue l
      else F.partData.outerValue l) = F.leftValue l := by
    obtain ⟨ε, h1, h2⟩ := (hL.and (F.eventually_leftPoint l t)).exists
    refine h1.2.symm.trans (Eq.trans ?_ h2.2)
    have e : planeToComplex (F.diagram (F.loop l).1 t +
        ε • leftOf (deriv (F.diagram (F.loop l).1) t)) =
          A.curve i t + ε * (A.velocity i t * Complex.I) := by
      simp only [hA, hi, F.complexDrawing_curve, F.complexDrawing_velocity, map_add, map_smul,
        planeToComplex_leftOf, Complex.real_smul]
      rfl
    show _ = fun j => F.partData.partWinding j (planeToComplex _)
    rw [e]
  rw [hLv, ← F.sym2_leftValue l, Sym2.eq_swap, Sym2.congr_right] at hsides
  filter_upwards [hR] with ε hε
  set y := F.diagram (F.loop l).1 t - ε • leftOf (deriv (F.diagram (F.loop l).1) t)
  have e : planeToComplex y = A.curve i t + ε * -(A.velocity i t * Complex.I) := by
    simp only [hA, hi, F.complexDrawing_curve, F.complexDrawing_velocity, y, map_sub, map_smul,
      planeToComplex_leftOf, Complex.real_smul]
    rw [mul_neg, ← sub_eq_add_neg]
    rfl
  have hy : y ∈ F.offDiagram := F.mem_offDiagram_iff.2 (F.notMem_support_iff.2 (e ▸ hε.1))
  rw [hC r']
  refine (F.mem_component_iff (hq r') hy).2 ?_
  rw [ho, ← hsides]
  refine Eq.trans ?_ hε.2
  show (fun j => F.partData.partWinding j (planeToComplex y)) = _
  rw [e]

/-- A record is its own renumbering. -/
private theorem isRelabelling_self (Y : OrientedTangleDiagram []) :
    Y.IsRelabelling Y (Equiv.refl _) (fun _ => 0) (Equiv.refl _) := by
  refine ⟨fun x => by rw [relabel_zero, relabel_zero], fun c => ?_,
    fun x => by rw [relabel_zero], Equiv.refl _, fun x => by rw [relabel_zero]; rfl, rfl,
    fun l => ?_, fun _ => rfl⟩
  · show Y.oddOver c = (Y.oddOver c != decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3))
    simp
  · simp

/-- The record of a frame shows the plane diagram of the frame. -/
theorem isPlaneRecord_ofFrame : (X.ofFrame F).IsPlaneRecord (X.frameOfFrame F) :=
  (isPlaneRecord_iff _ _).2 (isRelabelling_self (X.ofFrame F))

end BarNatan.OrientedTangleDiagram

end
