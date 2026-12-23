/-
The chart and the points of two graphs joined along the middle surface of a glued bordism.
-/
import Canon.Lemmas.DGGPR.Operations.Gluing.Seams
import Canon.Lemmas.CGP.GluingExists.Cover

/-!
# The chart of a joined graph

The two embeddings away from a small part of the collars at the seam, in the lowest quarter and
in the upper half, and the joints make one embedding of a neighbourhood of the joined drawing.

## Main definitions

* `DGGPR.Gluing.Seams.nhd`, `DGGPR.Gluing.Seams.chart`: the neighbourhood and the map.

## Main results

* `DGGPR.Gluing.Seams.injOn_chart`, `DGGPR.Gluing.Seams.smooth_chart`.
* `DGGPR.Gluing.Seams.support_cases`: the points of the joined drawing.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB RibbonGraphB.Diagram CategoryTheory MonoidalCategory Set Filter Manifold
open CGP (nearLevel mem_nearLevel_iff convex_nearLevel)
open CGP.GluingExists (collarPart isClosed_collarPart lowCoord highCoord lowCoord_quarter
  highCoord_squeeze preservesAt_of_area_pos area)

noncomputable section

universe v u

namespace DGGPR.Gluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S T : DecoratedSurface C}
  {W₁ : BordismB R.surface S.surface} {W₂ : BordismB S.surface T.surface}
  {X : BordismB R.surface T.surface} {j₁ : W₁.carrier → X.carrier}
  {j₂ : W₂.carrier → X.carrier} {P : CobordismGraph (S := R) (S' := S) W₁}
  {Q : CobordismGraph (S := S) (S' := T) W₂}

namespace Seams

variable (A : Seams j₁ j₂ P Q)

/-- The segment of a moving point. -/
def core (i : ↥S.marks) (z : ℝ) : ℝ × ℝ × ℝ :=
  ((A.path i z).1, (A.path i z).2, z)

/-- The first neighbourhood in the lowest quarter, less a small part of the collar. -/
def lowDom : Set (ℝ × ℝ × ℝ) :=
  {x | lowCoord x ∈ P.nhd ∩ openCube ∧
    ∀ h, P.chart h (lowCoord x) ∉ collarPart W₁.outCollar A.width}

/-- The second neighbourhood in the upper half, less a small part of the collar. -/
def highDom : Set (ℝ × ℝ × ℝ) :=
  {x | highCoord x ∈ Q.nhd ∩ openCube ∧
    ∀ h, Q.chart h (highCoord x) ∉ collarPart W₂.inCollar A.width}

/-- The neighbourhood of the joined drawing. -/
def nhd : Set (ℝ × ℝ × ℝ) :=
  A.lowDom ∪ A.highDom ∪ ⋃ i, (A.joint i).dom

/-- A neighbourhood with a point has a glued bordism with a point. -/
theorem nonempty_carrier (h : A.nhd.Nonempty) : Nonempty X.carrier := by
  obtain ⟨x, (hx | hx) | hx⟩ := h
  · exact ⟨j₁ (P.chart ⟨_, hx.1.1⟩ x)⟩
  · exact ⟨j₂ (Q.chart ⟨_, hx.1.1⟩ x)⟩
  · obtain ⟨i, -⟩ := mem_iUnion.1 hx
    exact ⟨(A.joint i).map x⟩

open Classical in
/-- The embedding of the neighbourhood. -/
def chart (h : A.nhd.Nonempty) (x : ℝ × ℝ × ℝ) : X.carrier :=
  if hx : x ∈ A.lowDom then j₁ (P.chart ⟨_, hx.1.1⟩ (lowCoord x))
  else if hx : x ∈ A.highDom then j₂ (Q.chart ⟨_, hx.1.1⟩ (highCoord x))
  else if hx : ∃ i, x ∈ (A.joint i).dom then (A.joint hx.choose).map x
  else Classical.choice (A.nonempty_carrier h)

theorem lt_of_mem_lowDom {x : ℝ × ℝ × ℝ} (hx : x ∈ A.lowDom) : x.2.2 < 1 / 4 := by
  have : 4 * x.2.2 < 1 := hx.1.2.2.2
  linarith

theorem lt_of_mem_highDom {x : ℝ × ℝ × ℝ} (hx : x ∈ A.highDom) : 1 / 2 < x.2.2 := by
  have : 0 < 2 * x.2.2 - 1 := hx.1.2.2.1
  linarith

theorem chart_low (h : A.nhd.Nonempty) (h' : P.nhd.Nonempty) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ A.lowDom) : A.chart h x = j₁ (P.chart h' (lowCoord x)) :=
  dif_pos hx

theorem chart_high (h : A.nhd.Nonempty) (h' : Q.nhd.Nonempty) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ A.highDom) : A.chart h x = j₂ (Q.chart h' (highCoord x)) := by
  have hn : x ∉ A.lowDom := fun h0 => by
    linarith [A.lt_of_mem_lowDom h0, A.lt_of_mem_highDom hx]
  rw [chart, dif_neg hn, dif_pos hx]

/-- A point of a joint in the lowest quarter below the redrawn part is a point of the first
neighbourhood. -/
theorem mem_lowDom_of_joint {i : ↥S.marks} {x : ℝ × ℝ × ℝ} (hx : x ∈ (A.joint i).dom)
    (hz : (A.joint i).level x.2.2 < -A.width) : x ∈ A.lowDom :=
  have h := (A.joint i).map_eq_left A.width_pos.le hx ((A.joint i).lt_of_level_lt x hx hz)
    (Or.inl hz)
  ⟨h.2.1, fun _ => h.2.2⟩

/-- A point of a joint in the upper half above the redrawn part is a point of the second
neighbourhood. -/
theorem mem_highDom_of_joint {i : ↥S.marks} {x : ℝ × ℝ × ℝ} (hx : x ∈ (A.joint i).dom)
    (hz : A.width < (A.joint i).level x.2.2) : x ∈ A.highDom :=
  have h := (A.joint i).map_eq_right A.width_pos.le hx ((A.joint i).lt_of_lt_level x hx hz)
    (Or.inl hz)
  ⟨h.2.1, fun _ => h.2.2⟩

theorem chart_joint (h : A.nhd.Nonempty) {i : ↥S.marks} {x : ℝ × ℝ × ℝ}
    (hx : x ∈ (A.joint i).dom) : A.chart h x = (A.joint i).map x := by
  by_cases h₁ : x ∈ A.lowDom
  · rw [A.chart_low h (A.lowNonempty i) h₁]
    exact ((A.joint i).map_eq_left A.width_pos.le hx (A.lt_of_mem_lowDom h₁)
      (Or.inr (h₁.2 _))).1.symm
  by_cases h₂ : x ∈ A.highDom
  · rw [A.chart_high h (A.highNonempty i) h₂]
    exact ((A.joint i).map_eq_right A.width_pos.le hx (A.lt_of_mem_highDom h₂)
      (Or.inr (h₂.2 _))).1.symm
  have h₃ : ∃ j, x ∈ (A.joint j).dom := ⟨i, hx⟩
  rw [chart, dif_neg h₁, dif_neg h₂, dif_pos h₃]
  obtain e : h₃.choose = i := by
    by_contra hne
    exact Set.disjoint_left.1 (A.disjoint_region hne) ((A.joint _).dom_subset h₃.choose_spec).1
      ((A.joint i).dom_subset hx).1
  generalize h₃.choose = k at e
  subst e
  rfl

/-- The three sorts of points of the neighbourhood. -/
theorem mem_cases {x : ℝ × ℝ × ℝ} (hx : x ∈ A.nhd) :
    x ∈ A.lowDom ∨ x ∈ A.highDom ∨
      ∃ i, x ∈ (A.joint i).dom ∧ |(A.joint i).level x.2.2| ≤ A.width := by
  rcases hx with (hx | hx) | hx
  · exact Or.inl hx
  · exact Or.inr (Or.inl hx)
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  rcases lt_or_ge ((A.joint i).level x.2.2) (-A.width) with h | h
  · exact Or.inl (A.mem_lowDom_of_joint hi h)
  rcases lt_or_ge A.width ((A.joint i).level x.2.2) with h' | h'
  · exact Or.inr (Or.inl (A.mem_highDom_of_joint hi h'))
  exact Or.inr (Or.inr ⟨i, hi, abs_le.2 ⟨h, h'⟩⟩)

theorem isOpen_lowDom : IsOpen A.lowDom := by
  by_cases h : P.nhd.Nonempty
  · have hc : Continuous (lowCoord : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) := by unfold lowCoord; fun_prop
    have e : A.lowDom = lowCoord ⁻¹' ((P.nhd ∩ openCube) ∩
        P.chart h ⁻¹' (collarPart W₁.outCollar A.width)ᶜ) :=
      Set.ext fun x => ⟨fun hx => ⟨hx.1, hx.2 h⟩, fun hx => ⟨hx.1, fun _ => hx.2⟩⟩
    rw [e]
    exact (((P.contMDiffOn_chart h).continuousOn.mono inter_subset_left).isOpen_inter_preimage
      (P.isOpen_nhd.inter isOpen_openCube) (isClosed_collarPart
        W₁.isLocalDiffeomorph_outCollar.contMDiff.continuous _).isOpen_compl).preimage hc
  · rw [show A.lowDom = ∅ from eq_empty_of_forall_notMem fun x hx => h ⟨_, hx.1.1⟩]
    exact isOpen_empty

theorem isOpen_highDom : IsOpen A.highDom := by
  by_cases h : Q.nhd.Nonempty
  · have hc : Continuous (highCoord : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) := by unfold highCoord; fun_prop
    have e : A.highDom = highCoord ⁻¹' ((Q.nhd ∩ openCube) ∩
        Q.chart h ⁻¹' (collarPart W₂.inCollar A.width)ᶜ) :=
      Set.ext fun x => ⟨fun hx => ⟨hx.1, hx.2 h⟩, fun hx => ⟨hx.1, fun _ => hx.2⟩⟩
    rw [e]
    exact (((Q.contMDiffOn_chart h).continuousOn.mono inter_subset_left).isOpen_inter_preimage
      (Q.isOpen_nhd.inter isOpen_openCube) (isClosed_collarPart
        W₂.isLocalDiffeomorph_inCollar.contMDiff.continuous _).isOpen_compl).preimage hc
  · rw [show A.highDom = ∅ from eq_empty_of_forall_notMem fun x hx => h ⟨_, hx.1.1⟩]
    exact isOpen_empty

theorem isOpen_nhd : IsOpen A.nhd :=
  (A.isOpen_lowDom.union A.isOpen_highDom).union (isOpen_iUnion fun i => (A.joint i).isOpen_dom)

variable (hg : BordismB.IsGluing W₁ W₂ X j₁ j₂)
include hg

/-- Off the redrawn part the first piece does not meet the bicollar near the seam. -/
theorem ne_bicollar_left {w : W₁.carrier} (hw : w ∉ collarPart W₁.outCollar A.width) {s : ℝ}
    (hs : |s| ≤ A.width) (y : S.surface.carrier) : j₁ w ≠ bicollar W₁ W₂ j₁ j₂ (s, y) := by
  intro e
  have hs0 : s ≤ 0 := (hg.bicollar_mem_range_left_iff (s, y)).1 ⟨w, e⟩
  rw [bicollar_of_nonpos hs0] at e
  refine hw ⟨_, ?_, (hg.injective_left e).symm⟩
  show halfLineCoord (halfLineMk (-s)) ≤ A.width
  rw [halfLineCoord_mk_of_nonneg (by linarith)]
  linarith [(abs_le.1 hs).1]

/-- Off the redrawn part the second piece does not meet the bicollar near the seam. -/
theorem ne_bicollar_right {w : W₂.carrier} (hw : w ∉ collarPart W₂.inCollar A.width) {s : ℝ}
    (hs : |s| ≤ A.width) (y : S.surface.carrier) : j₂ w ≠ bicollar W₁ W₂ j₁ j₂ (s, y) := by
  intro e
  have hs0 : 0 ≤ s := (hg.bicollar_mem_range_right_iff (s, y)).1 ⟨w, e⟩
  rw [hg.bicollar_of_nonneg hs0] at e
  refine hw ⟨_, ?_, (hg.injective_right e).symm⟩
  show halfLineCoord (halfLineMk s) ≤ A.width
  rw [halfLineCoord_mk_of_nonneg hs0]
  linarith [(abs_le.1 hs).2]

/-- Off the redrawn parts the two pieces do not meet. -/
theorem ne_left_right {w : W₁.carrier} (hw : w ∉ collarPart W₁.outCollar A.width)
    (w' : W₂.carrier) : j₁ w ≠ j₂ w' := fun e => by
  obtain ⟨y, hy, -⟩ := (hg.eq_iff _ _).1 e
  refine hw ⟨_, ?_, hy.symm⟩
  show halfLineCoord (halfLineMk 0) ≤ A.width
  rw [halfLineCoord_mk_of_nonneg le_rfl]
  exact A.width_pos.le

/-- **The map is injective.** -/
theorem injOn_chart (h : A.nhd.Nonempty) : InjOn (A.chart h) A.nhd := by
  intro x hx y hy e
  rcases A.mem_cases hx with h₁ | h₁ | ⟨i, h₁, hi⟩ <;>
    rcases A.mem_cases hy with h₂ | h₂ | ⟨k, h₂, hk⟩
  · rw [A.chart_low h ⟨_, h₁.1.1⟩ h₁, A.chart_low h ⟨_, h₁.1.1⟩ h₂] at e
    have e' := P.injOn_chart _ h₁.1.1 h₂.1.1 (hg.injective_left e)
    simp only [lowCoord, Prod.mk.injEq, mul_eq_mul_left_iff] at e'
    exact Prod.ext e'.1 (Prod.ext e'.2.1 (e'.2.2.resolve_right (by norm_num)))
  · rw [A.chart_low h ⟨_, h₁.1.1⟩ h₁, A.chart_high h ⟨_, h₂.1.1⟩ h₂] at e
    exact absurd e (A.ne_left_right hg (h₁.2 _) _)
  · rw [A.chart_low h ⟨_, h₁.1.1⟩ h₁, A.chart_joint h h₂] at e
    exact absurd e (A.ne_bicollar_left hg (h₁.2 _) hk _)
  · rw [A.chart_high h ⟨_, h₁.1.1⟩ h₁, A.chart_low h ⟨_, h₂.1.1⟩ h₂] at e
    exact absurd e.symm (A.ne_left_right hg (h₂.2 _) _)
  · rw [A.chart_high h ⟨_, h₁.1.1⟩ h₁, A.chart_high h ⟨_, h₁.1.1⟩ h₂] at e
    have e' := Q.injOn_chart _ h₁.1.1 h₂.1.1 (hg.injective_right e)
    simp only [highCoord, Prod.mk.injEq] at e'
    exact Prod.ext e'.1 (Prod.ext e'.2.1 (by linarith [e'.2.2]))
  · rw [A.chart_high h ⟨_, h₁.1.1⟩ h₁, A.chart_joint h h₂] at e
    exact absurd e (A.ne_bicollar_right hg (h₁.2 _) hk _)
  · rw [A.chart_low h ⟨_, h₂.1.1⟩ h₂, A.chart_joint h h₁] at e
    exact absurd e.symm (A.ne_bicollar_left hg (h₂.2 _) hi _)
  · rw [A.chart_high h ⟨_, h₂.1.1⟩ h₂, A.chart_joint h h₁] at e
    exact absurd e.symm (A.ne_bicollar_right hg (h₂.2 _) hi _)
  · rw [A.chart_joint h h₁, A.chart_joint h h₂] at e
    obtain rfl : i = k := by
      by_contra hne
      refine Set.disjoint_left.1 (A.disjoint_spot hne) ((A.joint i).coord_mem x h₁).2 ?_
      have e' : (A.lowGerm i).map ((A.joint i).coord x) = (A.lowGerm k).map ((A.joint k).coord y) :=
        congrArg Prod.snd (hg.injective_bicollar e)
      exact e' ▸ ((A.joint k).coord_mem y h₂).2
    exact (A.joint i).injOn h₁ h₂ e

/-- Near each point the map is smooth and preserves orientation. -/
theorem smooth_chart (h : A.nhd.Nonempty) {x : ℝ × ℝ × ℝ} (hx : x ∈ A.nhd) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (A.chart h) x ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt X.orientation
        (A.chart h) x := by
  rcases hx with (hx | hx) | hx
  · have h' : P.nhd.Nonempty := ⟨_, hx.1.1⟩
    have hn : P.chart h' (lowCoord x) ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := by
      rw [BordismB.IsGluing.mem_outSeam_iff]
      rintro ⟨y, hy⟩
      exact P.chart_ne_outEnd h' hx.1.1 y hy
    have hev : A.chart h =ᶠ[𝓝 x] (j₁ ∘ P.chart h') ∘ lowCoord :=
      eventually_of_mem (A.isOpen_lowDom.mem_nhds hx) fun y hy => A.chart_low h h' hy
    have hd : HasFDerivAt lowCoord _ x :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp x (hasFDerivAt_snd (𝕜 := ℝ))).prodMk
        ((hasFDerivAt_snd.comp x (hasFDerivAt_snd (𝕜 := ℝ))).const_mul 4))
    have hcd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ lowCoord x :=
      (show ContDiff ℝ ∞ lowCoord by unfold lowCoord; fun_prop).contMDiff.contMDiffAt
    have hP := (P.contMDiffOn_chart h').contMDiffAt (P.isOpen_nhd.mem_nhds hx.1.1)
    have hj := hg.isLocalDiffeomorphAt_left _ hn
    refine ⟨((hj.contMDiffAt.comp _ hP).comp x hcd).congr_of_eventuallyEq hev,
      Manifold.Orientation.PreservesAt.congr_of_eventuallyEq (Manifold.Orientation.PreservesAt.comp
        (((hg.preservesAt_left _ hn).comp (P.preservesAt_chart h' _ hx.1.1)
          (hj.mdifferentiableAt (by simp)) (hP.mdifferentiableAt (by simp))))
        (preservesAt_of_area_pos (A₁ := (1, 0)) (A₂ := (0, 1)) ?_ ?_ (by simp [area]) ?_)
        ((hj.contMDiffAt.comp _ hP).mdifferentiableAt (by simp))
        (hcd.mdifferentiableAt (by simp))) hev.symm⟩ <;>
      simp [hd.fderiv]
  · have h' : Q.nhd.Nonempty := ⟨_, hx.1.1⟩
    have hn : Q.chart h' (highCoord x) ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := by
      rw [BordismB.IsGluing.mem_inSeam_iff]
      rintro ⟨y, hy⟩
      exact Q.chart_ne_inEnd h' hx.1.1 y hy
    have hev : A.chart h =ᶠ[𝓝 x] (j₂ ∘ Q.chart h') ∘ highCoord :=
      eventually_of_mem (A.isOpen_highDom.mem_nhds hx) fun y hy => A.chart_high h h' hy
    have hd : HasFDerivAt highCoord _ x :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp x (hasFDerivAt_snd (𝕜 := ℝ))).prodMk
        (((hasFDerivAt_snd.comp x (hasFDerivAt_snd (𝕜 := ℝ))).const_mul 2).sub_const 1))
    have hcd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ highCoord x :=
      (show ContDiff ℝ ∞ highCoord by unfold highCoord; fun_prop).contMDiff.contMDiffAt
    have hQ := (Q.contMDiffOn_chart h').contMDiffAt (Q.isOpen_nhd.mem_nhds hx.1.1)
    have hj := hg.isLocalDiffeomorphAt_right _ hn
    refine ⟨((hj.contMDiffAt.comp _ hQ).comp x hcd).congr_of_eventuallyEq hev,
      Manifold.Orientation.PreservesAt.congr_of_eventuallyEq (Manifold.Orientation.PreservesAt.comp
        (((hg.preservesAt_right _ hn).comp (Q.preservesAt_chart h' _ hx.1.1)
          (hj.mdifferentiableAt (by simp)) (hQ.mdifferentiableAt (by simp))))
        (preservesAt_of_area_pos (A₁ := (1, 0)) (A₂ := (0, 1)) ?_ ?_ (by simp [area]) ?_)
        ((hj.contMDiffAt.comp _ hQ).mdifferentiableAt (by simp))
        (hcd.mdifferentiableAt (by simp))) hev.symm⟩ <;>
      simp [hd.fderiv]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    have hev : A.chart h =ᶠ[𝓝 x] (A.joint i).map :=
      eventually_of_mem ((A.joint i).isOpen_dom.mem_nhds hi) fun y hy => A.chart_joint h hy
    exact ⟨((A.joint i).smooth x hi).1.contMDiffAt.congr_of_eventuallyEq hev,
      Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ((A.joint i).smooth x hi).2 hev.symm⟩

end Seams

namespace FaceGerm

variable {F : ClosedOrientedManifold 2} {Y : Type}
  {c : EuclideanHalfSpace 1 × F.carrier → Y} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → Y}
  {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- At the top face the collar parameter decreases with the height. -/
theorem strictAntiOn_height (G : FaceGerm c N φ true a p) :
    StrictAntiOn G.height (nearLevel true G.width) :=
  strictAntiOn_of_deriv_neg (convex_nearLevel _ _) G.contDiffOn_height.continuousOn fun z hz => by
    simpa [outward] using G.height_deriv z (interior_subset hz)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- At the bottom face the collar parameter increases with the height. -/
theorem strictMonoOn_height (G : FaceGerm c N φ false a p) :
    StrictMonoOn G.height (nearLevel false G.width) :=
  strictMonoOn_of_deriv_pos (convex_nearLevel _ _) G.contDiffOn_height.continuousOn fun z hz => by
    simpa [outward] using G.height_deriv z (interior_subset hz)

end FaceGerm

namespace Seams

variable (A : Seams j₁ j₂ P Q) (i : ↥S.marks)

theorem core_of_le {z : ℝ} (hz : z ≤ 1 / 4) :
    A.core i z = ((A.lowEnd i).1.1, (A.lowEnd i).1.2, z) := by
  rw [core, (A.path_low i z hz).1]

theorem core_of_ge {z : ℝ} (hz : 1 / 2 ≤ z) :
    A.core i z = ((A.highEnd i).1.1, (A.highEnd i).1.2, z) := by
  rw [core, (A.path_high i z hz).1]

theorem quarter_eq_core {z : ℝ} (hz : z ≤ 1) :
    quarter ((A.lowEnd i).1.1, (A.lowEnd i).1.2, z) = A.core i (z / 4) :=
  (A.core_of_le i (by linarith)).symm

theorem squeeze_eq_core {z : ℝ} (hz : 0 ≤ z) :
    squeeze true ((A.highEnd i).1.1, (A.highEnd i).1.2, z) = A.core i ((1 + z) / 2) :=
  (A.core_of_ge i (show (1 / 2 : ℝ) ≤ (1 + z) / 2 by linarith)).symm

/-- The lower end of a segment is in the product end below, at the parameter of the bicollar. -/
theorem lo_spec : 4 * (A.joint i).lo ∈ nearLevel true (A.lowGerm i).width ∧
    (A.joint i).level (A.joint i).lo = -(A.lowGerm i).height (4 * (A.joint i).lo) := by
  have h := (A.joint i).low _ ((A.joint i).core_mem _ ⟨le_rfl,
    ((A.joint i).lo_lt.trans (by norm_num)).le.trans (A.joint i).lt_hi.le⟩) (A.joint i).lo_lt
  exact ⟨h.1, h.2.2 (Or.inl (A.joint i).level_lo)⟩

/-- The upper end of a segment is in the product end above, at the parameter of the bicollar. -/
theorem hi_spec : 2 * (A.joint i).hi - 1 ∈ nearLevel false (A.highGerm i).width ∧
    (A.joint i).level (A.joint i).hi = (A.highGerm i).height (2 * (A.joint i).hi - 1) := by
  have h := (A.joint i).high _ ((A.joint i).core_mem _
    ⟨((A.joint i).lo_lt.trans (by norm_num)).le.trans (A.joint i).lt_hi.le, le_rfl⟩)
    (A.joint i).lt_hi
  exact ⟨h.1, h.2.2.2 (Or.inl (A.joint i).level_hi)⟩

/-- The bicollar parameter takes on a segment every value between those at its ends. -/
theorem exists_level_eq {s : ℝ}
    (hs : s ∈ Icc ((A.joint i).level (A.joint i).lo) ((A.joint i).level (A.joint i).hi)) :
    ∃ z ∈ Icc (A.joint i).lo (A.joint i).hi, (A.joint i).level z = s :=
  intermediate_value_Icc (((A.joint i).lo_lt.trans (by norm_num)).le.trans (A.joint i).lt_hi.le)
    (A.joint i).contDiff_level.continuous.continuousOn hs

/-- **The points of the first drawing near the seam.** -/
theorem low_cases {y : ℝ × ℝ × ℝ} (hy : y ∈ P.diagram.support ∩ openCube) :
    quarter y ∈ A.lowDom ∨ ∃ i, ∃ z ∈ nearLevel true (A.lowGerm i).width,
      (A.lowGerm i).height z ≤ A.width ∧ y = ((A.lowEnd i).1.1, (A.lowEnd i).1.2, z) ∧
        (A.joint i).lo < z / 4 := by
  by_cases h : ∀ h, P.chart h y ∉ collarPart W₁.outCollar A.width
  · exact Or.inl ⟨by rw [lowCoord_quarter]; exact ⟨P.support_subset_nhd hy, hy.2⟩,
      by rw [lowCoord_quarter]; exact h⟩
  push Not at h
  obtain ⟨h, q, hq, e⟩ := h
  obtain ⟨i, hi⟩ := A.near_low h y hy q hq e.symm
  obtain ⟨u, v⟩ := q
  obtain rfl : v = i.1.pt := hi
  have hu : 0 < halfLineCoord u := by
    refine lt_of_le_of_ne (halfLineCoord_nonneg u) fun h0 => ?_
    refine P.chart_ne_outEnd h (P.support_subset_nhd hy) i.1.pt ?_
    rw [← e, ← halfLineMk_coord u, ← h0]
  obtain ⟨z₁, hz₁, hz₁'⟩ := (A.good_lowGerm i).1
  obtain ⟨z, hz, hzu⟩ := (A.lowGerm i).exists_height_eq hz₁ hu (le_trans hq hz₁'.le)
  obtain ⟨hm, hc⟩ := (A.lowGerm i).product _ (A.lowGerm i).mem_dom z hz
  rw [hzu, (A.lowGerm i).map_eq, halfLineMk_coord] at hc
  refine Or.inr ⟨i, z, hz, hzu ▸ hq, P.injOn_chart h (P.support_subset_nhd hy) hm
    (e.symm.trans hc.symm), ?_⟩
  by_contra hlo
  obtain ⟨h4, hl⟩ := A.lo_spec i
  have := ((A.lowGerm i).strictAntiOn_height.le_iff_ge h4 hz).2 (by linarith [not_lt.1 hlo])
  linarith [(A.joint i).level_lo, show halfLineCoord u ≤ A.width from hq]

/-- **The points of the second drawing near the seam.** -/
theorem high_cases {y : ℝ × ℝ × ℝ} (hy : y ∈ Q.diagram.support ∩ openCube) :
    squeeze true y ∈ A.highDom ∨ ∃ i, ∃ z ∈ nearLevel false (A.highGerm i).width,
      (A.highGerm i).height z ≤ A.width ∧ y = ((A.highEnd i).1.1, (A.highEnd i).1.2, z) ∧
        (1 + z) / 2 < (A.joint i).hi := by
  by_cases h : ∀ h, Q.chart h y ∉ collarPart W₂.inCollar A.width
  · exact Or.inl ⟨by rw [highCoord_squeeze]; exact ⟨Q.support_subset_nhd hy, hy.2⟩,
      by rw [highCoord_squeeze]; exact h⟩
  push Not at h
  obtain ⟨h, q, hq, e⟩ := h
  obtain ⟨i, hi⟩ := A.near_high h y hy q hq e.symm
  obtain ⟨u, v⟩ := q
  obtain rfl : v = i.1.pt := hi
  have hu : 0 < halfLineCoord u := by
    refine lt_of_le_of_ne (halfLineCoord_nonneg u) fun h0 => ?_
    refine Q.chart_ne_inEnd h (Q.support_subset_nhd hy) i.1.pt ?_
    rw [← e, ← halfLineMk_coord u, ← h0]
  obtain ⟨z₁, hz₁, hz₁'⟩ := (A.good_highGerm i).1
  obtain ⟨z, hz, hzu⟩ := (A.highGerm i).exists_height_eq hz₁ hu (le_trans hq hz₁'.le)
  obtain ⟨hm, hc⟩ := (A.highGerm i).product _ (A.highGerm i).mem_dom z hz
  rw [hzu, (A.highGerm i).map_eq, halfLineMk_coord] at hc
  refine Or.inr ⟨i, z, hz, hzu ▸ hq, Q.injOn_chart h (Q.support_subset_nhd hy) hm
    (e.symm.trans hc.symm), ?_⟩
  by_contra hlo
  obtain ⟨h4, hl⟩ := A.hi_spec i
  have := ((A.highGerm i).strictMonoOn_height.le_iff_le h4 hz).2 (by linarith [not_lt.1 hlo])
  linarith [(A.joint i).level_hi, show halfLineCoord u ≤ A.width from hq]

/-- The points of the joined drawing. -/
theorem mem_support_iff {x : ℝ × ℝ × ℝ} : x ∈ A.drawing.support ↔
    (∃ y ∈ P.diagram.support, quarter y = x) ∨
      (∃ i, ∃ t ∈ Icc (1 / 4 : ℝ) (1 / 2), A.core i t = x) ∨
      ∃ y ∈ Q.diagram.support, squeeze true y = x := by
  simp only [Diagram.support_eq_figure, A.figure_fst, A.figure_snd, image_union, image_image,
    mem_union, mem_image, mem_iUnion, mem_range, exists_prop]
  constructor
  · rintro (((⟨w, hw, e⟩ | ⟨_, ⟨i, t, ht, a, -, b, -, c, rfl⟩, e⟩) | ⟨w, hw, e⟩) |
      ⟨_, (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩), q, e⟩)
    exacts [Or.inl ⟨w.1, Or.inl ⟨w, hw, rfl⟩, e⟩, Or.inr (Or.inl ⟨i, t, ht, e⟩),
      Or.inr (Or.inr ⟨w.1, Or.inl ⟨w, hw, rfl⟩, e⟩),
      Or.inl ⟨w.1 q, Or.inr ⟨w, hw, q, rfl⟩, e⟩,
      Or.inr (Or.inr ⟨w.1 q, Or.inr ⟨w, hw, q, rfl⟩, e⟩)]
  · rintro (⟨y, ⟨w, hw, rfl⟩ | ⟨w, hw, q, rfl⟩, e⟩ | ⟨i, t, ht, e⟩ |
      ⟨y, ⟨w, hw, rfl⟩ | ⟨w, hw, q, rfl⟩, e⟩)
    exacts [Or.inl (Or.inl (Or.inl ⟨w, hw, e⟩)), Or.inr ⟨_, Or.inl ⟨w, hw, rfl⟩, q, e⟩,
      Or.inl (Or.inl (Or.inr ⟨_, ⟨i, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩, e⟩)),
      Or.inl (Or.inr ⟨w, hw, e⟩), Or.inr ⟨_, Or.inr ⟨w, hw, rfl⟩, q, e⟩]

/-- **The points of the joined drawing in the cube.** -/
theorem support_cases {x : ℝ × ℝ × ℝ} (hx : x ∈ A.drawing.support ∩ openCube) :
    (∃ y ∈ P.diagram.support ∩ openCube, quarter y = x ∧ x ∈ A.lowDom) ∨
      (∃ y ∈ Q.diagram.support ∩ openCube, squeeze true y = x ∧ x ∈ A.highDom) ∨
      ∃ i, ∃ z ∈ Icc (A.joint i).lo (A.joint i).hi, A.core i z = x := by
  rcases A.mem_support_iff.1 hx.1 with ⟨y, hy, rfl⟩ | ⟨i, t, ht, rfl⟩ | ⟨y, hy, rfl⟩
  · rcases mem_openCube_or_face P.diagram hy with hc | ⟨top, a, ha, rfl⟩
    · rcases A.low_cases ⟨hy, hc⟩ with h | ⟨i, z, hz, -, rfl, hlo⟩
      · exact Or.inl ⟨y, ⟨hy, hc⟩, rfl, h⟩
      · exact Or.inr (Or.inr ⟨i, z / 4, ⟨hlo.le, by
          linarith [(A.joint i).lt_hi, hz.1.2]⟩, (A.quarter_eq_core i hz.1.2.le).symm⟩)
    · cases top
      · exact absurd hx.2.2.1 (by simp [quarter, level])
      · obtain ⟨i, rfl⟩ : a ∈ range A.lowEnd := A.range_lowEnd ▸ ha
        exact Or.inr (Or.inr ⟨i, 1 / 4, ⟨(A.joint i).lo_lt.le, by
          linarith [(A.joint i).lt_hi]⟩, (A.quarter_eq_core i le_rfl).symm⟩)
  · exact Or.inr (Or.inr ⟨i, t, ⟨(A.joint i).lo_lt.le.trans ht.1,
      ht.2.trans (A.joint i).lt_hi.le⟩, rfl⟩)
  · rcases mem_openCube_or_face Q.diagram hy with hc | ⟨top, a, ha, rfl⟩
    · rcases A.high_cases ⟨hy, hc⟩ with h | ⟨i, z, hz, -, rfl, hlo⟩
      · exact Or.inr (Or.inl ⟨y, ⟨hy, hc⟩, rfl, h⟩)
      · exact Or.inr (Or.inr ⟨i, (1 + z) / 2, ⟨by
          linarith [(A.joint i).lo_lt, hz.1.1], hlo.le⟩, (A.squeeze_eq_core i hz.1.1.le).symm⟩)
    · cases top
      · obtain ⟨i, rfl⟩ : a ∈ range A.highEnd := A.range_highEnd ▸ ha
        exact Or.inr (Or.inr ⟨i, (1 + 0) / 2, ⟨by
          linarith [(A.joint i).lo_lt], by linarith [(A.joint i).lt_hi]⟩,
          (A.squeeze_eq_core i le_rfl).symm⟩)
      · exact absurd hx.2.2.2 (by simp [squeeze, level])

/-- **The neighbourhood contains the drawing in the cube.** -/
theorem support_subset_nhd : A.drawing.support ∩ openCube ⊆ A.nhd := by
  intro x hx
  rcases A.support_cases hx with ⟨y, -, -, h⟩ | ⟨y, -, -, h⟩ | ⟨i, z, hz, rfl⟩
  exacts [Or.inl (Or.inl h), Or.inl (Or.inr h),
    Or.inr (mem_iUnion.2 ⟨i, (A.joint i).core_mem z hz⟩)]

end Seams

end DGGPR.Gluing

end
