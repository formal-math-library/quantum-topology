/-
Ribbon graphs in two bordisms as one ribbon graph in their disjoint union.
-/
import Canon.Lemmas.CGP.EmptyUnion
import Canon.Lemmas.CGP.Union.Drawing

/-!
# Ribbon graphs in a disjoint union of two bordisms

Ribbon graphs in two bordisms between decorated surfaces form a ribbon graph in the disjoint
union of the bordisms: the two drawings are shrunk by a factor `δ` into the two halves of the
cube, and the embedding is the one of the first graph below the line `y = 1 / 2` and the one of
the second above it.

## Main definitions

* `CGP.CobordismGraph.juxtapose`: the ribbon graph in the disjoint union.

## Main results

* `CGP.CobordismGraph.support_juxtapose`: its points are those of the two graphs.
* `CGP.CobordismGraph.figure_juxtapose_fst`, `figure_juxtapose_snd`: its figure is the union of
  the two figures.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Set Filter

noncomputable section

namespace CGP

variable {r : ℕ}

/-- A product with a collar over a marked point of a surface is a product with the collar of a
disjoint union over the same marked point, seen in the disjoint union of the surfaces. -/
theorem IsProductEnd.sumInl {F F' : ClosedOrientedManifold 2} {X X' : Type*}
    {c : EuclideanHalfSpace 1 × F.carrier → X} (c₂ : EuclideanHalfSpace 1 × F'.carrier → X')
    {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X} {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool} {p : MarkedPoint r F}
    (h : IsProductEnd c N φ top a p) :
    IsProductEnd (Manifold.sumCollar c c₂) N (Sum.inl ∘ φ) top a
      (p.inl : MarkedPoint r (F.sum F')) := by
  obtain ⟨hc, hs, g, k, U, δ, hU, haU, hδ, hk, hk', hlim, hg, hdg, hφ⟩ := h
  refine ⟨hc, hs, Sum.inl ∘ g, k, U, δ, hU, haU, hδ, hk, hk', hlim, congrArg Sum.inl hg, ?_,
    fun q hq u hu => ⟨(hφ q hq u hu).1, congrArg Sum.inl (hφ q hq u hu).2⟩⟩
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2)
      ((Sum.inl : F.carrier → F.carrier ⊕ F'.carrier) ∘ g) a.1 =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 := Manifold.mfderiv_inl_comp g a.1
  exact (congrArg (fun L => L a.2.1) h1).trans hdg

/-- A product with a collar near a point of a face of the cube is a product with the collar
near the point moved by a block, for a map which on the moved set is the given map moved. -/
theorem IsProductEnd.move {F : ClosedOrientedManifold 2} {X : Type*}
    {c : EuclideanHalfSpace 1 × F.carrier → X} {N N' : Set (ℝ × ℝ × ℝ)} {φ φ' : ℝ × ℝ × ℝ → X}
    {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool} {p : MarkedPoint r F}
    (h : IsProductEnd c N φ top a p) {m : Block} (hm : m.det ≠ 0) (ha : a.1 ∈ openSquare)
    (hN : ∀ w ∈ N, (w.1, w.2.1) ∈ openSquare →
      Block.tube (fun _ => m) w ∈ N' ∧ φ' (Block.tube (fun _ => m) w) = φ w) :
    IsProductEnd c N' φ' top (m.app a.1, m.lin a.2.1, a.2.2) p := by
  obtain ⟨hc, hs, g, k, U, δ, hU, haU, hδ, hk, hk', hlim, hg, hdg, hφ⟩ := h
  have hcont : Continuous m.inv.app :=
    continuous_iff_continuousAt.2 fun x => (Block.hasFDerivAt_app m.inv x).continuousAt
  refine ⟨hc, hs, g ∘ m.inv.app, k, m.inv.app ⁻¹' (U ∩ openSquare), δ,
    (hU.inter (isOpen_Ioo.prod isOpen_Ioo)).preimage hcont, ?_, hδ, hk, hk', hlim, ?_, ?_, ?_⟩
  · show m.inv.app (m.app a.1) ∈ U ∩ openSquare
    rw [Block.app_inv_app hm]
    exact ⟨haU, ha⟩
  · show g (m.inv.app (m.app a.1)) = p.pt
    rw [Block.app_inv_app hm]
    exact hg
  · have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 := by
      by_contra hnd
      refine p.vec_ne_zero (neg_eq_zero.1 ?_)
      exact hdg.symm.trans (congrArg (fun L => L a.2.1) (mfderiv_zero_of_not_mdifferentiableAt hnd))
    have happ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) m.inv.app (m.app a.1) :=
      (Block.hasFDerivAt_app m.inv _).differentiableAt.mdifferentiableAt
    have hx : m.inv.app (m.app a.1) = a.1 := Block.app_inv_app hm _
    have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓡 2) (m.app a.1)
      (show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (m.inv.app (m.app a.1)) from hx.symm ▸ hgd)
      happ
    refine (congrArg (fun L => L (m.lin a.2.1)) h1).trans ?_
    show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (m.inv.app (m.app a.1))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) m.inv.app (m.app a.1) (m.lin a.2.1)) = -p.vec
    rw [mfderiv_eq_fderiv]
    refine (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (m.inv.app (m.app a.1)))
      (Block.fderiv_app m.inv _ _)).trans ?_
    rw [Block.lin_inv_lin hm, hx]
    exact hdg
  · intro q hq u hu
    obtain ⟨hmem, heq⟩ := hφ _ hq.1 u hu
    have h1 := hN _ hmem hq.2
    have e : Block.tube (fun _ => m) ((m.inv.app q).1, (m.inv.app q).2, k u) =
        (q.1, q.2, k u) := by
      simp only [Block.tube, Prod.mk.eta, Block.app_app_inv hm]
    rw [e] at h1
    exact ⟨h1.1, h1.2.trans heq⟩

namespace CobordismGraph

variable [NeZero r] {S₁ S₁' S₂ S₂' : DecoratedSurface r}
  {W₁ : BordismB S₁.surface S₁'.surface} {W₂ : BordismB S₂.surface S₂'.surface}
  (T₁ : CobordismGraph (S := S₁) (S' := S₁') W₁) (T₂ : CobordismGraph (S := S₂) (S' := S₂') W₂)
  (δ : ℝ)

/-- The part of space below the line `y = 1 / 2` which comes from the domain of the first
graph by the shrinking. -/
def lowNhd : Set (ℝ × ℝ × ℝ) :=
  {q | q.2.1 < 1 / 2 ∧ Block.tube (fun _ => (Block.shrinkLow δ).inv) q ∈ T₁.nhd}

/-- The part of space above the line `y = 1 / 2` which comes from the domain of the second
graph by the shrinking. -/
def highNhd : Set (ℝ × ℝ × ℝ) :=
  {q | 1 / 2 < q.2.1 ∧ Block.tube (fun _ => (Block.shrinkHigh δ).inv) q ∈ T₂.nhd}

theorem isOpen_lowNhd : IsOpen (T₁.lowNhd δ) :=
  (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).inter
    (T₁.isOpen_nhd.preimage (Block.contDiff_tube_const _).continuous)

theorem isOpen_highNhd : IsOpen (T₂.highNhd δ) :=
  (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
    (T₂.isOpen_nhd.preimage (Block.contDiff_tube_const _).continuous)

theorem notMem_lowNhd_of_mem_highNhd {q : ℝ × ℝ × ℝ} (h : q ∈ T₂.highNhd δ) :
    q ∉ T₁.lowNhd δ := fun h' => lt_asymm h.1 h'.1

open Classical in
/-- The embedding of the juxtaposition of two graphs: the embedding of the first graph below
the line `y = 1 / 2`, that of the second above it. -/
def juxtaposeChart (h : (T₁.lowNhd δ ∪ T₂.highNhd δ).Nonempty) (q : ℝ × ℝ × ℝ) :
    (W₁.sum W₂).carrier :=
  if hq : q ∈ T₁.lowNhd δ then
    Sum.inl (T₁.chart ⟨_, hq.2⟩ (Block.tube (fun _ => (Block.shrinkLow δ).inv) q))
  else if hq' : q ∈ T₂.highNhd δ then
    Sum.inr (T₂.chart ⟨_, hq'.2⟩ (Block.tube (fun _ => (Block.shrinkHigh δ).inv) q))
  else @Classical.arbitrary (W₁.sum W₂).carrier (by
    obtain ⟨w, hw | hw⟩ := h
    · exact ⟨Sum.inl (T₁.chart ⟨_, hw.2⟩ w)⟩
    · exact ⟨Sum.inr (T₂.chart ⟨_, hw.2⟩ w)⟩)

variable {δ} (h : (T₁.lowNhd δ ∪ T₂.highNhd δ).Nonempty)

theorem juxtaposeChart_of_low {q : ℝ × ℝ × ℝ} (hq : q ∈ T₁.lowNhd δ) (h₁ : T₁.nhd.Nonempty) :
    T₁.juxtaposeChart T₂ δ h q =
      Sum.inl (T₁.chart h₁ (Block.tube (fun _ => (Block.shrinkLow δ).inv) q)) :=
  dif_pos hq

theorem juxtaposeChart_of_high {q : ℝ × ℝ × ℝ} (hq : q ∈ T₂.highNhd δ) (h₂ : T₂.nhd.Nonempty) :
    T₁.juxtaposeChart T₂ δ h q =
      Sum.inr (T₂.chart h₂ (Block.tube (fun _ => (Block.shrinkHigh δ).inv) q)) :=
  (dif_neg (T₁.notMem_lowNhd_of_mem_highNhd T₂ δ hq)).trans (dif_pos hq)

variable (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
include hδ

theorem tube_mem_lowNhd {w : ℝ × ℝ × ℝ} (hw : w ∈ T₁.nhd) (hy : δ * w.2.1 < 1 / 4) :
    Block.tube (fun _ => Block.shrinkLow δ) w ∈ T₁.lowNhd δ := by
  refine ⟨?_, ?_⟩
  · rw [Block.tube_shrinkLow_snd]
    linarith
  · rwa [Block.tube_inv_tube (P := fun _ => Block.shrinkLow δ)
      (fun _ => (Block.det_shrinkLow_pos hδ).ne')]

theorem tube_mem_highNhd {w : ℝ × ℝ × ℝ} (hw : w ∈ T₂.nhd) (hy : -(1 / 4) < δ * w.2.1) :
    Block.tube (fun _ => Block.shrinkHigh δ) w ∈ T₂.highNhd δ := by
  refine ⟨?_, ?_⟩
  · rw [Block.tube_shrinkHigh_snd]
    linarith
  · rwa [Block.tube_inv_tube (P := fun _ => Block.shrinkHigh δ)
      (fun _ => (Block.det_shrinkHigh_pos hδ).ne')]

theorem juxtaposeChart_tube_low {w : ℝ × ℝ × ℝ} (hw : w ∈ T₁.nhd) (hy : δ * w.2.1 < 1 / 4)
    (h₁ : T₁.nhd.Nonempty) :
    T₁.juxtaposeChart T₂ δ h (Block.tube (fun _ => Block.shrinkLow δ) w) =
      Sum.inl (T₁.chart h₁ w) := by
  rw [T₁.juxtaposeChart_of_low T₂ h (T₁.tube_mem_lowNhd hδ hw hy) h₁,
    Block.tube_inv_tube (P := fun _ => Block.shrinkLow δ)
      (fun _ => (Block.det_shrinkLow_pos hδ).ne')]

theorem juxtaposeChart_tube_high {w : ℝ × ℝ × ℝ} (hw : w ∈ T₂.nhd) (hy : -(1 / 4) < δ * w.2.1)
    (h₂ : T₂.nhd.Nonempty) :
    T₁.juxtaposeChart T₂ δ h (Block.tube (fun _ => Block.shrinkHigh δ) w) =
      Sum.inr (T₂.chart h₂ w) := by
  rw [T₁.juxtaposeChart_of_high T₂ h (T₂.tube_mem_highNhd hδ hw hy) h₂,
    Block.tube_inv_tube (P := fun _ => Block.shrinkHigh δ)
      (fun _ => (Block.det_shrinkHigh_pos hδ).ne')]

omit hδ

/-- Over the open square the shrinking into the lower half stays below the line `y = 1 / 2`. -/
theorem mul_lt_of_mem_openSquare (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8)) {w : ℝ × ℝ × ℝ}
    (hw : (w.1, w.2.1) ∈ openSquare) : δ * w.2.1 < 1 / 4 ∧ -(1 / 4) < δ * w.2.1 := by
  obtain ⟨-, h3, h4⟩ := hw
  constructor <;> nlinarith [hδ.1, hδ.2]

omit h in
/-- At a point of the lower part the embedding of a juxtaposition is near the point the
embedding of the first graph after the shrinking is undone. -/
theorem juxtaposeChart_eventuallyEq_low (h : (T₁.lowNhd δ ∪ T₂.highNhd δ).Nonempty)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ T₁.lowNhd δ) (h₁ : T₁.nhd.Nonempty) :
    (fun x => (Sum.inl (T₁.chart h₁ (Block.tube (fun _ => (Block.shrinkLow δ).inv) x)) :
      (W₁.sum W₂).carrier)) =ᶠ[𝓝 q] T₁.juxtaposeChart T₂ δ h := by
  filter_upwards [(T₁.isOpen_lowNhd δ).mem_nhds hq] with x hx
  exact (T₁.juxtaposeChart_of_low T₂ h hx h₁).symm

omit h in
/-- At a point of the upper part the embedding of a juxtaposition is near the point the
embedding of the second graph after the shrinking is undone. -/
theorem juxtaposeChart_eventuallyEq_high (h : (T₁.lowNhd δ ∪ T₂.highNhd δ).Nonempty)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ T₂.highNhd δ) (h₂ : T₂.nhd.Nonempty) :
    (fun x => (Sum.inr (T₂.chart h₂ (Block.tube (fun _ => (Block.shrinkHigh δ).inv) x)) :
      (W₁.sum W₂).carrier)) =ᶠ[𝓝 q] T₁.juxtaposeChart T₂ δ h := by
  filter_upwards [(T₂.isOpen_highNhd δ).mem_nhds hq] with x hx
  exact (T₁.juxtaposeChart_of_high T₂ h hx h₂).symm

theorem contMDiffAt_juxtaposeChart {q : ℝ × ℝ × ℝ}
    (hq : q ∈ T₁.lowNhd δ ∪ T₂.highNhd δ) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (T₁.juxtaposeChart T₂ δ h) q := by
  rcases hq with hq | hq
  · refine ContMDiffAt.congr_of_eventuallyEq ?_
      (T₁.juxtaposeChart_eventuallyEq_low T₂ h hq ⟨_, hq.2⟩).symm
    exact ContMDiff.inl.contMDiffAt.comp q (((T₁.contMDiffOn_chart _).contMDiffAt
      (T₁.isOpen_nhd.mem_nhds hq.2)).comp q (Block.contDiff_tube_const _).contMDiff.contMDiffAt)
  · refine ContMDiffAt.congr_of_eventuallyEq ?_
      (T₁.juxtaposeChart_eventuallyEq_high T₂ h hq ⟨_, hq.2⟩).symm
    exact ContMDiff.inr.contMDiffAt.comp q (((T₂.contMDiffOn_chart _).contMDiffAt
      (T₂.isOpen_nhd.mem_nhds hq.2)).comp q (Block.contDiff_tube_const _).contMDiff.contMDiffAt)

include hδ

theorem det_inv_shrinkLow_pos : 0 < (Block.shrinkLow δ).inv.det := by
  rw [Block.det_inv (Block.det_shrinkLow_pos hδ).ne']
  exact inv_pos.2 (Block.det_shrinkLow_pos hδ)

theorem det_inv_shrinkHigh_pos : 0 < (Block.shrinkHigh δ).inv.det := by
  rw [Block.det_inv (Block.det_shrinkHigh_pos hδ).ne']
  exact inv_pos.2 (Block.det_shrinkHigh_pos hδ)

theorem injOn_juxtaposeChart :
    InjOn (T₁.juxtaposeChart T₂ δ h) (T₁.lowNhd δ ∪ T₂.highNhd δ) := by
  rintro q (hq | hq) q' (hq' | hq') e
  · rw [T₁.juxtaposeChart_of_low T₂ h hq ⟨_, hq.2⟩,
      T₁.juxtaposeChart_of_low T₂ h hq' ⟨_, hq.2⟩] at e
    exact Block.tube_const_injective (det_inv_shrinkLow_pos hδ).ne'
      (T₁.injOn_chart _ hq.2 hq'.2 (Sum.inl_injective e))
  · rw [T₁.juxtaposeChart_of_low T₂ h hq ⟨_, hq.2⟩,
      T₁.juxtaposeChart_of_high T₂ h hq' ⟨_, hq'.2⟩] at e
    exact (Sum.inl_ne_inr e).elim
  · rw [T₁.juxtaposeChart_of_high T₂ h hq ⟨_, hq.2⟩,
      T₁.juxtaposeChart_of_low T₂ h hq' ⟨_, hq'.2⟩] at e
    exact (Sum.inr_ne_inl e).elim
  · rw [T₁.juxtaposeChart_of_high T₂ h hq ⟨_, hq.2⟩,
      T₁.juxtaposeChart_of_high T₂ h hq' ⟨_, hq.2⟩] at e
    exact Block.tube_const_injective (det_inv_shrinkHigh_pos hδ).ne'
      (T₂.injOn_chart _ hq.2 hq'.2 (Sum.inr_injective e))

theorem preservesAt_juxtaposeChart {q : ℝ × ℝ × ℝ}
    (hq : q ∈ T₁.lowNhd δ ∪ T₂.highNhd δ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (W₁.sum W₂).orientation (T₁.juxtaposeChart T₂ δ h) q := by
  rcases hq with hq | hq
  · refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_
      (T₁.juxtaposeChart_eventuallyEq_low T₂ h hq ⟨_, hq.2⟩)
    refine (Manifold.Orientation.preservesAt_inl_comp_iff _ _ _
      (T₁.chart ⟨_, hq.2⟩ ∘ Block.tube fun _ => (Block.shrinkLow δ).inv) q).2 ?_
    exact Manifold.Orientation.PreservesAt.comp (T₁.preservesAt_chart _ _ hq.2)
      (Block.preservesAt_tube_const (det_inv_shrinkLow_pos hδ) q)
      (((T₁.contMDiffOn_chart _).contMDiffAt (T₁.isOpen_nhd.mem_nhds hq.2)).mdifferentiableAt
        (by simp))
      (Block.hasFDerivAt_tube_const _ q).differentiableAt.mdifferentiableAt
  · refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_
      (T₁.juxtaposeChart_eventuallyEq_high T₂ h hq ⟨_, hq.2⟩)
    refine (Manifold.Orientation.preservesAt_inr_comp_iff _ _ _
      (T₂.chart ⟨_, hq.2⟩ ∘ Block.tube fun _ => (Block.shrinkHigh δ).inv) q).2 ?_
    exact Manifold.Orientation.PreservesAt.comp (T₂.preservesAt_chart _ _ hq.2)
      (Block.preservesAt_tube_const (det_inv_shrinkHigh_pos hδ) q)
      (((T₂.contMDiffOn_chart _).contMDiffAt (T₂.isOpen_nhd.mem_nhds hq.2)).mdifferentiableAt
        (by simp))
      (Block.hasFDerivAt_tube_const _ q).differentiableAt.mdifferentiableAt

omit h

omit [NeZero r] in
/-- The marks of the two graphs on a face, shrunk into the two halves of the square, are at
distinct positions. -/
theorem moveBy_fst_ne (A A' : Boundary (WeightModuleB r)) :
    ∀ a ∈ (A.moveBy (Block.shrinkLow δ) (Block.det_shrinkLow_pos hδ)
        (Block.shrinkLow_mem_openSquare hδ)).pts,
      ∀ b ∈ (A'.moveBy (Block.shrinkHigh δ) (Block.det_shrinkHigh_pos hδ)
        (Block.shrinkHigh_mem_openSquare hδ)).pts, a.1 ≠ b.1 := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
  have e2 : ((Block.shrinkLow δ).app a.1).2 = ((Block.shrinkHigh δ).app b.1).2 :=
    congrArg Prod.snd e
  linarith [Block.shrinkLow_snd_lt hδ (A.mem_openSquare a ha),
    Block.lt_shrinkHigh_snd hδ (A'.mem_openSquare b hb)]

/-- The two drawings, shrunk into the two halves of the cube, have no point in common. -/
theorem disjoint_support_moveBy :
    Disjoint (T₁.diagram.moveBy (Block.shrinkLow δ) (Block.det_shrinkLow_pos hδ)
        (Block.shrinkLow_mem_openSquare hδ)).support
      (T₂.diagram.moveBy (Block.shrinkHigh δ) (Block.det_shrinkHigh_pos hδ)
        (Block.shrinkHigh_mem_openSquare hδ)).support := by
  refine disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨p, hp, rfl⟩ := Diagram.exists_of_mem_support_moveBy _ _ _ _ hx
  obtain ⟨q, hq, e⟩ := Diagram.exists_of_mem_support_moveBy _ _ _ _ hx'
  have e2 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) e
  simp only [Block.tube_shrinkLow_snd, Block.tube_shrinkHigh_snd] at e2
  linarith [(mul_lt_of_mem_openSquare hδ (T₁.diagram.fst_mem_openSquare_of_mem_support hp)).1,
    (mul_lt_of_mem_openSquare hδ (T₂.diagram.fst_mem_openSquare_of_mem_support hq)).2]

/-- A product with a collar of the first bordism gives a product with the collar of the disjoint
union at the shrunk point. -/
theorem exists_move_low {F F' : ClosedOrientedManifold 2}
    {c : EuclideanHalfSpace 1 × F.carrier → W₁.carrier} {top : Bool}
    (h₁ : T₁.nhd.Nonempty) {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool}
    {p : MarkedPoint r F} (hprod : IsProductEnd c T₁.nhd (T₁.chart h₁) top a p)
    (ha : a.1 ∈ openSquare) (c₂ : EuclideanHalfSpace 1 × F'.carrier → W₂.carrier) :
    ∃ h : (T₁.lowNhd δ ∪ T₂.highNhd δ).Nonempty,
      IsProductEnd (Manifold.sumCollar c c₂) (T₁.lowNhd δ ∪ T₂.highNhd δ)
        (T₁.juxtaposeChart T₂ δ h) top
        ((Block.shrinkLow δ).app a.1, (Block.shrinkLow δ).lin a.2.1, a.2.2)
        (p.inl : MarkedPoint r (F.sum F')) := by
  have hne : (T₁.lowNhd δ ∪ T₂.highNhd δ).Nonempty := by
    obtain ⟨-, -, g, k, U, ε, -, haU, hε, -, -, -, -, -, hφ⟩ := hprod
    have hmem := (hφ a.1 haU (ε / 2) ⟨half_pos hε, half_lt_self hε⟩).1
    exact ⟨_, Or.inl (T₁.tube_mem_lowNhd hδ hmem
      (mul_lt_of_mem_openSquare (w := (a.1.1, a.1.2, k (ε / 2))) hδ ha).1)⟩
  refine ⟨hne, (hprod.sumInl c₂).move (Block.det_shrinkLow_pos hδ).ne' ha fun w hw hsq => ?_⟩
  have hy := (mul_lt_of_mem_openSquare hδ hsq).1
  exact ⟨Or.inl (T₁.tube_mem_lowNhd hδ hw hy), T₁.juxtaposeChart_tube_low T₂ hne hδ hw hy h₁⟩

/-- A product with a collar of the second bordism gives a product with the collar of the
disjoint union at the shrunk point. -/
theorem exists_move_high {F F' : ClosedOrientedManifold 2}
    {c : EuclideanHalfSpace 1 × F'.carrier → W₂.carrier} {top : Bool}
    (h₂ : T₂.nhd.Nonempty) {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool}
    {p : MarkedPoint r F'} (hprod : IsProductEnd c T₂.nhd (T₂.chart h₂) top a p)
    (ha : a.1 ∈ openSquare) (c₁ : EuclideanHalfSpace 1 × F.carrier → W₁.carrier) :
    ∃ h : (T₁.lowNhd δ ∪ T₂.highNhd δ).Nonempty,
      IsProductEnd (Manifold.sumCollar c₁ c) (T₁.lowNhd δ ∪ T₂.highNhd δ)
        (T₁.juxtaposeChart T₂ δ h) top
        ((Block.shrinkHigh δ).app a.1, (Block.shrinkHigh δ).lin a.2.1, a.2.2)
        (p.inr : MarkedPoint r (F.sum F')) := by
  have hne : (T₁.lowNhd δ ∪ T₂.highNhd δ).Nonempty := by
    obtain ⟨-, -, g, k, U, ε, -, haU, hε, -, -, -, -, -, hφ⟩ := hprod
    have hmem := (hφ a.1 haU (ε / 2) ⟨half_pos hε, half_lt_self hε⟩).1
    exact ⟨_, Or.inr (T₂.tube_mem_highNhd hδ hmem
      (mul_lt_of_mem_openSquare (w := (a.1.1, a.1.2, k (ε / 2))) hδ ha).2)⟩
  refine ⟨hne, (hprod.sumInr c₁).move (Block.det_shrinkHigh_pos hδ).ne' ha fun w hw hsq => ?_⟩
  have hy := (mul_lt_of_mem_openSquare hδ hsq).2
  exact ⟨Or.inr (T₂.tube_mem_highNhd hδ hw hy),
    T₁.juxtaposeChart_tube_high T₂ hne hδ hw hy h₂⟩

/-- Ribbon graphs in two bordisms as one ribbon graph in the disjoint union of the bordisms:
the two drawings are shrunk by the factor `δ` into the two halves of the cube. -/
def juxtapose : CobordismGraph (S := S₁.sum S₂) (S' := S₁'.sum S₂') (W₁.sum W₂) where
  bottom := Boundary.union _ _ (moveBy_fst_ne hδ T₁.bottom T₂.bottom)
  top := Boundary.union _ _ (moveBy_fst_ne hδ T₁.top T₂.top)
  diagram := (T₁.diagram.moveBy (Block.shrinkLow δ) (Block.det_shrinkLow_pos hδ)
      (Block.shrinkLow_mem_openSquare hδ)).union
    (T₂.diagram.moveBy (Block.shrinkHigh δ) (Block.det_shrinkHigh_pos hδ)
      (Block.shrinkHigh_mem_openSquare hδ)) (T₁.disjoint_support_moveBy T₂ hδ)
    (Boundary.union_pts _ _ _) (Boundary.union_pts _ _ _)
  nhd := T₁.lowNhd δ ∪ T₂.highNhd δ
  chart h := T₁.juxtaposeChart T₂ δ h
  isOpen_nhd := (T₁.isOpen_lowNhd δ).union (T₂.isOpen_highNhd δ)
  support_subset_nhd := by
    rintro x ⟨hx, hcube⟩
    rw [Diagram.support_union, Diagram.support_moveBy, Diagram.support_moveBy] at hx
    rcases hx with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · have hsq := T₁.diagram.fst_mem_openSquare_of_mem_support hw
      exact Or.inl (T₁.tube_mem_lowNhd hδ (T₁.support_subset_nhd ⟨hw, hsq, hcube.2⟩)
        (mul_lt_of_mem_openSquare hδ hsq).1)
    · have hsq := T₂.diagram.fst_mem_openSquare_of_mem_support hw
      exact Or.inr (T₂.tube_mem_highNhd hδ (T₂.support_subset_nhd ⟨hw, hsq, hcube.2⟩)
        (mul_lt_of_mem_openSquare hδ hsq).2)
  contMDiffOn_chart h _ hq := (T₁.contMDiffAt_juxtaposeChart T₂ h hq).contMDiffWithinAt
  injOn_chart h := T₁.injOn_juxtaposeChart T₂ h hδ
  preservesAt_chart h _ hq := T₁.preservesAt_juxtaposeChart T₂ h hδ hq
  bottom_end := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · obtain ⟨p, hp, h₁, hprod⟩ := T₁.bottom_end a ha
      exact ⟨p.inl, Or.inl ⟨p, hp, rfl⟩,
        exists_move_low T₁ T₂ hδ h₁ hprod (T₁.bottom.mem_openSquare a ha) W₂.inCollar⟩
    · obtain ⟨p, hp, h₂, hprod⟩ := T₂.bottom_end a ha
      exact ⟨p.inr, Or.inr ⟨p, hp, rfl⟩,
        exists_move_high T₁ T₂ hδ h₂ hprod (T₂.bottom.mem_openSquare a ha) W₁.inCollar⟩
  marks_bottom := by
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨a, ha, h₁, hprod⟩ := T₁.marks_bottom p hp
      exact ⟨_, Or.inl ⟨a, ha, rfl⟩,
        exists_move_low T₁ T₂ hδ h₁ hprod (T₁.bottom.mem_openSquare a ha) W₂.inCollar⟩
    · obtain ⟨a, ha, h₂, hprod⟩ := T₂.marks_bottom p hp
      exact ⟨_, Or.inr ⟨a, ha, rfl⟩,
        exists_move_high T₁ T₂ hδ h₂ hprod (T₂.bottom.mem_openSquare a ha) W₁.inCollar⟩
  top_end := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · obtain ⟨p, hp, h₁, hprod⟩ := T₁.top_end a ha
      exact ⟨p.inl, Or.inl ⟨p, hp, rfl⟩,
        exists_move_low T₁ T₂ hδ h₁ hprod (T₁.top.mem_openSquare a ha) W₂.outCollar⟩
    · obtain ⟨p, hp, h₂, hprod⟩ := T₂.top_end a ha
      exact ⟨p.inr, Or.inr ⟨p, hp, rfl⟩,
        exists_move_high T₁ T₂ hδ h₂ hprod (T₂.top.mem_openSquare a ha) W₁.outCollar⟩
  marks_top := by
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨a, ha, h₁, hprod⟩ := T₁.marks_top p hp
      exact ⟨_, Or.inl ⟨a, ha, rfl⟩,
        exists_move_low T₁ T₂ hδ h₁ hprod (T₁.top.mem_openSquare a ha) W₂.outCollar⟩
    · obtain ⟨a, ha, h₂, hprod⟩ := T₂.marks_top p hp
      exact ⟨_, Or.inr ⟨a, ha, rfl⟩,
        exists_move_high T₁ T₂ hδ h₂ hprod (T₂.top.mem_openSquare a ha) W₁.outCollar⟩

end CobordismGraph

end CGP
