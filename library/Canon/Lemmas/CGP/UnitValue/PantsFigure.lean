/-
The graph of the pants over two unit balls, read in the unit ball.
-/
import Canon.Lemmas.CGP.FigureSeam
import Canon.Lemmas.CGP.RelabelIn
import Canon.Lemmas.CGP.UnionGluing
import Canon.Lemmas.CGP.UnitBall.CoBall
import Canon.Lemmas.CGP.UnitValue.PantsBall
import Canon.Lemmas.CGP.UnitValue.SpaceBand

/-!
# The pants over two unit balls, as a figure in the unit ball

At an odd level a composite of the pants with two unit balls, carried into a model of the unit
ball by the gluing of `CGP.UnitValue.exists_isGluing_pants`, has the band of the unit ball on the
diameter, a small square above it as its only coupon, and the zero class.

## Main definitions and results

* `CGP.UnitValue.smallSquare`: the square.
* `CGP.UnitValue.exists_isBordismEquiv_figure_eq`: the composite in the unit ball.
* `CGP.UnitValue.cohomologyClass_eq_zero_of_pants`: its class and its weight are zero.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory
  MonoidalCategory Set

noncomputable section

namespace AlgebraicTopology

/-- The winding class of the value zero relative to a totally disconnected set is zero. -/
theorem windingClassOn_zero (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] {A : Type}
    [AddCommGroup A] [Module R A] (ℓ : C(X, Circle)) (T : Set X) (hT : IsTotallyDisconnected T) :
    windingClassOn R ℓ T hT (0 : A) = 0 := by
  have h : circleCochain A (0 : A) = 0 :=
    funext fun e => (windingHom_apply A 0 _).trans (smul_zero _)
  refine (congrArg Submodule.Quotient.mk (Subtype.ext ?_)).trans (Submodule.Quotient.mk_zero _)
  exact (congrArg (singularCochainMap R A 1 ℓ) h).trans (map_zero _)

end AlgebraicTopology

namespace CGP.UnitValue

variable {r : ℕ}

/-- The square `[-1, 1] × {0} × [2, 3]` at a sixteenth of its size. -/
def smallSquare (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((2 * q.1 - 1) / 16, 0, (2 + q.2) / 16)

/-- The four points of the axis at the seam, as first coordinates. -/
def seamPoints : Set ℝ :=
  {-3 / 16, -1 / 16, 1 / 16, 3 / 16}

variable {ψ : ℝ → ℝ}

/-- The shrinking carries the square of the pants onto the small square. -/
theorem IsProfile.shrink_square (h : IsProfile ψ) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    shrink ψ (-1 + 2 * q.1, 0, 2 + q.2) = smallSquare q := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  change 0 ≤ q.1 at h1
  change q.1 ≤ 1 at h2
  change 0 ≤ q.2 at h3
  change q.2 ≤ 1 at h4
  rw [h.shrink_of_le ((radius_le_iff (by norm_num)).2 (by simp only; nlinarith)), smallSquare]
  simp
  constructor <;> ring

/-- A point of the axis carried by the shrinking. -/
theorem IsProfile.shrink_axis_of_abs_le (h : IsProfile ψ) {x : ℝ} (hx : |x| ≤ 33 / 10) :
    shrink ψ (x, 0, 0) = (x / 16, 0, 0) := by
  rw [h.shrink_axis_eq, h.shrinkAxis_of_abs_le hx]

/-- The shrinking keeps off the axis what is off the axis. -/
theorem IsProfile.shrink_mem_axis_iff (h : IsProfile ψ) (p : ℝ × ℝ × ℝ) :
    (shrink ψ p).2.1 = 0 ∧ (shrink ψ p).2.2 = 0 ↔ p.2.1 = 0 ∧ p.2.2 = 0 := by
  obtain ⟨c, hc, he⟩ := h.exists_shrink_eq_smul p
  simp [he, hc.ne']

/-- The shrinking after a translation along the axis carries a band onto a band. -/
theorem IsProfile.image_axisBand_translate (h : IsProfile ψ) (c : ℝ) (I : Set ℝ) :
    moveVectors (fun p => shrink ψ (p + (c, 0, 0))) '' axisBand r I =
      axisBand r (shrinkAxis ψ '' ((fun x => x + c) '' I)) := by
  rw [image_image]
  refine image_axisBand (g := fun x => shrinkAxis ψ (x + c)) (fun x => ?_) (fun x => ?_)
    (fun x => ?_) I
  · simp only [Prod.mk_add_mk, add_zero, h.shrink_axis_eq]
  · rw [fderiv_comp_add_right]
    simpa using (h.fderiv_shrink_axis (x + c)).1
  · rw [fderiv_comp_add_right]
    simpa using (h.fderiv_shrink_axis (x + c)).2

/-- The differential of the map of a model of the ball is injective. -/
theorem injective_mfderiv_ι (B : UnitBall.Model) (w : B.W.carrier) :
    Function.Injective (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι w) := by
  obtain ⟨L, hL, -⟩ := B.isSpaceModel.2.2.2 w
  have e : ⇑L = ⇑(mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι w) := funext hL
  exact e ▸ L.injective

/-- Off the ends, a point of the first bordism of a sum is off the ends of the sum. -/
theorem inl_notMem_outCollar {M N M' N' : ClosedOrientedManifold 2} {W : BordismB M N}
    {W' : BordismB M' N'} {w : W.carrier} (hw : w ∉ W.outCollar '' {p | p.1.1 0 = 0}) :
    (Sum.inl w : (W.sum W').carrier) ∉ (W.sum W').outCollar '' {p | p.1.1 0 = 0} := by
  rintro ⟨⟨u, x | x⟩, hu, he⟩
  · exact hw ⟨(u, x), hu, Sum.inl_injective he⟩
  · exact Sum.inl_ne_inr he.symm

/-- Off the ends, a point of the second bordism of a sum is off the ends of the sum. -/
theorem inr_notMem_outCollar {M N M' N' : ClosedOrientedManifold 2} {W : BordismB M N}
    {W' : BordismB M' N'} {w : W'.carrier} (hw : w ∉ W'.outCollar '' {p | p.1.1 0 = 0}) :
    (Sum.inr w : (W.sum W').carrier) ∉ (W.sum W').outCollar '' {p | p.1.1 0 = 0} := by
  rintro ⟨⟨u, x | x⟩, hu, he⟩
  · exact Sum.inl_ne_inr he
  · exact hw ⟨(u, x), hu, Sum.inr_injective he⟩

/-! ### The three pieces in space -/

section Pieces

variable [NeZero r] {B B' : UnitBall.Model} {P : Pants.Model} {jl jr : B.W.carrier → B'.W.carrier}
  {a₂ : P.W.carrier → B'.W.carrier}

/-- The points of the three graphs in the unit ball are those of the axis and of the small
square. -/
theorem mem_image_support_iff (h : IsProfile ψ)
    (hl : ∀ w, B'.ι (jl w) = shrink ψ (B.ι w + (-2, 0, 0)))
    (hrt : ∀ w, B'.ι (jr w) = shrink ψ (B.ι w + (2, 0, 0)))
    (hP : ∀ w, B'.ι (a₂ w) = shrink ψ (P.ι w))
    (hcov : range jl ∪ range jr ∪ range a₂ = univ) (w : B'.W.carrier) :
    w ∈ jl '' (B.graph r).support ∪ jr '' (B.graph r).support ∪ a₂ '' (P.graph r).support ↔
      ((B'.ι w).2.1 = 0 ∧ (B'.ι w).2.2 = 0) ∨ B'.ι w ∈ smallSquare '' unitSquare := by
  obtain ⟨-, -, hBrange, -⟩ := B.isSpaceModel
  have hball : ∀ x, (B.ι x).1 ^ 2 + (B.ι x).2.1 ^ 2 + (B.ι x).2.2 ^ 2 ≤ 1 := fun x => by
    have hx : B.ι x ∈ range B.ι := mem_range_self x
    rw [hBrange] at hx
    exact hx
  have hoff : ∀ (x : B.W.carrier) (c : ℝ),
      shrink ψ (B.ι x + (c, 0, 0)) ∉ smallSquare '' unitSquare := fun x c ⟨q, hq, he⟩ => by
    rw [← h.shrink_square hq] at he
    have e := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (h.injective_shrink he)
    simp only [Prod.snd_add, add_zero] at e
    have := hq.2.1
    nlinarith [hball x, sq_nonneg (B.ι x).1, sq_nonneg (B.ι x).2.1]
  constructor
  · rintro ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
    · rw [hl, h.shrink_mem_axis_iff]
      simpa using Or.inl ((B.mem_support_graph_iff x).1 hx)
    · rw [hrt, h.shrink_mem_axis_iff]
      simpa using Or.inl ((B.mem_support_graph_iff x).1 hx)
    · rw [hP, h.shrink_mem_axis_iff]
      rcases (P.mem_support_graph_iff x).1 hx with hx | ⟨h0, h1, h2, h3⟩
      · exact Or.inl hx
      · obtain ⟨h4, h5⟩ := abs_le.1 h0
        have hq : (((P.ι x).1 + 1) / 2, (P.ι x).2.2 - 2) ∈ unitSquare :=
          ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        refine Or.inr ⟨_, hq, (h.shrink_square hq).symm.trans (congrArg (shrink ψ) ?_)⟩
        exact Prod.ext (by ring) (Prod.ext h1.symm (by ring))
  · intro hw'
    rcases (hcov ▸ mem_univ w : w ∈ range jl ∪ range jr ∪ range a₂) with
      (⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩
    · rw [hl, h.shrink_mem_axis_iff] at hw'
      refine Or.inl (Or.inl ⟨x, (B.mem_support_graph_iff x).2 ?_, rfl⟩)
      simpa using hw'.resolve_right (hoff x _)
    · rw [hrt, h.shrink_mem_axis_iff] at hw'
      refine Or.inl (Or.inr ⟨x, (B.mem_support_graph_iff x).2 ?_, rfl⟩)
      simpa using hw'.resolve_right (hoff x _)
    · rw [hP, h.shrink_mem_axis_iff] at hw'
      refine Or.inr ⟨x, (P.mem_support_graph_iff x).2 ?_, rfl⟩
      rcases hw' with hw' | ⟨q, hq, he⟩
      · exact Or.inl hw'
      · rw [← h.shrink_square hq] at he
        rw [← h.injective_shrink he]
        obtain ⟨⟨q1, q2⟩, q3, q4⟩ := hq
        change 0 ≤ q.1 at q1
        change q.1 ≤ 1 at q2
        exact Or.inr ⟨abs_le.2 ⟨by simp only; linarith, by simp only; linarith⟩, rfl,
          le_add_of_nonneg_right q3, by simp only; linarith [q4]⟩

/-- The three figures in the unit ball make the band of the diameter without the four points. -/
theorem image_spaceLift_pieces (h : IsProfile ψ)
    (hl : ∀ w, B'.ι (jl w) = shrink ψ (B.ι w + (-2, 0, 0)))
    (hrt : ∀ w, B'.ι (jr w) = shrink ψ (B.ι w + (2, 0, 0)))
    (hP : ∀ w, B'.ι (a₂ w) = shrink ψ (P.ι w))
    (hdl : ∀ z ∈ (B.graph r).figure.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) jl z.1)
    (hdr : ∀ z ∈ (B.graph r).figure.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) jr z.1)
    (hdP : ∀ z ∈ (P.graph r).figure.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) a₂ z.1) :
    spaceLift B'.ι '' (((B.graph r).figure.map jl).1 ∪ ((B.graph r).figure.map jr).1 ∪
        ((P.graph r).figure.map a₂).1) = axisBand r (Ioo (-1) 1 \ seamPoints) := by
  have hs := h.contDiff_shrink.differentiable (by simp)
  rw [seamPoints, ← h.image_shrinkAxis_diff, image_union (shrinkAxis ψ),
    image_union (shrinkAxis ψ) _ ((fun x => x + 2) '' Ioo (-1) 1), axisBand_union, axisBand_union,
    image_union, image_union]
  refine congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) ?_ ?_) ?_
  · rw [image_spaceLift_map B.isSpaceModel.1 B'.isSpaceModel.1
      (G := fun p => shrink ψ (p + (-2, 0, 0))) (hs.comp (differentiable_id.add_const _)) hl
      _ hdl, image_spaceLift_ballBand, h.image_axisBand_translate]
  · rw [image_spaceLift_map B.isSpaceModel.1 B'.isSpaceModel.1
      (G := fun p => shrink ψ (p + (2, 0, 0))) (hs.comp (differentiable_id.add_const _)) hrt
      _ hdr, image_spaceLift_ballBand, h.image_axisBand_translate]
  · rw [image_spaceLift_map P.isSpaceModel.1 B'.isSpaceModel.1 hs hP _ hdP,
      image_spaceLift_pantsBand,
      image_axisBand h.shrink_axis_eq (fun x => (h.fderiv_shrink_axis x).1)
        fun x => (h.fderiv_shrink_axis x).2]

/-- The marked points of the seam go to the four points of the axis. -/
theorem mem_seamPoints (h : IsProfile ψ)
    (hl : ∀ w, B'.ι (jl w) = shrink ψ (B.ι w + (-2, 0, 0)))
    (hrt : ∀ w, B'.ι (jr w) = shrink ψ (B.ι w + (2, 0, 0)))
    {v : ((sphere r 0).sum (sphere r 0)).surface.carrier}
    (hv : v ∈ MarkedPoint.pt '' ((sphere r 0).sum (sphere r 0)).marks) :
    B'.ι (Sum.elim (jl ∘ B.W.outEnd) (jr ∘ B.W.outEnd) v) ∈
      (fun x : ℝ => ((x, 0, 0) : ℝ × ℝ × ℝ)) '' seamPoints := by
  have hL := B.ι_outEnd_leftPole
  have hR := B.ι_outEnd_rightPole
  obtain ⟨_, ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩, rfl⟩ := hv <;>
    rcases hm with (rfl | rfl) | ⟨h0, -⟩
  · refine ⟨-3 / 16, by simp [seamPoints], Eq.symm ((hl (B.W.outEnd leftPole)).trans ?_)⟩
    rw [hL]
    norm_num
    rw [h.shrink_axis_of_abs_le (by norm_num)]
    norm_num
  · refine ⟨-1 / 16, by simp [seamPoints], Eq.symm ((hl (B.W.outEnd rightPole)).trans ?_)⟩
    rw [hR]
    norm_num
    rw [h.shrink_axis_of_abs_le (by norm_num)]
    norm_num
  · exact absurd rfl h0
  · refine ⟨1 / 16, by simp [seamPoints], Eq.symm ((hrt (B.W.outEnd leftPole)).trans ?_)⟩
    rw [hL]
    norm_num
    rw [h.shrink_axis_of_abs_le (by norm_num)]
  · refine ⟨3 / 16, by simp [seamPoints], Eq.symm ((hrt (B.W.outEnd rightPole)).trans ?_)⟩
    rw [hR]
    norm_num
    rw [h.shrink_axis_of_abs_le (by norm_num)]
  · exact absurd rfl h0

end Pieces

/-! ### The composite -/

section Composite

variable [NeZero r] {B B' : UnitBall.Model} {P : Pants.Model}
  {f : ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)).surface.carrier
    ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (DecoratedSurface.empty r).surface.carrier}
  {hf : ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)).surface.orientation.Preserves
    (DecoratedSurface.empty r).surface.orientation f}
  {a₁ : (B.W.sum B.W).carrier → B'.W.carrier} {a₂ : P.W.carrier → B'.W.carrier}
  {U : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
    ((sphere r 0).sum (sphere r 0))}
  {X : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
    (sphere r 0)}

/-- The pieces of the figure of a composite, carried by a map `θ` of bordisms. -/
theorem figure_map_union {ψu : ((B.cobordism r 0).toBordismB.sum
      (B.cobordism r 0).toBordismB).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ U.toBordismB.carrier}
    (hu₁ : U.graph.figure.1 = ((B.cobordism r 0).graph.figure.map (ψu ∘ Sum.inl)).1 ∪
      ((B.cobordism r 0).graph.figure.map (ψu ∘ Sum.inr)).1)
    {k : U.toBordismB.carrier → B'.W.carrier}
    (hk : ∀ z ∈ U.graph.figure.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k z.1) :
    (U.graph.figure.map k).1 =
      ((B.cobordism r 0).graph.figure.map (k ∘ ⇑ψu ∘ Sum.inl)).1 ∪
        ((B.cobordism r 0).graph.figure.map (k ∘ ⇑ψu ∘ Sum.inr)).1 := by
  have hil : ∀ x : (B.cobordism r 0).toBordismB.carrier,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (⇑ψu ∘ Sum.inl) x := fun x =>
    (ψu.contMDiff.comp ContMDiff.inl).mdifferentiableAt (by simp)
  have hir : ∀ x : (B.cobordism r 0).toBordismB.carrier,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (⇑ψu ∘ Sum.inr) x := fun x =>
    (ψu.contMDiff.comp ContMDiff.inr).mdifferentiableAt (by simp)
  rw [← ManifoldFigure.map_map (⇑ψu ∘ Sum.inl) k (B.cobordism r 0).graph.figure
      (fun z _ => hil _)
      fun z hz => hk ⟨(ψu ∘ Sum.inl) z.1, _⟩ (hu₁.ge (Or.inl ⟨z, hz, rfl⟩)),
    ← ManifoldFigure.map_map (⇑ψu ∘ Sum.inr) k (B.cobordism r 0).graph.figure
      (fun z _ => hir _)
      fun z hz => hk ⟨(ψu ∘ Sum.inr) z.1, _⟩ (hu₁.ge (Or.inr ⟨z, hz, rfl⟩))]
  simp only [ManifoldFigure.map] at hu₁ ⊢
  rw [hu₁, image_union]

/-- The coupon of a composite in the unit ball is the small square. -/
theorem image_figure_snd_pieces {ψu : ((B.cobordism r 0).toBordismB.sum
      (B.cobordism r 0).toBordismB).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ U.toBordismB.carrier}
    (hu₂ : U.graph.figure.2 = ((B.cobordism r 0).graph.figure.map (ψu ∘ Sum.inl)).2 ∪
      ((B.cobordism r 0).graph.figure.map (ψu ∘ Sum.inr)).2)
    {k₁ : U.toBordismB.carrier → X.toBordismB.carrier}
    {k₂ : (P.cobordism r 0).toBordismB.carrier → X.toBordismB.carrier}
    (hfig₂ : X.graph.figure.2 =
      (U.graph.figure.map k₁).2 ∪ ((P.cobordism r 0).graph.figure.map k₂).2)
    (h : IsProfile ψ) (hP : ∀ w, B'.ι (a₂ w) = shrink ψ (P.ι w))
    {g : X.toBordismB.carrier → B'.W.carrier} (hg : ∀ w, g (k₂ w) = a₂ w) :
    (fun w => (B'.ι ∘ w.1, w.2)) '' (X.graph.figure.map g).2 =
      {(unitSquare.domRestrict smallSquare, Arrow.mk (𝟙 (𝟙_ (WeightModuleB r))))} := by
  have hB₂ : (B.cobordism r 0).graph.figure.2 = ∅ :=
    image_eq_empty.1 (congrArg Prod.snd (B.image_figure_graph (r := r)))
  have hP₂ : (fun w => (P.ι ∘ w.1, w.2)) '' (P.cobordism r 0).graph.figure.2 = _ :=
    congrArg Prod.snd (P.image_figure_graph (r := r))
  simp only [ManifoldFigure.map] at hu₂ hfig₂ ⊢
  rw [hfig₂, hu₂, hB₂]
  simp only [image_empty, union_empty, empty_union, image_image]
  refine Eq.trans (image_congr (g := fun w : (↥unitSquare → (P.cobordism r 0).toBordismB.carrier) ×
    Arrow (WeightModuleB r) => (shrink ψ ∘ (P.ι ∘ w.1), w.2)) fun w _ => ?_) ?_
  · exact Prod.ext (funext fun q => (congrArg B'.ι (hg _)).trans (hP _)) rfl
  refine (image_image (fun w : (↥unitSquare → ℝ × ℝ × ℝ) × Arrow (WeightModuleB r) =>
      (shrink ψ ∘ w.1, w.2))
    (fun w : (↥unitSquare → (P.cobordism r 0).toBordismB.carrier) × Arrow (WeightModuleB r) =>
      (P.ι ∘ w.1, w.2)) _).symm.trans ?_
  rw [hP₂, image_singleton]
  exact congrArg _ (Prod.ext (funext fun q => h.shrink_square q.2) rfl)

/-- The ends of the sum of two models. -/
theorem apply_sum_outEnd {Y : Type} (g : (B.W.sum B.W).carrier → Y)
    (v : ((sphere r 0).sum (sphere r 0)).surface.carrier) :
    g ((B.W.sum B.W).outEnd v) = Sum.elim ((fun w => g (Sum.inl w)) ∘ B.W.outEnd)
      ((fun w => g (Sum.inr w)) ∘ B.W.outEnd) v := by
  cases v <;> rfl

/-- **The pants over two unit balls in the unit ball.**  A composite `X` of a disjoint union of
two unit balls and the pants is carried into the unit ball by a map of bordisms which sends its
graph to the diameter and the small square, with the band of the unit ball and the square as the
only coupon. -/
theorem exists_isBordismEquiv_figure_eq (h : IsProfile ψ)
    (hA : BordismB.IsGluing (B.W.sum B.W) P.W ((B'.cobordism r 0).toBordismB.relabelIn f hf) a₁ a₂)
    (hl : ∀ w, B'.ι (a₁ (Sum.inl w)) = shrink ψ (B.ι w + (-2, 0, 0)))
    (hrt : ∀ w, B'.ι (a₁ (Sum.inr w)) = shrink ψ (B.ι w + (2, 0, 0)))
    (hP : ∀ w, B'.ι (a₂ w) = shrink ψ (P.ι w))
    (hfm : MarkedPoint.map f '' ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)).marks =
      (DecoratedSurface.empty r).marks)
    (hU : (B.cobordism r 0).IsDisjointUnion (B.cobordism r 0) U)
    (hX : U.IsGluing (P.cobordism r 0) X) :
    ∃ (θ : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ ((B'.cobordism r 0).toBordismB.relabelIn f hf).carrier)
      (hθ : IsBordismEquiv X.toBordismB ((B'.cobordism r 0).toBordismB.relabelIn f hf) θ),
      (∀ w : B'.W.carrier, w ∈ (X.graph.map θ hθ).support ↔
        ((B'.ι w).2.1 = 0 ∧ (B'.ι w).2.2 = 0) ∨ B'.ι w ∈ smallSquare '' unitSquare) ∧
      (X.graph.map θ hθ).figure.1 = (B'.graph r).figure.1 ∧
      (fun w => (B'.ι ∘ w.1, w.2)) '' (X.graph.map θ hθ).figure.2 =
        {(unitSquare.domRestrict smallSquare, Arrow.mk (𝟙 (𝟙_ (WeightModuleB r))))} := by
  obtain ⟨ψu, hψu, hu₁, hu₂, -, -, -⟩ := hU
  obtain ⟨k₁, k₂, hg, hsupp, hfig₁, hfig₂, -, -⟩ := hX
  obtain ⟨θ, hθ, hθ₁, hθ₂⟩ := hg.exists_isBordismEquiv (hA.congr_left hψu.symm)
  let jl : B.W.carrier → B'.W.carrier := fun w => a₁ (Sum.inl w)
  let jr : B.W.carrier → B'.W.carrier := fun w => a₁ (Sum.inr w)
  have hl' : (⇑θ ∘ k₁) ∘ ⇑ψu ∘ Sum.inl = jl :=
    funext fun x => (hθ₁ _).trans (congrArg a₁ (ψu.symm_apply_apply _))
  have hr' : (⇑θ ∘ k₁) ∘ ⇑ψu ∘ Sum.inr = jr :=
    funext fun x => (hθ₁ _).trans (congrArg a₁ (ψu.symm_apply_apply _))
  have hθ₂' : ⇑θ ∘ k₂ = a₂ := funext hθ₂
  have hcov : range jl ∪ range jr ∪ range a₂ = univ := by
    refine eq_univ_of_forall fun w => ?_
    rcases (hA.range_union ▸ mem_univ w : w ∈ range a₁ ∪ range a₂) with ⟨x | x, rfl⟩ | hw
    exacts [Or.inl (Or.inl ⟨x, rfl⟩), Or.inl (Or.inr ⟨x, rfl⟩), Or.inr hw]
  -- the points
  have hs : (X.graph.map θ hθ).support =
      jl '' (B.graph r).support ∪ jr '' (B.graph r).support ∪ a₂ '' (P.graph r).support := by
    refine (X.graph.support_map θ hθ).trans ((congrArg (⇑θ '' ·) hsupp).trans ?_)
    rw [DecoratedCobordism.support_eq_of_figure_eq hψu hu₁ hu₂, image_union, image_union,
      image_union, ← image_comp, ← image_comp, ← image_comp, ← image_comp, ← image_comp]
    exact congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) (congrArg (· '' (B.graph r).support) hl')
      (congrArg (· '' (B.graph r).support) hr')) (congrArg (· '' (P.graph r).support) hθ₂')
  have hsupp' : ∀ w : B'.W.carrier, w ∈ (X.graph.map θ hθ).support ↔
      ((B'.ι w).2.1 = 0 ∧ (B'.ι w).2.2 = 0) ∨ B'.ι w ∈ smallSquare '' unitSquare :=
    fun w => hs ▸ mem_image_support_iff h hl hrt hP hcov w
  -- the coloured points off the seam
  have hdθ : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) θ x :=
    θ.mdifferentiable (by simp)
  have hdk₁ : ∀ z ∈ U.graph.figure.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k₁ z.1 :=
    fun z hz => (hg.isLocalDiffeomorphAt_left _
      (U.graph.fst_mem_of_mem_figure hz).2.2).mdifferentiableAt (by simp)
  have hdk₂ : ∀ z ∈ (P.cobordism r 0).graph.figure.1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k₂ z.1 := fun z hz =>
    (hg.isLocalDiffeomorphAt_right _
      ((P.cobordism r 0).graph.fst_mem_of_mem_figure hz).2.1).mdifferentiableAt (by simp)
  have hdl : ∀ z ∈ (B.graph r).figure.1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) jl z.1 := fun z hz =>
    (isLocalDiffeomorphAt_comp_inl_iff.2 (hA.isLocalDiffeomorphAt_left _ (inl_notMem_outCollar
      ((B.graph r).fst_mem_of_mem_figure hz).2.2))).mdifferentiableAt (by simp)
  have hdr : ∀ z ∈ (B.graph r).figure.1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) jr z.1 := fun z hz =>
    (isLocalDiffeomorphAt_comp_inr_iff.2 (hA.isLocalDiffeomorphAt_left _ (inr_notMem_outCollar
      ((B.graph r).fst_mem_of_mem_figure hz).2.2))).mdifferentiableAt (by simp)
  have hdP : ∀ z ∈ (P.graph r).figure.1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) a₂ z.1 := fun z hz =>
    (hA.isLocalDiffeomorphAt_right _
      ((P.graph r).fst_mem_of_mem_figure hz).2.1).mdifferentiableAt (by simp)
  have hoff : spaceLift B'.ι '' ((fun T => (ManifoldFigure.map (⇑θ) T).1)
      (({z ∈ X.graph.figure.1 | z.1 ∉ range (k₁ ∘ U.toBordismB.outEnd)}, X.graph.figure.2))) =
      axisBand r (Ioo (-1) 1 \ seamPoints) := by
    rw [← image_spaceLift_pieces h hl hrt hP hdl hdr hdP]
    refine congrArg (spaceLift B'.ι '' ·) ?_
    simp only [ManifoldFigure.map] at hfig₁ ⊢
    rw [hfig₁, image_union]
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · refine ((congrArg Prod.fst (ManifoldFigure.map_map k₁ θ U.graph.figure hdk₁
        fun z _ => hdθ _)).trans
          (figure_map_union hu₁ fun z hz => (hdθ _).comp _ (hdk₁ z hz))).trans ?_
      exact congrArg₂ (· ∪ ·)
        (congrArg (fun j : (B.cobordism r 0).toBordismB.carrier → B'.W.carrier =>
          ((B.cobordism r 0).graph.figure.map j).1) hl')
        (congrArg (fun j : (B.cobordism r 0).toBordismB.carrier → B'.W.carrier =>
          ((B.cobordism r 0).graph.figure.map j).1) hr')
    · exact (congrArg Prod.fst (ManifoldFigure.map_map k₂ θ (P.cobordism r 0).graph.figure hdk₂
        fun z _ => hdθ _)).trans
          (congrArg (fun j : (P.cobordism r 0).toBordismB.carrier → B'.W.carrier =>
            ((P.cobordism r 0).graph.figure.map j).1) hθ₂')
  -- the coloured points are those of the unit ball
  let G : CobordismGraph (S := (DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
      (S' := sphere r 0) ((B'.cobordism r 0).toBordismB.relabelIn f hf) := (B'.cobordism r 0).relabelInGraph f hf hfm
  let F : Set ((B'.cobordism r 0).toBordismB.relabelIn f hf).carrier :=
    B'.ι ⁻¹' ((fun x : ℝ => ((x, 0, 0) : ℝ × ℝ × ℝ)) '' seamPoints)
  have hF : F.Finite :=
    ((by simp [seamPoints] : seamPoints.Finite).image _).preimage B'.isSpaceModel.2.1.injOn
  have hFaxis : ∀ w : B'.W.carrier, w ∈ F → (B'.ι w).2.1 = 0 ∧ (B'.ι w).2.2 = 0 := by
    rintro w ⟨x, -, hx⟩
    rw [← hx]
    exact ⟨rfl, rfl⟩
  have hGsupp : ∀ w : B'.W.carrier, w ∈ G.support ↔ (B'.ι w).2.1 = 0 ∧ (B'.ι w).2.2 = 0 :=
    fun w => ((B'.cobordism r 0).support_relabelInGraph f hf hfm).symm ▸
      B'.mem_support_graph_iff w
  have hGfig : spaceLift B'.ι '' G.figure.1 = axisBand r (Ioo (-1) 1) :=
    image_spaceLift_ballBand B'
  have hlift := injective_spaceLift (r := r) B'.isSpaceModel.2.1 (injective_mfderiv_ι B')
  refine ⟨θ, hθ, hsupp', ?_, ?_⟩
  · refine (CobordismGraph.figure_fst_subset _ G hF
      (fun w hw' => (hGsupp w).2 (hFaxis w hw'.2)) ?_).antisymm
      (CobordismGraph.figure_fst_subset G _ hF
        (fun w hw' => (hsupp' w).2 (Or.inl (hFaxis w hw'.2))) ?_)
    · rintro z ⟨hz, hzF⟩
      replace hz := (congrArg Prod.fst (X.graph.figure_map θ hθ)).subset hz
      obtain ⟨z₀, hz₀, rfl⟩ := hz
      have hseam : z₀.1 ∉ range (k₁ ∘ U.toBordismB.outEnd) := fun hs => hzF <| by
        obtain ⟨v, hv, e⟩ :=
          DecoratedCobordism.fst_mem_of_mem_range_seam hg X.graph hsupp hz₀ hs
        have e' : θ z₀.1 = Sum.elim (jl ∘ B.W.outEnd) (jr ∘ B.W.outEnd) v := by
          refine ((congrArg θ e).symm.trans (hθ₁ _)).trans ((congrArg a₁ ?_).trans (apply_sum_outEnd a₁ v))
          exact (congrArg ψu.symm (hψu.apply_outEnd v).symm).trans (ψu.symm_apply_apply _)
        show B'.ι (θ z₀.1) ∈ (fun x : ℝ => ((x, 0, 0) : ℝ × ℝ × ℝ)) '' seamPoints
        exact (congrArg B'.ι e').symm ▸ mem_seamPoints h hl hrt hv
      obtain ⟨x, hx, hx'⟩ := hoff.subset (mem_image_of_mem _ (mem_image_of_mem _ ⟨hz₀, hseam⟩))
      obtain ⟨z', hz', e⟩ := hGfig.ge ⟨x, hx.1, hx'⟩
      exact Set.mem_of_eq_of_mem (hlift e).symm hz'
    · rintro z ⟨hz, hzF⟩
      obtain ⟨x, hx, a, ha, b, hb, c', hx'⟩ := hGfig.subset (mem_image_of_mem _ hz)
      have hmem : _ ∈ axisBand r (Ioo (-1) 1 \ seamPoints) :=
        ⟨x, ⟨hx, fun hx4 => hzF ⟨x, hx4, (congrArg Prod.fst hx').symm⟩⟩, a, ha, b, hb, c', hx'⟩
      obtain ⟨z', hz', e⟩ := hoff.ge hmem
      obtain ⟨z₀, hz₀, rfl⟩ := hz'
      exact (congrArg Prod.fst (X.graph.figure_map θ hθ)).ge ⟨z₀, hz₀.1, hlift e⟩
  · exact (congrArg (fun T : ManifoldFigure r B'.W.carrier => (fun w => (B'.ι ∘ w.1, w.2)) '' T.2)
      (X.graph.figure_map θ hθ)).trans (image_figure_snd_pieces hu₂ hfig₂ h hP hθ₂)

/-- At an odd level the class and the weight of a composite of two unit balls and the pants are
zero. -/
theorem cohomologyClass_eq_zero_of_pants (hr : Odd r)
    (hU : (B.cobordism r 0).IsDisjointUnion (B.cobordism r 0) U)
    (hX : U.IsGluing (P.cobordism r 0) X) : X.cohomologyClass = 0 ∧ X.weight = 0 := by
  obtain ⟨ψu, hψu, hu₁, hu₂, ⟨i₁, hi₁, hiv₁, he₁⟩, ⟨i₂, hi₂, hiv₂, he₂⟩, hwU⟩ := hU
  obtain ⟨k₁, k₂, hg, hsupp, -, -, ⟨c, hp₁, hp₂, ι, hι, -, hc⟩, β, -, hw⟩ := hX
  have hB0 : (B.cobordism r 0).cohomologyClass = 0 := B.cohomologyClass_eq_zero hr
  have hU0 : U.cohomologyClass = 0 := DecoratedCobordism.eq_zero_of_map_inl_inr hψu hu₁ hu₂
    hiv₁ hiv₂ hi₁ hi₂ _ (he₁.trans hB0) (he₂.trans hB0)
  have hP0 : (P.cobordism r 0).cohomologyClass = 0 := by
    show P.cohomologyClass r = 0
    rw [Pants.Model.cohomologyClass, UnitBall.sphereRightMark_degree_eq_zero hr]
    exact windingClassOn_zero _ _ _ _
  obtain ⟨g₁, hg₁, hgv₁, -⟩ := id hp₁
  obtain ⟨g₂, hg₂, hgv₂, -⟩ := id hp₂
  have h0 : c = 0 := DecoratedCobordism.eq_of_isPullbackOn hg hsupp subset_rfl hp₁
    ⟨g₁, hg₁, hgv₁, by rw [map_zero, hU0]⟩ hp₂ ⟨g₂, hg₂, hgv₂, by rw [map_zero, hP0]⟩
  refine ⟨by rw [← hc, h0, map_zero], ?_⟩
  have : Subsingleton (singularCohomologyB ℝ (sphere r 0).surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  have : Subsingleton
      (singularCohomologyB ℝ ((sphere r 0).sum (sphere r 0)).surface.carrier ℝ 1) :=
    DecoratedCobordism.subsingleton_singularCohomology_sum_of_subsingleton (sphere r 0) (sphere r 0)
  rw [hw, hwU, LinearMap.BilinForm.maslovIndex_of_subsingleton]
  show (0 : ℤ) + 0 + 0 - 0 = 0
  rfl

end Composite

end CGP.UnitValue
