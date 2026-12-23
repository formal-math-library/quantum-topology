/-
The union of the copies is covered by surfaces.
-/
import Canon.Lemmas.DiscEmbedding.Good.SurfaceCovered
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The union of the copies is covered by surfaces

Copies of root, children and caps are slices of the normal coordinates, and the slides are products
of routes with sides of squares.  So if a map forgetting the deck group sends slices and such
products into surfaces, it sends the union of the copies of every depth into surfaces, the sets that
paths avoid in a four-manifold.

## Main definitions

* `DiscEmbedding.CopyRoutes.IsThin`: a map sends the pieces of the coordinates to surfaces.

## Main results

* `DiscEmbedding.CopyRoutes.isSurfaceCovered_support`: the union of the copies is covered.
* `DiscEmbedding.CopyRoutes.isSurfaceCovered_support_of_isLocalDiffeomorph`: upstairs too.
-/

open Set Complex
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E] {A : CopyInput G E}
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {H : Type*} [TopologicalSpace H] {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

namespace CopyRoutes

variable {P : PlumbingList A}

variable (J : ModelWithCorners ℝ EM H) in
/-- **The pieces of the copies are thin** under `f`: the images of the slices of the coordinates
and of the products of lines of tori, rays of collars, curves in the caps and routes with squares
are covered by surfaces, and the routes in the caps are polygonal. -/
structure IsThin (f : E → N) (R : CopyRoutes P) : Prop where
  /-- The slices of the root surface are covered. -/
  slice_root : ∀ w, squareNorm w < A.δ → IsSurfaceCovered J ((f ∘ A.φ₀) '' (univ ×ˢ {w}))
  /-- The slices of the children are covered. -/
  slice_child : ∀ c w, squareNorm w < A.δ → IsSurfaceCovered J ((f ∘ A.φ₁ c) '' (univ ×ˢ {w}))
  /-- The slices of the caps are covered. -/
  slice_cap : ∀ k w, squareNorm w < A.δ →
    IsSurfaceCovered J ((f ∘ A.φ₂ k) '' (Metric.closedBall 0 1 ×ˢ {w}))
  /-- The products of smooth curves in caps with squares are covered. -/
  curve_cap : ∀ k (γ : ℝ → ℂ), ContDiff ℝ ∞ γ → ∀ r ∈ Ioo 0 A.δ, IsSurfaceCovered J
    ((f ∘ A.φ₂ k) '' ((range γ ∩ Metric.closedBall 0 1) ×ˢ {w | squareNorm w = r}))
  /-- The products of the lines of the tori of the root near the curves with squares are
  covered. -/
  line_root : ∀ i h, ∀ a ∈ Ioo 0 A.δ, ∀ r ∈ Ioo 0 A.δ, IsSurfaceCovered J ((f ∘ A.φ₀) ''
    ((A.σ i '' {z | z ∈ torusSquare ∧ alongCoord h z = a}) ×ˢ {w | squareNorm w = r}))
  /-- The products of the lines of the tori of the children near the curves with squares are
  covered. -/
  line_child : ∀ c j h, ∀ a ∈ Ioo 0 A.δ, ∀ r ∈ Ioo 0 A.δ, IsSurfaceCovered J ((f ∘ A.φ₁ c) ''
    ((A.τ c j '' {z | z ∈ torusSquare ∧ alongCoord h z = a}) ×ˢ {w | squareNorm w = r}))
  /-- The products of the lines at `1 / 4` with squares are covered. -/
  line_quarter : ∀ c j h, ∀ r ∈ Ioo 0 A.δ, IsSurfaceCovered J ((f ∘ A.φ₁ c) ''
    (((fun t => A.τ c j (torusPoint h t (1 / 4))) '' Icc 0 (1 / 4)) ×ˢ {w | squareNorm w = r}))
  /-- The products of the rays of the collars with squares are covered. -/
  ray_child : ∀ c, ∀ s ∈ Ioo 0 A.δ, ∀ r ∈ Ioo 0 A.δ, IsSurfaceCovered J ((f ∘ A.φ₁ c) ''
    ((A.rim c s '' Icc 0 A.δ) ×ˢ {w | squareNorm w = r}))
  /-- The products of the routes in the children with squares are covered. -/
  route_child : ∀ c j, ∀ r ∈ Ioo 0 A.δ, IsSurfaceCovered J ((f ∘ A.φ₁ c) ''
    (R.childRoute c j ×ˢ {w | squareNorm w = r}))
  /-- The routes in the caps lie on countably many segments. -/
  route_cap : ∀ e, ∃ T : Set (ℂ × ℂ), T.Countable ∧
    R.capRoute e ⊆ ⋃ p ∈ T, segment ℝ p.1 p.2

variable {J : ModelWithCorners ℝ EM H} {R : CopyRoutes P} {f : E → N}

/-- The slide of a hole along the arc of a move is covered. -/
theorem IsThin.moveArc (hR : R.IsThin J f) (k) (e : Fin P.n) (a p : ℝ) {r : ℝ}
    (hr : r ∈ Ioo 0 A.δ) : IsSurfaceCovered J
      ((f ∘ A.φ₂ k) '' ((R.moveArc e a p ∩ Metric.closedBall 0 1) ×ˢ {w | squareNorm w = r})) := by
  have hcurve : ∀ {γ : ℝ → ℂ} {s : Set ℂ}, ContDiff ℝ ∞ γ → s ⊆ range γ → IsSurfaceCovered J
      ((f ∘ A.φ₂ k) '' ((s ∩ Metric.closedBall 0 1) ×ˢ {w | squareNorm w = r})) := fun hγ hs =>
    (hR.curve_cap k _ hγ r hr).mono (image_mono (prod_mono (inter_subset_inter_left _ hs) le_rfl))
  have hline : ∀ b, ContDiff ℝ ∞ fun t : ℝ => sheetFlip b (⟨t, a⟩ : ℂ) := fun b => by
    have h : ContDiff ℝ ∞ fun t : ℝ => (⟨t, a⟩ : ℂ) :=
      equivRealProdCLM.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
    cases b
    exacts [conjCLE.contDiff.comp h, h]
  have hside : ContDiff ℝ ∞ fun t : ℝ => (⟨A.δ, t⟩ : ℂ) :=
    equivRealProdCLM.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hcirc : Metric.sphere (0 : ℂ) (1 - A.δ) ⊆
      range fun θ : ℝ => ((1 - A.δ : ℝ) : ℂ) * exp ((θ : ℂ) * I) := fun x hx => ⟨arg x, by
    show ((1 - A.δ : ℝ) : ℂ) * _ = x
    rw [← mem_sphere_zero_iff_norm.1 hx, norm_mul_exp_arg_mul_I]⟩
  have hexp : ContDiff ℝ ∞ fun θ : ℝ => exp ((θ : ℂ) * I) :=
    Complex.contDiff_exp.comp (ofRealCLM.contDiff.mul contDiff_const)
  have hray : ContDiff ℝ ∞ fun ρ : ℝ => collarPoint p ρ :=
    (ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)).mul contDiff_const
  obtain ⟨T, hT, hRT⟩ := hR.route_cap e
  have hTc := hT.to_subtype
  choose γ hγ hsub using fun q : T => exists_contDiff_segment q.1.1 q.1.2
  simp only [CopyRoutes.moveArc, union_inter_distrib_right, union_prod, image_union]
  refine ((((hcurve (contDiff_const.add (hline _)) (image_subset_range _ _)).union
    (hcurve (contDiff_const.add hside) (image_subset_range _ _))).union ?_).union
      (hcurve (contDiff_const.mul hexp) hcirc)).union (hcurve hray (image_subset_range _ _))
  refine (IsSurfaceCovered.iUnion fun q : T => hcurve (hγ q) subset_rfl).mono ?_
  rintro _ ⟨u, ⟨⟨hu, hb⟩, hw⟩, rfl⟩
  obtain ⟨q, hq, hq'⟩ := mem_iUnion₂.1 (hRT hu)
  exact mem_iUnion.2 ⟨⟨q, hq⟩, mem_image_of_mem _ ⟨⟨hsub ⟨q, hq⟩ hq', hb⟩, hw⟩⟩

/-- The slide of a meridian along the path of a move is covered. -/
theorem IsThin.movePath (hR : R.IsThin J f) (e : Fin P.n) {p q r : ℝ} (hp : 0 < p)
    (hq : q ∈ Ioo 0 A.δ) (hr : r ∈ Ioo 0 A.δ) : IsSurfaceCovered J
      ((f ∘ A.φ₁ _) '' (R.movePath e p q ×ˢ {w | squareNorm w = r})) := by
  simp only [CopyRoutes.movePath, union_prod, image_union]
  refine (((hR.line_quarter (P.toCap e).1 (P.toCap e).2.1 (P.toCap e).2.2 r hr).mono ?_).union
    (hR.route_child _ _ r hr)).union ((hR.ray_child (P.toCap e).1 q hq r hr).mono ?_)
  · exact image_mono (prod_mono (image_mono (Icc_subset_Icc hp.le le_rfl)) le_rfl)
  · exact image_mono (prod_mono (image_mono (Icc_subset_Icc hq.1.le le_rfl)) le_rfl)

variable [Finite A.ι] [∀ c, Finite (A.J c)]

/-- **The union of the copies is covered by surfaces.** -/
theorem isSurfaceCovered_support (hR : R.IsThin J f) (hf : ∀ (g : G) x, f (g • x) = f x) (k : ℕ) :
    IsSurfaceCovered J (f '' (R.layout k).support) := by
  have hL := R.isValid_layout k
  set L := R.layout k
  have : Countable L.CapCopy := inferInstanceAs (Countable (CapIndex P k))
  have : Countable L.Move := inferInstanceAs (Countable (MoveIndex P k))
  have : Countable L.StageCopy := inferInstanceAs (Countable ((A.ι × Bool) ⊕ MoveIndex P k))
  have hdiag : ∀ a ∈ Ioo 0 A.δ, squareNorm (diagPoint a) < A.δ := fun a ha => by
    rw [squareNorm_diagPoint ha.1.le]; exact ha.2
  have hrm : ∀ m, L.r m ∈ Ioo 0 A.δ ∧ L.p m ∈ Ioo 0 A.δ ∧ L.q m ∈ Ioo 0 A.δ := fun m => by
    obtain ⟨h0, h1, h2, h3, -⟩ := hL.move_mem m
    exact ⟨⟨h0, by linarith⟩, ⟨h0.trans h1, by linarith⟩, by linarith, h3⟩
  have ha₀ := hL.a₀_mem
  have hcap := fun i => hR.slice_cap (L.cap i) _ (hdiag _ (hL.capVal_mem i))
  have harc := fun m : MoveIndex P k => hR.moveArc (L.target m) m.1.2 (capOffset k m.1.1)
    (L.p m) (hrm m).1
  have hstage := fun i => hR.slice_child (L.stage i) _ (hdiag _ (hL.stageVal_mem i))
  have htor := fun m => hR.line_child (L.target m).1 (L.target m).2.1 (L.target m).2.2 _
    (hrm m).2.1 _ (hrm m).2.1
  have hpath := fun m : MoveIndex P k => hR.movePath m.1.2 (hrm m).2.1.1 (hrm m).2.2 (hrm m).2.1
  have hroot := hR.slice_root _ (hdiag _ ha₀)
  have hband := fun i => hR.line_root i false _ ha₀ _ ha₀
  have htor₀ := fun m => hR.line_root (L.target m).1.1 (L.target m).1.2 _ (hrm m).2.2 _
    (hrm m).2.2
  refine (((IsSurfaceCovered.iUnion hcap).union (.iUnion harc)).union
    (((IsSurfaceCovered.iUnion hstage).union ((IsSurfaceCovered.iUnion htor).union
      (.iUnion hpath))).union ((hroot.union (.iUnion hband)).union (.iUnion htor₀)))).mono ?_
  simp only [CopyLayout.support, image_subset_iff, union_subset_iff, iUnion_subset_iff]
  refine ⟨⟨fun g c u hu => ?_, fun g c u hu => ?_⟩, fun g u hu => ?_⟩ <;>
    simp only [mem_preimage, hf]
  · rcases hu with ⟨i, rfl, rfl, hx, hv⟩ | ⟨m, rfl, rfl, hx, hx1, hv⟩
    · refine Or.inl (Or.inl (mem_iUnion.2 ⟨i, mem_image_of_mem _
        ⟨mem_closedBall_zero_iff.2 ?_, hv⟩⟩))
      linarith [hx.1, (hL.capVal_mem i).1]
    · exact Or.inl (Or.inr (mem_iUnion.2 ⟨m, mem_image_of_mem _
        ⟨⟨hx, mem_closedBall_zero_iff.2 hx1⟩, hv⟩⟩))
  · rcases hu with ⟨i, rfl, rfl, hx, hv⟩ | ⟨m, rfl, rfl, z, hz, hω, hb⟩ | ⟨m, rfl, rfl, hx, hv⟩
    · exact Or.inr (Or.inl (Or.inl (mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨mem_univ _, hv⟩⟩)))
    · exact Or.inr (Or.inl (Or.inr (Or.inl (mem_iUnion.2 ⟨m, mem_image_of_mem _
        ⟨⟨z, ⟨hz, hb.1⟩, hω.symm⟩, hb.2.1⟩⟩))))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (mem_iUnion.2 ⟨m, mem_image_of_mem _ ⟨hx, hv⟩⟩))))
  · rcases hu with ⟨rfl, hv | ⟨i, z, hz, hω, hac, him, hre⟩⟩ | ⟨m, rfl, z, hz, hω, hb⟩
    · exact Or.inr (Or.inr (Or.inl (Or.inl (mem_image_of_mem _ ⟨mem_univ _, hv⟩))))
    · refine Or.inr (Or.inr (Or.inl (Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _
        ⟨⟨z, ⟨hz, hac⟩, hω.symm⟩, ?_⟩⟩))))
      show max |u.2.re| |u.2.im| = L.a₀
      rw [him, abs_of_pos ha₀.1, max_eq_right hre]
    · exact Or.inr (Or.inr (Or.inr (mem_iUnion.2 ⟨m, mem_image_of_mem _
        ⟨⟨z, ⟨hz, hb.1⟩, hω.symm⟩, hb.2.1⟩⟩)))

/-- **The union of the copies is covered by surfaces upstairs** as soon as it is downstairs. -/
theorem isSurfaceCovered_support_of_isLocalDiffeomorph [ContinuousConstSMul G E] [CompactSpace A.Ω₀]
    [∀ c, CompactSpace (A.Ω₁ c)] {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {H' : Type*} [TopologicalSpace H'] [ChartedSpace H' E] {J' : ModelWithCorners ℝ EN H'}
    (hR : R.IsThin J f) (hf : ∀ (g : G) x, f (g • x) = f x)
    (hdiff : IsLocalDiffeomorph J' J ∞ f) (k : ℕ) :
    IsSurfaceCovered J' (R.layout k).support := by
  have : Finite (R.layout k).CapCopy := inferInstanceAs (Finite (CapIndex P k))
  have : Finite (R.layout k).Move := inferInstanceAs (Finite (MoveIndex P k))
  have : Finite (R.layout k).StageCopy :=
    inferInstanceAs (Finite ((A.ι × Bool) ⊕ MoveIndex P k))
  exact .of_image hdiff (CopyLayout.isCompact_support (R.isValid_layout k) (R.isCompact_arc k)
    (R.isCompact_path k)) (isSurfaceCovered_support hR hf k)

end CopyRoutes

end DiscEmbedding

end
