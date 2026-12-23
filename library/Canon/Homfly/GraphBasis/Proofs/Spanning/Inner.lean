/-
The part of a cut diagram in a box.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.StraightBall

/-!
# The part of a diagram in a box

When ribbons meet the faces of a box only with their bases at coupons, every ribbon is in the box
or outside it.  This is so after the cuts of a straight ball, and the bases at the faces are then
vertical, at the points of the rows, with the colours, directions and framings of these points.

## Main definitions

* `SkeinStructure.GraphBasis.innerRibbons`, `SkeinStructure.GraphBasis.innerCoupons`: the ribbons
  and coupons with a point in the open box.
* `SkeinStructure.GraphBasis.HasCutFaces`: the faces are met by bases at coupons only.

## Main results

* `SkeinStructure.GraphBasis.HasCutFaces.mem_closedCube`,
  `SkeinStructure.GraphBasis.HasCutFaces.notMem_closedCube`: inside and outside.
* `SkeinStructure.GraphBasis.IsStraightBall.hasCutFaces`,
  `SkeinStructure.GraphBasis.IsStraightBall.line_of_near_face`: the cut ball.
-/

open CategoryTheory MonoidalCategory DGGPR.Spanning RibbonGraphB Set Filter
open scoped ContDiff Topology

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The ribbons with a point in the open box. -/
def innerRibbons (D : Diagram A B) (o : ℝ × ℝ × ℝ) (ε : ℝ) : Set (Fin D.graph.ribbons) :=
  {r | ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s ∈ boxMap o ε '' openCube}

/-- The coupons with a point in the open box. -/
def innerCoupons (D : Diagram A B) (o : ℝ × ℝ × ℝ) (ε : ℝ) : Set (Fin D.graph.coupons) :=
  {c | ∃ q ∈ unitSquare, D.plaque c q ∈ boxMap o ε '' openCube}

/-- Ribbons reach the boundary of the box only with bases at coupons. -/
def HasCutFaces (D : Diagram A B) (o : ℝ × ℝ × ℝ) (ε : ℝ) : Prop :=
  ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s ∈ boxMap o ε '' (closedCube \ openCube) →
    ∃ e, s = level e ∧ ∃ c side, (r, e) ∈ D.graph.legs c side

/-- The open box is open. -/
theorem isOpen_boxMap_openCube (o : ℝ × ℝ × ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    IsOpen (boxMap o ε '' openCube) := by
  have : boxMap o ε '' openCube = boxInv o ε ⁻¹' openCube :=
    image_eq_preimage_of_inverse (boxInv_boxMap hε) (boxMap_boxInv hε) ▸ rfl
  rw [this]
  refine isOpen_openCube.preimage ?_
  unfold boxInv
  fun_prop

/-- The closed box is closed. -/
theorem isClosed_boxMap_closedCube (o : ℝ × ℝ × ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    IsClosed (boxMap o ε '' closedCube) := by
  have : boxMap o ε '' closedCube = boxInv o ε ⁻¹' closedCube :=
    image_eq_preimage_of_inverse (boxInv_boxMap hε) (boxMap_boxInv hε) ▸ rfl
  rw [this]
  refine IsClosed.preimage (by unfold boxInv; fun_prop) ?_
  exact (isClosed_Icc.prod isClosed_Icc).preimage
      (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) (by fun_prop) |>.inter
    (isClosed_Icc.preimage (continuous_snd.snd))

namespace HasCutFaces

variable {D : Diagram A B} {o : ℝ × ℝ × ℝ} {ε : ℝ}

/-- A point of a ribbon in the closed box but not in the open one is a base. -/
theorem eq_level (h : HasCutFaces D o ε) (hε : ε ≠ 0) {r : Fin D.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hc : D.strand r s ∈ boxMap o ε '' closedCube)
    (ho : D.strand r s ∉ boxMap o ε '' openCube) :
    ∃ e, s = level e ∧ ∃ c side, (r, e) ∈ D.graph.legs c side :=
  h r s hs (by rw [image_sdiff (boxMap_injective hε)]; exact ⟨hc, ho⟩)

/-- Between its bases a ribbon is all in the open box or avoids the closed one. -/
theorem mem_openCube_or (h : HasCutFaces D o ε) (hε : ε ≠ 0) (r : Fin D.graph.ribbons) :
    MapsTo (D.strand r) (Ioo 0 1) (boxMap o ε '' openCube) ∨
      MapsTo (D.strand r) (Ioo 0 1) (boxMap o ε '' closedCube)ᶜ := by
  have hcont := (D.strand_contDiff r).continuous
  refine (isPreconnected_Ioo.image _ hcont.continuousOn).subset_or_subset
    (isOpen_boxMap_openCube o hε) (isClosed_boxMap_closedCube o hε).isOpen_compl ?_ ?_ |>.imp
      mapsTo_iff_image_subset.2 mapsTo_iff_image_subset.2
  · exact disjoint_left.2 fun x hx hx' =>
      hx' (image_mono (fun p hp => Replace.openCube_subset_closedCube hp) hx)
  · rintro _ ⟨s, hs, rfl⟩
    by_cases hc : D.strand r s ∈ boxMap o ε '' closedCube
    · refine Or.inl (by_contra fun ho => ?_)
      obtain ⟨e, rfl, -⟩ := h.eq_level hε (Ioo_subset_Icc_self hs) hc ho
      cases e <;> simp [level] at hs
    · exact Or.inr hc

/-- An inner ribbon runs in the open box between its bases. -/
theorem mem_openCube (h : HasCutFaces D o ε) (hε : ε ≠ 0) {r : Fin D.graph.ribbons}
    (hr : r ∈ innerRibbons D o ε) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    D.strand r s ∈ boxMap o ε '' openCube := by
  rcases h.mem_openCube_or hε r with h' | h'
  · exact h' hs
  · obtain ⟨s₀, hs₀, hmem⟩ := hr
    have hev := ((D.strand_contDiff r).continuous.continuousWithinAt
      (s := Ioo (0 : ℝ) 1) (x := s₀)).eventually ((isOpen_boxMap_openCube o hε).mem_nhds hmem)
    have : (𝓝[Ioo (0 : ℝ) 1] s₀).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
      exact hs₀
    obtain ⟨s₁, hs₁, hs₁'⟩ := (hev.and self_mem_nhdsWithin).exists
    exact absurd (image_mono (fun p hp => Replace.openCube_subset_closedCube hp) hs₁) (h' hs₁')

/-- An inner ribbon lies in the closed box. -/
theorem mem_closedCube (h : HasCutFaces D o ε) (hε : ε ≠ 0) {r : Fin D.graph.ribbons}
    (hr : r ∈ innerRibbons D o ε) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    D.strand r s ∈ boxMap o ε '' closedCube := by
  have hmaps : D.strand r '' Ioo 0 1 ⊆ boxMap o ε '' closedCube :=
    image_subset_iff.2 fun t ht =>
      image_mono (fun p hp => Replace.openCube_subset_closedCube hp) (h.mem_openCube hε hr ht)
  have := image_closure_subset_closure_image (f := D.strand r) (D.strand_contDiff r).continuous
    (mem_image_of_mem _ (show s ∈ closure (Ioo (0 : ℝ) 1) by rwa [closure_Ioo zero_ne_one]))
  exact (isClosed_boxMap_closedCube o hε).closure_subset_iff.2 hmaps this

/-- An outer ribbon meets the closed box with bases at coupons only. -/
theorem notMem_closedCube (h : HasCutFaces D o ε) (hε : ε ≠ 0) {r : Fin D.graph.ribbons}
    (hr : r ∉ innerRibbons D o ε) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hc : D.strand r s ∈ boxMap o ε '' closedCube) :
    ∃ e, s = level e ∧ ∃ c side, (r, e) ∈ D.graph.legs c side :=
  h.eq_level hε hs hc fun ho => hr ⟨s, hs, ho⟩

end HasCutFaces

variable {X Y : FreeMonoidalCategory (C × Bool)} {δ : ℝ} {Γ rest : Figure C}
  {D D₁ : Diagram A B} {o : ℝ × ℝ × ℝ} {ε : ℝ}

/-- The point of a face over a point of its row. -/
def facePoint (top : Bool) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : ℝ × ℝ × ℝ :=
  (1 / 2, a.1.2, level top)

/-- A point of a part of a straight ball on the boundary of the cube is a point of a row. -/
theorem IsStraightBall.exists_facePoint (hΓ : IsStraightBall X Y δ Γ) (hε : 0 < ε)
    (hcube : ∀ p ∈ column, boxMap o ε p ∈ openCube)
    (hfig : innerFigure D.figure = rest ⊔ Γ.map (boxMap o ε))
    (hrest : ∀ z ∈ rest.1, z.1 ∉ boxMap o ε '' columnSlab)
    (hD₁ : D₁.figure.1 ⊆ D.figure.1) {r : Fin D₁.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ × ℝ} (hp : p ∈ closedCube \ openCube)
    (he : D₁.strand r s = boxMap o ε p) :
    ∃ top, ∃ a ∈ (RibbonDiagramB.boundary (faceRow X Y top)).pts, p = facePoint top a := by
  have hz : (D₁.strand r s, (1 * outward (D₁.graph.dir r)) • deriv (D₁.strand r) s,
      (1 : ℝ) • D₁.framing r s + (0 : ℝ) • deriv (D₁.strand r) s, D₁.colouring.ribbon r) ∈
      D.figure.1 := hD₁ ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
  obtain ⟨z, hzΓ, rfl, -⟩ := mem_map_of_mem_figure hε hcube hfig hrest hz
    (show p ∈ columnSlab from ⟨hp.1.1, by linarith [hp.1.2.1], by linarith [hp.1.2.2]⟩) he
  rcases hΓ.cases hzΓ with h | ⟨top, a, ha, t, ht, e⟩
  · exact absurd ⟨h.1, by linarith [h.2.1, hΓ.pos], by linarith [h.2.2, hΓ.pos]⟩ hp.2
  · refine ⟨top, a, ha, e.trans ?_⟩
    have hy := (RibbonDiagramB.boundary_point_shape ha).2.2
    obtain ⟨hp1, hp2⟩ := hp
    rw [e] at hp1 hp2
    have h01 : t ∈ Icc (0 : ℝ) 1 := hp1.2
    have hno : t ∉ Ioo (0 : ℝ) 1 := fun h => hp2 ⟨⟨⟨by norm_num, by norm_num⟩, hy⟩, h⟩
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hno
    unfold facePoint
    cases top <;> simp only [Bool.false_eq_true, if_false, if_true] at ht <;> congr 2 <;>
      simp only [level, Bool.false_eq_true, if_false, if_true] <;>
      rcases hno with hno | hno <;> linarith [ht.1, ht.2, h01.1, h01.2, hΓ.pos, hΓ.lt]

/-- The cut ball has cut faces. -/
theorem IsStraightBall.hasCutFaces (hΓ : IsStraightBall X Y δ Γ) (hε : 0 < ε)
    (hcube : ∀ p ∈ column, boxMap o ε p ∈ openCube)
    (hfig : innerFigure D.figure = rest ⊔ Γ.map (boxMap o ε))
    (hrest : ∀ z ∈ rest.1, z.1 ∉ boxMap o ε '' columnSlab)
    (hD₁ : D₁.figure.1 ⊆ D.figure.1)
    (hsq : ∀ top, ∀ a ∈ (RibbonDiagramB.boundary (faceRow X Y top)).pts,
      ∃ c, ∃ q ∈ unitSquare, D₁.plaque c q = boxMap o ε (facePoint top a)) :
    HasCutFaces D₁ o ε := by
  rintro r s hs ⟨p, hp, he⟩
  obtain ⟨top, a, ha, rfl⟩ := hΓ.exists_facePoint hε hcube hfig hrest hD₁ hs hp he.symm
  obtain ⟨c, q, hq, hc⟩ := hsq top a ha
  obtain ⟨e, side, hleg, hse, -⟩ := D₁.strand_plaque r c s q hs hq (he.symm.trans hc.symm)
  exact ⟨e, hse, c, side, hleg⟩

/-- **Near a point of a row the ribbons are on its line.** -/
theorem IsStraightBall.line_of_near_face (hΓ : IsStraightBall X Y δ Γ) (hε : 0 < ε)
    (hcube : ∀ p ∈ column, boxMap o ε p ∈ openCube)
    (hfig : innerFigure D.figure = rest ⊔ Γ.map (boxMap o ε))
    (hrest : ∀ z ∈ rest.1, z.1 ∉ boxMap o ε '' columnSlab)
    (hD₁ : D₁.figure.1 ⊆ D.figure.1) {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ (RibbonDiagramB.boundary (faceRow X Y top)).pts) :
    ∀ᶠ p in 𝓝 (facePoint top a), ∀ (r : Fin D₁.graph.ribbons) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      D₁.strand r s = boxMap o ε p →
        p.1 = 1 / 2 ∧ p.2.1 = a.1.2 ∧ D₁.colouring.ribbon r = a.2.2.1 ∧
        (∃ x > (0 : ℝ), outward (D₁.graph.dir r) • deriv (D₁.strand r) s =
          (0, 0, x * outward a.2.2.2)) ∧
        ∃ β > (0 : ℝ), ∃ κ : ℝ, D₁.framing r s =
          β • (ε • ((1, 0, 0) : ℝ × ℝ × ℝ)) + κ • deriv (D₁.strand r) s := by
  set P := (RibbonDiagramB.boundary (faceRow X Y top)).pts
  have hy := (RibbonDiagramB.boundary_point_shape ha).2.2
  have h1 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (facePoint top a), (p.1, p.2.1) ∈ openSquare :=
    (continuous_fst.prodMk continuous_snd.fst).continuousAt.eventually_mem
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        (show ((1 / 2 : ℝ), a.1.2) ∈ openSquare from ⟨⟨by norm_num, by norm_num⟩, hy⟩))
  have h2 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (facePoint top a),
      p.2.2 ∈ (if top then Ioo (1 - δ) 2 else Ioo (-1) δ : Set ℝ) :=
    continuous_snd.snd.continuousAt.eventually_mem (by
      cases top <;> simp only [facePoint, level, Bool.false_eq_true, if_false, if_true] <;>
        exact Ioo_mem_nhds (by linarith [hΓ.pos]) (by linarith [hΓ.pos]))
  have h3 : ∀ b ∈ P, ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (facePoint top a), p.2.1 = b.1.2 → b = a := by
    intro b hb
    by_cases hab : b = a
    · exact Eventually.of_forall fun _ _ => hab
    · refine ((continuous_snd.fst).continuousAt.eventually_ne ?_).mono fun p hp h => absurd h hp
      show a.1.2 ≠ b.1.2
      exact fun e => hab ((RibbonDiagramB.boundary (faceRow X Y top)).position_injective b hb a ha
        (Prod.ext ((RibbonDiagramB.boundary_point_shape hb).1.trans
          (RibbonDiagramB.boundary_point_shape ha).1.symm) e.symm))
  filter_upwards [h1, h2, ((RibbonDiagramB.boundary (faceRow X Y top)).finite.eventually_all).2 h3]
    with p hp1 hp2 hp3 r s hs he
  have hcol : p ∈ columnSlab := by
    refine ⟨⟨Ioo_subset_Icc_self hp1.1, Ioo_subset_Icc_self hp1.2⟩, ?_⟩
    cases top <;> simp only [Bool.false_eq_true, if_false, if_true] at hp2 <;>
      constructor <;> linarith [hp2.1, hp2.2, hΓ.pos, hΓ.lt]
  have hz : (D₁.strand r s, (1 * outward (D₁.graph.dir r)) • deriv (D₁.strand r) s,
      (1 : ℝ) • D₁.framing r s + (0 : ℝ) • deriv (D₁.strand r) s, D₁.colouring.ribbon r) ∈
      D.figure.1 := hD₁ ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
  obtain ⟨z, hzΓ, rfl, hze⟩ := mem_map_of_mem_figure hε hcube hfig hrest hz hcol he
  have hline : z ∈ rowLines (faceRow X Y top) (fun a _ => a)
      (if top then Ico (1 - δ) 2 else Ioc (-1) δ) := by
    cases top <;> simp only [faceRow, Bool.false_eq_true, if_false, if_true] at hp2 ⊢
    exacts [(hΓ.bottom z).1 ⟨hzΓ, hp2.2.le⟩, (hΓ.top z).1 ⟨hzΓ, hp2.1.le⟩]
  obtain ⟨b, hb, t, -, x, hx, y, hyp, k, rfl⟩ := hline
  obtain rfl := hp3 b hb rfl
  simp only [Prod.mk.injEq, one_mul, one_smul, zero_smul, add_zero, deriv_const'] at hze
  obtain ⟨-, e2, e3, e4⟩ := hze
  have e2' : deriv (D₁.strand r) s = outward (D₁.graph.dir r) •
      ((0 : ℝ), (0 : ℝ), ε * x * outward b.2.2.2) := by
    have := congrArg (outward (D₁.graph.dir r) • ·) e2
    simp only [smul_smul, outward_mul_self, one_smul] at this
    rw [this]
    ext <;> simp
    exact Or.inl (by ring)
  refine ⟨rfl, rfl, e4, ⟨ε * x, mul_pos hε hx, ?_⟩, y, hyp,
    k / (x * outward (D₁.graph.dir r) * outward b.2.2.2), ?_⟩
  · rw [e2', smul_smul, outward_mul_self, one_smul]
  · rw [e3, e2']
    have h1 := outward_ne_zero (D₁.graph.dir r)
    have h2 := outward_ne_zero b.2.2.2
    ext <;> simp
    · ring
    · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (mul_ne_zero hx.ne' h1) h2)]
      ring

end SkeinStructure.GraphBasis

end
