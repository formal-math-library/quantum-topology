/-
The planar drawing of a network in the square of a column chart, as a diagram in the cube.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.PieceCurves
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Network
import Canon.Lemmas.RibbonGraph.Eval.Centred
import Canon.Lemmas.Analysis.Seeley.Segment

/-!
# The drawing of a strip part

In the plane `x = 1 / 2` of the cube the pieces of the ribbons and the upright coupons of a network
in the square of a column chart form a diagram from the places of the straight lines at the bottom
to those at the top, coloured and directed as the lines.  For a column part it is a planar network
of the Frobenius object.

## Main definitions

* `DefectTQFT.FRS.HeadsAt`: the colour and the direction of the line at a place.
* `DefectTQFT.FRS.pieceDiagram`: the drawing.

## Main results

* `DefectTQFT.FRS.isStripDrawing_pieceDiagram`: it draws the strip.
* `DefectTQFT.FRS.IsStripDrawing.isPlanarNetwork`: drawings of column parts are planar networks.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Function
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {Γ : ColumnChart X}
  {N : Network X} {n m : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ}

/-- A morphism between equal objects is one arrow. -/
theorem arrow_mk_eqToHom_comp {D : Type*} [Category D] {P P' Q Q' : D} (hP : P = P') (f : P' ⟶ Q)
    (hQ : Q = Q') : Arrow.mk (eqToHom hP ≫ f ≫ eqToHom hQ) = Arrow.mk f := by
  subst hP hQ
  simp

/-- At the place `x` of an edge the line carries `col` and is run upwards where `ε` is true,
downwards otherwise. -/
def HeadsAt (Γ : ColumnChart X) (N : Network X) (top : Bool) (x : ℝ) (col : C) (ε : Bool) :
    Prop :=
  ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ y > (0 : ℝ), N.strand r s = (Γ (x, level top), 0) ∧
    curveVelocity (N.strand r) s = (Γ.diff (x, level top) (0, y * outward ε), 0) ∧
    N.colouring.ribbon r = col

variable {cola : Fin n → C} {εa : Fin n → Bool} {colb : Fin m → C} {εb : Fin m → Bool}

/-- The points of the boundaries of the places are the places with their lines. -/
theorem exists_place_of_mem_pts (h : IsStripPart Γ N a b) (ht : IsEdgeHeading Γ N 1 a cola εa)
    (hb : IsEdgeHeading Γ N 0 b colb εb) (top : Bool) {y : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (hy : y ∈ (if top then placeBoundary h.strictMono.injective h.mem_Ioo cola εa
      else placeBoundary h.strictMono_bottom.injective h.mem_Ioo_bottom colb εb).pts) :
    ∃ x ∈ places a b top, y.1 = (1 / 2, x) ∧ y.2.1 = (1, 0) ∧
      HeadsAt Γ N top x y.2.2.1 y.2.2.2 := by
  cases top <;> obtain ⟨i, rfl⟩ := hy
  exacts [⟨b i, mem_range_self i, rfl, rfl, hb i⟩, ⟨a i, mem_range_self i, rfl, rfl, ht i⟩]

/-- Every place is a point of the boundary of its edge. -/
theorem exists_mem_pts (h : IsStripPart Γ N a b) (ht : IsEdgeHeading Γ N 1 a cola εa)
    (hb : IsEdgeHeading Γ N 0 b colb εb) {top : Bool} {x : ℝ} (hx : x ∈ places a b top) :
    ∃ col ε, HeadsAt Γ N top x col ε ∧ ((1 / 2, x), (1, 0), col, ε) ∈
      (if top then placeBoundary h.strictMono.injective h.mem_Ioo cola εa
        else placeBoundary h.strictMono_bottom.injective h.mem_Ioo_bottom colb εb).pts := by
  cases top <;> obtain ⟨i, rfl⟩ := hx
  exacts [⟨_, _, hb i, i, rfl⟩, ⟨_, _, ht i, i, rfl⟩]

/-- The pieces of all ribbons. -/
abbrev StripPiece (Γ : ColumnChart X) (N : Network X) {n m : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) :
    Type :=
  {p : Fin N.graph.ribbons × ℝ × ℝ // IsPiece Γ N a b p.1 p.2.1 p.2.2}

/-- The coupons in the square. -/
abbrev InnerCoupon (Γ : ColumnChart X) (N : Network X) : Type :=
  {c : Fin N.graph.coupons // N.plaque c '' unitSquare ⊆ Γ '' openSquare}

/-- The pieces are finitely many. -/
theorem finite_piece (h : IsStripPart Γ N a b) : Finite (StripPiece Γ N a b) := by
  refine ((finite_univ.prod ((finite_iUnion fun r => finite_isCut h r).prod
    (finite_iUnion fun r => finite_isCut h r))).subset ?_).to_subtype
  rintro ⟨r, α, β⟩ hp
  exact ⟨mem_univ _, mem_iUnion.2 ⟨r, hp.left⟩, mem_iUnion.2 ⟨r, hp.right⟩⟩

/-- The coordinates of a piece extend smoothly to the line. -/
theorem exists_pieceExtension (h : IsStripPart Γ N a b) (p : StripPiece Γ N a b) :
    ∃ G : ℝ → ℝ × ℝ, ContDiff ℝ ∞ G ∧ ∀ v ∈ Icc p.1.2.1 p.1.2.2,
      G v ∈ unitSquare ∧ N.strand p.1.1 v = (Γ (G v), 0) ∧ G v = Γ.inv (N.strand p.1.1 v).1 ∧
      deriv G v ≠ 0 ∧ curveVelocity (N.strand p.1.1) v = (Γ.diff (G v) (deriv G v), 0) := by
  obtain ⟨⟨r, α, β⟩, hp⟩ := p
  have hI := hp.Icc_subset
  have hR : ∀ v ∈ Icc α β, (N.strand r v).1 ∈ Γ '' (Ioo 0 1 ×ˢ Ioo (-1) 2) := fun v hv => by
    obtain ⟨q, hq, he⟩ := hp.mem_unitSquare hv
    have hin := h.inside q (unitSquare_subset_columnRect hq)
      (Or.inr (mem_iUnion.2 ⟨r, v, hI hv, he.symm⟩))
    exact ⟨q, ⟨hin, by linarith [hq.2.1], hq.2.2.trans_lt one_lt_two⟩, he⟩
  have hsub := image_mono (rectInterior_subset.trans Γ.rect_subset) (f := Γ)
  have hg : ContDiffOn ℝ ∞ (fun u => Γ.inv (N.strand r u).1) (Icc α β) := fun v hv =>
    (contDiffWithinAt_coord N (hI hv) (hsub (hR v hv))).mono hI
  obtain ⟨G₁, hG₁, e₁⟩ := Skein.KRel.exists_contDiff_extension_Icc hp.lt (contDiff_fst.comp_contDiffOn hg)
  obtain ⟨G₂, hG₂, e₂⟩ := Skein.KRel.exists_contDiff_extension_Icc hp.lt (contDiff_snd.comp_contDiffOn hg)
  refine ⟨fun u => (G₁ u, G₂ u), hG₁.prodMk hG₂, fun v hv => ?_⟩
  have he : ∀ u ∈ Icc α β, (G₁ u, G₂ u) = Γ.inv (N.strand r u).1 := fun u hu =>
    Prod.ext (e₁ u hu) (e₂ u hu)
  obtain ⟨q, hq, hqe⟩ := hp.mem_unitSquare hv
  have hgq : Γ.inv (N.strand r v).1 = q := by
    rw [← hqe, Γ.inv_apply (Γ.rect_subset (unitSquare_subset_columnRect hq))]
  obtain ⟨d, hd0, hd, hvel⟩ := h.exists_deriv_coord (hI hv) (hR v hv)
  have hder : deriv (fun u => (G₁ u, G₂ u)) v = d :=
    (uniqueDiffOn_Icc hp.lt v hv).eq_deriv _
      (((hG₁.prodMk hG₂).differentiable (by simp) v).hasDerivAt.hasDerivWithinAt)
      ((hd.mono hI).congr (fun u hu => he u hu) (he v hv))
  beta_reduce
  refine ⟨by rw [he v hv, hgq]; exact hq, ?_, he v hv, by rwa [hder], by
    rw [hder, he v hv]; exact hvel⟩
  rw [he v hv]
  exact Prod.ext (Γ.apply_inv (hsub (hR v hv))).symm
    (h.slice r v (hI hv) (image_mono rectInterior_subset (hR v hv))).1

/-- The smooth coordinates of a piece. -/
def pieceCoord (h : IsStripPart Γ N a b) (p : StripPiece Γ N a b) : ℝ → ℝ × ℝ :=
  (exists_pieceExtension h p).choose

/-- The parameter of a ribbon at a parameter of its piece. -/
def pieceParam (p : StripPiece Γ N a b) (u : ℝ) : ℝ :=
  p.1.2.1 + u * (p.1.2.2 - p.1.2.1)

/-- The length of a piece. -/
def pieceLength (p : StripPiece Γ N a b) : ℝ :=
  p.1.2.2 - p.1.2.1

/-- Pieces are of positive length. -/
theorem pieceLength_pos (p : StripPiece Γ N a b) : 0 < pieceLength p :=
  sub_pos.2 p.2.lt

/-- The parameters of a piece. -/
theorem pieceParam_mem (p : StripPiece Γ N a b) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    pieceParam p u ∈ Icc p.1.2.1 p.1.2.2 := by
  have hlt := p.2.lt
  constructor <;> unfold pieceParam <;> nlinarith [hu.1, hu.2]

/-- The parameters of a piece are parameters of its ribbon. -/
theorem pieceParam_mem_Icc (p : StripPiece Γ N a b) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    pieceParam p u ∈ Icc (0 : ℝ) 1 :=
  p.2.Icc_subset (pieceParam_mem p hu)

/-- The parameter is injective. -/
theorem pieceParam_injective (p : StripPiece Γ N a b) : Function.Injective (pieceParam p) := fun _ _ h =>
  mul_right_cancel₀ (pieceLength_pos p).ne' (add_left_cancel h)

/-- The ends of a piece are cuts. -/
theorem isCut_pieceParam_level (p : StripPiece Γ N a b) (e : Bool) :
    IsCut Γ N a b p.1.1 (pieceParam p (level e)) := by
  cases e
  · simpa [pieceParam, level] using p.2.left
  · simpa [pieceParam, level] using p.2.right

/-- Two pieces with a common point are one. -/
theorem piece_ext (h : IsStripPart Γ N a b) {p p' : StripPiece Γ N a b} (hr : p.1.1 = p'.1.1) {s : ℝ}
    (hs : s ∈ Icc p.1.2.1 p.1.2.2) (hs' : s ∈ Icc p'.1.2.1 p'.1.2.2) : p = p' := by
  obtain ⟨⟨r, α, β⟩, hp⟩ := p
  obtain ⟨⟨r', α', β'⟩, hp'⟩ := p'
  obtain rfl : r = r' := hr
  obtain ⟨rfl, rfl⟩ := hp.eq_of_mem h hp' hs hs'
  rfl

/-- The curve of a piece in the plane of the centres. -/
def pieceStrand (h : IsStripPart Γ N a b) (p : StripPiece Γ N a b) (u : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, pieceCoord h p (pieceParam p u))

/-- The curve of a piece is smooth. -/
theorem contDiff_pieceStrand (h : IsStripPart Γ N a b) (p : StripPiece Γ N a b) :
    ContDiff ℝ ∞ (pieceStrand h p) :=
  contDiff_const.prodMk ((exists_pieceExtension h p).choose_spec.1.comp
    (contDiff_const.add (contDiff_id.mul contDiff_const)))

/-- The velocity of a piece. -/
theorem deriv_pieceStrand (h : IsStripPart Γ N a b) (p : StripPiece Γ N a b) (u : ℝ) :
    deriv (pieceStrand h p) u =
      (0, pieceLength p • deriv (pieceCoord h p) (pieceParam p u)) := by
  have hG : HasDerivAt (pieceCoord h p) (deriv (pieceCoord h p) (pieceParam p u))
      (pieceParam p u) :=
    (((exists_pieceExtension h p).choose_spec.1).differentiable (by simp) _).hasDerivAt
  have hpar : HasDerivAt (pieceParam p) (pieceLength p) u := by
    unfold pieceParam pieceLength
    simpa using ((hasDerivAt_id u).mul_const (p.1.2.2 - p.1.2.1)).const_add p.1.2.1
  exact ((hasDerivAt_const u (1 / 2 : ℝ)).prodMk (hG.scomp u hpar)).deriv

/-- What the coordinates of a piece say of its ribbon. -/
theorem pieceCoord_spec (h : IsStripPart Γ N a b) (p : StripPiece Γ N a b) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    pieceCoord h p (pieceParam p u) ∈ unitSquare ∧
    N.strand p.1.1 (pieceParam p u) = (Γ (pieceCoord h p (pieceParam p u)), 0) ∧
    pieceCoord h p (pieceParam p u) = Γ.inv (N.strand p.1.1 (pieceParam p u)).1 ∧
    deriv (pieceCoord h p) (pieceParam p u) ≠ 0 ∧
    curveVelocity (N.strand p.1.1) (pieceParam p u) =
      (Γ.diff (pieceCoord h p (pieceParam p u))
        (deriv (pieceCoord h p) (pieceParam p u)), 0) :=
  (exists_pieceExtension h p).choose_spec.2 _ (pieceParam_mem p hu)

/-- A leg of a coupon ends on it. -/
theorem exists_attached (N : Network X) {c : Fin N.graph.coupons} {top : Bool}
    {b : Fin N.graph.ribbons × Bool} (hb : b ∈ N.graph.legs c top) :
    ∃ q ∈ unitSquare, N.strand b.1 (level b.2) = (N.plaque c q, 0) := by
  obtain ⟨xs, -, hxs, hF⟩ := N.legs_attached c top
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hb
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.1 hF
  have := hget i hi (hlen ▸ hi)
  simp only [List.get_eq_getElem, hie] at this
  exact ⟨_, ⟨Ioo_subset_Icc_self (hxs _ (List.getElem_mem _)), by cases top <;> simp [level]⟩,
    this.1⟩

/-- A leg of a coupon in the square is the end of a piece. -/
theorem exists_legPiece (h : IsStripPart Γ N a b) {c : InnerCoupon Γ N} {top : Bool}
    {l : Fin N.graph.ribbons × Bool} (hb : l ∈ N.graph.legs c.1 top) :
    ∃ p : StripPiece Γ N a b, p.1.1 = l.1 ∧ pieceParam p (level l.2) = level l.2 := by
  obtain ⟨q, hq, he⟩ := exists_attached N hb
  have hl : level l.2 ∈ Icc (0 : ℝ) 1 := by cases l.2 <;> simp [level]
  have hm : (N.strand l.1 (level l.2)).1 ∈ Γ '' unitSquare := by
    rw [congrArg Prod.fst he]
    exact image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      (c.2 (mem_image_of_mem _ hq))
  obtain ⟨α, β, hp, hs⟩ := exists_isPiece h hl hm
  refine ⟨⟨(l.1, α, β), hp⟩, rfl, ?_⟩
  obtain ⟨h0, h1⟩ := hp.Icc_subset hs
  cases hb' : l.2
  · rw [hb'] at hs
    simp only [pieceParam, level, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at hs ⊢
    exact le_antisymm hs.1 hp.left.1.1
  · rw [hb'] at hs
    simp only [pieceParam, level, ↓reduceIte, one_mul, add_sub_cancel] at hs ⊢
    exact le_antisymm hp.right.1.2 hs.2

/-- The piece at a leg. -/
def legPiece (h : IsStripPart Γ N a b) {c : InnerCoupon Γ N} {top : Bool}
    (l : Fin N.graph.ribbons × Bool) (hb : l ∈ N.graph.legs c.1 top) : StripPiece Γ N a b :=
  (exists_legPiece h hb).choose

/-- An end of a piece is a leg in the square or a crossing, not both. -/
theorem end_cases (h : IsStripPart Γ N a b) (p : StripPiece Γ N a b) (e : Bool) :
    (∃ (c : InnerCoupon Γ N) (top : Bool), (p.1.1, e) ∈ N.graph.legs c.1 top ∧
      pieceParam p (level e) = level e) ∨
    ∃ top, ∃ x ∈ places a b top,
      (N.strand p.1.1 (pieceParam p (level e))).1 = Γ (x, level top) := by
  have hlt := p.2.lt
  have hle : (level e : ℝ) ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  obtain ⟨-, hcut⟩ := isCut_pieceParam_level p e
  rcases hcut with hz | hz | hz
  swap
  pick_goal 3
  · exact Or.inr hz
  all_goals
    left
    have hpe : pieceParam p (level e) = level e := by
      cases e <;> simp [pieceParam, level] at hz ⊢ <;>
        linarith [p.2.left.1.1, p.2.right.1.2]
    obtain ⟨c, top, hm, hsub, -⟩ := h.end_mem_openSquare (r := p.1.1) e (by
      rw [← hpe]
      exact image_mono unitSquare_subset_columnRect (p.2.mem_unitSquare (pieceParam_mem p hle)))
    exact ⟨⟨c, hsub⟩, top, hm, hpe⟩

/-- An end of a piece at a crossing points out of the square, as the line heads, and carries its
colour. -/
theorem end_direction (h : IsStripPart Γ N a b) (p : StripPiece Γ N a b) {e top : Bool} {x : ℝ}
    (hx : x ∈ places a b top) (hi : (N.strand p.1.1 (pieceParam p (level e))).1 = Γ (x, level top))
    {col : C} {ε : Bool} (hH : HeadsAt Γ N top x col ε) :
    ε = (e == top) ∧ N.colouring.ribbon p.1.1 = col := by
  set s := pieceParam p (level e) with hs
  have hsI : s ∈ Icc (0 : ℝ) 1 := (isCut_pieceParam_level p e).1
  obtain ⟨y, -, hder, hv⟩ := h.exists_deriv_crossing hsI hx hi
  obtain ⟨r', s', hs', y', hy', hpt, hv', hcol⟩ := hH
  obtain ⟨hr, rfl⟩ :=
    h.crossing_unique hsI hs' hx (level_mem_lineSpan top) hi (congrArg Prod.fst hpt)
  subst hr
  refine ⟨?_, hcol⟩
  have hdi := Γ.rect_subset
    (rectInterior_subset (h.line_mem_interior hx (level_mem_lineSpan top)))
  have hye : y = y' * outward ε :=
    congrArg Prod.snd ((Γ.bijective_diff hdi).1 (congrArg Prod.fst (hv.symm.trans hv')))
  set g : ℝ → ℝ := fun u => outward top * ((Γ.inv (N.strand p.1.1 u).1).2 - level top) with hg
  have hderg : HasDerivAt g (outward top * y) s :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hder).sub_const _
      ).const_mul _
  have h1 : g s = 0 := by simp [hg, hi, Γ.inv_apply hdi]
  have hbelow : ∀ u ∈ Ioo p.1.2.1 p.1.2.2, g u < 0 := fun u hu => by
    obtain ⟨q, hq, hqe⟩ := p.2.mem u hu
    simp only [hg, ← hqe, Γ.inv_apply (Γ.rect_subset (openSquare_subset_columnRect hq))]
    exact outward_mul_lt hq
  have hslope := hasDerivAt_iff_tendsto_slope.1 hderg
  have hlt := p.2.lt
  -- the sign of the derivative is that of the end
  have hsign : 0 ≤ outward e * (outward top * y) := by
    cases e
    · have hs0 : s = p.1.2.1 := by simp [hs, pieceParam, level]
      have : outward top * y ≤ 0 := le_of_tendsto (hslope.mono_left (nhdsWithin_mono s
        (show Ioi s ⊆ {s}ᶜ from fun _ h' => ne_of_gt h'))) (by
        filter_upwards [Ioo_mem_nhdsGT (hs0 ▸ hlt)] with u hu
        rw [slope_def_field, h1]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [hbelow u ⟨hs0 ▸ hu.1, hu.2⟩])
          (sub_nonneg.2 hu.1.le))
      cases top <;> simp [outward] at this ⊢ <;> linarith
    · have hs1 : s = p.1.2.2 := by simp [hs, pieceParam, level]
      have : 0 ≤ outward top * y := ge_of_tendsto (hslope.mono_left (nhdsWithin_mono s
        (show Iio s ⊆ {s}ᶜ from fun _ h' => ne_of_lt h'))) (by
        filter_upwards [Ioo_mem_nhdsLT (hs1 ▸ hlt)] with u hu
        rw [slope_def_field, h1]
        exact div_nonneg_of_nonpos (by linarith [hbelow u ⟨hu.1, hs1 ▸ hu.2⟩])
          (sub_nonpos.2 hu.2.le))
      cases top <;> simp [outward] at this ⊢ <;> linarith
  rw [hye] at hsign
  cases e <;> cases top <;> cases ε <;> simp [outward] at hsign ⊢ <;> linarith

/-- The numbering of the pieces. -/
def pieceEquiv (h : IsStripPart Γ N a b) : StripPiece Γ N a b ≃ Fin (Nat.card (StripPiece Γ N a b)) :=
  haveI := finite_piece h
  Finite.equivFin _

/-- The numbering of the coupons in the square. -/
def innerEquiv (Γ : ColumnChart X) (N : Network X) :
    InnerCoupon Γ N ≃ Fin (Nat.card (InnerCoupon Γ N)) :=
  Finite.equivFin _

/-- The ribbon graph of the drawing. -/
@[reducible] def pieceGraph (h : IsStripPart Γ N a b) : RibbonGraphB where
  ribbons := Nat.card (StripPiece Γ N a b)
  coupons := Nat.card (InnerCoupon Γ N)
  dir _ := true
  annular _ := false
  legs c top := (N.graph.legs ((innerEquiv Γ N).symm c).1 top).pmap
    (fun l hb => (pieceEquiv h (legPiece h l hb), l.2)) fun _ hb => hb
  legs_nodup c top := (N.graph.legs_nodup _ top).pmap fun b hb b' hb' e => by
    have h2 : b.2 = b'.2 := (Prod.mk.inj e).2
    have h1 := congrArg (fun p => p.1.1) ((pieceEquiv h).injective (Prod.mk.inj e).1)
    simp only [(exists_legPiece h hb).choose_spec.1, (exists_legPiece h hb').choose_spec.1,
      legPiece] at h1
    exact Prod.ext h1 h2
  legs_disjoint c top c' top' hne x hx hx' := by
    obtain ⟨b, hb, rfl⟩ := List.mem_pmap.1 hx
    obtain ⟨b', hb', e⟩ := List.mem_pmap.1 hx'
    have h2 : b'.2 = b.2 := (Prod.mk.inj e).2
    have h1 := congrArg (fun p => p.1.1) ((pieceEquiv h).injective (Prod.mk.inj e).1)
    simp only [(exists_legPiece h hb).choose_spec.1, (exists_legPiece h hb').choose_spec.1,
      legPiece] at h1
    refine N.graph.legs_disjoint _ top _ top' (fun he => hne ?_) hb (Prod.ext h1 h2 ▸ hb')
    obtain ⟨hc, ht⟩ := Prod.mk.inj he
    rw [(innerEquiv Γ N).symm.injective (Subtype.ext hc), ht]
  annular_not_leg _ _ _ _ h' := absurd h' Bool.false_ne_true

/-- The colours of the pieces are those of their ribbons. -/
def pieceColour (h : IsStripPart Γ N a b) (r : Fin (pieceGraph h).ribbons) : C :=
  N.colouring.ribbon ((pieceEquiv h).symm r).1.1

/-- The colour at a leg of the drawing is that at the leg of the network. -/
theorem baseColour_pieceGraph (h : IsStripPart Γ N a b) (c : Fin (pieceGraph h).coupons)
    (top : Bool) : (pieceGraph h).baseColour (pieceColour h) c top =
      N.graph.baseColour N.colouring.ribbon ((innerEquiv Γ N).symm c).1 top := by
  unfold RibbonGraphB.baseColour
  rw [List.map_pmap]
  refine congrArg tensorList ((List.pmap_congr_left _ fun l hb h₁ h₂ => ?_).trans
    (List.pmap_eq_map (H := fun _ hb => hb)))
  have hr : pieceColour h (pieceEquiv h (legPiece h l h₁)) = N.colouring.ribbon l.1 := by
    rw [pieceColour, Equiv.symm_apply_apply]
    exact congrArg N.colouring.ribbon (exists_legPiece h h₁).choose_spec.1
  simp only [RibbonGraphB.legColour, RibbonGraphB.upward, N.dir_eq]
  generalize pieceColour h (pieceEquiv h (legPiece h l h₁)) = Y at hr ⊢
  subst hr
  rfl

/-- The colouring of the drawing. -/
def pieceColouring (h : IsStripPart Γ N a b) : (pieceGraph h).Colouring C where
  ribbon := pieceColour h
  coupon c := eqToHom (baseColour_pieceGraph h c false) ≫
    N.colouring.coupon ((innerEquiv Γ N).symm c).1 ≫ eqToHom (baseColour_pieceGraph h c true).symm

/-- The plane square of a coupon. -/
def piecePlaque (hup : IsUprightIn Γ N) (c : InnerCoupon Γ N) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2,
    (hup c.1 c.2).choose + ((hup c.1 c.2).choose_spec.choose - (hup c.1 c.2).choose) * q.1,
    (hup c.1 c.2).choose_spec.choose_spec.choose +
      ((hup c.1 c.2).choose_spec.choose_spec.choose_spec.choose -
        (hup c.1 c.2).choose_spec.choose_spec.choose) * q.2)

/-- What the square of a coupon is. -/
theorem exists_piecePlaque (hup : IsUprightIn Γ N) (c : InnerCoupon Γ N) :
    ∃ l r b t : ℝ, l < r ∧ b < t ∧
      (piecePlaque hup c = fun q => (1 / 2, l + (r - l) * q.1, b + (t - b) * q.2)) ∧
      ∀ q ∈ unitSquare, (piecePlaque hup c q).2 ∈ openSquare ∧
        N.plaque c.1 q = Γ (piecePlaque hup c q).2 := by
  obtain ⟨h1, h2, h3⟩ := (hup c.1 c.2).choose_spec.choose_spec.choose_spec.choose_spec
  exact ⟨_, _, _, _, h1, h2, rfl, fun q hq => h3 q hq⟩

/-- The derivative of an upright square. -/
theorem hasFDerivAt_uprightSquare (l r b t : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => ((1 / 2 : ℝ), l + (r - l) * q.1, b + (t - b) * q.2))
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (((r - l) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((t - b) • ContinuousLinearMap.snd ℝ ℝ ℝ))) q :=
  (hasFDerivAt_const _ q).prodMk ((((hasFDerivAt_fst).const_mul (r - l)).const_add l).prodMk
    (((hasFDerivAt_snd).const_mul (t - b)).const_add b))

/-- The velocity of a curve of the drawing at a leg. -/
theorem isLegAt_piece (h : IsStripPart Γ N a b) (hup : IsUprightIn Γ N) (c : InnerCoupon Γ N)
    {p : StripPiece Γ N a b} {e top : Bool} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hpe : pieceParam p (level e) = level e)
    (hatt : IsAttachedAt (N.strand p.1.1) (N.framing p.1.1) (N.plaque c.1) e top x) :
    IsLegAt (pieceStrand h p) (fun _ => (1, 0, 0)) (piecePlaque hup c) e top x := by
  obtain ⟨l, r, b, t, hlr, hbt, hP, hQ⟩ := exists_piecePlaque hup c
  have hsq : (x, level top) ∈ unitSquare :=
    ⟨Ioo_subset_Icc_self hx, by cases top <;> simp [level]⟩
  have hle : (level e : ℝ) ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  obtain ⟨hgS, hst, -, -, hvel⟩ := pieceCoord_spec h p hle
  obtain ⟨hq1, hq2⟩ := hQ _ hsq
  obtain ⟨hat, ⟨a', β', hβ', hcomb⟩, -⟩ := hatt
  rw [hpe] at hgS hst hvel
  have hdom : (piecePlaque hup c (x, level top)).2 ∈ Γ.dom :=
    Γ.rect_subset (openSquare_subset_columnRect hq1)
  have hgeq : pieceCoord h p (level e) = (piecePlaque hup c (x, level top)).2 :=
    Γ.injOn (Γ.rect_subset (unitSquare_subset_columnRect hgS)) hdom
      ((congrArg Prod.fst (hst.symm.trans hat)).trans hq2)
  refine ⟨?_, ?_, ?_⟩
  · rw [hP] at hgeq ⊢
    show ((1 / 2 : ℝ), pieceCoord h p (pieceParam p (level e))) = _
    rw [hpe, hgeq]
  · -- the differential of the square in the chart
    have hsd : ∀ v, squareDeriv (N.plaque c.1) (x, level top) v =
        Γ.diff (piecePlaque hup c (x, level top)).2 ((r - l) * v.1, (t - b) * v.2) := by
      intro v
      have hU : UniqueDiffWithinAt ℝ unitSquare (x, level top) :=
        ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (zero_lt_one (α := ℝ)))) _ hsq
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => (l + (r - l) * q.1, b + (t - b) * q.2))
          (((r - l) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            ((t - b) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, level top) :=
        ((hasFDerivAt_fst.const_mul (r - l)).const_add l).prodMk
          ((hasFDerivAt_snd.const_mul (t - b)).const_add b)
      have h2 := (Γ.mdifferentiableAt hdom).hasMFDerivAt
      rw [hP] at h2 ⊢
      have h3 := h2.comp (x, level top) h1.hasMFDerivAt
      exact congrArg (fun L => L v) ((h3.hasMFDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun q hq =>
          ((hQ q hq).2.trans (congrArg (fun F => Γ (F q).2) hP)))
        (hq2.trans (congrArg (fun F => Γ (F (x, level top)).2) hP))).mfderivWithin
          hU.uniqueMDiffWithinAt :)
    have hd := congrArg Prod.fst hcomb
    rw [hvel, hgeq] at hd
    simp only [hsd, Prod.smul_mk, mul_one, mul_zero, ← map_smul, ← map_add] at hd
    replace hd := (Γ.bijective_diff hdom).1 hd
    refine ⟨pieceLength p * a', pieceLength p * β', mul_pos (pieceLength_pos p) hβ', ?_⟩
    rw [hP, (hasFDerivAt_uprightSquare l r b t _).fderiv, deriv_pieceStrand, hpe]
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hd
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at e1 e2
    refine Prod.ext (by simp) (Prod.ext ?_ ?_) <;> simp
    · linear_combination (pieceLength p) * e1
    · linear_combination (pieceLength p) * e2
  · rw [hP, (hasFDerivAt_uprightSquare l r b t _).fderiv]
    simp [det3]
    nlinarith [mul_pos (sub_pos.2 hlr) (sub_pos.2 hbt)]

/-- The inner ribbons and coupons meet only at legs. -/
theorem strand_plaque_piece (h : IsStripPart Γ N a b) (hup : IsUprightIn Γ N) (p : StripPiece Γ N a b)
    (c : InnerCoupon Γ N) {u : ℝ} {q : ℝ × ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare)
    (he : pieceStrand h p u = piecePlaque hup c q) :
    ∃ (e top : Bool) (hm : (p.1.1, e) ∈ N.graph.legs c.1 top),
      legPiece h (c := c) (p.1.1, e) hm = p ∧ u = level e ∧ q.2 = level top := by
  obtain ⟨l, r, b, t, -, -, -, hQ⟩ := exists_piecePlaque hup c
  obtain ⟨-, hst, -, -, -⟩ := pieceCoord_spec h p hu
  have hN : N.strand p.1.1 (pieceParam p u) = (N.plaque c.1 q, 0) := by
    rw [hst, (hQ q hq).2, show pieceCoord h p (pieceParam p u) = (piecePlaque hup c q).2 from
      congrArg Prod.snd he]
  obtain ⟨e, top, hm, hs, hq2⟩ :=
    N.strand_plaque p.1.1 c.1 _ (pieceParam_mem_Icc p hu) q hq hN
  have hspec := (exists_legPiece h hm).choose_spec
  have hle : (level e : ℝ) ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  have hp : legPiece h (c := c) (p.1.1, e) hm = p :=
    piece_ext h hspec.1 (s := level e) (hspec.2 ▸ pieceParam_mem _ hle)
      (hs ▸ pieceParam_mem p hu)
  refine ⟨e, top, hm, hp, ?_, hq2⟩
  have h2 := hspec.2
  change pieceParam (legPiece h (c := c) (p.1.1, e) hm) (level e) = level e at h2
  rw [hp] at h2
  exact pieceParam_injective p (hs.trans h2.symm)

/-- A piece reaches an edge only at its ends that are crossings. -/
theorem exists_free_of_edge (h : IsStripPart Γ N a b) (p : StripPiece Γ N a b) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) {top : Bool}
    (h1 : (pieceCoord h p (pieceParam p u)).2 = level top) :
    ∃ (e : Bool) (x : ℝ), x ∈ places a b top ∧ u = level e ∧
      (N.strand p.1.1 (pieceParam p (level e))).1 = Γ (x, level top) := by
  obtain ⟨hS, hst, -, -, -⟩ := pieceCoord_spec h p hu
  set q := pieceCoord h p (pieceParam p u) with hq
  have hqR := unitSquare_subset_columnRect hS
  have htr : Γ q ∈ N.trace :=
    Or.inr (mem_iUnion.2 ⟨p.1.1, pieceParam p u, pieceParam_mem_Icc p hu, congrArg Prod.fst hst⟩)
  obtain ⟨ε₀, hε₀, hband⟩ := h.exists_band
  have hx := (hband top q hqR (by simp [h1, hε₀.le])).1 htr
  have hpos : (N.strand p.1.1 (pieceParam p u)).1 = Γ (q.1, level top) := by
    rw [hst, show q = (q.1, level top) from Prod.ext rfl h1]
  obtain ⟨e, he⟩ : ∃ e, u = level e := by
    by_contra hne
    push Not at hne
    have hlt : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.lt_of_ne' (hne false), hu.2.lt_of_ne (hne true)⟩
    have hin : pieceParam p u ∈ Ioo p.1.2.1 p.1.2.2 := by
      have := p.2.lt
      constructor <;> unfold pieceParam <;> nlinarith [hlt.1, hlt.2]
    exact p.2.not_isCut h hin
      ⟨pieceParam_mem_Icc p hu, Or.inr (Or.inr ⟨top, q.1, hx, hpos⟩)⟩
  subst he
  exact ⟨e, q.1, hx, rfl, hpos⟩

/-- A crossing end is free. -/
theorem not_mem_legs_of_crossing (h : IsStripPart Γ N a b) (p : StripPiece Γ N a b) {e top' : Bool}
    {x : ℝ} (hx : x ∈ places a b top')
    (hi : (N.strand p.1.1 (pieceParam p (level e))).1 = Γ (x, level top'))
    (c : Fin (pieceGraph h).coupons) (top : Bool) :
    (pieceEquiv h p, e) ∉ (pieceGraph h).legs c top := by
  intro hm
  obtain ⟨l, hb, hbe⟩ := List.mem_pmap.1 hm
  obtain ⟨h1, h2⟩ := Prod.mk.inj hbe
  have hp := (pieceEquiv h).injective h1
  have hspec := (exists_legPiece h hb).choose_spec
  change (legPiece h l hb).1.1 = l.1 ∧ _ at hspec
  obtain ⟨hr, hpe⟩ := hspec
  change pieceParam (legPiece h l hb) (level l.2) = level l.2 at hpe
  rw [hp, h2] at hpe
  have := h.mem_Ioo_of_line (pieceParam_mem_Icc p (by cases e <;> simp [level])) hx
    (level_mem_lineSpan top') hi
  rw [hpe] at this
  cases e <;> simp [level] at this

/-- An end which is no crossing is a leg. -/
theorem mem_legs_of_leg (h : IsStripPart Γ N a b) (p : StripPiece Γ N a b) {e : Bool}
    {c : InnerCoupon Γ N} {top : Bool} (hm : (p.1.1, e) ∈ N.graph.legs c.1 top)
    (hpe : pieceParam p (level e) = level e) :
    (pieceEquiv h p, e) ∈ (pieceGraph h).legs (innerEquiv Γ N c) top := by
  have hm' : (p.1.1, e) ∈ N.graph.legs ((innerEquiv Γ N).symm (innerEquiv Γ N c)).1 top := by
    rwa [Equiv.symm_apply_apply]
  refine List.mem_pmap.2 ⟨(p.1.1, e), hm', Prod.ext ?_ rfl⟩
  show pieceEquiv h _ = pieceEquiv h p
  refine congrArg (pieceEquiv h) (piece_ext h (exists_legPiece h hm').choose_spec.1 (s := level e) ?_ ?_)
  · have := (exists_legPiece h hm').choose_spec.2
    exact this ▸ pieceParam_mem _ (by cases e <;> simp [level])
  · exact hpe ▸ pieceParam_mem _ (by cases e <;> simp [level])

/-- **The planar drawing.** -/
def pieceDiagram (h : IsStripPart Γ N a b) (hup : IsUprightIn Γ N)
    (ht : IsEdgeHeading Γ N 1 a cola εa) (hb : IsEdgeHeading Γ N 0 b colb εb) :
    Diagram (placeBoundary h.strictMono_bottom.injective h.mem_Ioo_bottom colb εb)
      (placeBoundary h.strictMono.injective h.mem_Ioo cola εa) where
  graph := pieceGraph h
  colouring := pieceColouring h
  strand r := pieceStrand h ((pieceEquiv h).symm r)
  framing _ _ := (1, 0, 0)
  plaque c := piecePlaque hup ((innerEquiv Γ N).symm c)
  boundary_covered top y hy := by
    obtain ⟨x, hx, hy1, -, -⟩ := exists_place_of_mem_pts h ht hb top hy
    have hL := level_mem_lineSpan top
    obtain ⟨r, s, hs, hpt⟩ := h.exists_strand_line hx hL
    have hcr : (N.strand r s).1 = Γ (x, level top) := congrArg Prod.fst hpt
    obtain ⟨α, β, hp, hsI⟩ := exists_isPiece h hs (hcr ▸ mem_image_of_mem Γ
      (show (x, level top) ∈ unitSquare from
        ⟨Ioo_subset_Icc_self (h.mem_Ioo_places hx), by cases top <;> simp [level]⟩))
    obtain ⟨e, he⟩ : ∃ e, pieceParam ⟨(r, α, β), hp⟩ (level e) = s := by
      by_contra hne
      push Not at hne
      refine hp.not_isCut h ⟨hsI.1.lt_of_ne ?_, hsI.2.lt_of_ne ?_⟩
        ⟨hs, Or.inr (Or.inr ⟨top, x, hx, hcr⟩)⟩
      · simpa [pieceParam, level] using hne false
      · simpa [pieceParam, level] using (hne true).symm
    refine ⟨(pieceEquiv h ⟨(r, α, β), hp⟩, e), ⟨rfl, fun c t =>
      not_mem_legs_of_crossing h _ hx (he.symm ▸ hcr) c t⟩, ?_⟩
    obtain ⟨-, -, hG, -, -⟩ :=
      pieceCoord_spec h ⟨(r, α, β), hp⟩ (u := level e) (by cases e <;> simp [level])
    show pieceStrand h ((pieceEquiv h).symm _) (level e) = _
    rw [Equiv.symm_apply_apply, pieceStrand, hG, he, hcr,
      Γ.inv_apply (Γ.rect_subset (rectInterior_subset (h.line_mem_interior hx hL))), hy1]
  plaque_upward c q _ := by
    obtain ⟨l, r, b, t, -, hbt, hP, -⟩ := exists_piecePlaque hup ((innerEquiv Γ N).symm c)
    rw [hP, (hasFDerivAt_uprightSquare l r b t q).fderiv]
    simpa using hbt
  strand_contDiff r := contDiff_pieceStrand h _
  framing_contDiff _ := contDiff_const
  plaque_contDiff c := by
    obtain ⟨l, r, b, t, -, -, hP, -⟩ := exists_piecePlaque hup ((innerEquiv Γ N).symm c)
    rw [hP]
    fun_prop
  framing_independent r u hu := by
    obtain ⟨-, -, -, hd, -⟩ := pieceCoord_spec h ((pieceEquiv h).symm r) hu
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    rw [deriv_pieceStrand, Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk] at hxy
    obtain ⟨hy, hx⟩ := Prod.mk.inj hxy
    obtain rfl : y = 0 := by simpa using hy
    refine ⟨?_, rfl⟩
    by_contra hx0
    exact hd (by simpa [hx0, (pieceLength_pos _).ne', Prod.ext_iff] using hx)
  plaque_immersion c q _ := by
    obtain ⟨l, r, b, t, hlr, hbt, hP, -⟩ := exists_piecePlaque hup ((innerEquiv Γ N).symm c)
    rw [hP, (hasFDerivAt_uprightSquare l r b t q).fderiv]
    intro v v' hv
    simp only [ContinuousLinearMap.prod_apply, smul_eq_mul, _root_.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.mk.injEq] at hv
    exact Prod.ext (mul_left_cancel₀ (sub_pos.2 hlr).ne' hv.2.1)
      (mul_left_cancel₀ (sub_pos.2 hbt).ne' hv.2.2)
  annular_periodic r hr := absurd hr Bool.false_ne_true
  strand_injective r r' u u' hu hu' he := by
    obtain ⟨-, h1, -, -, -⟩ := pieceCoord_spec h ((pieceEquiv h).symm r) hu
    obtain ⟨-, h2, -, -, -⟩ := pieceCoord_spec h ((pieceEquiv h).symm r') hu'
    have hN : N.strand ((pieceEquiv h).symm r).1.1 (pieceParam ((pieceEquiv h).symm r) u) =
        N.strand ((pieceEquiv h).symm r').1.1 (pieceParam ((pieceEquiv h).symm r') u') := by
      rw [h1, h2, show pieceCoord h ((pieceEquiv h).symm r) _ =
        pieceCoord h ((pieceEquiv h).symm r') _ from congrArg Prod.snd he]
    obtain ⟨hr, hs⟩ := N.strand_injective _ _ _ (pieceParam_mem_Icc _ hu) _
      (pieceParam_mem_Icc _ hu') hN
    have hp := piece_ext h hr (pieceParam_mem _ hu) (hs ▸ pieceParam_mem _ hu')
    obtain rfl := (pieceEquiv h).symm.injective hp
    exact ⟨rfl, Or.inl (pieceParam_injective _ hs)⟩
  plaque_injective c c' q q' hq hq' he := by
    obtain ⟨l, r, b, t, -, -, -, hQ⟩ := exists_piecePlaque hup ((innerEquiv Γ N).symm c)
    obtain ⟨l', r', b', t', -, -, -, hQ'⟩ := exists_piecePlaque hup ((innerEquiv Γ N).symm c')
    obtain ⟨hc, hqq⟩ := N.plaque_injective _ _ q hq q' hq'
      (by rw [(hQ q hq).2, (hQ' q' hq').2, congrArg Prod.snd he])
    exact ⟨(innerEquiv Γ N).symm.injective (Subtype.ext hc), hqq⟩
  strand_plaque r c u q hu hq he := by
    obtain ⟨e, top, hm, hp, hue, hqt⟩ := strand_plaque_piece h hup _ _ hu hq he
    refine ⟨e, top, List.mem_pmap.2 ⟨_, hm, Prod.ext ?_ rfl⟩, hue, hqt⟩
    rw [hp, Equiv.apply_symm_apply]
  legs_attached c top := by
    obtain ⟨xs, hs, hxs, hF⟩ := N.legs_attached ((innerEquiv Γ N).symm c).1 top
    refine ⟨xs, hs, hxs, ?_⟩
    obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.1 hF
    refine List.forall₂_iff_get.2 ⟨by rw [List.length_pmap, hlen], fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_pmap]
    have hi : i < (N.graph.legs ((innerEquiv Γ N).symm c).1 top).length := hlen ▸ h2
    have hb := List.getElem_mem hi
    obtain ⟨hr, hpe⟩ := (exists_legPiece h hb).choose_spec
    have hatt := hget i hi h2
    simp only [List.get_eq_getElem] at hatt
    rw [Equiv.symm_apply_apply]
    exact isLegAt_piece h hup _ (hxs _ (List.getElem_mem _)) hpe (hr.symm ▸ hatt)
  strand_mem_openCube r u hu hfree := by
    obtain ⟨hS, hst, -, -, -⟩ := pieceCoord_spec h ((pieceEquiv h).symm r) hu
    have hin := h.inside _ (unitSquare_subset_columnRect hS) (Or.inr (mem_iUnion.2
      ⟨_, _, pieceParam_mem_Icc _ hu, congrArg Prod.fst hst⟩))
    have hedge : ∀ top, (pieceCoord h ((pieceEquiv h).symm r)
        (pieceParam ((pieceEquiv h).symm r) u)).2 ≠ level top := fun top h1 => by
      obtain ⟨e, x, hx, hue, hi⟩ := exists_free_of_edge h _ hu h1
      refine hfree e ⟨rfl, fun c t hm => ?_⟩ hue
      exact not_mem_legs_of_crossing h _ hx hi c t (by rwa [Equiv.apply_symm_apply])
    exact ⟨⟨⟨by norm_num [pieceStrand], by norm_num [pieceStrand]⟩, hin⟩,
      hS.2.1.lt_of_ne' (hedge false), hS.2.2.lt_of_ne (hedge true)⟩
  plaque_mem_openCube c q hq := by
    obtain ⟨l, r, b, t, -, -, hP, hQ⟩ := exists_piecePlaque hup ((innerEquiv Γ N).symm c)
    obtain ⟨h1, h2⟩ := (hQ q hq).1
    exact ⟨⟨⟨by rw [hP]; norm_num, by rw [hP]; norm_num⟩, h1⟩, h2⟩
  free_end l hl := by
    obtain ⟨r, e⟩ := l
    rcases end_cases h ((pieceEquiv h).symm r) e with ⟨c, top, hm, hpe⟩ | ⟨top, x, hx, hi⟩
    · refine absurd ?_ (hl.2 (innerEquiv Γ N c) top)
      simpa using mem_legs_of_leg h _ hm hpe
    obtain ⟨col, ε, hH, hmem⟩ := exists_mem_pts h ht hb hx
    obtain ⟨hε, hcol⟩ := end_direction h _ hx hi hH
    refine ⟨top, ((1 / 2, x), (1, 0), col, ε), hmem, hcol, ?_, ?_⟩
    · simp [RibbonGraphB.upward, hε]
    set p := (pieceEquiv h).symm r with hp
    have hle : (level e : ℝ) ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
    have hL := level_mem_lineSpan top
    have hpt : pieceStrand h p (level e) = (1 / 2, x, level top) := by
      rw [pieceStrand, (pieceCoord_spec h p hle).2.2.1, hi,
        Γ.inv_apply (Γ.rect_subset (rectInterior_subset (h.line_mem_interior hx hL)))]
    refine ⟨hpt, rfl, ?_⟩
    have hev := h.eventually_fst_eq (pieceParam_mem_Icc p hle) hx hL hi
    have hcont : Tendsto (pieceParam p) (𝓝[Icc 0 1] (level e))
        (𝓝[Icc 0 1] (pieceParam p (level e))) :=
      ((show Continuous (pieceParam p) by unfold pieceParam; fun_prop).continuousWithinAt
        ).tendsto_nhdsWithin fun u hu => pieceParam_mem_Icc p hu
    filter_upwards [hcont.eventually hev, self_mem_nhdsWithin] with u hu huI
    refine ⟨rfl, ?_, rfl⟩
    show (pieceCoord h p (pieceParam p u)).1 = x
    rw [(pieceCoord_spec h p huI).2.2.1]
    exact hu

/-- The squares of the drawing are upright in the plane of the centres. -/
theorem plaque_pieceDiagram (h : IsStripPart Γ N a b) (hup : IsUprightIn Γ N)
    (ht : IsEdgeHeading Γ N 1 a cola εa) (hb : IsEdgeHeading Γ N 0 b colb εb)
    (c : Fin (pieceDiagram h hup ht hb).graph.coupons) (q : ℝ × ℝ) :
    ((pieceDiagram h hup ht hb).plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ ((pieceDiagram h hup ht hb).plaque c) q (0, 1) = (0, 0, s) := by
  obtain ⟨l, r, b', t, -, hbt, hP, -⟩ := exists_piecePlaque hup ((innerEquiv Γ N).symm c)
  refine ⟨congrArg Prod.fst (congrFun hP q), t - b', sub_pos.2 hbt, ?_⟩
  show fderiv ℝ (piecePlaque hup _) q (0, 1) = _
  rw [hP, (hasFDerivAt_uprightSquare l r b' t q).fderiv]
  simp

/-- **The points of the drawing are those of the network in the square.** -/
theorem planarTrace_pieceDiagram (h : IsStripPart Γ N a b) (hup : IsUprightIn Γ N)
    (ht : IsEdgeHeading Γ N 1 a cola εa) (hb : IsEdgeHeading Γ N 0 b colb εb) :
    FrobeniusNetwork.planarTrace (pieceDiagram h hup ht hb) = Γ ⁻¹' N.trace ∩ unitSquare := by
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ (hx | hx)
    · obtain ⟨r, u, hu, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨hS, hst, -, -, -⟩ := pieceCoord_spec h ((pieceEquiv h).symm r) hu
      exact ⟨Or.inr (mem_iUnion.2 ⟨_, _, pieceParam_mem_Icc _ hu, congrArg Prod.fst hst⟩), hS⟩
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨l, r, b, t, -, -, -, hQ⟩ := exists_piecePlaque hup ((innerEquiv Γ N).symm c)
      exact ⟨Or.inl (mem_iUnion.2 ⟨_, q, hq, (hQ q hq).2⟩),
        Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hQ q hq).1⟩
  · have hqR := unitSquare_subset_columnRect hq.2
    rcases hq.1 with hx | hx
    · obtain ⟨c, q', hq', he⟩ := mem_iUnion.1 hx
      rcases h.coupon c with hsub | hdis
      · obtain ⟨l, r, b, t, -, -, -, hQ⟩ := exists_piecePlaque hup ⟨c, hsub⟩
        refine Or.inr (mem_iUnion.2 ⟨innerEquiv Γ N ⟨c, hsub⟩, q', hq', ?_⟩)
        show (piecePlaque hup ((innerEquiv Γ N).symm _) q').2 = q
        rw [Equiv.symm_apply_apply]
        exact Γ.injOn (Γ.rect_subset (openSquare_subset_columnRect (hQ q' hq').1))
          (Γ.rect_subset hqR) ((hQ q' hq').2.symm.trans he)
      · exact absurd (he ▸ mem_image_of_mem Γ hqR)
          (hdis.notMem_of_mem_left (mem_image_of_mem _ hq'))
    · obtain ⟨r, s, hs, he⟩ := mem_iUnion.1 hx
      obtain ⟨α, β, hp, hsI⟩ := exists_isPiece h hs (he ▸ mem_image_of_mem Γ hq.2)
      have hlt := hp.lt
      refine Or.inl (mem_iUnion.2 ⟨pieceEquiv h ⟨(r, α, β), hp⟩, (s - α) / (β - α), ?_, ?_⟩)
      · exact ⟨div_nonneg (by linarith [hsI.1]) (by linarith),
          (div_le_one (by linarith)).2 (by linarith [hsI.2])⟩
      show (pieceStrand h ((pieceEquiv h).symm _) _).2 = q
      rw [Equiv.symm_apply_apply]
      have hu : (s - α) / (β - α) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hsI.1])
        (by linarith), (div_le_one (by linarith)).2 (by linarith [hsI.2])⟩
      have hs' : pieceParam (⟨(r, α, β), hp⟩ : StripPiece Γ N a b) ((s - α) / (β - α)) = s := by
        simp only [pieceParam]
        field_simp [(sub_pos.2 hlt).ne']
        ring
      show pieceCoord h _ (pieceParam _ _) = q
      rw [(pieceCoord_spec h _ hu).2.2.1, hs']
      show Γ.inv (N.strand r s).1 = q
      rw [show (N.strand r s).1 = Γ q from he, Γ.inv_apply (Γ.rect_subset hqR)]

/-- **The drawing draws the strip.** -/
theorem isStripDrawing_pieceDiagram (h : IsStripPart Γ N a b) (hup : IsUprightIn Γ N)
    (ht : IsEdgeHeading Γ N 1 a cola εa) (hb : IsEdgeHeading Γ N 0 b colb εb) :
    IsStripDrawing Γ N (pieceDiagram h hup ht hb) where
  dir _ := rfl
  annular _ := rfl
  inPlane r s _ := ⟨rfl, one_pos⟩
  ribbon r := by
    refine ⟨((pieceEquiv h).symm r).1.1, rfl, fun u hu => ?_⟩
    obtain ⟨hS, hst, -, -, hvel⟩ := pieceCoord_spec h ((pieceEquiv h).symm r) hu
    refine ⟨_, pieceParam_mem_Icc _ hu, hS, hst, _, pieceLength_pos ((pieceEquiv h).symm r), ?_⟩
    show _ = (Γ.diff (pieceStrand h _ u).2 (deriv (pieceStrand h _) u).2, (0 : ℝ))
    rw [hvel, deriv_pieceStrand, map_smul]
    simp [pieceStrand]
  coupon c := by
    obtain ⟨l, r, b', t, hlr, hbt, hP, hQ⟩ := exists_piecePlaque hup ((innerEquiv Γ N).symm c)
    refine ⟨((innerEquiv Γ N).symm c).1, ((innerEquiv Γ N).symm c).2,
      ⟨l, r, b', t, hlr, hbt, fun q hq => ⟨congrFun hP q, ?_⟩⟩, arrow_mk_eqToHom_comp _ _ _,
      fun top => ?_⟩
    · rw [(hQ q hq).2, congrFun hP q]
    · refine List.forall₂_iff_get.2 ⟨List.length_pmap .., fun i h1 h2 => ?_⟩
      simp only [List.get_eq_getElem, pieceDiagram, List.getElem_pmap]
      obtain ⟨hr, hpe⟩ := (exists_legPiece h (List.getElem_mem h2)).choose_spec
      set p := legPiece h _ (List.getElem_mem h2) with hp
      refine ⟨trivial, ?_, ?_⟩
      · rw [Equiv.symm_apply_apply, pieceStrand]
        obtain ⟨-, hst, -, -, -⟩ := pieceCoord_spec h p
          (u := level ((N.graph.legs ((innerEquiv Γ N).symm c).1 top)[i]).2)
          (by cases ((N.graph.legs ((innerEquiv Γ N).symm c).1 top)[i]).2 <;> simp [level])
        rw [← hst, hp]
        exact congrArg₂ N.strand hr.symm hpe.symm
      · show pieceColour h _ = _
        rw [pieceColour, Equiv.symm_apply_apply]
        exact congrArg N.colouring.ribbon hr
  trace_eq := planarTrace_pieceDiagram h hup ht hb

/-- **A drawing of a column part is a planar network.** -/
theorem IsStripDrawing.isPlanarNetwork (h : IsColumnPart Γ N a) {B B' : Boundary C}
    {T : Diagram B B'} (hT : IsStripDrawing Γ N T) :
    FrobeniusNetwork.IsPlanarNetwork A T where
  annular := hT.annular
  colour r := by
    obtain ⟨r₀, hcol, hpts⟩ := hT.ribbon r
    obtain ⟨s, hs, hS, hst, -⟩ := hpts 0 (left_mem_Icc.2 zero_le_one)
    exact hcol.trans (h.slice r₀ s hs (hst ▸
      mem_image_of_mem Γ (unitSquare_subset_columnRect hS))).2.2
  dir r _ _ _ _ := hT.dir r
  inPlane := hT.inPlane
  upright c := by
    obtain ⟨c₀, -, ⟨l, r, b', t, hlr, hbt, hq⟩, -⟩ := hT.coupon c
    exact ⟨l, r, b', t, hlr, hbt, fun q hq' => (hq q hq').1⟩
  coupon c := by
    obtain ⟨c₀, hsub, -, hmk, hlegs⟩ := hT.coupon c
    have h0m : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare :=
      ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
    have hfan : N.IsFanOrEdge c₀ := ((h.coupon c₀).resolve_right fun hdis =>
      hdis.notMem_of_mem_left (mem_image_of_mem _ h0m) (image_mono openSquare_subset_columnRect
        (hsub (mem_image_of_mem _ h0m)))).2
    have hmap : ∀ {top e} {M : List (Fin N.graph.ribbons)},
        N.graph.legs c₀ top = M.map (fun r => (r, e)) →
        T.graph.legs c top = ((T.graph.legs c top).map Prod.fst).map (fun r => (r, e)) ∧
          (T.graph.legs c top).length = M.length := by
      intro top e M hM
      have hF := hlegs top
      refine ⟨?_, by rw [hF.length_eq, hM, List.length_map]⟩
      rw [List.map_map]
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      have := (List.forall₂_iff_get.1 hF).2 i h1 (hF.length_eq ▸ h1)
      simp only [List.get_eq_getElem, hM, List.getElem_map] at this
      simp only [List.getElem_map, comp_apply]
      exact Prod.ext rfl this.1
    rcases hfan with ⟨m, top, hlen, ⟨h0, h1⟩, hA⟩ | ⟨x, y, ⟨h0, h1⟩, hA⟩
    · exact Or.inl ⟨m, _, (List.length_map _).trans ((hmap h1).2.trans hlen),
        List.length_eq_zero_iff.1 ((hlegs false).length_eq.trans (by simp [h0])), (hmap h1).1,
        hmk.trans hA⟩
    · have h0' : N.graph.legs c₀ false = [x, y].map fun r => (r, true) := by simpa using h0
      obtain ⟨hL, hlen⟩ := hmap h0'
      obtain ⟨x', y', hxy⟩ : ∃ x' y', T.graph.legs c false = [x', y'] :=
        List.length_eq_two.1 hlen
      refine Or.inr ⟨x'.1, y'.1, ?_, List.length_eq_zero_iff.1
        ((hlegs true).length_eq.trans (by simp [h1])), hmk.trans hA⟩
      rw [hL, hxy]
      rfl

end DefectTQFT.FRS

end
