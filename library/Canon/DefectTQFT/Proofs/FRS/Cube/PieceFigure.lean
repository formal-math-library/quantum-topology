/-
The figure of a network over a column is the image of the column figure of its drawing.
-/
import Canon.DefectTQFT.Proofs.FRS.DrawingFamily
import Canon.DefectTQFT.Proofs.FRS.Transport.Cobordism
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.PieceDiagram

/-!
# The column figure of a strip part

Space is mapped to `X × ℝ` by a column chart in the plane of the centres and by the height along
the first axis.  Over the slab of the column a network shows the drawing of its strip and the
straight lines above and below it, which carry the colours and directions they have at the edges
of the square.

## Main definitions

* `DefectTQFT.FRS.columnMap Γ δ`: the map of space.
* `DefectTQFT.FRS.RunsAt Γ N x col b t`: the colour and direction of a line at a height.

## Main results

* `DefectTQFT.FRS.exists_deriv_line_heading`: the lines are run as they head.
* `DefectTQFT.FRS.strandFigure_columnMap`, `DefectTQFT.FRS.couponFigure_columnMap`: the figures.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Function
open DGGPR.Spanning (column columnSlab)
open DefectTQFT.RT (drawingColumn)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {Γ : ColumnChart X}
  {N : Network X} {n m : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ}
  {cola : Fin n → C} {εa : Fin n → Bool} {colb : Fin m → C} {εb : Fin m → Bool}

/-- The line over the place `x` carries `col` and is run by the direction `d` at the height `t`. -/
def RunsAt (Γ : ColumnChart X) (N : Network X) (x : ℝ) (col : C) (d : Bool) (t : ℝ) : Prop :=
  ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ y, 0 < y * outward d ∧ N.strand r s = (Γ (x, t), 0) ∧
    curveVelocity (N.strand r) s = (Γ.diff (x, t) (0, y), 0) ∧ N.colouring.ribbon r = col

/-- A point of a line is run one way. -/
theorem exists_runsAt (h : IsStripPart Γ N a b) {top : Bool} {x : ℝ} (hx : x ∈ places a b top)
    {t : ℝ} (ht : t ∈ lineSpan top) : ∃ col d, RunsAt Γ N x col d t := by
  obtain ⟨r, s, hs, hpt⟩ := h.exists_strand_line hx ht
  obtain ⟨y, hy, -, hv⟩ := h.exists_deriv_line hs hx ht (congrArg Prod.fst hpt)
  rcases hy.lt_or_gt with hneg | hpos
  · exact ⟨_, false, r, s, hs, y, by simp [outward, hneg], hpt, hv, rfl⟩
  · exact ⟨_, true, r, s, hs, y, by simp [outward, hpos], hpt, hv, rfl⟩

/-- A point of a line is run in one way only. -/
theorem RunsAt.unique (h : IsStripPart Γ N a b) {top : Bool} {x : ℝ} (hx : x ∈ places a b top)
    {col col' : C} {d d' : Bool} {t : ℝ} (ht : t ∈ lineSpan top) (hd : RunsAt Γ N x col d t)
    (hd' : RunsAt Γ N x col' d' t) : col = col' ∧ d = d' := by
  obtain ⟨r, s, hs, y, hy, hq, hv, rfl⟩ := hd
  obtain ⟨r', s', hs', y', hy', hq', hv', rfl⟩ := hd'
  obtain ⟨rfl, rfl⟩ := N.strand_injective r r' s hs s' hs' (hq.trans hq'.symm)
  obtain rfl : y = y' := congrArg Prod.snd ((Γ.bijective_diff
    (Γ.rect_subset (rectInterior_subset (h.line_mem_interior hx ht)))).1
      (congrArg Prod.fst (hv.symm.trans hv')))
  refine ⟨rfl, ?_⟩
  cases d <;> cases d' <;> simp [outward] at hy hy' ⊢ <;> linarith

/-- The colour and the way of running are locally constant along a line. -/
theorem RunsAt.eventually (h : IsStripPart Γ N a b) {top : Bool} {x : ℝ}
    (hx : x ∈ places a b top) {col : C} {d : Bool} {t : ℝ} (ht : t ∈ lineSpan top)
    (hd₀ : RunsAt Γ N x col d t) :
    ∀ᶠ t' in 𝓝 t, t' ∈ lineSpan top → RunsAt Γ N x col d t' := by
  obtain ⟨r, s, hs, y, hy, hpt, hv, hcol⟩ := hd₀
  have hq : (N.strand r s).1 = Γ (x, t) := congrArg Prod.fst hpt
  have hI := h.line_mem_interior hx ht
  have hdt := Γ.rect_subset (rectInterior_subset hI)
  obtain ⟨y₁, hy0, hd, hv₁⟩ := h.exists_deriv_line hs hx ht hq
  obtain rfl : y₁ = y :=
    congrArg Prod.snd ((Γ.bijective_diff hdt).1 (congrArg Prod.fst (hv₁.symm.trans hv)))
  have hsI := h.mem_Ioo_of_line hs hx ht hq
  set g₂ : ℝ → ℝ := fun u => (Γ.inv (N.strand r u).1).2 with hg₂
  set J := Ioo (0 : ℝ) 1 ∩
    (fun u => (N.strand r u).1) ⁻¹' (Γ '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2)) with hJ
  have hJo : IsOpen J :=
    ((continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn).mono
      Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo
      (Γ.isOpen_image (isOpen_Ioo.prod isOpen_Ioo) (rectInterior_subset.trans Γ.rect_subset))
  have hsJ : s ∈ J := ⟨hsI, show (N.strand r s).1 ∈ Γ '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2) from
    hq.symm ▸ mem_image_of_mem Γ hI⟩
  have hsm : ContDiffOn ℝ ∞ g₂ J := fun u hu => (contDiff_snd.contDiffAt.comp_contDiffWithinAt u
    (contDiffWithinAt_coord N (Ioo_subset_Icc_self hu.1)
      (image_mono (rectInterior_subset.trans Γ.rect_subset) hu.2))).mono
        (inter_subset_left.trans Ioo_subset_Icc_self)
  have hdat : HasDerivAt g₂ y₁ s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
      (hd.hasDerivAt (Icc_mem_nhds hsI.1 hsI.2))
  have hgs : g₂ s = t := by simp only [hg₂, hq, Γ.inv_apply hdt]
  have hcd : ContinuousAt (deriv g₂) s :=
    ContinuousOn.continuousAt (hsm.continuousOn_deriv_of_isOpen hJo (by simp)) (hJo.mem_nhds hsJ)
  have hline : ∀ᶠ u in 𝓝 s, (Γ.inv (N.strand r u).1).1 = x := by
    rw [← nhdsWithin_eq_nhds.2 (Icc_mem_nhds hsI.1 hsI.2)]
    exact h.eventually_fst_eq hs hx ht hq
  have hpos : ∀ᶠ u in 𝓝 s, 0 < deriv g₂ u * outward d :=
    (hcd.mul continuousAt_const).eventually
      (lt_mem_nhds (show 0 < deriv g₂ s * outward d by rwa [hdat.deriv]))
  have himg : g₂ '' {u | u ∈ J ∧ 0 < deriv g₂ u * outward d ∧
      (Γ.inv (N.strand r u).1).1 = x} ∈ 𝓝 t := by
    rw [← hgs, ← ((hsm.contDiffAt (hJo.mem_nhds hsJ)).hasStrictDerivAt' hdat
      (by simp)).map_nhds_eq hy0]
    exact image_mem_map (Eventually.and (hJo.mem_nhds hsJ) (hpos.and hline))
  filter_upwards [himg] with t' ⟨u, ⟨hu, hux, hu1⟩, hut⟩ ht'
  have huI : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu.1
  obtain ⟨q, hqI, hqe⟩ := hu.2
  have hqu : (N.strand r u).1 = Γ (x, t') := by
    rw [show (x, t') = q from ?_]
    · exact hqe.symm
    · have hinv : Γ.inv (N.strand r u).1 = q := by
        rw [show (N.strand r u).1 = Γ q from hqe.symm,
          Γ.inv_apply (Γ.rect_subset (rectInterior_subset hqI))]
      rw [← hinv]
      exact Prod.ext hu1.symm hut.symm
  obtain ⟨y', -, hd', hv'⟩ := h.exists_deriv_line huI hx ht' hqu
  refine ⟨r, u, huI, y', ?_, Prod.ext hqu (h.slice r u huI (hqu ▸ mem_image_of_mem Γ
    (rectInterior_subset (h.line_mem_interior hx ht')))).1, hv', hcol⟩
  have hd2 : HasDerivAt g₂ y' u := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u
    (hd'.hasDerivAt (Icc_mem_nhds hu.1.1 hu.1.2))
  rwa [hd2.deriv] at hux

/-- **The lines are run as they head, with their colours.** -/
theorem exists_deriv_line_heading (h : IsStripPart Γ N a b) {top : Bool} {x : ℝ}
    (hx : x ∈ places a b top) {col : C} {d : Bool} (hH : HeadsAt Γ N top x col d) {t : ℝ}
    (ht : t ∈ lineSpan top) : RunsAt Γ N x col d t := by
  have h1 : RunsAt Γ N x col d (level top) := by
    obtain ⟨r, s, hs, y, hy, hpt, hv, hcol⟩ := hH
    refine ⟨r, s, hs, _, ?_, hpt, hv, hcol⟩
    cases d <;> simp [outward, hy]
  let U : Set ℝ := interior {t | t ∈ lineSpan top → RunsAt Γ N x col d t}
  let V : Set ℝ := interior {t | t ∈ lineSpan top → ¬ RunsAt Γ N x col d t}
  have hU : ∀ t ∈ lineSpan top, RunsAt Γ N x col d t → t ∈ U := fun t ht hd =>
    mem_interior_iff_mem_nhds.2 (hd.eventually h hx ht)
  by_contra hb
  have hV : ∀ t ∈ lineSpan top, ¬ RunsAt Γ N x col d t → t ∈ V := fun u hu hn => by
    obtain ⟨col', d', hb'⟩ := exists_runsAt h hx hu
    refine mem_interior_iff_mem_nhds.2 ((hb'.eventually h hx hu).mono fun v hv hvs hv' => ?_)
    obtain ⟨rfl, rfl⟩ := hv'.unique h hx hvs (hv hvs)
    exact hn hb'
  obtain ⟨u, huL, hu1, hu2⟩ := isPreconnected_lineSpan top U V isOpen_interior isOpen_interior
    (fun u hu => by
      by_cases h' : RunsAt Γ N x col d u
      exacts [Or.inl (hU u hu h'), Or.inr (hV u hu h')])
    ⟨_, level_mem_lineSpan top, hU _ (level_mem_lineSpan top) h1⟩ ⟨t, ht, hV t ht hb⟩
  exact interior_subset hu2 huL (interior_subset hu1 huL)

/-- The map of space given by a column chart and the height along the first axis. -/
def columnMap (Γ : ColumnChart X) (δ : ℝ) (p : ℝ × ℝ × ℝ) : X.carrier × ℝ :=
  (Γ p.2, δ * (2 * p.1 - 1))

/-- The inside of the slab over the rectangle. -/
def columnSlice : Set (ℝ × ℝ) :=
  Icc 0 1 ×ˢ Ioo (-1) 2

/-- A point of the slab projects into the slice. -/
theorem snd_mem_columnSlice {p : ℝ × ℝ × ℝ} (hp : p ∈ columnSlab) : p.2 ∈ columnSlice :=
  ⟨hp.1.2, hp.2⟩

/-- A point of the slice is in the rectangle. -/
theorem columnSlice_subset : columnSlice ⊆ columnRect :=
  Set.prod_mono Subset.rfl Ioo_subset_Icc_self

omit [RightRigidCategory C] in
/-- The differential of the map of space. -/
theorem mfderiv_columnMap {δ : ℝ} {p : ℝ × ℝ × ℝ} (hp : p.2 ∈ Γ.dom) (v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (columnMap Γ δ) p v :
      EuclideanSpace ℝ (Fin 2) × ℝ) = (Γ.diff p.2 v.2, δ * (2 * v.1)) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (fun p : ℝ × ℝ × ℝ => Γ p.2) p
      ((Γ.diff p.2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) :=
    (Γ.mdifferentiableAt hp).hasMFDerivAt.comp p hasFDerivAt_snd.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) (fun p : ℝ × ℝ × ℝ => δ * (2 * p.1 - 1)) p
      (δ • ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) :=
    (((hasFDerivAt_fst.const_mul (2 : ℝ)).sub_const 1).const_mul δ).hasMFDerivAt
  unfold columnMap
  rw [(h1.prodMk h2).mfderiv]
  rfl

/-- A strand of the network over the slab is in the plane of the centres. -/
theorem exists_coord_of_mem_slab (h : IsStripPart Γ N a b) {δ : ℝ} (hδ : δ ≠ 0)
    {r : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ columnSlab) (he : N.strand r s = columnMap Γ δ p) :
    p.1 = 1 / 2 ∧ Γ.inv (N.strand r s).1 = p.2 ∧
      p.2 ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2 ∧ N.framing r s = (0, 1) := by
  have hq : (N.strand r s).1 = Γ p.2 := congrArg Prod.fst he
  have hR := columnSlice_subset (snd_mem_columnSlice hp)
  obtain ⟨h0, hν⟩ := h.slice r s hs (hq ▸ mem_image_of_mem Γ hR)
  have hin := h.inside _ hR (Or.inr (mem_iUnion.2 ⟨r, s, hs, hq⟩))
  have hx : δ * (2 * p.1 - 1) = 0 := (congrArg Prod.snd he).symm.trans h0
  refine ⟨?_, by rw [hq, Γ.inv_apply (Γ.rect_subset hR)], ⟨hin, hp.2⟩, hν⟩
  have := (mul_eq_zero.1 hx).resolve_left hδ
  linarith

omit [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]
  [RightRigidCategory C] in
/-- The ribbons of a column figure are those of the figure and the lines over the boundaries. -/
theorem mem_drawingColumn_iff {B B' : Boundary C} {F : Figure C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (drawingColumn B B' F).1 ↔ z.1 ∈ columnSlab ∧ (z ∈ F.1 ∨ ∃ top : Bool,
      z ∈ ((if top then B' else B).cylinder.map (DGGPR.Spanning.shift (outward top))).1) := by
  simp only [drawingColumn, mem_ofPred_eq, mem_union, Bool.exists_bool, outward,
    Bool.false_eq_true, ↓reduceIte]
  tauto

/-- The derivative of a vertical shift. -/
theorem fderiv_shift (c : ℝ) (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (DGGPR.Spanning.shift c) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) :=
  (hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp p hasFDerivAt_snd).prodMk
    ((hasFDerivAt_snd.comp p hasFDerivAt_snd).add_const c)) |>.congr_fderiv
      (by ext <;> simp) : HasFDerivAt (DGGPR.Spanning.shift c)
        (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p).fderiv

/-- **The ribbons over the column are those of the drawing and the lines.** -/
theorem strandFigure_columnMap (h : IsStripPart Γ N a b) (hup : IsUprightIn Γ N)
    (hta : IsEdgeHeading Γ N 1 a cola εa) (htb : IsEdgeHeading Γ N 0 b colb εb) {δ : ℝ}
    (hδ : 0 < δ) {hgt : X.carrier → ℝ} (hpos : ∀ q ∈ columnSlice, 0 < hgt (Γ q)) :
    {z ∈ N.strandFigure hgt | z.1 ∈ columnMap Γ δ '' columnSlab} =
      (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (columnMap Γ δ) (drawingColumn
        (placeBoundary h.strictMono_bottom.injective h.mem_Ioo_bottom colb εb)
        (placeBoundary h.strictMono.injective h.mem_Ioo cola εa)
        (pieceDiagram h hup hta htb).figure)).1 := by
  have hδ2 : 0 < 2 * δ := by linarith
  have hdom : ∀ p ∈ columnSlab, p.2 ∈ Γ.dom := fun p hp =>
    Γ.rect_subset (columnSlice_subset (snd_mem_columnSlice hp))
  obtain ⟨ε₀, hε₀, hband⟩ := h.exists_band
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨⟨r, s, hs, -, α, hα, β, hβ, c, rfl⟩, p, hp, hpe⟩
    obtain ⟨hp1, hinv, hpI, hν⟩ := exists_coord_of_mem_slab h hδ.ne' hs hp hpe.symm
    have hq : (N.strand r s).1 = Γ p.2 := (congrArg Prod.fst hpe).symm
    by_cases hin : p.2.2 ∈ Icc (0 : ℝ) 1
    · obtain ⟨αp, βp, hpc, hsI⟩ := exists_isPiece h hs
        (hq ▸ mem_image_of_mem Γ (show p.2 ∈ unitSquare from ⟨Ioo_subset_Icc_self hpI.1, hin⟩))
      set P : StripPiece Γ N a b := ⟨(r, αp, βp), hpc⟩
      have hL : 0 < βp - αp := pieceLength_pos P
      set u := (s - αp) / (βp - αp) with hu_def
      have hu : u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hsI.1]) hL.le,
        (div_le_one hL).2 (by linarith [hsI.2])⟩
      have hs' : pieceParam P u = s := by
        show αp + u * (βp - αp) = s
        rw [hu_def, div_mul_cancel₀ _ hL.ne']
        ring
      obtain ⟨-, -, hG, -, hvel⟩ := pieceCoord_spec h P hu
      rw [hs', show P.1.1 = r from rfl] at hG hvel
      rw [hinv] at hG
      rw [hG] at hvel
      have hP : pieceStrand h P u = p := by
        rw [pieceStrand, hs', hG, ← hp1]
      refine ⟨(pieceStrand h P u, (α / pieceLength P) • deriv (pieceStrand h P) u,
        (β / (2 * δ)) • ((1, 0, 0) : ℝ × ℝ × ℝ) +
          (c / pieceLength P) • deriv (pieceStrand h P) u, N.colouring.ribbon r),
        mem_drawingColumn_iff.2 ⟨hP ▸ hp, Or.inl ?_⟩, ?_⟩
      · refine ⟨pieceEquiv h P, u, hu, α / pieceLength P, div_pos hα hL, β / (2 * δ),
          div_pos hβ hδ2, c / pieceLength P, ?_⟩
        simp [pieceDiagram, pieceColouring, pieceColour, outward, P]
      · have hL' := (pieceLength_pos P).ne'
        have hvd : ∀ e : ℝ, (Γ.diff p.2 ((e / pieceLength P) •
            (pieceLength P • deriv (pieceCoord h P) (pieceParam P u))), (0 : ℝ)) =
              e • curveVelocity (N.strand r) s := fun e => by
          rw [hvel, smul_smul, div_mul_cancel₀ _ hL', hs', map_smul, Prod.smul_mk, smul_zero]
        refine Network.figurePoint_ext ?_ ?_ ?_
        · exact (congrArg (columnMap Γ δ) hP).trans hpe
        · rw [mfderiv_columnMap (by rw [hP]; exact hdom p hp), hP, deriv_pieceStrand, ← hvd]
          simp
        · rw [mfderiv_columnMap (by rw [hP]; exact hdom p hp), hP, deriv_pieceStrand, ← hvd, hν]
          simp
          field_simp
          simp [Prod.mk_zero_zero]
    · obtain ⟨top, htop⟩ : ∃ top, p.2.2 ∈ lineSpan top := by
        rcases lt_or_ge p.2.2 0 with h0 | h0
        · exact ⟨false, hp.2.1, h0.le⟩
        · exact ⟨true, (not_le.1 fun h1 => hin ⟨h0, h1⟩).le, hp.2.2⟩
      have hx := (hband top p.2 (columnSlice_subset (snd_mem_columnSlice hp))
        (le_trans (by linarith) (lineSpan_spec htop).2.1)).1 (Or.inr (mem_iUnion.2 ⟨r, s, hs, hq⟩))
      obtain ⟨col, d, hH, hmem⟩ := exists_mem_pts h hta htb hx
      obtain ⟨r', s', hs', y, hy, hst, hv, hcol⟩ := exists_deriv_line_heading h hx hH htop
      rw [show ((p.2.1, p.2.2) : ℝ × ℝ) = p.2 from rfl] at hst hv
      obtain ⟨rfl, rfl⟩ := N.strand_injective r r' s hs s' hs'
        ((Prod.ext hq (h.slice r s hs (hq ▸ mem_image_of_mem Γ
          (columnSlice_subset (snd_mem_columnSlice hp)))).1 :
            N.strand r s = (Γ p.2, 0)).trans hst.symm)
      have hox : outward d * outward d = 1 := by cases d <;> simp [outward]
      refine ⟨(p, α • ((0 : ℝ), (0 : ℝ), y),
        (β / (2 * δ)) • ((1, 0, 0) : ℝ × ℝ × ℝ) + c • ((0 : ℝ), (0 : ℝ), y), col),
        mem_drawingColumn_iff.2 ⟨hp, Or.inr ⟨top, ?_⟩⟩, ?_⟩
      · refine ⟨((1 / 2, p.2.1, p.2.2 - outward top),
          (0, 0, α * (y * outward d) * outward d),
          ((β / (2 * δ)) * 1, (β / (2 * δ)) * 0, c * y), col),
          ⟨((1 / 2, p.2.1), (1, 0), col, d), hmem, p.2.2 - outward top, ?_, α * (y * outward d),
            mul_pos hα hy, β / (2 * δ), div_pos hβ hδ2, c * y, rfl⟩, ?_⟩
        · cases top <;> simp [lineSpan, outward] at htop ⊢ <;>
            exact ⟨by linarith [htop.1], by linarith [htop.2]⟩
        simp only [fderiv_shift, ContinuousLinearMap.id_apply]
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
        · exact Prod.ext hp1.symm (Prod.ext rfl (by simp [DGGPR.Spanning.shift]))
        · simp [mul_assoc, hox]
        · simp
      · rw [← hcol]
        refine Network.figurePoint_ext hpe ?_ ?_
        · rw [mfderiv_columnMap (hdom p hp), hv]
          simp [← map_smul]
        · rw [mfderiv_columnMap (hdom p hp), hv, hν]
          simp [← map_smul]
          field_simp
  · rintro ⟨w, hw₀, rfl⟩
    obtain ⟨hws, hw⟩ := mem_drawingColumn_iff.1 hw₀
    refine ⟨?_, mem_image_of_mem _ hws⟩
    rcases hw with hw | ⟨top, hw⟩
    · obtain ⟨r, u, hu, α, hα, β, hβ, c, rfl⟩ := hw
      set P := (pieceEquiv h).symm r with hP
      have hL := pieceLength_pos P
      obtain ⟨hS, hst, hG, -, hvel⟩ := pieceCoord_spec h P hu
      have hR := unitSquare_subset_columnRect hS
      obtain ⟨h0, hν⟩ := h.slice P.1.1 _ (pieceParam_mem_Icc P hu)
        (by rw [hst]; exact mem_image_of_mem Γ hR)
      refine ⟨P.1.1, pieceParam P u, pieceParam_mem_Icc P hu, ?_, α * pieceLength P,
        mul_pos hα hL, 2 * δ * β, by positivity, c * pieceLength P, ?_⟩
      · rw [hst, zero_pow two_ne_zero]
        exact hpos _ ⟨hS.1, by linarith [hS.2.1], by linarith [hS.2.2]⟩
      have hd : (pieceStrand h P u).2 ∈ Γ.dom := Γ.rect_subset hR
      show _ = (⟨_, _, _, N.colouring.ribbon P.1.1⟩ : Σ x : X.carrier × ℝ,
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C)
      refine Network.figurePoint_ext ?_ ?_ ?_
      · show columnMap Γ δ (pieceStrand h P u) = _
        rw [hst, columnMap, pieceStrand]
        simp
      · show mfderiv _ _ (columnMap Γ δ) (pieceStrand h P u)
          ((α * outward true) • deriv (pieceStrand h P) u) = _
        rw [mfderiv_columnMap hd, deriv_pieceStrand, hvel]
        simp [outward, pieceStrand, smul_smul, mul_comm]
        rfl
      · show mfderiv _ _ (columnMap Γ δ) (pieceStrand h P u)
          (β • ((1, 0, 0) : ℝ × ℝ × ℝ) + c • deriv (pieceStrand h P) u) = _
        rw [mfderiv_columnMap hd, deriv_pieceStrand, hvel, hν]
        simp [pieceStrand, smul_smul]
        simp [Prod.mk_zero_zero, mul_comm]
        exact Prod.ext rfl (show δ * (β * 2) = β * (δ * 2) by ring)
    · obtain ⟨z, ⟨⟨⟨y1, x⟩, v, col, d⟩, hy, t, ht, xx, hxx, β, hβ, c, rfl⟩, rfl⟩ := hw
      obtain ⟨x', hx, hy1, hy2, hH⟩ := exists_place_of_mem_pts h hta htb top hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy1
      obtain rfl : v = (1, 0) := hy2
      have ht2 : t + outward top ∈ lineSpan top := by
        have := hws.2
        simp [DGGPR.Spanning.shift] at this
        cases top <;> simp [lineSpan, outward] at this ⊢ <;>
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨r, s, hs, y, hy', hst, hv, hcol⟩ := exists_deriv_line_heading h hx hH ht2
      have hI := h.line_mem_interior hx ht2
      have hR := rectInterior_subset hI
      obtain ⟨-, hν⟩ := h.slice r s hs (by rw [hst]; exact mem_image_of_mem Γ hR)
      have hox : outward d ≠ 0 := by cases d <;> simp [outward]
      have hy0 : y ≠ 0 := fun e => by simp [e] at hy'
      refine ⟨r, s, hs, ?_, xx / (y * outward d), div_pos hxx hy', 2 * δ * β, by positivity,
        c / y, ?_⟩
      · rw [hst, zero_pow two_ne_zero]
        exact hpos _ ⟨Ioo_subset_Icc_self hI.1, hI.2⟩
      have hpt : (DGGPR.Spanning.shift (outward top) (1 / 2, x, t)).2 = (x, t + outward top) := by
        simp [DGGPR.Spanning.shift]
      rw [hcol]
      refine Network.figurePoint_ext ?_ ?_ ?_
      · rw [hst, columnMap, hpt]
        simp [DGGPR.Spanning.shift]
      · simp only [fderiv_shift, ContinuousLinearMap.id_apply]
        rw [mfderiv_columnMap (by rw [hpt]; exact Γ.rect_subset hR), hpt, hv]
        simp [← map_smul]
        cases d <;> simp [outward] <;> field_simp
      · simp only [fderiv_shift, ContinuousLinearMap.id_apply]
        rw [mfderiv_columnMap (by rw [hpt]; exact Γ.rect_subset hR), hpt, hv, hν]
        simp [← map_smul]
        field_simp
        simp

/-- **The coupons over the column are those of the drawing.** -/
theorem couponFigure_columnMap (h : IsStripPart Γ N a b) (hup : IsUprightIn Γ N)
    (hta : IsEdgeHeading Γ N 1 a cola εa) (htb : IsEdgeHeading Γ N 0 b colb εb) (δ : ℝ) :
    {w ∈ N.couponFigure | ∃ q, w.1 q ∈ columnMap Γ δ '' column} =
      (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (columnMap Γ δ) (drawingColumn
        (placeBoundary h.strictMono_bottom.injective h.mem_Ioo_bottom colb εb)
        (placeBoundary h.strictMono.injective h.mem_Ioo cola εa)
        (pieceDiagram h hup hta htb).figure)).2 := by
  have hmap : ∀ c : InnerCoupon Γ N, (fun q : unitSquare => (N.plaque c.1 (q : ℝ × ℝ), (0 : ℝ))) =
      columnMap Γ δ ∘ unitSquare.domRestrict (piecePlaque hup c) := fun c => funext fun q => by
    obtain ⟨l, r, b, t, -, -, hP, hQ⟩ := exists_piecePlaque hup c
    rw [(hQ q q.2).2]
    simp [columnMap, hP]
  refine Set.ext fun w => ⟨?_, ?_⟩
  · rintro ⟨⟨c, hwc, hsame⟩, q, p, hp, hpe⟩
    obtain ⟨ρ, hρ, -⟩ := id hsame
    have hq : N.plaque c (ρ q : ℝ × ℝ) = Γ p.2 := (congrArg Prod.fst (hρ q)).symm.trans
      (congrArg Prod.fst hpe).symm
    rcases h.coupon c with hsub | hdis
    · refine ⟨_, ⟨innerEquiv Γ N ⟨c, hsub⟩, rfl⟩, ?_, ?_⟩
      · refine hwc.trans ?_
        show _ = Arrow.mk ((pieceColouring h).coupon _)
        rw [pieceColouring, arrow_mk_eqToHom_comp, Equiv.symm_apply_apply]
      · show IsSameCoupon (columnMap Γ δ ∘ unitSquare.domRestrict
          (piecePlaque hup ((innerEquiv Γ N).symm (innerEquiv Γ N ⟨c, hsub⟩)))) w.1
        rw [Equiv.symm_apply_apply, ← hmap]
        exact hsame
    · exact absurd (hq ▸ mem_image_of_mem Γ (show p.2 ∈ columnRect from ⟨hp.1.2, hp.2⟩))
        (hdis.notMem_of_mem_left (mem_image_of_mem _ (ρ q).2))
  · rintro ⟨w₀, ⟨c, rfl⟩, hw2, hsame⟩
    set c₀ := (innerEquiv Γ N).symm c with hc₀
    have hsame' : IsSameCoupon (columnMap Γ δ ∘ unitSquare.domRestrict (piecePlaque hup c₀)) w.1 :=
      hsame
    refine ⟨⟨c₀.1, hw2.trans ?_, by rw [hmap c₀]; exact hsame'⟩, ?_⟩
    · show Arrow.mk ((pieceColouring h).coupon c) = _
      rw [pieceColouring, arrow_mk_eqToHom_comp]
    · obtain ⟨ρ, hρ, -⟩ := hsame'
      obtain ⟨l, r, b, t, -, -, hP, hQ⟩ := exists_piecePlaque hup c₀
      set q₀ : unitSquare := ⟨(0, 0), left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
      refine ⟨q₀, piecePlaque hup c₀ (ρ q₀), ?_, (hρ q₀).symm⟩
      obtain ⟨h1, h2⟩ := (hQ (ρ q₀) (ρ q₀).2).1
      refine ⟨⟨?_, Ioo_subset_Icc_self h1⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
      rw [hP]
      norm_num

end DefectTQFT.FRS

end
