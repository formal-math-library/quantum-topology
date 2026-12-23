/-
Sites of the curves of a dual drawing at its triangles.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.LegCoords
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.LegSystem
import Canon.Lemmas.DefectTQFT.RTDefect.DualDrawing.Graph
import Canon.Lemmas.FieldTheoryResults.RTDefect.LineSqueeze
import Canon.Other.Proofs.Lemmas.Analysis.IncreasingFixedOutside

/-!
# The sites of a dual drawing

Every triangle of a drawing of a dual graph has a plane around its square, inside the triangle,
in which the square is an upright rectangle and the three curves at it are straight, at fixed
places; no curve meets the column of that plane otherwise.

## Main definitions

* `FieldTheoryResults.RTDefect.sideEdge`, `FieldTheoryResults.RTDefect.sideEnd`, `FieldTheoryResults.RTDefect.sidePlace`: the
  three curves at a triangle, their ends there and their places.

## Main results

* `FieldTheoryResults.RTDefect.exists_site`: the plane at one triangle.
* `FieldTheoryResults.RTDefect.exists_legSystem`: the curves of a drawing with their sites.
-/

open Set Filter Topology DefectTQFT.RTDefect TriangulationB
open DefectTQFT.RTDefect.IsEvaluatedByGraphs (IsDualGraphDrawing)
open RibbonGraphB (level unitSquare IsSameCoupon)
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- A product of increasing functions keeps the orientation of the plane. -/
theorem preservesAt_prodMap {f g : ℝ → ℝ} {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q.1)
    (hg : DifferentiableAt ℝ g q.2) (hf' : 0 < deriv f q.1) (hg' : 0 < deriv g q.2) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation) (Prod.map f g) q := by
  have hd := (hf.hasDerivAt.hasFDerivAt.comp q hasFDerivAt_fst).prodMk
    (hg.hasDerivAt.hasFDerivAt.comp q hasFDerivAt_snd)
  have hdim : 2 = Module.finrank ℝ (ℝ × ℝ) := by simp [Module.finrank_prod]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos hdim.symm hdim.symm
    (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) rfl rfl ?_
  rw [mfderiv_eq_fderiv, show Prod.map f g = fun p => (f p.1, g p.2) from rfl]
  have key : 0 < (Module.Basis.finTwoProd ℝ).det fun i =>
      fderiv ℝ (fun p : ℝ × ℝ => (f p.1, g p.2)) q (Module.Basis.finTwoProd ℝ i) := by
    erw [hd.fderiv]
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [Module.Basis.toMatrix_apply]
    exact mul_pos hf' hg'
  exact key

variable {F : BordismB.ClosedOrientedManifold 2} {T : TriangulationB F.carrier}

/-- The sides `ac`, `bc`, `ab` of a triangle `a < b < c`. -/
def sideEdge (t : OrderedTriangle T) : Fin 3 → OrderedEdge T :=
  ![⟨(t.1.1, t.1.2.2), t.2.2.1.trans t.2.2.2,
      pair_mem_faces t.2.1 (Or.inl rfl) (Or.inr (Or.inr rfl))⟩,
    ⟨(t.1.2.1, t.1.2.2), t.2.2.2,
      pair_mem_faces t.2.1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))⟩,
    ⟨(t.1.1, t.1.2.1), t.2.2.1, pair_mem_faces t.2.1 (Or.inl rfl) (Or.inr (Or.inl rfl))⟩]

/-- The ends at which the sides reach a positive or negative triangle. -/
def sideEnd (pos : Bool) : Fin 3 → Bool :=
  ![pos, !pos, !pos]

/-- The places of the sides in the plane of a triangle. -/
def sidePlace : Bool → Fin 3 → ℝ
  | true => ![1 / 6, 1 / 2, 3 / 4]
  | false => ![1 / 2, 1 / 4, 3 / 4]

/-- The sides of the rectangle of a triangle. -/
def rectSides : Bool → ℝ × ℝ
  | true => (1 / 12, 7 / 8)
  | false => (1 / 8, 7 / 8)

/-- The sides of a triangle differ. -/
theorem sideEdge_injective (t : OrderedTriangle T) : Function.Injective (sideEdge t) := by
  have h1 : (t.1.1 : ℕ) < t.1.2.1 := t.2.2.1
  have h2 : (t.1.2.1 : ℕ) < t.1.2.2 := t.2.2.2
  intro i j h
  have h' := congrArg (fun e : OrderedEdge T => e.1) h
  fin_cases i <;> fin_cases j <;> simp [sideEdge, Prod.ext_iff, Fin.ext_iff] at h' ⊢ <;> omega

/-- Every end of an edge is the end of a side at a triangle. -/
theorem exists_side (hT : T.IsOfClass (𝓡 2) 1) (e : OrderedEdge T) (b : Bool) :
    ∃ (t : OrderedTriangle T) (pos : Bool) (i : Fin 3),
      HasTriangleSign T t.1.1 t.1.2.1 t.1.2.2 (if pos then 1 else -1) ∧
        sideEdge t i = e ∧ sideEnd pos i = b := by
  obtain ⟨x, y, z, s, hxyz, hcase⟩ := exists_triangle_of_end hT e.2.1 e.2.2 b
  let t : OrderedTriangle T :=
    ⟨(x, y, z), isTriangle_of_hasTriangleSign hxyz, hxyz.1, hxyz.2.1⟩
  rcases hcase with ⟨hi, hj, hs⟩ | ⟨hij, hs⟩
  · refine ⟨t, b, 0, by rw [← hs]; exact hxyz, Subtype.ext (Prod.ext hi.symm hj.symm), rfl⟩
  · have hs' : (if (!b) then (1 : ℤˣ) else -1) = s := by rw [hs]; cases b <;> rfl
    rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact ⟨t, !b, 1, hs' ▸ hxyz, Subtype.ext (Prod.ext hi.symm hj.symm), Bool.not_not b⟩
    · exact ⟨t, !b, 2, hs' ▸ hxyz, Subtype.ext (Prod.ext hi.symm hj.symm), Bool.not_not b⟩

variable {square : Fin T.numVertices → Fin T.numVertices → Fin T.numVertices → ℝ × ℝ → F.carrier}
  {core : Fin T.numVertices → Fin T.numVertices → ℝ → F.carrier}

/-- The three sides are attached to the square. -/
theorem exists_attached (hdr : IsDualGraphDrawing T square core) {t : OrderedTriangle T}
    {pos : Bool} (hs : HasTriangleSign T t.1.1 t.1.2.1 t.1.2.2 (if pos then 1 else -1)) :
    ∃ x : Fin 3 → ℝ, (∀ i, x i ∈ Ioo (0 : ℝ) 1) ∧ x 1 < x 2 ∧
      ∀ i, IsAttachedAt (core (sideEdge t i).1.1 (sideEdge t i).1.2)
        (square t.1.1 t.1.2.1 t.1.2.2) (level (sideEnd pos i)) (x i) (!sideEnd pos i) := by
  obtain ⟨-, -, -, -, hpos, hneg⟩ := hdr
  cases pos <;> simp only [Bool.false_eq_true, if_false, if_true] at hs
  · obtain ⟨x, y, z, hx, hy, hz, hyz, a, b, c⟩ := hneg _ _ _ hs
    refine ⟨![x, y, z], fun i => ?_, hyz, fun i => ?_⟩ <;> fin_cases i
    exacts [hx, hy, hz, by simpa [sideEdge, sideEnd, level] using a,
      by simpa [sideEdge, sideEnd, level] using b, by simpa [sideEdge, sideEnd, level] using c]
  · obtain ⟨x, y, z, hx, hy, hz, hyz, a, b, c⟩ := hpos _ _ _ hs
    refine ⟨![x, y, z], fun i => ?_, hyz, fun i => ?_⟩ <;> fin_cases i
    exacts [hx, hy, hz, by simpa [sideEdge, sideEnd, level] using a,
      by simpa [sideEdge, sideEnd, level] using b, by simpa [sideEdge, sideEnd, level] using c]

/-- The end of a side at a triangle lies inside it. -/
theorem sideEnd_mem_openFace (hdr : IsDualGraphDrawing T square core) {t : OrderedTriangle T}
    {pos : Bool} (hs : HasTriangleSign T t.1.1 t.1.2.1 t.1.2.2 (if pos then 1 else -1))
    (i : Fin 3) :
    core (sideEdge t i).1.1 (sideEdge t i).1.2 (level (sideEnd pos i)) ∈
      openFace T t.vertices := by
  obtain ⟨x, hx, -, hatt⟩ := exists_attached hdr hs
  rw [(hatt i).1]
  exact (hdr.1 _ _ _ _ hs).2.2.1 (mem_image_of_mem _
    ⟨Ioo_subset_Icc_self (hx i), by cases sideEnd pos i <;> simp [level]⟩)

/-- A side and its end determine the triangle. -/
theorem side_unique (hdr : IsDualGraphDrawing T square core) {t t' : OrderedTriangle T}
    {pos pos' : Bool} (hs : HasTriangleSign T t.1.1 t.1.2.1 t.1.2.2 (if pos then 1 else -1))
    (hs' : HasTriangleSign T t'.1.1 t'.1.2.1 t'.1.2.2 (if pos' then 1 else -1)) {i i' : Fin 3}
    (he : sideEdge t i = sideEdge t' i') (hb : sideEnd pos i = sideEnd pos' i') : t = t' := by
  refine OrderedTriangle.ext_vertices (eq_of_mem_openFace (sideEnd_mem_openFace hdr hs i) ?_)
  rw [he, hb]
  exact sideEnd_mem_openFace hdr hs' i'

/-- **The plane at a triangle.** -/
theorem exists_site (hT : T.IsOfClass (𝓡 2) 1) (hdr : IsDualGraphDrawing T square core)
    {t : OrderedTriangle T} {pos : Bool}
    (hs : HasTriangleSign T t.1.1 t.1.2.1 t.1.2.2 (if pos then 1 else -1)) :
    ∃ (site : ℝ × ℝ → F.carrier) (window : Fin 3 → ℝ) (height : Fin 3 → ℝ → ℝ),
      ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ site ∧ Function.Injective site ∧
      (∀ q, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt
        F.orientation site q) ∧
      (∀ q, site q ∈ openFace T t.vertices) ∧
      IsSameCoupon (unitSquare.domRestrict (square t.1.1 t.1.2.1 t.1.2.2))
        (fun q : unitSquare => site ((rectSides pos).1 +
          ((rectSides pos).2 - (rectSides pos).1) * (q : ℝ × ℝ).1,
          1 / 3 + (2 / 3 - 1 / 3) * (q : ℝ × ℝ).2)) ∧
      (∀ i, ContDiff ℝ ∞ (height i) ∧ (∀ s, 0 < deriv (height i) s) ∧
        window i ∈ (if sideEnd pos i then Ioo (2 / 3 : ℝ) 1 else Ioo (0 : ℝ) (1 / 3)) ∧
        height i (window i) = (if sideEnd pos i then -(3 / 2) else 5 / 2) ∧
        height i (level (sideEnd pos i)) = (if sideEnd pos i then 1 / 3 else 2 / 3) ∧
        ∀ s ∈ uIcc (window i) (level (sideEnd pos i)),
          core (sideEdge t i).1.1 (sideEdge t i).1.2 s = site (sidePlace pos i, height i s)) ∧
      ∀ e : OrderedEdge T, ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (-(3 / 2) : ℝ) (5 / 2), core e.1.1 e.1.2 s = site q →
          ∃ i, e = sideEdge t i ∧ s ∈ uIcc (window i) (level (sideEnd pos i)) := by
  obtain ⟨hsq, hcore, -, hoff, -, -⟩ := id hdr
  obtain ⟨hκ, hκi, hκf, hκo⟩ := hsq _ _ _ _ hs
  obtain ⟨x, hx, hx12, hatt⟩ := exists_attached hdr hs
  set l := (rectSides pos).1 with hl
  set r := (rectSides pos).2 with hr
  have hlr : l < r := by cases pos <;> norm_num [hl, hr, rectSides]
  have hplace : ∀ i, sidePlace pos i ∈ Ioo l r := fun i => by
    cases pos <;> fin_cases i <;> norm_num [hl, hr, rectSides, sidePlace]
  set c : Fin 3 → ℝ := fun i => (sidePlace pos i - l) / (r - l) with hc
  have hcI : ∀ i, c i ∈ Ioo (0 : ℝ) 1 := fun i =>
    ⟨div_pos (sub_pos.2 (hplace i).1) (sub_pos.2 hlr),
      (div_lt_one (sub_pos.2 hlr)).2 (sub_lt_sub_right (hplace i).2 _)⟩
  have hc12 : c 1 < c 2 := (div_lt_div_iff_of_pos_right (sub_pos.2 hlr)).2 (sub_lt_sub_right
    (show sidePlace pos 1 < sidePlace pos 2 by
      cases pos <;> simp [sidePlace, show (2 : Fin 3) = Fin.last 2 from rfl] <;> norm_num) _)
  -- moves of the two bases
  obtain ⟨g₀, hg₀, hg₀', hg₀0, hg₀1, hg₀c⟩ := exists_increasing_move (hcI 0) (hx 0)
  obtain ⟨g₁, hg₁, hg₁', hg₁f, hg₁c⟩ := Canon.exists_increasing_fixed_outside (l := 0) (r := 1) 1
    ![c 1, c 2] ![x 1, x 2] (by simpa [Fin.strictMono_iff_lt_succ] using hc12)
    (by simpa [Fin.strictMono_iff_lt_succ] using hx12)
    (fun i => by fin_cases i; exacts [hcI 1, hcI 2]) (fun i => by fin_cases i; exacts [hx 1, hx 2])
  have hg₁01 : g₁ 0 = 0 ∧ g₁ 1 = 1 := ⟨hg₁f 0 (by simp), hg₁f 1 (by simp)⟩
  set g : Bool → ℝ → ℝ := fun b => if b = !pos then g₀ else g₁ with hg
  obtain ⟨G, O, hO, hQO, hG, hGi, hGo, hGsame, hleg⟩ :=
    exists_legCoords hκ hκi hκo
      (φ := fun i => core (sideEdge t i).1.1 (sideEdge t i).1.2)
      (fun i => (hcore _ _ (sideEdge t i).2.1 (sideEdge t i).2.2).1)
      (t := fun i => level (sideEnd pos i)) (x := x) (c := c) (top := fun i => !sideEnd pos i)
      hx (fun i j hij h => by
        fin_cases i <;> fin_cases j <;> simp [sideEnd] at h hij ⊢
        exacts [hx12.ne, hx12.ne'])
      hatt (g := g) (fun b => by simp only [hg]; split_ifs <;> assumption)
      (fun b => by simp only [hg]; split_ifs <;> assumption)
      (fun b => by simp only [hg]; split_ifs; exacts [hg₀0, hg₁01.1])
      (fun b => by simp only [hg]; split_ifs; exacts [hg₀1, hg₁01.2])
      (fun i => by
        fin_cases i
        · simp [hg, sideEnd, hg₀c]
        · simpa [hg, sideEnd] using hg₁c 0
        · simpa [hg, sideEnd] using hg₁c 1)
  choose h δ hδ hh hh' hh0 hstr using hleg
  -- a neighbourhood of the square free of the other parts of the curves
  set δ' : Fin 3 → ℝ := fun i => min (δ i) (1 / 3) with hδ'
  have hδ'0 : ∀ i, 0 < δ' i := fun i => lt_min (hδ i) (by norm_num)
  let K : OrderedEdge T → Set ℝ := fun e => Icc (0 : ℝ) 1 ∩
    {s | ∀ i, e = sideEdge t i → δ' i ≤ |s - level (sideEnd pos i)|}
  have hK : ∀ e, IsCompact (K e) := fun e => isCompact_Icc.inter_right (by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  set P := ⋃ e : OrderedEdge T, core e.1.1 e.1.2 '' K e with hP
  have hPc : IsClosed P := (isCompact_iUnion fun e => (hK e).image
    (hcore _ _ e.2.1 e.2.2).1.continuous).isClosed
  set W : Set F.carrier :=
    {y | 0 < T.coord y t.1.1 ∧ 0 < T.coord y t.1.2.1 ∧ 0 < T.coord y t.1.2.2}
  have hW : IsOpen W := (isOpen_lt continuous_const (T.continuous_coord _)).inter
    ((isOpen_lt continuous_const (T.continuous_coord _)).inter
      (isOpen_lt continuous_const (T.continuous_coord _)))
  obtain ⟨ρ, hρ, -⟩ := id hGsame
  set U := O ∩ G ⁻¹' W ∩ (G ⁻¹' P)ᶜ with hU
  have hUo : IsOpen U := (hO.inter (hW.preimage hG.continuous)).inter
    (hPc.preimage hG.continuous).isOpen_compl
  have hQU : unitSquare ⊆ U := by
    intro q hq
    have hGq : G q = square t.1.1 t.1.2.1 t.1.2.2 (ρ ⟨q, hq⟩ : ℝ × ℝ) := hρ ⟨q, hq⟩
    have hf : G q ∈ openFace T t.vertices :=
      hGq ▸ hκf (mem_image_of_mem _ (ρ ⟨q, hq⟩).2)
    refine ⟨⟨hQO hq, ?_⟩, fun hPq => ?_⟩
    · exact ⟨(coord_pos_iff_of_mem_openFace hf _).2 (by simp [OrderedTriangle.vertices]),
        (coord_pos_iff_of_mem_openFace hf _).2 (by simp [OrderedTriangle.vertices]),
        (coord_pos_iff_of_mem_openFace hf _).2 (by simp [OrderedTriangle.vertices])⟩
    obtain ⟨e, s, ⟨hsI, hsK⟩, hes⟩ := mem_iUnion.1 hPq
    obtain ⟨b, rfl⟩ : ∃ b, s = level b := by
      rcases hoff _ _ _ _ _ _ e.2.1 e.2.2 hs s hsI
        ⟨_, (ρ ⟨q, hq⟩).2, hGq.symm.trans hes.symm⟩ with rfl | rfl
      exacts [⟨false, by simp [level]⟩, ⟨true, by simp [level]⟩]
    obtain ⟨t', pos', i, hs', rfl, rfl⟩ := exists_side hT e b
    obtain rfl : t = t' := OrderedTriangle.ext_vertices
      (eq_of_mem_openFace hf (hes ▸ sideEnd_mem_openFace hdr hs' i))
    have hσ := hasSimplexSign_inj hT t.2.1 hs.2.2 hs'.2.2
    obtain rfl : pos = pos' := by cases pos <;> cases pos' <;> simp at hσ ⊢
    have := hsK i rfl
    simp only [sub_self, abs_zero] at this
    exact (hδ'0 i).not_ge this
  obtain ⟨ε₀, hε₀, hεU⟩ :=
    (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_thickening_subset_open hUo hQU
  have hbound : ∀ i, 0 < (if sideEnd pos i then -h i (1 - δ' i) else h i (δ' i) - 1) := by
    intro i
    have hm := strictMono_of_deriv_pos (hh' i)
    have h0 := hh0 i
    revert h0
    cases sideEnd pos i <;>
      simp only [Bool.not_true, Bool.not_false, level, Bool.false_eq_true, if_false, if_true] <;>
      intro h0
    · have := hm (hδ'0 i); linarith
    · have := hm (show 1 - δ' i < 1 by linarith [hδ'0 i]); linarith
  obtain ⟨ε, hε, hεε₀, hεb⟩ : ∃ ε > 0, ε < ε₀ ∧
      ∀ i, ε < if sideEnd pos i then -h i (1 - δ' i) else h i (δ' i) - 1 := by
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ε₀ ∧
        ∀ i, ε < if sideEnd pos i then -h i (1 - δ' i) else h i (δ' i) - 1 :=
      Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε₀))
        (eventually_all.2 fun i => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hbound i)))
    obtain ⟨ε, h1, h2⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨ε, h2, h1⟩
  obtain ⟨ξ, hξ, hξd, hξr, hξa⟩ := exists_squeeze hlr hε
  obtain ⟨ζ, hζ, hζd, hζr, hζa⟩ := exists_squeeze (show (1 : ℝ) / 3 < 2 / 3 by norm_num) hε
  have hζ0 : ζ (1 / 3) = 0 := by rw [hζa _ ⟨le_rfl, by norm_num⟩]; simp
  have hζ1 : ζ (2 / 3) = 1 := by
    rw [hζa _ ⟨by norm_num, le_rfl⟩, div_self (by norm_num)]
  have hξc : ∀ i, ξ (sidePlace pos i) = c i := fun i => hξa _ (Ioo_subset_Icc_self (hplace i))
  have hmem : ∀ q, Prod.map ξ ζ q ∈ U := fun q => hεU (Metric.mem_thickening_iff.2
    ⟨(max 0 (min 1 (ξ q.1)), max 0 (min 1 (ζ q.2))),
      ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
        le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, by
      have key : ∀ v ∈ Ioo (-ε) (1 + ε), dist v (max 0 (min 1 v)) < ε₀ := fun v hv => by
        rw [Real.dist_eq, abs_lt]
        constructor <;> cases max_cases 0 (min 1 v) <;> cases min_cases (1 : ℝ) v <;>
          linarith [hv.1, hv.2]
      rw [Prod.dist_eq]
      exact max_lt (key _ (hξr _)) (key _ (hζr _))⟩)
  have hξm := strictMono_of_deriv_pos hξd
  have hζm := strictMono_of_deriv_pos hζd
  -- windows and heights
  have hleg : ∀ i, ∃ w H, ContDiff ℝ ∞ H ∧ (∀ s, 0 < deriv H s) ∧
      w ∈ (if sideEnd pos i then Ioo (2 / 3 : ℝ) 1 else Ioo (0 : ℝ) (1 / 3)) ∧
      H w = (if sideEnd pos i then -(3 / 2) else 5 / 2) ∧
      H (level (sideEnd pos i)) = (if sideEnd pos i then 1 / 3 else 2 / 3) ∧
      h i w = ζ (if sideEnd pos i then -(3 / 2) else 5 / 2) ∧
      ∀ s ∈ uIcc w (level (sideEnd pos i)),
        |s - level (sideEnd pos i)| ≤ δ i ∧ ζ (H s) = h i s := by
    intro i
    have hm := strictMono_of_deriv_pos (hh' i)
    have h0 := hh0 i
    have hb := hεb i
    have hd1 := min_le_left (δ i) (1 / 3)
    have hd2 := min_le_right (δ i) (1 / 3)
    revert h0 hb
    cases sideEnd pos i <;>
      simp only [Bool.not_true, Bool.not_false, level, Bool.false_eq_true, if_false, if_true] <;>
      intro h0 hb
    · obtain ⟨w, hw, hhw⟩ := intermediate_value_Ioo (hδ'0 i).le (hh i).continuous.continuousOn
        (show ζ (5 / 2) ∈ Ioo (h i 0) (h i (δ' i)) from
          ⟨by rw [h0, ← hζ1]; exact hζm (by norm_num), by linarith [(hζr (5 / 2)).2]⟩)
      obtain ⟨H, hH, hHd, hHe⟩ := exists_pullback hζ hζd (hh i) (hh' i)
        (show h i 0 = ζ (2 / 3) by rw [h0, hζ1]) hhw (show (2 : ℝ) / 3 < 5 / 2 by norm_num)
      refine ⟨w, H, hH, hHd, ⟨hw.1, hw.2.trans_le hd2⟩, hζm.injective ?_, hζm.injective ?_,
        hhw, fun s hsI => ?_⟩
      · rw [hHe w ⟨hw.1.le, le_rfl⟩, hhw]
      · rw [hHe 0 ⟨le_rfl, hw.1.le⟩, h0, hζ1]
      · rw [uIcc_of_ge hw.1.le] at hsI
        refine ⟨?_, hHe s hsI⟩
        rw [sub_zero, abs_of_nonneg hsI.1]
        exact hsI.2.trans (hw.2.le.trans hd1)
    · obtain ⟨w, hw, hhw⟩ := intermediate_value_Ioo (show 1 - δ' i ≤ 1 by linarith [hδ'0 i])
        (hh i).continuous.continuousOn
        (show ζ (-(3 / 2)) ∈ Ioo (h i (1 - δ' i)) (h i 1) from
          ⟨by linarith [(hζr (-(3 / 2))).1], by rw [h0, ← hζ0]; exact hζm (by norm_num)⟩)
      obtain ⟨H, hH, hHd, hHe⟩ := exists_pullback hζ hζd (hh i) (hh' i) hhw
        (show h i 1 = ζ (1 / 3) by rw [h0, hζ0]) (show -(3 / 2 : ℝ) < 1 / 3 by norm_num)
      refine ⟨w, H, hH, hHd, ⟨by linarith [hw.1], hw.2⟩, hζm.injective ?_, hζm.injective ?_,
        hhw, fun s hsI => ?_⟩
      · rw [hHe w ⟨le_rfl, hw.2.le⟩, hhw]
      · rw [hHe 1 ⟨hw.2.le, le_rfl⟩, h0, hζ0]
      · rw [uIcc_of_le hw.2.le] at hsI
        refine ⟨?_, hHe s hsI⟩
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hsI.2)]
        linarith [hw.1, hsI.1]
  choose w H hH hHd hw hHw hHl hhw hwin using hleg
  refine ⟨G ∘ Prod.map ξ ζ, w, H, hG.comp ((hξ.comp contDiff_fst).prodMk
    (hζ.comp contDiff_snd)).contMDiff, fun p q e => ?_, fun q => ?_, fun q => ?_, ?_,
    fun i => ⟨hH i, hHd i, hw i, hHw i, hHl i, fun s hsI => ?_⟩, fun e s hsI q hq he => ?_⟩
  · have h' := hGi (hmem p).1.1 (hmem q).1.1 e
    exact Prod.ext (hξm.injective (congrArg Prod.fst h')) (hζm.injective (congrArg Prod.snd h'))
  · exact Manifold.Orientation.PreservesAt.comp (hGo _ (hmem q).1.1)
      (preservesAt_prodMap (hξ.differentiable (by simp) _) (hζ.differentiable (by simp) _)
        (hξd _) (hζd _))
      (hG.mdifferentiableAt (by simp))
      (((hξ.comp contDiff_fst).prodMk (hζ.comp contDiff_snd)).contMDiff.mdifferentiableAt
        (n := ∞) (by simp))
  · obtain ⟨h1, h2, h3⟩ := (hmem q).1.2
    exact (mem_openFace_triangle hT t.2.1.ne_ab t.2.1.ne_ac t.2.1.ne_bc h1 h2 h3).2
  · convert hGsame using 1
    funext q
    obtain ⟨⟨q0, q1⟩, q2, q3⟩ := q.2
    have hlr' := sub_pos.2 hlr
    show G (ξ (l + (r - l) * (q : ℝ × ℝ).1), ζ (1 / 3 + (2 / 3 - 1 / 3) * (q : ℝ × ℝ).2)) = _
    rw [hξa _ ⟨by nlinarith, by nlinarith⟩, hζa _ ⟨by nlinarith, by nlinarith⟩,
      add_sub_cancel_left, add_sub_cancel_left, mul_div_cancel_left₀ _ hlr'.ne',
      mul_div_cancel_left₀ _ (by norm_num)]
    rfl
  · obtain ⟨hd, hz⟩ := hwin i s hsI
    rw [(hstr i s hd).2, Function.comp_apply, Prod.map_apply, hξc, hz]
  · have hnP : G (Prod.map ξ ζ q) ∉ P := (hmem q).2
    have hnK : ¬ ∀ i, e = sideEdge t i → δ' i ≤ |s - level (sideEnd pos i)| := fun hall =>
      hnP (mem_iUnion.2 ⟨e, s, ⟨hsI, hall⟩, he⟩)
    simp only [not_forall, not_le] at hnK
    obtain ⟨i, rfl, hd⟩ := hnK
    refine ⟨i, rfl, ?_⟩
    obtain ⟨hmemO, hes⟩ := hstr i s (hd.le.trans (min_le_left _ _))
    rw [he] at hes
    have hs2 : ζ q.2 = h i s := congrArg Prod.snd (hGi (hmem q).1.1 hmemO hes)
    have hm := strictMono_of_deriv_pos (hh' i)
    have e1 := hhw i
    revert e1
    cases sideEnd pos i <;> simp only [level, Bool.false_eq_true, if_false, if_true] <;> intro e1
    · refine Icc_subset_uIcc' ⟨hsI.1, (hm.lt_iff_lt.1 ?_).le⟩
      rw [← hs2, e1]
      exact hζm hq.2.2
    · refine Icc_subset_uIcc ⟨(hm.lt_iff_lt.1 ?_).le, hsI.2⟩
      rw [← hs2, e1]
      exact hζm hq.2.1

/-- **The curves of a drawing with their sites.** -/
theorem exists_legSystem (hT : T.IsOfClass (𝓡 2) 1) (hdr : IsDualGraphDrawing T square core) :
    ∃ (L : LegSystem F (OrderedEdge T) (OrderedTriangle T)) (pos : OrderedTriangle T → Bool),
      (∀ e, L.core e = core e.1.1 e.1.2) ∧
      (∀ t, HasTriangleSign T t.1.1 t.1.2.1 t.1.2.2 (if pos t then 1 else -1)) ∧
      (∀ t i, L.siteOf (sideEdge t i) (sideEnd (pos t) i) = t ∧
        L.place (sideEdge t i) (sideEnd (pos t) i) = sidePlace (pos t) i) ∧
      (∀ e b, ∃ i, sideEdge (L.siteOf e b) i = e ∧ sideEnd (pos (L.siteOf e b)) i = b) ∧
      (∀ t q, L.site t q ∈ openFace T t.vertices) ∧
      ∀ t, IsSameCoupon (unitSquare.domRestrict (square t.1.1 t.1.2.1 t.1.2.2))
        (fun q : unitSquare => L.site t ((rectSides (pos t)).1 +
          ((rectSides (pos t)).2 - (rectSides (pos t)).1) * (q : ℝ × ℝ).1,
          1 / 3 + (2 / 3 - 1 / 3) * (q : ℝ × ℝ).2)) := by
  have hsign : ∀ t : OrderedTriangle T, ∃ pos : Bool,
      HasTriangleSign T t.1.1 t.1.2.1 t.1.2.2 (if pos then 1 else -1) := fun t => by
    obtain ⟨σ, hσ⟩ := exists_hasSimplexSign hT t.2.1 (o := F.orientation)
    rcases Int.units_eq_one_or σ with rfl | rfl
    exacts [⟨true, t.2.2.1, t.2.2.2, hσ⟩, ⟨false, t.2.2.1, t.2.2.2, hσ⟩]
  choose pos hpos using hsign
  have hside : ∀ e b, ∃ p : OrderedTriangle T × Fin 3,
      sideEdge p.1 p.2 = e ∧ sideEnd (pos p.1) p.2 = b := fun e b => by
    obtain ⟨t, p, i, hs, he, hb⟩ := exists_side hT e b
    have hσ := hasSimplexSign_inj hT t.2.1 hs.2.2 (hpos t).2.2
    obtain rfl : p = pos t := by cases p <;> cases hp : pos t <;> simp [hp] at hσ ⊢
    exact ⟨(t, i), he, hb⟩
  choose role hrole using hside
  have huniq : ∀ t i, role (sideEdge t i) (sideEnd (pos t) i) = (t, i) := fun t i => by
    obtain ⟨he, hb⟩ := hrole (sideEdge t i) (sideEnd (pos t) i)
    revert he hb
    generalize role (sideEdge t i) (sideEnd (pos t) i) = p
    obtain ⟨t', i'⟩ := p
    intro he hb
    obtain rfl : t' = t := side_unique hdr (hpos t') (hpos t) he hb
    exact Prod.ext rfl (sideEdge_injective t' he)
  choose site win H hsm hinj hor hface hcoupon hwin hclear using
    fun t => exists_site hT hdr (hpos t)
  have hcore := fun e : OrderedEdge T => hdr.2.1 _ _ e.2.1 e.2.2
  refine ⟨{
    core := fun e => core e.1.1 e.1.2
    site := site
    siteOf := fun e b => (role e b).1
    place := fun e b => sidePlace (pos (role e b).1) (role e b).2
    height := fun e b => H (role e b).1 (role e b).2
    window := fun e b => win (role e b).1 (role e b).2
    core_smooth := fun e => (hcore e).1
    core_regular := fun e => (hcore e).2.2.1
    core_injective := fun e e' s hs s' hs' h => by
      obtain ⟨h1, h2⟩ := hdr.2.2.1 _ _ _ _ e.2.1 e'.2.1 e.2.2 e'.2.2 s hs s' hs' h
      obtain rfl : e = e' := Subtype.ext (Prod.ext h1 h2)
      exact ⟨rfl, (hcore e).2.1 hs hs' h⟩
    site_smooth := hsm
    site_injective := fun t t' q q' h => by
      obtain rfl : t = t' := OrderedTriangle.ext_vertices
        (eq_of_mem_openFace (hface t q) (h ▸ hface t' q'))
      exact ⟨rfl, hinj t h⟩
    site_positive := hor
    height_smooth := fun e b => (hwin _ _).1
    height_deriv := fun e b => (hwin _ _).2.1
    place_mem := fun e b => by
      generalize (role e b).2 = i
      cases pos (role e b).1 <;> fin_cases i <;> norm_num [sidePlace]
    window_mem := fun e b => by
      have h := (hwin (role e b).1 (role e b).2).2.2.1
      rw [(hrole e b).2] at h
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at h <;>
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
    window_lt := fun e => by
      have h := (hwin (role e false).1 (role e false).2).2.2.1
      have h' := (hwin (role e true).1 (role e true).2).2.2.1
      rw [(hrole e false).2] at h
      rw [(hrole e true).2] at h'
      simp only [Bool.false_eq_true, if_false, if_true] at h h'
      linarith [h.2, h'.1]
    height_window := fun e b => by
      have h := (hwin (role e b).1 (role e b).2).2.2.2.1
      rwa [(hrole e b).2] at h
    height_level := fun e b => by
      have h := (hwin (role e b).1 (role e b).2).2.2.2.2.1
      rwa [(hrole e b).2] at h
    straight := fun e b => by
      have h := (hwin (role e b).1 (role e b).2).2.2.2.2.2
      rwa [(hrole e b).2, (hrole e b).1] at h
    clear := fun e t s hs q hq h => by
      obtain ⟨i, rfl, hsI⟩ := hclear t e s hs q hq h
      refine ⟨sideEnd (pos t) i, ?_, ?_⟩ <;> simp only [huniq]
      exact hsI }, pos, fun e => rfl, hpos, fun t i => ?_,
    fun e b => ⟨(role e b).2, hrole e b⟩, hface, hcoupon⟩
  simp [huniq]

end FieldTheoryResults.RTDefect

end
