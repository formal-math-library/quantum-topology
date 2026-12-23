/-
Planar networks redrawn with the same value and the same colourings.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponStandard
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Redrawing
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Section
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Trace

/-!
# Redrawn networks

A planar network is drawn by plane curves and upright rectangles, framed towards the viewer. Pushes
give further drawings with the same value and the same numbers of colourings.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.IsRedrawing`: such a drawing.

## Main results

* `DefectTQFT.FrobeniusNetwork.exists_isRedrawing`: a network has one.
* `DefectTQFT.FrobeniusNetwork.IsRedrawing.push`: pushes give more.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB.PlanarCurves

variable {G : RibbonGraphB}

/-- The points of a drawing. -/
def points (P : PlanarCurves G) : Set (ℝ × ℝ) :=
  (⋃ r, P.curve r '' Icc 0 1) ∪ ⋃ c, P.square c '' unitSquare

/-- The points of a pushed drawing are the pushed points. -/
theorem IsPush.points_push {P : PlanarCurves G} {g : ℝ × ℝ → ℝ × ℝ} (hg : P.IsPush g) :
    (P.push g).points = (fun p => p + g p) '' P.points := by
  have hsq : ∀ c, (P.push g).square c '' unitSquare =
      (fun q => P.square c q + g (P.square c q)) '' unitSquare := fun c =>
    image_congr fun q hq => by simpa using hg.square_push 1 c hq
  simp only [points, image_union, image_iUnion, image_image, hsq]
  rfl

end RibbonGraphB.PlanarCurves

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {X Y : Boundary C}

/-- A drawing of the graph of a network by curves and upright rectangles, with the value of the
network and the numbers of colourings of its trace. -/
structure IsRedrawing (hθ : TensorCat.IsRibbon θ) (hX : X.IsCentred) (hY : Y.IsCentred)
    (D : Diagram X Y) (P : PlanarCurves D.graph) : Prop where
  isGood : P.IsGood D.colouring X Y
  across : ∀ c, ∃ l r : ℝ, l < r ∧ ∀ q, P.across c q = l + (r - l) * q.1
  value : ∀ E : Diagram X Y, E.shape = P.shape D.colouring →
    E.presentedVal hθ hX hY = D.presentedVal hθ hX hY
  count : ∀ g, Nat.card (colourings P.points
      (Sum.elim (edgePoints X false) (edgePoints Y true)) g) =
    Nat.card (colourings (planarTrace D) (Sum.elim (edgePoints X false) (edgePoints Y true)) g)

variable {hθ : TensorCat.IsRibbon θ} {hX : X.IsCentred} {hY : Y.IsCentred} {D : Diagram X Y}

/-- The rectangles of a redrawn network have distinct coordinates. -/
theorem IsRedrawing.square_eq {P : PlanarCurves D.graph} (h : IsRedrawing hθ hX hY D P)
    (c : Fin D.graph.coupons) : ∃ l r : ℝ, l < r ∧ ∀ q,
      P.square c q = (l + (r - l) * q.1, P.low c + P.high c * q.2) := by
  obtain ⟨l, r, hlr, he⟩ := h.across c
  exact ⟨l, r, hlr, fun q => by rw [PlanarCurves.square, he]⟩

/-- **Pushes keep redrawings.** -/
theorem IsRedrawing.push {P : PlanarCurves D.graph} (h : IsRedrawing hθ hX hY D P)
    {g : ℝ × ℝ → ℝ × ℝ} (hg : P.IsPush g) : IsRedrawing hθ hX hY D (P.push g) := by
  refine ⟨hg.isGood_push h.isGood, h.across, fun E hE => ?_, fun col => ?_⟩
  · obtain ⟨E₀, hE₀⟩ := h.isGood.exists_diagram hX hY
    exact ((hg.presentedVal_eq h.isGood hθ hX hY hE₀ hE).symm.trans (h.value E₀ hE₀))
  obtain ⟨φ, hφ, -⟩ := LineGerm.exists_homeomorph_of_bijective (contDiff_id.add hg.contDiff)
    (by simpa using hg.bijective 1 (right_mem_Icc.2 zero_le_one))
    (fun p => by simpa [Pi.add_def] using hg.regular 1 (right_mem_Icc.2 zero_le_one) p)
  have hfix : φ ∘ Sum.elim (edgePoints X false) (edgePoints Y true) =
      Sum.elim (edgePoints X false) (edgePoints Y true) := by
    have key : ∀ (y : ℝ) (top : Bool), φ (y, level top) = (y, level top) := fun y top => by
      have hout : ((y, level top) : ℝ × ℝ) ∉ openSquare := fun h => by
        cases top <;> simp [level, openSquare] at h
      rw [hφ]
      simp [hg.eq_zero hout]
    funext i
    rcases i with i | i <;> exact key _ _
  have htr : (P.push g).points = φ '' P.points := by
    rw [hg.points_push, hφ]
    rfl
  conv_lhs => rw [htr, ← hfix]
  rw [card_colourings_image, h.count]

/-- **An upright diagram is redrawn by curves framed towards the viewer.** -/
theorem exists_isRedrawing (hD : IsUprightDiagram D) (hθ : TensorCat.IsRibbon θ)
    (hX : X.IsCentred) (hY : Y.IsCentred) :
    ∃ P : PlanarCurves D.graph, IsRedrawing hθ hX hY D P ∧
      (∀ r s, P.curve r s = (D.strand r s).2) ∧
      ∀ c, ∀ q ∈ unitSquare, P.across c q = (D.plaque c q).2.1 := by
  choose l r b t hlr hbt hu using hD.upright
  let P : PlanarCurves D.graph :=
    { curve := fun i s => (D.strand i s).2
      across := fun c q => l c + (r c - l c) * q.1
      low := b
      high := fun c => t c - b c }
  have hlev : ∀ e : Bool, level e ∈ Icc (0 : ℝ) 1 := fun e => by cases e <;> simp [level]
  have hst : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, D.strand i s = (1 / 2, P.curve i s) := fun i s hs =>
    Prod.ext (hD.inPlane i s hs).1 rfl
  have hsq : ∀ c, ∀ q ∈ unitSquare, D.plaque c q = (1 / 2, P.square c q) := fun c q hq => hu c q hq
  have hder : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, deriv (D.strand i) s = (0, deriv (P.curve i) s) :=
    fun i s hs => Prod.ext (deriv_strand_fst_eq_zero hD i hs)
      ((hasFDerivAt_snd.comp_hasDerivAt s
        ((D.strand_contDiff i).differentiable (by simp) s).hasDerivAt).deriv.symm)
  have hgood : P.IsGood D.colouring X Y :=
    { annular := hD.annular
      contDiff := fun i => (D.strand_contDiff i).snd
      regular := fun i s hs h0 => (D.framing_independent i s hs).ne_zero 0
        (show deriv (D.strand i) s = 0 by rw [hder i s hs, h0]; rfl)
      injective := fun i i' s hs s' hs' h => by
        obtain ⟨rfl, h'⟩ := D.strand_injective i i' s s' hs hs'
          (by rw [hst i s hs, hst i' s' hs', h])
        exact ⟨rfl, h'.resolve_right fun h'' => by simp [hD.annular i] at h''⟩
      contDiff_across := fun c => by
        simp only [P]
        fun_prop
      across_increases := fun c q _ => by
        have hd : HasFDerivAt (P.across c)
            ((r c - l c) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
          (hasFDerivAt_fst.const_mul _).const_add _
        rw [hd.fderiv]
        simpa using sub_pos.2 (hlr c)
      high_pos := fun c => sub_pos.2 (hbt c)
      square_mem := fun c q hq => by
        have h := D.plaque_mem_openCube c q hq
        rw [hsq c q hq] at h
        exact ⟨h.1.2, h.2⟩
      square_injective := fun c c' q hq q' hq' h =>
        (D.plaque_injective c c' q q' hq hq' (by rw [hsq c q hq, hsq c' q' hq', h])).1
      avoids := fun i c s hs q hq h =>
        D.strand_plaque i c s q hs hq (by rw [hst i s hs, hsq c q hq, h])
      attached := fun c top => ?_
      mem := fun i s hs hf => by
        have h := D.strand_mem_openCube i s hs hf
        exact ⟨h.1.2, h.2⟩
      free := fun e he => by
        obtain ⟨top, a, ha, hcol, hdir, hv, -, hev⟩ := D.free_end e he
        exact ⟨top, a, ha, hcol, hdir, congrArg Prod.snd hv, hev.mono fun s hs => hs.2.1⟩
      covered := fun top a ha => by
        obtain ⟨e, he, h⟩ := D.boundary_covered top a ha
        exact ⟨e, he, congrArg Prod.snd h⟩ }
  · refine ⟨P, ⟨hgood, fun c => ⟨l c, r c, hlr c, fun q => rfl⟩, fun E hE => ?_, fun g => ?_⟩,
      fun r s => rfl, fun c q hq => by rw [hu c q hq]⟩
    · obtain ⟨D', hD', hval⟩ := exists_reframed hθ hD hX hY
      rw [hval, ← E.ofShape_eq _ hE]
      refine Diagram.presentedVal_eq_of_figure_eq hθ hX hY (Prod.ext (Set.ext fun z =>
        exists_congr fun i => ?_) (congrArg range (funext fun c => Prod.ext (funext fun q => ?_) rfl)))
      · exact Set.ext_iff.1 (congrArg Prod.fst (curveFigureOn_congr zero_lt_one
          ((differentiable_const _).prodMk ((hgood.contDiff i).differentiable (by simp)))
          ((D.strand_contDiff i).differentiable (by simp))
          (fun s hs => (hst i s hs).symm) (fun _ _ => rfl) (outward (D.graph.dir i))
          (D.colouring.ribbon i))) z
      · exact (hsq c q q.2).symm
    · have e : P.points = planarTrace D := by
        rw [PlanarCurves.points, planarTrace]
        refine congrArg₂ (· ∪ ·) rfl (iUnion_congr fun c => image_congr fun q hq => ?_)
        rw [hsq c q hq]
      rw [e]
  · obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    have h4 := List.forall₂_iff_get.1 h3
    refine List.forall₂_iff_get.2 ⟨h4.1, fun i hi hi' => ?_⟩
    obtain ⟨hpt, ⟨a, β, hβ, hd⟩, -⟩ := h4.2 i hi hi'
    have hq : (xs.get ⟨i, hi'⟩, level top) ∈ unitSquare :=
      ⟨Ioo_subset_Icc_self (h2 _ (List.get_mem _ _)), hlev top⟩
    refine ⟨?_, ?_⟩
    · rw [hsq c _ hq, hst _ _ (hlev _)] at hpt
      exact (Prod.mk.inj hpt).2
    · have h5 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hd
      rw [(fderiv_plaque_rectangle (hu c) hq).1, (fderiv_plaque_rectangle (hu c) hq).2,
        hder _ _ (hlev _)] at h5
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add] at h5
      rw [Prod.smul_snd, smul_eq_mul] at h5
      rw [h5]
      have hsign : outward top * outward top = 1 := by cases top <;> simp [outward]
      have e : outward top * (β * outward top * (t c - b c)) = β * (t c - b c) := by
        linear_combination (β * (t c - b c)) * hsign
      exact e ▸ mul_pos hβ (sub_pos.2 (hbt c))

/-- **A redrawn upright diagram is upright.** -/
theorem IsRedrawing.exists_upright {P : PlanarCurves D.graph} (hD : IsUprightDiagram D)
    (h : IsRedrawing hθ hX hY D P) :
    ∃ (E : Diagram X Y) (hE : E.shape = P.shape D.colouring),
      IsUprightDiagram (E.ofShape _ hE) ∧ (E.ofShape _ hE).IsPlanarFramed := by
  obtain ⟨E, hE⟩ := h.isGood.exists_diagram hX hY
  refine ⟨E, hE, ⟨hD.annular, hD.ends, fun r s _ => ⟨rfl, one_pos⟩, fun c => ?_,
    hD.legs_ne⟩, fun r s _ => ⟨1, one_pos, 0, ?_⟩⟩
  · obtain ⟨l, r, hlr, he⟩ := h.square_eq c
    refine ⟨l, r, P.low c, P.low c + P.high c, hlr, by linarith [h.isGood.high_pos c],
      fun q _ => ?_⟩
    show ((1 / 2 : ℝ), P.square c q) = _
    rw [he, add_sub_cancel_left]
  · show ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = _
    simp

variable {A : C} [FrobeniusObj A]

end DefectTQFT.FrobeniusNetwork

end
