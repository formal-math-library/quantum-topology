/-
Sliced front pictures and their pieces.
-/
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Pieces
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Section
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Straighten

/-!
# Sliced front pictures

A front picture framed on the side of the viewer has the value of its push which flattens it off
the windows of its crossings and makes it vertical at given heights.  So its value is the
composite of the values of the pieces between these heights, whose bottom and top carry the words
of the rows.

## Main definitions

* `RibbonGraphB.Diagram.slicedShape`: the pushed picture.

## Main results

* `RibbonGraphB.Diagram.IsFrontPicture.exists_sliced`: the slicing.
* `RibbonGraphB.Diagram.planarValue_of_cuts`: the composite across a cut.
* `RibbonGraphB.Diagram.inCentrePlane_piece`: pieces off the windows are planar.
-/

open CategoryTheory MonoidalCategory Set Filter
open DefectTQFT.FrobeniusNetwork (IsPiece planarValue)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The picture pushed by the weight of the windows and a slide, framed towards the viewer. -/
def slicedShape (D : Diagram A B) (W : Finset (ℝ × ℝ)) (γ : ℝ × ℝ → ℝ) : Shape C :=
  Shape.mk D.graph D.colouring (fun r s => pushPoint (windowWeight W) γ (D.strand r s))
    (fun _ _ => (1, 0, 0)) D.plaque

variable {D : Diagram A B} {W : Finset (ℝ × ℝ)} {γ : ℝ × ℝ → ℝ} {E : Diagram A B}
  (hE : E.shape = D.slicedShape W γ)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Off the windows the weight vanishes nearby. -/
theorem eventually_windowWeight_eq_zero {z : ℝ} (hz : ∀ w ∈ W, z ∉ Icc w.1 w.2) :
    ∀ᶠ t in 𝓝 z, windowWeight W t = 0 :=
  ((W.finite_toSet.eventually_all).2 fun w hw =>
    isClosed_Icc.isOpen_compl.mem_nhds (hz w hw)).mono fun _ ht =>
      windowWeight_eq_zero fun w hw h => ht w hw (Ioo_subset_Icc_self h)

/-- **A piece of a sliced picture off the windows** lies in the plane of the centres. -/
theorem inCentrePlane_piece {X Y : Boundary C} {T : Diagram X Y} {a b : ℝ}
    (hT : IsPiece T (E.ofShape _ hE) a b)
    (hW : ∀ z ∈ Icc a b, ∀ w ∈ W, z ∉ Icc w.1 w.2) : T.InCentrePlane := by
  intro r s hs
  obtain ⟨r', s', -, hab, e, -, -, y, hy, w, hf⟩ := hT.exists_point r hs
  have hev : ∀ᶠ u in 𝓝 s', (pushPoint (windowWeight W) γ (D.strand r' u)).1 = 1 / 2 :=
    ((D.strand_contDiff r').continuous.snd.snd.continuousAt.eventually
      (eventually_windowWeight_eq_zero (z := (D.strand r' s').2.2) (hW _ hab))).mono fun u hu => by
        simp [pushPoint, hu]
  refine ⟨by rw [e]; exact hev.self_of_nhds, ?_⟩
  have hd : (deriv ((E.ofShape _ hE).strand r') s').1 = 0 := by
    have h₁ := hasFDerivAt_fst.comp_hasDerivAt s'
      (((E.ofShape _ hE).strand_contDiff r').differentiable (by simp) s').hasDerivAt
    exact h₁.unique ((hasDerivAt_const s' (1 / 2 : ℝ)).congr_of_eventuallyEq hev)
  rw [hf, slabDeriv_apply]
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hd, mul_zero, add_zero]
  exact mul_pos hy (zero_lt_one' ℝ)

/-- The pushed picture keeps the heights. -/
theorem sliced_height (r : Fin D.graph.ribbons) (s : ℝ) :
    ((E.ofShape _ hE).strand r s).2.2 = (D.strand r s).2.2 :=
  rfl

/-- The pushed picture keeps the speeds of the heights. -/
theorem sliced_deriv_height (h : D.IsDepthPush (windowWeight W) γ) (r : Fin D.graph.ribbons)
    (s : ℝ) :
    (deriv ((E.ofShape _ hE).strand r) s).2.2 = (deriv (D.strand r) s).2.2 := by
  have e : deriv ((E.ofShape _ hE).strand r) s = _ :=
    (hasDerivAt_pushPoint h.contDiff_weight h.contDiff_slide (D.strand_contDiff r) s).deriv
  rw [e]

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The slicing of a front picture.** -/
theorem IsFrontPicture.exists_sliced (hD : D.IsFrontPicture) (hθ : TensorCat.IsRibbon θ)
    (hA : A.IsCentred) (hB : B.IsCentred)
    (hfront : D.IsFramedToViewer)
    (W : Finset (ℝ × ℝ))
    (hdouble : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (D.strand r s).2 = (D.strand r' s').2 → (r, s) ≠ (r', s') →
        ∃ w ∈ W, (D.strand r s).2.2 ∈ Ioo w.1 w.2)
    {L : Set ℝ} (hL : L.Finite) (hL01 : L ⊆ Ioo 0 1) (hLW : ∀ z ∈ L, ∀ w ∈ W, z ∉ Icc w.1 w.2)
    (hreg : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ L → (deriv (D.strand r) s).2.2 ≠ 0)
    (hcoupon : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ L) :
    ∃ γ, D.IsDepthPush (windowWeight W) γ ∧ ∃ (E : Diagram A B) (hE : E.shape = D.slicedShape W γ),
      D.presentedVal hθ hA hB = (E.ofShape _ hE).presentedVal hθ hA hB ∧
      (E.ofShape _ hE).IsFrontPicture ∧
      ∀ z ∈ L, ∀ {n : ℕ} (r : Fin n → Fin D.graph.ribbons) (s : Fin n → ℝ), D.IsRowAt z r s →
        (E.ofShape _ hE).toSurface.IsCut z ∧ ∃ X : Boundary C, X.IsCentred ∧
          X.toSurface.IsSection (E.ofShape _ hE).toSurface.figure z ∧
          X.colWord = D.rowWord r s ∧
          ∀ top i, ∃ hi : i.1 < n, DefectTQFT.FrobeniusNetwork.edgePoints X top i =
            (((E.ofShape _ hE).strand (r ⟨i.1, hi⟩) (s ⟨i.1, hi⟩)).2.1, level top) := by
  obtain ⟨D₁, hD₁, hval⟩ := hD.exists_frontFramed hθ hA hB hfront
  obtain ⟨γ, hp, hvert⟩ := D.exists_slicing W hdouble hL hL01 hLW hreg hcoupon
  set D' := D₁.ofShape _ hD₁
  have hp' : D'.IsDepthPush (windowWeight W) γ :=
    ⟨hp.contDiff_weight, hp.contDiff_slide, hp.weight_mem, hp.weight_pos, hp.tsupport_subset,
      hp.slope⟩
  have hD' : D'.IsFrontPicture := ⟨hD.annular, hD.upright, hD.immersed, hD.avoids⟩
  obtain ⟨E, hE, hE'⟩ := hp'.exists_pushed hD' hθ hA hB fun _ _ => rfl
  refine ⟨γ, hp, E, hE, ?_, hp'.isFrontPicture hD' hE, fun z hz n r s hrow => ?_⟩
  · exact hval.trans (((congrArg (fun d => Diagram.presentedVal hθ d hA hB)
      (D₁.ofShape_eq _ hD₁)).symm.trans hE').trans
        (congrArg (fun d => Diagram.presentedVal hθ d hA hB) (E.ofShape_eq _ hE)).symm)
  replace hE : E.shape = D.slicedShape W γ := hE
  set E' := E.ofShape _ hE
  have hrow' : E'.IsRowAt z r s := ⟨hrow.mem, hrow.height, hrow.pushPoint_lt hp, hrow.all⟩
  have hword : E'.rowWord r s = D.rowWord r s := by
    refine congrArg List.ofFn (funext fun i => ?_)
    show (D.colouring.ribbon (r i), if 0 < (deriv (E'.strand (r i)) (s i)).2.2 then
      D.graph.dir (r i) else !D.graph.dir (r i)) = _
    rw [sliced_deriv_height hE hp]
    rfl
  have hfst : ∀ r' u, (E'.strand r' u).2.2 = z → (E'.strand r' u).1 = 1 / 2 := fun r' u e => by
    show 1 / 2 + windowWeight W (D.strand r' u).2.2 * _ = _
    rw [show (D.strand r' u).2.2 = z from e,
      (eventually_windowWeight_eq_zero (hLW z hz)).self_of_nhds]
    ring
  obtain ⟨hcut, X, hX, hsec, hX', hpl⟩ := hrow'.exists_section (hL01 hz)
    (fun c q hq e => hcoupon c q hq (by rw [show (D.plaque c q).2.2 = z from e]; exact hz))
    (fun i => by
      rw [sliced_deriv_height hE hp]
      exact hreg _ _ (hrow.mem i) (by rw [hrow.height i]; exact hz))
    (fun _ _ => rfl) hfst fun i => by
      have hv := hvert (r i) (s i) (hrow.mem i) (by rw [hrow.height i]; exact hz)
      have he := hv.self_of_nhds
      filter_upwards [hv] with u hu
      exact ⟨hu.1, hu.2.trans he.2.symm⟩
  exact ⟨hcut, X, hX, hsec, hX'.trans hword, hpl⟩

/-- **The value across a cut**, from the values of the pieces on both sides. -/
theorem planarValue_of_cuts (hθ : TensorCat.IsRibbon θ) {D : Diagram A B} {X Y Z : Boundary C}
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ 1)
    (hca : D.toSurface.IsCut a) (hcb : D.toSurface.IsCut b) (hcc : D.toSurface.IsCut c)
    (hX : X.IsCentred) (hY : Y.IsCentred) (hZ : Z.IsCentred)
    (sX : X.toSurface.IsSection D.toSurface.figure a)
    (sY : Y.toSurface.IsSection D.toSurface.figure b)
    (sZ : Z.toSurface.IsSection D.toSurface.figure c)
    {φ : Autonomous.listObj TangleB.RibbonCat.signedObj X.colWord ⟶
      Autonomous.listObj TangleB.RibbonCat.signedObj Y.colWord}
    {ψ : Autonomous.listObj TangleB.RibbonCat.signedObj Y.colWord ⟶
      Autonomous.listObj TangleB.RibbonCat.signedObj Z.colWord}
    (hφ : ∀ T : Diagram X Y, IsPiece T D a b → planarValue hθ T hX hY = φ)
    (hψ : ∀ T : Diagram Y Z, IsPiece T D b c → planarValue hθ T hY hZ = ψ)
    {T : Diagram X Z} (hT : IsPiece T D a c) : planarValue hθ T hX hZ = φ ≫ ψ := by
  obtain ⟨T₀, h₀⟩ := D.exists_piece hca hcb ha hab (hbc.le.trans hc) sX sY
  obtain ⟨T₁, h₁⟩ := D.exists_piece hcb hcc (ha.trans hab.le) hbc hc sY sZ
  rw [IsPiece.planarValue_comp hθ hab hbc h₀ h₁ hT hX hY hZ, hφ T₀ h₀, hψ T₁ h₁]

end RibbonGraphB.Diagram

end
