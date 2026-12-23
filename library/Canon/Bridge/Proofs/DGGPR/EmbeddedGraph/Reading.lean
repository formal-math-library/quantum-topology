/-
The reading of a ribbon graph with ends at marked points in the cube.
-/
import Canon.Bridge.Proofs.DGGPR.EmbeddedGraph.Picture
import Canon.Lemmas.Bordism.EndsEmbedding

/-!
# Reading a ribbon graph with ends at marked points

Every ribbon graph in a bordism that ends at the marked points of the two surfaces can be read in
space so that it runs through the cube, and so that suitable collars of the bordism become products
with the bottom and the top face over the marked points.

## Main results

* `DGGPR.exists_cubeReading`
-/

universe v u

open CategoryTheory Set
open scoped Manifold ContDiff
open BordismB (ClosedOrientedManifold)
open RibbonGraphB (openCube spaceOrientation)

noncomputable section

namespace DGGPR

open Canon (EmbeddedRibbonGraph CouponColour collarModel differential)
open Canon.EmbeddedRibbonGraph (IsThroughCube)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Ends

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X] {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}
  {G : EmbeddedRibbonGraph C (CouponColour C) (𝓡∂ (2 + 1)) X}

/-- A graph in a 3-manifold with ends at marked points of a part of the boundary, read in a bordism
with this part as outgoing boundary. -/
theorem EndsAt.exists_hasGraphEnds {F : ClosedOrientedManifold 2} {f : F.carrier → X} {top : Bool}
    {P : Set (MarkedPoint C F)} (h : EndsAt o G f top P) (hP : P.Finite)
    (hinj : InjOn MarkedPoint.pt P) (hf : MDifferentiable (𝓡 2) (𝓡∂ (2 + 1)) f)
    (hfree : ∀ i b k, G.endpoint (i, b) = Sum.inr k →
      G.curve (Sum.inr i) ((b : ℕ) : ℝ) ∈ (𝓡∂ (2 + 1)).boundary X)
    {Z : Canon.ClosedOrientedManifold 2} {B : Canon.Bordism Z F.toOther}
    (θ : X ≃ₘ^∞⟮𝓡∂ (2 + 1), collarModel 2⟯ B.carrier) (hθ : ∀ y, B.outFace y = θ (f y)) :
    ∃ (Q : Canon.EndPoints C F.toOther) (m : Fin Q.num → MarkedPoint C F), range m = P ∧
      (∀ j, Q.point j = (m j).pt) ∧ B.HasGraphEnds (G.mapDiffeomorph θ) Q := by
  obtain ⟨n, m, hm, rfl⟩ := hP.fin_param
  choose i b k hk hcol _ hpt w hw hframe using fun j => h.exists_end (m j) (mem_range_self j)
  have hli := fun j => (hframe j).linearIndependent
  have hd : ∀ y (v : EuclideanSpace ℝ (Fin 2)),
      differential (𝓡 2) (collarModel 2) B.outFace y v =
        mfderiv (𝓡∂ (2 + 1)) (collarModel 2) θ (f y) (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) f y v) :=
    fun y v => by
      rw [differential, show B.outFace = θ ∘ f from funext hθ,
        mfderiv_comp y (θ.mdifferentiable (by simp) _) (hf y)]
      rfl
  have hθd : ∀ {x y : X}, x = y → ∀ {u v : EuclideanSpace ℝ (Fin (2 + 1))},
      (mfderiv (𝓡∂ (2 + 1)) (collarModel 2) θ x u :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          mfderiv (𝓡∂ (2 + 1)) (collarModel 2) θ y v ↔ u = v := by
    rintro x _ rfl u v
    exact (θ.mfderivToContinuousLinearEquiv (by simp) x).injective.eq_iff
  refine ⟨{ num := n, point := fun j => (m j).pt
            injective_point := fun j j' e => hm (hinj (mem_range_self j) (mem_range_self j') e)
            vector := w
            vector_ne_zero := fun j h0 => (hli j).ne_zero 1 ?_
            starts := fun j => decide (b j = 0), colour := fun j => (m j).colour }, m, rfl,
    fun _ => rfl, ?_, fun y hy => ?_,
    fun j => ⟨i j, b j, k j, hk j, hcol j, ?_, ?_, ⟨1, one_pos, ?_⟩, rfl⟩⟩
  · exact (congrArg (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) f (m j).pt) h0).trans (map_zero _)
  · intro i' b' k' hk'
    have h1 := hfree i' b' k' hk'
    rw [← ModelWithCorners.compl_interior] at h1 ⊢
    exact fun h2 => h1 (((θ.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).2 h2)
  · obtain ⟨x, hx, e⟩ := (Canon.EmbeddedRibbonGraph.image_map G θ.contMDiff θ.injective _).subset hy
    obtain rfl : x = f y := θ.injective (e.trans (hθ y))
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := h.exists_mark y hx
    exact ⟨j, hj⟩
  · exact (congrArg θ (hpt j)).trans (hθ _).symm
  · rintro ⟨v, hv⟩
    have h1 := (hd _ v).symm.trans (hv.trans (Canon.EmbeddedRibbonGraph.velocity_map G _ _ _ _
      (Canon.arcEnd_mem_Icc (b j))))
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) f (m j).pt
    have h2 : L v = G.velocity (Sum.inr (i j)) ((b j : ℕ) : ℝ) := (hθd (hpt j).symm).1 h1
    have h3 : L ∘ ![v, w j, (m j).vec] =
        ![G.velocity (Sum.inr (i j)) ((b j : ℕ) : ℝ), L (w j), L (m j).vec] := by
      funext l
      fin_cases l
      exacts [h2, rfl, rfl]
    have h4 := ((h3 ▸ hli j : LinearIndependent ℝ (L ∘ ![v, w j, (m j).vec])).of_comp
      L.toLinearMap).fintype_card_le_finrank
    simp at h4
  · rw [one_smul, hd]
    exact (hθd (hpt j)).2 (hw j)

end Ends

variable {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {G : EmbeddedRibbonGraph C (CouponColour C) (𝓡∂ (2 + 1)) W.carrier}

/-- **A ribbon graph with ends at marked points runs through the cube** in a suitable reading. -/
theorem exists_cubeReading (hI : EndsAt W.orientation G W.inEnd false S.marks)
    (hO : EndsAt W.orientation G W.outEnd true S'.marks)
    (hfree : ∀ i k j, G.endpoint (i, k) = Sum.inr j →
      G.curve (Sum.inr i) ((k : ℕ) : ℝ) ∈ (𝓡∂ (2 + 1)).boundary W.carrier) :
    ∃ (R : W.Recollaring) (f : W.carrier → ℝ × ℝ × ℝ) (O : Set W.carrier) (s : ℝ)
      (A B : RibbonGraphB.Boundary C), 0 < s ∧ G.IsReading f O ∧
      (∀ x ∈ O, W.orientation.PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) f x) ∧
      IsThroughCube f G A B ∧ (∀ x ∈ G.image, f x ∈ openCube ↔ (𝓡∂ (2 + 1)).IsInteriorPoint x) ∧
      IsFace R.inLine f O false s A S.marks ∧ IsFace R.outLine f O true s B S'.marks := by
  obtain ⟨P, m, hm, hPm, hP⟩ := hI.exists_hasGraphEnds (B := W.toOther.reverse) S.finite_marks
    S.injOn_pt (W.contMDiff_inEnd.mdifferentiable (by simp)) hfree W.toOtherDiffeomorph
    fun y => (congrArg (fun t => W.toOtherDiffeomorph (W.inCollar (t, y)))
      BordismB.halfLineMk_zero).symm
  obtain ⟨Q, m', hm', hQm, hQ⟩ := hO.exists_hasGraphEnds (B := W.toOther) S'.finite_marks
    S'.injOn_pt (W.contMDiff_outEnd.mdifferentiable (by simp)) hfree W.toOtherDiffeomorph
    fun y => (congrArg (fun t => W.toOtherDiffeomorph (W.outCollar (t, y)))
      BordismB.halfLineMk_zero).symm
  obtain ⟨R, hRI, hRO⟩ := BordismB.exists_recollaring hP hQ
  obtain ⟨F⟩ := CGP.Bridge.exists_facePicture hRI hRO
  let f : W.carrier → ℝ × ℝ × ℝ := Knot.coords3 ∘ F.map ∘ R.toModel
  let O : Set W.carrier := R.toModel ⁻¹' F.dom
  have hin : ∀ x u, R.toModel (R.inLine x u) =
      R.model.inCollar (x, Canon.Manifold.halfLineMk u) := fun _ _ => R.toModel.apply_symm_apply _
  have hout : ∀ y u, R.toModel (R.outLine y u) =
      R.model.outCollar (y, Canon.Manifold.halfLineMk u) := fun _ _ => R.toModel.apply_symm_apply _
  obtain ⟨A, hA⟩ := exists_isFace (c := R.inLine) (f := f) (O := O) (top := false) (s := F.scale) m
    F.bottom_injective F.bottom_mem fun j => by
      obtain ⟨g, U, d, hU, hbU, hd, hsd, hgb, hgd, hgs, -, -, hprod⟩ := F.bottom_product j
      refine ⟨g, U, d, hU, hbU, hd, hsd, hgb.trans (hPm j), hgd, hgs.2, fun q hq u hu => ?_⟩
      have h := hprod q hq u hu
      rw [← hin] at h
      exact h
  obtain ⟨B, hB⟩ := exists_isFace (c := R.outLine) (f := f) (O := O) (top := true) (s := F.scale) m'
    F.top_injective F.top_mem fun j => by
      obtain ⟨g, U, d, hU, hbU, hd, hsd, hgb, hgd, hgs, -, -, hprod⟩ := F.top_product j
      refine ⟨g, U, d, hU, hbU, hd, hsd, hgb.trans (hQm j), hgd, hgs.2, fun q hq u hu => ?_⟩
      have h := hprod q hq u hu
      rw [← hout] at h
      exact h
  have hr : G.IsReading f O := isReading_picture F
  have hfd : ∀ x ∈ O, MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) f x := fun x hx =>
    (hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have ho := fun x (hx : x ∈ O) => preservesAt_picture F R.preserves_toModel hx
  rw [hm] at hA
  rw [hm'] at hB
  have hAr : IsReadOnFace G f W.inEnd false A := by
    refine hA.isReadOnFace hfd ho (W.contMDiff_inEnd.mdifferentiable (by simp)) R.inLine_zero hI
      fun p hp i k h d hd => ?_
    obtain ⟨j, rfl⟩ := hm.symm.subset hp
    rw [← hPm j] at h ⊢
    exact eventually_line hRI ((congrArg R.toModel h).trans (R.toModel_inEnd _)) hd
  have hBr : IsReadOnFace G f W.outEnd true B := by
    refine hB.isReadOnFace hfd ho (W.contMDiff_outEnd.mdifferentiable (by simp)) R.outLine_zero hO
      fun p hp i k h d hd => ?_
    obtain ⟨j, rfl⟩ := hm'.symm.subset hp
    rw [← hQm j] at h ⊢
    exact eventually_line hRO ((congrArg R.toModel h).trans (R.toModel_outEnd _)) hd
  have hbd : (𝓡∂ (2 + 1)).boundary W.carrier ⊆ range W.inEnd ∪ range W.outEnd := by
    rw [← W.range_sumElim_ends, Sum.elim_range]
  have hcube : ∀ x ∈ G.image, (𝓡∂ (2 + 1)).IsInteriorPoint x → f x ∈ openCube := fun x hx hint =>
    F.mem_openCube _ ((EmbeddedRibbonGraph.image_map G R.toModel.contMDiff R.toModel.injective
      _).symm.subset ⟨x, hx, rfl⟩) (((R.toModel.isLocalDiffeomorph x).isInteriorPoint_iff
        (by simp)).1 hint)
  refine ⟨R, f, O, F.scale, A, B, F.scale_pos, hr, ho, isThroughCube_of_isReadOnFace hr
    (upward_picture F) hcube hfree hbd hAr hBr, fun x hx => ⟨fun h => by_contra fun hb => ?_,
      hcube x hx⟩, hA, hB⟩
  rw [(𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint, not_not] at hb
  obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := hbd hb
  · obtain ⟨a, -, i, k, j, -, e, he⟩ := hAr.exists_point y hx
    rw [← e, he.curve_eq] at h
    exact lt_irrefl _ h.2.1
  · obtain ⟨a, -, i, k, j, -, e, he⟩ := hBr.exists_point y hx
    rw [← e, he.curve_eq] at h
    exact lt_irrefl _ h.2.2

end DGGPR

end
