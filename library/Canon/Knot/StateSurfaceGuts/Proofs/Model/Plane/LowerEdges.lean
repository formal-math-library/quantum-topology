/-
The lower faces at the corners of the edges.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Edges
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.LowerFaces

/-!
# The lower faces at the corners of the edges

From a corner an edge of a side `true` runs along the seam of the strip down to the wall of the
can of the circle through the corner. Beside one circle the sides are the components off the state
curves. Two edges of sides `true` have one face just when their corners are on one circle and
their faces on one side of it.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.connectedComponentIn_eq_iff_of_circle`
* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.edgeFace_eq_iff_of_corner`
-/

open Set Topology Metric Manifold3
open scoped Manifold

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D} {r R : ℝ}

namespace StateDiscs

variable (S : X.StateDiscs)

/-- A connected part of the state curves is on one circle. -/
theorem subset_circle_of_isPreconnected {A : Set (EuclideanSpace ℝ (Fin 2))} {j : Fin S.count}
    (hA : IsPreconnected A) (hAc : A ⊆ X.stateCurves) {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ A)
    (haj : a ∈ S.circle j) : A ⊆ S.circle j := by
  intro b hb
  by_contra hbj
  have hc : ∀ l, IsClosed (S.circle l) := fun l =>
    ((isCompact_sphere (0 : ℂ) 1).image (S.param l).continuous).isClosed
  have hcov : ∀ y ∈ A, ∃ l, y ∈ S.circle l := fun y hy =>
    mem_iUnion.1 (show y ∈ ⋃ l, S.circle l from S.iUnion_eq ▸ hAc hy)
  obtain ⟨l₀, hl₀⟩ := hcov b hb
  obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hA (S.circle j) (⋃ l ∈ {l | l ≠ j},
    S.circle l) (hc j) ((Set.toFinite _).isClosed_biUnion fun l _ => hc l)
    (fun y hy => by
      obtain ⟨l, hl⟩ := hcov y hy
      rcases eq_or_ne l j with rfl | hlj
      · exact Or.inl hl
      · exact Or.inr (mem_biUnion (show l ∈ {l | l ≠ j} from hlj) hl))
    ⟨a, ha, haj⟩ ⟨b, hb, mem_biUnion (show l₀ ∈ {l | l ≠ j} from fun e => hbj (e ▸ hl₀)) hl₀⟩
  obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 hy'
  exact disjoint_left.1 (S.disjoint hl) hyl hy

/-- A connected set off the state curves is inside a circle with any of its points. -/
theorem subset_openDisc_iff {A : Set (EuclideanSpace ℝ (Fin 2))} (j : Fin S.count)
    (hA : IsPreconnected A) (hAc : A ⊆ X.stateCurvesᶜ) {a : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ A) : A ⊆ S.openDisc j ↔ a ∈ S.openDisc j := by
  refine ⟨fun h => h ha, fun h => ?_⟩
  have hoff : A ⊆ S.openDisc j ∪ (S.disc j)ᶜ := fun y hy => by
    by_cases hd : y ∈ S.disc j
    swap
    · exact Or.inr hd
    obtain ⟨v, hv, rfl⟩ := hd
    rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with hv' | hv'
    · exact Or.inl ⟨v, mem_ball_zero_iff.2 hv', rfl⟩
    · exact absurd (S.circle_subset j ⟨v, mem_sphere_zero_iff_norm.2 hv', rfl⟩) (hAc hy)
  exact (hA.subset_or_subset ((S.param j).isOpenMap _ isOpen_ball)
    (S.isCompact_disc j).isClosed.isOpen_compl
    (disjoint_compl_right.mono_left (S.openDisc_subset_disc j)) hoff).resolve_right
    fun h' => h' ha (S.openDisc_subset_disc j h)

/-- **Beside one circle the sides are the components off the state curves.** -/
theorem connectedComponentIn_eq_iff_of_circle (j : Fin S.count)
    {A A' : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsPreconnected A) (hA' : IsPreconnected A')
    (hAc : A ⊆ X.stateCurvesᶜ) (hA'c : A' ⊆ X.stateCurvesᶜ) {a a' q q' : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ A) (ha' : a' ∈ A') (hq : q ∈ closure A) (hqj : q ∈ S.circle j)
    (hq' : q' ∈ closure A') (hq'j : q' ∈ S.circle j) :
    connectedComponentIn X.stateCurvesᶜ a = connectedComponentIn X.stateCurvesᶜ a' ↔
      (A ⊆ S.openDisc j ↔ A' ⊆ S.openDisc j) := by
  rw [S.subset_openDisc_iff j hA hAc ha, S.subset_openDisc_iff j hA' hA'c ha']
  constructor
  · intro h
    set C := connectedComponentIn X.stateCurvesᶜ a
    have haC : a ∈ C := mem_connectedComponentIn (hAc ha)
    have ha'C : a' ∈ C := h ▸ mem_connectedComponentIn (hA'c ha')
    rw [← S.subset_openDisc_iff j isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) haC,
      S.subset_openDisc_iff j isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) ha'C]
  intro h
  obtain ⟨η, hη, hoff⟩ := S.exists_collar j
  classical
  set I : Set ℝ := if a ∈ S.openDisc j then Ioo (1 - η) 1 else Ioo 1 (1 + η) with hI
  have hIc : IsPreconnected I := by rw [hI]; split_ifs <;> exact isPreconnected_Ioo
  have hI' : ∀ t ∈ I, t ∈ Icc (1 - η) (1 + η) ∧ t ≠ 1 := fun t ht => by
    rw [hI] at ht
    split_ifs at ht <;>
      exact ⟨⟨by linarith [ht.1, hη.1], by linarith [ht.2, hη.1]⟩,
        fun e => by linarith [ht.1, ht.2]⟩
  set W := (fun z : ℝ × ℝ => S.param j ((z.1 : ℂ) * Complex.exp (z.2 * Complex.I))) '' (I ×ˢ univ)
  have hW : IsPreconnected W := (hIc.prod isPreconnected_univ).image _
    ((S.param j).continuous.comp (by fun_prop)).continuousOn
  have hWc : W ⊆ X.stateCurvesᶜ := by
    rintro _ ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hI' t ht
    have hn : ‖(t : ℂ) * Complex.exp (θ * Complex.I)‖ = t := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [h1.1, hη.2])]
    exact hoff _ (hn.symm ▸ h1) (hn.symm ▸ h2)
  -- each of the sets reaches the collar on its side
  have key : ∀ {B : Set (EuclideanSpace ℝ (Fin 2))} {b q}, IsPreconnected B →
      B ⊆ X.stateCurvesᶜ → b ∈ B → q ∈ closure B → q ∈ S.circle j →
      (b ∈ S.openDisc j ↔ a ∈ S.openDisc j) → ∃ y ∈ B, y ∈ W := by
    intro B b q hB hBc hb hq hqj hside
    have hN : IsOpen (S.param j '' ((fun w : ℂ => ‖w‖) ⁻¹' Ioo (1 - η) (1 + η))) :=
      (S.param j).isOpenMap _ (isOpen_Ioo.preimage continuous_norm)
    obtain ⟨v, hv, rfl⟩ := hqj
    obtain ⟨_, ⟨w, hw, rfl⟩, hwB⟩ := mem_closure_iff.1 hq _ hN ⟨v, by
      rw [mem_preimage, mem_sphere_zero_iff_norm.1 hv]
      exact ⟨by linarith [hη.1], by linarith [hη.1]⟩, rfl⟩
    have hw1 : ‖w‖ ≠ 1 := fun e =>
      hBc hwB (S.circle_subset j ⟨w, mem_sphere_zero_iff_norm.2 e, rfl⟩)
    have hlt : ‖w‖ < 1 ↔ a ∈ S.openDisc j := by
      rw [← hside, ← S.subset_openDisc_iff j hB hBc hb, S.subset_openDisc_iff j hB hBc hwB]
      exact ⟨fun hl => ⟨w, mem_ball_zero_iff.2 hl, rfl⟩, fun ⟨w', hw', e⟩ =>
        mem_ball_zero_iff.1 ((S.param j).injective e ▸ hw')⟩
    refine ⟨_, hwB, (‖w‖, Complex.arg w), ⟨?_, mem_univ _⟩, ?_⟩
    · obtain ⟨n1, n2⟩ := hw
      rw [hI]
      split_ifs with ha'
      · exact ⟨n1, hlt.2 ha'⟩
      · exact ⟨lt_of_le_of_ne (not_lt.1 (mt hlt.1 ha')) hw1.symm, n2⟩
    · simp only [Complex.norm_mul_exp_arg_mul_I]
  obtain ⟨y, hy, hyW⟩ := key hA hAc ha hq hqj Iff.rfl
  obtain ⟨y', hy', hy'W⟩ := key hA' hA'c ha' hq' hq'j h.symm
  refine connectedComponentIn_eq ?_
  exact ((hA.union y hy hyW hW).union y' (Or.inr hy'W) hy' hA').subset_connectedComponentIn
    (Or.inl (Or.inl ha)) (union_subset (union_subset hAc hWc) hA'c) (Or.inr ha')

end StateDiscs

variable {S : X.StateDiscs}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {Y : Type} [TopologicalSpace Y] {π : Y → E}
  {m : ℕ}
  {Ds : SkeinStructure.Guts.DiscSystem
    (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos))) m}
  {face : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
  (hPS : X.IsPlaneSystem (fun v => (π v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) r R Ds face)
  (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) π)
  (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R)

include hPS hπ hr hR in
/-- An edge runs from a corner along the seam of its strip to the wall of the can. -/
theorem IsPlaneSystem.exists_seam_point {i : Fin m} {k : D.crossings × Bool}
    (hk : k ∈ X.sideSet (face i)) {p : ℝ} (hp : |p| = 1) {z₁ : closedBall (0 : ℂ) 1}
    (hz₁ : (π (Ds.slab i (z₁, 1)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Knot.stereoInv (X.levelMap (face i) r (slabLevel 1) (X.endPoint k p))) :
    ∃ w ∈ connectedComponentIn (Ds.edges i) z₁, ∃ q,
      (∀ j, X.endPoint k p ∈ S.circle j → q ∈ S.circle j) ∧
      (π (Ds.side i true w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        Knot.stereoInv (lift q (SkeinStructure.Guts.BoxLeaf.floor (3 / 2))) := by
  obtain ⟨x, e⟩ := k
  set K := face i
  have hK : X.IsFace K := hPS.isFace i
  set s := slabLevel 1 with hsdef
  have hs : s = -(1 / 2) := by norm_num [hsdef, slabLevel]
  have hsI : s ∈ Ioo (-1 : ℝ) 1 := slabLevel_mem 1
  set σ := StripFigure.sign e
  have hσ : ∀ u : ℝ, 0 ≤ u → |σ * u| = u := fun u hu => by
    cases e <;> simp [σ, StripFigure.sign, abs_of_nonneg hu]
  have hp' : p ∈ Icc (-1 : ℝ) 1 := abs_le.1 hp.le
  have hp6 : |p| ≤ 6 / 5 := by rw [hp]; norm_num
  have hline : ∀ t : ℝ, |t| ≤ 7 / 2 → X.stripPlane x (p, t) ∈ X.stateCurves := fun t ht =>
    (X.stripPlane_mem_stateCurves_iff_of_mem x hp6 ht).2 hp
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => X.stripPlane x (p, σ * u)
  set U := Icc (3 / 2 : ℝ) (5 / 2)
  have hcol : ∀ u ∈ U, X.IsCollar K (γ u) (x, p, σ * u) := fun u hu =>
    ⟨enters_of_side hk, hp',
      by show |σ * u| ∈ Icc (3 / 2) BoxLeaf.reach
         rw [hσ u (by linarith [hu.1])]
         exact ⟨hu.1, hu.2.trans (by norm_num [BoxLeaf.reach])⟩, rfl⟩
  have hcurve : ∀ u ∈ U, γ u ∈ X.stateCurves := fun u hu =>
    hline _ (by rw [hσ u (by linarith [hu.1])]; linarith [hu.2])
  have hclos : ∀ u ∈ U, γ u ∈ closure K := fun u hu => by
    refine mem_closure_of_side hk hp' ?_
    rw [← mul_assoc, StripFigure.sign_mul_sign, one_mul]
    exact ⟨hu.1, hu.2.trans (by norm_num)⟩
  have hF : ∀ u ∈ U, X.levelMap K r s (γ u) ∈ S.canSurface (1 / 4) one_pos := fun u hu => by
    have hfr : γ u ∈ frontier K := by
      rw [hK.isOpen.frontier_eq]
      exact ⟨hclos u hu, fun h => hK.subset_compl h (Or.inl (hcurve u hu))⟩
    have hw : γ u ∉ X.window K := fun h => by
      obtain ⟨l, -, p', hp'', e'⟩ := mem_iUnion₂.1 h
      have hc := crossingWidth_mem
      have hp1 : |p'| < 1 :=
        abs_lt.2 ⟨by linarith [hp''.1, hc.2], by linarith [hp''.2, hc.2]⟩
      refine hp1.ne ((X.stripPlane_mem_stateCurves_iff_of_mem l.1 (hp1.le.trans (by norm_num))
        ?_).1 (e'.symm ▸ hcurve u hu))
      cases l.2 <;> norm_num [StripFigure.sign]
    have := hK.levelMap_straighten_of_notMem_window S hr hsI hfr hw
    rwa [straighten_of_isCollar (hcol u hu), straightPos_of_abs_eq_one hp] at this
  have hball : ∀ u ∈ U, γ u ∈ closedBall 0 (R + s) := fun u hu => by
    refine closedBall_subset_closedBall (by rw [hs]; linarith)
      (hR.2.1 (S.stateCurves_subset_planeTrace (hcurve u hu)))
  -- the level of the side
  set f : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun w => π (Ds.slab i (w, 1))
  have hfc : Continuous f := (continuous_subtype_val.comp hπ.2.2.1).comp
    ((Ds.isOpenEmbedding_slab i).continuous.comp (continuous_id.prodMk continuous_const))
  have hfi : Function.Injective f := fun a b h =>
    hPS.injOn_level i 1 (mem_univ a) (mem_univ b) h
  set A := Knot.stereoInv '' (X.levelMap K r s '' (γ '' U))
  have hA : IsPreconnected A := by
    refine ((IsPreconnected.image ?_ _ ?_)).image _ Knot.continuous_stereoInv.continuousOn
    · exact isPreconnected_Icc.image _
        ((X.continuous_stripPlane x).comp (by fun_prop)).continuousOn
    · exact ((hK.continuousOn_levelMap S r).comp (f := fun y => (s, y)) (by fun_prop)
        fun y hy => ⟨hsI, hy⟩).mono (by rintro _ ⟨u, hu, rfl⟩; exact hclos u hu)
  have hsub : A ⊆ range f := by
    rintro _ ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨_, ⟨⟨w, t⟩, (rfl : t = 1), rfl⟩, h⟩ := (hPS.image_level i 1).ge
      ⟨_, Or.inl ⟨γ u, ⟨hclos u hu, hball u hu⟩, rfl⟩, rfl⟩
    exact ⟨w, h⟩
  have hC : IsPreconnected (f ⁻¹' A) :=
    hA.preimage_of_isClosedMap hfi (hfc.isClosedMap) hsub
  have hedge : f ⁻¹' A ⊆ Ds.edges i := by
    rintro w ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, hw⟩
    exact (Ds.slab_mem_iff i (w, 1)).1 ⟨_, hF u hu, hw⟩
  have h52 : (5 / 2 : ℝ) ∈ U := ⟨by norm_num, le_rfl⟩
  obtain ⟨w, hw⟩ := hsub ⟨_, ⟨_, mem_image_of_mem γ h52, rfl⟩, rfl⟩
  refine ⟨w, hC.subset_connectedComponentIn ?_ hedge ⟨_, ⟨_, mem_image_of_mem γ h52, rfl⟩, hw.symm⟩,
    X.stripPlane x (p, slide s (σ * (5 / 2))), fun j hj => ?_, ?_⟩
  · exact ⟨_, ⟨_, mem_image_of_mem γ (show (3 / 2 : ℝ) ∈ U from ⟨le_rfl, by norm_num⟩), rfl⟩,
      hz₁.symm⟩
  · have h2 : |σ * (5 / 2)| ∈ Ioc 2 BoxLeaf.reach := by
      rw [hσ _ (by norm_num)]; norm_num [BoxLeaf.reach]
    obtain ⟨h1, h3, h4⟩ := slide_mem hsI h2
    have hle : |slide s (σ * (5 / 2))| ≤ 7 / 2 := by
      have hr' : BoxLeaf.reach ≤ 7 / 2 := by norm_num [BoxLeaf.reach]
      rcases le_or_gt 0 (σ * (5 / 2)) with h0 | h0
      · rw [h1 h0, abs_of_pos (by linarith [h4.1, hs])]
        exact h4.2.trans hr'
      · rw [h3 (not_le.2 h0), abs_neg, abs_of_pos (by linarith [h4.1, hs])]
        exact h4.2.trans hr'
    refine S.subset_circle_of_isPreconnected ((isPreconnected_Icc (a := -(7 / 2 : ℝ)) (b := 7 / 2)
      ).image (fun t => X.stripPlane x (p, t))
        ((X.continuous_stripPlane x).comp (by fun_prop)).continuousOn) ?_ ?_ hj
      (mem_image_of_mem _ (abs_le.1 hle))
    · rintro _ ⟨t, ht, rfl⟩
      exact hline t (abs_le.2 ht)
    · refine mem_image_of_mem (fun t => X.stripPlane x (p, t))
        (show σ * (3 / 2) ∈ Icc (-(7 / 2) : ℝ) (7 / 2) from abs_le.1 ?_)
      rw [hσ _ (by norm_num)]; norm_num
  · show f w = _
    rw [hw, X.levelMap_of_isCollar (hcol _ h52), levelPoint_of_lt (by
      rw [hσ _ (by norm_num)]; norm_num), show 2 + s = 3 / 2 by rw [hs]; norm_num]
    rfl

variable
  (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) E)
  (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
    (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖))
  (hfr : frontier (X.underBody r R 0) ⊆
    S.canSurface (1 / 4) one_pos ∪ X.plugs r ∪ ⋃ K, ⋃ (_ : X.IsFace K), X.levelSet K r R 0)

include hPS hE hround hπ hr hR hfr in
/-- **Two edges of sides `true` have one face just when their corners are on one circle and their
faces on one side of it.** -/
theorem IsPlaneSystem.edgeFace_eq_iff_of_corner
    (hF : D.IsAllAStateSurface L (S.canSurface (1 / 4) one_pos)) (hclear : Eᶜ ⊆ X.clearNhd)
    {i i' : Fin m} {a : Fin (Ds.sides i)} {a' : Fin (Ds.sides i')} {k k' : D.crossings × Bool}
    (hk : k ∈ X.sideSet (face i)) (hk' : k' ∈ X.sideSet (face i'))
    {z z' : closedBall (0 : ℂ) 1} (hza : z ∈ Ds.edgeArc i a) (hza' : z' ∈ Ds.edgeArc i' a')
    (hz : (π (Ds.slab i (z, 1)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Knot.stereoInv (X.levelMap (face i) r (slabLevel 1) (X.nearCorner k)))
    (hz' : (π (Ds.slab i' (z', 1)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Knot.stereoInv (X.levelMap (face i') r (slabLevel 1) (X.nearCorner k')))
    {j j' : Fin S.count} (hj : X.nearCorner k ∈ S.circle j) (hj' : X.nearCorner k' ∈ S.circle j') :
    Ds.edgeFace i true a = Ds.edgeFace i' true a' ↔
      j = j' ∧ (face i ⊆ S.openDisc j ↔ face i' ⊆ S.openDisc j) := by
  have h1 : ∀ e : Bool, |StripFigure.sign e| = 1 := fun e => by
    cases e <;> simp [StripFigure.sign]
  obtain ⟨w, hw, q, hq, hwq⟩ := hPS.exists_seam_point hπ hr hR hk (h1 k.2) hz
  obtain ⟨w', hw', q', hq', hwq'⟩ := hPS.exists_seam_point hπ hr hR hk' (h1 k'.2) hz'
  rw [← DiscSystem.connectedComponentIn_edgePoint] at hza hza'
  rw [← connectedComponentIn_eq hza] at hw
  rw [← connectedComponentIn_eq hza'] at hw'
  have hz₀ : SkeinStructure.Guts.BoxLeaf.floor (3 / 2) ∈
      Ioc (-2 : ℝ) (SkeinStructure.Guts.BoxLeaf.floor (3 / 2)) :=
    ⟨by simp only [SkeinStructure.Guts.BoxLeaf.floor, speed]; norm_num, le_rfl⟩
  exact hPS.edgeFace_eq_iff hE hround hπ hr hR hfr hF hclear hw hw' (hq j hj) (hq' j' hj') hz₀ hz₀
    hwq hwq'

end SkeinStructure.StateSurface.BoxSystem

end
