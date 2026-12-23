/-
A smooth model of the diagram of a layout with positive squares.
-/
import Canon.Bridge.Proofs.Heegaard.Pointed
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.CrossingSign
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.PictureStrip
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripModelled
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripRegions
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripSigns

/-!
# A model of the diagram of a layout

The circles of a layout are smooth and transverse on a smooth surface which maps onto the surface
over the equator.  One of its two orientations gives the dart in the square at the crossing of
the under strand with the loop after the gap an odd quadrant, at every crossing at once.

## Main results

* `FloerAnalysis.BDC.StripLayout.exists_isModel`: the model.
* `FloerAnalysis.BDC.StripLayout.exists_positive_place`: the coordinates of a picture are
  positive.
-/

open Set Metric Topology Manifold Manifold3 BranchedCover BranchedCover.BridgeModel Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BDC

open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

attribute [local implicit_reducible] CurveFrame.toSquareMap

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

namespace StripLayout

open StripModel

variable {g : ℕ} {X : Type} (L : StripLayout g X) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {root : X}
  {s : Fin 2 → C(L.data.upperOff, Y)} {α β : Fin g → Circle → Y}

omit [T2Space Y] in
/-- Near the crossing of the under strand and the loop after the gap, on the sheet of this loop. -/
private theorem near_corner (hs : ∀ i y, π (s i y) = (y : sphere _ _))
    (hne : ∀ y, s 0 y ≠ s 1 y) (hc : L.IsStripCircles π root s α β) (x : X) {z : ℂ}
    (h1 : |z.re| < 1 / 100) (h2 : |z.im + 2 / 5| < 1 / 100) :
    |z.re| + |z.im| < 5 ∧ z ∉ upperSet (L.turn x) (L.num x) ∧
      (L.onSheet s (parity (L.num x)) x z ∈ (⋃ a, range (α a)) ↔ z.re = 0) ∧
      (L.onSheet s (parity (L.num x)) x z ∈ (⋃ a, range (β a)) ↔ z.im = -(2 / 5)) ∧
      (L.onSheet s (parity (L.num x)) x z ∈ L.squareSet π s x →
        z.re < 0 ∧ -(2 / 5) < z.im) := by
  obtain ⟨a1, a2⟩ := abs_lt.1 h1
  obtain ⟨b1, b2⟩ := abs_lt.1 h2
  have hi : |z.im| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hsum : |z.re| + |z.im| < 5 := by linarith
  have hstrip : z ∈ strip (L.turn x) (L.num x) := mem_strip_of_lt hsum
  have hu : z ∉ upperSet (L.turn x) (L.num x) := by
    rw [mem_upperSet_iff_stubs (by linarith) (by linarith)]
    rintro (⟨h, -⟩ | ⟨-, h | h⟩) <;> first | linarith | linarith [h.1, h.2]
  have hpar : parity (L.num x + 1) ≠ parity (L.num x) := by
    rw [parity_flip]
    generalize parity (L.num x) = i
    fin_cases i <;> decide
  refine ⟨hsum, hu, ?_, ?_, ?_⟩
  · rw [L.mem_alpha_onSheet_iff hs hc hstrip hu]
    constructor
    · rintro (⟨r, hr, -, hz⟩ | ⟨hz, -⟩)
      · cases r with
        | gap => exact absurd rfl hr
        | cross => exact (mem_lowerArc_cross.1 hz).1
        | hit j side => exact absurd hz (lowerArc_hit_far hsum)
        | leg k =>
          have h := mem_lowerArc_leg.1 hz
          fin_cases k <;> simp at h <;> linarith [h.1, h.2.1, h.2.2]
      · rcases (mem_gapRim.1 hz).2 with h | h | h | h <;> linarith
    · refine fun h => Or.inl ⟨.cross, by simp, fun e => ?_,
        mem_lowerArc_cross.2 ⟨h, by linarith, by linarith⟩⟩
      obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (L.lowerIdx.injective e)
      exact absurd (eq_of_heq h') (by simp)
  · rw [L.mem_beta_onSheet_iff hs hne hc hstrip hu]
    constructor
    · rintro ⟨r, hr, hz, he⟩
      cases r with
      | south => exact absurd rfl hr
      | west => exact absurd he.symm hpar
      | north => exact absurd he.symm hpar
      | mid j => exact absurd hz (upperRim_mid_far hsum)
      | east =>
        refine le_antisymm (not_lt.1 fun h => hz.2 ?_) (mem_upperDisc_east.1 hz.1).2.1
        exact mem_upperInside_east.2 ⟨⟨by linarith, by linarith⟩, h, by linarith⟩
    · intro h
      refine ⟨.east, by simp, ⟨mem_upperDisc_east.2 ?_, fun h' => ?_⟩, rfl⟩
      · exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · linarith [(mem_upperInside_east.1 h').2.1]
  · rintro (⟨w, hw, e⟩ | ⟨w, ⟨hw, hwu⟩, e⟩)
    · rw [L.proj_onSheet hs hstrip hu] at e
      obtain rfl : w = z := (L.place x).injective (equatorPoint_injective e)
      exact ⟨hw.1, hw.2.2.1⟩
    · have hws : w ∈ strip (L.turn x) (L.num x) := by
        obtain ⟨-, -, hn, -⟩ := hw
        exact upperDisc_subset_strip (.north : UpperRole (L.num x)) (preimage_mono
          openRectangle_subset_rectangle hn)
      have e' := congrArg π e
      rw [L.proj_onSheet hs hws hwu, L.proj_onSheet hs hstrip hu] at e'
      obtain rfl : w = z := (L.place x).injective (equatorPoint_injective e')
      exact absurd (L.onSheet_inj hne hstrip hu e) hpar

/-- **The model.**  The circles of a layout with positive coordinates are those of a diagram on a
smooth surface, oriented so that the dart in the square at the crossing of the under strand with
the loop after the gap has an odd quadrant. -/
theorem exists_isModel (hπ : IsDoubleBranchedCover π L.data.carrier)
    (hs : ∀ i y, π (s i y) = (y : sphere _ _)) (hne : ∀ y, s 0 y ≠ s 1 y)
    (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ i, s i ⟨π y, hy⟩ = y)
    (hc : L.IsStripCircles π root s α β)
    (hD : IsHeegaardDiagram g (π ⁻¹' range (ClosedBall.hemisphere (n := 3) (-1)))
      (π ⁻¹' range (ClosedBall.hemisphere (n := 3) 1)) α β)
    (hcross : ∀ y ∈ (⋃ a, range (α a)) ∩ ⋃ b, range (β b), ∃ cc, IsCrossingChart
      (π ⁻¹' range (ClosedBall.hemisphere (n := 3) (-1)) ∩
        π ⁻¹' range (ClosedBall.hemisphere (n := 3) 1))
      (⋃ a, range (α a)) (⋃ b, range (β b)) y cc)
    (hplace : ∀ x, ∃ a b v : ℂ, 0 < a.re * b.im - a.im * b.re ∧
      ∀ z, along (L.turn x) z ≤ 20 → L.place x z = v + z.re • a + z.im • b) :
    ∃ (H : PointedHeegaardDiagram) (ι : H.surface → Y), L.IsModel π s α β H ι ∧
      ∀ (F : (ownSystem H H.curves).CurveFrame H.orientation) (x : X)
        (d : (ownSystem H H.curves).Dart),
        ι d.1 = L.onSheet s (parity (L.num x)) x ⟨0, -(2 / 5)⟩ →
        ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse d) ⊆ L.squareSet π s x →
        F.toSquareMap.parity d = true := by
  -- the surface of the model
  obtain ⟨e⟩ := hD.isHeegaardSplitting.nonempty_homeomorph_inter
  obtain ⟨ψ⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard g
  let T : Type := ↥(frontier (Manifold3.handlebody g))
  have : CompactSpace T := isCompact_iff_compactSpace.1
    ((Manifold3.isCompact_handlebody g).of_isClosed_subset isClosed_frontier
      (Manifold3.isClosed_handlebody g).frontier_subset)
  have hT : Canon.IsSurfaceOfType g 0 T :=
    (Surface.isSurfaceOfType_standard g).of_homeomorph ψ.symm
  let ι : T → Y := fun p => (e.symm p : Y)
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  have hr : range ι = π ⁻¹' range (ClosedBall.hemisphere (n := 3) (-1)) ∩
      π ⁻¹' range (ClosedBall.hemisphere (n := 3) 1) := by
    rw [show ι = Subtype.val ∘ e.symm from rfl, range_comp, e.symm.surjective.range_eq,
      image_univ, Subtype.range_coe]
  have hr' : range ι = π ⁻¹' equator := by
    rw [hr, ← preimage_inter, equator, inter_comm]
  -- the circles and the base point on it
  have hpull : ∀ {γ : Circle → Y}, IsEmbedding γ → range γ ⊆ range ι →
      ∃ c : Circle → T, IsEmbedding c ∧ ι '' range c = range γ := by
    intro γ hγ hsub
    choose c hc' using fun u => hsub (mem_range_self u)
    have he : ι ∘ c = γ := funext hc'
    refine ⟨c, IsEmbedding.of_comp ?_ hι.continuous (he ▸ hγ), by rw [← range_comp, he]⟩
    rw [hι.continuous_iff, he]
    exact hγ.continuous
  choose A hAe hA using fun i => hpull (hD.lower_isEmbedding i) (hr ▸ hD.lower_subset i)
  choose B hBe hB using fun i => hpull (hD.upper_isEmbedding i) (hr ▸ hD.upper_subset i)
  have hUA : ι '' (⋃ i, range (A i)) = ⋃ i, range (α i) := by rw [image_iUnion, iUnion_congr hA]
  have hUB : ι '' (⋃ i, range (B i)) = ⋃ i, range (β i) := by rw [image_iUnion, iUnion_congr hB]
  have hdisj : ∀ {γ : Fin g → Circle → Y} {C : Fin g → Circle → T},
      (∀ i, ι '' range (C i) = range (γ i)) →
      Pairwise (fun i i' => Disjoint (range (γ i)) (range (γ i'))) →
      Pairwise fun i i' => Disjoint (range (C i)) (range (C i')) :=
    fun hC hγ i i' hii => (disjoint_image_iff hι.injective).1 (hC i ▸ hC i' ▸ hγ hii)
  have hpole : s 0 ⟨pole, L.pole_mem_upperOff⟩ ∈ range ι := by
    rw [hr', mem_preimage, hs]
    exact L.pole_mem_upperOff.1
  obtain ⟨w, hw⟩ := hpole
  have hwA : w ∉ ⋃ i, range (A i) := fun h => by
    obtain ⟨x, z, e', -⟩ := hc.alpha_over _ (hUA ▸ mem_image_of_mem ι h)
    rw [hw, hs] at e'
    exact equatorPoint_ne_pole _ e'.symm
  have hwB : w ∉ ⋃ i, range (B i) := fun h => by
    rcases hc.beta_over _ (hUB ▸ mem_image_of_mem ι h) with
      ⟨_, -, -, z, -, e'⟩ | ⟨x, _, z, -, -, e'⟩
    · rw [hw, hs] at e'
      exact equatorPoint_ne_pole z e'
    · rw [hw, hs] at e'
      exact equatorPoint_ne_pole _ e'.symm
  obtain ⟨_, _, oT, hsA, hsB, htr⟩ := Bridge.exists_smooth_curveSystem hT A B ![w] hAe hBe
    (hdisj hA hD.lower_disjoint) (hdisj hB hD.upper_disjoint) fun p hp => by
      obtain ⟨cc, hcc⟩ := hcross (ι p)
        ⟨hUA ▸ mem_image_of_mem ι hp.1, hUB ▸ mem_image_of_mem ι hp.2⟩
      rw [← hUA, ← hUB] at hcc
      exact Bridge.exists_chart_of_isCrossingChart hι hr hcc
  have hconn : ∀ {γ : Fin g → Circle → Y} {C : Fin g → Circle → T},
      (∀ i, ι '' range (C i) = range (γ i)) →
      IsConnected ((range ι) \ ⋃ i, range (γ i)) → IsPreconnected (⋃ i, range (C i))ᶜ := by
    intro γ C hC hγ
    refine hι.isInducing.isPreconnected_image.1 ?_
    rw [image_compl_eq_range_sdiff_image hι.injective, image_iUnion, iUnion_congr hC]
    exact hγ.isPreconnected
  have hconnA := hconn hA (hr ▸ hD.lower_connected)
  have hconnB := hconn hB (hr ▸ hD.upper_connected)
  obtain ⟨sg, hsg1, hsg⟩ := L.exists_sign_onSheet (Manifold.Orientation.ofOther oT) hπ hs hne hall
    root hplace hι hr'
  -- with the orientation which makes the sign negative
  suffices key : ∀ o : Canon.ManifoldOrientation (𝓡 2) T,
      CurveSystem.IsTransverse
        (⟨fun i => range (A i), fun i => range (B i), ![w]⟩ : CurveSystem T g 1) o →
      (∀ (i : Fin 2) (x : X) (k : E2 → T) (U : Set E2), IsOpen U →
        (∀ u ∈ U, |(planeMap u).re| + |(planeMap u).im| < 5 ∧
          planeMap u ∉ upperSet (L.turn x) (L.num x) ∧
          ι (k u) = L.onSheet s i x (planeMap u)) →
        ∀ y ∈ U, (Manifold.Orientation.ofOther o).HasLocalSign k y (-1)) →
      ∃ (H : PointedHeegaardDiagram) (ι : H.surface → Y), L.IsModel π s α β H ι ∧
        ∀ (F : (ownSystem H H.curves).CurveFrame H.orientation) (x : X)
          (d : (ownSystem H H.curves).Dart),
          ι d.1 = L.onSheet s (parity (L.num x)) x ⟨0, -(2 / 5)⟩ →
          ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse d) ⊆
            L.squareSet π s x → F.toSquareMap.parity d = true by
    rcases hsg1 with rfl | rfl
    · refine key (-oT) (isTransverse_neg htr) fun i x k U hU hk y hy => ?_
      rw [Manifold.Orientation.ofOther_neg]
      exact (hsg i x k U hU hk y hy).neg
    · exact key oT htr hsg
  intro o ho hneg
  have huniq : ∀ {U : Set T}, IsPreconnected U → w ∈ U → ∀ z ∈ U,
      ∃! i : Fin 1, ![w] i ∈ connectedComponentIn U z := fun {U} hU hwU z hz =>
    ⟨0, hU.subset_connectedComponentIn hz subset_rfl hwU, fun i _ => Subsingleton.elim i 0⟩
  let H : PointedHeegaardDiagram :=
    { surface := T
      orientation := o
      genus := g
      numBasepoints := 1
      isSurfaceOfGenus := hT
      numBasepoints_pos := one_pos
      curves := ⟨fun i => range (A i), fun i => range (B i), ![w]⟩
      alpha_circle := hsA
      beta_circle := hsB
      alpha_disjoint := hdisj hA hD.lower_disjoint
      beta_disjoint := hdisj hB hD.upper_disjoint
      isTransverse := ho
      base_mem_complement := fun i => by
        rw [Subsingleton.elim i 0]
        exact fun h => h.elim hwA hwB
      existsUnique_base_alpha := huniq hconnA hwA
      existsUnique_base_beta := huniq hconnB hwB }
  refine ⟨H, ι, ⟨hι, hr', rfl, rfl, fun i i' h => ?_, fun i i' h => ?_, fun l => ?_⟩,
    fun F x d hd hsub => ?_⟩
  · obtain rfl : i = i' := Fin.ext h
    exact hA _
  · obtain rfl : i = i' := Fin.ext h
    exact hB _
  · show ι (![w] l) = _
    rw [Subsingleton.elim l 0]
    exact hw
  classical
  let U : Set E2 := {u | |(planeMap u).re| < 1 / 100 ∧ |(planeMap u).im + 2 / 5| < 1 / 100}
  have hUo : IsOpen U :=
    (isOpen_lt ((continuous_abs.comp Complex.continuous_re).comp planeMap.continuous)
      continuous_const).inter (isOpen_lt (continuous_abs.comp
        ((Complex.continuous_im.comp planeMap.continuous).add continuous_const)) continuous_const)
  have hnear := fun u (hu : u ∈ U) => L.near_corner hs hne hc x hu.1 hu.2
  let k : E2 → T := fun u =>
    if h : L.onSheet s (parity (L.num x)) x (planeMap u) ∈ range ι then h.choose else w
  have hk : ∀ u ∈ U, ι (k u) = L.onSheet s (parity (L.num x)) x (planeMap u) := fun u hu => by
    have h : L.onSheet s (parity (L.num x)) x (planeMap u) ∈ range ι := by
      rw [hr', mem_preimage,
        L.proj_onSheet hs (mem_strip_of_lt (hnear u hu).1) (hnear u hu).2.1]
      exact equatorPoint_mem_equator _
    simp only [k, dif_pos h]
    exact h.choose_spec
  have hkc : ContinuousOn k U := by
    rw [hι.isInducing.continuousOn_iff]
    refine (L.continuousOn_onSheet_sdiff.comp planeMap.continuous.continuousOn fun u hu =>
      (?_ : planeMap u ∈ strip (L.turn x) (L.num x) \ upperSet (L.turn x) (L.num x))).congr hk
    exact ⟨mem_strip_of_lt (hnear u hu).1, (hnear u hu).2.1⟩
  have hki : InjOn k U := fun u hu v hv h => by
    have h' := congrArg π ((hk u hu).symm.trans ((congrArg ι h).trans (hk v hv)))
    rw [L.proj_onSheet hs (mem_strip_of_lt (hnear u hu).1) (hnear u hu).2.1,
      L.proj_onSheet hs (mem_strip_of_lt (hnear v hv).1) (hnear v hv).2.1] at h'
    exact planeMap.injective ((L.place x).injective (equatorPoint_injective h'))
  set y : E2 := planeMap.symm ⟨0, -(2 / 5)⟩
  have hPy : planeMap y = ⟨0, -(2 / 5)⟩ := planeMap.apply_symm_apply _
  have hy0 : y 0 = 0 := by rw [← planeMap_re, hPy]
  have hy1 : y 1 = -(2 / 5) := by rw [← planeMap_im, hPy]
  have hy : y ∈ U := by
    constructor <;> norm_num [hPy]
  refine parity_eq_true_of_hasLocalSign F hUo hkc hki hy ?_ (fun u hu => ?_) (fun u hu => ?_)
    (fun u hu h => ?_) (hneg _ x k U hUo
      (fun u hu => ⟨(hnear u hu).1, (hnear u hu).2.1, hk u hu⟩) y hy)
  · exact hι.injective (hd.trans (by rw [hk y hy, hPy]))
  · show k u ∈ (⋃ i, range (A i)) ↔ _
    rw [← hι.injective.mem_set_image, hUA, hk u hu, hy0, ← planeMap_re]
    exact (hnear u hu).2.2.1
  · show k u ∈ (⋃ i, range (B i)) ↔ _
    rw [← hι.injective.mem_set_image, hUB, hk u hu, hy1, ← planeMap_im]
    exact (hnear u hu).2.2.2.1
  · have := (hnear u hu).2.2.2.2 (hk u hu ▸ hsub (mem_image_of_mem ι h))
    rwa [hy0, hy1, ← planeMap_re, ← planeMap_im]

open Diagram Diagram.PD in
/-- The frame of a picture is positive. -/
theorem exists_positive_place {D : PD} {path : D.Dart → List (ℝ × ℝ)} (h : D.IsPicture path [])
    {e : ℤˣ} {p : ℂ ≃ₜ ℂ} (c : D.Crossing) {q : ℝ × ℝ} (hq₁ : 0 < q.1) (hq₂ : 0 < q.2)
    (hp : ∀ z, along e z ≤ 20 → p z = toPlane (D.frame path c (q.1 * z.re, q.2 * z.im))) :
    ∃ a b v : ℂ, 0 < a.re * b.im - a.im * b.re ∧
      ∀ z, along e z ≤ 20 → p z = v + z.re • a + z.im • b := by
  set A : ℝ × ℝ := (path (c, D.overIndex c + 2)).headI - D.centre path c with hA
  set B : ℝ × ℝ := (path (c, D.overIndex c + 3)).headI - D.centre path c with hB
  refine ⟨q.1 • toPlane A, q.2 • toPlane B, toPlane (D.centre path c), ?_, fun z hz => ?_⟩
  · have ht := h.corner_turn c
    have a1 := congrArg Prod.fst (h.corner_add c)
    have a2 := congrArg Prod.snd (h.corner_add c)
    simp only [Prod.fst_add, Prod.snd_add] at a1 a2
    have hcross : 0 < A.1 * B.2 - A.2 * B.1 := by
      simp only [hA, hB, PD.centre, PD.overIndex, segPoint, Prod.fst_sub, Prod.snd_sub]
      cases D.oddOver c
      all_goals
        simp only [Bool.false_eq_true, if_false, if_true, zero_add,
          show (1 : ZMod 4) + 2 = 3 by decide, show (1 : ZMod 4) + 3 = 0 by decide]
        rw [eq_sub_of_add_eq a1, eq_sub_of_add_eq a2] at ht ⊢
        ring_nf at ht ⊢
        linarith
    simp only [toPlane, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    simp
    have := mul_pos (mul_pos hq₁ hq₂) hcross
    nlinarith
  · rw [hp z hz]
    refine Complex.ext ?_ ?_ <;>
      simp [toPlane, PD.frame, A, B] <;> ring

end StripLayout

end FloerAnalysis.BDC

end
