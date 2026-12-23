/-
Curves and surfaces that are placed into the holes of a picture.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Collared
import Canon.Lemmas.BarNatan.ArcPicture.RegionCount
import Canon.Lemmas.BarNatan.DiskCob3.Flat
import Canon.Lemmas.BarNatan.DiskCob3.Rays
import Canon.Lemmas.Jordan.LocallyFlat

/-!
# Curves and surfaces in the holes of a picture

A collared picture of a planar arc diagram acts on smoothings and on cobordisms embedded in the
cylinder: smoothings are placed into its holes, and cobordisms into the cylinders over its holes.

## Main definitions

* `BarNatan.ArcPicture.actCurve`, `BarNatan.ArcPicture.actSurface`: the curve and the surface that a
  picture makes of curves and of surfaces in its holes.
* `BarNatan.ArcPicture.act`: the operation of a collared picture, a functor.

## Main results

* `BarNatan.ArcPicture.isCobordism_actSurface`: cobordisms in the holes make a cobordism.
* `BarNatan.ArcPicture.isotopic_actSurface`: isotopies in the holes make an isotopy.
-/

open Set Metric Topology CategoryTheory
open TopManifold (HasFlatChartAt)

noncomputable section

namespace BarNatan

open CylinderCobordism (solidCylinder)

namespace HoledDisc

variable {ι : Type} (H : HoledDisc ι) (i : ι)

/-- The similarity onto a hole as a homeomorphism of the plane. -/
def coordHomeomorph : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ _ (H.radius_mul_start_ne_zero i)).trans (Homeomorph.addLeft (H.centre i))

@[simp]
theorem coordHomeomorph_apply (w : ℂ) : H.coordHomeomorph i w = H.coord i w := rfl

end HoledDisc

namespace ArcPicture

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} (P : ArcPicture ι ks k)

/-- The curve made of the arcs of the picture `P` and of the curves `S i` placed into its holes. -/
def actCurve (S : ι → Set ℂ) : Set ℂ := ⋃₀ P.arcs ∪ ⋃ i, P.coord i '' S i

/-- The surface made of the curtains over the arcs of the picture `P` and of the surfaces `C i`
placed into the cylinders over its holes. -/
def actSurface (C : ι → Set (ℂ × ℝ)) : Set (ℂ × ℝ) :=
  (⋃₀ P.arcs) ×ˢ Icc (0 : ℝ) 1 ∪ ⋃ i, Prod.map (P.coord i) id '' C i

variable {P}

/-- The levels of the surface. -/
theorem mem_actSurface {C : ι → Set (ℂ × ℝ)} {z : ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (z, t) ∈ P.actSurface C ↔ z ∈ P.actCurve fun i => {w | (w, t) ∈ C i} := by
  refine or_congr (and_iff_left ht) ?_
  simp only [mem_iUnion]
  refine exists_congr fun i => ⟨?_, ?_⟩
  · rintro ⟨⟨w, s⟩, h, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    exact ⟨w, h, rfl⟩
  · rintro ⟨w, h, rfl⟩
    exact ⟨(w, t), h, rfl⟩

/-- The sets `S i` lie in the disc and meet the circle in the marked points. -/
structure Fits (ks : ι → ℕ) (S : ι → Set ℂ) : Prop where
  subset : ∀ i, S i ⊆ closedBall 0 1
  sphere : ∀ i w, ‖w‖ = 1 → (w ∈ S i ↔ w ∈ circlePoints (ks i))

variable {S : ι → Set ℂ} {i : ι} {w z : ℂ}

theorem coord_notMem_closedBall {j : ι} (hij : i ≠ j) (hw : ‖w‖ ≤ 1) :
    P.coord i w ∉ closedBall (P.centre j) (P.radius j) := fun h =>
  disjoint_left.1 (P.pairwise_disjoint hij) ((P.coord_mem_closedBall i).2 hw) h

theorem coord_mem_ball : P.coord i w ∈ ball (P.centre i) (P.radius i) ↔ ‖w‖ < 1 := by
  rw [mem_ball, P.dist_coord, mul_lt_iff_lt_one_right (P.radius_pos i)]

/-- Off the holes the curve consists of the arcs. -/
theorem mem_actCurve_of_notMem (hS : Fits ks S)
    (hz : ∀ i, z ∉ closedBall (P.centre i) (P.radius i)) : z ∈ P.actCurve S ↔ z ∈ ⋃₀ P.arcs := by
  refine or_iff_left fun h => ?_
  obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 h
  exact hz i ((P.coord_mem_closedBall i).2 (mem_closedBall_zero_iff.1 (hS.subset i hw)))

/-- In a hole the curve is the curve that is placed into it. -/
theorem coord_mem_actCurve (hP : P.IsCollared) (hS : Fits ks S) (hw : ‖w‖ ≤ 1) :
    P.coord i w ∈ P.actCurve S ↔ w ∈ S i := by
  refine ⟨?_, fun h => Or.inr (mem_iUnion.2 ⟨i, w, h, rfl⟩)⟩
  rintro (h | h)
  · have h1 : ‖w‖ = 1 := by
      refine hw.antisymm (not_lt.1 fun hlt => ?_)
      exact (P.sUnion_arcs_subset h).2 (mem_iUnion.2 ⟨i, coord_mem_ball.2 hlt⟩)
    obtain ⟨ε, hε, -, h'⟩ := hP.exists_collar
    have := (h' i w h1.ge (by linarith)).1 h
    rwa [h1, Complex.ofReal_one, div_one, ← hS.sphere i w h1] at this
  · obtain ⟨j, v, hv, e⟩ := mem_iUnion.1 h
    by_cases hij : i = j
    · subst hij
      rwa [← P.injective_coord i e]
    · refine (coord_notMem_closedBall (P := P) hij hw ?_).elim
      rw [← e, P.coord_mem_closedBall]
      exact mem_closedBall_zero_iff.1 (hS.subset j hv)

section Finite

variable [Finite ι]

theorem isClosed_iUnion_closedBall (P : ArcPicture ι ks k) (s : Set ι) :
    IsClosed (⋃ i ∈ s, closedBall (P.centre i) (P.radius i)) :=
  s.toFinite.isClosed_biUnion fun _ _ => isClosed_closedBall

/-- Near the outer circle the curve is radial. -/
theorem exists_outer (hP : P.IsCollared) : ∃ r < 1, ∀ S, Fits ks S → ∀ z : ℂ, r < ‖z‖ → ‖z‖ ≤ 1 →
    (z ∈ P.actCurve S ↔ z ∈ rays (circlePoints k)) := by
  obtain ⟨ε, hε, h, -⟩ := hP.exists_collar
  obtain ⟨r, hr, hr'⟩ := exists_lt_subset_ball (P.isClosed_iUnion_closedBall univ)
    (x := (0 : ℂ)) (r := 1) (iUnion₂_subset fun i _ => P.closedBall_subset i)
  refine ⟨max r (max (1 - ε) 0), max_lt hr (max_lt (by linarith) one_pos), fun S hS z hz hz' => ?_⟩
  rw [max_lt_iff, max_lt_iff] at hz
  rw [mem_actCurve_of_notMem hS fun i hi => ?_, h z hz.2.1.le hz', mem_rays_iff]
  · exact norm_pos_iff.1 hz.2.2
  · have := mem_ball_zero_iff.1 (hr' (mem_iUnion₂.2 ⟨i, trivial, hi⟩))
    linarith

/-- Near the boundary of a hole the curve is radial from the centre of the hole. -/
theorem exists_hole (hP : P.IsCollared) (i : ι) {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (hr : r < 1) :
    ∃ U : Set ℂ, IsOpen U ∧ u ∈ U ∧ ∀ S, Fits ks S → (∀ w : ℂ, r < ‖w‖ → ‖w‖ ≤ 1 →
      (w ∈ S i ↔ w ∈ rays (circlePoints (ks i)))) →
      ∀ w ∈ U, P.coord i w ∈ P.actCurve S ↔ w ∈ rays (circlePoints (ks i)) := by
  obtain ⟨ε, hε, -, h⟩ := hP.exists_collar
  refine ⟨{w | max r 0 < ‖w‖} ∩ {w | ‖w‖ < 1 + ε} ∩ P.coordHomeomorph i ⁻¹'
    (⋃ j ∈ ({i}ᶜ : Set ι), closedBall (P.centre j) (P.radius j))ᶜ,
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).inter
      ((P.isClosed_iUnion_closedBall _).isOpen_compl.preimage (P.coordHomeomorph i).continuous),
    ⟨⟨?_, ?_⟩, fun h => ?_⟩, fun S hS hSr w ⟨⟨hw, hw'⟩, hw''⟩ => ?_⟩
  · show max r 0 < ‖u‖
    rw [hu]
    exact max_lt hr one_pos
  · show ‖u‖ < 1 + ε
    linarith
  · obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 h
    exact coord_notMem_closedBall (P := P) (Ne.symm hj) hu.le hj'
  · have hw : max r 0 < ‖w‖ := hw
    have hw' : ‖w‖ < 1 + ε := hw'
    rw [max_lt_iff] at hw
    rcases le_or_gt ‖w‖ 1 with h1 | h1
    · rw [coord_mem_actCurve hP hS h1]
      exact hSr w hw.1 h1
    · rw [mem_actCurve_of_notMem hS fun j hj => ?_, h i w h1.le hw'.le,
        mem_rays_iff (norm_pos_iff.1 hw.2)]
      by_cases hij : j = i
      · subst hij
        exact h1.not_ge ((P.coord_mem_closedBall j).1 hj)
      · exact hw'' (mem_iUnion₂.2 ⟨j, hij, hj⟩)

omit [Finite ι] in
/-- Off the circles the arcs are locally flat. -/
theorem hasFlatChartAt_sUnion_arcs (hz : z ∈ ⋃₀ P.arcs) (hz' : z ∈ P.inner) :
    HasFlatChartAt 2 1 (⋃₀ P.arcs) z := by
  obtain ⟨A, hA, hzA⟩ := hz
  have hne : ∀ x, z ≠ P.mark x := fun x h =>
    (P.disjoint_inner_range _).notMem_of_mem_left hz' (h ▸ P.mark_mem x)
  have h : HasFlatChartAt 2 1 A z := by
    rcases P.closed_or_ends A hA with h | ⟨x, y, h, -⟩
    · exact h.1.hasFlatChartAt hzA
    · exact h.hasFlatChartAt hzA (hne x) (hne y)
  refine h.of_inter_eq (isClosed_sUnion (P := P) (S := P.arcs \ {A}) sdiff_subset).isOpen_compl
    (fun ⟨A', hA', hz'⟩ => hA'.2 ?_) ?_
  · by_contra hne'
    exact disjoint_left.1 (P.disjoint_arcs hA hA'.1 (Ne.symm hne')) hzA hz'
  · ext w
    refine and_congr_left fun hw => ⟨fun h => ⟨A, hA, h⟩, fun ⟨A', hA', hwA'⟩ => ?_⟩
    by_cases h : A' = A
    · exact h ▸ hwA'
    · exact (hw ⟨A', ⟨hA', h⟩, hwA'⟩).elim

/-- Near a point of the arcs the curve is one and the same locally flat set, for all curves placed
into the holes that are radial in a given ring. -/
theorem exists_model (hP : P.IsCollared) (hz : z ∈ ⋃₀ P.arcs) (hz' : ‖z‖ < 1) {r : ℝ} (hr : r < 1) :
    ∃ T U : Set ℂ, IsOpen U ∧ z ∈ U ∧ HasFlatChartAt 2 1 T z ∧ ∀ S, Fits ks S →
      (∀ i, ∀ w : ℂ, r < ‖w‖ → ‖w‖ ≤ 1 → (w ∈ S i ↔ w ∈ rays (circlePoints (ks i)))) →
      ∀ w ∈ U, w ∈ P.actCurve S ↔ w ∈ T := by
  by_cases h : z ∈ P.inner
  · refine ⟨_, _, P.isOpen_inner, h, hasFlatChartAt_sUnion_arcs hz h, fun S hS _ w hw => ?_⟩
    exact mem_actCurve_of_notMem hS fun i hi => hw.2 (mem_iUnion.2 ⟨i, hi⟩)
  · obtain ⟨i, hi⟩ : ∃ i, z ∈ closedBall (P.centre i) (P.radius i) := by
      by_contra h'
      exact h ⟨mem_ball_zero_iff.2 hz', fun h'' => h' (mem_iUnion.1 h'')⟩
    obtain ⟨u, rfl⟩ := (P.coordHomeomorph i).surjective z
    have hu : ‖u‖ = 1 := ((P.coord_mem_closedBall i).1 hi).antisymm (not_lt.1 fun hlt =>
      (P.sUnion_arcs_subset hz).2 (mem_iUnion.2 ⟨i, coord_mem_ball.2 hlt⟩))
    have hu' : u ∈ circlePoints (ks i) := by
      obtain ⟨ε, hε, -, h'⟩ := hP.exists_collar
      have := (h' i u hu.ge (by linarith)).1 hz
      rwa [hu, Complex.ofReal_one, div_one] at this
    have hu0 : u ≠ 0 := norm_pos_iff.1 (hu.symm ▸ one_pos)
    obtain ⟨U, hU, huU, h'⟩ := exists_hole hP i hu hr
    refine ⟨_, _, (P.coordHomeomorph i).isOpenMap U hU, mem_image_of_mem _ huU,
      (hasFlatChartAt_rays (finite_range _) (forall_mem_range.2 fun _ => Circle.norm_coe _)
        ((mem_rays_iff hu0).2 (by rwa [hu, Complex.ofReal_one, div_one])) hu0).image_homeomorph
        (P.coordHomeomorph i), ?_⟩
    rintro S hS hSr _ ⟨w, hw, rfl⟩
    rw [(P.coordHomeomorph i).injective.mem_set_image]
    exact h' S hS (hSr i) w hw

omit [Finite ι] in
/-- Off the open holes the points of the curve lie on the arcs. -/
theorem mem_sUnion_arcs_of_mem_actCurve (hP : P.IsCollared) (hS : Fits ks S)
    (hz : z ∈ P.actCurve S) (hz' : ∀ i, z ∉ ball (P.centre i) (P.radius i)) : z ∈ ⋃₀ P.arcs := by
  refine hz.elim id fun h => ?_
  obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 h
  have hw1 : ‖w‖ = 1 := (mem_closedBall_zero_iff.1 (hS.subset i hw)).antisymm
    (not_lt.1 fun hlt => hz' i (coord_mem_ball.2 hlt))
  obtain ⟨ε, hε, -, h'⟩ := hP.exists_collar
  refine (h' i w hw1.ge (by linarith)).2 ?_
  rwa [hw1, Complex.ofReal_one, div_one, ← hS.sphere i w hw1]

omit [Finite ι] in
theorem fits_of_radial {S : ι → Set ℂ} (hS : ∀ i, S i ⊆ closedBall 0 1) {r : ℝ} (hr : r < 1)
    (h : ∀ i, ∀ w : ℂ, r < ‖w‖ → ‖w‖ ≤ 1 → (w ∈ S i ↔ w ∈ rays (circlePoints (ks i)))) :
    Fits ks S where
  subset := hS
  sphere i w hw := by
    rw [h i w (by linarith) hw.le, mem_rays_iff (norm_pos_iff.1 (by linarith)), hw,
      Complex.ofReal_one, div_one]

/-- Finitely many curves are radial in a common ring. -/
theorem exists_radial (S : ∀ i, DiskCob3 (circlePoints (ks i))) : ∃ r < 1, ∀ i, ∀ w : ℂ, r < ‖w‖ →
    ‖w‖ ≤ 1 → (w ∈ (S i).curve ↔ w ∈ rays (circlePoints (ks i))) := by
  choose r hr h using fun i => DiskCob3.exists_radial (S i)
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_max r
    exact ⟨r i₀, hr i₀, fun i w hw => h i w ((hi₀ i).trans_lt hw)⟩

/-- The arcs of a collared picture and smoothings placed into its holes form a smoothing. -/
theorem isSmoothing_actCurve (hP : P.IsCollared) (S : ∀ i, DiskCob3 (circlePoints (ks i))) :
    DiskCob3.IsSmoothing (circlePoints k) (P.actCurve fun i => (S i).curve) := by
  obtain ⟨r, hr, h⟩ := exists_radial S
  obtain ⟨r', hr', h'⟩ := exists_outer hP
  have hS := fits_of_radial (fun i => (S i).subset_closedBall) hr h
  refine DiskCob3.isSmoothing_of_radial (finite_circlePoints k) (circlePoints_subset k)
    ((isClosed_sUnion Subset.rfl).union (isClosed_iUnion_of_finite fun i =>
      (P.coordHomeomorph i).isClosedMap _ (S i).isCompact.isClosed)) ?_ ⟨r', hr', h' _ hS⟩
    fun z hz hz' => ?_
  · rintro z (hz | hz)
    · exact (P.sUnion_arcs_subset hz).1
    · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hz
      exact ball_subset_closedBall (P.closedBall_subset i ((P.coord_mem_closedBall i).2
        (mem_closedBall_zero_iff.1 ((S i).subset_closedBall hw))))
  · by_cases hi : ∃ i, z ∈ ball (P.centre i) (P.radius i)
    · obtain ⟨i, hi⟩ := hi
      obtain ⟨w, rfl⟩ := (P.coordHomeomorph i).surjective z
      have hw := coord_mem_ball.1 hi
      refine (((S i).isFlat w ((coord_mem_actCurve hP hS hw.le).1 hz) hw).image_homeomorph
        (P.coordHomeomorph i)).of_inter_eq isOpen_ball hi ?_
      ext v
      refine and_congr_left fun hv => ?_
      obtain ⟨w, rfl⟩ := (P.coordHomeomorph i).surjective v
      rw [(P.coordHomeomorph i).injective.mem_set_image]
      exact (coord_mem_actCurve hP hS (coord_mem_ball.1 hv).le).symm
    · push Not at hi
      obtain ⟨T, U, hU, hzU, hT, h'⟩ := exists_model hP
        (mem_sUnion_arcs_of_mem_actCurve hP hS hz hi) hz' hr
      refine hT.of_inter_eq hU hzU ?_
      ext v
      exact and_congr_left fun hv => (h' _ hS h v hv).symm

/-- The smoothing made of the arcs of a collared picture and of smoothings placed into its holes. -/
def place (hP : P.IsCollared) (S : ∀ i, DiskCob3 (circlePoints (ks i))) :
    DiskCob3 (circlePoints k) :=
  ⟨P.actCurve fun i => (S i).curve, isSmoothing_actCurve hP S⟩

omit [Finite ι] in
theorem actSurface_subset {C : ι → Set (ℂ × ℝ)} (hC : ∀ i, C i ⊆ solidCylinder) :
    P.actSurface C ⊆ solidCylinder := by
  rintro p (hp | hp)
  · exact ⟨(P.sUnion_arcs_subset hp.1).1, hp.2⟩
  · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact ⟨ball_subset_closedBall (P.closedBall_subset i ((P.coord_mem_closedBall i).2
      (mem_closedBall_zero_iff.1 (hC i hq).1))), (hC i hq).2⟩

/-- A common positive bound for finitely many positive numbers. -/
theorem exists_pos_forall_le {ε : ι → ℝ} (hε : ∀ i, 0 < ε i) : ∃ δ > 0, ∀ i, δ ≤ ε i := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min ε
    exact ⟨ε i₀, hε i₀, hi₀⟩

/-- Surfaces placed into the cylinders over the holes of a collared picture form a cobordism
together with the curtains over the arcs. -/
theorem isCobordism_actSurface (hP : P.IsCollared) {S S' : ∀ i, DiskCob3 (circlePoints (ks i))}
    {C : ι → Set (ℂ × ℝ)} (hC : ∀ i, DiskCob3.IsCobordism (S i) (S' i) (C i)) :
    DiskCob3.IsCobordism (place hP S) (place hP S') (P.actSurface C) := by
  have hsub : ∀ (t : ℝ) (i : ι), {w | (w, t) ∈ C i} ⊆ closedBall 0 1 := fun t i _ hw =>
    ((hC i).subset_solidCylinder hw).1
  obtain ⟨r, hr, h⟩ : ∃ r < 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ w : ℂ, r < ‖w‖ → ‖w‖ ≤ 1 →
      ((w, t) ∈ C i ↔ w ∈ rays (circlePoints (ks i))) := by
    choose r hr h using fun i => (hC i).exists_radial
    obtain ⟨δ, hδ, hδr⟩ := exists_pos_forall_le fun i => sub_pos.2 (hr i)
    exact ⟨1 - δ, by linarith, fun t ht i w hw hw' => h i w t (by linarith [hδr i]) hw' ht.1 ht.2⟩
  have hfit : ∀ t ∈ Icc (0 : ℝ) 1, Fits ks fun i => {w | (w, t) ∈ C i} := fun t ht =>
    fits_of_radial (hsub t) hr (h t ht)
  refine .of_radial ?_ ?_ ?_ ?_ ?_ ?_
  · exact ((isClosed_sUnion Subset.rfl).prod isClosed_Icc).union (isClosed_iUnion_of_finite fun i =>
      ((P.coordHomeomorph i).prodCongr (Homeomorph.refl ℝ)).isClosedMap _
        (hC i).isCompact.isClosed)
  · exact actSurface_subset fun i => (hC i).subset_solidCylinder
  · choose ε hε h using fun i => (hC i).exists_top
    obtain ⟨δ, hδ, hδε⟩ := exists_pos_forall_le hε
    refine ⟨min δ 1, lt_min hδ one_pos, fun z t ht ht' => ?_⟩
    have h1 := min_le_left δ 1
    have h2 := min_le_right δ 1
    rw [mem_actSurface ⟨by linarith, ht'⟩]
    have : (fun i => {w | (w, t) ∈ C i}) = fun i => (S i).curve := funext fun i => by
      ext w
      exact h i w t (by linarith [hδε i]) ht'
    rw [this]
    rfl
  · choose ε hε h using fun i => (hC i).exists_bottom
    obtain ⟨δ, hδ, hδε⟩ := exists_pos_forall_le hε
    refine ⟨min δ 1, lt_min hδ one_pos, fun z t ht ht' => ?_⟩
    have h1 := min_le_left δ 1
    have h2 := min_le_right δ 1
    rw [mem_actSurface ⟨ht, by linarith⟩]
    have : (fun i => {w | (w, t) ∈ C i}) = fun i => (S' i).curve := funext fun i => by
      ext w
      exact h i w t ht (by linarith [hδε i])
    rw [this]
    rfl
  · obtain ⟨r', hr', h'⟩ := exists_outer hP
    refine ⟨r', hr', fun z t hz hz' ht ht' => ?_⟩
    rw [mem_actSurface ⟨ht, ht'⟩]
    exact h' _ (hfit t ⟨ht, ht'⟩) z hz hz'
  · rintro ⟨z, t⟩ hz hp
    obtain ⟨hz', ht⟩ := DiskCob3.mem_openCylinder.1 hp
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    rw [mem_actSurface ht'] at hz
    by_cases hi : ∃ i, z ∈ ball (P.centre i) (P.radius i)
    · obtain ⟨i, hi⟩ := hi
      obtain ⟨w, rfl⟩ := (P.coordHomeomorph i).surjective z
      have hw := coord_mem_ball.1 hi
      refine (((hC i).isFlat (w, t) ((coord_mem_actCurve hP (hfit t ht') hw.le).1 hz)
        (DiskCob3.mem_openCylinder.2 ⟨hw, ht⟩)).image_homeomorph
        ((P.coordHomeomorph i).prodCongr (Homeomorph.refl ℝ))).of_inter_eq
          (isOpen_ball.prod isOpen_Ioo) ⟨hi, ht⟩ ?_
      ext ⟨v, s⟩
      refine and_congr_left fun hv => ?_
      obtain ⟨w, rfl⟩ := (P.coordHomeomorph i).surjective v
      have hs := Ioo_subset_Icc_self hv.2
      rw [mem_actSurface hs]
      refine Iff.trans ?_ (coord_mem_actCurve hP (hfit s hs) (coord_mem_ball.1 hv.1).le).symm
      exact ((P.coordHomeomorph i).prodCongr (Homeomorph.refl ℝ)).injective.mem_set_image
        (a := (w, s))
    · push Not at hi
      obtain ⟨T, U, hU, hzU, hT, h'⟩ := exists_model hP
        (mem_sUnion_arcs_of_mem_actCurve hP (hfit t ht') hz hi) hz' hr
      refine (hT.preimage_fst t).of_inter_eq (hU.prod isOpen_Ioo) ⟨hzU, ht⟩ ?_
      ext ⟨v, s⟩
      refine and_congr_left fun hv => ?_
      have hs := Ioo_subset_Icc_self hv.2
      rw [mem_actSurface hs]
      exact (h' _ (hfit s hs) (h s hs) v hv.1).symm

/-! ### The part of the surface in one hole -/

/-- The homeomorphism that carries the cylinder over the hole `i` to the whole cylinder. -/
def holeCylinder (P : ArcPicture ι ks k) (i : ι) : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
  ((P.coordHomeomorph i).prodCongr (Homeomorph.refl ℝ)).symm

/-- The part of the surface off the cylinder over the hole `i`. -/
def actRest (P : ArcPicture ι ks k) (C : ι → Set (ℂ × ℝ)) (i : ι) : Set (ℂ × ℝ) :=
  (⋃₀ P.arcs) ×ˢ Icc (0 : ℝ) 1 ∪ ⋃ j ∈ ({i}ᶜ : Set ι), Prod.map (P.coord j) id '' C j

omit [Finite ι] in
theorem actSurface_eq_union (C : ι → Set (ℂ × ℝ)) (i : ι) :
    P.actSurface C = P.holeCylinder i ⁻¹' C i ∪ P.actRest C i := by
  have h1 : P.holeCylinder i ⁻¹' C i = Prod.map (P.coord i) id '' C i :=
    ((P.coordHomeomorph i).prodCongr (Homeomorph.refl ℝ)).image_eq_preimage_symm (C i) |>.symm
  ext p
  rw [h1, actSurface, actRest]
  constructor
  · rintro (hp | hp)
    · exact Or.inr (Or.inl hp)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      by_cases hji : j = i
      · subst hji
        exact Or.inl hj
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩))
  · rintro (hp | hp | hp)
    · exact Or.inr (mem_iUnion.2 ⟨i, hp⟩)
    · exact Or.inl hp
    · obtain ⟨j, -, hp⟩ := mem_iUnion₂.1 hp
      exact Or.inr (mem_iUnion.2 ⟨j, hp⟩)

omit [Finite ι] in
theorem actRest_congr {C D : ι → Set (ℂ × ℝ)} {i : ι} (h : ∀ j, j ≠ i → C j = D j) :
    P.actRest C i = P.actRest D i :=
  congrArg (_ ∪ ·) (iUnion₂_congr fun j hj => by rw [h j hj])

omit [Finite ι] in
theorem mem_ball_of_holeCylinder {i : ι} {p : ℂ × ℝ}
    (hp : P.holeCylinder i p ∈ DiskCob3.openCylinder) :
    p.1 ∈ ball (P.centre i) (P.radius i) ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨⟨w, t⟩, rfl⟩ := (P.holeCylinder i).symm.surjective p
  rw [(P.holeCylinder i).apply_symm_apply, DiskCob3.mem_openCylinder] at hp
  exact ⟨coord_mem_ball.2 hp.1, hp.2⟩

omit [Finite ι] in
theorem mem_openCylinder_of_holeCylinder {i : ι} (p : ℂ × ℝ)
    (hp : P.holeCylinder i p ∈ DiskCob3.openCylinder) : p ∈ DiskCob3.openCylinder :=
  DiskCob3.mem_openCylinder.2 ⟨mem_ball_zero_iff.1 (P.closedBall_subset i
    (ball_subset_closedBall (mem_ball_of_holeCylinder hp).1)), (mem_ball_of_holeCylinder hp).2⟩

omit [Finite ι] in
theorem holeCylinder_notMem {C : ι → Set (ℂ × ℝ)} (hC : ∀ i, C i ⊆ solidCylinder) {i : ι}
    (p : ℂ × ℝ) (hp : p ∈ P.actRest C i) : P.holeCylinder i p ∉ DiskCob3.openCylinder := by
  intro hp'
  have h1 := (mem_ball_of_holeCylinder hp').1
  rcases hp with hp | hp
  · exact (P.sUnion_arcs_subset hp.1).2 (mem_iUnion.2 ⟨i, h1⟩)
  · obtain ⟨j, hj, q, hq, rfl⟩ := mem_iUnion₂.1 hp
    exact coord_notMem_closedBall (P := P) hj (mem_closedBall_zero_iff.1 (hC j hq).1)
      (ball_subset_closedBall h1)

omit [Finite ι] in
/-- An isotopy in one hole is an isotopy of the whole surface. -/
theorem isotopic_of_eq {C D : ι → Set (ℂ × ℝ)} (hC : ∀ i, C i ⊆ solidCylinder) {i : ι}
    (h : DiskCob3.Isotopic (C i) (D i)) (hne : ∀ j, j ≠ i → C j = D j) :
    DiskCob3.Isotopic (P.actSurface C) (P.actSurface D) := by
  rw [actSurface_eq_union C i, actSurface_eq_union D i, ← actRest_congr hne]
  exact h.union mem_openCylinder_of_holeCylinder (holeCylinder_notMem hC)

/-- **Isotopies in the holes** give an isotopy of the surface. -/
theorem isotopic_actSurface {C D : ι → Set (ℂ × ℝ)} (hC : ∀ i, C i ⊆ solidCylinder)
    (hD : ∀ i, D i ⊆ solidCylinder) (h : ∀ i, DiskCob3.Isotopic (C i) (D i)) :
    DiskCob3.Isotopic (P.actSurface C) (P.actSurface D) := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, DiskCob3.Isotopic (P.actSurface C)
      (P.actSurface fun i => if i ∈ s then D i else C i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using DiskCob3.Isotopic.refl _
    | insert a s ha ih =>
      refine ih.trans (isotopic_of_eq (i := a) (fun i => ?_) (by simpa [ha] using h a)
        fun j hj => by simp [hj])
      split_ifs
      exacts [hD i, hC i]
  simpa using key Finset.univ

end Finite

open EmbeddedCob3 (curtain stack)

/-- Curtains placed into the holes form a curtain. -/
theorem actSurface_curtain (S : ι → Set ℂ) :
    P.actSurface (fun i => curtain (S i)) = curtain (P.actCurve S) := by
  ext ⟨z, t⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · have ht' : 0 ≤ t ∧ t ≤ 1 := ht
    rw [mem_actSurface ht, EmbeddedCob3.mem_curtain, and_iff_left ht']
    simp only [EmbeddedCob3.mem_curtain, and_iff_left ht', ofPred_mem_eq]
  · refine iff_of_false ?_ fun h => ht (EmbeddedCob3.mem_curtain.1 h).2
    rintro (h | h)
    · exact ht h.2
    · obtain ⟨i, ⟨w, s⟩, hq, e⟩ := mem_iUnion.1 h
      obtain ⟨-, rfl⟩ := Prod.ext_iff.1 e
      exact ht (EmbeddedCob3.mem_curtain.1 hq).2

/-- Stacks placed into the holes form a stack. -/
theorem actSurface_stack (C D : ι → Set (ℂ × ℝ)) :
    P.actSurface (fun i => stack (C i) (D i)) = stack (P.actSurface C) (P.actSurface D) := by
  ext ⟨z, t⟩
  have hI : t ∈ Icc (0 : ℝ) 1 ↔ 2 * t ∈ Icc (0 : ℝ) 1 ∨ 2 * t - 1 ∈ Icc (0 : ℝ) 1 := by
    simp only [mem_Icc]
    constructor
    · intro h
      rcases le_total t (1 / 2) with h' | h'
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    · rintro (h | h) <;> constructor <;> linarith
  have hmem : ∀ (E : ι → Set (ℂ × ℝ)) (z : ℂ) (t : ℝ), (z, t) ∈ P.actSurface E ↔
      z ∈ ⋃₀ P.arcs ∧ t ∈ Icc (0 : ℝ) 1 ∨ ∃ i w, (w, t) ∈ E i ∧ P.coord i w = z := by
    intro E z t
    refine or_congr Iff.rfl (mem_iUnion.trans (exists_congr fun i => ⟨?_, ?_⟩))
    · rintro ⟨⟨w, s⟩, h, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      exact ⟨w, h, rfl⟩
    · rintro ⟨w, h, rfl⟩
      exact ⟨(w, t), h, rfl⟩
  rw [EmbeddedCob3.mem_stack, hmem, hmem, hmem, hI]
  simp only [EmbeddedCob3.mem_stack, or_and_right, exists_or, and_or_left]
  exact or_or_or_comm

section Functor

variable [Finite ι] (hP : P.IsCollared)

/-- The morphism made of morphisms placed into the cylinders over the holes. -/
def placeMap {S S' : ∀ i, DiskCob3 (circlePoints (ks i))} (f : ∀ i, S i ⟶ S' i) :
    place hP S ⟶ place hP S' :=
  DiskCob3.homMk
    (P.actSurface fun i => (Quotient.out (s := DiskCob3.setoid (S i) (S' i)) (f i)).1)
    (isCobordism_actSurface hP fun i => (Quotient.out (s := DiskCob3.setoid (S i) (S' i)) (f i)).2)

theorem placeMap_homMk {S S' : ∀ i, DiskCob3 (circlePoints (ks i))} {C : ι → Set (ℂ × ℝ)}
    (hC : ∀ i, DiskCob3.IsCobordism (S i) (S' i) (C i)) :
    placeMap hP (fun i => DiskCob3.homMk (C i) (hC i)) =
      DiskCob3.homMk (P.actSurface C) (isCobordism_actSurface hP hC) :=
  DiskCob3.homMk_eq_homMk.2 (isotopic_actSurface
    (fun i => (Quotient.out (s := DiskCob3.setoid (S i) (S' i)) _).2.subset_solidCylinder)
    (fun i => (hC i).subset_solidCylinder)
    fun i => Quotient.mk_out (s := DiskCob3.setoid (S i) (S' i)) ⟨C i, hC i⟩)

theorem homMk_congr {B : Set ℂ} {S S' : DiskCob3 B} {C C' : Set (ℂ × ℝ)} (h : C = C')
    (hC : DiskCob3.IsCobordism S S' C) (hC' : DiskCob3.IsCobordism S S' C') :
    DiskCob3.homMk C hC = DiskCob3.homMk C' hC' := by
  subst h
  rfl

/-- **The operation of a collared picture on smoothings and cobordisms**: smoothings are placed into
its holes, and cobordisms into the cylinders over its holes. -/
def act : (∀ i, DiskCob3 (circlePoints (ks i))) ⥤ DiskCob3 (circlePoints k) where
  obj := place hP
  map f := placeMap hP f
  map_id S := (placeMap_homMk hP fun i => DiskCob3.isCobordism_curtain (S i)).trans
    (homMk_congr (actSurface_curtain _) _ _)
  map_comp {S S' S''} f g := by
    choose C hC hCf using fun i => DiskCob3.exists_eq_homMk (f i)
    choose D hD hDg using fun i => DiskCob3.exists_eq_homMk (g i)
    obtain rfl : f = fun i => DiskCob3.homMk (C i) (hC i) := funext hCf
    obtain rfl : g = fun i => DiskCob3.homMk (D i) (hD i) := funext hDg
    refine (placeMap_homMk hP fun i => (hC i).stack (hD i)).trans ?_
    rw [placeMap_homMk, placeMap_homMk, DiskCob3.homMk_comp_homMk]
    exact homMk_congr (actSurface_stack C D) _ _

end Functor

end ArcPicture

end BarNatan
