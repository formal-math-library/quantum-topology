/-
Boundary compressing discs from arcs that are homotopic into the boundary on one side.
-/
import Canon.Bridge.Proofs.Heegaard.AttachingDisc
import Canon.Bridge.Proofs.Manifold3.CutHNN
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Manifold3.CutAlongUnique
import Canon.Lemmas.SkeinStructure.StateSurface.CollarCut
import Canon.Manifold3.EssentialByDiscs

/-!
# Boundary compressing discs from homotopies

Let a surface of a compact 3-manifold with a collar be injective on fundamental groups.  An arc
across the surface, pushed to one side of it, and an arc of the boundary of the manifold that
starts and ends there and is elsewhere off the collar form a circle in the boundary of what the
open collar leaves.  If they are homotopic in the manifold, then the circle bounds an embedded disc
there by Dehn's lemma, and the collapse of the collar makes it an embedded disc of the manifold
that meets the surface in the first arc and the boundary in the rest of its boundary circle.

## Main results

* `Manifold3.exists_disc_of_homotopic_side`
-/

open Set Metric Function Topology
open scoped unitInterval

noncomputable section

namespace Manifold3

/-- The coordinate on the two halves of the unit circle that runs from `1` to `-1`. -/
private def halfCoord : C(Circle, I) where
  toFun z := ⟨(1 - (z : ℂ).re) / 2, by
    have := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z))
    constructor <;> linarith⟩
  continuous_toFun := by fun_prop

private theorem re_eq (z : Circle) : (z : ℂ).re = 1 - 2 * halfCoord z := by
  show (z : ℂ).re = 1 - 2 * ((1 - (z : ℂ).re) / 2)
  ring

private theorem im_mul_im (z : Circle) :
    (z : ℂ).im * (z : ℂ).im = 4 * (halfCoord z * (1 - halfCoord z)) := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply, re_eq] at this
  linarith

/-- The two halves of the circle meet at the ends. -/
private theorem im_eq_zero_iff {z : Circle} :
    (z : ℂ).im = 0 ↔ halfCoord z = 0 ∨ halfCoord z = 1 := by
  rw [← mul_self_eq_zero, im_mul_im, mul_eq_zero, or_iff_right four_ne_zero, mul_eq_zero,
    sub_eq_zero, Subtype.ext_iff, Subtype.ext_iff, eq_comm (a := (1 : ℝ))]
  rfl

/-- A point of the circle is given by its half and its coordinate. -/
private theorem eq_of_halfCoord_eq {z w : Circle} (h : halfCoord z = halfCoord w)
    (hi : 0 ≤ (z : ℂ).im ↔ 0 ≤ (w : ℂ).im) : z = w := by
  refine Subtype.ext (Complex.ext (by rw [re_eq, re_eq, h]) ?_)
  rcases mul_self_eq_mul_self_iff.1 ((im_mul_im z).trans (h ▸ (im_mul_im w).symm)) with e | e
  · exact e
  · rcases le_or_gt 0 (z : ℂ).im with h' | h'
    · linarith [hi.1 h']
    · linarith [not_le.1 (mt hi.2 h'.not_ge)]

/-- Every coordinate is taken on the upper half. -/
private theorem exists_halfCoord_eq (t : I) : ∃ z : Circle, 0 ≤ (z : ℂ).im ∧ halfCoord z = t := by
  have h : (0 : ℝ) ≤ 1 - (1 - 2 * t) ^ 2 := by nlinarith [t.2.1, t.2.2]
  refine ⟨⟨⟨1 - 2 * t, √(1 - (1 - 2 * t) ^ 2)⟩, ?_⟩, Real.sqrt_nonneg _, Subtype.ext ?_⟩
  · refine mem_sphere_zero_iff_norm.2 ?_
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply, Real.mul_self_sqrt h]
    ring
  · show (1 - (1 - 2 * (t : ℝ))) / 2 = t
    ring

/-- Two families of paths with common ends are the halves of a family of circles. -/
private theorem exists_glue {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A B : C(Y × I, X)) (h0 : ∀ y, A (y, 0) = B (y, 0)) (h1 : ∀ y, A (y, 1) = B (y, 1)) :
    ∃ γ : C(Y × Circle, X),
      (∀ y (z : Circle), 0 ≤ (z : ℂ).im → γ (y, z) = A (y, halfCoord z)) ∧
      ∀ y (z : Circle), (z : ℂ).im ≤ 0 → γ (y, z) = B (y, halfCoord z) := by
  have hAB : ∀ y (z : Circle), (z : ℂ).im = 0 → A (y, halfCoord z) = B (y, halfCoord z) :=
    fun y z hz => by rcases im_eq_zero_iff.1 hz with e | e <;> rw [e] <;> [exact h0 y; exact h1 y]
  refine ⟨⟨fun q => if 0 ≤ (q.2 : ℂ).im then A (q.1, halfCoord q.2) else B (q.1, halfCoord q.2),
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_const (by fun_prop)
      fun q hq => hAB _ _ hq.symm⟩, fun y z hz => if_pos hz, fun y z hz => ?_⟩
  rcases hz.lt_or_eq with h | h
  · exact if_neg h.not_ge
  · exact (if_pos h.ge).trans (hAB y z h)

variable {M : Type*} [TopologicalSpace M] {S : Set M} {c : S × ℝ → M}

/-- The lines of a collar keep to the boundary or to the interior. -/
theorem collar_mem_boundary_iff (hc : IsOpenEmbedding c) (hc0 : ∀ x, c (x, 0) = x) (x : S)
    (t : ℝ) : c (x, t) ∈ TopManifold.boundary 3 M ↔ (x : M) ∈ TopManifold.boundary 3 M := by
  let e : S × ℝ ≃ₜ S × ℝ := (Homeomorph.refl S).prodCongr (Homeomorph.addRight t)
  conv_rhs => rw [← hc0 x, TopManifold.mem_boundary_iff_of_isOpenEmbedding hc]
  rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding hc, show (x, t) = e (x, 0) by simp [e]]
  exact TopManifold.mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding _

/-- The collapse of a collar keeps the boundary and the interior. -/
private theorem collapseBand_mem_boundary_iff (hc : IsOpenEmbedding c) (hc0 : ∀ x, c (x, 0) = x)
    (y : M) : collapseBand c y ∈ TopManifold.boundary 3 M ↔ y ∈ TopManifold.boundary 3 M := by
  by_cases hy : y ∈ range c
  · obtain ⟨⟨x, t⟩, rfl⟩ := hy
    rw [collapseBand_apply hc, collar_mem_boundary_iff hc hc0, collar_mem_boundary_iff hc hc0]
  · rw [collapseBand_of_notMem hy]

/-- A circle off the band of a collar that is null-homotopic is so off the band, if the surface
is injective on fundamental groups. -/
private theorem nullhomotopic_compl_band [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (hSc : IsCompact S) (hc : IsOpenEmbedding c)
    (hc0 : ∀ x, c (x, 0) = x) (hinj : Canon.IsPi1Injective S)
    (γ : C(Circle, ↥(c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ))
    (h : ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥(c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ, M)).comp γ).Nullhomotopic) : γ.Nullhomotopic := by
  have := hM.t2Space
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc
  have hmid : c '' (univ ×ˢ {0}) = S := by
    ext x
    constructor
    · rintro ⟨⟨s, t⟩, ⟨-, rfl⟩, rfl⟩
      exact hc0 s ▸ s.2
    · exact fun hx => ⟨(⟨x, hx⟩, 0), ⟨mem_univ _, rfl⟩, hc0 ⟨x, hx⟩⟩
  have hcompl : Canon.IsPi1Injective (c '' (univ ×ˢ {0}))ᶜ := by
    rw [hmid]
    exact Canon.TwoSidedCut.isPi1Injective_compl
      { surface := S, collar := c, isCompact := hSc, isOpenEmbedding := hc, collar_zero := hc0 }
      hM.toOther hinj
  obtain ⟨G, -, hG1, hG⟩ := SkeinStructure.CollarCut.exists_slide hc
  let γ' : C(Circle, ↥(c '' (univ ×ˢ {0}))ᶜ) := ⟨fun z => ⟨γ z, fun hz => (γ z).2
    (image_mono (prod_mono le_rfl (by norm_num)) hz)⟩, by fun_prop⟩
  have hγ' : γ'.Nullhomotopic := by
    rw [← FundamentalGroup.circleLoop_homotopic_refl_iff] at h ⊢
    exact Path.Homotopic.Quotient.eq.1 (hcompl (γ' 1) (Path.Homotopic.Quotient.eq.2 h))
  let r : C(↥(c '' (univ ×ˢ {0}))ᶜ, ↥(c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ) :=
    ⟨fun x => ⟨G (1, x), hG1 x⟩, by fun_prop⟩
  have e : r.comp γ' = γ := ContinuousMap.ext fun z => Subtype.ext
    (show (G (1, γ' z) : M) = γ z from congrArg Subtype.val (hG 1 (γ' z) (γ z).2))
  exact e ▸ hγ'.comp_right r

/-- **Boundary compressing discs.**  Let an arc that meets the boundary in its ends only run across
a surface that is injective on fundamental groups, and let its copy on one side be homotopic to an
arc of the boundary off the collar.  Then it is one half of the boundary circle of an embedded disc
whose other half is in the boundary, and the disc meets surface and boundary nowhere else. -/
theorem exists_disc_of_homotopic_side [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (hS : TopManifold.IsTopologicalManifold 2 S)
    (hSc : IsCompact S) (hc : IsOpenEmbedding c) (hc0 : ∀ x, c (x, 0) = x)
    (hinj : Canon.IsPi1Injective S) {ε : ℝ} (hε : |ε| = 1) {a : C(I, S)} (ha : Injective a)
    (hab : ∀ t, (a t : M) ∈ TopManifold.boundary 3 M → t = 0 ∨ t = 1) {A b : C(I, M)}
    (hA : ∀ t, A t = c (a t, ε)) (hb : Injective b)
    (hbb : ∀ t, b t ∈ TopManifold.boundary 3 M)
    (hbc : ∀ t, b t ∈ c '' (univ ×ˢ Icc (-1 : ℝ) 1) → t = 0 ∨ t = 1)
    (h : A.HomotopicRel b {0, 1}) :
    ∃ e : closedBall (0 : ℂ) 1 → M, IsEmbedding e ∧ e ⁻¹' S = upperArc ∧
      e ⁻¹' TopManifold.boundary 3 M = lowerArc ∧ e '' upperArc = range fun t => (a t : M) := by
  have := hM.t2Space
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc
  obtain ⟨H⟩ := h
  have hends : ∀ t, t = 0 ∨ t = 1 → A t = b t := fun t ht =>
    (H.eq_fst 1 ht).symm.trans (H.apply_one t)
  set W : Set M := (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ with hW
  have hAW : ∀ t, A t ∈ W := fun t ht => by
    rw [hA, hc.injective.mem_set_image] at ht
    exact (abs_lt.2 ht.2).ne hε
  have hbW : ∀ t, b t ∈ W := fun t ht => by
    have h' := hends t (hbc t (image_mono (prod_mono le_rfl Ioo_subset_Icc_self) ht))
    exact hAW t (h' ▸ ht)
  -- the circle, and a homotopy to one that turns back
  obtain ⟨Γ, hΓu, hΓl⟩ := exists_glue (A.comp ContinuousMap.snd) H.toContinuousMap
    (fun s => (H.eq_fst s (by simp)).symm) fun s => (H.eq_fst s (by simp)).symm
  let γ : C(Circle, W) := ⟨fun z => ⟨Γ (1, z), by
    rcases le_total 0 (z : ℂ).im with hz | hz
    · rw [hΓu _ _ hz]
      exact hAW _
    · rw [hΓl _ _ hz]
      exact H.apply_one (halfCoord z) ▸ hbW _⟩, by fun_prop⟩
  have hγu : ∀ z : Circle, 0 ≤ (z : ℂ).im → (γ z : M) = A (halfCoord z) := fun z hz => hΓu 1 z hz
  have hγl : ∀ z : Circle, (z : ℂ).im ≤ 0 → (γ z : M) = b (halfCoord z) := fun z hz =>
    (hΓl 1 z hz).trans (H.apply_one _)
  have hnull : γ.Nullhomotopic := by
    refine nullhomotopic_compl_band hM hSc hc hc0 hinj γ ?_
    have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    obtain ⟨y, hy⟩ := ((id_nullhomotopic I).comp_right A).comp_left halfCoord
    refine ⟨y, .trans (.symm ⟨{
      toContinuousMap := Γ
      map_zero_left := fun z => ?_
      map_one_left := fun z => rfl }⟩) hy⟩
    rcases le_total 0 (z : ℂ).im with hz | hz
    · exact hΓu 0 z hz
    · exact (hΓl 0 z hz).trans (H.apply_zero _)
  have hcross : ∀ s t, A s = b t → t = 0 ∨ t = 1 := fun s t e =>
    hbc t ⟨(a s, ε), ⟨mem_univ _, abs_le.1 hε.le⟩, (hA s).symm.trans e⟩
  have hγe : IsEmbedding γ := (γ.continuous.isClosedEmbedding fun z w e => by
    replace e : (γ z : M) = γ w := congrArg Subtype.val e
    rcases le_or_gt 0 (z : ℂ).im with hz | hz <;> rcases le_or_gt 0 (w : ℂ).im with hw | hw
    · rw [hγu z hz, hγu w hw, hA, hA] at e
      exact eq_of_halfCoord_eq (ha (Prod.ext_iff.1 (hc.injective e)).1) (iff_of_true hz hw)
    · rw [hγu z hz, hγl w hw.le] at e
      exact absurd (im_eq_zero_iff.2 (hcross _ _ e)) hw.ne
    · rw [hγl z hz.le, hγu w hw] at e
      exact absurd (im_eq_zero_iff.2 (hcross _ _ e.symm)) hz.ne
    · rw [hγl z hz.le, hγl w hw.le] at e
      exact eq_of_halfCoord_eq (hb e) (iff_of_false hz.not_ge hw.not_ge)).isEmbedding
  -- the disc in what the band leaves
  have hWb := SkeinStructure.CollarCut.mem_boundary_compl_band_iff (n := 2) hM hS hc
  have hWm := SkeinStructure.CollarCut.isTopologicalManifold_compl_band (n := 2) hM hS hc
  have : CompactSpace W := isCompact_iff_compactSpace.1
    (hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).isClosed_compl.isCompact
  obtain ⟨E, hE, hEb, hEr⟩ := exists_rimDisc hWm hγe (fun z => (hWb _).2 (by
    rcases le_total 0 (z : ℂ).im with hz | hz
    · rw [hγu z hz, hA]
      exact Or.inr ⟨(_, ε), ⟨mem_univ _, eq_or_eq_neg_of_abs_eq hε⟩, rfl⟩
    · rw [hγl z hz]
      exact Or.inl (hbb _))) hnull
  have hrim : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ∃ u : Circle, (z : ℂ) = u ∧ E z = γ u :=
    fun z hz => ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl, hEr _ _ rfl⟩
  -- its image under the collapse
  have hup : ∀ z ∈ upperArc,
      ∃ u : Circle, (z : ℂ) = u ∧ collapseBand c (E z) = a (halfCoord u) := by
    rintro z ⟨hz, hi⟩
    obtain ⟨u, hu, hEu⟩ := hrim z hz
    refine ⟨u, hu, ?_⟩
    rw [hEu, hγu u (hu ▸ hi), hA, collapseBand_apply hc, collapseLine_of_abs_le_one hε.le, hc0]
  have hS' : ∀ z, collapseBand c (E z) ∈ S → z ∈ upperArc := fun z hz => by
    obtain ⟨⟨x, t⟩, ht, hxt⟩ := (collapseBand_mem_iff hc hc0).1 hz
    have ht1 : |t| = 1 := le_antisymm ht (not_lt.1 fun h => (E z).2
      ⟨(x, t), ⟨mem_univ _, abs_lt.1 h⟩, hxt⟩)
    have hz1 := (hEb z).1 ((hWb _).2
      (Or.inr ⟨(x, t), ⟨mem_univ _, eq_or_eq_neg_of_abs_eq ht1⟩, hxt⟩))
    obtain ⟨u, hu, hEu⟩ := hrim z hz1
    refine ⟨hz1, not_lt.1 fun hi => ?_⟩
    rw [hu] at hi
    rw [hEu, hγl u hi.le] at hxt
    exact hi.ne (im_eq_zero_iff.2 (hbc _ ⟨(x, t), ⟨mem_univ _, abs_le.1 ht⟩, hxt⟩))
  have hB := collapseBand_mem_boundary_iff hc hc0
  refine ⟨fun z => collapseBand c (E z), ?_, ?_, ?_, ?_⟩
  · have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    refine (((continuous_collapseBand hc).comp
      (continuous_subtype_val.comp hE.continuous)).isClosedEmbedding fun z w e => ?_).isEmbedding
    replace e : collapseBand c (E z) = collapseBand c (E w) := e
    by_cases hz : collapseBand c (E z) ∈ S
    · obtain ⟨u, hu, hzu⟩ := hup z (hS' z hz)
      obtain ⟨v, hv, hwv⟩ := hup w (hS' w (e ▸ hz))
      have huv : u = v := eq_of_halfCoord_eq (ha (Subtype.ext (hzu.symm.trans (e.trans hwv))))
        (iff_of_true (hu ▸ (hS' z hz).2) (hv ▸ (hS' w (e ▸ hz)).2))
      exact Subtype.ext (hu.trans (huv ▸ hv.symm))
    · exact hE.injective (Subtype.ext (collapseBand_inj hc hc0 hz e))
  · refine Subset.antisymm hS' fun z hz => ?_
    obtain ⟨u, -, h⟩ := hup z hz
    rw [mem_preimage, h]
    exact (a _).2
  · ext z
    rw [mem_preimage, hB]
    constructor
    · intro hz
      have hz1 := (hEb z).1 ((hWb _).2 (Or.inl hz))
      obtain ⟨u, hu, hEu⟩ := hrim z hz1
      refine ⟨hz1, not_lt.1 fun hi => ?_⟩
      rw [hu] at hi
      rw [hEu, hγu u hi.le, hA, collar_mem_boundary_iff hc hc0] at hz
      exact hi.ne' (im_eq_zero_iff.2 (hab _ hz))
    · rintro ⟨hz, hi⟩
      obtain ⟨u, hu, hEu⟩ := hrim z hz
      rw [hEu, hγl u (hu ▸ hi)]
      exact hbb _
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨u, -, h⟩ := hup z hz
      exact ⟨_, h.symm⟩
    · rintro _ ⟨t, rfl⟩
      obtain ⟨u, hu, rfl⟩ := exists_halfCoord_eq t
      have hz : (⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ : closedBall (0 : ℂ) 1) ∈
          upperArc := ⟨Circle.norm_coe u, hu⟩
      obtain ⟨v, hv, h⟩ := hup _ hz
      exact ⟨_, hz, h.trans (by rw [show u = v from Subtype.ext hv])⟩

end Manifold3
