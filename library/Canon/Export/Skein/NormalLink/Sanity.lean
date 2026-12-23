/-
Tests of links in normal position.
-/
import Canon.Export.Skein.NormalLink
import Canon.Lemmas.Export.Skein.FoldedTriangle
import Canon.Lemmas.Export.Skein.HalfPlaneCrossedBands
import Canon.Lemmas.Export.Skein.HalfPlaneShortBand
import Canon.Lemmas.Export.Skein.LeastCrossings
import Canon.Lemmas.Export.Skein.NormalLinkUnique

/-!
# Tests for `Export.IsNormalLink`

* The numbers are those of the link: a link in normal position has exactly one family of them.
* The empty link is normal with no point on any edge, and with these numbers only.
* An edge with no point of the link over it has the number `0`, and a link without ends lying
  over no edge is not normal.
* In the half-plane with two punctures, one ideal triangle, the band between two sides is
  normal with one point on each of these sides, its ends, and none on the third; other numbers
  are refused, and no link with all its marks on one side and an end is normal.
* In the folded triangle, the punctured half-plane, the flat circle round the puncture is normal
  with one point on the folded edge, and the same circle standing upright is not.
* In the half-plane with two punctures, two flat bands between different sides whose ends
  interleave are not normal together with any numbers: their middle curves cross at a point
  which is not marked, whatever the parametrisation.
* In the triangle without marked points only the empty link is normal.
-/

noncomputable section

namespace Export.NormalLinkSanity

open Set Skein
open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {B : Set S}
  {F E : Type*} {Δ : Surface.IdealTriangulation S F E}

/-- A link in normal position determines its numbers of points on the edges. -/
theorem existsUnique_numbers [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] {L : MarkedLink (𝓡∂ 2) B}
    (h : ∃ n, IsNormalLink Δ L n) : ∃! n, IsNormalLink Δ L n :=
  existsUnique_of_exists_of_unique h fun _ _ => IsNormalLink.unique

/-- The empty link is in normal position with no point on any edge. -/
theorem isNormalLink_empty (L : MarkedLink (𝓡∂ 2) B) (hL : L.1 = ∅) :
    IsNormalLink Δ L 0 := by
  obtain ⟨p, q, c, a, hca, hLca⟩ := L.2
  obtain ⟨rfl, rfl⟩ := (HalfPlaneBand.bandSystemSet_eq_empty_iff c a).1 (hLca.symm.trans hL)
  refine ⟨0, 0, c, a, Fin.elim0, hca, hLca, fun i => i.elim0, fun j => j.elim0,
    fun j => j.elim0, ?_, ?_, fun i => i.elim0, ?_, ?_, fun e => ?_⟩
  · rintro (x | x) <;> exact x.elim0
  · rintro (x | x) <;> exact x.elim0
  · rintro f (x | x) <;> exact x.elim0
  · rintro (x | x) <;> exact x.elim0
  · rw [eq_comm, Pi.zero_apply, Nat.cast_zero, encard_eq_zero, eq_empty_iff_forall_notMem]
    rintro ⟨x | x, t⟩ <;> exact x.elim0

/-- An edge without a point of the link over it has the number `0`. -/
theorem count_eq_zero {L : MarkedLink (𝓡∂ 2) B} {n : E → ℕ} (h : IsNormalLink Δ L n) {e : E}
    (he : ∀ x ∈ L.1, x.1 ∉ Δ.edgeSet e) : n e = 0 := by
  obtain ⟨p, q, c, a, σ, -, hL, -, -, hσ, -, -, -, -, -, hn⟩ := h
  have h0 := hn e
  rw [encard_eq_zero.2, Nat.cast_eq_zero] at h0
  · exact h0
  rw [eq_empty_iff_forall_notMem]
  rintro ⟨x | j, t⟩ ⟨ht, -, hte⟩
  · exact he _ (hL ▸ Or.inl ⟨x, t, 0, by simp, rfl⟩) hte
  · refine he _ (hL ▸ HalfPlaneBand.arc_mem_bandSystemSet c a j ⟨ht, ?_⟩) hte
    obtain ⟨h1, h2, -⟩ := hσ j
    rw [abs_le] at h1 h2
    obtain ⟨t0, t1⟩ := (show t ∈ Icc (0 : ℝ) 1 from ht)
    constructor <;> nlinarith

/-- The numbers of the empty link are all `0`. -/
theorem eq_zero_of_isNormalLink_empty {L : MarkedLink (𝓡∂ 2) B} (hL : L.1 = ∅) {n : E → ℕ}
    (h : IsNormalLink Δ L n) : n = 0 :=
  funext fun _ => count_eq_zero h fun _ hx => absurd hx (hL ▸ notMem_empty _)

/-- A link without ends, none of whose points lies over an edge, is not normal: every closed
curve has to meet an edge. -/
theorem not_isNormalLink_of_notMem_edgeSet {L : MarkedLink (𝓡∂ 2) B} (hB : ∀ b, b ∉ B)
    (hne : L.1.Nonempty) (he : ∀ x ∈ L.1, ∀ e, x.1 ∉ Δ.edgeSet e) (n : E → ℕ) :
    ¬ IsNormalLink Δ L n := by
  rintro ⟨p, q, c, a, σ, hca, hL, -, -, hσ, -, -, hloop, -, -⟩
  obtain ⟨x, hx⟩ := hne
  rw [hL] at hx
  rcases hx with ⟨i, -, -, -, -⟩ | hx
  · obtain ⟨t, e, hte⟩ := hloop i
    exact he _ (hL ▸ Or.inl ⟨i, t, 0, by simp, rfl⟩) e hte
  · obtain ⟨j, -⟩ := mem_iUnion.1 hx
    exact hB _ (hσ j).2.2.1

section Triangle

open HalfPlaneTriangle

/-- The band between two sides is normal, with one point on each of them, its ends, and none
on the third side. -/
theorem isNormalLink_band :
    IsNormalLink triangulation HalfPlaneTriangle.link ![0, 1, 1] := by
  refine ⟨0, 1, Fin.elim0, fun _ => band, fun _ => (1 / 2, 1 / 2), isMarkedLinkParam_band,
    (HalfPlaneBand.bandSystemSet_single band).symm, fun i => i.elim0,
    fun _ p hp => injective_mfderivWithin_point hp,
    fun _ => ⟨by norm_num, by norm_num, Or.inl rfl, Or.inr rfl⟩, ?_, ?_, fun i => i.elim0, ?_, ?_,
    fun e => ?_⟩
  all_goals
    have hcurve : linkCurve (Fin.elim0 : Fin 0 → ℝ × ℝ → surface × ℝ) (fun _ : Fin 1 => band)
        (fun _ => (1 / 2, 1 / 2)) (.inr 0) = core := funext fun t => by
      show point (t, (1 - t) * (1 / 2) + t * (1 / 2)) = point (t, 1 / 2)
      rw [show (1 - t) * (1 / 2) + t * (1 / 2 : ℝ) = 1 / 2 by ring]
  · rintro (x | x) (y | y) s hs t ht hst
    · exact x.elim0
    · exact x.elim0
    · exact y.elim0
    obtain rfl : x = 0 := Subsingleton.elim _ _
    obtain rfl : y = 0 := Subsingleton.elim _ _
    rw [hcurve] at hst
    exact Or.inl ⟨rfl, Or.inl (core_injOn hs ht hst)⟩
  · rintro (x | x) t ht e he ⟨γ, hγ0, hγe, hγd, hγv⟩
    · exact x.elim0
    obtain rfl : x = 0 := Subsingleton.elim _ _
    rw [hcurve] at he hγ0 hγv
    exact core_velocity_ne (((core_mem_edgeSet_iff ht e).1 he).imp And.left And.left) hγ0
      (fun u => coord_zero_of_mem_edgeSet (hγe u)) hγd hγv
  · rintro f (x | x) u v η k l huv hsub - - hη hk hl
    · exact x.elim0
    obtain rfl : x = 0 := Subsingleton.elim _ _
    simp only [hcurve] at hη
    have hu : core u ∈ triangulation.edgeSet k := ⟨f, k, η 0, rfl, hk, by simpa using hη 0⟩
    have hv : core v ∈ triangulation.edgeSet l := ⟨f, l, η 1, rfl, hl, by simpa using hη 1⟩
    have hu' := hsub (left_mem_Icc.2 huv.le)
    have hv' := hsub (right_mem_Icc.2 huv.le)
    rcases (core_mem_edgeSet_iff hu' k).1 hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases (core_mem_edgeSet_iff hv' l).1 hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd huv (lt_irrefl 0)
    · decide
    · linarith
    · exact absurd huv (lt_irrefl 1)
  · rintro (x | x) H - hH0 hends e
    · exact x.elim0
    obtain rfl : x = 0 := Subsingleton.elim _ _
    simp only [hcurve] at hH0 ⊢
    obtain ⟨-, h0, h1⟩ := hends 1 (right_mem_Icc.2 zero_le_one) |>.imp_right fun h => h rfl
    exact encard_mem_le_of_ends (h0.trans (hH0 0 (left_mem_Icc.2 zero_le_one)))
      (h1.trans (hH0 1 (right_mem_Icc.2 zero_le_one))) fun t ht he =>
      ((core_mem_edgeSet_iff ht e).1 he).imp And.left And.left
  · have hset : {z : (Fin 0 ⊕ Fin 1) × ℝ | z.2 ∈ linkCurveDomain z.1 ∧
        (z.1.isLeft → z.2 < 1 ∧ 0 ≤ z.2) ∧
          linkCurve Fin.elim0 (fun _ : Fin 1 => band) (fun _ => (1 / 2, 1 / 2)) z.1 z.2 ∈
            triangulation.edgeSet e} =
        (fun t : ℝ => ((Sum.inr 0 : Fin 0 ⊕ Fin 1), t)) '' {t | t = 0 ∧ e = 2 ∨ t = 1 ∧ e = 1} := by
      ext ⟨x | x, t⟩
      · exact x.elim0
      obtain rfl : x = 0 := Subsingleton.elim _ _
      simp only [mem_ofPred_eq, mem_image, Prod.mk.injEq, true_and, exists_eq_right, hcurve]
      refine ⟨fun ⟨ht, _, h⟩ => (core_mem_edgeSet_iff ht e).1 h, fun h => ?_⟩
      have ht : t ∈ Icc (0 : ℝ) 1 := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
      exact ⟨ht, fun hl => absurd hl (by simp), (core_mem_edgeSet_iff ht e).2 h⟩
    rw [hset, Function.Injective.encard_image (fun s t h => congrArg Prod.snd h)]
    fin_cases e <;> simp

/-- The band has no number on the third side. -/
theorem not_isNormalLink_band_one :
    ¬ IsNormalLink triangulation HalfPlaneTriangle.link (fun _ => 1) := fun h => by
  refine one_ne_zero (count_eq_zero h (e := 0) ?_)
  rintro x ⟨p, hp, rfl⟩ hx
  have h0 := coord_zero_of_mem_edgeSet hx
  have hx1 : baryFun ((point p).1.val 0) (2 * (point p).1.val 1) (0 + 2) = 0 :=
    (mem_edgeSet_iff 0 _).1 hx
  change (point p).1.val 0 = 0 at h0
  rw [h0, point_coe hp, HalfPlaneBand.pt_val_one] at hx1
  rw [point_coe hp, HalfPlaneBand.pt_val_zero,
    max_eq_left (HalfPlaneBand.arcX_nonneg_of_mem one_pos hp)] at h0
  have hr : 1 / 2 < HalfPlaneBand.rho p.2 := by
    unfold HalfPlaneBand.rho; linarith [(HalfPlaneBand.bandRect_snd hp).1]
  have hy : |2 * HalfPlaneBand.arcY 1 p| = 2 * HalfPlaneBand.rho p.2 := by
    rcases (HalfPlaneBand.arcX_eq_zero_iff one_ne_zero (HalfPlaneBand.bandRect_fst hp)
      (HalfPlaneBand.bandRect_snd hp).1).1 h0 with e | e <;>
      simp [HalfPlaneBand.arcY, e, abs_mul, abs_of_pos (show 0 < HalfPlaneBand.rho p.2 by linarith)]
  have hsc : 1 < scale 0 (2 * HalfPlaneBand.arcY 1 p) := by
    rw [scale, hy, mul_zero, add_zero, Real.sqrt_sq_eq_abs]
    linarith [le_abs_self (1 - 2 * HalfPlaneBand.rho p.2),
      neg_le_abs (1 - 2 * HalfPlaneBand.rho p.2)]
  have : 1 - 1 / scale 0 (2 * HalfPlaneBand.arcY 1 p) = 0 := hx1
  rw [sub_eq_zero, eq_div_iff (by linarith)] at this
  linarith

/-- The ends count: the band is not normal with no point on the sides. -/
theorem not_isNormalLink_band_zero : ¬ IsNormalLink triangulation HalfPlaneTriangle.link 0 := by
  rintro ⟨p, q, c, a, σ, hpar, hL, -, -, hσ, -, -, -, -, -, hn⟩
  obtain ⟨j⟩ : Nonempty (Fin q) := ⟨⟨0, exists_arc hpar hL⟩⟩
  obtain ⟨-, -, hm, -⟩ := hσ j
  obtain ⟨e, he⟩ : ∃ e, (a j (0, (σ j).1)).1 ∈ triangulation.edgeSet e := by
    rcases marks_subset_edgeSet hm with ⟨-, h⟩ | ⟨-, h⟩ <;> exact ⟨_, h⟩
  have hempty := (hn e).symm
  simp only [Pi.zero_apply, Nat.cast_zero, encard_eq_zero] at hempty
  refine eq_empty_iff_forall_notMem.1 hempty (.inr j, 0) ⟨⟨le_rfl, zero_le_one⟩, by simp, ?_⟩
  simpa [linkCurve] using he

/-- No link with an end is normal when all the marks lie on one side of the triangle: the piece
between its ends returns to the side that it left. -/
theorem not_isNormalLink_of_marks_on_one_side {B : Set surface} {k : Fin 3}
    (hB : B ⊆ triangulation.edgeSet k) (L : MarkedLink (𝓡∂ 2) B)
    (hL : ∃ z ∈ L.1, z.1.1.val 0 = 0) (n : Fin 3 → ℕ) : ¬ IsNormalLink triangulation L n := by
  rintro ⟨p, q, c, a, σ, ⟨hsys, -, -, -⟩, hLca, -, -, hσ, -, -, -, hret, -, -⟩
  obtain ⟨z, hz, hz0⟩ := hL
  have hbd : ∀ x : surface, x.1.val 0 = 0 → ∀ r : ℝ,
      (x, r) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (surface × ℝ) := fun x hx r => by
    rw [ModelWithCorners.boundary_of_boundaryless_right]
    refine ⟨?_, mem_univ _⟩
    show x.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)
    rw [show x.1 = HalfPlaneBand.pt 0 (x.1.val 1) from EuclideanHalfSpace.ext _ _ (by
      rw [HalfPlaneBand.pt_val]; ext i; fin_cases i <;> simp [hx])]
    exact HalfPlaneBand.pt_mem_boundary_iff.2 le_rfl
  have hq : 0 < q := HalfPlaneBand.pos_of_mem_boundary hsys.1 (hLca ▸ hz) (hbd z.1 hz0 z.2)
  set j : Fin q := ⟨0, hq⟩
  obtain ⟨h1, h2, hb0, hb1⟩ := hσ j
  rw [abs_le] at h1 h2
  have hrect : ∀ t ∈ Icc (0 : ℝ) 1, (t, (1 - t) * (σ j).1 + t * (σ j).2) ∈ bandRect :=
    fun t ht => ⟨ht, by constructor <;> nlinarith [ht.1, ht.2]⟩
  let η : unitInterval → Surface.idealTriangle := fun τ =>
    homeomorph.symm (linkCurve c a σ (.inr j) τ)
  have hη : Continuous η := by
    refine homeomorph.symm.continuous.comp (continuous_fst.comp ?_)
    exact ((hsys.2.1 j).continuousOn.comp_continuous (by fun_prop) fun τ => hrect _ τ.2)
  have hface : ∀ τ : unitInterval,
      triangulation.faceMap () (η τ) = linkCurve c a σ (.inr j) (0 + τ * (1 - 0)) := fun τ => by
    rw [zero_add, sub_zero, mul_one]
    exact homeomorph.apply_symm_apply _
  have hend : ∀ τ : unitInterval, linkCurve c a σ (.inr j) τ ∈ B →
      (η τ : Fin 3 → ℝ) (k + 2) = 0 := fun τ hτ => by
    exact (mem_edgeSet_iff k _).1 (hB hτ)
  refine hret () (.inr j) 0 1 η k k one_pos subset_rfl hη (fun τ h0 h1 i => ?_) hface
    (hend 0 (by simpa [linkCurve] using hb0)) (hend 1 (by simpa [linkCurve] using hb1)) rfl
  obtain ⟨hnn, -, -⟩ := Surface.mem_idealTriangle_iff.1 (η τ).2
  refine lt_of_le_of_ne (hnn i) fun hzero => ?_
  have hedge : linkCurve c a σ (.inr j) τ ∈ triangulation.edgeSet (i - 2) :=
    ⟨(), i - 2, η τ, rfl, by rw [sub_add_cancel]; exact hzero.symm,
      homeomorph.apply_symm_apply _⟩
  rcases (hsys.2.2.2.2.1 j _ (hrect _ τ.2)).1 (hbd _ (coord_zero_of_mem_edgeSet hedge) _) with e | e
  · exact h0 (Subtype.ext e)
  · exact h1 (Subtype.ext e)

/-- The short band, with both ends on one side, is not normal with any numbers. -/
theorem not_isNormalLink_shortLink (n : Fin 3 → ℕ) : ¬ IsNormalLink triangulation shortLink n :=
  not_isNormalLink_of_marks_on_one_side shortMarks_subset shortLink exists_mem_shortLink_boundary n

/-- Two bands between different sides which cross are not normal with any numbers: in every
parametrisation their middle curves meet at a point which is not marked. -/
theorem not_isNormalLink_crossLink (n : Fin 3 → ℕ) : ¬ IsNormalLink triangulation crossLink n := by
  rintro ⟨p, q, c, a, σ, hpar, hL, -, -, hσ, hsimple, -⟩
  obtain ⟨k, k', hne, s, hs, t, ht, he, hm⟩ := exists_crossing hpar hL σ hσ
  rcases hsimple (.inr k) (.inr k') s hs t ht he with ⟨h, -⟩ | ⟨h, -⟩
  · exact hne (Sum.inr_injective h)
  · exact hm h

end Triangle

section Folded

open FoldedTriangle

/-- The flat circle round the puncture of the folded triangle is normal: it crosses the folded
edge once and does not meet the boundary edge. -/
theorem isNormalLink_circleLink :
    IsNormalLink FoldedTriangle.triangulation circleLink ![0, 1] := by
  have h0 : flatProfile 0 = 0 := by simp [flatProfile]
  refine ⟨1, 0, _, _, Fin.elim0,
    isMarkedLinkParam_loopBand abs_flatProfile_le contDiff_flatProfile, rfl,
    fun _ z _ => injective_mfderiv_loopPoint abs_flatProfile_le contDiff_flatProfile (deriv_flatProfile_ne _),
    fun j => j.elim0, fun j => j.elim0, ?_, ?_,
    fun _ => ⟨0, 1, (circle_mem_edgeSet_iff abs_flatProfile_le h0 0 1).2 ⟨rfl, 0, by simp⟩⟩, ?_, ?_,
    fun e => ?_⟩
  · rintro (x | x) (y | y) s - t - hst
    · exact Or.inl ⟨by rw [Subsingleton.elim x y], Or.inr ⟨rfl, (circle_eq_iff abs_flatProfile_le).1 hst⟩⟩
    all_goals first | exact x.elim0 | exact y.elim0
  · rintro (x | x) t - e he ⟨γ, hγ0, hγe, hγd, hγv⟩
    · exact circle_velocity_ne abs_flatProfile_le h0 contDiff_flatProfile he hγ0 hγe hγd hγv
    · exact x.elim0
  · rintro f (x | x) u v η k l huv - hη hpos hface hk hl
    · exact circle_piece abs_flatProfile_le h0 huv hη hpos hface hk hl
    · exact x.elim0
  · rintro (x | x) H hH hH0 hper e
    · refine le_of_eq_of_le ?_ ((encard_circle_le abs_flatProfile_le h0 hH
        (fun t => hH0 t (mem_univ t)) (fun u hu => (hper u hu).1 rfl) e).trans_eq ?_) <;>
        refine congrArg encard (ext fun t => ?_)
      · exact ⟨fun h => ⟨(h.2.1 rfl).1, (h.2.1 rfl).2, h.2.2⟩,
          fun h => ⟨mem_univ t, fun _ => ⟨h.1, h.2.1⟩, h.2.2⟩⟩
      · exact ⟨fun h => ⟨mem_univ t, fun _ => ⟨h.1, h.2.1⟩, h.2.2⟩,
          fun h => ⟨(h.2.1 rfl).1, (h.2.1 rfl).2, h.2.2⟩⟩
    · exact x.elim0
  · have hset : {z : (Fin 1 ⊕ Fin 0) × ℝ | z.2 ∈ linkCurveDomain z.1 ∧
        (z.1.isLeft → z.2 < 1 ∧ 0 ≤ z.2) ∧
          linkCurve (fun _ : Fin 1 => loopBand abs_flatProfile_le) Fin.elim0 Fin.elim0 z.1 z.2 ∈
            FoldedTriangle.triangulation.edgeSet e} =
        (fun t : ℝ => ((Sum.inl 0 : Fin 1 ⊕ Fin 0), t)) '' {t | t = 0 ∧ e = 1} := by
      ext ⟨x | x, t⟩
      swap
      · exact x.elim0
      obtain rfl : x = 0 := Subsingleton.elim _ _
      simp only [mem_ofPred_eq, mem_image, Prod.mk.injEq, true_and, exists_eq_right]
      refine ⟨fun ⟨_, ht, h⟩ => ?_, fun ⟨ht, he⟩ => ?_⟩
      · obtain ⟨he, k, hk⟩ := (circle_mem_edgeSet_iff abs_flatProfile_le h0 t e).1 h
        obtain ⟨ht1, ht0⟩ := ht rfl
        rw [hk] at ht1 ht0
        have h1 : k < 1 := by exact_mod_cast ht1
        have h2 : 0 ≤ k := by exact_mod_cast ht0
        obtain rfl : k = 0 := by omega
        exact ⟨by simpa using hk, he⟩
      · subst ht
        exact ⟨mem_univ _, fun _ => ⟨one_pos, le_rfl⟩,
          (circle_mem_edgeSet_iff abs_flatProfile_le h0 0 e).2 ⟨he, 0, by simp⟩⟩
    rw [hset, Function.Injective.encard_image (fun s t h => congrArg Prod.snd h)]
    fin_cases e <;> simp

/-- The upright circle round the puncture is not normal: none of its bands is flat. -/
theorem not_isNormalLink_foldedLink (n : Fin 2 → ℕ) :
    ¬ IsNormalLink FoldedTriangle.triangulation foldedLink n := by
  rintro ⟨p, q, c, a, σ, hca, hL, hflat, -⟩
  obtain ⟨i, z, hz, hz'⟩ := not_flat_of_deriv_eq_zero abs_foldProfile_le contDiff_foldProfile
    (by simp [deriv_foldProfile]) hca hL
  exact hz' (hflat i z hz)

/-- Neither a returning band nor an upright circle is normal. -/
theorem not_isNormalLink_shortLink_and_foldedLink :
    (∀ n : Fin 3 → ℕ, ¬ IsNormalLink HalfPlaneTriangle.triangulation
        HalfPlaneTriangle.shortLink n) ∧
      ∀ n : Fin 2 → ℕ, ¬ IsNormalLink FoldedTriangle.triangulation foldedLink n :=
  ⟨not_isNormalLink_shortLink, not_isNormalLink_foldedLink⟩

end Folded

section Unmarked

open HalfPlaneTriangle

/-- Without marked points only the empty link of the triangle is normal: its edges lie on the
boundary, which closed curves avoid. -/
theorem eq_empty_of_isNormalLink {L : MarkedLink (𝓡∂ 2) (∅ : Set surface)} {n : Fin 3 → ℕ}
    (h : IsNormalLink triangulation L n) : L.1 = ∅ := by
  obtain ⟨p, q, c, a, σ, ⟨hsys, -, -, -⟩, hL, -, -, hσ, -, -, hloop, -, -⟩ := h
  have hq : q = 0 := Nat.eq_zero_of_not_pos fun hq => (hσ ⟨0, hq⟩).2.2.1
  have hp : p = 0 := Nat.eq_zero_of_not_pos fun hp => by
    obtain ⟨t, e, hte⟩ := hloop ⟨0, hp⟩
    refine ((((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint (c ⟨0, hp⟩ (t, 0))).1
      (HalfPlaneBand.bandSet_subset_interior hsys.1 ⟨⟨0, hp⟩, t, 0, by simp, rfl⟩)) ?_
    have hmem : c ⟨0, hp⟩ (t, 0) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (surface × ℝ) := by
      rw [ModelWithCorners.boundary_of_boundaryless_right]
      refine ⟨?_, mem_univ _⟩
      set x : surface := (c ⟨0, hp⟩ (t, 0)).1
      have hx : x.1.val 0 = 0 := coord_zero_of_mem_edgeSet hte
      show x.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)
      rw [show x.1 = HalfPlaneBand.pt 0 (x.1.val 1) from EuclideanHalfSpace.ext _ _ (by
        rw [HalfPlaneBand.pt_val]; ext i; fin_cases i <;> simp [hx])]
      exact HalfPlaneBand.pt_mem_boundary_iff.2 le_rfl
    exact hmem
  rw [hL]
  exact (HalfPlaneBand.bandSystemSet_eq_empty_iff c a).2 ⟨hp, hq⟩

end Unmarked

end Export.NormalLinkSanity

end
