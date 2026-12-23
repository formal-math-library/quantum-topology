/-
Diagrams made straight at given heights, in the plane of the centres.
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Straighten
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Section
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.FrontMotion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LevelMove

/-!
# Cuts at given heights

Let a diagram cross finitely many heights off its coupons transversally, at distinct places
across, with framings there on the side of the viewer.  A shear of the depth and a slide across,
both by functions of the place in front and supported near the heights, put the crossings into
the plane of the centres and make them vertical; a blend then turns the framings there to the
viewer.  The value stays, and the heights become cuts with centred sections.  Nothing is asked
away from the heights, so the diagram need not be a front picture.

## Main definitions

* `FieldTheoryResults.Orbifold.cutMove`: the shear and slide.
* `FieldTheoryResults.Orbifold.viewerBlend`: the blend of a framing to the viewer.

## Main results

* `FieldTheoryResults.Orbifold.exists_cutSlide`: the functions of the shear and the slide.
* `FieldTheoryResults.Orbifold.exists_blendedFramings`: the turned framings, with the same value.
* `FieldTheoryResults.Orbifold.exists_cutLevels`: the cuts.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT.FRS
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- **The move at the cuts**: the depth is sheared and the place across slides, by the proportion
`l` of functions of the place in front; the height stays. -/
def cutMove (β ξ : ℝ × ℝ → ℝ) (l : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + l * β p.2, p.2.1 + l * ξ p.2, p.2.2)

/-- A move at the cuts by nothing is none. -/
theorem cutMove_zero (β ξ : ℝ × ℝ → ℝ) : cutMove β ξ 0 = id :=
  funext fun p => by simp [cutMove]

/-- The derivative of a move at the cuts. -/
theorem fderiv_cutMove {β ξ : ℝ × ℝ → ℝ} (hβ : Differentiable ℝ β) (hξ : Differentiable ℝ ξ)
    (l : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (cutMove β ξ l) p v =
      (v.1 + l * fderiv ℝ β p.2 v.2, v.2.1 + l * fderiv ℝ ξ p.2 v.2, v.2.2) := by
  have h : HasFDerivAt (cutMove β ξ l) _ p :=
    (hasFDerivAt_fst.add (((hβ p.2).hasFDerivAt.comp p hasFDerivAt_snd).const_mul l)).prodMk
      ((hasFDerivAt_snd.fst.add (((hξ p.2).hasFDerivAt.comp p hasFDerivAt_snd).const_mul l)).prodMk
        hasFDerivAt_snd.snd)
  rw [h.fderiv]
  rfl

/-- The determinant of a move at the cuts is the slope of its slide across. -/
theorem det3_fderiv_cutMove {β ξ : ℝ × ℝ → ℝ} (hβ : Differentiable ℝ β)
    (hξ : Differentiable ℝ ξ) (l : ℝ) (p : ℝ × ℝ × ℝ) :
    det3 (fderiv ℝ (cutMove β ξ l) p (1, 0, 0)) (fderiv ℝ (cutMove β ξ l) p (0, 1, 0))
      (fderiv ℝ (cutMove β ξ l) p (0, 0, 1)) = 1 + l * fderiv ℝ ξ p.2 (1, 0) := by
  rw [fderiv_cutMove hβ hξ, fderiv_cutMove hβ hξ, fderiv_cutMove hβ hξ]
  have h0 : ∀ L : ℝ × ℝ →L[ℝ] ℝ, L ((1 : ℝ), (0 : ℝ), (0 : ℝ)).2 = 0 := fun L => map_zero L
  simp only [det3, h0]
  ring

/-- **Moves at the cuts keep framings on the side of the viewer.** -/
theorem keepsViewer_cutMove {β ξ : ℝ × ℝ → ℝ} (hβ : Differentiable ℝ β) (hξ : Differentiable ℝ ξ)
    {p : ℝ × ℝ × ℝ} (hs : 0 < 1 + fderiv ℝ ξ p.2 (1, 0)) :
    KeepsViewer (fderiv ℝ (cutMove β ξ 1) p) := by
  have hψ : HasFDerivAt (fun q : ℝ × ℝ => (q.1 + ξ q, q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ + fderiv ℝ ξ p.2).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p.2 :=
    (hasFDerivAt_fst.add (hξ _).hasFDerivAt).prodMk hasFDerivAt_snd
  rw [show cutMove β ξ 1 = fun x => (1 * x.1 + β x.2, (x.2.1 + ξ x.2, x.2.2)) from
    funext fun x => by simp [cutMove]]
  refine keepsViewer_frontMap zero_lt_one (hβ _) hψ.differentiableAt ?_
  rw [hψ.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun ⟨a, b⟩ h => ?_
  simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Prod.mk_eq_zero] at h
  obtain ⟨h, rfl⟩ := h
  rw [show ((a, 0) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) by simp, map_smul, smul_eq_mul] at h
  exact Prod.ext ((mul_eq_zero.1 (show a * (1 + fderiv ℝ ξ p.2 (1, 0)) = 0 by
    linear_combination h)).resolve_right hs.ne') rfl

/-- A function along a curve is a function of its height near a point where the height moves. -/
theorem exists_ofHeight {φ f : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f) {s : ℝ}
    (hd : deriv φ s ≠ 0) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ᶠ y in 𝓝 s, g (φ y) = f y := by
  obtain ⟨J, a, B, hJ, hsJ, ha, -, -, -, hev⟩ := exists_affine_straightening
    (γ := fun y => (f y, (0 : ℝ))) (N := fun _ => ((1 : ℝ), (0 : ℝ))) isOpen_univ (mem_univ s)
    hφ hd (hf.prodMk contDiff_const).contDiffOn contDiffOn_const (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hJ _ hsJ
  have hsub : Metric.closedBall (φ s) (δ / 2) ⊆ J :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball
  obtain ⟨χ, hχ, -, hχ1, hχ0⟩ := exists_contDiff_one_nhds_of_subset_interior
    (s := {φ s}) (t := Metric.closedBall (φ s) (δ / 2)) isClosed_singleton
    (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2
      (Metric.closedBall_mem_nhds _ (half_pos hδ))))
  refine ⟨fun x => χ x * (f s - (a x).1), contDiff_iff_contDiffAt.2 fun x => ?_, ?_⟩
  · by_cases hx : x ∈ J
    · exact hχ.contDiffAt.mul (contDiffAt_const.sub (ha.contDiffAt (hJ.mem_nhds hx)).fst)
    · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds fun h => hx (hsub h)]
        with y hy
      simp [hχ0 y hy]
  · have hone : ∀ᶠ x in 𝓝 (φ s), χ x = 1 := hχ1.filter_mono (nhds_le_nhdsSet (mem_singleton _))
    filter_upwards [hev, hφ.continuous.continuousAt.eventually hone] with y hy hy1
    obtain ⟨h1, h2⟩ := hy
    have h3 : B (φ y) (f y - f s, 0) = 0 := by
      rw [show ((f y - f s, 0) : ℝ × ℝ) = (f y - f s) • ((1 : ℝ), (0 : ℝ)) by simp, map_smul,
        add_eq_left.1 h2, smul_zero]
    have h4 := congrArg Prod.fst h1
    simp only [Prod.mk_sub_mk, sub_zero, h3, add_zero, Prod.fst_add] at h4
    rw [hy1, one_mul]
    linarith

/-- **The functions at the crossings**: near each of finitely many points of curves, at which
these are not horizontal, a shear of the depth and a slide across, supported in a given set of
places in front, put the curve vertically into the middle plane without leaving the cube. -/
theorem exists_cutSlide {ι : Type*} [Finite ι] (c : ι → ℝ → ℝ × ℝ × ℝ) (s : ι → ℝ)
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hs : ∀ i, deriv (fun v => (c i v).2.2) (s i) ≠ 0)
    (hinj : Function.Injective fun i => (c i (s i)).2) {S : Set (ℝ × ℝ × ℝ)} (hS : IsCompact S)
    (hone : ∀ i, ∀ x ∈ S, x.2 = (c i (s i)).2 → x = c i (s i)) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hmem : ∀ i, (c i (s i)).2 ∈ U) :
    ∃ β ξ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ β ∧ ContDiff ℝ ∞ ξ ∧ tsupport β ⊆ U ∧ tsupport ξ ⊆ U ∧
      (∀ p, 0 < 1 + fderiv ℝ ξ p (1, 0)) ∧
      (∀ i, ∀ᶠ v in 𝓝 (s i), (cutMove β ξ 1 (c i v)).1 = 1 / 2 ∧
        (cutMove β ξ 1 (c i v)).2.1 = (c i (s i)).2.1) ∧
      ∀ x ∈ S, x.1 ∈ Ioo (0 : ℝ) 1 → ∀ l ∈ Icc (0 : ℝ) 1, x.1 + l * β x.2 ∈ Ioo (0 : ℝ) 1 := by
  classical
  cases nonempty_fintype ι
  obtain ⟨ξ, hξ, hξU, hslope, hξev⟩ := exists_slide (fun i v => (c i v).2) s
    (fun i => (hc i).snd) hs hinj hU hmem
  choose g hg hgev using fun i => exists_ofHeight (hc i).snd.snd (hc i).fst (hs i)
  set p : ι → ℝ × ℝ := fun i => (c i (s i)).2
  set far : ι → Set (ℝ × ℝ) := fun i =>
    Prod.snd '' (S ∩ {x | 1 / 2 ≤ |x.1 - g i x.2.2|})
  have hfar : ∀ i, IsClosed (far i) := fun i => by
    have h : IsClosed {x : ℝ × ℝ × ℝ | 1 / 2 ≤ |x.1 - g i x.2.2|} :=
      isClosed_le continuous_const (continuous_fst.sub ((hg i).continuous.comp
        continuous_snd.snd)).abs
    exact ((hS.inter_right h).image continuous_snd).isClosed
  have hp : ∀ i, p i ∈ U \ far i := fun i => by
    refine ⟨hmem i, ?_⟩
    rintro ⟨x, ⟨hxS, hx⟩, e⟩
    have hx' := hone i x hxS e
    subst hx'
    rw [mem_ofPred_eq, (hgev i).self_of_nhds, sub_self, abs_zero] at hx
    norm_num at hx
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > (0 : ℝ), ∀ i, Metric.closedBall (p i) δ ⊆ U \ far i ∧
      ∀ j, j ≠ i → δ + δ < dist (p i) (p j) := by
    refine (((eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ)).and
      ((eventually_all.2 fun i => Eventually.and ?_ ?_).filter_mono
        nhdsWithin_le_nhds)).exists).imp fun δ h => ⟨h.1, h.2⟩
    · obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 (hU.sdiff (hfar i)) _ (hp i)
      filter_upwards [gt_mem_nhds hρ] with δ hδ
      exact (Metric.closedBall_subset_ball hδ).trans hsub
    · refine eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hij => ?_
      exact (continuous_id.add continuous_id).continuousAt.eventually
        (gt_mem_nhds (show (0 : ℝ) + 0 < dist (p i) (p j) by
          simpa using dist_pos.2 fun e => hij (hinj e).symm))
  choose χ hχ hχ01 hχ1 hχ0 using fun i => exists_contDiff_one_nhds_of_subset_interior
    (s := {p i}) (t := Metric.closedBall (p i) δ) isClosed_singleton
    (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds _ hδ)))
  have honly : ∀ i z, z ∈ Metric.closedBall (p i) δ → ∀ j, j ≠ i → χ j z = 0 :=
    fun i z hz j hj => hχ0 j z fun hzj => absurd ((dist_triangle_left (p i) (p j) z).trans
      (add_le_add (Metric.mem_closedBall.1 hz) (Metric.mem_closedBall.1 hzj)))
      (not_le.2 ((hball i).2 j hj))
  set β : ℝ × ℝ → ℝ := fun z => ∑ i, χ i z * (1 / 2 - g i z.2)
  have hβeq : ∀ i z, z ∈ Metric.closedBall (p i) δ → β z = χ i z * (1 / 2 - g i z.2) :=
    fun i z hz => Finset.sum_eq_single i (fun j _ hj => by simp [honly i z hz j hj]) (by simp)
  have hβzero : ∀ z, (∀ i, z ∉ Metric.closedBall (p i) δ) → β z = 0 := fun z hz =>
    Finset.sum_eq_zero fun i _ => by simp [hχ0 i z (hz i)]
  refine ⟨β, ξ, ContDiff.sum fun i _ => (hχ i).mul
    (contDiff_const.sub ((hg i).comp contDiff_snd)), hξ, ?_, hξU, hslope, fun i => ?_, ?_⟩
  · refine (closure_minimal (t := ⋃ i, Metric.closedBall (p i) δ) (fun z hz => ?_)
      (isClosed_iUnion_of_finite fun i => Metric.isClosed_closedBall)).trans
      (iUnion_subset fun i => (hball i).1.trans sdiff_subset)
    by_contra h
    exact hz (hβzero z fun i hi => h (mem_iUnion.2 ⟨i, hi⟩))
  · filter_upwards [hξev i, hgev i,
      ((hc i).snd.continuous.continuousAt (x := s i)).eventually
        ((hχ1 i).filter_mono (nhds_le_nhdsSet (mem_singleton (p i)))),
      ((hc i).snd.continuous.continuousAt (x := s i)).eventually
        (Metric.closedBall_mem_nhds (p i) hδ)] with v hv hgv hχv hbv
    refine ⟨?_, ?_⟩
    · simp only [cutMove, one_mul, hβeq i _ hbv, hχv, hgv]
      ring
    · simpa [cutMove] using hv
  · intro x hx hx01 l hl
    by_cases h : ∃ i, x.2 ∈ Metric.closedBall (p i) δ
    · obtain ⟨i, hi⟩ := h
      have hnear : |x.1 - g i x.2.2| < 1 / 2 :=
        not_le.1 fun hle => ((hball i).1 hi).2 ⟨x, ⟨hx, hle⟩, rfl⟩
      rw [hβeq i _ hi]
      have hm : x.1 + (1 / 2 - g i x.2.2) ∈ Ioo (0 : ℝ) 1 := by
        rw [abs_lt] at hnear
        constructor <;> linarith
      have hw : l * χ i x.2 ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hl.1 (hχ01 i x.2).1, mul_le_one₀ hl.2 (hχ01 i x.2).1 (hχ01 i x.2).2⟩
      have := convex_Ioo (0 : ℝ) 1 hx01 hm (sub_nonneg.2 hw.2) hw.1 (sub_add_cancel _ _)
      simp only [smul_eq_mul] at this
      convert this using 1
      ring
    · push Not at h
      simpa [hβzero _ h] using hx01

/-- **A framing blended to the viewer** by the proportion `l`. -/
def viewerBlend (l : ℝ) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 - l) • w + l • (1, 0, 0)

/-- A framing blended by nothing stays. -/
theorem viewerBlend_zero (w : ℝ × ℝ × ℝ) : viewerBlend 0 w = w := by
  simp [viewerBlend]

/-- A blend towards the viewer of a framing on that side stays on that side and stays
independent of the velocity. -/
theorem viewer_viewerBlend {τ w : ℝ × ℝ × ℝ} {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    (h : w.2.1 * τ.2.2 = w.2.2 * τ.2.1 → 0 < viewerPart τ w) :
    ((viewerBlend l w).2.1 * τ.2.2 = (viewerBlend l w).2.2 * τ.2.1 →
      0 < viewerPart τ (viewerBlend l w)) ∧ LinearIndependent ℝ ![τ, viewerBlend l w] := by
  have hτ : τ.2 ≠ 0 := fun h0 => by
    have := h (by simp [h0])
    simp [viewerPart, h0] at this
  have hsq : 0 < τ.2.1 ^ 2 + τ.2.2 ^ 2 := by
    by_contra h0
    refine hτ (Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 ?_)
      (pow_eq_zero_iff two_ne_zero |>.1 ?_)) <;>
      nlinarith [sq_nonneg τ.2.1, sq_nonneg τ.2.2]
  have hside : (viewerBlend l w).2.1 * τ.2.2 = (viewerBlend l w).2.2 * τ.2.1 →
      0 < viewerPart τ (viewerBlend l w) := fun e => by
    rw [viewerBlend, viewerPart_add_smul]
    simp only [viewerPart, zero_mul, one_mul, mul_zero, add_zero, sub_zero]
    rcases hl.2.eq_or_lt with rfl | hl'
    · simpa using hsq
    · have hc : w.2.1 * τ.2.2 = w.2.2 * τ.2.1 := by
        simp [viewerBlend] at e
        have h0 : (1 - l) * (w.2.1 * τ.2.2 - w.2.2 * τ.2.1) = 0 := by linear_combination e
        linarith [(mul_eq_zero.1 h0).resolve_left (sub_pos.2 hl').ne']
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hl') (h hc)) (mul_nonneg hl.1 hsq.le)
  refine ⟨hside, ?_⟩
  by_cases e : (viewerBlend l w).2.1 * τ.2.2 = (viewerBlend l w).2.2 * τ.2.1
  · exact linearIndependent_of_viewerPart hτ (hside e).ne'
  · refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have hb : b = 0 := by
      by_contra hb
      have h₂ := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) hab
      have h₃ := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) hab
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
        Prod.snd_zero, Prod.fst_zero] at h₂ h₃
      refine e (mul_left_cancel₀ hb ?_)
      linear_combination τ.2.2 * h₂ - τ.2.1 * h₃
    subst hb
    simp only [zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.1 hab).resolve_right fun h0 => hτ (by rw [h0]; rfl), rfl⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {A B : Boundary C}

/-- **Framings turned to the viewer by a weight of the height.**  Where the weight is not zero
the framings are on the side of the viewer, and it vanishes near the faces and at the coupons. -/
theorem exists_blendedFramings (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)
    (D : Diagram A B) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ01 : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hface : ∀ top, χ =ᶠ[𝓝 (level top)] 0)
    (hplaque : ∀ c, ∀ q ∈ unitSquare, χ (D.plaque c q).2.2 = 0)
    (hview : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, χ (D.strand r s).2.2 ≠ 0 →
      (D.framing r s).2.1 * (deriv (D.strand r) s).2.2 =
        (D.framing r s).2.2 * (deriv (D.strand r) s).2.1 →
          0 < viewerPart (deriv (D.strand r) s) (D.framing r s)) :
    ∃ E : Diagram A B, E.shape = Shape.mk D.graph D.colouring D.strand
        (fun r s => viewerBlend (χ (D.strand r s).2.2) (D.framing r s)) D.plaque ∧
      E.presentedVal hθ hA hB = D.presentedVal hθ hA hB := by
  have hsm : ∀ r, ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      viewerBlend (z.1 * χ (D.strand r z.2).2.2) (D.framing r z.2) := fun r => by
    have h : ContDiff ℝ ∞ fun z : ℝ × ℝ => z.1 * χ (D.strand r z.2).2.2 :=
      contDiff_fst.mul (hχ.comp ((D.strand_contDiff r).comp contDiff_snd).snd.snd)
    exact ((contDiff_const.sub h).smul ((D.framing_contDiff r).comp contDiff_snd)).add
      (h.smul contDiff_const)
  have hex : ∀ t ∈ Icc (0 : ℝ) 1, ∃ S : Diagram A B, S.shape = Shape.mk D.graph D.colouring
      D.strand (fun r s => viewerBlend (t * χ (D.strand r s).2.2) (D.framing r s)) D.plaque := by
    intro t ht
    refine ⟨{ D with
      framing := fun r s => viewerBlend (t * χ (D.strand r s).2.2) (D.framing r s)
      framing_contDiff := fun r => (hsm r).comp (contDiff_const.prodMk contDiff_id)
      framing_independent := fun r s hs => ?_
      annular_periodic := fun r hr => ⟨(D.annular_periodic r hr).1, fun s => by
        simp only [(D.annular_periodic r hr).1 s, (D.annular_periodic r hr).2 s]⟩
      legs_attached := fun c top => ?_
      free_end := fun b hb => ?_ }, rfl⟩
    · by_cases h : χ (D.strand r s).2.2 = 0
      · simpa [h, viewerBlend_zero] using D.framing_independent r s hs
      · exact (viewer_viewerBlend ⟨mul_nonneg ht.1 (hχ01 _).1,
          mul_le_one₀ ht.2 (hχ01 _).1 (hχ01 _).2⟩ (hview r s hs h)).2
    · obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
      refine ⟨xs, h1, h2, ?_⟩
      rw [List.forall₂_iff_zip] at h3 ⊢
      refine ⟨h3.1, fun {b x} hbx => ?_⟩
      obtain ⟨e₁, e₂, e₃⟩ := h3.2 hbx
      refine ⟨e₁, e₂, ?_⟩
      have hx := h2 x (List.of_mem_zip hbx).2
      have h0 : χ (D.strand b.1 (level b.2)).2.2 = 0 := by
        rw [e₁]
        exact hplaque c (x, level top) ⟨⟨hx.1.le, hx.2.le⟩, level_mem_Icc top⟩
      simp only [h0, mul_zero, viewerBlend_zero]
      exact e₃
    · obtain ⟨top, a, ha, h1, h2, h3, h4, h5⟩ := D.free_end b hb
      have h0 : χ (D.strand b.1 (level b.2)).2.2 = 0 := by
        rw [h3]; exact (hface top).self_of_nhds
      refine ⟨top, a, ha, h1, h2, h3, by simp [h0, viewerBlend_zero, h4], ?_⟩
      have hev : ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), χ (D.strand b.1 s).2.2 = 0 := by
        refine ((D.strand_contDiff b.1).continuous.snd.snd.continuousAt
          (x := level b.2)).tendsto.mono_left nhdsWithin_le_nhds |>.eventually
            (p := fun y => χ y = 0) ?_
        rw [h3]
        exact hface top
      filter_upwards [h5, hev] with s hs hs'
      exact ⟨hs.1, hs.2.1, by simp [hs', h0, viewerBlend_zero, hs.2.2]⟩
  obtain ⟨E, hE⟩ := hex 1 ⟨zero_le_one, le_rfl⟩
  simp only [one_mul] at hE
  refine ⟨E, hE, (IsDeformableTo.presentedVal_eq (hθ := hθ) (hA := hA) (hB := hB)
    (Relation.EqvGen.rel D E (Or.inr
    ⟨fun r z => D.strand r z.2, fun r z => viewerBlend (z.1 * χ (D.strand r z.2).2.2)
      (D.framing r z.2), fun c z => D.plaque c z.2,
      fun r => ((D.strand_contDiff r).comp contDiff_snd).contDiffOn,
      fun r => (hsm r).contDiffOn,
      fun c => ((D.plaque_contDiff c).comp contDiff_snd).contDiffOn,
      fun t ht => hex t ht, ?_, ?_⟩))).symm⟩
  · simp only [data, zero_mul, viewerBlend_zero]
  · simp only [one_mul]
    exact hE

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- **The section at a level that is straight on the diagram itself**, in the middle plane with
the framings towards the viewer at its crossings. -/
theorem exists_section_of_crossings {D : Diagram A B} {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (hlev : D.toSurface.IsStraightLevel z) {n : ℕ} {r : Fin n → Fin D.graph.ribbons}
    {s : Fin n → ℝ} (hrow : D.IsRowAt z r s)
    (hin : ∀ i, (D.strand (r i) (s i)).1 = 1 / 2 ∧ D.framing (r i) (s i) = (1, 0, 0)) :
    ∃ W : Boundary C, W.IsCentred ∧ W.toSurface.IsSection D.toSurface.figure z ∧
      W.colWord = D.rowWord r s ∧
      ∀ top i, ∃ hi : i.1 < n, DefectTQFT.FrobeniusNetwork.edgePoints W top i =
        ((D.strand (r ⟨i.1, hi⟩) (s ⟨i.1, hi⟩)).2.1, level top) := by
  have hspeed : ∀ i, D.toSurface.speed (r i) (s i) = (deriv (D.strand (r i)) (s i)).2.2 :=
    fun i => (D.hasDerivAt_strand_height (r i) (s i)).deriv
  have ha : ∀ i, (D.strand (r i) (s i)).2.1 ∈ Ioo (0 : ℝ) 1 := fun i =>
    (D.strand_mem_openCube (r i) (s i) (hrow.mem i) fun e he hse => by
      obtain ⟨top, a, -, -, -, hp, -⟩ := D.free_end _ he
      have h := hrow.height i
      rw [hse, hp] at h
      exact absurd (h ▸ hz) (by cases top <;> simp [level])).1.2
  have hcross : ∀ i, D.toSurface.crossingPoint (r i) (s i) =
      (⟨((1 / 2 : ℝ), (D.strand (r i) (s i)).2.1), ((1 : ℝ), (0 : ℝ))⟩,
        D.colouring.ribbon (r i), D.rowSign (r i) (s i)) := fun i => by
    have h1 : (D.toSurface.strand (r i) (s i)).1 = ((1 / 2 : ℝ), (D.strand (r i) (s i)).2.1) :=
      Prod.ext (hin i).1 rfl
    have h2 : (((D.toSurface.framing (r i) (s i)).1, (D.toSurface.framing (r i) (s i)).2.1) :
        ℝ × ℝ) = (1, 0) := by
      show ((D.framing (r i) (s i)).1, (D.framing (r i) (s i)).2.1) = _
      rw [(hin i).2]
    show ((⟨(D.toSurface.strand (r i) (s i)).1, ((D.toSurface.framing (r i) (s i)).1,
      (D.toSurface.framing (r i) (s i)).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)),
        D.toSurface.colouring.ribbon (r i), _) = _
    rw [h1, h2, hspeed i]
    rfl
  have hpts : (D.toSurface.levelBoundary hlev).pts =
      (placeBoundary hrow.ordered.injective ha (fun i => D.colouring.ribbon (r i))
        (fun i => D.rowSign (r i) (s i))).toSurface.pts := by
    ext x
    constructor
    · rintro ⟨r', v, hv, hvz, rfl⟩
      obtain ⟨i, rfl, rfl⟩ := hrow.all r' v hv hvz
      exact ⟨_, ⟨i, rfl⟩, (hcross i).symm⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨r i, s i, hrow.mem i, hrow.height i, (hcross i).symm⟩
  obtain ⟨η, hη, h0, h1, hwin, -⟩ := hlev.exists_window hz
  refine ⟨placeBoundary hrow.ordered.injective ha (fun i => D.colouring.ribbon (r i))
    (fun i => D.rowSign (r i) (s i)), isCentred_placeBoundary _ _ _ _, ?_,
    colWord_placeBoundary _ _ _ _ hrow.ordered,
    fun top i => edgePoints_placeBoundary _ _ _ _ hrow.ordered top i⟩
  have hseg : ∀ I : Set ℝ, ((D.toSurface.levelBoundary hlev).segments I).1 =
      ((placeBoundary hrow.ordered.injective ha (fun i => D.colouring.ribbon (r i))
        (fun i => D.rowSign (r i) (s i))).toSurface.segments I).1 := fun I => by
    simp only [SurfaceBoundary.segments, hpts]
  show {x | x ∈ D.toSurface.figure.1 ∧ x.1.2 = z} = _
  ext x
  rw [← hseg, mem_ofPred_eq,
    SurfaceBoundary.mem_segments_iff _ (J := Icc (z - η) (z + η)) (singleton_subset_iff.2
      ⟨by linarith, by linarith⟩), mem_singleton_iff]
  exact and_congr_left fun hx => hwin x (by rw [hx]; constructor <;> linarith)

/-- **Cuts at given heights.**  A diagram crosses finitely many heights off its coupons
transversally, at distinct places across and with framings there on the side of the viewer.
Then a diagram with the same value is its image under a move at the cuts, resting off a given
neighbourhood of the heights, with framings changed there alone and still on that side, and has
cuts at the heights with centred sections that read the rows. -/
theorem exists_cutLevels (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)
    (D : Diagram A B) {L U : Set ℝ} (hL : L.Finite) (hU : IsOpen U) (hLU : L ⊆ U)
    (hL01 : L ⊆ Ioo 0 1) (hcoupon : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ L)
    (hreg : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ L → (deriv (D.strand r) s).2.2 ≠ 0)
    (hplaces : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ L →
      (D.strand r s).2 = (D.strand r' s').2 → (r, s) = (r', s'))
    (hview : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ L →
      (D.framing r s).2.1 * (deriv (D.strand r) s).2.2 =
        (D.framing r s).2.2 * (deriv (D.strand r) s).2.1 →
          0 < viewerPart (deriv (D.strand r) s) (D.framing r s)) :
    ∃ (β ξ : ℝ × ℝ → ℝ) (F : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ) (E : Diagram A B)
      (hE : E.shape = Shape.mk D.graph D.colouring
        (fun r s => cutMove β ξ 1 (D.strand r s)) F (fun c q => cutMove β ξ 1 (D.plaque c q))),
      ContDiff ℝ ∞ β ∧ ContDiff ℝ ∞ ξ ∧ (∀ p, 0 < 1 + fderiv ℝ ξ p (1, 0)) ∧
      (∀ p, p.2 ∉ U → β =ᶠ[𝓝 p] 0 ∧ ξ =ᶠ[𝓝 p] 0) ∧
      (∀ c, ∀ q ∈ unitSquare, cutMove β ξ 1 =ᶠ[𝓝 (D.plaque c q)] id) ∧
      (∀ r s, (D.strand r s).2.2 ∉ U → F r s = D.framing r s) ∧
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
        ((D.framing r s).2.1 * (deriv (D.strand r) s).2.2 =
          (D.framing r s).2.2 * (deriv (D.strand r) s).2.1 →
            0 < viewerPart (deriv (D.strand r) s) (D.framing r s)) →
        (F r s).2.1 * (deriv ((E.ofShape _ hE).strand r) s).2.2 =
          (F r s).2.2 * (deriv ((E.ofShape _ hE).strand r) s).2.1 →
            0 < viewerPart (deriv ((E.ofShape _ hE).strand r) s) (F r s)) ∧
      E.presentedVal hθ hA hB = D.presentedVal hθ hA hB ∧
      ∀ z ∈ L, ∀ {n : ℕ} (r : Fin n → Fin D.graph.ribbons) (s : Fin n → ℝ), D.IsRowAt z r s →
        (E.ofShape _ hE).toSurface.IsCut z ∧ ∃ X : Boundary C, X.IsCentred ∧
          X.toSurface.IsSection (E.ofShape _ hE).toSurface.figure z ∧
          X.colWord = D.rowWord r s ∧
          ∀ top i, ∃ hi : i.1 < n, DefectTQFT.FrobeniusNetwork.edgePoints X top i =
            ((D.strand (r ⟨i.1, hi⟩) (s ⟨i.1, hi⟩)).2.1, level top) := by
  -- the heights at which something may change
  set V := U ∩ Ioo 0 1 ∩ (⋃ c, (fun q => (D.plaque c q).2.2) '' unitSquare)ᶜ
  have hV : IsOpen V := (hU.inter isOpen_Ioo).inter (isClosed_iUnion_of_finite fun c =>
    ((isCompact_Icc.prod isCompact_Icc).image
      (D.plaque_contDiff c).continuous.snd.snd).isClosed).isOpen_compl
  have hLV : L ⊆ V := fun z hz => ⟨⟨hLU hz, hL01 hz⟩, fun h => by
    obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 h
    exact hcoupon c q hq hz⟩
  have hVp : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ V := fun c q hq h =>
    h.2 (mem_iUnion.2 ⟨c, q, hq, rfl⟩)
  have hVface : ∀ top, level top ∉ V := fun top h => level_notMem_openUnit top h.1.2
  -- the passes
  set P := {x : Fin D.graph.ribbons × ℝ | x.2 ∈ Icc 0 1 ∧ (D.strand x.1 x.2).2.2 ∈ L}
  have : Finite P := (D.finite_passes hL hreg).to_subtype
  have hinner : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Ioo (0 : ℝ) 1 →
      D.strand r s ∈ openCube := fun r s hs h => D.strand_mem_openCube r s hs fun e he hse => by
    obtain ⟨top, a, -, -, -, hp, -⟩ := D.free_end _ he
    rw [hse, hp] at h
    exact absurd h (by cases top <;> simp [level])
  obtain ⟨β, ξ, hβ, hξ, hβU, hξU, hslope, hev, hdepth⟩ := exists_cutSlide
    (fun i : P => D.strand i.1.1) (fun i => i.1.2) (fun i => D.strand_contDiff _)
    (fun i => by rw [(D.hasDerivAt_strand_height _ _).deriv]; exact hreg _ _ i.2.1 i.2.2)
    (fun i j h => Subtype.ext (hplaces _ _ _ i.2.1 _ j.2.1 i.2.2 h))
    D.isCompact_support
    (fun i x hx e => by
      rcases hx with hx | hx
      · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hx
        have h := hplaces _ r _ i.2.1 _ hs i.2.2 e.symm
        rw [Prod.mk.injEq] at h
        rw [h.1, h.2]
      · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
        exact absurd (congrArg Prod.snd e ▸ i.2.2) (hcoupon c q hq))
    (U := Ioo 0 1 ×ˢ V) (isOpen_Ioo.prod hV)
    (fun i => ⟨(hinner _ _ i.2.1 (hL01 i.2.2)).1.2, hLV i.2.2⟩)
  have hβd : Differentiable ℝ β := hβ.differentiable (by simp)
  have hξd : Differentiable ℝ ξ := hξ.differentiable (by simp)
  have hzero : ∀ p : ℝ × ℝ, p ∉ Ioo (0 : ℝ) 1 ×ˢ V → β =ᶠ[𝓝 p] 0 ∧ ξ =ᶠ[𝓝 p] 0 := fun p hp =>
    ⟨notMem_tsupport_iff_eventuallyEq.1 fun h => hp (hβU h),
      notMem_tsupport_iff_eventuallyEq.1 fun h => hp (hξU h)⟩
  have hrest : ∀ x : ℝ × ℝ × ℝ, x.2.2 ∉ V → ∀ᶠ y in 𝓝 x, ∀ l, cutMove β ξ l y = y := fun x hx => by
    obtain ⟨h₁, h₂⟩ := hzero x.2 fun h => hx h.2
    filter_upwards [(continuous_snd.tendsto x).eventually h₁,
      (continuous_snd.tendsto x).eventually h₂] with y hy₁ hy₂ l
    simp [cutMove, hy₁, hy₂]
  have hpos : ∀ l ∈ Icc (0 : ℝ) 1, ∀ p, 0 < 1 + l * fderiv ℝ ξ p (1, 0) := fun l hl p => by
    rcases le_or_gt 0 (fderiv ℝ ξ p (1, 0)) with h | h
    · nlinarith [hl.1]
    · nlinarith [hslope p, hl.2]
  have hmono : ∀ l ∈ Icc (0 : ℝ) 1, ∀ h, StrictMono fun v => v + l * ξ (v, h) := fun l hl h =>
    strictMono_of_hasDerivAt_pos (f' := fun v => 1 + l * fderiv ℝ ξ (v, h) (1, 0))
      (fun v => (hasDerivAt_id' v).add (((hξd _).hasFDerivAt.comp_hasDerivAt v
        ((hasDerivAt_id v).prodMk (hasDerivAt_const _ _))).const_mul l)) fun v => hpos l hl _
  have hinj : ∀ l ∈ Icc (0 : ℝ) 1, Function.Injective (cutMove β ξ l) := by
    rintro l hl ⟨x₁, x₂, x₃⟩ ⟨y₁, y₂, y₃⟩ e
    simp only [cutMove, Prod.mk.injEq] at e
    obtain ⟨e₁, e₂, rfl⟩ := e
    obtain rfl := (hmono l hl x₃).injective e₂
    simp only [add_left_inj] at e₁
    rw [e₁]
  have hcube : ∀ l ∈ Icc (0 : ℝ) 1, ∀ x ∈ D.support, x ∈ openCube → cutMove β ξ l x ∈ openCube :=
    fun l hl x hx hxc => by
      obtain ⟨⟨hx₁, hx₂⟩, hx₃⟩ := hxc
      have hend : ∀ v : ℝ, v ∉ Ioo (0 : ℝ) 1 → ξ (v, x.2.2) = 0 := fun v hv =>
        (hzero (v, x.2.2) fun h => hv h.1).2.self_of_nhds
      refine ⟨⟨hdepth x hx hx₁ l hl, ?_, ?_⟩, hx₃⟩
      · simpa [cutMove, hend 0 (by simp)] using hmono l hl x.2.2 hx₂.1
      · simpa [cutMove, hend 1 (by simp)] using hmono l hl x.2.2 hx₂.2
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsmooth : ContDiff ℝ ∞ (Function.uncurry (cutMove β ξ)) :=
    (contDiff_snd.fst.add (contDiff_fst.mul (hβ.comp contDiff_snd.snd))).prodMk
      ((contDiff_snd.snd.fst.add (contDiff_fst.mul (hξ.comp contDiff_snd.snd))).prodMk
        contDiff_snd.snd.snd)
  have hΦ : ContDiff ℝ ∞ (cutMove β ξ 1) := hsmooth.comp (contDiff_const.prodMk contDiff_id)
  have hplaqueRest : ∀ c, ∀ q ∈ unitSquare, cutMove β ξ 1 =ᶠ[𝓝 (D.plaque c q)] id := fun c q hq =>
    (hrest _ (hVp c q hq)).mono fun y hy => hy 1
  have hfaceRest : ∀ top, ∀ a ∈ (if top then B else A).pts,
      ∀ᶠ y in 𝓝 ((a.1.1, a.1.2, level top) : ℝ × ℝ × ℝ), cutMove β ξ 1 y = y := fun top a _ =>
    (hrest (a.1.1, a.1.2, level top) (hVface top)).mono fun y hy => hy 1
  set D₁ := D.mapSpace hΦ (hinj 1 h01).injOn (hcube 1 h01) hfaceRest
    (fun r s hs => LinearIndependent.pair_iff.2 fun a b h => by
      rw [← map_smul, ← map_smul, ← map_add] at h
      exact LinearIndependent.pair_iff.1 (D.framing_independent r s hs) a b
        (injective_of_det3_pos _ (by rw [det3_fderiv_cutMove hβd hξd]; exact hpos 1 h01 _)
          (h.trans (map_zero _).symm)))
    (fun c q hq => by rw [det3_fderiv_cutMove hβd hξd]; exact hpos 1 h01 _)
    (fun c q hq => by
      rw [(hplaqueRest c q hq).fderiv_eq, fderiv_id]
      exact D.plaque_upward c q hq)
  obtain ⟨D', hD', hval'⟩ := exists_levelMoved hθ hA hB D isOpen_univ
    (F := cutMove β ξ) hsmooth.contDiffOn (fun _ _ _ _ => rfl)
    (fun l hl => (hinj l hl).injOn)
    (fun l hl x _ => ne_of_gt (by rw [det3_fderiv_cutMove hβd hξd]; exact hpos l hl _))
    (T := D.figure) D.isCompact_support (subset_univ _)
    ⟨fun x hx => D.fst_mem_support_of_mem_figure hx,
      fun q hq e => D.apply_mem_support_of_mem_figure hq e⟩
    (by rw [cutMove_zero]; simp [Figure.map])
    (fun l hl x hx hxc => hcube l hl x hx (by simpa [cutMove_zero] using hxc))
    (fun top a _ e _ he => by
      rw [cutMove_zero] at he
      refine (hrest e ?_).mono fun y hy l _ => by rw [hy l, cutMove_zero]; rfl
      rw [show e = _ from he]
      exact hVface top)
  have hval₁ : D₁.presentedVal hθ hA hB = D.presentedVal hθ hA hB :=
    (presentedVal_eq_of_figure_eq hθ hA hB ((figure_mapSpace D _ _ _ _ _ _ _).trans hD'.symm)).trans
      hval'
  have hvel : ∀ r s, deriv (D₁.strand r) s =
      fderiv ℝ (cutMove β ξ 1) (D.strand r s) (deriv (D.strand r) s) := fun r s =>
    deriv_comp_space (hΦ.differentiable (by simp) _)
      ((D.strand_contDiff r).differentiable (by simp) _)
  have hheight : ∀ r s, (deriv (D₁.strand r) s).2.2 = (deriv (D.strand r) s).2.2 := fun r s => by
    rw [hvel, fderiv_cutMove hβd hξd]
  -- a neighbourhood of the heights on which the framings are on the side of the viewer
  set bad := fun r => Icc (0 : ℝ) 1 ∩ {s | (D.framing r s).2.1 * (deriv (D.strand r) s).2.2 =
      (D.framing r s).2.2 * (deriv (D.strand r) s).2.1 ∧
    viewerPart (deriv (D.strand r) s) (D.framing r s) ≤ 0}
  have hbad : IsClosed (⋃ r, (fun s => (D.strand r s).2.2) '' bad r) := by
    refine isClosed_iUnion_of_finite fun r => (IsCompact.image ?_
      (D.strand_contDiff r).continuous.snd.snd).isClosed
    have hd : Continuous (deriv (D.strand r)) := (D.strand_contDiff r).continuous_deriv (by simp)
    have hw : Continuous (D.framing r) := (D.framing_contDiff r).continuous
    refine isCompact_Icc.inter_right
      ((isClosed_eq (hw.snd.fst.mul hd.snd.snd) (hw.snd.snd.mul hd.snd.fst)).inter
        (isClosed_le (f := fun s => viewerPart (deriv (D.strand r) s) (D.framing r s)) ?_
          continuous_const))
    unfold viewerPart
    fun_prop
  have hLbad : Disjoint L (⋃ r, (fun s => (D.strand r s).2.2) '' bad r) :=
    Set.disjoint_left.2 fun z hz h => by
      obtain ⟨r, s, ⟨hs, hb₁, hb₂⟩, rfl⟩ := mem_iUnion.1 h
      exact (hview r s hs hz hb₁).not_ge hb₂
  obtain ⟨K, hK, hLK, hKV⟩ := exists_compact_between hL.isCompact (hV.sdiff hbad)
    fun z hz => (⟨hLV hz, Set.disjoint_left.1 hLbad hz⟩ :
      z ∈ V \ ⋃ r, (fun s => (D.strand r s).2.2) '' bad r)
  obtain ⟨χ, hχ, hχ01, hχ1, hχ0⟩ :=
    exists_contDiff_one_nhds_of_subset_interior (t := K) hL.isClosed hLK
  have hgood : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, χ (D.strand r s).2.2 ≠ 0 →
      (D.framing r s).2.1 * (deriv (D.strand r) s).2.2 =
        (D.framing r s).2.2 * (deriv (D.strand r) s).2.1 →
          0 < viewerPart (deriv (D.strand r) s) (D.framing r s) := fun r s hs h e =>
    not_le.1 fun hle => (hKV (by_contra fun hn => h (hχ0 _ hn))).2
      (mem_iUnion.2 ⟨r, s, ⟨hs, e, hle⟩, rfl⟩)
  have hside : ∀ r s, ((D.framing r s).2.1 * (deriv (D.strand r) s).2.2 =
        (D.framing r s).2.2 * (deriv (D.strand r) s).2.1 →
          0 < viewerPart (deriv (D.strand r) s) (D.framing r s)) →
      ∀ τ' w', τ' = fderiv ℝ (cutMove β ξ 1) (D.strand r s) (deriv (D.strand r) s) →
        w' = fderiv ℝ (cutMove β ξ 1) (D.strand r s) (D.framing r s) →
        w'.2.1 * τ'.2.2 = w'.2.2 * τ'.2.1 → 0 < viewerPart τ' w' :=
    fun r s h τ' w' eτ ew e => by
      subst eτ ew
      exact viewerPart_pos_map (keepsViewer_cutMove hβd hξd (hslope _)) h e
  obtain ⟨E, hE, hvalE⟩ := exists_blendedFramings hθ hA hB D₁ hχ hχ01
    (fun top => by
      refine Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds fun h =>
        hVface top (hKV h).1) fun y hy => hχ0 y hy)
    (fun c q hq => hχ0 _ fun h => hVp c q hq (hKV h).1)
    (fun r s hs h => hside r s (hgood r s hs h) _ _ (hvel r s) rfl)
  set F : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ := fun r s =>
    viewerBlend (χ (D.strand r s).2.2) (fderiv ℝ (cutMove β ξ 1) (D.strand r s) (D.framing r s))
  have hE' : E.shape = Shape.mk D.graph D.colouring
      (fun r s => cutMove β ξ 1 (D.strand r s)) F
      (fun c q => cutMove β ξ 1 (D.plaque c q)) := hE
  refine ⟨β, ξ, F, E, hE', hβ, hξ, hslope, fun p hp => hzero p fun h => hp h.2.1.1,
    hplaqueRest, fun r s hrs => ?_,
    fun r s hs h => (viewer_viewerBlend (hχ01 _) (hside r s h _ _ (hvel r s) rfl)).1,
    hvalE.trans hval₁, fun z hz n r s hrow => ?_⟩
  · have hnV : (D.strand r s).2.2 ∉ V := fun h => hrs h.1.1
    have hid : cutMove β ξ 1 =ᶠ[𝓝 (D.strand r s)] id := (hrest _ hnV).mono fun y hy => hy 1
    simp only [F, hχ0 _ fun h => hnV (hKV h).1, viewerBlend_zero, hid.fderiv_eq, fderiv_id,
      ContinuousLinearMap.id_apply]
  · set E' := E.ofShape _ hE'
    have hd : ∀ r u, deriv (E'.strand r) u = deriv (D₁.strand r) u := fun _ _ => rfl
    have hheight' : ∀ r u, (deriv (E'.strand r) u).2.2 = (deriv (D.strand r) u).2.2 := hheight
    have hcut : ∀ r' u, u ∈ Icc (0 : ℝ) 1 → (D.strand r' u).2.2 = z →
        ∀ᶠ v in 𝓝 u, (E'.strand r' v).1 = 1 / 2 ∧
          (E'.strand r' v).2.1 = (D.strand r' u).2.1 ∧ E'.framing r' v = (1, 0, 0) :=
      fun r' u hu e => by
        have hm : (r', u) ∈ P := ⟨hu, e.symm ▸ hz⟩
        have hL' : (D.strand r' u).2.2 ∈ L := e.symm ▸ hz
        filter_upwards [hev ⟨(r', u), hm⟩,
          ((D.strand_contDiff r').continuous.snd.snd.continuousAt (x := u)).eventually
            (hχ1.filter_mono (nhds_le_nhdsSet hL'))] with v hv hv'
        refine ⟨hv.1, hv.2, ?_⟩
        show viewerBlend (χ (D.strand r' v).2.2) _ = _
        simp [hv', viewerBlend]
    have hlev : E'.toSurface.IsStraightLevel z :=
      { avoid := fun c q hq e => hcoupon c q hq (show (D.plaque c q).2.2 ∈ L from e.symm ▸ hz)
        speed_ne := fun r' u hu e => by
          rw [show E'.toSurface.speed r' u = (deriv (E'.strand r') u).2.2 from
            (E'.hasDerivAt_strand_height r' u).deriv]
          exact fun h0 => hreg r' u hu (show (D.strand r' u).2.2 ∈ L from e.symm ▸ hz)
            ((hheight' r' u).symm.trans h0)
        straight := fun r' u hu e => by
          have h := hcut r' u hu e
          filter_upwards [h.filter_mono nhdsWithin_le_nhds] with v hv
          refine ⟨Prod.ext ?_ ?_, ?_, ?_⟩
          · exact hv.1.trans h.self_of_nhds.1.symm
          · exact hv.2.1.trans h.self_of_nhds.2.1.symm
          · show (E'.framing r' v).1 = (E'.framing r' u).1
            rw [hv.2.2, h.self_of_nhds.2.2]
          · show (E'.framing r' v).2.1 = (E'.framing r' u).2.1
            rw [hv.2.2, h.self_of_nhds.2.2] }
    have hrow' : E'.IsRowAt z r s :=
      ⟨hrow.mem, hrow.height, fun i j hij => by
        show (E'.strand (r i) (s i)).2.1 < (E'.strand (r j) (s j)).2.1
        rw [(hcut _ _ (hrow.mem i) (hrow.height i)).self_of_nhds.2.1,
          (hcut _ _ (hrow.mem j) (hrow.height j)).self_of_nhds.2.1]
        exact hrow.ordered hij, hrow.all⟩
    refine ⟨hlev.isCut (Ioo_subset_Icc_self (hL01 hz)), ?_⟩
    obtain ⟨X, hX, hsec, hword, hpl⟩ := exists_section_of_crossings (hL01 hz) hlev hrow'
      fun i => ⟨(hcut _ _ (hrow.mem i) (hrow.height i)).self_of_nhds.1,
        (hcut _ _ (hrow.mem i) (hrow.height i)).self_of_nhds.2.2⟩
    refine ⟨X, hX, hsec, hword.trans (congrArg List.ofFn (funext fun i => ?_)), fun top i => ?_⟩
    · show (D.colouring.ribbon (r i), if 0 < (deriv (E'.strand (r i)) (s i)).2.2 then
        D.graph.dir (r i) else !D.graph.dir (r i)) = _
      exact congrArg (fun h : ℝ => (D.colouring.ribbon (r i),
        if 0 < h then D.graph.dir (r i) else !D.graph.dir (r i))) (hheight' (r i) (s i))
    · obtain ⟨hi, e⟩ := hpl top i
      exact ⟨hi, e.trans (by rw [(hcut _ _ (hrow.mem _) (hrow.height _)).self_of_nhds.2.1])⟩

end FieldTheoryResults.Orbifold

end
