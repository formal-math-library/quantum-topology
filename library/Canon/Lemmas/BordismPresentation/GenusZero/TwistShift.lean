/-
The turning of homeomorphisms of the pair of pants seen from the centre of its left hole, and its
sign on Dehn twists.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.RoundBand
import Canon.Lemmas.ContinuousLog.Holes
import Canon.Lemmas.Manifold.CollaredDomain
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Surface.AnnulusDualMap
import Canon.Lemmas.Surface.HalfTwistModel
import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.Surface.PantsModel
import Canon.Lemmas.Topology.CircleMapExtension
import Canon.Surface.HomeoDehnTwist

/-!
# The hand of a twist of the pair of pants

A homeomorphism of the standard pair of pants which fixes the boundary moves the angle seen from
the centre of the left hole by a continuous function.  Its change from the outer circle to the
left one, the *shift*, is additive and invariant under isotopy.  A right-handed twist about any
smooth curve has shift `2π n²`, where `n` is the winding of the curve about the left hole; so the
shift of a left-handed twist about any curve is not positive.

## Main results

* `BordismPresentation.TwistShift.exists_isShift`: the shift exists.
* `BordismPresentation.TwistShift.nonneg_of_isDehnTwist`,
  `BordismPresentation.TwistShift.nonpos_of_isLeftDehnTwist`: its sign on twists.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Surface Surface.Planar Surface.PantsModel
open Jordan (dir)

noncomputable section

namespace BordismPresentation.TwistShift

/-- The direction of an exponential. -/
theorem dir_cexp (z : ℂ) : dir (Complex.exp z) = Circle.exp z.im := by
  rw [show Complex.exp z = (Real.exp z.re : ℂ) * (Circle.exp z.im : ℂ) by
    rw [Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]]
  exact Jordan.dir_ofReal_mul (Real.exp_pos _) _

/-- The direction of a product. -/
theorem dir_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : dir (a * b) = dir a * dir b := by
  apply Circle.ext
  rw [Circle.coe_mul, Jordan.coe_dir (mul_ne_zero ha hb), Jordan.coe_dir ha, Jordan.coe_dir hb,
    norm_mul, Complex.ofReal_mul, mul_div_mul_comm]

/-- The angle of a non-zero number gives its direction. -/
theorem exp_arg {a : ℂ} (ha : a ≠ 0) : Circle.exp a.arg = dir a := by
  rw [← Complex.log_im, ← dir_cexp, Complex.exp_log ha]

/-- The centre of the left hole is no point of the pair of pants. -/
theorem add_one_ne_zero (x : Pants) : (x : ℂ) + 1 ≠ 0 := by
  intro h
  exact (carrier_eq.subset x.2).2 (mem_iUnion₂.2 ⟨-1, by simp [pantsHoles],
    mem_ball_iff_norm.2 (by rw [sub_neg_eq_add, h]; simp)⟩)

/-- A point of a circle of the pair of pants is on the boundary. -/
theorem lift_vertex_mem_boundary {v : ℂ} (hv : v ∈ vertices 2 pantsHoles) :
    lift v ∈ (𝓡∂ 2).boundary Pants := by
  rw [boundary_eq, mem_preimage, val_lift (vertices_subset hv).1]
  exact vertices_subset hv

/-- The pair of pants is preconnected. -/
theorem preconnectedSpace_pants : PreconnectedSpace Pants := by
  have h : IsPreconnected (Subtype.val ⁻¹' pants.inner : Set Pants) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 pants.inner_subset_carrier]
    exact isPreconnected_inner
  have hd : (Subtype.val ⁻¹' pants.inner : Set Pants) = (𝓡∂ 2).interior Pants := by
    rw [← ModelWithCorners.compl_boundary, boundary_eq]
    ext x
    simp
  exact ⟨h.subset_closure (subset_univ _) fun x _ =>
    hd ▸ (ModelWithCorners.dense_interior (I := 𝓡∂ 2) (M := Pants)) x⟩

/-- The angle seen from the centre of the left hole changes under `g` by a continuous function
whose change from the outer circle to the left one is `v`. -/
def IsShift (g : Pants ≃ₜ Pants) (v : ℝ) : Prop :=
  ∃ F : C(Pants, ℝ), (∀ x, Circle.exp (F x) = dir ((g x : ℂ) + 1) / dir ((x : ℂ) + 1)) ∧
    F (lift leftPoint) - F (lift outerPoint) = v

/-- The shift is read off from the angle along any connected set through the two points. -/
theorem IsShift.eq_of_continuousOn {g : Pants ≃ₜ Pants} {v : ℝ} (h : IsShift g v) {A : Set Pants}
    (hA : IsPreconnected A) (hl : lift leftPoint ∈ A) (ho : lift outerPoint ∈ A) {Φ : Pants → ℝ}
    (hΦ : ContinuousOn Φ A)
    (he : ∀ x ∈ A, Circle.exp (Φ x) = dir ((g x : ℂ) + 1) / dir ((x : ℂ) + 1)) :
    v = Φ (lift leftPoint) - Φ (lift outerPoint) := by
  obtain ⟨F, hF, rfl⟩ := h
  have : PreconnectedSpace A := Subtype.preconnectedSpace hA
  have : Nonempty A := ⟨⟨_, hl⟩⟩
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun x : A => F x) (G := fun x : A => Φ x)
    (by fun_prop) (continuousOn_iff_continuous_domRestrict.1 hΦ)
    fun x => (hF x).trans (he x x.2).symm
  rw [hm ⟨_, hl⟩, hm ⟨_, ho⟩]
  ring

/-- The shift is unique. -/
theorem IsShift.unique {g : Pants ≃ₜ Pants} {v w : ℝ} (h : IsShift g v) (h' : IsShift g w) :
    v = w := by
  obtain ⟨F, hF, rfl⟩ := h'
  have := preconnectedSpace_pants
  exact h.eq_of_continuousOn isPreconnected_univ (mem_univ _) (mem_univ _) F.continuous.continuousOn
    fun x _ => hF x

/-- The identity has no shift. -/
theorem isShift_one : IsShift 1 0 :=
  ⟨0, fun x => by simp [Homeomorph.one_apply], by simp⟩

/-- Shifts add up. -/
theorem IsShift.mul {g h : Pants ≃ₜ Pants} {v w : ℝ} (hg : IsShift g v) (hh : IsShift h w)
    (hfix : h ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants)) : IsShift (g * h) (v + w) := by
  obtain ⟨F, hF, rfl⟩ := hg
  obtain ⟨G, hG, rfl⟩ := hh
  refine ⟨F.comp (h : C(Pants, Pants)) + G, fun x => ?_, ?_⟩
  · simp only [ContinuousMap.add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_coe,
      Circle.exp_add, hF, hG, Homeomorph.mul_apply]
    exact div_mul_div_cancel _ _ _
  · simp only [ContinuousMap.add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_coe,
      hfix _ (lift_vertex_mem_boundary (v := leftPoint) (by simp [vertices_eq])),
      hfix _ (lift_vertex_mem_boundary (v := outerPoint) (by simp [vertices_eq]))]
    ring

/-- A homeomorphism fixing the boundary has a shift. -/
theorem exists_isShift {g : Pants ≃ₜ Pants}
    (hg : g ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants)) : ∃ v, IsShift g v := by
  have hcar : pants.carrier = closedBall 0 2 \
      ⋃ i : Fin 2, ball ((![-1, 1] i : ℝ) : ℂ) (![1 / 2, 1 / 2] i) := by
    rw [carrier_eq, holedDisc]
    congr 1
    ext z
    simp [pantsHoles, Fin.exists_fin_succ]
  have hr : ∀ i : Fin 2, (0 : ℝ) < ![1 / 2, 1 / 2] i := fun i => by fin_cases i <;> norm_num
  have hsep : ∀ i j : Fin 2, i < j →
      ![-1, 1] i + ![1 / 2, 1 / 2] i < ![-1, (1 : ℝ)] j - ![1 / 2, 1 / 2] j := fun i j h => by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd h (by decide)
      | norm_num
  have hdisc : ∀ i : Fin 2,
      closedBall ((![-1, 1] i : ℝ) : ℂ) (![1 / 2, 1 / 2] i) ⊆ closedBall 0 2 := fun i => by
    refine closedBall_subset_closedBall' ?_
    fin_cases i <;> norm_num
  let G : ℂ → ℂ := fun z => ((g (lift z) : ℂ) + 1) / (z + 1)
  have hG : ContinuousOn G pants.carrier :=
    ((continuous_subtype_val.comp_continuousOn
      (g.continuous.comp_continuousOn continuousOn_lift)).add continuousOn_const).div
      (continuousOn_id.add continuousOn_const) fun z hz => add_one_ne_zero ⟨z, hz⟩
  obtain ⟨d, φ, hφ, he⟩ := ContinuousLog.exists_zpow_hasLogOn_holes 2 (closedBall 0 2) ![-1, 1]
    ![1 / 2, 1 / 2] (isCompact_closedBall _ _) (convex_closedBall _ _) hr hdisc hsep G
    (hcar ▸ hG) (hcar ▸ fun z hz => div_ne_zero (add_one_ne_zero _) (add_one_ne_zero ⟨z, hz⟩))
  rw [← hcar] at hφ he
  have hd : ∀ j, d j = 0 := by
    intro j
    have hs : sphere ((![-1, 1] j : ℝ) : ℂ) (![1 / 2, 1 / 2] j) ⊆ pants.carrier := by
      have h := pants.sphere_subset_carrier j.succ
      fin_cases j <;> simpa [pants] using h
    refine neg_eq_zero.1 (ContinuousLog.eq_zero_of_hasLogOn_prod_zpow_sphere hr hsep
      (fun i => -d i) j ⟨φ, hφ.mono hs, fun z hz => ?_⟩)
    have hb : lift z ∈ (𝓡∂ 2).boundary Pants := by
      refine pants.mem_boundary.2 ⟨j.succ, ?_⟩
      rw [val_lift (hs hz)]
      fin_cases j <;> simpa [pants] using hz
    have h1 : G z = 1 := by
      simp only [G, hg _ hb, val_lift (hs hz)]
      exact div_self (add_one_ne_zero ⟨z, hs hz⟩)
    have := he z (hs hz)
    simpa [h1] using this
  refine ⟨_, ⟨fun x => (φ x).im, Complex.continuous_im.comp
    (hφ.comp_continuous continuous_subtype_val fun x => x.2)⟩, fun x => ?_, rfl⟩
  have e : G x = Complex.exp (φ x) := by
    have := he x x.2
    simpa [hd] using this
  simp only [G, lift_val] at e
  change Circle.exp (φ x).im = _
  rw [← dir_cexp, ← e, eq_div_iff_mul_eq',
    ← dir_mul (div_ne_zero (add_one_ne_zero _) (add_one_ne_zero _)) (add_one_ne_zero _),
    div_mul_cancel₀ _ (add_one_ne_zero _)]

/-- The inverse has the opposite shift. -/
theorem IsShift.inv {g : Pants ≃ₜ Pants} {v : ℝ} (h : IsShift g v)
    (hg : g ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants)) : IsShift g⁻¹ (-v) := by
  obtain ⟨w, hw⟩ := exists_isShift (inv_mem hg)
  have := (h.mul hw (inv_mem hg)).unique ((mul_inv_cancel g).symm ▸ isShift_one)
  rwa [show -v = w by linarith]

/-- Isotopies keeping the boundary fixed keep the shift. -/
theorem IsShift.of_isotopic {G : Subgroup (Pants ≃ₜ Pants)}
    (hG : G ≤ Homeomorph.fixing ((𝓡∂ 2).boundary Pants)) {g g' : Pants ≃ₜ Pants}
    (hgg : Homeomorph.IsotopicThrough G g g') {v : ℝ} (h : IsShift g v) : IsShift g' v := by
  obtain ⟨F, hF, rfl⟩ := h
  obtain ⟨P, hP0, hP1, hP⟩ := Homeomorph.isotopicThrough_iff.1 hgg
  let H : C(unitInterval × Pants, Circle) :=
    ⟨fun p => dir ((P p : ℂ) + 1) / dir ((p.2 : ℂ) + 1),
      (Jordan.continuousOn_dir.comp_continuous (by fun_prop) fun _ => add_one_ne_zero _).div'
        (Jordan.continuousOn_dir.comp_continuous (by fun_prop) fun _ => add_one_ne_zero _)⟩
  have H0 : ∀ x, H (0, x) = Circle.exp (F x) := fun x => by simp [H, hF, hP0]
  let L := Circle.isCoveringMap_exp.liftHomotopy H F H0
  have hL : ∀ p, Circle.exp (L p) = H p :=
    fun p => congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H F H0) p
  have hend : ∀ x ∈ (𝓡∂ 2).boundary Pants, L (1, x) = F x := by
    intro x hx
    refine (Circle.isCoveringMap_exp.const_of_comp (g := fun t => L (t, x)) (by fun_prop)
      (fun t t' => ?_) 1 0).trans (Circle.isCoveringMap_exp.liftHomotopy_zero H F H0 _)
    have key : ∀ s, P (s, x) = x := fun s => by
      obtain ⟨j, hj, hjP⟩ := hP s
      rw [← hjP]
      exact hG hj _ hx
    simp [hL, H, key]
  refine ⟨⟨fun x => L (1, x), by fun_prop⟩, fun x => ?_, ?_⟩
  · simp [hL, H, hP1]
  · simp [hend _ (lift_vertex_mem_boundary (v := leftPoint) (by simp [vertices_eq])),
      hend _ (lift_vertex_mem_boundary (v := outerPoint) (by simp [vertices_eq]))]

/-- Diffeomorphisms of one mapping class have one shift. -/
theorem IsShift.of_mk_eq {o : Manifold.Orientation (𝓡∂ 2) Pants}
    {f f' : diffeoGroup o (∅ : Set Pants)}
    (h : (QuotientGroup.mk f : Mod o (∅ : Set Pants)) = QuotientGroup.mk f') {v : ℝ}
    (hv : IsShift (f : Pants ≃ₜ Pants) v) : IsShift (f' : Pants ≃ₜ Pants) v :=
  hv.of_isotopic (G := diffeoGroup o (∅ : Set Pants)) (fun _ hk => hk.1.2)
    (SmoothIsotopicThrough.isotopicThrough
    (Mod.mk_eq_mk_iff.1 h))

/-- A homeomorphism fixing the boundary which carries the standard seam from the left circle to
the outer one into itself has no shift. -/
theorem eq_zero_of_mapsTo_seam {k : Pants ≃ₜ Pants}
    (h : MapsTo k (lift '' segment ℝ leftPoint outerPoint)
      (lift '' segment ℝ leftPoint outerPoint))
    (hfix : k ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants))
    (hsub : segment ℝ leftPoint outerPoint ⊆ pants.carrier) {v : ℝ} (hv : IsShift k v) :
    v = 0 := by
  let A : Set Pants := lift '' segment ℝ leftPoint outerPoint
  have hA : IsPreconnected A :=
    (convex_segment leftPoint outerPoint).isPreconnected.image lift (continuousOn_lift.mono hsub)
  have hlow : ∀ x ∈ A, ((x : ℂ) + 1).im < 0 := by
    rintro _ ⟨z, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    rw [val_lift (hsub ⟨a, b, ha, hb, hab, rfl⟩)]
    simp [leftPoint, outerPoint]
    linarith
  let Φ : Pants → ℝ := fun x => Complex.arg ((k x : ℂ) + 1) - Complex.arg ((x : ℂ) + 1)
  have hslit : ∀ x ∈ A, (x : ℂ) + 1 ∈ Complex.slitPlane := fun x hx =>
    Complex.mem_slitPlane_iff.2 (Or.inr (hlow x hx).ne)
  have harg : ∀ x ∈ A, ContinuousAt (fun y : Pants => Complex.arg ((y : ℂ) + 1)) x :=
    fun x hx => ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (hslit x hx))
      (continuous_subtype_val.add continuous_const).continuousAt
  have hΦ : ContinuousOn Φ A := fun x hx =>
    (((harg _ (h hx)).comp k.continuous.continuousAt).sub (harg x hx)).continuousWithinAt
  have hl : lift leftPoint ∈ A := mem_image_of_mem _ (left_mem_segment ℝ _ _)
  have ho : lift outerPoint ∈ A := mem_image_of_mem _ (right_mem_segment ℝ _ _)
  rw [hv.eq_of_continuousOn hA hl ho hΦ fun x _ => by
    rw [Circle.exp_sub, exp_arg (add_one_ne_zero _), exp_arg (add_one_ne_zero _)]]
  simp [Φ, hfix _ (lift_vertex_mem_boundary (v := leftPoint) (by simp [vertices_eq])),
    hfix _ (lift_vertex_mem_boundary (v := outerPoint) (by simp [vertices_eq]))]

/-- Two homeomorphisms fixing the boundary which carry the standard seams to the same sets have
the same shift. -/
theorem shift_eq_of_images {g h : Pants ≃ₜ Pants}
    (hg : g ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants))
    (hh : h ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants))
    (e : (fun A => g '' A) '' ((fun s => lift '' s) '' standardSeams) =
      (fun A => h '' A) '' ((fun s => lift '' s) '' standardSeams))
    {v w : ℝ} (hv : IsShift g v) (hw : IsShift h w) : v = w := by
  let A : Set Pants := lift '' segment ℝ leftPoint outerPoint
  have hseam : segment ℝ leftPoint outerPoint ∈ standardSeams := by simp [standardSeams]
  obtain ⟨_, ⟨s, hs, rfl⟩, hsA⟩ := e.subset (mem_image_of_mem _ (mem_image_of_mem _ hseam))
  have hk : (h⁻¹ * g) '' A = lift '' s := by
    change (fun x => h.symm (g x)) '' A = _
    rw [← image_image (fun x => h.symm x) g A, ← hsA, image_image]
    exact (image_congr fun x _ => h.symm_apply_apply x).trans (image_id' _)
  have hkf : h⁻¹ * g ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants) := mul_mem (inv_mem hh) hg
  have hssub : s ⊆ pants.carrier := (seams_subset isPantsSeams_standardSeams hs).1
  have hend : ∀ u ∈ vertices 2 pantsHoles, u ∈ segment ℝ leftPoint outerPoint → u ∈ s := by
    intro u hu hus
    have : lift u ∈ lift '' s := hk ▸ ⟨lift u, mem_image_of_mem _ hus,
      hkf _ (lift_vertex_mem_boundary hu)⟩
    obtain ⟨z, hz, hzu⟩ := this
    rwa [← injOn_lift (hssub hz) (vertices_subset hu).1 hzu]
  have hsA : lift '' s = A := by
    have hl := hend leftPoint (by simp [vertices_eq]) (left_mem_segment ℝ _ _)
    have ho := hend outerPoint (by simp [vertices_eq]) (right_mem_segment ℝ _ _)
    simp only [standardSeams, mem_insert_iff, mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · obtain ⟨a, b, ha, hb, hab, e⟩ := ho
      have := congrArg Complex.im e
      simp [leftPoint, rightPoint, outerPoint] at this
      linarith
    · rfl
    · obtain ⟨a, b, ha, hb, hab, e⟩ := hl
      have := congrArg Complex.re e
      simp [leftPoint, rightPoint, outerPoint] at this
      linarith
  have h0 := eq_zero_of_mapsTo_seam (fun x hx => (hk.trans hsA).subset (mem_image_of_mem _ hx))
    hkf (seams_subset isPantsSeams_standardSeams hseam).1 ((hw.inv hh).mul hv hg)
  linarith

/-- Near a point where its differential has positive determinant a map winds once about its
value. -/
theorem exists_winding_eq_one {G : ℂ → ℂ} {D : ℂ →L[ℝ] ℂ} {y : ℂ} (hG : HasFDerivAt G D y)
    (hc : ∀ᶠ w in 𝓝 y, ContinuousAt G w) (hD : 0 < ((starRingEnd ℂ) (D 1) * D Complex.I).im) :
    ∃ δ > (0 : ℝ), ∀ ρ ∈ Ioo 0 δ, Circle.winding (fun z => dir (G z - G y)) y ρ = 1 := by
  set α : ℂ := (D 1 - Complex.I * D Complex.I) / 2 with hα
  set β : ℂ := (D 1 + Complex.I * D Complex.I) / 2 with hβ
  have hlin : ∀ u : ℂ, D u = α * u + β * (starRingEnd ℂ) u := by
    intro u
    conv_lhs => rw [show u = u.re • (1 : ℂ) + u.im • Complex.I by
      simp [Complex.real_smul, Complex.re_add_im]]
    rw [map_add, map_smul, map_smul, hα, hβ]
    apply Complex.ext <;> simp <;> ring
  have hαβ : ‖β‖ < ‖α‖ := by
    refine (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    simp only [Complex.sq_norm, Complex.normSq_apply, hα, hβ]
    simp at hD ⊢
    nlinarith
  have hα0 : α ≠ 0 := norm_pos_iff.1 ((norm_nonneg β).trans_lt hαβ)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hG.isLittleO.bound (by linarith : 0 < (‖α‖ - ‖β‖) / 2)).and hc)
  refine ⟨δ, hδ, fun ρ hρ => ?_⟩
  have hmem : ∀ u : Circle, dist (y + ρ * u) y < δ := fun u => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ.1.le]
    exact hρ.2
  let rest : Circle → ℂ := fun u => (G (y + ρ * u) - G y) / ρ - α * u
  have hrest : ∀ u, ‖rest u‖ < ‖α‖ := by
    intro u
    have h := (hball (hmem u)).1
    rw [add_sub_cancel_left, hlin, map_mul, Complex.conj_ofReal, norm_mul (ρ : ℂ), Circle.norm_coe,
      mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.1.le] at h
    have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.1.ne'
    have e : rest u = (G (y + ρ * u) - G y - (α * (ρ * u) + β * (ρ * (starRingEnd ℂ) u))) / ρ +
        β * (starRingEnd ℂ) u := by
      simp only [rest]
      field_simp
      ring
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.1.le, norm_mul, Complex.norm_conj,
      Circle.norm_coe, mul_one]
    have := (div_le_iff₀ hρ.1).2 h
    linarith
  have hne : ∀ (s : ℝ) (u : Circle), 0 ≤ s → s ≤ 1 → α * u + (1 - s : ℝ) * rest u ≠ 0 := by
    intro s u h0 h1 e
    have h := congrArg norm (eq_neg_of_add_eq_zero_left e)
    rw [norm_neg, norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)] at h
    nlinarith [hrest u, norm_nonneg (rest u)]
  have hGc : Continuous fun u : Circle => G (y + ρ * u) :=
    continuous_iff_continuousAt.2 fun u =>
      ContinuousAt.comp (g := G) (hball (hmem u)).2 (by fun_prop)
  have hrc : Continuous rest := ((hGc.sub continuous_const).div_const _).sub (by fun_prop)
  have hs : ContinuousOn (fun z => dir (G z - G y)) (sphere y ρ) := by
    refine Jordan.continuousOn_dir.comp (fun z hz => ?_) fun z hz => ?_
    · exact ((hball (by rw [mem_sphere.1 hz]; exact hρ.2)).2.sub
        continuousAt_const).continuousWithinAt
    · let u : Circle := dir (z - y)
      have hzy : z - y ≠ 0 := sub_ne_zero.2 (ne_of_mem_sphere hz hρ.1.ne')
      have hz' : z = y + ρ * u := by
        rw [← show ‖z - y‖ = ρ by rw [← dist_eq_norm]; exact hz, Jordan.norm_mul_dir hzy,
          add_sub_cancel]
      refine fun e => hne 0 u le_rfl zero_le_one ?_
      simp only [mem_singleton_iff] at e
      simp [rest, ← hz', e]
  rw [Circle.winding_eq_degree hρ.1.le hs]
  let T : C(Circle, Circle) := ⟨fun u => dir (α * u), Jordan.continuousOn_dir.comp_continuous
    (by fun_prop) fun u => mul_ne_zero hα0 (Circle.coe_ne_zero u)⟩
  have hT : Circle.degree T = 1 := by
    refine Circle.degree_eq_of_lift (F := fun t => α.arg + t) (by fun_prop) (fun t => ?_)
      (t := 0) (by simp)
    change Circle.exp (α.arg + t) = dir (α * (Circle.exp t : ℂ))
    rw [dir_mul hα0 (Circle.coe_ne_zero _), Circle.exp_add, exp_arg hα0, Circle.dir_coe]
  rw [← hT]
  refine Circle.degree_eq_of_homotopic ⟨{
    toFun := fun x => dir (α * x.2 + (1 - x.1 : ℝ) * rest x.2)
    continuous_toFun := Jordan.continuousOn_dir.comp_continuous (by fun_prop) fun x =>
      hne x.1 x.2 x.1.2.1 x.1.2.2
    map_zero_left := fun u => ?_
    map_one_left := fun u => by simp [T] }⟩
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.1.ne'
  have hG0 : G (y + ρ * u) - G y ≠ 0 := fun e => hne 0 u le_rfl zero_le_one (by simp [rest, e])
  change dir (α * u + ((1 - 0 : ℝ) : ℂ) * rest u) = dir (G (y + ρ * u) - G y)
  rw [show α * (u : ℂ) + ((1 - 0 : ℝ) : ℂ) * rest u = ((ρ⁻¹ : ℝ) : ℂ) * (G (y + ρ * u) - G y) by
    simp only [rest]
    push_cast
    field_simp
    ring, dir_mul (by simp [hρ0]) hG0]
  conv_lhs => rw [show dir ((ρ⁻¹ : ℝ) : ℂ) = 1 by
    simpa using Jordan.dir_ofReal_mul (inv_pos.2 hρ.1) 1, one_mul]

/-- The radius of the circle of the round band at height `t`. -/
theorem norm_radius_mul {t : ℝ} (ht : t ≤ 1) (z : Circle) : ‖((2 - t : ℝ) : ℂ) * z‖ = 2 - t := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

/-- An oriented band of the pair of pants read on a round annulus of the plane: the circle of
radius `2 - t` goes to the circle at height `t`. -/
def roundMap (e : Circle × Icc (0 : ℝ) 1 → Pants) (y : ℂ) : ℂ :=
  (e (dir y, projIcc 0 1 zero_le_one (2 - ‖y‖)) : ℂ)

variable {e : Circle × Icc (0 : ℝ) 1 → Pants}

theorem roundMap_mul (p : Circle × Icc (0 : ℝ) 1) :
    roundMap e (((2 - p.2 : ℝ) : ℂ) * p.1) = e p := by
  rw [roundMap, Jordan.dir_ofReal_mul (by linarith [p.2.2.2]), norm_radius_mul p.2.2.2,
    sub_sub_cancel, projIcc_val]

theorem continuousOn_roundMap (he : Continuous e) : ContinuousOn (roundMap e) {0}ᶜ :=
  (continuous_subtype_val.comp he).comp_continuousOn
    (Jordan.continuousOn_dir.prodMk
      (continuous_projIcc.comp (continuous_const.sub continuous_norm)).continuousOn)

/-- The band read on the round annulus has positive differential at a middle height. -/
theorem det_roundMap_pos {o : Manifold.Orientation (𝓡∂ 2) Pants} (ho : o = eSurface.orientation)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e)
    (hpres : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o e)
    (p : Circle × Icc (0 : ℝ) 1) (h0 : 0 < (p.2 : ℝ)) (h1 : (p.2 : ℝ) < 1) :
    ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt (roundMap e) D (((2 - p.2 : ℝ) : ℂ) * p.1) ∧
      0 < ((starRingEnd ℂ) (D 1) * D Complex.I).im := by
  subst ho
  let P : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ := PlanarDomain.planeOrientation
  obtain ⟨B, hBpres, hBsm, hBe⟩ : ∃ B : Circle × Icc (0 : ℝ) 1 → ℂ,
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves P B ∧
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ B ∧
      ∀ q : Circle × Icc (0 : ℝ) 1, B q = ((2 - q.2 : ℝ) : ℂ) * q.1 :=
    ⟨_, Twist.preserves_band 0 one_pos one_lt_two, Twist.contMDiff_band 0 1 2, fun q => by
      first
      | (simp [Twist.band, Complex.real_smul]; norm_num)
      | rfl⟩
  have hcomp : roundMap e ∘ B = Subtype.val ∘ e := funext fun q => by
    rw [comp_apply, hBe, roundMap_mul, comp_apply]
  obtain ⟨Φ, hΦ, hEq⟩ := AnnulusExtension.isLocalDiffeomorphAt_of_isInteriorPoint hBsm
    (AnnulusExtension.isInteriorPoint_annulus h0 h1)
    (AnnulusExtension.bijective_mfderiv_of_preserves hBpres p)
  have hy : B p = ((2 - p.2 : ℝ) : ℂ) * p.1 := hBe p
  have hev : roundMap e =ᶠ[𝓝 (B p)] (Subtype.val ∘ e) ∘ Φ.symm := by
    have hp : B p ∈ Φ.target := by
      rw [show B p = Φ p from hEq hΦ]
      exact Φ.map_source' hΦ
    filter_upwards [Φ.open_target.mem_nhds hp] with y hy'
    have hs : Φ.symm y ∈ Φ.source := Φ.map_target' hy'
    have e1 : B (Φ.symm y) = y := (hEq hs).trans (Φ.right_inv' hy')
    rw [comp_apply, ← hcomp, comp_apply, e1]
  have hve : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ (Subtype.val ∘ e) :=
    pants.contMDiff_val.comp hsm
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (roundMap e) (B p) := by
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ hev
    have hp : B p ∈ Φ.target := by
      rw [show B p = Φ p from hEq hΦ]
      exact Φ.map_source' hΦ
    exact (hve.mdifferentiableAt (by simp)).comp _
      ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hp)).mdifferentiableAt (by simp))
  have hval : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).PreservesAt
      P (roundMap e ∘ B) p := by
    rw [hcomp]
    refine Manifold.Orientation.PreservesAt.comp ?_ (hpres p)
      (pants.contMDiff_val.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp))
    exact Manifold.Orientation.preserves_comap P (Subtype.val : Pants → ℂ)
      (pants.contMDiff_val.of_le (by simp)) pants.bijective_mfderiv_val (e p)
  have hmain : P.PreservesAt P (roundMap e) (B p) :=
    (hBpres p).of_comp_right hval hd (hBsm.mdifferentiableAt (by simp))
  have hfd : DifferentiableAt ℝ (roundMap e) (B p) := hd.differentiableAt
  refine ⟨fderiv ℝ (roundMap e) (B p), hy ▸ hfd.hasFDerivAt, ?_⟩
  have hdet : ∀ f : Fin 2 → ℂ, Complex.basisOneI.det f = ((starRingEnd ℂ) (f 0) * f 1).im :=
    fun f => by
      rw [Module.Basis.det_apply, Matrix.det_fin_two]
      simp [Module.Basis.toMatrix_apply] <;> ring
  generalize roundMap e = G at hmain
  generalize B p = y at hmain ⊢
  set L : ℂ →L[ℝ] ℂ := fderiv ℝ G y
  have hL : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G y = L := mfderiv_eq_fderiv
  set d := Complex.basisOneI.det fun i => L (Complex.basisOneI i) with hddef
  have hd0 : d = ((starRingEnd ℂ) (L 1) * L Complex.I).im := by
    rw [hddef, hdet]
    simp
  rw [← hd0]
  rcases lt_trichotomy d 0 with h | h | h
  · refine absurd (Manifold.Orientation.preservesAt_neg_of_basis_det_neg (f := G) (x := y)
      Complex.finrank_real_complex Complex.finrank_real_complex Complex.basisOneI Complex.basisOneI
      (by first | rfl | exact Module.Basis.orientation_reindex _ _
                | exact (Module.Basis.orientation_reindex _ _).symm)
      (by first | rfl | exact Module.Basis.orientation_reindex _ _
                | exact (Module.Basis.orientation_reindex _ _).symm) ?_)
      hmain.not_neg
    rw [hL]
    exact h
  · exfalso
    obtain ⟨A, hA, -⟩ := hmain
    exact (isUnit_iff_ne_zero.1 (Complex.basisOneI.isUnit_det (Complex.basisOneI.map A))) (by
      rw [← h, hddef]
      refine congrArg _ (funext fun i => ?_)
      rw [← hL]
      exact hA _)
  · exact h

/-- The winding of the circle of the band at height `2 - r` about a point. -/
def turns (e : Circle × Icc (0 : ℝ) 1 → Pants) (r : ℝ) (w : ℂ) : ℤ :=
  Circle.winding (fun y => dir (roundMap e y - w)) 0 r

theorem continuousOn_dir_roundMap (he : Continuous e) {w : ℂ} {s : Set ℂ} (h0 : (0 : ℂ) ∉ s)
    (hw : ∀ y ∈ s, roundMap e y ≠ w) : ContinuousOn (fun y => dir (roundMap e y - w)) s :=
  Jordan.continuousOn_dir.comp
    (((continuousOn_roundMap he).mono fun _ hy hy0 => h0 (hy0 ▸ hy)).sub continuousOn_const)
    fun y hy => sub_ne_zero.2 (hw y hy)

/-- The winding is constant on a connected set away from the circle. -/
theorem turns_eq_of_isPreconnected (he : Continuous e) {r : ℝ} (hr : 0 < r) {C : Set ℂ}
    (hC : IsPreconnected C) (hdisj : ∀ w ∈ C, w ∉ roundMap e '' sphere 0 r) {a b : ℂ}
    (ha : a ∈ C) (hb : b ∈ C) : turns e r a = turns e r b := by
  have h0 : (0 : ℂ) ∉ sphere (0 : ℂ) r := by simp [hr.ne]
  have hclosed : IsClosed (roundMap e '' sphere 0 r) :=
    ((isCompact_sphere 0 r).image_of_continuousOn
      ((continuousOn_roundMap he).mono fun y hy hy0 => h0 (hy0 ▸ hy))).isClosed
  have hloc : ∀ w ∈ C, ∀ᶠ w' in 𝓝 w, turns e r w' = turns e r w := by
    intro w hw
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl w (hdisj w hw)
    filter_upwards [ball_mem_nhds w hε] with w' hw'
    have hc : ∀ v ∈ ball w ε, ContinuousOn (fun y => dir (roundMap e y - v)) (sphere 0 r) :=
      fun v hv => continuousOn_dir_roundMap he h0 fun y hy h => hball hv ⟨y, hy, h⟩
    rw [turns, turns, Circle.winding_eq_degree hr.le (hc w' hw'),
      Circle.winding_eq_degree hr.le (hc w (mem_ball_self hε))]
    refine Circle.degree_eq_of_homotopic ⟨{
      toFun := fun x => dir (roundMap e ((0 : ℂ) + r * x.2) -
        (w' + ((x.1 : ℝ) : ℂ) * (w - w')))
      continuous_toFun := ?_
      map_zero_left := fun u => by simp
      map_one_left := fun u => by simp }⟩
    refine Jordan.continuousOn_dir.comp_continuous ((((continuousOn_roundMap he)).comp_continuous
      (by fun_prop) fun x => ?_).sub (by fun_prop)) fun x => sub_ne_zero.2 fun h => ?_
    · exact fun h => h0 (by
      have hmem := Circle.add_mul_mem_sphere (p := (0 : ℂ)) hr.le x.2
      rwa [mem_singleton_iff.1 h] at hmem)
    · refine hball (a := w' + ((x.1 : ℝ) : ℂ) * (w - w')) ?_
        ⟨_, Circle.add_mul_mem_sphere hr.le x.2, h⟩
      have := (convex_ball w ε).add_smul_sub_mem hw' (mem_ball_self hε) x.1.2
      simpa [Complex.real_smul] using this
  have hcont : ContinuousOn (turns e r) C := fun w hw =>
    continuousWithinAt_const.congr_of_eventuallyEq ((hloc w hw).filter_mono nhdsWithin_le_nhds)
      rfl
  exact hC.constant_of_mapsTo (T := (univ : Set ℤ)) (isDiscrete_univ_iff.2 inferInstance) hcont
    (mapsTo_univ _ _) ha hb

/-- The winding about a point off a closed annulus of heights is the same at both ends. -/
theorem turns_eq_of_annulus (he : Continuous e) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) {w : ℂ}
    (hw : ∀ y : ℂ, r ≤ ‖y‖ → ‖y‖ ≤ s → roundMap e y ≠ w) : turns e r w = turns e s w :=
  Circle.winding_eq_of_continuousOn_annulus hr.le hrs
    (continuousOn_dir_roundMap he (fun h => h.2 (mem_ball_self hr)) fun y hy =>
      hw y (by simpa using hy.2) (by simpa using hy.1))

/-- Across an embedded circle of the band the winding jumps by one. -/
theorem turns_jump (hinj : Injective e) (he : Continuous e)
    {o : Manifold.Orientation (𝓡∂ 2) Pants} (ho : o = eSurface.orientation)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e)
    (hpres : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o e) :
    turns e (19 / 12) (e (1, ⟨1 / 2, by norm_num, by norm_num⟩)) =
      turns e (17 / 12) (e (1, ⟨1 / 2, by norm_num, by norm_num⟩)) + 1 := by
  set p : Circle × Icc (0 : ℝ) 1 := (1, ⟨1 / 2, by norm_num, by norm_num⟩) with hp
  set y₀ : ℂ := ((2 - p.2 : ℝ) : ℂ) * p.1 with hy₀
  have hy₀' : y₀ = (3 / 2 : ℝ) := by simp [hy₀, hp]; norm_num
  have hn₀ : ‖y₀‖ = 3 / 2 := by simp [hy₀']
  have hq : roundMap e y₀ = e p := roundMap_mul p
  have hone : ∀ y : ℂ, 1 ≤ ‖y‖ → ‖y‖ ≤ 2 → roundMap e y = e p → y = y₀ := by
    intro y h1 h2 h
    have := hinj (Subtype.ext (h : ((e _ : Pants) : ℂ) = e p))
    have hd : dir y = 1 := congrArg Prod.fst this
    have ht : 2 - ‖y‖ = 1 / 2 := by
      have := congrArg (fun q : Circle × Icc (0 : ℝ) 1 => (q.2 : ℝ)) this
      simpa [hp, projIcc_of_mem zero_le_one
        (show 2 - ‖y‖ ∈ Icc (0 : ℝ) 1 by constructor <;> linarith)] using this
    rw [hy₀', ← Jordan.norm_mul_dir (z := y) (norm_pos_iff.1 (by linarith)), hd,
      show ‖y‖ = 3 / 2 by linarith, Circle.coe_one, mul_one]
  obtain ⟨D, hD, hDpos⟩ := det_roundMap_pos ho hsm hpres p (by norm_num [hp]) (by norm_num [hp])
  obtain ⟨δ, hδ, hwind⟩ := exists_winding_eq_one hD
    (Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds
      (show y₀ ≠ 0 from norm_pos_iff.1 (by linarith))) fun y hy =>
        (continuousOn_roundMap he).continuousAt (isOpen_compl_singleton.mem_nhds hy)) hDpos
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ, 0 < ρ ∧ ρ < min δ (1 / 24) :=
    ⟨min δ (1 / 24) / 2, by positivity, half_lt_self (by positivity)⟩
  rw [lt_min_iff] at hρ
  let g : ℂ → Circle := fun y => dir (roundMap e y - e p)
  have hg : ContinuousOn g ((closedBall 0 (19 / 12) \ ball 0 (17 / 12)) \ {y₀}) :=
    continuousOn_dir_roundMap he (fun h => h.1.2 (mem_ball_self (by norm_num))) fun y hy h => by
      have h1 : 17 / 12 ≤ ‖y‖ := by simpa using hy.1.2
      have h2 : ‖y‖ ≤ 19 / 12 := by simpa using hy.1.1
      exact hy.2 (hone y (by linarith) (by linarith) h)
  have hd : ∀ {s : Set ℂ}, (0 : ℂ) ∉ s → ContinuousOn (fun z => dir (z - 0)) s := fun hs =>
    (Circle.continuousOn_dir_sub 0).mono fun z hz hz0 => hs (hz0 ▸ hz)
  set b := Circle.winding g 0 (17 / 12)
  have hs17 : sphere (0 : ℂ) (17 / 12) ⊆ (closedBall 0 (19 / 12) \ ball 0 (17 / 12)) \ {y₀} :=
    fun y hy => by
      rw [mem_sphere_zero_iff_norm] at hy
      exact ⟨by simp [hy]; norm_num, fun h => by
        rw [mem_singleton_iff.1 h, hn₀] at hy
        norm_num at hy⟩
  have hs19 : sphere (0 : ℂ) (19 / 12) ⊆ (closedBall 0 (19 / 12) \ ball 0 (17 / 12)) \ {y₀} :=
    fun y hy => by
      rw [mem_sphere_zero_iff_norm] at hy
      exact ⟨by simp [hy]; norm_num, fun h => by
        rw [mem_singleton_iff.1 h, hn₀] at hy
        norm_num at hy⟩
  set h : ℂ → Circle := fun z => g z * dir (z - 0) ^ (-b)
  have h0 : Circle.winding h 0 (17 / 12) = 0 := by
    rw [Circle.winding_mul_zpow (by norm_num) (hg.mono hs17) (hd (by simp; norm_num)) (-b),
      Circle.winding_dir_sub_of_mem_ball (mem_ball_self (by norm_num))]
    ring
  obtain ⟨G, hG, hGh⟩ := Circle.exists_extension_disc (by norm_num : (0 : ℝ) < 17 / 12)
    (g := h)
    ((hg.mono hs17).mul ((continuous_zpow (-b)).comp_continuousOn (hd (by simp; norm_num))))
    h0
  have hsphere : sphere y₀ ρ ⊆ (closedBall 0 (19 / 12) \ ball 0 (17 / 12)) \ {y₀} := fun y hy => by
    have h1 := abs_norm_sub_norm_le y y₀
    rw [← dist_eq_norm, mem_sphere.1 hy, hn₀, abs_le] at h1
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, ne_of_mem_sphere hy hρ0.ne'⟩
  have hGc : ContinuousOn G (closedBall 0 (19 / 12) \ ({y₀} : Finset ℂ)) := by
    classical
    have e1 : closedBall (0 : ℂ) (19 / 12) \ ({y₀} : Finset ℂ) ⊆
        closedBall 0 (17 / 12) ∪ ((closedBall 0 (19 / 12) \ ball 0 (17 / 12)) \ {y₀}) := fun y hy =>
      if hb : y ∈ ball (0 : ℂ) (17 / 12) then Or.inl (ball_subset_closedBall hb)
      else Or.inr ⟨⟨hy.1, hb⟩, by simpa using hy.2⟩
    refine ContinuousOn.mono ?_ e1
    have hh : ContinuousOn G ((closedBall 0 (19 / 12) \ ball 0 (17 / 12)) \ {y₀}) :=
      (hg.mul ((continuous_zpow (-b)).comp_continuousOn
        (hd fun h => h.1.2 (mem_ball_self (by norm_num))))).congr fun y hy => hGh hy.1.2
    intro y hy
    rcases em (y ∈ closedBall (0 : ℂ) (17 / 12)) with hc | hc
    · refine continuousWithinAt_union.2 ⟨hG y hc, ?_⟩
      by_cases hb : y ∈ ball (0 : ℂ) (17 / 12)
      · exact ((hG.continuousAt (closedBall_mem_nhds_of_mem hb))).continuousWithinAt
      · exact hh y ⟨⟨closedBall_subset_closedBall (by norm_num) hc, hb⟩, fun h => by
          rw [mem_singleton_iff.1 h, mem_closedBall_zero_iff, hn₀] at hc
          norm_num at hc⟩
    · refine (hh y (hy.resolve_left hc)).mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin.2 ⟨(closedBall 0 (17 / 12))ᶜ, isClosed_closedBall.isOpen_compl, hc,
        fun z hz => hz.2.resolve_left hz.1⟩
  have hsum := Circle.winding_eq_sum {y₀} (q := 0) (R := 19 / 12) (ρ := fun _ => ρ) (by norm_num)
    hGc (fun _ _ => hρ0) (fun q hq => by
      rw [Finset.mem_singleton] at hq
      subst hq
      exact closedBall_subset_ball' (by rw [dist_zero_right, hn₀]; linarith))
    (fun q hq q' hq' _ => by simp_all)
  rw [Finset.sum_singleton,
    Circle.winding_congr (by norm_num) fun y hy => hGh fun hb => by
      rw [mem_sphere_zero_iff_norm] at hy
      rw [mem_ball_zero_iff, hy] at hb
      norm_num at hb,
    Circle.winding_mul_zpow (by norm_num) (hg.mono hs19) (hd (by simp; norm_num)) (-b),
    Circle.winding_dir_sub_of_mem_ball (mem_ball_self (by norm_num)),
    Circle.winding_congr hρ0.le fun y hy => hGh (hsphere hy).1.2,
    Circle.winding_mul_zpow hρ0.le (hg.mono hsphere)
      (hd fun h => (hsphere h).1.2 (mem_ball_self (by norm_num))) (-b),
    Circle.winding_dir_sub_of_notMem hρ0.le (by
      rw [mem_closedBall, dist_zero_left, hn₀]
      linarith)] at hsum
  have hw := hwind ρ ⟨hρ0, hρ.1⟩
  rw [hq] at hw
  change Circle.winding g 0 (19 / 12) = b + 1
  change Circle.winding g y₀ ρ = 1 at hw
  linarith

/-- The angle seen from the centre of the left hole changes across a twisted band by the winding
of the band about it. -/
theorem shift_band (he : Continuous e) {f : Pants ≃ₜ Pants}
    (hfe : ∀ p, f (e p) = e (AnnulusTwist.twist 1 p)) (F : C(Pants, ℝ))
    (hF : ∀ x, Circle.exp (F x) = dir ((f x : ℂ) + 1) / dir ((x : ℂ) + 1)) :
    F (e (1, 1)) - F (e (1, 0)) = turns e (3 / 2) (-1) * (2 * Real.pi) := by
  let J : C(unitInterval × ℝ, Circle) := ⟨fun x => dir ((e (Circle.exp x.2, x.1) : ℂ) + 1),
    Jordan.continuousOn_dir.comp_continuous ((continuous_subtype_val.comp
      (he.comp (by fun_prop))).add continuous_const) fun _ => add_one_ne_zero _⟩
  obtain ⟨A, hA⟩ := Circle.exists_lift
    ⟨fun u => dir ((e (u, 0) : ℂ) + 1), Jordan.continuousOn_dir.comp_continuous
      ((continuous_subtype_val.comp (he.comp (by fun_prop))).add continuous_const)
      fun _ => add_one_ne_zero _⟩
  have J0 : ∀ θ, J (0, θ) = Circle.exp (A θ) := fun θ => (hA θ).symm
  let L := Circle.isCoveringMap_exp.liftHomotopy J A J0
  have hL : ∀ x, Circle.exp (L x) = J x :=
    fun x => congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts J A J0) x
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (A := unitInterval × ℝ)
    (F := fun x => L (x.1, x.2 + 2 * Real.pi)) (G := fun x => L x) (by fun_prop) (by fun_prop)
    fun x => by
      rw [hL, hL]
      simp [J]
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hround : ∀ u : Circle, roundMap e ((0 : ℂ) + (3 / 2 : ℝ) * u) = e (u, half) := fun u => by
    rw [← roundMap_mul (e := e) (u, half), zero_add]
    congr 2
    norm_num [half]
  have hdeg : turns e (3 / 2) (-1) = m := by
    have hc : ContinuousOn (fun y => dir (roundMap e y - -1)) (sphere (0 : ℂ) (3 / 2)) :=
      continuousOn_dir_roundMap he (by simp; norm_num) fun y _ h =>
        add_one_ne_zero (e (dir y, projIcc 0 1 zero_le_one (2 - ‖y‖))) (by
          rw [show ((e (dir y, projIcc 0 1 zero_le_one (2 - ‖y‖)) : Pants) : ℂ) = -1 from h]
          norm_num)
    rw [turns, Circle.winding_eq_degree (by norm_num) hc]
    refine Circle.degree_eq_of_lift (F := fun θ => L (half, θ)) (by fun_prop) (fun θ => ?_)
      (t := 0) (hm (half, 0))
    rw [hL]
    change dir ((e (Circle.exp θ, half) : ℂ) + 1) =
      dir (roundMap e ((0 : ℂ) + (3 / 2 : ℝ) * Circle.exp θ) - -1)
    rw [hround, sub_neg_eq_add]
  let ρ : unitInterval → ℝ := fun s => 2 * Real.pi * AnnulusTwist.profile s
  have hρc : Continuous ρ := by
    have := AnnulusTwist.contDiff_profile.continuous
    fun_prop
  obtain ⟨k, hk⟩ := Circle.exists_int_of_exp_eq (A := unitInterval)
    (F := fun s => F (e (1, s))) (G := fun s => L (s, ρ s) - L (s, 0)) (by fun_prop) (by fun_prop)
    fun s => by
      rw [hF, hfe, AnnulusTwist.twist_apply, Circle.exp_sub, hL, hL]
      simp [J, ρ]
  have h0 : ρ 0 = 0 := by simp [ρ, AnnulusTwist.profile_of_le]
  have h1 : ρ 1 = 0 + 2 * Real.pi := by simp [ρ, AnnulusTwist.profile_of_ge (t := 1) (by norm_num)]
  rw [hk 1, hk 0, h0, h1, hm (1, 0), hdeg]
  ring

/-- A point of the band between the heights `1/3` and `2/3` is moved by the twist. -/
theorem band_notMem_boundary (hinj : Injective e) {f : Pants ≃ₜ Pants}
    (hfix : f ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants))
    (hfe : ∀ p, f (e p) = e (AnnulusTwist.twist 1 p)) {p : Circle × Icc (0 : ℝ) 1}
    (h0 : 1 / 3 < (p.2 : ℝ)) (h1 : (p.2 : ℝ) < 2 / 3) : e p ∉ (𝓡∂ 2).boundary Pants := by
  intro hb
  have h := hinj ((hfe p).symm.trans (hfix _ hb))
  have hu := congrArg Prod.fst h
  rw [AnnulusTwist.twist_apply] at hu
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (mul_eq_left.1 hu)
  have hpos : 0 < AnnulusTwist.profile p.2 :=
    Real.smoothTransition.pos_of_pos (by linarith)
  have hlt : AnnulusTwist.profile p.2 < 1 :=
    Real.smoothTransition.lt_one_of_lt_one (by linarith)
  have hmp : (m : ℝ) = AnnulusTwist.profile p.2 :=
    mul_right_cancel₀ (b := 2 * Real.pi) (by positivity) (by linarith)
  have h2 : (0 : ℝ) < m := hmp ▸ hpos
  have h3 : (m : ℝ) < 1 := hmp ▸ hlt
  norm_cast at h2 h3
  omega

/-- The winding about a point far away is zero. -/
theorem turns_far (he : Continuous e) {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : 2 < ‖w‖) :
    turns e r w = 0 := by
  have hb : ∀ (s : unitInterval) (y : ℂ), ((s : ℝ) : ℂ) * roundMap e y - w ≠ 0 := fun s y h => by
    have h2 : ‖roundMap e y‖ ≤ 2 := mem_closedBall_zero_iff.1
      (carrier_eq.subset (e (dir y, projIcc 0 1 zero_le_one (2 - ‖y‖))).2).1
    have hn := congrArg norm (sub_eq_zero.1 h)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg s.2.1] at hn
    nlinarith [s.2.2, norm_nonneg (roundMap e y)]
  have h0 : (0 : ℂ) ∉ sphere (0 : ℂ) r := by simp [hr.ne]
  have hc : ContinuousOn (fun y => dir (roundMap e y - w)) (sphere 0 r) :=
    continuousOn_dir_roundMap he h0 fun y _ h => hb 1 y (by simp [h])
  rw [turns, Circle.winding_eq_degree hr.le hc, ← Circle.degree_const (dir (0 - w))]
  refine Circle.degree_eq_of_homotopic ⟨{
    toFun := fun x => dir (((1 - x.1 : ℝ) : ℂ) * roundMap e ((0 : ℂ) + r * x.2) - w)
    continuous_toFun := ?_
    map_zero_left := fun u => by simp
    map_one_left := fun u => by simp }⟩
  refine Jordan.continuousOn_dir.comp_continuous ((Continuous.mul (by fun_prop)
    ((continuousOn_roundMap he).comp_continuous (by fun_prop) fun x => ?_)).sub continuous_const)
    fun x => hb (unitInterval.symm x.1) _
  exact fun h => h0 (by
    have hmem := Circle.add_mul_mem_sphere (p := (0 : ℂ)) hr.le x.2
    rwa [mem_singleton_iff.1 h] at hmem)

/-- The circle of radius `2 - t` runs through the band at height `t`. -/
theorem mem_image_sphere {w : ℂ} {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2)
    (hw : w ∈ roundMap e '' sphere 0 r) :
    ∃ p : Circle × Icc (0 : ℝ) 1, (p.2 : ℝ) = 2 - r ∧ (e p : ℂ) = w := by
  obtain ⟨y, hy, rfl⟩ := hw
  rw [mem_sphere_zero_iff_norm] at hy
  refine ⟨(dir y, projIcc 0 1 zero_le_one (2 - ‖y‖)), ?_, rfl⟩
  rw [hy, projIcc_of_mem zero_le_one ⟨by linarith [hr.2], by linarith [hr.1]⟩]

/-- A right-handed twist has a shift which is not negative: it is `2π n²`, where `n` is the
winding of its curve about the centre of the left hole. -/
theorem nonneg_of_twist {o : Manifold.Orientation (𝓡∂ 2) Pants} (ho : o = eSurface.orientation)
    (hemb : Topology.IsEmbedding e) (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e)
    (hpres : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o e)
    {f : Pants ≃ₜ Pants} (hfix : f ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants))
    (hfe : ∀ p, f (e p) = e (AnnulusTwist.twist 1 p)) (hfo : ∀ x, x ∉ range e → f x = x)
    {v : ℝ} (hv : IsShift f v) : 0 ≤ v := by
  classical
  obtain ⟨F, hF, rfl⟩ := hv
  have := preconnectedSpace_pants
  have : Nonempty Pants := ⟨lift outerPoint⟩
  have he := hemb.continuous
  have hinj := hemb.injective
  have hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) e p) := fun p =>
    AnnulusExtension.bijective_mfderiv_of_preserves hpres p
  let Ω : ℂ → ℤ := turns e (3 / 2)
  let n : ℤ := Ω (-1)
  let loop : Set ℂ := roundMap e '' sphere 0 (3 / 2)
  let t12 : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hcircle : IsPreconnected (univ : Set Circle) :=
    (Circle.exp_surjective.range_eq) ▸ isPreconnected_range Circle.exp.continuous
  have hproj : ∀ (c : Set ℝ), IsPreconnected c → c ⊆ Icc 0 1 →
      IsPreconnected {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) ∈ c} := fun c hc hsub => by
    have e1 : {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) ∈ c} =
        univ ×ˢ (Subtype.val ⁻¹' c : Set (Icc (0 : ℝ) 1)) := by ext p; simp
    rw [e1]
    refine hcircle.prod ?_
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hsub]
    exact hc
  have hconst : ∀ {r : ℝ}, r ∈ Icc (1 : ℝ) 2 → ∀ (P : Set (Circle × Icc (0 : ℝ) 1)),
      IsPreconnected P → (∀ p ∈ P, (p.2 : ℝ) ≠ 2 - r) → ∀ p ∈ P, ∀ q ∈ P,
        turns e r (e p) = turns e r (e q) := fun {r} hr P hP hne p hp q hq =>
    turns_eq_of_isPreconnected he (by linarith [hr.1])
      (hP.image (fun p => (e p : ℂ)) (continuous_subtype_val.comp he).continuousOn)
      (by
        rintro _ ⟨a, ha, rfl⟩ h
        obtain ⟨b, hb, hba⟩ := mem_image_sphere hr h
        exact hne a ha (hinj (Subtype.ext hba) ▸ hb))
      (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
  have hlow : ∀ p : Circle × Icc (0 : ℝ) 1, (p.2 : ℝ) < 1 / 2 →
      Ω (e p) = turns e (17 / 12) (e (1, t12)) := by
    intro p hp
    have hA : (5 / 12 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    rw [show Ω (e p) = Ω (e (1, ⟨_, hA⟩)) from hconst (by norm_num) _
      (hproj (Ico 0 (1 / 2)) isPreconnected_Ico fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
      (fun q hq => by linarith [hq.2]) p ⟨p.2.2.1, hp⟩ _ (by norm_num)]
    refine ((turns_eq_of_annulus he (r := 17 / 12) (s := 3 / 2) (by norm_num) (by norm_num)
      fun y h1 h2 h => ?_).symm.trans ?_)
    · obtain ⟨q, hq, hqp⟩ := mem_image_sphere (r := ‖y‖) ⟨by linarith, by linarith⟩
        ⟨y, by simp, h⟩
      rw [hinj (Subtype.ext hqp)] at hq
      norm_num at hq
      linarith
    · exact hconst (by norm_num) _ (hproj (Icc (5 / 12) (1 / 2)) isPreconnected_Icc fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩) (fun q hq => by linarith [hq.2]) _
        (by norm_num) _ (by norm_num [t12])
  have hhigh : ∀ p : Circle × Icc (0 : ℝ) 1, 1 / 2 < (p.2 : ℝ) →
      Ω (e p) = turns e (19 / 12) (e (1, t12)) := by
    intro p hp
    have hA : (7 / 12 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    rw [show Ω (e p) = Ω (e (1, ⟨_, hA⟩)) from hconst (by norm_num) _
      (hproj (Ioc (1 / 2) 1) isPreconnected_Ioc fun t ht => ⟨by linarith [ht.1], ht.2⟩)
      (fun q hq => by linarith [hq.1]) p ⟨hp, p.2.2.2⟩ _ (by norm_num)]
    refine ((turns_eq_of_annulus he (r := 3 / 2) (s := 19 / 12) (by norm_num) (by norm_num)
      fun y h1 h2 h => ?_).trans ?_)
    · obtain ⟨q, hq, hqp⟩ := mem_image_sphere (r := ‖y‖) ⟨by linarith, by linarith⟩
        ⟨y, by simp, h⟩
      rw [hinj (Subtype.ext hqp)] at hq
      norm_num at hq
      linarith
    · exact hconst (by norm_num) _ (hproj (Icc (1 / 2) (7 / 12)) isPreconnected_Icc fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩) (fun q hq => by linarith [hq.1]) _
        (by norm_num) _ (by norm_num [t12])
  have hjump := turns_jump hinj he ho hsm hpres
  -- `F - 2π n Ω` off the twisted part of the band
  let D : Pants → ℝ := fun x => F x - n * Ω x * (2 * Real.pi)
  let K : ℝ := D (e (1, 0))
  have hfp : ∀ p : Circle × Icc (0 : ℝ) 1, ((p.2 : ℝ) ≤ 1 / 3 ∨ 2 / 3 ≤ (p.2 : ℝ)) →
      Circle.exp (F (e p)) = 1 := fun p hp => by
    rw [hF, hfe, AnnulusTwist.twist_apply]
    rcases hp with h | h
    · simp [AnnulusTwist.profile_of_le h]
    · simp [AnnulusTwist.profile_of_ge h]
  have hFconst : ∀ c : Set ℝ, IsPreconnected c → c ⊆ Icc 0 1 →
      (∀ t ∈ c, t ≤ 1 / 3 ∨ 2 / 3 ≤ t) → ∀ p q : Circle × Icc (0 : ℝ) 1,
      (p.2 : ℝ) ∈ c → (q.2 : ℝ) ∈ c → F (e p) = F (e q) := fun c hc hsub hout p q hp hq => by
    have : PreconnectedSpace {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) ∈ c} :=
      Subtype.preconnectedSpace (hproj c hc hsub)
    have := Circle.eq_of_exp_eq (A := {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) ∈ c})
      (F := fun a => F (e a)) (G := fun _ => F (e q)) (by fun_prop) continuous_const
      (fun a => (hfp a (hout _ a.2)).trans (hfp q (hout _ hq)).symm) ⟨q, hq⟩ rfl
    exact congrFun this ⟨p, hp⟩
  have hband : ∀ p : Circle × Icc (0 : ℝ) 1, ((p.2 : ℝ) ≤ 1 / 3 ∨ 2 / 3 ≤ (p.2 : ℝ)) →
      D (e p) = K := by
    rintro p (hp | hp)
    · simp only [D, K, hlow p (by linarith), hlow (1, 0) (by norm_num)]
      rw [hFconst (Icc 0 (1 / 3)) isPreconnected_Icc (Icc_subset_Icc le_rfl (by norm_num))
        (fun t ht => Or.inl ht.2) p (1, 0) ⟨p.2.2.1, hp⟩ (by norm_num)]
    · simp only [D, K, hhigh p (by linarith), hlow (1, 0) (by norm_num), hjump, t12]
      rw [hFconst (Icc (2 / 3) 1) isPreconnected_Icc (Icc_subset_Icc (by norm_num) le_rfl)
        (fun t ht => Or.inr ht.1) p (1, 1) ⟨hp, p.2.2.2⟩ (by norm_num)]
      have := shift_band he hfe F hF
      change _ = ((n : ℤ) : ℝ) * (2 * Real.pi) at this
      push_cast
      linarith
  let M : Set Pants := e '' {p | 1 / 3 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 / 3}
  let D' : Pants → ℝ := fun x => if x ∈ M then K else D x
  have hexp : ∀ x ∉ M, Circle.exp (F x) = 1 := fun x hx => by
    by_cases hr : x ∈ range e
    · obtain ⟨p, rfl⟩ := hr
      refine hfp p ?_
      by_contra h
      push Not at h
      exact hx ⟨p, ⟨h.1.le, h.2.le⟩, rfl⟩
    · simp [hF, hfo x hr]
  have hK : Circle.exp K = 1 := by
    simp only [K, D, Circle.exp_sub, hfp (1, 0) (by norm_num)]
    rw [one_div, inv_eq_one, Circle.exp_eq_one]
    exact ⟨n * Ω (e (1, 0)), by push_cast; ring⟩
  have hexp' : ∀ x, Circle.exp (D' x) = 1 := fun x => by
    simp only [D']
    split_ifs with h
    · exact hK
    · simp only [D, Circle.exp_sub, hexp x h]
      rw [one_div, inv_eq_one, Circle.exp_eq_one]
      exact ⟨n * Ω x, by push_cast; ring⟩
  have hD' : Continuous D' := by
    let W : Set (Circle × Icc (0 : ℝ) 1) := {p | 1 / 6 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 5 / 6}
    have hW : IsOpen W :=
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    have hopen : IsOpen (e '' W) := isOpen_image_annulus_band hsm hbij hW
      fun p hp => ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have hcl : IsClosed (range e) := (isCompact_range he).isClosed
    rw [← continuousOn_univ, show (univ : Set Pants) = range e ∪ (e '' W)ᶜ from
      (eq_univ_of_forall fun x => (em (x ∈ e '' W)).imp (image_subset_range e W ·) id).symm]
    refine ContinuousOn.union_of_isClosed (continuousOn_const (c := K) |>.congr ?_) ?_ hcl
      hopen.isClosed_compl
    · rintro _ ⟨p, rfl⟩
      simp only [D']
      split_ifs with h
      · rfl
      · refine hband p ?_
        by_contra h'
        push Not at h'
        exact h ⟨p, ⟨h'.1.le, h'.2.le⟩, rfl⟩
    · have hnotM : ∀ x ∈ (e '' W)ᶜ, x ∉ M ∧ (x : ℂ) ∉ loop := fun x hx => by
        refine ⟨fun ⟨p, hp, hpx⟩ => hx ⟨p, ⟨by linarith [hp.1], by linarith [hp.2]⟩, hpx⟩,
          fun hl => ?_⟩
        obtain ⟨q, hq, hqx⟩ := mem_image_sphere (by norm_num) hl
        exact hx ⟨q, ⟨by linarith, by linarith⟩, Subtype.ext hqx⟩
      have hclosed : IsClosed loop :=
        ((isCompact_sphere 0 _).image_of_continuousOn ((continuousOn_roundMap he).mono
          fun y hy hy0 => by rw [mem_singleton_iff.1 hy0] at hy; norm_num at hy)).isClosed
      refine ContinuousOn.congr (f := D) (fun x hx => ?_) fun x hx => if_neg (hnotM x hx).1
      refine (F.continuous.continuousAt.sub ?_).continuousWithinAt
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl _ (hnotM x hx).2
      refine (continuousAt_const (y := n * Ω x * (2 * Real.pi))).congr ?_
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        (ball_mem_nhds (x : ℂ) hε)] with y hy
      rw [show Ω y = Ω x from turns_eq_of_isPreconnected he (by norm_num)
        (convex_ball (x : ℂ) ε).isPreconnected (fun w hw => hball hw) hy (mem_ball_self hε)]
  have hall : ∀ x, D' x = K := fun x => congrFun (Circle.eq_of_exp_eq hD' continuous_const
    (fun y => (hexp' y).trans hK.symm) (e (1, 0)) (by
      simp only [D']
      split_ifs <;> rfl)) x
  have hfixed : ∀ v ∈ vertices 2 pantsHoles, D (lift v) = K ∧
      lift v ∉ e '' {p | (p.2 : ℝ) = 1 / 2} := by
    intro v hv
    have hb := lift_vertex_mem_boundary hv
    refine ⟨?_, fun ⟨p, hp, hpv⟩ => band_notMem_boundary hinj hfix hfe (p := p)
      (by rw [show (p.2 : ℝ) = 1 / 2 from hp]; norm_num)
      (by rw [show (p.2 : ℝ) = 1 / 2 from hp]; norm_num) (hpv ▸ hb)⟩
    by_cases h : lift v ∈ M
    · obtain ⟨p, hp, hpv⟩ := h
      rw [← hpv]
      refine hband p ?_
      by_contra h'
      push Not at h'
      exact band_notMem_boundary hinj hfix hfe h'.1 h'.2 (hpv ▸ hb)
    · simpa [D', h] using hall (lift v)
  have hout : ∀ v ∈ vertices 2 pantsHoles, v ∉ loop := fun v hv h => by
    obtain ⟨q, hq, hqv⟩ := mem_image_sphere (by norm_num) h
    refine (hfixed v hv).2 ⟨q, show (q.2 : ℝ) = 1 / 2 by rw [hq]; norm_num, Subtype.ext ?_⟩
    rw [hqv, val_lift (vertices_subset hv).1]
  have hL : Ω leftPoint = n := by
    refine turns_eq_of_isPreconnected he (by norm_num)
      (C := segment ℝ (-1 : ℂ) leftPoint) (convex_segment _ _).isPreconnected ?_
      (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
    rintro w ⟨a, b, ha, hb, hab, rfl⟩ hw
    rcases eq_or_lt_of_le (show b ≤ 1 by linarith) with hb1 | hb1
    · refine hout leftPoint (by simp [vertices_eq]) ?_
      rwa [show a = 0 by linarith, hb1, zero_smul, one_smul, zero_add] at hw
    · obtain ⟨q, -, hqw⟩ := mem_image_sphere (by norm_num) hw
      refine (carrier_eq.subset (e q).2).2 (mem_iUnion₂.2 ⟨-1, by simp [pantsHoles], ?_⟩)
      rw [hqw, mem_ball_iff_norm, sub_neg_eq_add, show a • (-1 : ℂ) + b • leftPoint + 1 =
        (((-b / 2 : ℝ)) : ℂ) * Complex.I by
          rw [show a = 1 - b by linarith]; simp [leftPoint, Complex.real_smul]; ring]
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
  have hO : Ω outerPoint = 0 := by
    refine (turns_eq_of_isPreconnected he (by norm_num) (C := segment ℝ outerPoint (-6 * Complex.I))
      (convex_segment _ _).isPreconnected ?_ (left_mem_segment ℝ _ _)
      (right_mem_segment ℝ _ _)).trans
      (turns_far he (by norm_num) (by simp; norm_num))
    rintro w ⟨a, b, ha, hb, hab, rfl⟩ hw
    rcases eq_or_lt_of_le hb with hb1 | hb1
    · refine hout outerPoint (by simp [vertices_eq]) ?_
      rwa [show a = 1 by linarith, ← hb1, zero_smul, one_smul, add_zero] at hw
    · obtain ⟨q, -, hqw⟩ := mem_image_sphere (by norm_num) hw
      have h2 := mem_closedBall_zero_iff.1 (carrier_eq.subset (e q).2).1
      rw [hqw, show a • outerPoint + b • (-6 * Complex.I) = -(((2 + 4 * b : ℝ) : ℂ) * Complex.I) by
        rw [show a = 1 - b by linarith]; simp [outerPoint, Complex.real_smul]; ring,
        norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)] at h2
      linarith
  have e1 := (hfixed leftPoint (by simp [vertices_eq])).1
  have e2 := (hfixed outerPoint (by simp [vertices_eq])).1
  simp only [D, val_lift (vertices_subset (show leftPoint ∈ vertices 2 pantsHoles by
    simp [vertices_eq])).1, hL] at e1
  simp only [D, val_lift (vertices_subset (show outerPoint ∈ vertices 2 pantsHoles by
    simp [vertices_eq])).1, hO] at e2
  push_cast at e1 e2
  nlinarith [mul_nonneg (mul_self_nonneg (n : ℝ)) (mul_nonneg zero_le_two Real.pi_pos.le)]

/-- A right-handed twist of the standard pair of pants has a shift which is not negative. -/
theorem nonneg_of_isDehnTwist {c : Set Pants} {f : diffeoGroup eSurface.orientation (∅ : Set Pants)}
    (h : IsDehnTwist eSurface.orientation ∅ c (QuotientGroup.mk f)) {v : ℝ}
    (hv : IsShift (f : Pants ≃ₜ Pants) v) : 0 ≤ v := by
  obtain ⟨e, g, hemb, hsm, hpres, -, -, hge, hgo, hgf⟩ := h
  exact nonneg_of_twist rfl hemb hsm hpres g.2.1.2 hge hgo (hv.of_mk_eq hgf.symm)

/-- A left-handed twist about any curve of the standard pair of pants has a shift which is not
positive. -/
theorem nonpos_of_isLeftDehnTwist {c : Set Pants}
    {h : homeoGroup eSurface.orientation (∅ : Set Pants)}
    (ht : IsLeftDehnTwist eSurface.orientation c (HomeoMod.mk h)) {v : ℝ}
    (hv : IsShift (h : Pants ≃ₜ Pants) v) : v ≤ 0 := by
  obtain ⟨k, f, f', c₀, hf, hpos, -, hk⟩ := ht
  obtain ⟨u, hu⟩ := exists_isShift k.2.2.1
  obtain ⟨w, hw⟩ := exists_isShift f.2.2.1
  have hconj : IsShift ((k * f * k⁻¹ : homeoGroup eSurface.orientation (∅ : Set Pants)) :
      Pants ≃ₜ Pants) w := by
    have := (hu.mul hw f.2.2.1).mul (hu.inv k.2.2.1) (inv_mem k.2.2.1)
    rwa [add_neg_cancel_comm] at this
  have hvw : v = w := hv.unique (hconj.of_isotopic
    (G := homeoGroup eSurface.orientation (∅ : Set Pants)) (fun _ hx => hx.2.1)
    (HomeoMod.mk_eq_mk_iff.1 hk))
  have hp : 0 ≤ -w := nonneg_of_isDehnTwist (f := f'⁻¹) (v := -w)
    (by rw [QuotientGroup.mk_inv]; exact hpos) (by simpa [hf] using hw.inv f.2.2.1)
  linarith

/-- The turning by `-2π` inside the circle of radius `9/5`, smoothly cut off at radius `19/10`,
has shift `-2π`. -/
theorem isShift_of_turn {g : Pants ≃ₜ Pants}
    (hg : ∀ x : Pants, (g x : ℂ) = Circle.exp (-(2 * Real.pi *
      AnnulusTwist.profile (19 - 10 * ‖(x : ℂ)‖))) * (x : ℂ)) :
    g ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants) ∧ IsShift g (-(2 * Real.pi)) := by
  let θ : ℂ → ℝ := fun z => 2 * Real.pi * AnnulusTwist.profile (19 - 10 * ‖z‖)
  have hin : ∀ z : ℂ, ‖z‖ ≤ 3 / 2 → θ z = 2 * Real.pi := fun z hz => by
    simp [θ, AnnulusTwist.profile_of_ge (t := 19 - 10 * ‖z‖) (by linarith)]
  have hout : ∀ z : ℂ, 19 / 10 ≤ ‖z‖ → θ z = 0 := fun z hz => by
    simp [θ, AnnulusTwist.profile_of_le (t := 19 - 10 * ‖z‖) (by linarith)]
  have hfix : g ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants) := fun x hx => by
    obtain ⟨k, hk⟩ := pants.mem_boundary.1 hx
    refine Subtype.ext ?_
    rw [hg]
    change Circle.exp (-θ x) * (x : ℂ) = x
    fin_cases k
    · rw [hout _ (by simp [pants] at hk; rw [hk]; norm_num)]
      simp
    all_goals
      simp [pants] at hk
      have h1 := norm_sub_norm_le (x : ℂ) (-1)
      have h2 := norm_sub_norm_le (x : ℂ) (1 : ℂ)
      rw [hin _ (by simp at *; linarith)]
      simp
  refine ⟨hfix, ?_⟩
  obtain ⟨v, hv⟩ := exists_isShift hfix
  suffices v = -(2 * Real.pi) by rwa [← this]
  have hsub : segment ℝ leftPoint outerPoint ⊆ pants.carrier :=
    (seams_subset isPantsSeams_standardSeams (by simp [standardSeams])).1
  let A : Set Pants := lift '' segment ℝ leftPoint outerPoint
  have hA : IsPreconnected A :=
    (convex_segment leftPoint outerPoint).isPreconnected.image lift (continuousOn_lift.mono hsub)
  have hbig : ∀ x ∈ A, 1 < ‖(x : ℂ)‖ := by
    rintro _ ⟨z, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    rw [val_lift (hsub ⟨a, b, ha, hb, hab, rfl⟩)]
    by_contra hle
    have h := (sq_le_one_iff₀ (norm_nonneg _)).2 (not_lt.1 hle)
    rw [Complex.sq_norm, Complex.normSq_apply, show a = 1 - b by linarith] at h
    simp [leftPoint, outerPoint] at h
    nlinarith [sq_nonneg (b - 1 / 13)]
  let u : Pants → ℂ := fun x => Circle.exp (θ x) / (x : ℂ)
  let w : Pants → ℂ := fun x => 1 / (x : ℂ)
  have hne : ∀ x ∈ A, (x : ℂ) ≠ 0 := fun x hx => norm_pos_iff.1 (by linarith [hbig x hx])
  have hs : ∀ {z : ℂ}, ‖z‖ < 1 → 1 + z ∈ Complex.slitPlane := fun {z} hz =>
    Complex.mem_slitPlane_iff.2 (Or.inl (by
      have := Complex.abs_re_le_norm z
      simp only [Complex.add_re, Complex.one_re]
      linarith [neg_abs_le z.re]))
  have hu : ∀ x ∈ A, ‖u x‖ < 1 ∧ ‖w x‖ < 1 := fun x hx => by
    have := hbig x hx
    simp only [u, w, norm_div, Circle.norm_coe, norm_one, div_lt_one (by linarith : 0 < ‖(x : ℂ)‖)]
    exact ⟨this, this⟩
  let Φ : Pants → ℝ := fun x => -θ x + Complex.arg (1 + u x) - Complex.arg (1 + w x)
  have hθ : Continuous fun x : Pants => θ x := by
    have := AnnulusTwist.contDiff_profile.continuous
    fun_prop
  have hΦ : ContinuousOn Φ A := fun x hx => by
    refine ((hθ.continuousAt.neg.add (ContinuousAt.comp (g := Complex.arg)
      (Complex.continuousAt_arg (hs (hu x hx).1)) ?_)).sub (ContinuousAt.comp (g := Complex.arg)
      (Complex.continuousAt_arg (hs (hu x hx).2)) ?_)).continuousWithinAt <;>
    exact ContinuousAt.add continuousAt_const
      (ContinuousAt.div (by
        first
        | exact continuousAt_const
        | exact (continuous_subtype_val.comp (Circle.exp.continuous.comp hθ)).continuousAt)
        continuous_subtype_val.continuousAt (hne x hx))
  have hl : lift leftPoint ∈ A := mem_image_of_mem _ (left_mem_segment ℝ _ _)
  have ho : lift outerPoint ∈ A := mem_image_of_mem _ (right_mem_segment ℝ _ _)
  rw [hv.eq_of_continuousOn hA hl ho hΦ fun x hx => by
    have hu1 := Complex.slitPlane_ne_zero (hs (hu x hx).1)
    have hw1 := Complex.slitPlane_ne_zero (hs (hu x hx).2)
    have e1 : (Circle.exp (-θ x) : ℂ) * x + 1 =
        Circle.exp (-θ x) * ((x : ℂ) * (1 + u x)) := by
      have : (Circle.exp (-θ x) : ℂ) * Circle.exp (θ x) = 1 := by
        rw [← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, Circle.coe_one]
      simp only [u]
      field_simp [hne x hx]
      linear_combination -this
    have e2 : (x : ℂ) + 1 = (x : ℂ) * (1 + w x) := by
      simp only [w]
      field_simp [hne x hx]
    rw [show (g x : ℂ) = Circle.exp (-θ x) * (x : ℂ) from hg x, e1, e2,
      dir_mul (Circle.coe_ne_zero _) (mul_ne_zero (hne x hx) hu1), dir_mul (hne x hx) hu1,
      dir_mul (hne x hx) hw1, Circle.dir_coe, Circle.exp_sub, Circle.exp_add, exp_arg hu1,
      exp_arg hw1, mul_left_comm, mul_div_mul_left_eq_div]]
  have hLv : leftPoint ∈ vertices 2 pantsHoles := by simp [vertices_eq]
  have hOv : outerPoint ∈ vertices 2 pantsHoles := by simp [vertices_eq]
  have n1 : ‖leftPoint‖ ≤ 3 / 2 :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (by simp [leftPoint]; norm_num)
  have n2 : 19 / 10 ≤ ‖outerPoint‖ := by simp [outerPoint]; norm_num
  simp [Φ, u, w, val_lift (vertices_subset hLv).1, val_lift (vertices_subset hOv).1,
    hin _ n1, hout _ n2]

end BordismPresentation.TwistShift
