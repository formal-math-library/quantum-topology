/-
Discs and spheres lifted to a covering, with the counts sorted by sheets read there.
-/
import Canon.Lemmas.DiscEmbedding.Dual.FreshPushoff
import Canon.Lemmas.DiscEmbedding.SheetCount
import Canon.Lemmas.Manifold.IntersectionPullback
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.TubeIntersection.Sheets
import Canon.Manifold.SelfIntersection
import Mathlib.Topology.Homotopy.Lifting

/-!
# Discs and spheres lifted to a covering

Let `p : E → M` be a quotient covering by `G` which is a local diffeomorphism of 4-manifolds.
Thickened discs and sphere tubes lift to `E`, their translates form one family there, and the
count of two surfaces on the sheet `x` is the intersection number in `E` of the first lift with
the `x`-translate of the second.  So what is proved for intersection numbers holds sheet by sheet.

## Main results

* `DiscEmbedding.sheetNumber_eq_intersectionNumber`: the sheet numbers read in `E`.
* `DiscEmbedding.sheetNumber_self_one`: a lifted surface with itself on the sheet `1`.
-/

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

section Smooth

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {J : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {I : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {E : Type*} [TopologicalSpace E] [ChartedSpace HN E]
  {p : E → N} {q : X → E} {r : X → N} {s : Set X} {x : X}

/-- A continuous lift of a smooth map through a local diffeomorphism is smooth. -/
theorem contMDiffWithinAt_lift (hd : IsLocalDiffeomorph I I ∞ p)
    (hq : ContinuousWithinAt q s x) (hr : ContMDiffWithinAt J I ∞ r s x)
    (he : ∀ y ∈ s, p (q y) = r y) (hx : x ∈ s) : ContMDiffWithinAt J I ∞ q s x := by
  have hl := (hd (q x)).localInverse_eventuallyEq_left
  have h : ContMDiffWithinAt J I ∞ ((hd (q x)).localInverse ∘ r) s x :=
    ContMDiffAt.comp_contMDiffWithinAt x
      (by rw [← he x hx]; exact (hd (q x)).localInverse_contMDiffAt) hr
  refine h.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hq.eventually hl, self_mem_nhdsWithin] with y hy hys
    rw [comp_apply, ← he y hys]
    exact hy.symm
  · rw [comp_apply, ← he x hx]
    exact hl.eq_of_nhds.symm

/-- A continuous lift of a map differentiable at a point is differentiable there. -/
theorem mdifferentiableAt_lift (hd : IsLocalDiffeomorph I I ∞ p) (hq : ContinuousAt q x)
    (hr : MDifferentiableAt J I r x) (he : ∀ᶠ y in 𝓝 x, p (q y) = r y) :
    MDifferentiableAt J I q x := by
  have hx : p (q x) = r x := he.self_of_nhds
  have h : MDifferentiableAt J I ((hd (q x)).localInverse ∘ r) x :=
    MDifferentiableAt.comp x
      ((by rw [← hx]; exact (hd (q x)).localInverse_contMDiffAt :
        ContMDiffAt I I ∞ (hd (q x)).localInverse (r x)).mdifferentiableAt (by simp)) hr
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hq.eventually (hd (q x)).localInverse_eventuallyEq_left, he] with y hy hey
  rw [comp_apply, ← hey]
  exact hy.symm

/-- The differential of a lift is bijective exactly when that of the map is. -/
theorem bijective_mfderivWithin_lift_iff [IsManifold I ∞ N] [IsManifold I ∞ E]
    (hd : IsLocalDiffeomorph I I ∞ p) (hq : MDifferentiableWithinAt J I q s x)
    (he : ∀ y ∈ s, p (q y) = r y) (hx : x ∈ s) (hu : UniqueMDiffWithinAt J s x) :
    Bijective (mfderivWithin J I r s x) ↔ Bijective (mfderivWithin J I q s x) := by
  rw [mfderivWithin_congr (f₁ := r) (f := p ∘ q) (fun y hy => (he y hy).symm) (he x hx).symm,
    mfderiv_comp_mfderivWithin x ((hd.contMDiff _).mdifferentiableAt (by simp)) hq hu]
  exact (IsLocalDiffeomorph.bijective_mfderiv hd (q x)).of_comp_iff' _

/-- A lift meets the boundary where the map does. -/
theorem mem_boundary_lift_iff (hd : IsLocalDiffeomorph I I ∞ p) {e : E} :
    e ∈ I.boundary E ↔ p e ∈ I.boundary N :=
  Set.ext_iff.1 (IsLocalDiffeomorph.preimage_boundary (by simp) hd).symm e

end Smooth

section Signs

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN HN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  {E : Type*} [TopologicalSpace E] [ChartedSpace HN E] [IsManifold IN 1 E]
  {p : E → N} {G : Type*} [Group G] [MulAction G E]
  {oA : Manifold.Orientation IA A} {oB : Manifold.Orientation IB B}
  {f : A → N} {g : B → N} {fl : A → E} {gl : B → E}

/-- **The sheet number is an intersection number in the covering.** -/
theorem sheetNumber_eq_intersectionNumber (hp : IsQuotientCoveringMap p G)
    (hc : ContMDiff IN IN 1 p) (hb : ∀ e, Bijective (mfderiv IN IN p e))
    (oN : Manifold.Orientation IN N) (hfl : ∀ a, MDifferentiableAt IA IN fl a)
    (hgl : ∀ (x : G) b, MDifferentiableAt IB IN (fun b => x • gl b) b)
    (hf : ∀ a, p (fl a) = f a) (hg : ∀ b, p (gl b) = g b) (x : G) :
    sheetNumber oA oB oN f g fl gl x =
      Manifold.intersectionNumber oA oB (oN.comap p hc hb) fl fun b => x • gl b := by
  classical
  refine finsum_congr fun q => ?_
  by_cases h : fl q.1 = x • gl q.2
  · rw [if_pos h, Manifold.intersectionSign_comap_of_eq (f := fl) (g := fun b => x • gl b)
        oN hc hb h (hfl _) (hgl x _),
      show p ∘ fl = f from funext hf,
      show (p ∘ fun b => x • gl b) = g from funext fun b => (hp.map_smul x).trans (hg b)]
  · rw [if_neg h]
    exact (Manifold.intersectionSign_of_ne (g := fun b => x • gl b) h).symm

omit [FiniteDimensional ℝ EA] [IsManifold IA 1 A] [FiniteDimensional ℝ EB] [IsManifold IB 1 B]
  [FiniteDimensional ℝ EN] [IsManifold IN 1 N] [IsManifold IN 1 E] in
/-- Two lifts are transverse at a common point exactly when the maps are. -/
theorem surjective_sumDeriv_lift_iff (hc : ContMDiff IN IN 1 p)
    (hb : ∀ e, Bijective (mfderiv IN IN p e)) {a : A} {b : B} (he : fl a = gl b)
    (hfl : MDifferentiableAt IA IN fl a) (hgl : MDifferentiableAt IB IN gl b) :
    Surjective (Manifold.sumDeriv IA IB IN (p ∘ fl) (p ∘ gl) a b) ↔
      Surjective (Manifold.sumDeriv IA IB IN fl gl a b) := by
  have h1 := mfderiv_comp a ((hc (fl a)).mdifferentiableAt one_ne_zero) hfl
  have h2 := mfderiv_comp b ((hc (gl b)).mdifferentiableAt one_ne_zero) hgl
  rw [← he] at h2
  let D : EN →ₗ[ℝ] EN := (mfderiv IN IN p (fl a)).toLinearMap
  have hcomp : (Manifold.sumDeriv IA IB IN (p ∘ fl) (p ∘ gl) a b : EA × EB → EN) =
      D ∘ Manifold.sumDeriv IA IB IN fl gl a b := funext fun v => by
    change (show EN from mfderiv IA IN (p ∘ fl) a v.1) +
      (show EN from mfderiv IB IN (p ∘ gl) b v.2) =
      D ((show EN from mfderiv IA IN fl a v.1) + (show EN from mfderiv IB IN gl b v.2))
    rw [map_add, h1, h2]
    rfl
  rw [hcomp]
  exact Function.Surjective.of_comp_iff' (hb (fl a)) _

/-- **On the sheet `1` a lifted surface counts its double points twice.** -/
theorem sheetNumber_self_one (hp : IsQuotientCoveringMap p G)
    (hc : ContMDiff IN IN 1 p) (hb : ∀ e, Bijective (mfderiv IN IN p e))
    (hA : finrank ℝ EA = 2) (oN : Manifold.Orientation IN N)
    (hfl : ∀ a, MDifferentiableAt IA IN fl a)
    (hsl : ∀ (x : G) a, MDifferentiableAt IA IN (fun a => x • fl a) a)
    (hf : ∀ a, p (fl a) = f a) :
    sheetNumber oA oA oN f f fl fl (1 : G) =
      2 * Manifold.selfIntersectionNumber oA (oN.comap p hc hb) fl := by
  rw [sheetNumber_eq_intersectionNumber hp hc hb oN hfl hsl hf hf 1,
    ← intersectionNumber_self hA fl]
  simp only [one_smul]

end Signs

section Homotopy

variable {M : Type*} [TopologicalSpace M] {E : Type*} [TopologicalSpace E] {p : E → M}

/-- A homotopy lifts, for all real times. -/
theorem exists_continuous_lift (hp : IsCoveringMap p) {Z : Type*} [TopologicalSpace Z]
    {Φ : ℝ × Z → M} (hΦ : Continuous Φ) {fl : Z → E} (hfl : Continuous fl)
    (h0 : ∀ z, p (fl z) = Φ (0, z)) :
    ∃ Φl : ℝ × Z → E, Continuous Φl ∧ (∀ q, p (Φl q) = Φ q) ∧ ∀ z, Φl (0, z) = fl z := by
  let Ψ : C(unitInterval × (ℝ × Z), M) :=
    ⟨fun q => Φ ((q.1 : ℝ) * q.2.1, q.2.2), hΦ.comp (by fun_prop)⟩
  let f₀ : C(ℝ × Z, E) := ⟨fun q => fl q.2, hfl.comp continuous_snd⟩
  have H0 : ∀ q : ℝ × Z, Ψ (0, q) = p (f₀ q) := fun q => by simp [Ψ, f₀, h0]
  let L := hp.liftHomotopy Ψ f₀ H0
  have hL : ∀ q, p (L q) = Ψ q := congrFun (hp.liftHomotopy_lifts Ψ f₀ H0)
  refine ⟨fun q => L (1, q), L.continuous.comp (by fun_prop), fun q => ?_, fun z => ?_⟩
  · rw [hL]
    simp [Ψ]
  · have hc := hp.const_of_comp (g := fun s => L (s, ((0 : ℝ), z)))
      (L.continuous.comp (by fun_prop)) (fun s s' => by rw [hL, hL]; simp [Ψ]) 1 0
    exact hc.trans (hp.liftHomotopy_zero Ψ f₀ H0 _)

end Homotopy

/-- The disc is a retract of the plane. -/
theorem exists_retraction_closedBall : ∃ ρ : Plane → Plane, Continuous ρ ∧
    (∀ x, ρ x ∈ closedBall (0 : Plane) 1) ∧ ∀ x ∈ closedBall (0 : Plane) 1, ρ x = x := by
  refine ⟨fun x => (max 1 ‖x‖)⁻¹ • x, ((continuous_const.max continuous_norm).inv₀
    fun x => (one_pos.trans_le (le_max_left _ _)).ne').smul continuous_id, fun x => ?_,
    fun x hx => by simp [max_eq_left (mem_closedBall_zero_iff.1 hx)]⟩
  have h : 0 < max 1 ‖x‖ := one_pos.trans_le (le_max_left _ _)
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
    inv_mul_le_iff₀ h, mul_one]
  exact le_max_right _ _

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {E : Type*} [TopologicalSpace E]
  [ChartedSpace (EuclideanHalfSpace 4) E] [IsManifold (𝓡∂ 4) ∞ E] {p : E → M}

/-- A lift of a thickening is a thickening. -/
theorem isNormalThickening_lift (hd : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ p) {f : Plane → M}
    {F : Plane × Plane → M} (hF : Manifold.IsNormalThickening f F) {fl : Plane → E}
    {Fl : Plane × Plane → E} (hc : ContinuousOn Fl (closedBall 0 1 ×ˢ univ))
    (hl : ∀ x ∈ closedBall (0 : Plane) 1, ∀ v, p (Fl (x, v)) = F (x, v))
    (h0 : ∀ x ∈ closedBall (0 : Plane) 1, Fl (x, 0) = fl x) :
    Manifold.IsNormalThickening fl Fl := by
  have hs : ContMDiffOn ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ Fl (closedBall 0 1 ×ˢ univ) := fun q hq =>
    contMDiffWithinAt_lift hd (hc q hq) (hF.contMDiffOn q hq) (fun y hy => hl y.1 hy.1 y.2) hq
  have hu : UniqueMDiffOn ((𝓡 2).prod (𝓡 2))
      (closedBall (0 : Plane) 1 ×ˢ (univ : Set Plane)) :=
    (uniqueDiffOn_convex (convex_closedBall (0 : Plane) 1)
      ⟨0, by simp [interior_closedBall _ one_ne_zero]⟩).uniqueMDiffOn.prod uniqueMDiffOn_univ
  refine ⟨hs, fun x hx v => ?_, h0, fun x hx v => ?_⟩
  · have hq : (x, v) ∈ closedBall (0 : Plane) 1 ×ˢ (univ : Set Plane) := ⟨hx, mem_univ v⟩
    exact (bijective_mfderivWithin_lift_iff (r := F) (q := Fl) hd
      ((hs _ hq).mdifferentiableWithinAt (by simp)) (fun y hy => hl y.1 hy.1 y.2) hq (hu _ hq)).1
      (hF.bijective_mfderivWithin x hx v)
  · rw [mem_boundary_lift_iff hd, hl x hx v]
    exact hF.mem_boundary_iff x hx v

/-- A lift of a sphere tube is a sphere tube. -/
theorem isSphereTube_lift (hd : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ p)
    {H : TwoSphere × Plane → M} (hH : IsSphereTube H) {Hl : TwoSphere × Plane → E}
    (hc : Continuous Hl) (hl : ∀ q, p (Hl q) = H q) : IsSphereTube Hl := by
  have hs : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ Hl :=
    (hd.contMDiff_comp_iff_left hc).1 (by rw [show p ∘ Hl = H from funext hl]; exact hH.contMDiff)
  refine ⟨hs, fun q => ?_, fun q => ?_⟩
  · have h := bijective_mfderivWithin_lift_iff (s := univ) (r := H) hd
      ((hs q).mdifferentiableAt (by simp)).mdifferentiableWithinAt (fun y _ => hl y) (mem_univ q)
      (uniqueMDiffWithinAt_univ _)
    rw [mfderivWithin_univ, mfderivWithin_univ] at h
    exact h.1 (hH.bijective_mfderiv q)
  · rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mem_boundary_lift_iff hd, hl q,
      ← mem_compl_iff, ModelWithCorners.compl_boundary]
    exact hH.mem_interior q

/-- **A thickening lifts** with any lift of its disc. -/
theorem exists_lift_thickening_of_lift (hp : IsCoveringMap p)
    (hd : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ p) {f : Plane → M} {F : Plane × Plane → M}
    (hF : Manifold.IsNormalThickening f F) {fl : Plane → E}
    (hfl : ContinuousOn fl (closedBall 0 1))
    (hf : ∀ x ∈ closedBall (0 : Plane) 1, p (fl x) = f x) :
    ∃ Fl : Plane × Plane → E, Manifold.IsNormalThickening fl Fl ∧
      ∀ x ∈ closedBall (0 : Plane) 1, ∀ v, p (Fl (x, v)) = F (x, v) := by
  obtain ⟨ρ, hρ, hρmem, hρeq⟩ := exists_retraction_closedBall
  have hΦ : Continuous fun q : ℝ × (Plane × Plane) => F (ρ q.2.1, q.1 • q.2.2) :=
    hF.contMDiffOn.continuousOn.comp_continuous
      ((hρ.comp continuous_snd.fst).prodMk (continuous_fst.smul continuous_snd.snd))
      fun q => ⟨hρmem _, mem_univ _⟩
  obtain ⟨Φl, hΦlc, hΦl, hΦ0⟩ := exists_continuous_lift hp hΦ (fl := fun z => fl (ρ z.1))
    (hfl.comp_continuous (hρ.comp continuous_fst) fun z => hρmem _) fun q => by
      simp [hf _ (hρmem _), hF.apply_zero _ (hρmem _)]
  have hl : ∀ x ∈ closedBall (0 : Plane) 1, ∀ v, p (Φl (1, x, v)) = F (x, v) := fun x hx v => by
    simp [hΦl, hρeq x hx]
  refine ⟨fun q => Φl (1, q), isNormalThickening_lift hd hF (hΦlc.comp (by fun_prop)).continuousOn
    hl fun x hx => ?_, hl⟩
  have hc := hp.const_of_comp (g := fun t : ℝ => Φl (t, x, (0 : Plane)))
    (hΦlc.comp (by fun_prop)) (fun t t' => by simp [hΦl]) 1 0
  exact hc.trans ((hΦ0 _).trans (congrArg fl (hρeq x hx)))

/-- **A sphere tube lifts** with any lift of its core. -/
theorem exists_lift_sphereTube (hp : IsCoveringMap p)
    (hd : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ p) {H : TwoSphere × Plane → M}
    (hH : IsSphereTube H) {gl : TwoSphere → E} (hgl : Continuous gl)
    (hg : ∀ y, p (gl y) = H (y, 0)) :
    ∃ Hl : TwoSphere × Plane → E, IsSphereTube Hl ∧ (∀ y, Hl (y, 0) = gl y) ∧
      ∀ q, p (Hl q) = H q := by
  have hΦ : Continuous fun q : ℝ × (TwoSphere × Plane) => H (q.2.1, q.1 • q.2.2) :=
    hH.contMDiff.continuous.comp (continuous_snd.fst.prodMk
      (continuous_fst.smul continuous_snd.snd))
  obtain ⟨Φl, hΦlc, hΦl, hΦ0⟩ := exists_continuous_lift hp hΦ (fl := fun z => gl z.1)
    (hgl.comp continuous_fst) fun q => by simp [hg]
  refine ⟨fun q => Φl (1, q), isSphereTube_lift hd hH (hΦlc.comp (by fun_prop)) fun q => by
    simp [hΦl], fun y => ?_, fun q => by simp [hΦl]⟩
  have hc := hp.const_of_comp (g := fun t : ℝ => Φl (t, y, (0 : Plane)))
    (hΦlc.comp (by fun_prop)) (fun t t' => by simp [hΦl]) 1 0
  exact hc.trans (hΦ0 _)

variable {G : Type*} [Group G] [MulAction G E] {ι κ : Type*} {f : ι → Plane → M}
  {F : ι → Plane × Plane → M} {g : κ → TwoSphere → M} {H : κ → TwoSphere × Plane → M}

omit [IsManifold (𝓡∂ 4) ∞ E] in
/-- The translates of a lifted disc are differentiable, read on the plane. -/
theorem mdifferentiableAt_smul_lift (hp : IsQuotientCoveringMap p G)
    (hd : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ p) {f : Plane → M} {F : Plane × Plane → M}
    (hF : Manifold.IsNormalThickening f F) {fl : Plane → E}
    (hfl : ContinuousOn fl (closedBall 0 1))
    (hf : ∀ x ∈ closedBall (0 : Plane) 1, p (fl x) = f x) (y : G) (a : Plane) :
    MDifferentiableAt (𝓡 2) (𝓡∂ 4)
      (fun a => y • (fl ∘ (OpenPartialHomeomorph.univUnitBall : Plane → Plane)) a) a := by
  have hmem : ∀ u, OpenPartialHomeomorph.univUnitBall u ∈ closedBall (0 : Plane) 1 := fun u =>
    ball_subset_closedBall (bijOn_univUnitBall.mapsTo (mem_univ u))
  refine mdifferentiableAt_lift hd ((hp.continuous_const_smul y).comp (hfl.comp_continuous
      (OpenPartialHomeomorph.contDiff_univUnitBall (n := 0)).continuous hmem)).continuousAt
    ((contMDiff_comp_univUnitBall hF a).mdifferentiableAt (by simp))
    (Eventually.of_forall fun u => (hp.map_smul y).trans (hf _ (hmem u)))

omit [ChartedSpace (EuclideanHalfSpace 4) E] [IsManifold (𝓡∂ 4) ∞ E] in
/-- A rim point lies on one translate of one lift only. -/
theorem IsTubeFamily.eq_of_smul_eq (hp : IsQuotientCoveringMap p G) (h : IsTubeFamily f F g H)
    {fl : ι → Plane → E} (hfl : ∀ i, ∀ x ∈ closedBall (0 : Plane) 1, p (fl i x) = f i x)
    {i i' : ι} {a a' : G} {x x' : Plane} (hx : x ∈ Metric.sphere (0 : Plane) 1)
    (hx' : x' ∈ Metric.sphere (0 : Plane) 1) (he : a • fl i x = a' • fl i' x') :
    (i, a) = (i', a') ∧ x = x' := by
  have hM := congrArg p he
  rw [hp.map_smul, hp.map_smul, hfl i x (sphere_subset_closedBall hx),
    hfl i' x' (sphere_subset_closedBall hx')] at hM
  obtain ⟨rfl, rfl⟩ := h.rim i x hx i' x' hx' hM
  have := hp.isCancelSMul
  exact ⟨Prod.ext rfl (IsCancelSMul.right_cancel _ _ _ he), rfl⟩

end DiscEmbedding
