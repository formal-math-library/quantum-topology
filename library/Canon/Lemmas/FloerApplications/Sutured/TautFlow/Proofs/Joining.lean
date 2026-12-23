/-
Two germs carried to two others, and the arc joining two germs off their stubs.
-/
import Canon.Other.Proofs.Lemmas.Manifold.BallsDiscTheorem
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Avoidance

/-!
# Joining two germs inside a connected open set

Two germs in a connected open part of an oriented three-manifold are carried to two others by an
isotopy inside the part.  So a map given near two pieces of an axis is continued between them by a
copy of space inside the part, whose middle segment is afterwards moved off the two pieces.

## Main results

* `FarFloer.Sutured.exists_isIsotopicToIdIn_germs`
* `FarFloer.Sutured.exists_joining_arc`
-/

noncomputable section

open Set Function Filter Topology Metric
open Canon
open scoped Manifold ContDiff

namespace FarFloer.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace E3 F] [IsManifold (𝓡 3) ∞ F]
  {U : Set F}

/-- A connected open set less one point is preconnected. -/
theorem isPreconnected_diff_singleton (hU : IsOpen U) (hUc : IsPreconnected U) (a : F) :
    IsPreconnected (U \ {a}) := by
  by_cases ha : a ∈ U
  swap
  · rwa [sdiff_singleton_eq_self ha]
  let O : TopologicalSpace.Opens F := ⟨U, hU⟩
  have : ConnectedSpace O := isConnected_iff_connectedSpace.1 ⟨⟨a, ha⟩, hUc⟩
  have h := isPreconnected_compl_finite (E := E3) (M := O)
    (by rw [← Module.finrank_eq_rank]; simp) (finite_singleton (⟨a, ha⟩ : O))
  have := h.image _ continuous_subtype_val.continuousOn
  convert this using 1
  ext x
  exact ⟨fun hx => ⟨⟨x, hx.1⟩, fun he => hx.2 (congrArg Subtype.val he), rfl⟩,
    fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨y.2, fun he => hy (Subtype.ext he)⟩⟩

/-- Two germs at different points of a connected open set are carried to two others by an isotopy
inside the set, when all four are positive. -/
theorem exists_isIsotopicToIdIn_germs (hU : IsOpen U) (hUc : IsPreconnected U)
    {o : ManifoldOrientation (𝓡 3) F} {e e' : Bool → E3 → F}
    (he : ∀ i, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (e i) 0) (heU : ∀ i, e i 0 ∈ U)
    (hd : e false 0 ≠ e true 0)
    (ho : ∀ i, PreservesOrientationAt (standardOrientation 3) o (e i) 0)
    (he' : ∀ i, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (e' i) 0) (heU' : ∀ i, e' i 0 ∈ U)
    (hd' : e' false 0 ≠ e' true 0)
    (ho' : ∀ i, PreservesOrientationAt (standardOrientation 3) o (e' i) 0) :
    ∃ H, IsIsotopicToIdIn (𝓡 3) U H ∧ ∀ i, H ∘ e i =ᶠ[𝓝 0] e' i := by
  -- one germ moved onto another inside a set
  have move : ∀ {W : Set F}, IsOpen W → IsPreconnected W → ∀ {j j' : E3 → F},
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j 0 → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j' 0 →
      PreservesOrientationAt (standardOrientation 3) o j 0 →
      PreservesOrientationAt (standardOrientation 3) o j' 0 → j 0 ∈ W → j' 0 ∈ W →
      ∃ g, IsIsotopicToIdIn (𝓡 3) W g ∧ g ∘ j =ᶠ[𝓝 0] j' := by
    intro W hW hWc j j' hj hj' hjo hjo' hjW hjW'
    obtain ⟨g, hg, hgx⟩ := exists_isIsotopicToIdIn_apply_eq (n := 3) hW hWc hjW hjW'
    obtain ⟨φ, hφ⟩ := hg.exists_diffeomorph
    have hjl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (g ∘ j) 0 := by
      have := hj.comp (g := φ) (hg := φ.isLocalDiffeomorph _)
      rwa [hφ] at this
    obtain ⟨g', hg', hgg⟩ := exists_isIsotopicToIdIn_germ hjl hj'
      (PreservesOrientationAt.comp (g := g) (hg.isCompactlyIsotopicToId.isOrientationPreserving _)
        hjo (hg.contMDiff.mdifferentiableAt (by simp))
        (hj.contMDiffAt.mdifferentiableAt (by simp)))
      hjo' hgx hW (show g (j 0) ∈ W from hgx.symm ▸ hjW')
    exact ⟨g' ∘ g, hg'.comp hg, hgg⟩
  obtain ⟨g₀, hg₀, hg₀e⟩ := move hU hUc (he false) (he' false) (ho false) (ho' false)
    (heU false) (heU' false)
  have h00 : g₀ (e false 0) = e' false 0 := hg₀e.self_of_nhds
  obtain ⟨φ₀, hφ₀⟩ := hg₀.exists_diffeomorph
  have hne : g₀ (e true 0) ≠ e' false 0 := fun h =>
    hd (hg₀.bijective.1 (h.trans h00.symm)).symm
  obtain ⟨g₁, hg₁, hg₁e⟩ := move (hU.sdiff isClosed_singleton)
    (isPreconnected_diff_singleton hU hUc (e' false 0))
    (j := g₀ ∘ e true) (j' := e' true)
    (by have := (he true).comp (g := φ₀) (hg := φ₀.isLocalDiffeomorph _); rwa [hφ₀] at this)
    (he' true)
    (PreservesOrientationAt.comp (g := g₀)
      (hg₀.isCompactlyIsotopicToId.isOrientationPreserving _) (ho true)
      (hg₀.contMDiff.mdifferentiableAt (by simp))
      ((he true).contMDiffAt.mdifferentiableAt (by simp)))
    (ho' true) ⟨hg₀.mapsTo (heU true), hne⟩
    ⟨heU' true, fun h => hd' (mem_singleton_iff.1 h).symm⟩
  have hgerm : ∀ i, (g₁ ∘ g₀) ∘ e i =ᶠ[𝓝 0] e' i := by
    refine Bool.rec ?_ hg₁e
    have hc : Tendsto (g₀ ∘ e false) (𝓝 0) (𝓝 (e' false 0)) := h00 ▸
      (hg₀.contMDiff.continuous.continuousAt.comp (he false).contMDiffAt.continuousAt).tendsto
    filter_upwards [hg₀e, hc.eventually
      (hg₁.eventually_eq_self (fun h => h.2 (mem_singleton _)))] with x h1 h2
    simp only [comp_apply] at h1 h2 ⊢
    rw [h2, h1]
  exact ⟨g₁ ∘ g₀, (hg₁.mono sdiff_subset).comp hg₀, hgerm⟩

/-- The point of the third axis at a height. -/
def axisPoint (t : ℝ) : E3 := EuclideanSpace.single 2 t

theorem contDiff_axisPoint : ContDiff ℝ ∞ axisPoint := by
  have : axisPoint = fun t : ℝ => t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    funext t
    ext i
    fin_cases i <;> simp [axisPoint]
  rw [this]
  exact contDiff_id.smul contDiff_const

theorem injective_axisPoint : Injective axisPoint := fun s t h => by
  simpa [axisPoint] using congrArg (fun v : E3 => v 2) h

theorem norm_axisPoint_sub (s t : ℝ) : ‖axisPoint s - axisPoint t‖ = |s - t| := by
  rw [axisPoint, axisPoint, ← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs]

/-- The reflection of space in the first coordinate. -/
theorem exists_axisReflection :
    ∃ R : E3 ≃L[ℝ] E3, (∀ t, R (axisPoint t) = axisPoint t) ∧
      LinearMap.det (R : E3 →L[ℝ] E3).toLinearMap < 0 := by
  let R := (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 3) (1 : ℝ)})ᗮ.reflection
  refine ⟨R.toContinuousLinearEquiv, fun t => Submodule.reflection_mem_subspace_eq_self ?_, ?_⟩
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [axisPoint, EuclideanSpace.inner_single_left]
  · have h := Submodule.det_reflection
      (K := (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 3) (1 : ℝ)})ᗮ)
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp)] at h
    rw [show ((R.toContinuousLinearEquiv : E3 ≃L[ℝ] E3) : E3 →L[ℝ] E3).toLinearMap =
      (R.toLinearEquiv : E3 →ₗ[ℝ] E3) from rfl, h]
    norm_num

omit [T2Space F] in
/-- Space reflected turns a copy round. -/
theorem exists_positive_copy (hU : IsOpen U) (hne : U.Nonempty) (o : ManifoldOrientation (𝓡 3) F) :
    ∃ ι : E3 → F, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι ∧ Injective ι ∧ range ι ⊆ U ∧
      ∀ u, PreservesOrientationAt (standardOrientation 3) o ι u := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ι, hι, hemb, hιU, -⟩ := exists_modelSpace_embedding_subset (E := E3) hU hx
  have hall : ∀ {ι : E3 → F} {o : ManifoldOrientation (𝓡 3) F},
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι → PreservesOrientationAt (standardOrientation 3) o ι 0 →
      ∀ u, PreservesOrientationAt (standardOrientation 3) o ι u := fun hι h u =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (hι y).contMDiffAt.of_le (by simp))
      (fun y _ => bijective_differential (hι y) (by simp)) (mem_univ 0) h (mem_univ u)
  rcases preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := o)
    (bijective_differential (hι 0) (by simp)) with h | h
  · exact ⟨ι, hι, hemb.injective, hιU, hall hι h⟩
  obtain ⟨R, -, hR⟩ := exists_axisReflection
  have hRl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (ι ∘ R) := fun u =>
    (R.toDiffeomorph.isLocalDiffeomorph u).comp (g := ι) (hg := hι (R u))
  refine ⟨ι ∘ R, hRl, hemb.injective.comp R.injective, (range_comp_subset_range _ _).trans hιU,
    hall hRl ?_⟩
  have hRo : PreservesOrientationAt (standardOrientation 3) (-standardOrientation 3) R 0 := by
    have hd : differential (𝓡 3) (𝓡 3) R (0 : E3) = (R : E3 →L[ℝ] E3) := by
      rw [differential, mfderiv_eq_fderiv]
      exact R.hasFDerivAt.fderiv
    refine (preservesOrientationAt_or_neg (by rw [hd]; exact R.bijective)).resolve_left fun h' => ?_
    unfold PreservesOrientationAt at h'
    rw [hd] at h'
    exact ((preservesOrientation_self_iff_det_pos _ _).1 h').not_gt hR
  refine PreservesOrientationAt.comp ?_ hRo ((hι _).contMDiffAt.mdifferentiableAt (by simp))
    R.differentiableAt.mdifferentiableAt
  rw [map_zero]
  exact preservesOrientationAt_neg_left_iff.2 h

/-- A map injective near two pieces of the axis, positive at their inner ends, is continued near
these ends by a copy of space in a connected open set, whose middle segment meets the image of
neither piece. -/
theorem exists_joining_arc (hU : IsOpen U) (hUc : IsPreconnected U)
    {o : ManifoldOrientation (𝓡 3) F} {G : E3 → F} {D : Set E3} (hD : IsOpen D)
    (hG : ∀ u ∈ D, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G u) (hGi : InjOn G D) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hseg : ∀ t, a ≤ |t| → |t| ≤ b → axisPoint t ∈ D)
    (hends : ∀ t, |t| = a → G (axisPoint t) ∈ U)
    (hGo : ∀ t, |t| = a → PreservesOrientationAt (standardOrientation 3) o G (axisPoint t)) :
    ∃ J : E3 → F, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ J ∧ Injective J ∧ range J ⊆ U ∧
      (∀ u, PreservesOrientationAt (standardOrientation 3) o J u) ∧
      (∀ t, |t| = a → J =ᶠ[𝓝 (axisPoint t)] G) ∧
      ∀ t s, |t| ≤ a → a < |s| → |s| ≤ b → J (axisPoint t) ≠ G (axisPoint s) := by
  obtain ⟨ι, hι, hιi, hιU, hιo⟩ := exists_positive_copy hU ⟨_, hends a (abs_of_pos ha)⟩ o
  let c : Bool → ℝ := fun i => if i then a else -a
  have hca : ∀ i, |c i| = a := fun i => by cases i <;> simp [c, abs_of_pos ha]
  have hc : ∀ t, |t| = a → ∃ i, t = c i := fun t ht => (abs_eq ha.le).1 ht |>.elim
    (fun h => ⟨true, by simp [c, h]⟩) fun h => ⟨false, by simp [c, h]⟩
  have hcD : ∀ i, axisPoint (c i) ∈ D := fun i => hseg _ (hca i).ge ((hca i).le.trans hab)
  have hcne : axisPoint (c false) ≠ axisPoint (c true) := fun h => by
    have := injective_axisPoint h
    simp only [c, Bool.false_eq_true, if_false, if_true] at this
    linarith
  let T : Bool → (E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3) := fun i =>
    { toEquiv := Equiv.addLeft (axisPoint (c i))
      contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
      contMDiff_invFun := by
        show ContMDiff _ _ _ fun u => -axisPoint (c i) + u
        exact (contDiff_const.add contDiff_id).contMDiff }
  have hT : ∀ i u, T i u = axisPoint (c i) + u := fun i u => rfl
  have hTo : ∀ i, PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      (T i) 0 := fun i => (preservesOrientation_self_iff_det_pos _ _).2 (by
    rw [show differential (𝓡 3) (𝓡 3) (T i) (0 : E3) = ContinuousLinearMap.id ℝ E3 by
      rw [differential, mfderiv_eq_fderiv, show ⇑(T i) = fun u => axisPoint (c i) + u from rfl,
        fderiv_const_add, fderiv_fun_id]]
    simp)
  have hcomp : ∀ {f : E3 → F} (i : Bool),
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (axisPoint (c i)) →
      PreservesOrientationAt (standardOrientation 3) o f (axisPoint (c i)) →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (f ∘ T i) 0 ∧
        PreservesOrientationAt (standardOrientation 3) o (f ∘ T i) 0 := fun {f} i hf hfo => by
    have h0 : T i 0 = axisPoint (c i) := by simp [hT]
    refine ⟨((T i).isLocalDiffeomorph 0).comp (g := f) (hg := by rw [h0]; exact hf),
      PreservesOrientationAt.comp (by rw [h0]; exact hfo) (hTo i)
        (by rw [h0]; exact hf.contMDiffAt.mdifferentiableAt (by simp))
        (((T i).contMDiff 0).mdifferentiableAt (by simp))⟩
  obtain ⟨g, hg, hge⟩ := exists_isIsotopicToIdIn_germs (e := fun i => ι ∘ T i)
    (e' := fun i => G ∘ T i) hU hUc
    (fun i => (hcomp i (hι _) (hιo _)).1) (fun i => hιU ⟨_, rfl⟩)
    (fun h => hcne (by simpa [hT] using hιi h)) (fun i => (hcomp i (hι _) (hιo _)).2)
    (fun i => (hcomp i (hG _ (hcD i)) (hGo _ (hca i))).1)
    (fun i => by simpa [hT] using hends _ (hca i))
    (fun h => hcne (hGi (hcD _) (hcD _) (by simpa [hT] using h)))
    (fun i => (hcomp i (hG _ (hcD i)) (hGo _ (hca i))).2)
  obtain ⟨φ, hφ⟩ := hg.exists_diffeomorph
  set J₀ := g ∘ ι
  have hJ₀ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ J₀ := fun u => by
    have := (hι u).comp (g := φ) (hg := φ.isLocalDiffeomorph _)
    rwa [hφ] at this
  have hJ₀i : Injective J₀ := hg.bijective.1.comp hιi
  have hJ₀U : range J₀ ⊆ U := range_subset_iff.2 fun u => hg.mapsTo (hιU ⟨u, rfl⟩)
  -- the two agree on balls of one radius
  obtain ⟨r, hr, hra, hagree⟩ : ∃ r > 0, r < a ∧ ∀ i, ∀ u ∈ closedBall (axisPoint (c i)) r,
      u ∈ D ∧ J₀ u = G u := by
    have hev : ∀ i, ∀ᶠ u in 𝓝 (axisPoint (c i)), u ∈ D ∧ J₀ u = G u := fun i => by
      have h := (T i).toHomeomorph.map_nhds_eq 0
      rw [show (T i).toHomeomorph 0 = axisPoint (c i) by simp [hT]] at h
      refine (show ∀ᶠ u in 𝓝 (axisPoint (c i)), u ∈ D from hD.mem_nhds (hcD i)).and ?_
      rw [← h, eventually_map]
      exact hge i
    obtain ⟨r₀, hr₀, h₀⟩ := nhds_basis_closedBall.eventually_iff.1 (hev false)
    obtain ⟨r₁, hr₁, h₁⟩ := nhds_basis_closedBall.eventually_iff.1 (hev true)
    refine ⟨min (min r₀ r₁) (a / 2), lt_min (lt_min hr₀ hr₁) (half_pos ha),
      (min_le_right _ _).trans_lt (half_lt_self ha), Bool.rec (fun u hu => ?_) fun u hu => ?_⟩
    exacts [h₀ (closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _)) hu),
      h₁ (closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_right _ _)) hu)]
  -- a height near an end gives a point near the end
  have hnear : ∀ t ρ, |(|t| - a)| ≤ ρ → ∃ i, axisPoint t ∈ closedBall (axisPoint (c i)) ρ := by
    intro t ρ ht
    rcases le_total 0 t with h | h
    · refine ⟨true, ?_⟩
      rw [abs_of_nonneg h] at ht
      rw [mem_closedBall, dist_eq_norm, norm_axisPoint_sub]
      simpa only [c, if_true] using ht
    · refine ⟨false, ?_⟩
      rw [abs_of_nonpos h] at ht
      rw [mem_closedBall, dist_eq_norm, norm_axisPoint_sub, ← abs_neg, neg_sub']
      simpa only [c, Bool.false_eq_true, if_false, neg_neg, sub_eq_add_neg] using ht
  have hagree' : ∀ t, |(|t| - a)| ≤ r → J₀ (axisPoint t) = G (axisPoint t) := fun t ht =>
    (hnear t r ht).elim fun i hi => (hagree i _ hi).2
  -- the stubs beyond a quarter of the radius
  set S : Set ℝ := {t | a + r / 4 ≤ |t| ∧ |t| ≤ b}
  set K := G '' (axisPoint '' S)
  have hSc : IsCompact S :=
    isCompact_Icc.of_isClosed_subset
      ((isClosed_le continuous_const continuous_abs).inter
        (isClosed_le continuous_abs continuous_const)) fun t ht => abs_le.1 ht.2
  have hSD : axisPoint '' S ⊆ D := image_subset_iff.2 fun t ht =>
    hseg t (by linarith [ht.1]) ht.2
  have hKc : IsCompact K := (hSc.image contDiff_axisPoint.continuous).image_of_continuousOn
    fun u hu => (hG u (hSD hu)).contMDiffAt.continuousAt.continuousWithinAt
  set m := (a + r / 4 + b) / 2
  set w := max 0 ((b - (a + r / 4)) / 2)
  let k : Bool → ℝ → F := fun i t =>
    if a + r / 4 ≤ b then G (axisPoint ((if i then 1 else -1) * (m + w * Real.sin t)))
    else G (axisPoint (c i))
  have hk : ∀ i, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k i) := fun i => by
    by_cases hle : a + r / 4 ≤ b
    swap
    · simp only [k, if_neg hle]
      exact contMDiff_const
    simp only [k, if_pos hle]
    intro t
    have hh : ContDiff ℝ ∞ fun t => axisPoint ((if i then 1 else -1) * (m + w * Real.sin t)) :=
      contDiff_axisPoint.comp (contDiff_const.mul
        (contDiff_const.add (contDiff_const.mul Real.contDiff_sin)))
    refine (hG (axisPoint ((if i then 1 else -1) * (m + w * Real.sin t)))
      (hSD ⟨(if i then 1 else -1) * (m + w * Real.sin t), ?_, rfl⟩)).contMDiffAt.comp t
        (hh.contMDiff t)
    have hw : w = (b - (a + r / 4)) / 2 := max_eq_right (by linarith)
    have h1 := Real.neg_one_le_sin t
    have h2 := Real.sin_le_one t
    have hm1 : a + r / 4 ≤ m + w * Real.sin t := by
      rw [hw]; simp only [m]; nlinarith
    have hm2 : m + w * Real.sin t ≤ b := by
      rw [hw]; simp only [m]; nlinarith
    have : |(if i then (1 : ℝ) else -1) * (m + w * Real.sin t)| = m + w * Real.sin t := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ m + w * Real.sin t by linarith)]
      cases i <;> simp
    simp only [S, mem_ofPred_eq, this]
    exact ⟨hm1, hm2⟩
  have hKk : K ⊆ ⋃ i, range (k i) := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have hle : a + r / 4 ≤ b := ht.1.trans ht.2
    obtain ⟨θ, hθ⟩ : ∃ θ, m + w * Real.sin θ = |t| := by
      rcases hle.eq_or_lt with he | hlt
      · exact ⟨0, by simp only [Real.sin_zero, mul_zero, add_zero, m]; linarith [ht.1, ht.2]⟩
      have hw : w = (b - (a + r / 4)) / 2 := max_eq_right (by linarith)
      refine ⟨Real.arcsin ((|t| - m) / w), ?_⟩
      rw [Real.sin_arcsin, mul_div_cancel₀ _ (by rw [hw]; linarith), add_sub_cancel]
      · rw [le_div_iff₀ (by rw [hw]; linarith), hw]; simp only [m]; linarith [ht.1]
      · rw [div_le_iff₀ (by rw [hw]; linarith), hw]; simp only [m]; linarith [ht.2]
    refine mem_iUnion.2 ⟨decide (0 ≤ t), θ, ?_⟩
    simp only [k, if_pos hle, hθ]
    by_cases h0 : 0 ≤ t
    · simp [h0, abs_of_nonneg h0]
    · simp [h0, abs_of_neg (not_le.1 h0)]
  -- the middle off the stubs, near the ends it already is
  set A := J₀ '' (axisPoint '' Icc (-(a - r / 2)) (a - r / 2))
  set B := J₀ '' (axisPoint '' {t | a - r / 2 ≤ |t| ∧ |t| ≤ a - r / 4})
  have hsegc : Continuous (J₀ ∘ axisPoint) :=
    hJ₀.contMDiff.continuous.comp contDiff_axisPoint.continuous
  have hB : IsCompact B := by
    simp only [B, ← image_comp]
    exact (isCompact_Icc.of_isClosed_subset
      ((isClosed_le continuous_const continuous_abs).inter
        (isClosed_le continuous_abs continuous_const))
      fun t ht => abs_le.1 ht.2).image hsegc
  have hBK : Disjoint B K := disjoint_left.2 fun z hz hz' => by
    obtain ⟨_, ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩ := hz
    obtain ⟨_, ⟨s, hs, rfl⟩, hst⟩ := hz'
    have habs : |(|t| - a)| ≤ r := abs_le.2 ⟨by linarith, by linarith⟩
    rw [hagree' t habs] at hst
    obtain ⟨i, hi⟩ := hnear t r habs
    have := injective_axisPoint (hGi (hSD ⟨s, hs, rfl⟩) (hagree i _ hi).1 hst)
    linarith [hs.1, this ▸ ht2]
  set V := U \ ⋃ i, J₀ '' closedBall (axisPoint (c i)) (r / 4)
  have hclosed : IsClosed (⋃ i, J₀ '' closedBall (axisPoint (c i)) (r / 4)) :=
    isClosed_iUnion_of_finite fun i =>
      ((isCompact_closedBall _ _).image hJ₀.contMDiff.continuous).isClosed
  have hV : IsOpen V := hU.sdiff hclosed
  obtain ⟨h, hh, hhK⟩ := exists_isIsotopicToIdIn_disjoint_of_subset_curves (κ := Unit) hk
    hKc.isClosed hKk (γ := fun _ => J₀ ∘ axisPoint) (S := fun _ => univ) (fun _ => convex_univ)
    (fun _ => (hJ₀.contMDiff.comp contDiff_axisPoint.contMDiff).contMDiffOn)
    (A := A) (by simp only [A, ← image_comp]; exact isCompact_Icc.image hsegc)
    (fun z hz => by
      obtain ⟨_, ⟨t, -, rfl⟩, rfl⟩ := hz
      exact mem_iUnion.2 ⟨(), t, trivial, rfl⟩)
    hB hBK hV fun z hz => by
      obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hz
      refine ⟨hJ₀U ⟨_, rfl⟩, fun hm => ?_⟩
      obtain ⟨i, u, hu, hue⟩ := mem_iUnion.1 hm
      rw [hJ₀i hue, mem_closedBall, dist_eq_norm, norm_axisPoint_sub] at hu
      have := (abs_sub_abs_le_abs_sub (c i) t).trans ((abs_sub_comm _ _).trans_le hu)
      linarith [hca i, abs_le.2 ht]
  obtain ⟨ψ, hψ⟩ := hh.exists_diffeomorph
  set J := h ∘ J₀
  have hJ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ J := fun u => by
    have := (hJ₀ u).comp (g := ψ) (hg := ψ.isLocalDiffeomorph _)
    rwa [hψ] at this
  have hexact : ∀ i, ∀ u ∈ closedBall (axisPoint (c i)) (r / 4), J u = G u := fun i u hu => by
    rw [show J u = h (J₀ u) from rfl,
      hh.apply_of_notMem fun hn => hn.2 (mem_iUnion.2 ⟨i, u, hu, rfl⟩),
      (hagree i u (closedBall_subset_closedBall (by linarith) hu)).2]
  refine ⟨J, hJ, hh.bijective.1.comp hJ₀i,
    range_subset_iff.2 fun u => (hh.mono sdiff_subset).mapsTo (hJ₀U ⟨u, rfl⟩), fun u => ?_,
    fun t ht => ?_, fun t s ht hs hsb he => ?_⟩
  · refine PreservesOrientationAt.comp (g := h)
      (hh.isCompactlyIsotopicToId.isOrientationPreserving _)
      ?_ (hh.contMDiff.mdifferentiableAt (by simp))
      ((hJ₀ u).contMDiffAt.mdifferentiableAt (by simp))
    exact PreservesOrientationAt.comp (g := g)
      (hg.isCompactlyIsotopicToId.isOrientationPreserving _) (hιo u)
      (hg.contMDiff.mdifferentiableAt (by simp)) ((hι u).contMDiffAt.mdifferentiableAt (by simp))
  · obtain ⟨i, rfl⟩ := hc t ht
    exact mem_of_superset (closedBall_mem_nhds _ (by linarith : 0 < r / 4)) (hexact i)
  by_cases hs4 : a + r / 4 ≤ |s|
  · have hsK : G (axisPoint s) ∈ K := mem_image_of_mem _ (mem_image_of_mem _ ⟨hs4, hsb⟩)
    by_cases ht4 : |t| ≤ a - r / 4
    · refine disjoint_left.1 hhK ?_ (show J (axisPoint t) ∈ K by rw [he]; exact hsK)
      refine mem_image_of_mem h ?_
      by_cases ht2 : |t| ≤ a - r / 2
      · exact .inr ⟨_, ⟨t, abs_le.1 ht2, rfl⟩, rfl⟩
      · exact .inl ⟨_, ⟨t, ⟨(not_le.1 ht2).le, ht4⟩, rfl⟩, rfl⟩
    · obtain ⟨i, hi⟩ := hnear t (r / 4) (abs_le.2 ⟨by linarith, by linarith⟩)
      rw [hexact i _ hi] at he
      have := injective_axisPoint (hGi (hagree i _
        (closedBall_subset_closedBall (by linarith) hi)).1 (hseg s hs.le hsb) he)
      rw [this] at ht
      linarith
  · obtain ⟨i, hi⟩ := hnear s (r / 4) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [← hexact i _ hi] at he
    have := injective_axisPoint ((hh.bijective.1.comp hJ₀i) he)
    rw [this] at ht
    linarith

end FarFloer.Sutured
