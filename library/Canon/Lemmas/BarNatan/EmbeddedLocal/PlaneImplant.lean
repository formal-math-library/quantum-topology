/-
A small change of a surface near a point depends only on the component of the point.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.PlaneWindow
import Canon.Lemmas.Manifold.BallNormaliseKeeping
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Implant
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Window
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Changing a surface near a point

Let `M` be a set that agrees with the plane at height `0` outside the unit ball, and that is its own
mirror image.  If a surface `U` is this plane in a window, then `M` may be put in its place.  Up to
isotopy the result depends only on the component of `U` on which the change is made, neither on the
window nor on its orientation.

## Main definitions

* `RefinedNotions.EmbeddedLocal.IsotopicIn Ω X Y`: an isotopy with compact support in `Ω` carries
  `X` to `Y`.
* `RefinedNotions.EmbeddedLocal.implant e U M`: the set `U` with `M` put in by the window `e`.

## Main results

* `RefinedNotions.EmbeddedLocal.IsPlaneModel.isotopicIn_implant`: the change depends only on the
  component.
-/

open Set Function Filter Metric Topology Manifold FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- An isotopy with compact support in `Ω` carries the set `X` to the set `Y`. -/
def IsotopicIn (Ω X Y : Set (ℂ × ℝ)) : Prop :=
  ∃ Θ : ℝ → ℂ × ℝ → ℂ × ℝ, IsSupportedFamily Ω Θ ∧ ∀ x, Θ 1 x ∈ Y ↔ x ∈ X

variable {Ω X Y Z U M : Set (ℂ × ℝ)} {e e' : ℂ × ℝ → ℂ × ℝ}

theorem IsotopicIn.refl (Ω X : Set (ℂ × ℝ)) : IsotopicIn Ω X X :=
  ⟨_, .refl Ω, fun _ => Iff.rfl⟩

theorem IsotopicIn.symm (h : IsotopicIn Ω X Y) : IsotopicIn Ω Y X := by
  obtain ⟨Θ, hΘ, h⟩ := h
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  exact ⟨Θ', hΘ', fun x => by rw [← h, (hinv 1 x).2]⟩

theorem IsotopicIn.trans (h : IsotopicIn Ω X Y) (h' : IsotopicIn Ω Y Z) : IsotopicIn Ω X Z := by
  obtain ⟨Θ, hΘ, h⟩ := h
  obtain ⟨Θ', hΘ', h'⟩ := h'
  exact ⟨_, hΘ'.comp hΘ, fun x => by rw [h', h]⟩

/-- The set `U` with the set `M` put in by the window `e`. -/
def implant (e : ℂ × ℝ → ℂ × ℝ) (U M : Set (ℂ × ℝ)) : Set (ℂ × ℝ) :=
  U \ range e ∪ e '' M

theorem mem_implant (he : Injective e) {q : ℂ × ℝ} : e q ∈ implant e U M ↔ q ∈ M := by
  simp [implant, he.mem_set_image]

theorem mem_implant_of_notMem {p : ℂ × ℝ} (hp : p ∉ range e) : p ∈ implant e U M ↔ p ∈ U := by
  simp only [implant, mem_union, Set.mem_sdiff, hp, not_false_eq_true, and_true,
    or_iff_left_iff_imp]
  exact fun h => absurd (image_subset_range _ _ h) hp

/-- An isotopy of the model is an isotopy of the set into which it is put. -/
theorem IsotopicIn.implant {M' : Set (ℂ × ℝ)} (he : IsWindow Ω e) (h : IsotopicIn univ M M') :
    IsotopicIn Ω (implant e U M) (EmbeddedLocal.implant e U M') := by
  obtain ⟨Θ, hΘ, h⟩ := h
  obtain ⟨R, hR, hRe⟩ := hΘ.exists_conj isOpen_univ he.contDiff.contDiffOn he.injective.injOn
    fun x _ => he.bijective_fderiv x
  rw [image_univ] at hR
  refine ⟨R, hR.mono he.range_subset, fun p => ?_⟩
  by_cases hp : p ∈ range e
  · obtain ⟨q, rfl⟩ := hp
    rw [hRe 1 q (mem_univ q), mem_implant he.injective, mem_implant he.injective, h]
  · rw [hR.eq_of_notMem 1 hp, mem_implant_of_notMem hp, mem_implant_of_notMem hp]

/-- Outside the ball in the window nothing changes. -/
theorem mem_implant_of_notMem_image (he : Injective e) (hU : ∀ q, e q ∈ U ↔ q.2 = 0)
    (hM : ∀ q ∉ closedBall (0 : ℂ × ℝ) 1, q ∈ M ↔ q.2 = 0) {p : ℂ × ℝ}
    (hp : p ∉ e '' closedBall 0 1) : p ∈ implant e U M ↔ p ∈ U := by
  by_cases hpe : p ∈ range e
  · obtain ⟨q, rfl⟩ := hpe
    rw [mem_implant he, hU, hM q fun h => hp (mem_image_of_mem e h)]
  · exact mem_implant_of_notMem hpe

/-- The derivative at the origin of a map that respects the plane respects it. -/
theorem fderiv_snd_eq_zero {ψ : ℂ × ℝ → ℂ × ℝ} (hψ : DifferentiableAt ℝ ψ 0)
    (h : ∀ᶠ x in 𝓝 (0 : ℂ × ℝ), x.2 = 0 → (ψ x).2 = 0) (v : ℂ) :
    (fderiv ℝ ψ 0 (v, 0)).2 = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => (ψ (s • (v, (0 : ℝ)))).2) (fderiv ℝ ψ 0 (v, 0)).2 0 := by
    have h2 : HasDerivAt (fun s : ℝ => s • (v, (0 : ℝ))) (v, (0 : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (v, (0 : ℝ))
    have h3 : HasFDerivAt ψ (fderiv ℝ ψ 0) ((0 : ℝ) • (v, (0 : ℝ))) := by
      rw [zero_smul]
      exact hψ.hasFDerivAt
    exact hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ) (h3.comp_hasDerivAt (0 : ℝ) h2)
  refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
  have h4 : Tendsto (fun s : ℝ => s • (v, (0 : ℝ))) (𝓝 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => s • (v, (0 : ℝ)) := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [h4.eventually h] with s hs using hs (by simp)

/-- Let the unit ball of the window `e'` lie in the window `e`.  Then what is put in by `e'` may be
put in by `e`, up to an orthogonal change of the coordinates. -/
theorem exists_isotopicIn_implant (he : IsWindow Ω e) (he' : IsWindow Ω e')
    (hU : ∀ q, e q ∈ U ↔ q.2 = 0) (hU' : ∀ q, e' q ∈ U ↔ q.2 = 0)
    (hee : ∀ q ∈ closedBall (0 : ℂ × ℝ) 1, e' q ∈ range e)
    (hM : ∀ q ∉ closedBall (0 : ℂ × ℝ) 1, q ∈ M ↔ q.2 = 0) :
    ∃ (c : ℂ ≃ₗᵢ[ℝ] ℂ) (s : ℝ), (c = .refl ℝ ℂ ∨ c = Complex.conjLIE) ∧ (s = 1 ∨ s = -1) ∧
      IsotopicIn Ω (implant e U {q | (c q.1, s * q.2) ∈ M}) (implant e' U M) := by
  obtain ⟨hro, g, hg, hge, -⟩ := he.exists_inverse
  -- the change of the coordinates
  set W : Set (ℂ × ℝ) := e' ⁻¹' range e with hWdef
  have hW : IsOpen W := hro.preimage he'.contDiff.continuous
  set φ : ℂ × ℝ → ℂ × ℝ := fun q => g (e' q) with hφdef
  have hφ : ContDiffOn ℝ ∞ φ W := hg.comp he'.contDiff.contDiffOn fun q hq => hq
  have heφ : ∀ q ∈ W, e (φ q) = e' q := by
    rintro q ⟨x, hx⟩
    simp only [φ, ← hx, hge]
  have hφi : InjOn φ W := fun x hx y hy h => he'.injective (by rw [← heφ x hx, h, heφ y hy])
  have hφ2 : ∀ q ∈ W, (φ q).2 = 0 ↔ q.2 = 0 := fun q hq => by rw [← hU, heφ q hq, hU']
  have hφd : ∀ q ∈ W, DifferentiableAt ℝ φ q := fun q hq =>
    (hφ.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)
  have hφb : ∀ q ∈ W, Bijective (fderiv ℝ φ q) := fun q hq => by
    have h1 : fderiv ℝ e' q = (fderiv ℝ e (φ q)).comp (fderiv ℝ φ q) := by
      rw [← fderiv_comp q (he.contDiff.differentiable (by simp) _) (hφd q hq)]
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hW.mem_nhds hq] with y hy using (heφ y hy).symm
    have h2 := he'.bijective_fderiv q
    rw [h1, ContinuousLinearMap.coe_comp] at h2
    exact (he.bijective_fderiv (φ q)).of_comp_iff' _ |>.1 h2
  have h0 : (0 : ℂ × ℝ) ∈ W := hee 0 (mem_closedBall_self zero_le_one)
  set L := fderiv ℝ φ 0 with hL
  have hLv : ∀ v : ℂ, (L (v, 0)).2 = 0 := fderiv_snd_eq_zero (hφd 0 h0) <| by
    filter_upwards [hW.mem_nhds h0] with q hq using (hφ2 q hq).2
  have hLt : ∀ t : ℝ, (L (0, t)).2 = t * (L (0, 1)).2 := fun t => by
    have : ((0 : ℂ), t) = t • ((0 : ℂ), (1 : ℝ)) := by simp
    rw [this, map_smul]
    rfl
  have hμ : (L (0, 1)).2 ≠ 0 := fun h => by
    obtain ⟨x, hx⟩ := (hφb 0 h0).2 (0, 1)
    have h1 : L x = L (x.1, 0) + L (0, x.2) := by rw [← map_add]; simp
    have h2 := congrArg Prod.snd (h1.symm.trans hx)
    simp [hLv, hLt x.2, h] at h2
  set A : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ ℝ).comp
    (L.comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) with hA
  have hAd : A.det ≠ 0 := by
    have h1 : Injective A := (injective_iff_map_eq_zero A).2 fun v hv => by
      have h2 : L (v, 0) = 0 := Prod.ext hv (hLv v)
      exact congrArg Prod.fst ((map_eq_zero_iff L (hφb 0 h0).1).1 h2)
    exact (LinearMap.isUnit_det _ ((LinearMap.isUnit_iff_ker_eq_bot _).2
      (LinearMap.ker_eq_bot.2 h1))).ne_zero
  obtain ⟨c, hc, hcd⟩ : ∃ c : ℂ ≃ₗᵢ[ℝ] ℂ, (c = .refl ℝ ℂ ∨ c = Complex.conjLIE) ∧
      0 < A.det * LinearMap.det (c.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := by
    rcases hAd.lt_or_gt with h | h
    · exact ⟨_, Or.inr rfl, by rw [Complex.det_conjLIE]; linarith⟩
    · exact ⟨_, Or.inl rfl, by simpa using h⟩
  obtain ⟨s, hs, hsd⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * (L (0, 1)).2 := by
    rcases hμ.lt_or_gt with h | h
    exacts [⟨-1, Or.inr rfl, by linarith⟩, ⟨1, Or.inl rfl, by linarith⟩]
  refine ⟨c, s, hc, hs, ?_⟩
  have hcc : ∀ z, c (c z) = z := by rcases hc with rfl | rfl <;> simp
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  let σ : ℂ × ℝ →L[ℝ] ℂ × ℝ := (c : ℂ →L[ℝ] ℂ).prodMap (s • ContinuousLinearMap.id ℝ ℝ)
  have hσ : ∀ q, σ q = (c q.1, s * q.2) := fun _ => rfl
  have hσσ : ∀ q, σ (σ q) = q := fun q => by
    rw [hσ, hσ]
    exact Prod.ext (hcc _) (by simp only; rw [← mul_assoc, hss, one_mul])
  have hσb : ∀ q, σ q ∈ closedBall (0 : ℂ × ℝ) 1 ↔ q ∈ closedBall (0 : ℂ × ℝ) 1 := fun q => by
    have : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    simp [hσ, Prod.norm_def, this]
  have hσ2 : ∀ q, (σ q).2 = 0 ↔ q.2 = 0 := fun q => by
    have : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    simp [hσ, this]
  have hLσ : fderiv ℝ (φ ∘ σ) 0 = L.comp σ := by
    rw [fderiv_comp 0 (by rw [map_zero]; exact hφd 0 h0) σ.differentiableAt, σ.fderiv, map_zero]
  obtain ⟨Θ, hΘ, hΘ2, hΘσ⟩ := exists_supportedFamily_eqOn_ball_keeping (ψ := φ ∘ σ)
    (hW.preimage σ.continuous) (fun q hq => hee _ ((hσb q).2 hq))
    (hφ.comp σ.contDiff.contDiffOn fun q hq => hq)
    (fun x hx y hy h => by rw [← hσσ x, hφi hx hy h, hσσ])
    (fun x hx => by
      rw [fderiv_comp x (hφd _ hx) σ.differentiableAt, σ.fderiv, ContinuousLinearMap.coe_comp]
      exact (hφb _ hx).comp (bijective_iff_has_inverse.2 ⟨σ, hσσ, hσσ⟩))
    (fun x hx => (hφ2 _ hx).trans (hσ2 x))
    (by
      rw [hLσ]
      have h1 : (ContinuousLinearMap.fst ℝ ℂ ℝ).comp ((L.comp σ).comp
          (ContinuousLinearMap.inl ℝ ℂ ℝ)) = A.comp (c : ℂ →L[ℝ] ℂ) := by
        ext1 v
        simp [hA, hσ]
      rw [h1]
      exact hcd.trans_eq (LinearMap.det_comp _ _).symm)
    (by
      rw [hLσ, ContinuousLinearMap.comp_apply, hσ]
      simpa [hLt s] using hsd)
  refine IsotopicIn.trans (IsotopicIn.implant (M' := Θ 1 '' {q | (c q.1, s * q.2) ∈ M}) he
    ⟨Θ, hΘ, fun x => (hΘ.bijective 1).1.mem_set_image⟩) ?_
  have hΘe : ∀ y ∈ closedBall (0 : ℂ × ℝ) 1, e (Θ 1 y) = e' (σ y) := fun y hy => by
    rw [hΘσ.self_of_nhdsSet y hy]
    exact heφ _ (hee _ ((hσb y).2 hy))
  have key : EmbeddedLocal.implant e U (Θ 1 '' {q | (c q.1, s * q.2) ∈ M}) =
      EmbeddedLocal.implant e' U M := by
    ext p
    by_cases hp : p ∈ range e
    · obtain ⟨x, rfl⟩ := hp
      obtain ⟨y, rfl⟩ := (hΘ.bijective 1).2 x
      rw [mem_implant he.injective, (hΘ.bijective 1).1.mem_set_image]
      by_cases hy : y ∈ closedBall (0 : ℂ × ℝ) 1
      · rw [hΘe y hy, mem_implant he'.injective]
        rfl
      · rw [mem_implant_of_notMem_image he'.injective hU' hM, hU, hΘ2]
        · exact (hM (σ y) fun h => hy ((hσb y).1 h)).trans (hσ2 y)
        · rintro ⟨z, hz, hzy⟩
          rw [← hσσ z, ← hΘe _ ((hσb z).2 hz)] at hzy
          exact hy ((hΘ.bijective 1).1 (he.injective hzy) ▸ (hσb z).2 hz)
    · rw [mem_implant_of_notMem hp, mem_implant_of_notMem_image he'.injective hU' hM]
      rintro ⟨z, hz, rfl⟩
      exact hp (hee z hz)
  rw [key]
  exact .refl _ _

/-- A set in space that is up to isotopy its own mirror image, and agrees with the plane at height
`0` outside the unit ball. -/
structure IsPlaneModel (M : Set (ℂ × ℝ)) : Prop where
  mem_iff : ∀ q ∉ closedBall (0 : ℂ × ℝ) 1, q ∈ M ↔ q.2 = 0
  conj_mem_iff : ∀ q : ℂ × ℝ, (Complex.conjLIE q.1, q.2) ∈ M ↔ q ∈ M
  isotopicIn_neg : IsotopicIn univ {q : ℂ × ℝ | (q.1, -q.2) ∈ M} M

/-- Windows on the same region of the surface put in the same set, up to isotopy. -/
theorem IsPlaneModel.isotopicIn_implant_of_mem (hM : IsPlaneModel M) (he : IsWindow Ω e)
    (he' : IsWindow Ω e') (hU : ∀ q, e q ∈ U ↔ q.2 = 0) (hU' : ∀ q, e' q ∈ U ↔ q.2 = 0)
    (hee : e' 0 ∈ range e) : IsotopicIn Ω (implant e U M) (implant e' U M) := by
  have key : ∀ {f f' : ℂ × ℝ → ℂ × ℝ}, IsWindow Ω f → IsWindow Ω f' → (∀ q, f q ∈ U ↔ q.2 = 0) →
      (∀ q, f' q ∈ U ↔ q.2 = 0) → (∀ q ∈ closedBall (0 : ℂ × ℝ) 1, f' q ∈ range f) →
      IsotopicIn Ω (implant f U M) (implant f' U M) := fun hf hf' h h' hff => by
    obtain ⟨c, s, hc, hs, hcs⟩ := exists_isotopicIn_implant hf hf' h h' hff hM.mem_iff
    refine IsotopicIn.trans (IsotopicIn.implant hf (IsotopicIn.symm ?_)) hcs
    have h1 : {q : ℂ × ℝ | (c q.1, s * q.2) ∈ M} = {q : ℂ × ℝ | (q.1, s * q.2) ∈ M} := by
      rcases hc with rfl | rfl
      · rfl
      · exact Set.ext fun q => hM.conj_mem_iff (q.1, s * q.2)
    rw [h1]
    rcases hs with rfl | rfl
    · simpa using IsotopicIn.refl univ M
    · simpa using hM.isotopicIn_neg
  obtain ⟨r, hr, hre⟩ := nhds_basis_closedBall.mem_iff.1
    (he'.contDiff.continuous.continuousAt.preimage_mem_nhds
      (he.isOpenEmbedding.isOpen_range.mem_nhds hee))
  have hr' : IsWindow Ω (e' ∘ fun q => r • q) := he'.comp_of_inverse (g := fun q => r⁻¹ • q)
    (contDiff_const_smul r) (contDiff_const_smul r⁻¹) (fun q => inv_smul_smul₀ hr.ne' q)
    (fun q => smul_inv_smul₀ hr.ne' q)
  have hUr : ∀ q, (e' ∘ fun q => r • q) q ∈ U ↔ q.2 = 0 := fun q => by
    simp [hU', hr.ne']
  refine (key he hr' hU hUr fun q hq => hre ?_).trans (key he' hr' hU' hUr fun q _ => ⟨_, rfl⟩).symm
  rw [mem_closedBall_zero_iff] at hq ⊢
  rw [norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_le_of_le_one_right hr.le hq

/-- **A small change depends only on the component.**  If a set that is its own mirror image is put
into a surface by two windows on the same component, then the results are isotopic. -/
theorem IsPlaneModel.isotopicIn_implant (hM : IsPlaneModel M) (hΩ : IsOpen Ω)
    (hs : ∀ p ∈ U ∩ Ω, IsSurfaceAt U p) (he : IsWindow Ω e) (he' : IsWindow Ω e')
    (hU : ∀ q, e q ∈ U ↔ q.2 = 0) (hU' : ∀ q, e' q ∈ U ↔ q.2 = 0)
    (hc : e' 0 ∈ connectedComponentIn (U ∩ Ω) (e 0)) :
    IsotopicIn Ω (implant e U M) (implant e' U M) := by
  have h0 : e 0 ∈ U ∩ Ω := ⟨(hU 0).2 rfl, he.range_subset ⟨0, rfl⟩⟩
  have hw : ∀ p ∈ connectedComponentIn (U ∩ Ω) (e 0),
      ∃ f, IsWindow Ω f ∧ f 0 = p ∧ ∀ q, f q ∈ U ↔ q.2 = 0 := fun p hp => by
    have hp' := connectedComponentIn_subset _ _ hp
    exact ComparisonTheorems.WehrliEmbedded.exists_planeWindow (hs p hp') hp'.1 hΩ hp'.2
  let R : ℂ × ℝ → ℂ × ℝ → Prop := fun x y => ∀ f f' : ℂ × ℝ → ℂ × ℝ, IsWindow Ω f → IsWindow Ω f' →
    (∀ q, f q ∈ U ↔ q.2 = 0) → (∀ q, f' q ∈ U ↔ q.2 = 0) → f 0 = x → f' 0 = y →
    IsotopicIn Ω (implant f U M) (implant f' U M)
  refine isPreconnected_connectedComponentIn.induction₂ (s := connectedComponentIn (U ∩ Ω) (e 0)) R
    (fun x hx => ?_) (fun x y z _ hy _ hxy hyz f f' hf hf' h h' hfx hfz => ?_)
    (fun x y _ _ hxy f f' hf hf' h h' hfx hfy => (hxy f' f hf' hf h' h hfy hfx).symm)
    (mem_connectedComponentIn h0) hc e e' he he' hU hU' rfl rfl
  · obtain ⟨g, hg, hgx, hgU⟩ := hw x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hg.isOpenEmbedding.isOpen_range.mem_nhds ⟨0, hgx⟩)]
      with y hy f f' hf hf' h h' hfx hfy
    exact (hM.isotopicIn_implant_of_mem hg hf hgU h (by rw [hfx, ← hgx]; exact ⟨0, rfl⟩)).symm.trans
      (hM.isotopicIn_implant_of_mem hg hf' hgU h' (by rwa [hfy]))
  · obtain ⟨g, hg, hgy, hgU⟩ := hw y hy
    exact (hxy f g hf hg h hgU hfx hgy).trans (hyz g f' hg hf' hgU h' hgy hfz)

end RefinedNotions.EmbeddedLocal
