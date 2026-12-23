/-
The isotopy which carries frames onto others at the same insertions.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.FrameGerm
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.PlaneGerm

/-!
# Change of frames

Frames at the bulk insertions go onto any others at the same insertions by an isotopy of the world
sheet all whose stages keep the insertions and the directions of their germs: they are shrunk,
straightened near the insertion and expanded.

## Main definitions and results

* `DefectTQFT.FRS.KeepsGerm f b`: a map keeps the insertion `b` and the direction of its germ.
* `DefectTQFT.FRS.BulkFrame.exists_frameChange`: the isotopy.
-/

open CategoryTheory Set Function Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The map keeps the insertion and the direction of its germ. -/
def KeepsGerm (f : X.carrier → X.carrier) (b : X.Bulk) : Prop :=
  f (X.bulkPt b) = X.bulkPt b ∧ ∃ c > (0 : ℝ),
    (mfderiv (𝓡∂ 2) (𝓡∂ 2) f (X.bulkPt b) (X.bulkVec b) : EuclideanSpace ℝ (Fin 2)) =
      c • (X.bulkVec b : EuclideanSpace ℝ (Fin 2))

variable {b : X.Bulk}

/-- Maps which agree near the insertion keep it together. -/
theorem KeepsGerm.congr {f g : X.carrier → X.carrier} (h : KeepsGerm f b)
    (e : g =ᶠ[𝓝 (X.bulkPt b)] f) : KeepsGerm g b := by
  obtain ⟨h0, c, hc, hv⟩ := h
  exact ⟨e.self_of_nhds.trans h0, c, hc, by rw [e.mfderiv_eq]; exact hv⟩

/-- Composites keep the germ. -/
theorem KeepsGerm.comp {f g : X.carrier → X.carrier} (hg : KeepsGerm g b) (hf : KeepsGerm f b)
    (dg : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) g (X.bulkPt b))
    (df : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f (X.bulkPt b)) : KeepsGerm (g ∘ f) b := by
  obtain ⟨f0, a, ha, fv⟩ := hf
  obtain ⟨g0, c, hc, gv⟩ := hg
  refine ⟨(congrArg g f0).trans g0, a * c, mul_pos ha hc, ?_⟩
  have h := mfderiv_comp_apply (X.bulkPt b) (g := g) (f := f) (f0.symm ▸ dg) df (X.bulkVec b)
  refine h.trans ?_
  rw [f0]
  refine (congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) g (X.bulkPt b)) fv).trans ?_
  refine ((mfderiv (𝓡∂ 2) (𝓡∂ 2) g (X.bulkPt b)).map_smul a (X.bulkVec b)).trans ?_
  exact (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => a • w) gv).trans (smul_smul _ _ _)

namespace BulkFrame

variable (F F' : BulkFrame X b)

/-- An isotopy of the plane which keeps the origin and the second axis there keeps the germ,
read through a frame. -/
theorem keepsGerm_implant {ψ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)}
    {Ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier} {t : ℝ}
    (h : ∀ q ∈ F.dom, Ψ.toFun t (F q) = F (ψ.toFun t q)) (hψ : KeepsAxis (ψ.toFun t)) :
    KeepsGerm (Ψ.toFun t) b := by
  obtain ⟨h0, c, hc, hv⟩ := hψ
  obtain ⟨a, ha, ea⟩ := F.germ
  have hp : X.bulkPt b = F (0, 0) := F.map_zero.symm
  refine ⟨by rw [hp, h _ F.zero_mem_dom, h0], c, hc, ?_⟩
  have e := F.mfderiv_implant h F.zero_mem_dom (h0.symm ▸ F.zero_mem_dom) (0, 1)
  rw [h0, hv, map_smul] at e
  rw [show F.diff (0, 0) (0, 1) = a • (X.bulkVec b : EuclideanSpace ℝ (Fin 2)) from ea] at e
  rw [hp]
  have e' : a • (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Ψ.toFun t) (F (0, 0)) (X.bulkVec b) :
      EuclideanSpace ℝ (Fin 2)) = a • (c • (X.bulkVec b : EuclideanSpace ℝ (Fin 2))) := by
    exact ((mfderiv (𝓡∂ 2) (𝓡∂ 2) (Ψ.toFun t) (F (0, 0))).map_smul a (X.bulkVec b)).symm.trans
      (e.trans (smul_comm c a (X.bulkVec b : EuclideanSpace ℝ (Fin 2))))
  exact smul_right_injective _ ha.ne' e'

/-- The change of coordinates from a frame to another, near the insertion. -/
theorem exists_coordChange :
    ∃ (g : ℝ × ℝ → ℝ × ℝ) (W : Set (ℝ × ℝ)) (p q e : ℝ), IsOpen W ∧ (0, 0) ∈ W ∧
      ContDiffOn ℝ ∞ g W ∧ g (0, 0) = (0, 0) ∧ 0 < p ∧ 0 < e ∧
      HasFDerivAt g (triangularMap p q e) (0, 0) ∧
      ∀ y ∈ W, g y ∈ F.dom ∧ y ∈ F'.dom ∧ F (g y) = F' y := by
  have hloc : ∀ y ∈ F.dom, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ F y := fun y hy =>
    F.isLocalDiffeomorphAt hy
  set W : Set (ℝ × ℝ) := F'.dom ∩ F'.toFun ⁻¹' (F.toFun '' F.dom)
  have hW : IsOpen W := F'.contMDiffOn.continuousOn.isOpen_inter_preimage F'.isOpen_dom
    (Manifold.isOpen_image_of_isLocalDiffeomorphAt F.isOpen_dom hloc)
  have h0W : ((0, 0) : ℝ × ℝ) ∈ W := ⟨F'.zero_mem_dom, (0, 0), F.zero_mem_dom,
    F.map_zero.trans F'.map_zero.symm⟩
  set g : ℝ × ℝ → ℝ × ℝ := fun y => invFunOn F.toFun F.dom (F' y)
  have hg : ∀ y ∈ W, g y ∈ F.dom ∧ F (g y) = F' y := fun y hy =>
    ⟨invFunOn_mem hy.2, invFunOn_eq hy.2⟩
  have hg0 : g (0, 0) = (0, 0) := by
    show invFunOn F.toFun F.dom (F'.toFun (0, 0)) = _
    rw [F'.map_zero, ← F.map_zero]
    exact F.injOn.leftInvOn_invFunOn F.zero_mem_dom
  have hgs : ∀ y ∈ W, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g y := fun y hy => by
    obtain ⟨z, hz, e⟩ := hy.2
    have h1 := (Manifold.isLocalDiffeomorphAt_invFunOn F.isOpen_dom F.injOn hz
      (hloc z hz)).contMDiffAt
    rw [e] at h1
    exact h1.comp y (F'.contMDiffOn.contMDiffAt (F'.isOpen_dom.mem_nhds hy.1))
  obtain ⟨p, q, e, hp, he, hpq⟩ := exists_germChange F F'
  refine ⟨g, W, p, q, e, hW, h0W, fun y hy => (hgs y hy).contDiffAt.contDiffWithinAt, hg0, hp, he,
    ?_, fun y hy => ⟨(hg y hy).1, hy.1, (hg y hy).2⟩⟩
  have hd : DifferentiableAt ℝ g (0, 0) := (hgs _ h0W).contDiffAt.differentiableAt (by simp)
  refine hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  refine (F.bijective_diff F.zero_mem_dom).1 ?_
  have hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F.toFun (g (0, 0)) := by
    rw [hg0]
    exact (F.contMDiffOn.contMDiffAt
      (F.isOpen_dom.mem_nhds F.zero_mem_dom)).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp_apply ((0, 0) : ℝ × ℝ) hF ((hgs _ h0W).mdifferentiableAt (by simp)) v
  rw [Filter.EventuallyEq.mfderiv_eq (f := F'.toFun) (f₁ := F.toFun ∘ g)
    (eventually_of_mem (hW.mem_nhds h0W) fun y hy => (hg y hy).2), hg0, mfderiv_eq_fderiv] at h1
  exact h1.symm.trans ((hpq v).trans (congrArg _ (Prod.ext (by simp [triangularMap])
    (by simp [triangularMap]))))

/-- One insertion: shrink, straighten, expand. -/
theorem exists_frameStages :
    ∃ ψ₁ ψ₂ ψ₃ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier,
      ψ₁.support ⊆ F '' F.dom ∧ ψ₂.support ⊆ F '' F.dom ∧ ψ₃.support ⊆ F' '' F'.dom ∧
      (∀ᶠ q in 𝓝ˢ frameRect, ψ₃.toFun 1 (ψ₂.toFun 1 (ψ₁.toFun 1 (F q))) = F' q) ∧
      ∀ t, KeepsGerm (ψ₁.toFun t) b ∧ KeepsGerm (ψ₂.toFun t) b ∧ KeepsGerm (ψ₃.toFun t) b := by
  have hK : IsCompact frameRect := isCompact_Icc.prod isCompact_Icc
  have h0K : ((0, 0) : ℝ × ℝ) ∈ frameRect := by constructor <;> norm_num
  have hconv : ∀ y ∈ frameRect, ∀ c ∈ Icc (0 : ℝ) 1, c • y ∈ frameRect := fun y hy c hc =>
    ((convex_Icc _ _).prod (convex_Icc _ _)).smul_mem_of_zero_mem h0K hy hc
  obtain ⟨g, W, p, q, e, hW, h0W, hgs, hg0, hp, he, hgd, hg⟩ := exists_coordChange F F'
  obtain ⟨R, hR, hlin⟩ := exists_triangularIsotopy F.isOpen_dom F.zero_mem_dom hW h0W hgs hg0 hp
    he hgd
  obtain ⟨R', hR', hRW⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hW.mem_nhds h0W)
    (Metric.ball_mem_nhds ((0, 0) : ℝ × ℝ) hR))
  obtain ⟨ε, hε, hεk⟩ : ∃ ε > (0 : ℝ), ∀ y ∈ frameRect, ε * ‖y‖ < R' := by
    obtain ⟨Cr, hCr⟩ := hK.isBounded.exists_norm_le
    refine ⟨R' / (|Cr| + 1), by positivity, fun y hy => ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left ((hCr y hy).trans_lt (by linarith [le_abs_self Cr])) hR'
  set c := min ε 1
  have hc : 0 < c := lt_min hε one_pos
  have hsmall : ∀ y ∈ frameRect, c • y ∈ W ∧ c • y ∈ Metric.ball ((0, 0) : ℝ × ℝ) R :=
    fun y hy => hRW (by
      rw [Metric.mem_ball, show ((0, 0) : ℝ × ℝ) = 0 from rfl, dist_zero_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos hc]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans_lt (hεk y hy))
  set K := (fun y => c • y) '' frameRect with hKdef
  have hKc : IsCompact K := hK.image (continuous_const_smul c)
  have h0Kc : ((0, 0) : ℝ × ℝ) ∈ K := ⟨(0, 0), h0K, by simp⟩
  obtain ⟨φ₁, hφ₁, e₁, k₁⟩ := exists_scaleIsotopy hK h0K F.isOpen_dom hc fun r hr y hy =>
    F.rect_subset (hconv y hy _ ⟨by nlinarith [mul_nonneg hr.1 hc.le, hr.2],
      by nlinarith [min_le_right ε 1, hr.1]⟩)
  obtain ⟨φ₂, hφ₂, e₂, k₂⟩ := hlin K hKc h0Kc (by rintro _ ⟨y, hy, rfl⟩; exact (hsmall y hy).2)
  obtain ⟨φ₃, hφ₃, e₃, k₃⟩ := exists_scaleIsotopy hKc h0Kc F'.isOpen_dom (inv_pos.2 hc)
    fun r hr y hy => by
      obtain ⟨z, hz, rfl⟩ := hy
      rw [smul_smul]
      refine F'.rect_subset (hconv z hz _ ⟨?_, ?_⟩)
      · have := mul_nonneg hr.1 (inv_pos.2 hc).le
        exact mul_nonneg (by linarith [hr.2]) hc.le
      · rw [show (1 + r * (c⁻¹ - 1)) * c = c + r * (1 - c) by field_simp]
        nlinarith [min_le_right ε 1, hr.2]
  obtain ⟨ψ₁, s₁, a₁⟩ := F.exists_implant φ₁ hφ₁
  obtain ⟨ψ₂, s₂, a₂⟩ := F.exists_implant φ₂ hφ₂
  obtain ⟨ψ₃, s₃, a₃⟩ := F'.exists_implant φ₃ hφ₃
  refine ⟨ψ₁, ψ₂, ψ₃, s₁ ▸ image_mono hφ₁, s₂ ▸ image_mono hφ₂, s₃ ▸ image_mono hφ₃, ?_, fun t =>
    ⟨F.keepsGerm_implant (a₁ t) (k₁ t), F.keepsGerm_implant (a₂ t) (k₂ t),
      F'.keepsGerm_implant (a₃ t) (k₃ t)⟩⟩
  rw [eventually_nhdsSet_iff_forall]
  intro y hy
  have hsc : Tendsto (fun y : ℝ × ℝ => c • y) (𝓝 y) (𝓝ˢ K) :=
    ((continuous_const_smul c).tendsto y).mono_right (nhds_le_nhdsSet ⟨y, hy, rfl⟩)
  filter_upwards [e₁.filter_mono (nhds_le_nhdsSet hy), hsc.eventually e₂, hsc.eventually e₃,
    F.isOpen_dom.mem_nhds (F.rect_subset hy),
    ((continuous_const_smul c).tendsto y).eventually (hW.mem_nhds (hsmall y hy).1),
    ((continuous_const_smul c).tendsto y).eventually (F.isOpen_dom.mem_nhds
      (F.rect_subset (hconv y hy c ⟨hc.le, min_le_right _ _⟩)))] with z h₁ h₂ h₃ hz hzW hzF
  obtain ⟨-, hzF', hgz⟩ := hg _ hzW
  rw [a₁ 1 z hz, h₁, a₂ 1 _ hzF, h₂, hgz, a₃ 1 _ hzF', h₃, inv_smul_smul₀ hc.ne']

/-- **The change of frames**: an isotopy which carries every frame onto the other one at the same
insertion, all stages keeping the insertions and their germs. -/
theorem exists_frameChange (F F₀ : ∀ b, BulkFrame X b)
    (hF : ∀ b b', b ≠ b' → Disjoint (F b '' (F b).dom) (F b' '' (F b').dom))
    (hF₀ : ∀ b b', b ≠ b' → Disjoint (F₀ b '' (F₀ b).dom) (F₀ b' '' (F₀ b').dom)) :
    ∃ Ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier,
      (∀ b, ∀ᶠ q in 𝓝ˢ frameRect, Ψ.toFun 1 (F b q) = F₀ b q) ∧
      ∀ t b, KeepsGerm (Ψ.toFun t) b := by
  classical
  choose ψ₁ ψ₂ ψ₃ s₁ s₂ s₃ hend hkeep using fun b => exists_frameStages (F b) (F₀ b)
  have stage : ∀ (G : ∀ b, BulkFrame X b),
      (∀ b b', b ≠ b' → Disjoint (G b '' (G b).dom) (G b' '' (G b').dom)) →
      ∀ φ : X.Bulk → Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier,
      (∀ b, (φ b).support ⊆ G b '' (G b).dom) → (∀ t b, KeepsGerm ((φ b).toFun t) b) →
      ∃ Φ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier,
        (∀ b, ∀ x ∈ G b '' (G b).dom, ∀ t, Φ.toFun t x = (φ b).toFun t x) ∧
        ∀ t b, KeepsGerm (Φ.toFun t) b := by
    intro G hG φ hsup hk
    obtain ⟨Φ, hΦs, hΦ⟩ := Clasper.SupportedIsotopy.exists_disjointUnion φ fun i j hij =>
      (hG i j hij).mono (hsup i) (hsup j)
    have hon : ∀ b, ∀ x ∈ G b '' (G b).dom, ∀ t, Φ.toFun t x = (φ b).toFun t x := by
      intro b x hx t
      by_cases h : x ∈ (φ b).support
      · exact hΦ b x h t
      rw [(φ b).fixed t x h]
      refine Φ.fixed t x fun hU => ?_
      rw [hΦs] at hU
      obtain ⟨b', hb'⟩ := mem_iUnion.1 hU
      rcases eq_or_ne b' b with rfl | hne
      · exact h hb'
      · exact disjoint_left.1 (hG b' b hne) (hsup b' hb') hx
    refine ⟨Φ, hon, fun t b => (hk t b).congr ?_⟩
    have hmem : G b '' (G b).dom ∈ 𝓝 (X.bulkPt b) := by
      rw [← (G b).map_zero]
      exact (Manifold.isOpen_image_of_isLocalDiffeomorphAt (G b).isOpen_dom fun y hy =>
        (G b).isLocalDiffeomorphAt hy).mem_nhds ⟨_, (G b).zero_mem_dom, rfl⟩
    exact eventually_of_mem hmem fun x hx => hon b x hx t
  obtain ⟨Φ₁, on₁, g₁⟩ := stage F hF ψ₁ s₁ fun t b => (hkeep b t).1
  obtain ⟨Φ₂, on₂, g₂⟩ := stage F hF ψ₂ s₂ fun t b => (hkeep b t).2.1
  obtain ⟨Φ₃, on₃, g₃⟩ := stage F₀ hF₀ ψ₃ s₃ fun t b => (hkeep b t).2.2
  refine ⟨(Φ₁.trans Φ₂).trans Φ₃, fun b => ?_, fun t b => ?_⟩
  · have hdom : ∀ᶠ q in 𝓝ˢ frameRect, q ∈ (F b).dom ∧ q ∈ (F₀ b).dom :=
      ((F b).isOpen_dom.inter (F₀ b).isOpen_dom).mem_nhdsSet.2
        fun q hq => ⟨(F b).rect_subset hq, (F₀ b).rect_subset hq⟩
    filter_upwards [hend b, hdom] with q hq ⟨hqd, hqd'⟩
    have hmem : ∀ {G : BulkFrame X b} {φ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier} {x}
        (t : ℝ), φ.support ⊆ G '' G.dom → (φ.toFun t x ∈ G '' G.dom ↔ x ∈ G '' G.dom) := by
      intro G φ x t h
      by_cases hx : x ∈ φ.support
      · exact iff_of_true (h (φ.mapsTo_support t hx)) (h hx)
      · rw [φ.fixed t x hx]
    show Φ₃.toFun 1 (Φ₂.toFun 1 (Φ₁.toFun 1 (F b q))) = F₀ b q
    rw [on₁ b _ ⟨q, hqd, rfl⟩, on₂ b _ ((hmem 1 (s₁ b)).2 ⟨q, hqd, rfl⟩), on₃ b, hq]
    exact (hmem 1 (s₃ b)).1 (hq.symm ▸ ⟨q, hqd', rfl⟩)
  · have hd : ∀ (Φ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier) x,
        MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (Φ.toFun t) x := fun Φ x =>
      (Φ.contMDiff t).mdifferentiable (by simp) x
    exact (g₃ t b).comp ((g₂ t b).comp (g₁ t b) (hd Φ₂ _) (hd Φ₁ _)) (hd Φ₃ _)
      ((hd Φ₂ _).comp _ (hd Φ₁ _))

end BulkFrame

end DefectTQFT.FRS

end
