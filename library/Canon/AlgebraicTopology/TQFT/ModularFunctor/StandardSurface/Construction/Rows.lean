import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Defs
import Mathlib.RingTheory.SimpleRing.Principal

noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction

namespace Rows

/-- the plane ℂ as ℝ², an isometry -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)
def iso : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr

lemma norm_iso (z : ℂ) : ‖iso z‖ = ‖z‖ := iso.norm_map z
lemma norm_iso_symm (v : E2) : ‖iso.symm v‖ = ‖v‖ := iso.symm.norm_map v

/-- a unit complex number as a point of the circle -/
def mkC (z : ℂ) (h : ‖z‖ = 1) : Circle := ⟨z, mem_sphere_zero_iff_norm.2 h⟩

lemma modelSurface_one (z : ℂ) : z ∈ modelSurface 1 ↔ ‖z‖ ≤ 1 := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun j hj => absurd (Fin.val_eq_zero j) hj⟩⟩

lemma modelSurface_two (z : ℂ) : z ∈ modelSurface 2 ↔ ‖z‖ ≤ 1 ∧ 1 / 4 ≤ ‖z‖ := by
  have hc : modelCentre 2 1 = 0 := by simp [modelCentre]
  have hr : modelRadius 2 = 1 / 4 := by norm_num [modelRadius]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := h2 1 (by decide)
    rwa [hc, hr, sub_zero] at this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j hj => ?_⟩
    have : j = 1 := by
      apply Fin.ext; have := j.2; simp only [Fin.val_one]; omega
    subst this
    rwa [hc, hr, sub_zero]

lemma iso_mem_ball (z : modelSurface 1) : iso z ∈ Metric.closedBall (0 : E2) 1 := by
  rw [mem_closedBall_zero_iff, norm_iso]; exact (modelSurface_one _).1 z.2
lemma iso_symm_mem (v : Metric.closedBall (0 : E2) 1) : iso.symm v ∈ modelSurface 1 := by
  rw [modelSurface_one, norm_iso_symm]; exact mem_closedBall_zero_iff.1 v.2

/-- the model disk onto the unit ball of ℝ² -/
def diskE : modelSurface 1 ≃ₜ Metric.closedBall (0 : E2) 1 where
  toFun := fun z => ⟨iso z, iso_mem_ball z⟩
  invFun := fun v => ⟨iso.symm v, iso_symm_mem v⟩
  left_inv := fun _ => Subtype.ext (iso.symm_apply_apply _)
  right_inv := fun _ => Subtype.ext (iso.apply_symm_apply _)
  continuous_toFun := (iso.continuous.comp continuous_subtype_val).subtype_mk iso_mem_ball
  continuous_invFun :=
    (iso.symm.continuous.comp continuous_subtype_val).subtype_mk iso_symm_mem

lemma diskE_apply (z : modelSurface 1) : (diskE z : E2) = iso z := rfl

lemma range_iso_circle (f : stdPLCircle ≃ Circle) :
    range (fun t => iso (f t : ℂ)) = Metric.sphere (0 : E2) 1 := by
  ext v
  constructor
  · rintro ⟨t, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_iso, Circle.norm_coe]
  · intro hv
    have h1 : ‖iso.symm v‖ = 1 := by rw [norm_iso_symm, ← mem_sphere_zero_iff_norm]; exact hv
    refine ⟨f.symm (mkC _ h1), ?_⟩
    show iso ((f (f.symm (mkC _ h1)) : Circle) : ℂ) = v
    rw [Equiv.apply_symm_apply]
    exact iso.apply_symm_apply v

lemma norm_pos_two (z : modelSurface 2) : 0 < ‖(z : ℂ)‖ :=
  lt_of_lt_of_le (by norm_num) ((modelSurface_two _).1 z.2).2

lemma norm_dir (z : ℂ) (hz : 0 < ‖z‖) : ‖(‖z‖⁻¹ : ℝ) • z‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz.ne']

lemma dir_mem (z : modelSurface 2) :
    iso ((‖(z : ℂ)‖⁻¹ : ℝ) • (z : ℂ)) ∈ Metric.sphere (0 : E2) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_iso, norm_dir _ (norm_pos_two z)]

lemma depth_mem (z : modelSurface 2) : 4 * (1 - ‖(z : ℂ)‖) / 3 ∈ I := by
  obtain ⟨h1, h2⟩ := (modelSurface_two _).1 z.2
  constructor <;> linarith

lemma radius_pos (s : I) : 0 < 1 - 3 * (s : ℝ) / 4 := by
  have := s.2.2; linarith

lemma norm_inv_pt (p : Metric.sphere (0 : E2) 1 × I) :
    ‖((1 - 3 * (p.2 : ℝ) / 4 : ℝ)) • iso.symm p.1‖ = 1 - 3 * (p.2 : ℝ) / 4 := by
  rw [norm_smul, norm_iso_symm, mem_sphere_zero_iff_norm.1 p.1.2, mul_one, Real.norm_eq_abs,
    abs_of_pos (radius_pos _)]

lemma inv_mem (p : Metric.sphere (0 : E2) 1 × I) :
    ((1 - 3 * (p.2 : ℝ) / 4 : ℝ)) • iso.symm p.1 ∈ modelSurface 2 := by
  rw [modelSurface_two, norm_inv_pt]
  have := p.2.2.1; have := p.2.2.2
  constructor <;> linarith

/-- the model annulus onto S¹ × [0, 1]: direction and depth from the outer circle -/
def annE : modelSurface 2 ≃ₜ Metric.sphere (0 : E2) 1 × I where
  toFun := fun z => (⟨_, dir_mem z⟩, ⟨_, depth_mem z⟩)
  invFun := fun p => ⟨_, inv_mem p⟩
  left_inv := fun z => by
    apply Subtype.ext
    have h := norm_pos_two z
    simp only [LinearIsometryEquiv.symm_apply_apply, smul_smul]
    rw [show 1 - 3 * (4 * (1 - ‖(z : ℂ)‖) / 3) / 4 = ‖(z : ℂ)‖ by ring,
      mul_inv_cancel₀ h.ne', one_smul]
  right_inv := fun p => by
    have hr := radius_pos p.2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp only [norm_inv_pt, smul_smul, inv_mul_cancel₀ hr.ne', one_smul,
        LinearIsometryEquiv.apply_symm_apply]
    · simp only [norm_inv_pt]; ring
  continuous_toFun := by
    have hn : Continuous fun z : modelSurface 2 => ‖(z : ℂ)‖ :=
      continuous_norm.comp continuous_subtype_val
    refine Continuous.prodMk ?_ ?_
    · exact (iso.continuous.comp ((hn.inv₀ fun z => (norm_pos_two z).ne').smul
        continuous_subtype_val)).subtype_mk dir_mem
    · exact (((continuous_const.sub hn).const_mul 4).div_const 3).subtype_mk depth_mem
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ inv_mem
    exact ((continuous_const.sub (((continuous_subtype_val.comp continuous_snd).const_mul 3
      ).div_const 4))).smul (iso.symm.continuous.comp (continuous_subtype_val.comp continuous_fst))

lemma annE_fst (z : modelSurface 2) :
    ((annE z).1 : E2) = iso ((‖(z : ℂ)‖⁻¹ : ℝ) • (z : ℂ)) := rfl
lemma annE_snd (z : modelSurface 2) : ((annE z).2 : ℝ) = 4 * (1 - ‖(z : ℂ)‖) / 3 := rfl

lemma annE_outer (u : Circle) (z : modelSurface 2) (hz : (z : ℂ) = u) :
    ((annE z).1 : E2) = iso u ∧ ((annE z).2 : ℝ) = 0 := by
  rw [annE_fst, annE_snd, hz, Circle.norm_coe]
  simp

lemma annE_inner (u : Circle) (z : modelSurface 2)
    (hz : (z : ℂ) = ((1 / 4 : ℝ) : ℂ) * conj (u : ℂ)) :
    ((annE z).1 : E2) = iso (conj (u : ℂ)) ∧ ((annE z).2 : ℝ) = 1 := by
  have hn : ‖(z : ℂ)‖ = 1 / 4 := by
    rw [hz, norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by norm_num)]
  rw [annE_fst, annE_snd, hn, hz, Complex.real_smul]
  constructor
  · congr 1; push_cast; ring
  · norm_num

lemma range_pair (f : stdPLCircle ≃ Circle) (g : stdPLCircle → Metric.sphere (0 : E2) 1 × I)
    (c : I) (w : Circle → Circle) (hw : Function.Surjective w)
    (hg : ∀ t, ((g t).1 : E2) = iso (w (f t) : ℂ)) (hc : ∀ t, (g t).2 = c) :
    range g = univ ×ˢ {c} := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨trivial, hc t⟩
  · rintro ⟨-, hp⟩
    have h1 : ‖iso.symm p.1‖ = 1 := by
      rw [norm_iso_symm, ← mem_sphere_zero_iff_norm]; exact p.1.2
    obtain ⟨a, ha⟩ := hw (mkC _ h1)
    refine ⟨f.symm a, Prod.ext (Subtype.ext ?_) ((hc _).trans hp.symm)⟩
    rw [hg, Equiv.apply_symm_apply, ha]
    exact iso.apply_symm_apply _

lemma chart0 (S : StdS 2) (s : stdPLCircle) :
    (S.Q.chart (S.Q.param (S.Q.numbering 0) s) : ℂ) = S.Q.circle s := by
  rw [S.Q.chart_param]; simp [modelParam]

lemma chart1 (S : StdS 2) (t : stdPLCircle) :
    (S.Q.chart (S.Q.param (S.Q.numbering 1) t) : ℂ) =
      ((1 / 4 : ℝ) : ℂ) * conj (S.Q.circle t : ℂ) := by
  rw [S.Q.chart_param]
  simp [modelParam, modelCentre, modelRadius]
  norm_num

end Rows

open StandardSurfaceConstruction.Rows in
theorem diskRow : CircLaws → DiskRow := by
  intro _ S
  refine ⟨S.Q.chart.trans diskE, S.Q.numbering 0, fun j => ?_, ?_⟩
  · rw [← S.Q.numbering.apply_symm_apply j, Subsingleton.elim (S.Q.numbering.symm j) 0]
  · rw [← range_iso_circle S.Q.circle]
    congr 1
    funext t
    rw [Homeomorph.trans_apply, diskE_apply, S.Q.chart_param]
    rfl
open StandardSurfaceConstruction.Rows in
theorem annulusRow : CircLaws → AnnulusRow := by
  intro hC S
  refine ⟨S.Q.chart.trans annE, S.Q.numbering 0, S.Q.numbering 1,
    S.Q.numbering.injective.ne (by decide), fun j => ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := S.Q.numbering.surjective j
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  · refine range_pair S.Q.circle _ 0 id Function.surjective_id (fun t => ?_) (fun t => ?_)
    · exact (annE_outer _ _ (chart0 S t)).1
    · exact Subtype.ext (annE_outer _ _ (chart0 S t)).2
  · refine range_pair S.Q.circle _ 1 (·⁻¹) inv_surjective (fun t => ?_) (fun t => ?_)
    · rw [Function.comp_apply, Homeomorph.trans_apply, (annE_inner _ _ (chart1 S t)).1,
        Circle.coe_inv_eq_conj]
    · exact Subtype.ext (annE_inner _ _ (chart1 S t)).2
  · intro s t hst
    have ht : t = stdPLCircle.reflect s :=
      Subtype.ext (hst.trans (stdPLCircle.reflectLinear_apply _).symm)
    apply Subtype.ext
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, (annE_inner _ _ (chart1 S t)).1,
      (annE_outer _ _ (chart0 S s)).1, ht, S.circle_eq, S.circle_eq, hC.2.2.2,
      Circle.coe_inv_eq_conj, Complex.conj_conj]

end StandardSurfaceConstruction

end
