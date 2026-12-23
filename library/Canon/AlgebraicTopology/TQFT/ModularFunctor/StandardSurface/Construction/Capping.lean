import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Defs
import Mathlib.RingTheory.SimpleRing.Principal


noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction

namespace CapGlue

lemma mP_mem {m : ℕ} (Q : StandardSurface m) (j : Fin m) (w : Circle) :
    modelParam m j w ∈ modelSurface m := by
  have h := (Q.chart (Q.param (Q.numbering j) (Q.circle.symm w))).2
  rwa [Q.chart_param, Equiv.apply_symm_apply] at h

lemma mP_cont (m : ℕ) (j : Fin m) : Continuous fun w : Circle => modelParam m j (w : ℂ) := by
  unfold modelParam
  split_ifs
  · exact continuous_subtype_val
  · exact continuous_const.add
      (continuous_const.mul (Complex.continuous_conj.comp continuous_subtype_val))

lemma rad_pos (m : ℕ) (h : 0 < m) : 0 < modelRadius m := by
  unfold modelRadius; positivity

lemma F_mP {m : ℕ} (F : ℂ ≃ₜ ℂ) (hF1 : ∀ z, 1 - dlt (m + 2) ≤ ‖z‖ → F z = z)
    (hF2 : ∀ (k : Fin (m + 1)) (z : ℂ), (k : ℕ) ≠ 0 →
      ‖z - modelCentre (m + 2) k.castSucc‖ ≤ modelRadius (m + 2) + dlt (m + 2) →
      F z = modelCentre (m + 1) k + ((modelRadius (m + 1) / modelRadius (m + 2) : ℝ) : ℂ) *
        (z - modelCentre (m + 2) k.castSucc))
    (k : Fin (m + 1)) (w : Circle) :
    F (modelParam (m + 2) k.castSucc w) = modelParam (m + 1) k w := by
  have hd : 0 ≤ dlt (m + 2) := div_nonneg (rad_pos (m + 2) (by omega)).le two_pos.le
  by_cases hk : (k : ℕ) = 0
  · unfold modelParam
    rw [Fin.val_castSucc, if_pos hk, if_pos hk]
    exact hF1 _ (by rw [Circle.norm_coe]; linarith)
  · have hr := rad_pos (m + 2) (by omega)
    unfold modelParam
    rw [Fin.val_castSucc, if_neg hk, if_neg hk]
    rw [hF2 k _ hk (by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hr.le]
      linarith)]
    rw [add_sub_cancel_left, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hr.ne']

section
variable {n : ℕ} (S₂ : StdS (n + 2)) (D : StdS 1)

def Φ : S₂.Q.carrier ⊕ D.Q.carrier → ℂ :=
  Sum.elim (fun x => (S₂.Q.chart x : ℂ)) fun y =>
    modelCentre (n + 2) (Fin.last (n + 1)) + (modelRadius (n + 2) : ℂ) * (D.Q.chart y : ℂ)

lemma Φ_cont : Continuous (Φ S₂ D) :=
  (continuous_subtype_val.comp S₂.Q.chart.continuous).sumElim
    (continuous_const.add (continuous_const.mul
      (continuous_subtype_val.comp D.Q.chart.continuous)))

lemma Φ_mem (a : S₂.Q.carrier ⊕ D.Q.carrier) : Φ S₂ D a ∈ modelSurface (n + 2) ∪
    Metric.closedBall (modelCentre (n + 2) (Fin.last (n + 1))) (modelRadius (n + 2)) := by
  have hr := rad_pos (n + 2) (by omega)
  rcases a with x | y
  · exact Or.inl (S₂.Q.chart x).2
  · right
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp only [Φ, Sum.elim_inr, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (D.Q.chart y).2.1

lemma Φ_last (t : stdPLCircle) :
    Φ S₂ D (Sum.inl (S₂.Q.param (S₂.Q.numbering (Fin.last (n + 1))) t)) =
      modelCentre (n + 2) (Fin.last (n + 1)) +
        (modelRadius (n + 2) : ℂ) * conj ((circ t : Circle) : ℂ) := by
  simp only [Φ, Sum.elim_inl, S₂.Q.chart_param, S₂.circle_eq, modelParam]
  rw [if_neg (by simp)]

lemma Φ_cap (t : stdPLCircle) :
    Φ S₂ D (Sum.inr (D.Q.param (D.Q.numbering 0) t)) =
      modelCentre (n + 2) (Fin.last (n + 1)) +
        (modelRadius (n + 2) : ℂ) * ((circ t : Circle) : ℂ) := by
  simp only [Φ, Sum.elim_inr, D.Q.chart_param, D.circle_eq, modelParam]
  rw [if_pos (by simp)]

lemma Φ_reflect (hC : CircLaws) (t : stdPLCircle) :
    Φ S₂ D (Sum.inl (S₂.Q.param (S₂.Q.numbering (Fin.last (n + 1))) t)) =
      Φ S₂ D (Sum.inr (D.Q.param (D.Q.numbering 0) (stdPLCircle.reflect t))) := by
  rw [Φ_last, Φ_cap, hC.2.2.2 t, Circle.coe_inv_eq_conj]

lemma Φ_cross (hC : CircLaws) (x : S₂.Q.carrier) (y : D.Q.carrier)
    (h : Φ S₂ D (Sum.inl x) = Φ S₂ D (Sum.inr y)) : ∃ t,
    x = S₂.Q.param (S₂.Q.numbering (Fin.last (n + 1))) t ∧
      y = D.Q.param (D.Q.numbering 0) (stdPLCircle.reflect t) := by
  have hr := rad_pos (n + 2) (by omega)
  simp only [Φ, Sum.elim_inl, Sum.elim_inr] at h
  have hu1 : ‖(D.Q.chart y : ℂ)‖ ≤ 1 := (D.Q.chart y).2.1
  have hx := (S₂.Q.chart x).2.2 (Fin.last (n + 1)) (by simp)
  rw [h, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at hx
  have hu : ‖(D.Q.chart y : ℂ)‖ = 1 := by
    refine le_antisymm hu1 (le_of_mul_le_mul_left ?_ hr)
    simpa using hx
  set w : Circle := ⟨(D.Q.chart y : ℂ), mem_sphere_zero_iff_norm.2 hu⟩ with hw
  set t' := D.Q.circle.symm w
  have hy : y = D.Q.param (D.Q.numbering 0) t' := by
    apply D.Q.chart.injective
    apply Subtype.ext
    rw [D.Q.chart_param, Equiv.apply_symm_apply, modelParam, if_pos (by simp)]
  refine ⟨stdPLCircle.reflect t', ?_, by rw [stdPLCircle.reflect_reflect]; exact hy⟩
  apply S₂.Q.chart.injective
  apply Subtype.ext
  rw [S₂.Q.chart_param, S₂.circle_eq, hC.2.2.2, Circle.coe_inv_eq_conj, modelParam,
    if_neg (by simp), Complex.conj_conj, h, ← D.circle_eq, Equiv.apply_symm_apply]

end

section
variable {n : ℕ} (S₂ : StdS (n + 2)) (D : StdS 1)

lemma Φ_fibre (hC : CircLaws) (a b : S₂.Q.carrier ⊕ D.Q.carrier) :
    Φ S₂ D a = Φ S₂ D b ↔ a = b ∨
    (∃ t, a = Sum.inl (S₂.Q.param (S₂.Q.numbering (Fin.last (n + 1))) t) ∧
      b = Sum.inr (D.Q.param (D.Q.numbering 0) (stdPLCircle.reflect t))) ∨
    (∃ t, a = Sum.inr (D.Q.param (D.Q.numbering 0) (stdPLCircle.reflect t)) ∧
      b = Sum.inl (S₂.Q.param (S₂.Q.numbering (Fin.last (n + 1))) t)) := by
  constructor
  · intro h
    rcases a with x | y <;> rcases b with x' | y'
    · left; congr 1; exact S₂.Q.chart.injective (Subtype.ext h)
    · obtain ⟨t, rfl, rfl⟩ := Φ_cross S₂ D hC x y' h
      exact Or.inr (Or.inl ⟨t, rfl, rfl⟩)
    · obtain ⟨t, rfl, rfl⟩ := Φ_cross S₂ D hC x' y h.symm
      exact Or.inr (Or.inr ⟨t, rfl, rfl⟩)
    · left; congr 1
      have hr := rad_pos (n + 2) (by omega)
      simp only [Φ, Sum.elim_inr, add_right_inj] at h
      exact D.Q.chart.injective (Subtype.ext (mul_left_cancel₀ (by exact_mod_cast hr.ne') h))
  · rintro (rfl | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩)
    · rfl
    · exact Φ_reflect S₂ D hC t
    · exact (Φ_reflect S₂ D hC t).symm

variable (S₁ : StdS (n + 1)) (F : ℂ ≃ₜ ℂ)
  (hF3 : F '' (modelSurface (n + 2) ∪ Metric.closedBall (modelCentre (n + 2) (Fin.last (n + 1)))
    (modelRadius (n + 2))) = modelSurface (n + 1))

def g0 : C(S₂.Q.carrier ⊕ D.Q.carrier, S₁.Q.carrier) :=
  ⟨fun a => S₁.Q.chart.symm ⟨F (Φ S₂ D a), hF3 ▸ mem_image_of_mem F (Φ_mem S₂ D a)⟩,
    S₁.Q.chart.symm.continuous.comp ((F.continuous.comp (Φ_cont S₂ D)).subtype_mk _)⟩

lemma chart_g0 (a : S₂.Q.carrier ⊕ D.Q.carrier) :
    (S₁.Q.chart (g0 S₂ D S₁ F hF3 a) : ℂ) = F (Φ S₂ D a) := by
  simp [g0]

lemma g0_eq_iff (a b : S₂.Q.carrier ⊕ D.Q.carrier) :
    g0 S₂ D S₁ F hF3 a = g0 S₂ D S₁ F hF3 b ↔ Φ S₂ D a = Φ S₂ D b := by
  constructor
  · intro h
    have := congrArg (fun z => (S₁.Q.chart z : ℂ)) h
    simp only [chart_g0] at this
    exact F.injective this
  · intro h
    apply S₁.Q.chart.injective
    apply Subtype.ext
    rw [chart_g0, chart_g0, h]

lemma g0_surj : Function.Surjective (g0 S₂ D S₁ F hF3) := by
  intro z
  obtain ⟨w, hw, hwz⟩ := (Set.ext_iff.1 hF3 _).2 (S₁.Q.chart z).2
  rcases hw with hw | hw
  · refine ⟨Sum.inl (S₂.Q.chart.symm ⟨w, hw⟩), ?_⟩
    apply S₁.Q.chart.injective
    apply Subtype.ext
    rw [chart_g0]
    simp [Φ, hwz]
  · have hr := rad_pos (n + 2) (by omega)
    have hr' : (modelRadius (n + 2) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    set u := ((modelRadius (n + 2) : ℂ))⁻¹ * (w - modelCentre (n + 2) (Fin.last (n + 1)))
    have hu : u ∈ modelSurface 1 := by
      refine ⟨?_, fun j hj => absurd (Nat.lt_one_iff.1 j.2) hj⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
      rw [inv_mul_le_iff₀ hr, mul_one]
      exact hw
    refine ⟨Sum.inr (D.Q.chart.symm ⟨u, hu⟩), ?_⟩
    apply S₁.Q.chart.injective
    apply Subtype.ext
    rw [chart_g0]
    simp only [Φ, Sum.elim_inr, Homeomorph.apply_symm_apply, u, mul_inv_cancel_left₀ hr',
      add_sub_cancel, hwz]

end

lemma range_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) :
    LinearMap.range (realH1Map (⟨h, h.continuous⟩ : C(X, Y))) = ⊤ := by
  refine LinearMap.range_eq_top.2 fun y => ⟨realH1Map ⟨h.symm, h.symm.continuous⟩ y, ?_⟩
  rw [← LinearMap.comp_apply, ← realH1Map_comp]
  have : (⟨h, h.continuous⟩ : C(X, Y)).comp ⟨h.symm, h.symm.continuous⟩ = ContinuousMap.id Y := by
    ext; simp
  rw [this, realH1Map_id]
  rfl

lemma sphere_last_mem (m : ℕ) (p : ℂ)
    (hp : ‖p - modelCentre (m + 2) (Fin.last (m + 1))‖ = modelRadius (m + 2)) :
    p ∈ modelSurface (m + 2) := by
  have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hc : modelCentre (m + 2) (Fin.last (m + 1)) = ((m / (m + 2) : ℝ) : ℂ) := by
    unfold modelCentre
    congr 1
    simp only [Fin.val_last]
    push_cast
    congr 1
    ring
  have hr : modelRadius (m + 2) = 1 / (2 * ((m : ℝ) + 2)) := by
    unfold modelRadius; push_cast; ring
  refine ⟨?_, fun j _ => ?_⟩
  · have h1 : ‖p‖ ≤ ‖p - modelCentre (m + 2) (Fin.last (m + 1))‖ +
        ‖modelCentre (m + 2) (Fin.last (m + 1))‖ := norm_le_norm_sub_add _ _
    rw [hp, hc, Complex.norm_real, Real.norm_of_nonneg (by positivity), hr] at h1
    refine h1.trans ?_
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_one (by positivity)]
    nlinarith
  · by_cases hj : j = Fin.last (m + 1)
    · rw [hj, hp]
    have hjl : (j : ℕ) + 1 ≤ m + 1 := by
      have := Fin.val_lt_last hj
      omega
    have hcj : modelCentre (m + 2) (Fin.last (m + 1)) - modelCentre (m + 2) j =
        ((2 * ((m : ℝ) + 1 - j) / (m + 2) : ℝ) : ℂ) := by
      unfold modelCentre
      simp only [Fin.val_last]
      push_cast
      field_simp
      ring
    have h1 : ‖modelCentre (m + 2) (Fin.last (m + 1)) - modelCentre (m + 2) j‖ ≤
        ‖p - modelCentre (m + 2) j‖ + ‖p - modelCentre (m + 2) (Fin.last (m + 1))‖ := by
      calc _ = ‖(p - modelCentre (m + 2) j) - (p - modelCentre (m + 2) (Fin.last (m + 1)))‖ := by
            congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have hjr : ((j : ℕ) : ℝ) + 1 ≤ m + 1 := by exact_mod_cast hjl
    rw [hcj, hp, Complex.norm_real, Real.norm_of_nonneg (by
      apply div_nonneg _ hm.le; linarith), hr] at h1
    rw [hr]
    have h2 : 2 / ((m : ℝ) + 2) ≤ 2 * ((m : ℝ) + 1 - j) / (m + 2) := by
      apply div_le_div_of_nonneg_right _ hm.le; linarith
    have h3 : 2 / ((m : ℝ) + 2) = 1 / (2 * ((m : ℝ) + 2)) + 1 / (2 * ((m : ℝ) + 2)) +
        1 / (2 * ((m : ℝ) + 2)) + 1 / (2 * ((m : ℝ) + 2)) := by
      field_simp; ring
    have h4 : 0 < 1 / (2 * ((m : ℝ) + 2)) := by positivity
    linarith

section
variable {m : ℕ} (S₁ : StdS (m + 1)) (F : ℂ ≃ₜ ℂ)
  (hF3 : F '' (modelSurface (m + 2) ∪ Metric.closedBall (modelCentre (m + 2) (Fin.last (m + 1)))
    (modelRadius (m + 2))) = modelSurface (m + 1))
include hF3

lemma capDisc_mem (z : Metric.closedBall (0 : ℂ) 1) :
    F (modelCentre (m + 2) (Fin.last (m + 1)) + (modelRadius (m + 2) : ℂ) * (z : ℂ)) ∈
      modelSurface (m + 1) := by
  rw [← hF3]
  refine mem_image_of_mem F (Or.inr ?_)
  have hr := rad_pos (m + 2) (by omega)
  have hz : ‖(z : ℂ)‖ ≤ 1 := by
    have := z.2
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.le]
  exact mul_le_of_le_one_right hr.le hz

def capDisc : C(Metric.closedBall (0 : ℂ) 1, S₁.Q.carrier) :=
  ⟨fun z => S₁.Q.chart.symm ⟨_, capDisc_mem F hF3 z⟩,
    S₁.Q.chart.symm.continuous.comp ((F.continuous.comp (continuous_const.add
      (continuous_const.mul continuous_subtype_val))).subtype_mk _)⟩

lemma capDisc_inj : Function.Injective (capDisc S₁ F hF3) := by
  intro z z' h
  have hr := rad_pos (m + 2) (by omega)
  have h1 := congrArg (fun x => (S₁.Q.chart x : ℂ)) h
  simp only [capDisc, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply] at h1
  have h2 := F.injective h1
  rw [add_right_inj] at h2
  exact Subtype.ext (mul_left_cancel₀ (by exact_mod_cast hr.ne') h2)

lemma capDisc_image : capDisc S₁ F hF3 '' {z | ‖(z : ℂ)‖ < 1} =
    S₁.Q.chart.symm '' ((↑) ⁻¹' (F '' Metric.ball (modelCentre (m + 2) (Fin.last (m + 1)))
      (modelRadius (m + 2)))) := by
  have hr := rad_pos (m + 2) (by omega)
  have hr' : (modelRadius (m + 2) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨_, ⟨_, ?_, rfl⟩, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hz
  · rintro ⟨y, ⟨p, hp, hpy⟩, rfl⟩
    set u := ((modelRadius (m + 2) : ℂ))⁻¹ * (p - modelCentre (m + 2) (Fin.last (m + 1)))
    have hu : ‖u‖ < 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hp
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le,
        inv_mul_lt_iff₀ hr, mul_one]
      exact hp
    refine ⟨⟨u, by simpa using hu.le⟩, hu, ?_⟩
    simp only [capDisc, ContinuousMap.coe_mk]
    congr 1
    apply Subtype.ext
    simp only [u, mul_inv_cancel_left₀ hr', add_sub_cancel, hpy]

lemma capDisc_open : IsOpen (capDisc S₁ F hF3 '' {z | ‖(z : ℂ)‖ < 1}) := by
  rw [capDisc_image]
  exact S₁.Q.chart.symm.isOpenMap _
    ((F.isOpenMap _ Metric.isOpen_ball).preimage continuous_subtype_val)

end

end CapGlue

open StandardSurfaceConstruction.CapGlue in
theorem capSurj : LoopSpan → H1Htpy → PushOff → IsoLaws → CapSurj := by
  intro hL hH hP hI m S₂ S₁ D F g hF3 hg
  have : T2Space S₁.Q.carrier := (hI.2.2.2 S₁.Q.toExtendedSurface).2
  have hr := rad_pos (m + 2) (by omega)
  have hr' : (modelRadius (m + 2) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine eq_top_iff.2 ?_
  rw [← hL S₁.Q.carrier]
  refine iSup_le fun γ => ?_
  obtain ⟨γ', hγ, hoff⟩ := hP _ (capDisc S₁ F hF3) (capDisc_inj S₁ F hF3) (capDisc_open S₁ F hF3) γ
  rw [hH _ _ _ _ hγ]
  have hmem : ∀ w, F.symm (S₁.Q.chart (γ' w) : ℂ) ∈ modelSurface (m + 2) := by
    intro w
    obtain ⟨p, hp, hpw⟩ := (Set.ext_iff.1 hF3 _).2 (S₁.Q.chart (γ' w)).2
    rw [← hpw, Homeomorph.symm_apply_apply]
    rcases hp with hp | hp
    · exact hp
    rw [Metric.mem_closedBall, dist_eq_norm] at hp
    rcases hp.lt_or_eq with hlt | heq
    · exfalso
      apply hoff w
      rw [capDisc_image]
      refine ⟨S₁.Q.chart (γ' w), ⟨p, ?_, hpw⟩, Homeomorph.symm_apply_apply _ _⟩
      rwa [Metric.mem_ball, dist_eq_norm]
    · exact sphere_last_mem m p heq
  let γ'' : C(Circle, S₂.Q.carrier ⊕ D.Q.carrier) :=
    ⟨fun w => Sum.inl (S₂.Q.chart.symm ⟨_, hmem w⟩), continuous_inl.comp
      (S₂.Q.chart.symm.continuous.comp ((F.symm.continuous.comp (continuous_subtype_val.comp
        (S₁.Q.chart.continuous.comp γ'.continuous))).subtype_mk _))⟩
  have hfac : g.comp γ'' = γ' := by
    ext w
    apply S₁.Q.chart.injective
    apply Subtype.ext
    show (S₁.Q.chart (g (Sum.inl _)) : ℂ) = _
    rw [hg.1, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  rw [← hfac, realH1Map_comp]
  exact LinearMap.range_comp_le_range _ _

open StandardSurfaceConstruction.CapGlue in
theorem capEx' : CapPlane2 → CapClause2 → DisjEx → GlueOfMap → IsoLaws → CircLaws → ModelCover →
    CapSurj → CapEx := by
  intro hP hCC hDE hG _ hC _ hCS S L _ n
  obtain ⟨F, hF1, hF2, hF3⟩ := hP n
  obtain ⟨W, RW, e, hWf, hWl, hpl, hpr, hsub, hdu⟩ :=
    hDE (n + 2) 1 (S (n + 1)) (S 0) (by omega) one_pos
  let g₀ := g0 (S (n + 1)) (S 0) (S n) F hF3
  let g : C(W.carrier, (S n).Q.carrier) := g₀.comp ⟨e, e.continuous⟩
  let lst := RW.idx (Sum.inl (Fin.last (n + 1)))
  let cp := RW.idx (Sum.inr 0)
  have hlc : lst ≠ cp := RW.idx.injective.ne Sum.inl_ne_inr
  have hPl : ∀ t, W.param lst t =
      e.symm (Sum.inl ((S (n + 1)).Q.param ((S (n + 1)).Q.numbering (Fin.last (n + 1))) t)) :=
    fun t => by rw [← hpl, Homeomorph.symm_apply_apply]
  have hPc : ∀ t, W.param cp t = e.symm (Sum.inr ((S 0).Q.param ((S 0).Q.numbering 0) t)) :=
    fun t => by rw [← hpr, Homeomorph.symm_apply_apply]
  have hg : ∀ z, g z = g₀ (e z) := fun _ => rfl
  have hfib : ∀ z z', g z = g z' ↔ Relation.EqvGen (W.GluingRel (Equiv.swap lst cp)) z z' := by
    intro z z'
    rw [hg, hg, g0_eq_iff]
    constructor
    · intro hΦ
      rcases (Φ_fibre _ _ hC _ _).1 hΦ with h | ⟨t, h, h'⟩ | ⟨t, h, h'⟩
      · rw [e.injective h]
        exact Relation.EqvGen.refl _
      · have hz : z = W.param lst t := by rw [hPl, ← h, Homeomorph.symm_apply_apply]
        have hz' : z' = W.param cp (stdPLCircle.reflect t) := by
          rw [hPc, ← h', Homeomorph.symm_apply_apply]
        subst hz hz'
        exact Relation.EqvGen.rel _ _ ⟨lst, ⟨by rw [Equiv.swap_apply_left]; exact hlc.symm, Equiv.swap_apply_self _ _ _⟩, t,
          stdPLCircle.reflect t, stdPLCircle.reflectLinear_apply _, rfl,
          by rw [Equiv.swap_apply_left]⟩
      · have hz : z' = W.param lst t := by rw [hPl, ← h', Homeomorph.symm_apply_apply]
        have hz' : z = W.param cp (stdPLCircle.reflect t) := by
          rw [hPc, ← h, Homeomorph.symm_apply_apply]
        subst hz hz'
        exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨lst,
          ⟨by rw [Equiv.swap_apply_left]; exact hlc.symm, Equiv.swap_apply_self _ _ _⟩, t,
          stdPLCircle.reflect t, stdPLCircle.reflectLinear_apply _, rfl,
          by rw [Equiv.swap_apply_left]⟩)
    · intro h
      induction h with
      | rel x y hr =>
        obtain ⟨i, hi, s, t, hst, rfl, rfl⟩ := hr
        have ht : t = stdPLCircle.reflect s :=
          Subtype.ext (hst.trans (stdPLCircle.reflectLinear_apply _).symm)
        subst ht
        by_cases h1 : i = lst
        · subst h1
          rw [Equiv.swap_apply_left, hPl, hPc, Homeomorph.apply_symm_apply,
            Homeomorph.apply_symm_apply]
          exact Φ_reflect _ _ hC s
        by_cases h2 : i = cp
        · subst h2
          rw [Equiv.swap_apply_right, hPl, hPc, Homeomorph.apply_symm_apply,
            Homeomorph.apply_symm_apply, Φ_reflect _ _ hC, stdPLCircle.reflect_reflect]
        exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hi.1
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hsurj : Function.Surjective g := fun z => by
    obtain ⟨a, ha⟩ := g0_surj _ _ _ F hF3 z
    exact ⟨e.symm a, by rw [hg, Homeomorph.apply_symm_apply]; exact ha⟩
  obtain ⟨e₂, he₂⟩ := hG W (S n).Q.toExtendedSurface (Equiv.swap lst cp) g hsurj hfib
  have hq : ∀ y, e₂.symm (W.gluingMap (Equiv.swap lst cp) y) = g y := fun y => by
    rw [← he₂, Homeomorph.symm_apply_apply]
  have hgk : ∀ (k : Fin (n + 1)) t, g (W.param (RW.idx (Sum.inl k.castSucc)) t) =
      (S n).Q.param ((S n).Q.numbering k) t := by
    intro k t
    rw [hg, hpl]
    apply (S n).Q.chart.injective
    apply Subtype.ext
    rw [chart_g0, (S n).Q.chart_param, (S n).circle_eq]
    simp only [Φ, Sum.elim_inl, (S (n + 1)).Q.chart_param, (S (n + 1)).circle_eq]
    exact F_mP F hF1 hF2 k _
  have hfix : ∀ k : Fin (n + 1),
      Equiv.swap lst cp (RW.idx (Sum.inl k.castSucc)) = RW.idx (Sum.inl k.castSucc) :=
    fun k => Equiv.swap_apply_of_ne_of_ne
      (RW.idx.injective.ne (fun h => (Fin.castSucc_lt_last k).ne (Sum.inl_injective h)))
      (RW.idx.injective.ne Sum.inl_ne_inr)
  have hcap : IsCapMap (S (n + 1)) (S n) (S 0) F g₀ :=
    ⟨fun x => by rw [chart_g0]; rfl, fun y => by rw [chart_g0]; rfl⟩
  have hgH : LinearMap.range (realH1Map g) = ⊤ := by
    rw [realH1Map_comp, LinearMap.range_comp, range_homeo, Submodule.map_top,
      hCS n (S (n + 1)) (S n) (S 0) F g₀ hF3 hcap]
  obtain ⟨hA, hB⟩ := hCC n (S (n + 1)) (S n) (S 0) F g₀ hF1 hF3 hcap
  refine ⟨{
    surface := W
    disjointUnion := e
    isDisjointUnionVia := hdu L one
    last := lst
    disjointUnion_last := hpl _
    cap := cp
    disjointUnion_cap := hpr 0
    gluing := e₂
    isGluingVia := ⟨fun x => Equiv.swap_apply_self _ _ x, ?_, ?_, ?_, ?_⟩
    gluing_param := fun k => ⟨RW.idx (Sum.inl k.castSucc),
      fun t => by rw [← he₂, hgk], fun t => hpl _ t⟩ }⟩
  · have hgl : W.gluingMap (Equiv.swap lst cp) = (⟨e₂, e₂.continuous⟩ : C(_, _)).comp g := by
      ext y
      exact (he₂ y).symm
    unfold realH1MapHomeomorph
    rw [(S n).lag, Submodule.map_top, range_homeo, ExtendedSurface.gluingLagrangian, hWl,
      Submodule.map_top, hgl, realH1Map_comp, LinearMap.range_comp, hgH, Submodule.map_top,
      range_homeo]
  · intro x y
    rw [(S n).Q.form_eq_zero, hWf]
    rfl
  · intro c hc hinj
    have hcomp : ((⟨e₂.symm, e₂.symm.continuous⟩ : C(_, _)).comp
        (W.gluingMap (Equiv.swap lst cp))).comp c = g.comp c := by
      ext x
      exact hq (c x)
    rw [hcomp]
    have hinj' : Function.Injective fun x => g (c x) := by simpa only [hq] using hinj
    rcases hsub c hc with ⟨c₁, hc₁, hcc⟩ | ⟨c₂, hc₂, hcc⟩
    · have h := hA c₁ hc₁ (fun x y hxy => hinj' (by
        show g₀ (e (c x)) = g₀ (e (c y))
        rw [hcc, hcc]
        exact hxy))
      have : g.comp c = (g₀.comp ⟨Sum.inl, continuous_inl⟩).comp c₁ := by
        ext x
        show g₀ (e (c x)) = g₀ (Sum.inl (c₁ x))
        rw [hcc]
      rw [this]
      exact h
    · have h := hB c₂ hc₂ (fun x y hxy => hinj' (by
        show g₀ (e (c x)) = g₀ (e (c y))
        rw [hcc, hcc]
        exact hxy))
      have : g.comp c = (g₀.comp ⟨Sum.inr, continuous_inr⟩).comp c₂ := by
        ext x
        show g₀ (e (c x)) = g₀ (Sum.inr (c₂ x))
        rw [hcc]
      rw [this]
      exact h
  · intro j
    obtain ⟨k, rfl⟩ := (S n).Q.numbering.surjective j
    exact ⟨RW.idx (Sum.inl k.castSucc), hfix k, fun t => by rw [← he₂, hgk]⟩


end StandardSurfaceConstruction

end
