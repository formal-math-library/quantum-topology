/-
Uniform estimates near a compact contact submanifold of a Euclidean space.
-/
import Canon.Lemmas.ContactOpenBook.Ambient
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Uniform estimates

On a thin neighbourhood of the manifold the data of `ContactOpenBook.Ambient` and their
derivatives are bounded and Lipschitz.  At a point `p` of the manifold the coordinate map
`(τ, ζ)` of the tangent space is bi-Lipschitz on the nearby points of the manifold.

## Main results

* `ContactOpenBook.exists_taylor`: uniform Taylor estimates near a compact set.
* `ContactOpenBook.Ambient.exists_bounds`: all uniform estimates at once.
* `ContactOpenBook.Ambient.Bounds.norm_sub_le_coord`: the coordinate map is bi-Lipschitz.
-/

open scoped ContDiff ComplexConjugate
open Set Metric

noncomputable section

namespace ContactOpenBook

/-- Near a compact subset of an open set a smooth map is bounded, Lipschitz and approximated to
second order by its differential, uniformly. -/
theorem exists_taylor {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {V K : Set E}
    (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V) {f : E → F} (hf : ContDiffOn ℝ ∞ f V) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ cthickening δ K ⊆ V ∧ ∀ p ∈ K, ∀ y, ‖y - p‖ ≤ δ →
      ‖f y‖ ≤ C ∧ ‖f y - f p‖ ≤ C * ‖y - p‖ ∧
        ‖f y - f p - fderiv ℝ f p (y - p)‖ ≤ C * ‖y - p‖ ^ 2 := by
  have := FiniteDimensional.proper ℝ E
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hV hKV
  have hc : IsCompact (cthickening δ K) := hK.cthickening
  have hf' : ContDiffOn ℝ ∞ (fderiv ℝ f) V := hf.fderiv_of_isOpen hV (by simp)
  have hf'' : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) V := hf'.fderiv_of_isOpen hV (by simp)
  obtain ⟨C₀, hC₀⟩ := hc.exists_bound_of_continuousOn (hf.continuousOn.mono hsub)
  obtain ⟨C₁, hC₁⟩ := hc.exists_bound_of_continuousOn (hf'.continuousOn.mono hsub)
  obtain ⟨C₂, hC₂⟩ := IsCompact.exists_bound_of_continuousOn (E := E →L[ℝ] E →L[ℝ] F) hc
    (hf''.continuousOn.mono hsub)
  set C := max 0 (max C₀ (max C₁ C₂)) with hCdef
  refine ⟨C, δ, le_max_left _ _, hδ, hsub, fun p hp y hy => ?_⟩
  have hball : ∀ z ∈ closedBall p ‖y - p‖, z ∈ cthickening δ K := fun z hz =>
    mem_cthickening_of_dist_le z p δ K hp ((mem_closedBall.1 hz).trans hy)
  have hd : ∀ z ∈ closedBall p ‖y - p‖, DifferentiableAt ℝ f z := fun z hz =>
    (hf.contDiffAt (hV.mem_nhds (hsub (hball z hz)))).differentiableAt (by simp)
  have hy' : y ∈ closedBall p ‖y - p‖ := by rw [mem_closedBall, dist_eq_norm]
  have hp' : p ∈ closedBall p ‖y - p‖ := mem_closedBall_self (norm_nonneg _)
  refine ⟨(hC₀ y (hball y hy')).trans (le_max_of_le_right (le_max_left _ _)), ?_, ?_⟩
  · exact (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le hd
      (fun z hz => (hC₁ z (hball z hz)).trans
        (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))) hp' hy'
  · have h2 : ∀ z ∈ closedBall p ‖y - p‖, ‖fderiv ℝ f z - fderiv ℝ f p‖ ≤ C * ‖y - p‖ :=
      fun z hz => ((convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw => (hf'.contDiffAt (hV.mem_nhds (hsub (hball w hw)))).differentiableAt (by simp))
        (fun w hw => (hC₂ w (hball w hw)).trans
          (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))) hp' hz).trans
        (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact mem_closedBall.1 hz)
          (le_max_left _ _))
    refine ((convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le' hd h2 hp' hy').trans ?_
    rw [sq, mul_assoc]

namespace Ambient

variable {N : ℕ} (A : Ambient N)

/-- The first vector of a chosen conformal frame. -/
def frame₁ (p : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  open scoped Classical in if hp : p ∈ A.carrier then (A.exists_frame hp).1.choose else 0

/-- The second vector of a chosen conformal frame. -/
def frame₂ (p : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  open scoped Classical in
  if hp : p ∈ A.carrier then (A.exists_frame hp).1.choose_spec.choose else 0

/-- The chosen vectors form a frame. -/
theorem isFrame {p : EuclideanSpace ℝ (Fin N)} (hp : p ∈ A.carrier) :
    A.IsFrame p (A.frame₁ p) (A.frame₂ p) := by
  simp only [frame₁, frame₂, dif_pos hp]
  exact (A.exists_frame hp).1.choose_spec.choose_spec

/-- The coordinate along the Reeb vector. -/
def tau (p : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  (A.a p).comp (A.T p)

/-- The complex coordinate of the contact plane in the chosen frame. -/
def zeta (p : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ :=
  (((A.form p).flip (A.frame₂ p)).comp (A.T p)).smulRight 1 +
    ((A.form p (A.frame₁ p)).comp (A.T p)).smulRight Complex.I

/-- The coordinates of the projection to the tangent space. -/
theorem T_eq {p : EuclideanSpace ℝ (Fin N)} (hp : p ∈ A.carrier) (v : EuclideanSpace ℝ (Fin N)) :
    A.T p v = A.tau p v • A.reeb p + (A.zeta p v).re • A.frame₁ p +
      (A.zeta p v).im • A.frame₂ p := by
  conv_lhs => rw [(A.isFrame hp).expand v]
  simp [tau, zeta]

/-- Uniform estimates with the constant `C` at distances up to `δ` from the manifold. -/
structure Bounds (C δ : ℝ) : Prop where
  /-- The constant is at least one. -/
  one_le : 1 ≤ C
  /-- The distance is positive. -/
  pos : 0 < δ
  /-- The distance is small against the constant. -/
  small : 8 * C * δ ≤ 1
  /-- The estimates are made where the formulas are smooth. -/
  subset : cthickening δ A.carrier ⊆ A.nhd
  /-- Points of the manifold differ by tangent vectors up to second order. -/
  tangent : ∀ p ∈ A.carrier, ∀ y ∈ A.carrier, ‖y - p‖ ≤ δ →
    ‖y - p - A.T p (y - p)‖ ≤ C * ‖y - p‖ ^ 2
  /-- The projection is Lipschitz. -/
  T_sub : ∀ p ∈ A.carrier, ∀ y, ‖y - p‖ ≤ δ → ‖A.T y - A.T p‖ ≤ C * ‖y - p‖
  /-- The projection is bounded. -/
  T_le : ∀ p ∈ A.carrier, ‖A.T p‖ ≤ C
  /-- The form is bounded. -/
  a_le : ∀ p ∈ A.carrier, ‖A.a p‖ ≤ C
  /-- The form is Lipschitz. -/
  a_sub : ∀ p ∈ A.carrier, ∀ y, ‖y - p‖ ≤ δ → ‖A.a y - A.a p‖ ≤ C * ‖y - p‖
  /-- The form is approximated to second order. -/
  a_taylor : ∀ p ∈ A.carrier, ∀ y, ‖y - p‖ ≤ δ →
    ‖A.a y - A.a p - fderiv ℝ A.a p (y - p)‖ ≤ C * ‖y - p‖ ^ 2
  /-- The derivative of the form is bounded. -/
  fderiv_a_le : ∀ p ∈ A.carrier, ‖fderiv ℝ A.a p‖ ≤ C
  /-- The derivative of the form is Lipschitz. -/
  fderiv_a_sub : ∀ p ∈ A.carrier, ∀ y, ‖y - p‖ ≤ δ →
    ‖fderiv ℝ A.a y - fderiv ℝ A.a p‖ ≤ C * ‖y - p‖
  /-- The differential of the form is bounded. -/
  form_le : ∀ p ∈ A.carrier, ‖A.form p‖ ≤ C
  /-- The Reeb field is bounded. -/
  reeb_le : ∀ p ∈ A.carrier, ‖A.reeb p‖ ≤ C
  /-- The Reeb field is Lipschitz. -/
  reeb_sub : ∀ p ∈ A.carrier, ∀ y, ‖y - p‖ ≤ δ → ‖A.reeb y - A.reeb p‖ ≤ C * ‖y - p‖
  /-- The projection to the planes is bounded. -/
  proj_le : ∀ p ∈ A.carrier, ‖A.proj p‖ ≤ C
  /-- The projection to the planes is Lipschitz. -/
  proj_sub : ∀ p ∈ A.carrier, ∀ y, ‖y - p‖ ≤ δ → ‖A.proj y - A.proj p‖ ≤ C * ‖y - p‖
  /-- Frames are bounded. -/
  frame_le : ∀ p ∈ A.carrier, ∀ e₁ e₂, A.IsFrame p e₁ e₂ → ‖e₁‖ ≤ C ∧ ‖e₂‖ ≤ C
  /-- The area form of covectors is Lipschitz. -/
  pairing_sub : ∀ p ∈ A.carrier, ∀ y, ‖y - p‖ ≤ δ → ∀ l : EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ,
    |A.pairing y l - A.pairing p l| ≤ C * ‖y - p‖ * ‖l‖ ^ 2
  /-- The length of covectors is Lipschitz. -/
  energy_sub : ∀ p ∈ A.carrier, ∀ y, ‖y - p‖ ≤ δ → ∀ l : EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ,
    |A.energy y l - A.energy p l| ≤ C * ‖y - p‖ * ‖l‖ ^ 2

/-- The two quadratic forms on covectors are homogeneous. -/
theorem pairing_energy_smul (y : EuclideanSpace ℝ (Fin N)) (r : ℝ)
    (l : EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ) :
    A.pairing y (r • l) = r ^ 2 * A.pairing y l ∧ A.energy y (r • l) = r ^ 2 * A.energy y l := by
  constructor
  · simp only [pairing, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.mul_im]
    ring
  · simp only [energy, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- A homogeneous quadratic function that is smooth in the point is Lipschitz in the point. -/
theorem exists_quadratic_sub
    {g : EuclideanSpace ℝ (Fin N) → (EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ) → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin N) × _ => g x.1 x.2) (A.nhd ×ˢ univ))
    (hV : IsOpen A.nhd) (hh : ∀ y r l, g y (r • l) = r ^ 2 * g y l) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ p ∈ A.carrier, ∀ y, ‖y - p‖ ≤ δ → ∀ l,
      |g y l - g p l| ≤ C * ‖y - p‖ * ‖l‖ ^ 2 := by
  obtain ⟨C, δ, hC, hδ, -, h⟩ := exists_taylor (hV.prod isOpen_univ)
    (A.isCompact.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ) 1))
    (prod_mono A.subset_nhd (subset_univ _)) hg
  refine ⟨C, δ, hC, hδ, fun p hp y hy l => ?_⟩
  rcases eq_or_ne l 0 with rfl | hl
  · have h0 : ∀ z, g z 0 = 0 := fun z => by
      have := hh z 2 0
      rw [show (2 : ℝ) • (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ) = 0 from
        ContinuousLinearMap.ext fun v => by simp] at this
      linarith
    simp [h0]
  set u := ‖l‖⁻¹ • l with hu
  have hun : u ∈ closedBall (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ) 1 := by
    rw [mem_closedBall_zero_iff, hu, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hl)]
  have hd : ‖((y, u) : EuclideanSpace ℝ (Fin N) × (EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ)) - (p, u)‖ =
      ‖y - p‖ := by simp [Prod.norm_def]
  have h1 := (h (p, u) ⟨hp, hun⟩ (y, u) (hd.trans_le hy)).2.1
  rw [hd, Real.norm_eq_abs] at h1
  have hl' : l = ‖l‖ • u := by
    rw [hu, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hl), one_smul]
  have hgl : ∀ z, g z l = ‖l‖ ^ 2 * g z u := fun z => by rw [← hh, ← hl']
  rw [hgl y, hgl p, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ‖l‖)]
  rw [mul_comm (C * ‖y - p‖)]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

/-- The neighbourhood on which the formulas are smooth is open. -/
theorem isOpen_nhd : IsOpen A.nhd := by
  have h1 := A.contDiffOn_norm_reebMultiple.continuousOn.isOpen_inter_preimage A.isOpen_dom
    (isOpen_Ioi (a := (0 : ℝ)))
  have hreeb : ContDiffOn ℝ ∞ A.reeb
      (A.dom ∩ {y | 0 < ∑ t, A.a y (A.reebMultiple y t) ^ 2}) :=
    ((A.contDiffOn_norm_reebMultiple.mono inter_subset_left).inv fun _ hy => ne_of_gt hy.2).smul
      ((ContDiffOn.sum fun t _ => (A.contDiffOn_a.clm_apply (A.contDiffOn_reebMultiple t)).smul
        (A.contDiffOn_reebMultiple t)).mono inter_subset_left)
  have hs : ∀ i, ContDiffOn ℝ ∞ (A.spanning · i)
      (A.dom ∩ {y | 0 < ∑ t, A.a y (A.reebMultiple y t) ^ 2}) := fun i =>
    ((A.contDiffOn_T.mono inter_subset_left).sub
      (((A.contDiffOn_a.clm_comp A.contDiffOn_T).mono inter_subset_left).smulRight hreeb)).clm_apply
        contDiffOn_const
  have hc : ContDiffOn ℝ ∞ A.areaSq (A.dom ∩ {y | 0 < ∑ t, A.a y (A.reebMultiple y t) ^ 2}) :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (((A.contDiffOn_form.mono inter_subset_left).clm_apply (hs i)).clm_apply (hs j)).pow 2
  have he : A.nhd = (A.dom ∩ {y | 0 < ∑ t, A.a y (A.reebMultiple y t) ^ 2}) ∩
      A.areaSq ⁻¹' Ioi 0 := Set.ext fun y => (and_assoc).symm
  rw [he]
  exact hc.continuousOn.isOpen_inter_preimage h1 (isOpen_Ioi (a := (0 : ℝ)))

/-- The squared lengths of the vectors of a frame sum to the total length of the coordinate
covectors. -/
theorem sum_energy_eq {p e₁ e₂ : EuclideanSpace ℝ (Fin N)} (he : A.IsFrame p e₁ e₂) :
    ∑ i, A.energy p ((EuclideanSpace.proj i).smulRight (1 : ℂ)) = ‖e₁‖ ^ 2 + ‖e₂‖ ^ 2 := by
  simp [he.energy_eq, EuclideanSpace.norm_sq_eq, Finset.sum_add_distrib]

/-- The frames of all points are bounded. -/
theorem exists_frame_bound : ∃ C : ℝ, ∀ p ∈ A.carrier, ∀ e₁ e₂, A.IsFrame p e₁ e₂ →
    ‖e₁‖ ^ 2 + ‖e₂‖ ^ 2 ≤ C := by
  let l : Fin N → EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).smulRight (1 : ℂ)
  have h1 : ∀ i, ContinuousOn (fun p => A.energy p (l i)) A.carrier := fun i =>
    A.contDiffOn_energy.continuousOn.comp (f := fun p => (p, l i))
      (continuousOn_id.prodMk continuousOn_const) fun p hp => ⟨A.subset_nhd hp, mem_univ _⟩
  obtain ⟨C, hC⟩ := A.isCompact.exists_bound_of_continuousOn
    (continuousOn_finsetSum Finset.univ fun i _ => h1 i)
  refine ⟨C, fun p hp e₁ e₂ he => ?_⟩
  have h := hC p hp
  rw [Real.norm_eq_abs] at h
  rw [← A.sum_energy_eq he]
  exact (le_abs_self _).trans h

/-- There are uniform estimates. -/
theorem exists_bounds : ∃ C δ, A.Bounds C δ := by
  have hn := A.isOpen_nhd
  have hdom : A.nhd ⊆ A.dom := inter_subset_left
  obtain ⟨C₁, δ₁, hC₁, hδ₁, -, hΦ⟩ := exists_taylor hn A.isCompact A.subset_nhd
    (A.contDiffOn_Φ.mono hdom)
  obtain ⟨C₂, δ₂, hC₂, hδ₂, -, hT⟩ := exists_taylor hn A.isCompact A.subset_nhd
    (A.contDiffOn_T.mono hdom)
  obtain ⟨C₃, δ₃, hC₃, hδ₃, -, ha⟩ := exists_taylor hn A.isCompact A.subset_nhd
    (A.contDiffOn_a.mono hdom)
  obtain ⟨C₄, δ₄, hC₄, hδ₄, -, hda⟩ := exists_taylor hn A.isCompact A.subset_nhd
    ((A.contDiffOn_a.fderiv_of_isOpen A.isOpen_dom (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).mono hdom)
  obtain ⟨C₅, δ₅, hC₅, hδ₅, -, hform⟩ := exists_taylor hn A.isCompact A.subset_nhd
    (A.contDiffOn_form.mono hdom)
  obtain ⟨C₆, δ₆, hC₆, hδ₆, -, hreeb⟩ := exists_taylor hn A.isCompact A.subset_nhd
    A.contDiffOn_reeb
  obtain ⟨C₇, δ₇, hC₇, hδ₇, hsub, hproj⟩ := exists_taylor hn A.isCompact A.subset_nhd
    A.contDiffOn_proj
  obtain ⟨C₈, δ₈, hC₈, hδ₈, hpair⟩ := A.exists_quadratic_sub A.contDiffOn_pairing hn
    fun y r l => (A.pairing_energy_smul y r l).1
  obtain ⟨C₉, δ₉, hC₉, hδ₉, hen⟩ := A.exists_quadratic_sub A.contDiffOn_energy hn
    fun y r l => (A.pairing_energy_smul y r l).2
  obtain ⟨C₀, hC₀⟩ := A.exists_frame_bound
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + C₇ + C₈ + C₉ + max C₀ 0 := ⟨_, rfl⟩
  have h0 : 0 ≤ max C₀ 0 := le_max_right _ _
  have hCpos : (0 : ℝ) < 8 * C := by linarith
  set δ := min (8 * C)⁻¹ (min δ₁ (min δ₂ (min δ₃ (min δ₄ (min δ₅ (min δ₆ (min δ₇
    (min δ₈ δ₉)))))))) with hδ
  have hδpos : 0 < δ := by
    simp only [hδ, lt_min_iff]
    exact ⟨inv_pos.2 hCpos, hδ₁, hδ₂, hδ₃, hδ₄, hδ₅, hδ₆, hδ₇, hδ₈, hδ₉⟩
  have hle := hδ.le.trans (min_le_right _ _)
  simp only [le_min_iff] at hle
  obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉⟩ := hle
  have hz : ∀ {p : EuclideanSpace ℝ (Fin N)} {D : ℝ}, 0 ≤ D → ‖p - p‖ ≤ D := fun {p D} hD => by
    simpa using hD
  have key : ∀ {r C' : ℝ}, 0 ≤ r → C' ≤ C → C' * r ≤ C * r := fun hr h =>
    mul_le_mul_of_nonneg_right h hr
  refine ⟨C, δ, ⟨by linarith, hδpos, ?_, (cthickening_mono l₇ _).trans hsub, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · calc 8 * C * δ ≤ 8 * C * (8 * C)⁻¹ := mul_le_mul_of_nonneg_left (min_le_left _ _) hCpos.le
      _ = 1 := mul_inv_cancel₀ hCpos.ne'
  · intro p hp y hy h
    have := (hΦ p hp y (h.trans l₁)).2.2
    rw [A.Φ_eq p hp, A.Φ_eq y hy] at this
    exact this.trans (key (sq_nonneg _) (by linarith))
  · exact fun p hp y h => ((hT p hp y (h.trans l₂)).2.1).trans (key (norm_nonneg _) (by linarith))
  · exact fun p hp => (hT p hp p (hz hδ₂.le)).1.trans (by linarith)
  · exact fun p hp => (ha p hp p (hz hδ₃.le)).1.trans (by linarith)
  · exact fun p hp y h => ((ha p hp y (h.trans l₃)).2.1).trans (key (norm_nonneg _) (by linarith))
  · exact fun p hp y h => ((ha p hp y (h.trans l₃)).2.2).trans (key (sq_nonneg _) (by linarith))
  · exact fun p hp => (hda p hp p (hz hδ₄.le)).1.trans (by linarith)
  · exact fun p hp y h => ((hda p hp y (h.trans l₄)).2.1).trans (key (norm_nonneg _) (by linarith))
  · exact fun p hp => (hform p hp p (hz hδ₅.le)).1.trans (by linarith)
  · exact fun p hp => (hreeb p hp p (hz hδ₆.le)).1.trans (by linarith)
  · exact fun p hp y h => ((hreeb p hp y (h.trans l₆)).2.1).trans (key (norm_nonneg _)
      (by linarith))
  · exact fun p hp => (hproj p hp p (hz hδ₇.le)).1.trans (by linarith)
  · exact fun p hp y h => ((hproj p hp y (h.trans l₇)).2.1).trans (key (norm_nonneg _)
      (by linarith))
  · intro p hp e₁ e₂ he
    have h := hC₀ p hp e₁ e₂ he
    have h' : C₀ ≤ max C₀ 0 := le_max_left _ _
    constructor <;> nlinarith [norm_nonneg e₁, norm_nonneg e₂]
  · exact fun p hp y h l => (hpair p hp y (h.trans l₈) l).trans
      (mul_le_mul_of_nonneg_right (key (norm_nonneg _) (by linarith)) (sq_nonneg _))
  · exact fun p hp y h l => (hen p hp y (h.trans l₉) l).trans
      (mul_le_mul_of_nonneg_right (key (norm_nonneg _) (by linarith)) (sq_nonneg _))

namespace Bounds

variable {A} {C δ : ℝ} (hB : A.Bounds C δ) {p : EuclideanSpace ℝ (Fin N)}
include hB

/-- The coordinate along the Reeb vector is bounded. -/
theorem norm_tau_le (hp : p ∈ A.carrier) : ‖A.tau p‖ ≤ C ^ 2 := by
  rw [sq]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hB.a_le p hp) (hB.T_le p hp) (norm_nonneg _) (le_trans zero_le_one hB.one_le))

/-- The coordinate of the plane is bounded. -/
theorem norm_zeta_le (hp : p ∈ A.carrier) : ‖A.zeta p‖ ≤ 2 * C ^ 3 := by
  have hC : (0 : ℝ) ≤ C := le_trans zero_le_one hB.one_le
  obtain ⟨h1, h2⟩ := hB.frame_le p hp _ _ (A.isFrame hp)
  refine (norm_add_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply,
    norm_one, Complex.norm_I, mul_one, mul_one, two_mul]
  refine add_le_add ?_ ?_
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [pow_succ, sq]
    refine mul_le_mul ?_ (hB.T_le p hp) (norm_nonneg _) (by positivity)
    refine ((A.form p).flip.le_opNorm _).trans ?_
    rw [ContinuousLinearMap.opNorm_flip]
    exact mul_le_mul (hB.form_le p hp) h2 (norm_nonneg _) hC
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [pow_succ, sq]
    exact mul_le_mul (((A.form p).le_opNorm _).trans
      (mul_le_mul (hB.form_le p hp) h1 (norm_nonneg _) hC)) (hB.T_le p hp) (norm_nonneg _)
      (by positivity)

/-- A projected vector is bounded by its coordinates. -/
theorem norm_T_le_coord (hp : p ∈ A.carrier) (v : EuclideanSpace ℝ (Fin N)) :
    ‖A.T p v‖ ≤ 3 * C * max |A.tau p v| ‖A.zeta p v‖ := by
  obtain ⟨h1, h2⟩ := hB.frame_le p hp _ _ (A.isFrame hp)
  have hm : 0 ≤ max |A.tau p v| ‖A.zeta p v‖ := (abs_nonneg _).trans (le_max_left _ _)
  rw [A.T_eq hp]
  refine (norm_add₃_le ..).trans ?_
  simp only [norm_smul, Real.norm_eq_abs]
  have e0 := mul_le_mul (le_max_left |A.tau p v| ‖A.zeta p v‖) (hB.reeb_le p hp) (norm_nonneg _) hm
  have e1 := mul_le_mul ((Complex.abs_re_le_norm (A.zeta p v)).trans
    (le_max_right |A.tau p v| _)) h1 (norm_nonneg _) hm
  have e2 := mul_le_mul ((Complex.abs_im_le_norm (A.zeta p v)).trans
    (le_max_right |A.tau p v| _)) h2 (norm_nonneg _) hm
  nlinarith

/-- **The coordinate map is bi-Lipschitz near its centre.** -/
theorem norm_sub_le_coord (hp : p ∈ A.carrier) {y y' : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ A.carrier) (hy' : y' ∈ A.carrier) (h : ‖y - p‖ ≤ δ / 2) (h' : ‖y' - p‖ ≤ δ / 2) :
    ‖y - y'‖ ≤ 6 * C * max |A.tau p (y - y')| ‖A.zeta p (y - y')‖ := by
  have hC : (0 : ℝ) ≤ C := le_trans zero_le_one hB.one_le
  have hd : ‖y - y'‖ ≤ δ := by
    calc ‖y - y'‖ = ‖(y - p) - (y' - p)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ δ / 2 + δ / 2 := (norm_sub_le _ _).trans (add_le_add h h')
      _ = δ := by ring
  have h1 := hB.tangent y' hy' y hy hd
  have h2 : ‖A.T y' (y - y') - A.T p (y - y')‖ ≤ C * (δ / 2) * ‖y - y'‖ := by
    rw [← sub_apply]
    exact ((A.T y' - A.T p).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((hB.T_sub p hp y' (h'.trans (by linarith [hB.pos]))).trans
        (mul_le_mul_of_nonneg_left h' hC)) (norm_nonneg _))
  have h3 := hB.norm_T_le_coord hp (y - y')
  have h4 : ‖y - y'‖ ≤ ‖y - y' - A.T y' (y - y')‖ + ‖A.T y' (y - y') - A.T p (y - y')‖ +
      ‖A.T p (y - y')‖ := by
    refine le_trans (le_of_eq ?_) norm_add₃_le
    rw [sub_add_sub_cancel, sub_add_cancel]
  have h5 : C * ‖y - y'‖ ^ 2 ≤ C * δ * ‖y - y'‖ := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hC) (norm_nonneg _)
  nlinarith [norm_nonneg (y - y'), hB.small]

end Bounds

end Ambient

end ContactOpenBook
