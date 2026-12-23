/-
Orientations of normal forms on the triangle along borders moved by changes.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TriangleSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Varying
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SectionMaps
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Reparam

/-!
# Constancy of orientations of normal forms on the triangle

An orientation of the normal forms on the triangle is constant along borders that a continuous
path of fields carries to framings of a path of potentials.  It only sees a potential on the
triangle.

## Main results

* `FarFloer.Signs.IsTriangleModelSign.fieldMul_eq`: a border moved by fields.
* `FarFloer.Signs.IsTriangleModelSign.congr`: equal potentials on the triangle.
-/

open scoped ContDiff Topology
open Set Filter MeasureTheory SingularInstanton FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis.Transverse (endMap endMap_apply)
open FarFloer.ContactIndependence (triangleStrip triangleTargets triangleSections triangleForms)
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a b c : Fin d → ℝ}
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- A field close to another on the triangle multiplies a right-hand side to a close one. -/
theorem dist_triangle_tgt_fieldMul_le {H H' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (f g g' : triangleTargetSubmodule d) {C : ℝ} (hC : ∀ q ∈ triangleStrip, ‖H q - H' q‖ ≤ C)
    (hg : (g : ℝ × ℝ → Fin d → ℂ) = fieldMul H f)
    (hg' : (g' : ℝ × ℝ → Fin d → ℂ) = fieldMul H' f) :
    ‖(triangleSpaces d).tgt g - (triangleSpaces d).tgt g'‖ ≤
      C * ‖(triangleSpaces d).tgt f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul (g := (triangleSpaces d).tgt f) ?_
  filter_upwards [Lp.coeFn_sub ((triangleSpaces d).tgt g) ((triangleSpaces d).tgt g'),
    triangleTargetEmb_ae_eq (p := 4) four_ne_top g, triangleTargetEmb_ae_eq (p := 4) four_ne_top g',
    triangleTargetEmb_ae_eq (p := 4) four_ne_top f, ae_mem_openStrip] with q h₁ h₂ h₃ h₄ hq
  rw [h₁, Pi.sub_apply]
  change ‖(triangleTargetEmb four_ne_top g : TriangleE d) q -
      (triangleTargetEmb four_ne_top g' : TriangleE d) q‖ ≤
    C * ‖(triangleTargetEmb four_ne_top f : TriangleE d) q‖
  rw [h₂, h₃, h₄, hg, hg', fieldMul_apply, fieldMul_apply, ← smul_sub, ← sub_apply, norm_smul,
    norm_smul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (((H q - H' q).le_opNorm _).trans ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (hC q (openStrip_subset_triangleStrip hq)) (norm_nonneg _)

/-- **Borders moved by changes.**  Where a continuous path of fields carries a border to framings
of a path of potentials, an orientation is constant. -/
theorem IsTriangleModelSign.fieldMul_eq (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (h : IsTriangleModelSign a b c sgn) {S G H : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : ∀ τ ∈ Icc (0 : ℝ) 1, IsTrianglePotential a b c (S τ))
    (hSc : IsTriangleSupContinuous S (Icc 0 1))
    (hG : IsSupContinuous G (Icc 0 1)) (hH : IsSupContinuous H (Icc 0 1)) (f : StripBorder d)
    (hψ : ∀ j, f.ψ j ∈ triangleTargets d) (hQ : ∀ i, (fun u => f.Q u i) ∈ triangleForms d)
    (hfr : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsTriangleFraming (f.transport (fieldMul (H τ)) (fieldMul (G τ))) (S τ)) :
    sgn (S 1) (f.transport (fieldMul (H 1)) (fieldMul (G 1))) =
      sgn (S 0) (f.transport (fieldMul (H 0)) (fieldMul (G 0))) := by
  classical
  obtain ⟨m, n, ψ, Q, M⟩ := f
  choose p ℓ₀ hp hℓ₀ using hQ
  let l : ℝ → Fin n → TriangleW d →L[ℝ] ℝ := fun τ i =>
    ((ℓ₀ i).comp (G τ (p i))).comp (triangleEval two_lt_four four_ne_top (p i))
  let e : ℝ → Fin m → TriangleE d := fun τ j =>
    if hm : (fieldMul (H τ) (ψ j) : ℝ × ℝ → Fin d → ℂ) ∈ triangleTargetSubmodule d then
      (triangleSpaces d).tgt ⟨fieldMul (H τ) (ψ j), hm⟩
    else 0
  have hh := Realisation.transportSign_of_varying (W := TriangleW d) (E := TriangleE d)
    (triangleSpaces d)
    (Dt := fun τ => triangleModelOperator (S τ)) (Lt := fun τ => triangleModelMap d (S τ))
    (ψ := fun τ j => fieldMul (H τ) (ψ j)) (Q := fun τ w => Q (fieldMul (G τ) w))
    (M := fun _ => M) (eψ := e) (ℓ := l)
    (fun τ hτ => realises_triangleModelMap ha hb hc (hS τ hτ))
    (fun τ hτ => isFredholm_triangleModelMap (hS τ hτ) ha hb hc)
    (continuousOn_triangleModelMap hS hSc)
  refine (h.transport S _ _ 1 hS hSc (hfr 0 (left_mem_Icc.2 zero_le_one))
    (hfr 1 (right_mem_Icc.2 zero_le_one))
    (hh (fun τ hτ => hfr τ hτ) ?_ ?_ ?_ ?_ continuousOn_const)).trans (one_mul _)
  · intro τ _ j hm
    exact dif_pos hm
  · refine continuousOn_pi.2 fun j τ₀ hτ₀ => Metric.continuousWithinAt_iff'.2 fun ε hε => ?_
    set F : TriangleE d := (triangleSpaces d).tgt ⟨ψ j, hψ j⟩
    have hk : 0 < ε / (‖F‖ + 1) := by positivity
    filter_upwards [hH τ₀ hτ₀ _ hk, self_mem_nhdsWithin] with τ hτ hτI
    have hm : ∀ σ ∈ Icc (0 : ℝ) 1,
        (fieldMul (H σ) (ψ j) : ℝ × ℝ → Fin d → ℂ) ∈ triangleTargetSubmodule d :=
      fun σ hσ => (hfr σ hσ).1 j
    rw [show e τ j = _ from dif_pos (hm τ hτI), show e τ₀ j = _ from dif_pos (hm τ₀ hτ₀),
      dist_eq_norm]
    refine (dist_triangle_tgt_fieldMul_le ⟨ψ j, hψ j⟩ _ _ (fun q hq => hτ q hq.1) rfl rfl).trans_lt
      ?_
    calc ε / (‖F‖ + 1) * ‖F‖ < ε / (‖F‖ + 1) * (‖F‖ + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) hk
      _ = ε := by field_simp
  · intro τ _ i w
    show Q (fieldMul (G τ) (w : ℝ × ℝ → Fin d → ℂ)) i = l τ i ((triangleSpaces d).emb w)
    simp only [l, ContinuousLinearMap.comp_apply, triangleEval_apply]
    rw [show FloerAnalysis.Punctured.rep ((triangleSpaces d).emb w) = (w : ℝ × ℝ → Fin d → ℂ) from
      rep_triangleSectionEmb two_lt_four four_ne_top w]
    exact congrFun (hℓ₀ i) _
  · refine continuousOn_pi.2 fun i => ?_
    have hval : ContinuousOn (fun τ => G τ (p i)) (Icc 0 1) := fun τ₀ hτ₀ =>
      Metric.continuousWithinAt_iff'.2 fun ε hε => by
        filter_upwards [hG τ₀ hτ₀ (ε / 2) (half_pos hε)] with τ hτ
        rw [dist_eq_norm]
        linarith [hτ _ (hp i).1]
    exact (continuousOn_const.clm_comp hval).clm_comp continuousOn_const

/-- Potentials that agree on the triangle have the same normal form. -/
theorem triangleModelOperator_congr {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : EqOn S' S triangleStrip) : triangleModelOperator S' = triangleModelOperator S := by
  funext ξ p
  simp only [triangleModelOperator]
  split_ifs with hp
  · rw [h hp]
  · rfl

/-- A potential is given by its values on the triangle. -/
theorem IsTrianglePotential.congr {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : IsTrianglePotential a b c S) (h : EqOn S' S triangleStrip) :
    IsTrianglePotential a b c S' := by
  have hm : ∀ (σ : ℤˣ), ∀ p ∈ strip, 1 ≤ ((σ : ℤ) : ℝ) * p.2 → p ∈ triangleStrip :=
    fun σ p hp hT => ⟨hp, fun e => by
      rw [mem_singleton_iff] at e
      rw [e] at hT
      norm_num at hT⟩
  refine ⟨hS.contDiffOn.congr h,
    convergesAtEnd_of_endMap (ε := 1) (T := 1) (by simpa using hS.left) fun p hp hT => ?_,
    convergesAtEnd_of_endMap (ε := 1) (T := 1) (by simpa using hS.corner) fun q hq hT => ?_,
    convergesAtEnd_of_endMap (ε := 1) (T := 1) (by simpa using hS.right) fun p hp hT => ?_⟩
  · rw [h (hm _ p hp hT)]
    simp [endMap_apply]
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    simp [cornerPotential, endMap_apply, h (cornerPoint_mem hq (by linarith)).1]
  · rw [h (hm _ p hp hT)]
    simp [endMap_apply]

/-- An orientation does not see the potential off the triangle. -/
theorem IsTriangleModelSign.congr (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (h : IsTriangleModelSign a b c sgn) {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : IsTrianglePotential a b c S) (he : EqOn S' S triangleStrip) {f : StripBorder d}
    (hf : IsTriangleFraming f S) : sgn S' f = sgn S f := by
  classical
  let γ : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ => if τ = 0 then S else S'
  have hγ : ∀ τ, EqOn (γ τ) S triangleStrip := fun τ => by
    simp only [γ]
    split
    exacts [fun _ _ => rfl, he]
  have key := h.eq_of_framing ha hb hc (S := γ) (u := 0) (v := 1) (fun τ _ => hS.congr (hγ τ))
    (fun τ₀ _ ε hε => Eventually.of_forall fun τ p hp => by
      rw [hγ τ hp, hγ τ₀ hp, sub_self, smul_zero, norm_zero]
      exact hε.le)
    (f := f) fun τ _ => by
      unfold IsTriangleFraming
      rwa [triangleModelOperator_congr (hγ τ)]
  simpa [γ] using key

end FarFloer.Signs
