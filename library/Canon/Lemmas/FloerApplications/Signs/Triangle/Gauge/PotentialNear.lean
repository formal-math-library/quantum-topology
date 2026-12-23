/-
The potentials of a family on the triangle for a complex family of structures vary continuously.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Near
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Segment

/-!
# Continuity of the potentials in the weighted norm

Along a continuous family on the triangle with a complex family of structures the potentials,
multiplied by the weight, are near each other uniformly on the triangle.  Away from the middle
corner this is the continuity of the folded families; near the corner the potential is the one of
the corner turned back by the conjugate of the corner factor in the structure, and the structures
are near because the gauges are.

## Main results

* `FarFloer.Signs.smul_eq_scaleBy_mul_cornerField`: the weighted term near the corner.
* `FarFloer.Signs.IsTriangleGauge.eventually_forall_weightedPotential_le`: the continuity.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter HeegaardFloer FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint cornerCoordinate
  cornerDerivative
  cornerRep scaleBy IsOverTriangle IsContinuousTriangleFamily)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- Near the corner a term of order zero, multiplied by the weight, is the one of the corner turned
back by the conjugate of the corner factor. -/
theorem smul_eq_scaleBy_mul_cornerField {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {q : ℝ × ℝ}
    (hA : A (cornerPoint q) * A (cornerPoint q) = -1) (hq : q.2 < 0) :
    triangleWeight (cornerPoint q) • B (cornerPoint q) =
      scaleBy (conj ((triangleWeight (cornerPoint q) : ℂ) / cornerDerivative q))
        (A (cornerPoint q)) * cornerField A B q := by
  set p := cornerPoint q with hp
  set z := (triangleWeight p : ℂ) / cornerDerivative q
  set c := cornerDerivative q
  have e : conj z * conj c = (triangleWeight p : ℂ) := by
    rw [← map_mul, div_mul_cancel₀ _ (cornerDerivative_ne_zero hq), Complex.conj_ofReal]
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at e1 e2
  have hsq : ∀ w, A p (A p w) = -w := fun w => DFunLike.congr_fun hA w
  ext w : 1
  show triangleWeight p • B p w = scaleBy (conj z) (A p) (scaleBy (conj c) (A p) (B p w))
  simp only [scaleBy, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
    map_add, map_smul, hsq]
  linear_combination (norm := module) (-e1) • B p w - e2 • A p (B p w)

/-- Two structures and two terms that are near stay near when the first are scaled and multiplied
with the second. -/
theorem norm_scaleBy_mul_sub_le {z : ℂ} {A A₀ B B₀ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {Mz M Mb : ℝ} (hz : ‖z‖ ≤ Mz) (hA : ‖A‖ ≤ M) (hB₀ : ‖B₀‖ ≤ Mb) :
    ‖scaleBy z A * B - scaleBy z A₀ * B₀‖ ≤
      Mz * (1 + M) * ‖B - B₀‖ + Mz * ‖A - A₀‖ * Mb := by
  have hz0 : 0 ≤ Mz := (norm_nonneg _).trans hz
  have hM : 0 ≤ M := (norm_nonneg _).trans hA
  have hS : ‖scaleBy z A‖ ≤ Mz * (1 + M) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_add]
    exact add_le_add (mul_le_mul ((Complex.abs_re_le_norm z).trans hz)
        ContinuousLinearMap.norm_id_le (norm_nonneg _) hz0)
      (mul_le_mul ((Complex.abs_im_le_norm z).trans hz) hA (norm_nonneg _) hz0)
  rw [show scaleBy z A * B - scaleBy z A₀ * B₀ =
      scaleBy z A * (B - B₀) + z.im • (A - A₀) * B₀ by
    rw [show z.im • (A - A₀) = scaleBy z A - scaleBy z A₀ by simp only [scaleBy]; module,
      mul_sub, sub_mul]
    abel]
  refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right hS (norm_nonneg _))) ((norm_mul_le _ _).trans ?_))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm z).trans hz)
    (norm_nonneg _)) hB₀ (norm_nonneg _) (by positivity)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {Tα Tβ Tγ : Set X} {x y v : X} {F : FramedTriple (d := d) Tα Tβ Tγ}
  {r : ℝ → StripRep d X} {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v} {k : ℤ}

/-- **The potentials are near, uniformly after multiplication by the weight.** -/
theorem IsTriangleGauge.eventually_forall_weightedPotential_le (hF : F.ExtendsLocally)
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1, IsOverTriangle (r τ) K ψ)
    (hc : IsContinuousTriangleFamily r (fun _ => K) x y v) (hK : IsComplexFamily K) {τ₀ : ℝ}
    (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) {G₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG₀ : IsTriangleGauge F (r τ₀) x y v k G₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] τ₀, ∀ p ∈ triangleStrip,
      ‖triangleWeight p • ((r τ).potential p - (r τ₀).potential p)‖ ≤ ε := by
  have h₀ := hG₀.isGaugedFields (hr τ₀ hτ₀) hK
  obtain ⟨C₁, hC₁1, hC₁⟩ := h₀.exists_bound
  set C := max C₁ ‖FloerAnalysis.Gauge.mulI d‖
  have hC1 : 1 ≤ C := hC₁1.trans (le_max_left _ _)
  have hC : ∀ p ∈ triangleStrip, ‖G₀ p‖ ≤ C ∧ ‖Ring.inverse (G₀ p)‖ ≤ C := fun p hp =>
    ⟨(hC₁ p hp).1.trans (le_max_left _ _), (hC₁ p hp).2.trans (le_max_left _ _)⟩
  have hI : ‖FloerAnalysis.Gauge.mulI d‖ ≤ C := le_max_right _ _
  -- the bounds late at the corner
  have tail : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ × ℝ → E} {l : ℝ → E},
      EndLimit g l (-1) → ∃ M T, 0 ≤ M ∧ ∀ q ∈ strip, T ≤ -q.2 → ‖g q‖ ≤ M := by
    intro E _ _ g l h
    obtain ⟨T, hT⟩ := h.exists_norm_sub_le one_pos
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h.contDiffOn_limit.continuousOn
    refine ⟨max (1 + B) 0, T, le_max_right _ _, fun q hq ht => ?_⟩
    have := norm_add_le (g q - l q.1) (l q.1)
    rw [sub_add_cancel] at this
    exact (this.trans (add_le_add (hT q hq (by simpa using ht)) (hB q.1 hq.1))).trans
      (le_max_left _ _)
  obtain ⟨l, -, hl, -⟩ := exists_endLimit_cornerFactor
  obtain ⟨Mz, Tz, hMz0, hMz⟩ :=
    tail (hl.comp_contDiff (Φ := fun z : ℂ => conj z) Complex.conjCLE.contDiff)
  obtain ⟨-, bc, -, -, hbc⟩ := h₀.corner
  obtain ⟨Mb, Tb, hMb0, hMb⟩ := tail hbc
  set T := max (max Tz Tb) 2
  obtain ⟨ε₀, hε₀, hε₀2, hlt⟩ := exists_cornerCoordinate_lt T
  set η := ε₀ / 4 with hηdef
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := by linarith
  -- the folds
  obtain ⟨hcl, -⟩ := isContinuousFamily_leftFold hr hc hη hη1
  obtain ⟨hcr, -⟩ := isContinuousFamily_rightFold hr hc hη hη1
  obtain ⟨hcc, -⟩ := isContinuousFamily_cornerFold hr hc hK
  set K₁ := Mz * (2 + C * C * C) + 1 with hK₁def
  set K₂ := Mz * (20 * C ^ 4) * Mb + 1 with hK₂def
  have hK₁ : 0 < K₁ := by positivity
  have hK₂ : 0 < K₂ := by positivity
  set δ := min (1 / (20 * C ^ 4)) (ε / (2 * K₂))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  filter_upwards [self_mem_nhdsWithin, hG₀.eventually_exists_gauge hF hr hc hK hτ₀ hδ,
    isSupContinuous_potential continuousOn_id (mapsTo_id _) hcl τ₀ hτ₀ ε hε,
    isSupContinuous_potential continuousOn_id (mapsTo_id _) hcr τ₀ hτ₀ ε hε,
    isSupContinuous_potential continuousOn_id (mapsTo_id _) hcc τ₀ hτ₀ (ε / (2 * K₁))
      (by positivity)] with τ hτ ⟨G, hG, hGn⟩ hL hR hQ p hp
  obtain ⟨-, hρ1, hρ0⟩ := triangleWeight_le p
  have small : ∀ {D : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, ‖D‖ ≤ ε → ‖triangleWeight p • D‖ ≤ ε :=
    fun {D} h => by
      rw [norm_smul, Real.norm_of_nonneg hρ0]
      exact (mul_le_of_le_one_left (norm_nonneg _) hρ1).trans h
  rcases lt_or_ge ‖p‖ ε₀ with hn | hn
  swap
  · have hcases : (p.2 ≤ -(2 * η) ∨ (η ≤ p.1 ∧ p.2 ≤ 1)) ∨
        (-p.2 ≤ -(2 * η) ∨ (η ≤ p.1 ∧ -p.2 ≤ 1)) := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp.1.1.1] at hn
      rcases le_max_iff.1 hn with h | h
      · rcases le_or_gt p.2 1 with h' | h'
        exacts [Or.inl (Or.inr ⟨by linarith, h'⟩), Or.inr (Or.inr ⟨by linarith, by linarith⟩)]
      · rcases le_abs.1 h with h' | h'
        exacts [Or.inr (Or.inl (by linarith)), Or.inl (Or.inl (by linarith))]
    rcases hcases with h | h
    · have e := (leftFold_eq hη hη1 p).1 h
      refine small ?_
      simpa [reparam, StripRep.potential, e] using hL p hp.1
    · have e : rightFold η p = p := by
        rw [rightFold, (leftFold_eq hη hη1 (p.1, -p.2)).1 h, neg_neg]
      refine small ?_
      simpa [reparam, StripRep.potential, e] using hR p hp.1
  -- near the corner
  have hs : p.1 < 1 / 2 := ((le_abs_self p.1).trans_lt ((norm_fst_le p).trans_lt hn)).trans hε₀2
  set q := cornerCoordinate p
  have hqs : q ∈ strip := (cornerCoordinate_mem hp hs).1
  have hqT : T ≤ -q.2 := by linarith [hlt p hp hn]
  have hq2 : q.2 ≤ -2 := by linarith [le_max_right (max Tz Tb) 2]
  have hqp : cornerPoint q = p := cornerPoint_cornerCoordinate hp hs
  have hfold : cornerFold q = q := by
    rw [cornerFold, foldTime_of_le one_pos (show q.2 ≤ -(2 * 1) by linarith)]
  have hpot : ∀ t ∈ Icc (0 : ℝ) 1, ∀ H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      IsTriangleGauge F (r t) x y v k H →
        (reparam (cornerRep (r t) K) cornerFold).potential q =
          cornerField (gaugedLead H) (r t).potential q := fun t ht H hH => by
    show (scaleBy _ (ContactIndependence.frameStructure (r t) K (cornerPoint (cornerFold q)))).comp
      ((r t).potential (cornerPoint (cornerFold q))) = _
    rw [hfold, hqp, hK.frameStructure_eq hp, ← hH.gaugedLead_eq (hr t ht) hp, cornerField, hqp]
  have hQ' := hQ q hqs
  simp only [id] at hQ'
  rw [hpot τ hτ G hG, hpot τ₀ hτ₀ G₀ hG₀] at hQ'
  have eτ := smul_eq_scaleBy_mul_cornerField (B := (r τ).potential)
    (gaugedLead_mul_self (p := cornerPoint q) (hG.isUnit (hqp ▸ hp))) (q := q) (by linarith)
  have e₀ := smul_eq_scaleBy_mul_cornerField (B := (r τ₀).potential)
    (gaugedLead_mul_self (p := cornerPoint q) (hG₀.isUnit (hqp ▸ hp))) (q := q) (by linarith)
  rw [hqp] at eτ e₀
  rw [smul_sub, eτ, e₀]
  set z := conj ((triangleWeight p : ℂ) / cornerDerivative q)
  have hz : ‖z‖ ≤ Mz := by
    have := hMz q hqs ((le_max_left Tz Tb).trans ((le_max_left _ 2).trans hqT))
    simpa only [hqp] using this
  obtain ⟨hGn₀, hGi₀⟩ := hC p hp
  have hCδ : C * δ ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)).trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith [le_self_pow₀ hC1 (show 4 ≠ 0 by norm_num)]
  obtain ⟨-, hGi⟩ := isUnit_and_norm_inverse_le (x := G p) (hG₀.isUnit hp) hGi₀
    ((mul_le_mul_of_nonneg_left (hGn p hp) (by linarith)).trans hCδ)
  have hA : ‖gaugedLead G p - gaugedLead G₀ p‖ ≤ 20 * C ^ 4 * δ := by
    refine (norm_gaugedLead_sub_le (C := 2 * C) (hI.trans (by linarith)) (hG₀.isUnit hp)
      (hG.isUnit hp) (hGn₀.trans (by linarith)) (hGi₀.trans (by linarith)) hGi
      (hGn p hp)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 (show 2 ≤ 4 by norm_num)) hδ.le]
  set A := gaugedLead G p
  set A₀ := gaugedLead G₀ p with hA₀def
  have hA₀ : ‖A₀‖ ≤ C * C * C := (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul hGn₀ hI (norm_nonneg _) (by linarith))) hGi₀ (norm_nonneg _) (by positivity))
  have hA1 : 20 * C ^ 4 * δ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq ?_
    field_simp
  have hAn : ‖A‖ ≤ C * C * C + 1 := by linarith [norm_le_norm_add_norm_sub' A A₀]
  set B := cornerField (gaugedLead G) (r τ).potential q
  set B₀ := cornerField (gaugedLead G₀) (r τ₀).potential q
  have hB₀ : ‖B₀‖ ≤ Mb := hMb q hqs ((le_max_right Tz Tb).trans ((le_max_left _ 2).trans hqT))
  refine (norm_scaleBy_mul_sub_le hz hAn hB₀).trans ?_
  have h1 : Mz * (1 + (C * C * C + 1)) * ‖B - B₀‖ ≤ ε / 2 := by
    refine (mul_le_mul (show Mz * (1 + (C * C * C + 1)) ≤ K₁ by linarith) hQ' (norm_nonneg _)
      hK₁.le).trans_eq ?_
    field_simp
  have h2 : Mz * ‖A - A₀‖ * Mb ≤ ε / 2 := by
    calc Mz * ‖A - A₀‖ * Mb ≤ Mz * (20 * C ^ 4 * δ) * Mb :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hMz0) hMb0
      _ = Mz * (20 * C ^ 4) * Mb * δ := by ring
      _ ≤ K₂ * (ε / (2 * K₂)) :=
          mul_le_mul (by linarith) (min_le_right _ _) hδ.le hK₂.le
      _ = ε / 2 := by field_simp
  linarith

end FarFloer.Signs
