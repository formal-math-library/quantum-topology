/-
A gauge on quadratic forms corrected in collars of the cusps.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.CollarMatrix
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.ImaginaryPart
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.SymSquareDensity

/-!
# A gauge on quadratic forms corrected in the collars

A gauge `f` acting on quadratic forms is multiplied by the inverse of a map that is the identity
below a height in the cusps and `diag (c, 1, c⁻¹)` above twice this height, where `c` is invariant
with logarithmic differential twice that of the gauge. The integral of the cubic density is four
times that of the gauge.

## Main definitions and results

* `FiniteTypeFoundations.collarFrame`: the corrected map.
* `FiniteTypeFoundations.collarFrame_smul`: equivariance.
* `FiniteTypeFoundations.setIntegral_cubicDensity_collarFrame`: the integral.
-/

noncomputable section

open Matrix Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace MeasureTheory
open scoped MatrixGroups ContDiff

namespace FiniteTypeFoundations

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {g : Fin k → SL(2, ℂ)}
  {m l : Fin k → S.Γ} {a b : Fin k → ℂ} {f : UpperHalfSpace → SL(2, ℂ)} {T₀ T : ℝ}
  {c : ℂ × ℝ → ℂ}

/-- The corrected map. -/
def collarFrame (S : CompleteStructure X) (g : Fin k → SL(2, ℂ)) (f : UpperHalfSpace → SL(2, ℂ))
    (c : ℂ × ℝ → ℂ) (hc : ∀ x, c x ≠ 0) (T : ℝ) (p : UpperHalfSpace) : SL(3, ℂ) :=
  Ptolemy.symPowerRep 3 (f p) * (collarMap c (cuspCutoff S g T) hc p)⁻¹

/-- The correction is invariant. -/
theorem collarMap_cuspCutoff_apply (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hc : ∀ x, c x ≠ 0) (hci : ∀ γ ∈ S.Γ, ∀ p, c (coords (γ p)) = c (coords p)) (T : ℝ)
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) (p : UpperHalfSpace) :
    collarMap c (cuspCutoff S g T) hc (γ p) = collarMap c (cuspCutoff S g T) hc p := by
  refine Subtype.ext ?_
  show collarEntries _ _ = collarEntries _ _
  rw [hci γ hγ, cuspCutoff_apply hΓ h T γ hγ]

/-- **The corrected map is equivariant.** -/
theorem collarFrame_smul (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hf : S.IsGauge f) (hc : ∀ x, c x ≠ 0)
    (hci : ∀ γ ∈ S.Γ, ∀ p, c (coords (γ p)) = c (coords p)) {A : SL(2, ℂ)}
    (hA : moebius A ∈ S.Γ) (p : UpperHalfSpace) :
    collarFrame S g f c hc T (A • p) =
      Ptolemy.symPowerRep 3 A * collarFrame S g f c hc T p := by
  have e : collarMap c (cuspCutoff S g T) hc (A • p) = collarMap c (cuspCutoff S g T) hc p :=
    collarMap_cuspCutoff_apply hΓ h hc hci T hA p
  unfold collarFrame
  rcases apply_eq_or_eq_neg hA hf.2.1 p with e' | e' <;> rw [e, e']
  · rw [map_mul, mul_assoc]
  · rw [symPowerRep_three_neg, map_mul, mul_assoc]

/-- The hypothesis on the parameters of the correction. -/
theorem contDiffAt_or_eventuallyEq (h : S.IsCuspCoordinates m l g a b) (hT : 2 ≤ T)
    (hT₀ : T₀ < T) (hdeep : ∀ (i : Fin k) (A : SL(2, ℂ)) (q : UpperHalfSpace), moebius A ∈ S.Γ →
      T₀ < q.t → ContDiffAt ℝ ∞ c (coords ((A * g i) • q))) (p : UpperHalfSpace) :
    ContDiffAt ℝ ∞ c (coords p) ∧ ContDiffAt ℝ ∞ (cuspCutoff S g T) (coords p) ∨
      cuspCutoff S g T =ᶠ[𝓝 (coords p)] fun _ => 0 := by
  by_cases hp : ∃ (i : Fin k) (A : SL(2, ℂ)) (q : UpperHalfSpace),
      moebius A ∈ S.Γ ∧ 1 < q.t ∧ (A * g i) • q = p
  swap
  · exact Or.inr (eventually_cuspCutoff_eq_zero h hp hT)
  obtain ⟨i, A, q, hA, hq, rfl⟩ := hp
  rcases lt_or_ge T₀ q.t with hlt | hge
  · exact Or.inl ⟨hdeep i A q hA hlt, (contDiffOn_cuspCutoff h hT).contDiffAt
      (isOpen_halfSpace.mem_nhds (UpperHalfSpace.t_pos _))⟩
  · refine Or.inr (eventually_nhds_coords ?_)
    have hc : Continuous fun r : UpperHalfSpace => ((A * g i)⁻¹ • r).t :=
      (continuous_snd.comp continuous_coords).comp (moebius (A * g i)⁻¹).continuous
    filter_upwards [eventually_cuspHeight_eq h hA i hq, hc.continuousAt.eventually (gt_mem_nhds
      (show _ < T by simpa only [inv_smul_smul] using hge.trans_lt hT₀))] with r hr hr'
    rw [cuspCutoff_coords, hr.2, Real.smoothTransition.zero_of_nonpos, Complex.ofReal_zero]
    rw [sub_nonpos, div_le_one (two_pos.trans_le hT)]
    exact hr'.le

/-- The corrected map is smooth. -/
theorem contDiffOn_collarFrame (h : S.IsCuspCoordinates m l g a b) (hf : S.IsGauge f) (hT : 2 ≤ T)
    (hT₀ : T₀ < T) (hc : ∀ x, c x ≠ 0) (hdeep : ∀ (i : Fin k) (A : SL(2, ℂ)) (q : UpperHalfSpace),
      moebius A ∈ S.Γ → T₀ < q.t → ContDiffAt ℝ ∞ c (coords ((A * g i) • q))) :
    ContDiffOn ℝ ∞ (matrixEntries (collarFrame S g f c hc T)) {x | 0 < x.2} := by
  have hV : ContDiffOn ℝ ∞ (matrixEntries fun p => (collarMap c (cuspCutoff S g T) hc p)⁻¹)
      {x | 0 < x.2} := contDiffOn_matrixEntries_inv fun x hx => by
    obtain ⟨p, rfl⟩ := exists_coords_eq hx
    exact (contDiffAt_matrixEntries_collarMap hx
      (contDiffAt_or_eventuallyEq h hT hT₀ hdeep p)).contDiffWithinAt
  have hS := contDiffOn_matrixEntries_symPowerRep (f := f) hf.1
  refine (contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ContDiffOn.sum
    (s := Finset.univ) fun n _ => (contDiffOn_pi.1 (contDiffOn_pi.1 hS i) n).mul
      (contDiffOn_pi.1 (contDiffOn_pi.1 hV n) j)).congr fun x hx => ?_
  obtain ⟨p, rfl⟩ := exists_coords_eq hx
  funext i j
  simp only [matrixEntries_coords]
  exact (congrFun (congrFun (Matrix.SpecialLinearGroup.coe_mul (Ptolemy.symPowerRep 3 (f p))
    (collarMap c (cuspCutoff S g T) hc p)⁻¹) i) j).trans Matrix.mul_apply

/-- **The integral of the corrected map.** -/
theorem setIntegral_cubicDensity_collarFrame (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (hf : S.IsGauge f) (hvol : S.volume ≠ ⊤) (hT : 2 ≤ T)
    (hT₀ : T₀ < T) (hc : ∀ x, c x ≠ 0) (hci : ∀ γ ∈ S.Γ, ∀ p, c (coords (γ p)) = c (coords p))
    (hdeep : ∀ (i : Fin k) (A : SL(2, ℂ)) (q : UpperHalfSpace), moebius A ∈ S.Γ → T₀ < q.t →
      ContDiffAt ℝ ∞ c (coords ((A * g i) • q)) ∧
        gradient c (coords ((A * g i) • q)) =
          (2 * c (coords ((A * g i) • q))) • mcForm f 0 0 (coords ((A * g i) • q)))
    {F : Set UpperHalfSpace} (hF : IsFundamentalDomain S.Γ F) :
    IntegrableOn (cubicDensity (collarFrame S g f c hc T)) (coords '' F) ∧
      ∫ x in coords '' F, cubicDensity (collarFrame S g f c hc T) x =
        4 * chernSimonsIntegral f F := by
  set G := collarFrame S g f c hc T
  set P := fun p => Ptolemy.symPowerRep 3 (f p) with hP
  set V := collarMap c (cuspCutoff S g T) hc
  have hsm := contDiffAt_or_eventuallyEq h hT hT₀ fun i A q hA hq => (hdeep i A q hA hq).1
  have hVs : ContDiffOn ℝ ∞ (matrixEntries V) {x | 0 < x.2} := fun x hx => by
    obtain ⟨p, rfl⟩ := exists_coords_eq hx
    exact (contDiffAt_matrixEntries_collarMap hx (hsm p)).contDiffWithinAt
  have hPs := contDiffOn_matrixEntries_symPowerRep (f := f) hf.1
  have hGs := contDiffOn_collarFrame h hf hT hT₀ hc fun i A q hA hq => (hdeep i A q hA hq).1
  have hd : ∀ {n : ℕ} {u : UpperHalfSpace → SL(n, ℂ)},
      ContDiffOn ℝ ∞ (matrixEntries u) {x | 0 < x.2} →
      ∀ p : UpperHalfSpace, DifferentiableAt ℝ (matrixEntries u) (coords p) := fun hu p =>
    (hu.differentiableOn (by simp)).differentiableAt (isOpen_halfSpace.mem_nhds p.t_pos)
  have hm : ((1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ ∞ := by exact_mod_cast le_top
  -- invariance
  have hinv : ∀ γ ∈ S.Γ, ∀ p, ∃ M : SL(2, ℂ),
      (∀ᶠ q in 𝓝 p, P (γ q) = Ptolemy.symPowerRep 3 M * P q) ∧
        ∀ᶠ q in 𝓝 p, G (γ q) = Ptolemy.symPowerRep 3 M * G q := by
    intro γ hγ p
    obtain ⟨M, hMγ, hM⟩ :=
      exists_eventually_apply_eq_mul (g := f) hf.1.continuousOn (hf.2.1 γ hγ) p
    refine ⟨M, hM.mono fun q hq => by simp only [P, hq, map_mul], .of_forall fun q => ?_⟩
    subst hMγ
    exact collarFrame_smul hΓ h hf hc hci hγ q
  have hdens : ∀ γ ∈ S.Γ, ∀ p,
      heightCube (γ p) * cubicDensity P (coords (γ p)) = heightCube p * cubicDensity P (coords p) ∧
        heightCube (γ p) * cubicDensity G (coords (γ p)) =
          heightCube p * cubicDensity G (coords p) := by
    intro γ hγ p
    obtain ⟨M, h1, h2⟩ := hinv γ hγ p
    exact ⟨heightCube_mul_cubicDensity (hΓ hγ) p (hd hPs _) (hd hPs _) _ h1,
      heightCube_mul_cubicDensity (hΓ hγ) p (hd hGs _) (hd hGs _) _ h2⟩
  have hPi : ∀ j, IsInvariantForm S.Γ (mixedLeft P j) := fun j γ hγ p => by
    obtain ⟨M, h1, -⟩ := hinv γ hγ p
    rw [mixedLeft, mixedLeft, smul_vecMul,
      mcForm_vecMul_jacobian γ p (hd hPs _) _ h1 (hd hPs p)]
  have hVi : ∀ j, IsInvariantForm S.Γ (mixedRight V j) := fun j γ hγ p =>
    mcForm_vecMul_jacobian γ p (hd hVs _) 1 (.of_forall fun q =>
      (collarMap_cuspCutoff_apply hΓ h hc hci T hγ q).trans (one_mul _).symm) (hd hVs p) j.2 j.1
  -- the exterior derivative
  have hdiv : ∀ p, heightCube p *
      divergence (fun x => ∑ j, mixedLeft P j x ⨯₃ mixedRight V j x) (coords p) =
        heightCube p * cubicDensity G (coords p) -
          4 * (heightCube p * cubicDensity f (coords p)) := fun p => by
    rw [divergence_mixed (x := coords p) p.t_pos hPs hVs (hd hGs p),
      cubicDensity_collarMap (x := coords p) p.t_pos ((hsm p).imp_left fun hh =>
        ⟨hh.1.of_le (WithTop.coe_le_coe.2 le_top), hh.2.of_le (WithTop.coe_le_coe.2 le_top)⟩),
      cubicDensity_symPowerRep (x := coords p) p.t_pos (hd hf.1 p) (hd hPs p)]
    ring!
  -- support
  obtain ⟨T₁, -, hlow⟩ := exists_forall_cubicDensity_eq_zero hΓ h hf
  obtain ⟨K, hK, hK1⟩ := exists_isCompact_forall_exists_lt_t hΓ h (max T₁ (2 * T))
  have hsupp : ∀ p, (∀ γ ∈ S.Γ, γ p ∉ K) →
      ∑ j, mixedLeft P j (coords p) ⨯₃ mixedRight V j (coords p) = 0 := by
    intro p hp
    obtain ⟨i, A, q, hA, hq, rfl⟩ := hK1 p hp
    obtain ⟨-, hlow', -⟩ := hlow i A q hA ((le_max_left _ _).trans_lt hq)
    have hqT : 2 * T < q.t := (le_max_right _ _).trans_lt hq
    set x := coords ((A * g i) • q)
    have hx : 0 < x.2 := UpperHalfSpace.t_pos _
    obtain ⟨hcs, hgr⟩ := hdeep i A q hA (by linarith)
    have hcd : DifferentiableAt ℝ c x := hcs.differentiableAt (by simp)
    have h1 : cuspCutoff S g T =ᶠ[𝓝 x] fun _ => 1 := by
      have hcont : Continuous fun r : UpperHalfSpace => ((A * g i)⁻¹ • r).t :=
        (continuous_snd.comp continuous_coords).comp (moebius (A * g i)⁻¹).continuous
      refine eventually_nhds_coords ?_
      filter_upwards [eventually_cuspHeight_eq h hA i (show 1 < q.t by linarith),
        hcont.continuousAt.eventually (lt_mem_nhds (show 2 * T < _ by
          simpa only [inv_smul_smul] using hqT))] with r hr hr'
      rw [cuspCutoff_coords, hr.2, Real.smoothTransition.one_of_one_le, Complex.ofReal_one]
      rw [le_sub_iff_add_le, le_div_iff₀ (two_pos.trans_le hT)]
      linarith
    have hVd : ∀ᶠ y in 𝓝 x, matrixEntries V y = fun i j =>
        (diagonal ![c y, 1, (c y)⁻¹] : Matrix (Fin 3) (Fin 3) ℂ) i j := by
      filter_upwards [h1, isOpen_halfSpace.mem_nhds hx] with y hy hy'
      obtain ⟨r, rfl⟩ := exists_coords_eq hy'
      simp only [V, matrixEntries_coords, collarMap, hy]
      rw [collarMatrix_one]
    have hV' : ∀ i j, matrixEntries (fun p => (V p)⁻¹) x i j =
        (diagonal ![(c x)⁻¹, 1, c x] : Matrix (Fin 3) (Fin 3) ℂ) i j := fun i' j' => by
      have e := hVd.self_of_nhds
      simp only [x, matrixEntries_coords] at e ⊢
      rw [Matrix.SpecialLinearGroup.coe_inv, show (V ((A * g i) • q) : Matrix (Fin 3) (Fin 3) ℂ) =
        diagonal ![c x, 1, (c x)⁻¹] from Matrix.ext fun i j => congrFun (congrFun e i) j,
        adjugate_fin_three]
      fin_cases i' <;> fin_cases j' <;> simp [x, hc]
    have hB : ∀ i j, mcForm V i j x = (diagonal ![2, 0, -2] : Matrix (Fin 3) (Fin 3) ℂ) i j •
        mcForm f 0 0 x := fun i' j' => by
      simp only [mcForm, Fin.sum_univ_three]
      rw [gradient_congr (hVd.mono fun y hy => congrFun (congrFun hy 0) j'),
        gradient_congr (hVd.mono fun y hy => congrFun (congrFun hy 1) j'),
        gradient_congr (hVd.mono fun y hy => congrFun (congrFun hy 2) j'), hV', hV', hV']
      have he : (c x)⁻¹ • gradient (fun y => c y) x = (2 : ℂ) • mcForm f 0 0 x := by
        rw [show (fun y => c y) = c from rfl, hgr, smul_smul]
        congr 1
        field_simp [hc x]
        rfl
      have he' : c x • (c x ^ 2)⁻¹ • gradient c x = (2 : ℂ) • mcForm f 0 0 x := by
        rw [← he, smul_smul, show c x * (c x ^ 2)⁻¹ = (c x)⁻¹ by field_simp [hc x]]
      fin_cases i' <;> fin_cases j' <;>
        simp [gradient_const, gradient_inv hcd (hc x), ← mcForm.eq_1]
      exacts [he, he']
    have hA' : ∀ i, mcForm P i i x = (![2, 0, -2] : Fin 3 → ℂ) i • mcForm f 0 0 x := fun i' => by
      funext a
      show mcMatrix P x a i' i' = _
      rw [hP, mcForm_symPowerRep hx (hd hf.1 _) a]
      fin_cases i' <;> simp
    rw [Fintype.sum_prod_type]
    simp [mixedLeft, mixedRight, Fin.sum_univ_three, hA', hB, cross_self]
  obtain ⟨hi, he⟩ := setIntegral_divergence_eq_zero hΓ hF
    (α := mixedLeft P) (β := mixedRight V)
    (fun j x hx => ((contDiffAt_mcForm hm hx hPs j.1 j.2).const_smul
      (-(1 / 2) : ℂ)).contDiffWithinAt)
    (fun j x hx => (contDiffAt_mcForm hm hx hVs j.2 j.1).contDiffWithinAt) hPi hVi
    (fun γ hγ p => by
      rw [hdiv, hdiv, (hdens γ hγ p).2, heightCube_mul_cubicDensity_apply hΓ hf γ hγ])
    hK hsupp
  simp only [hdiv] at hi he
  have hint := (integrableOn_cubicDensity_of_isGauge hΓ h hf hvol hF).const_mul (4 : ℂ)
  have hG : IntegrableOn (fun p => heightCube p * cubicDensity G (coords p)) F :=
    (hi.add hint).congr (.of_forall fun p => by simp)
  refine ⟨(integrableOn_image_coords_iff _ _).2 hG, ?_⟩
  rw [integral_sub hG hint, sub_eq_zero, integral_const_mul] at he
  rw [setIntegral_image_coords, he]
  exact congrArg _ (setIntegral_image_coords F (chernSimonsDensity f)).symm

end FiniteTypeFoundations

end
