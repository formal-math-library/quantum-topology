/-
A parametrix that is symmetric near the diagonal of the interior.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.ImageParametrix
import Canon.Lemmas.FieldTheoryResults.BVBFV.SwapPairs
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.PartsChart
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.ShiftedImmersion
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# A symmetric parametrix

Half the sum of the parametrix with image charges for the two parts of the boundary and the signed
transpose of that for the exchanged parts satisfies the boundary conditions and is normalised, and
its defect of symmetry is smooth at the diagonal of the interior, since there the two parametrices
differ by a smooth form.

## Main results

* `FieldTheoryResults.BVBFV.exists_symmetricParametrix`: the parametrix.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} (P : PolarisedManifold n)

/-- An embedding with a bump, and a second map that is its reflection on the boundary. -/
theorem exists_reflectedEmbedding :
    ∃ (N : ℕ) (A₀ : AngularForm.Data (𝓡∂ (n + 1)) P.M N) (er : P.M → EuclideanSpace ℝ (Fin N)),
      A₀.orientation = P.orientation ∧
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ er ∧
      IsReflectedPair A₀ er A₀.e ∧ IsReflectedPair A₀ A₀.e er := by
  obtain ⟨N, e, he, -, hinj⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓡∂ (n + 1)) (M := P.M)
  obtain ⟨g, hg, hg0, hg1⟩ :=
    exists_contDiff_integral_eq_one (V := EuclideanSpace ℝ (Fin N)) one_pos
  let A₀ : AngularForm.Data (𝓡∂ (n + 1)) P.M N :=
    ⟨e, fun _ => 0, he, contMDiff_const, hinj, P.orientation, g, hg, 1, hg0, hg1⟩
  obtain ⟨er, hers, hereq, herd⟩ := exists_reflectedMap he
  -- a difference of tangent vectors is normal only if it vanishes
  have hnormal : ∀ (z : P.M) (a b : EuclideanSpace ℝ (Fin (n + 1))),
      A₀.proj z (mvfderiv (𝓡∂ (n + 1)) e z a - mvfderiv (𝓡∂ (n + 1)) e z b) = 0 → a = b := by
    intro z a b h
    refine sub_eq_zero.1 (A₀.injective_mfderiv z ?_)
    refine Eq.trans ?_ (map_zero (AngularForm.derivAt (𝓡∂ (n + 1)) A₀.e z)).symm
    show AngularForm.derivAt (𝓡∂ (n + 1)) A₀.e z (a - b) = 0
    rw [← A₀.proj_mfderiv z (a - b), map_sub]
    exact h
  refine ⟨N, A₀, er, rfl, hers, ⟨hereq, fun z hz v w hv hw h => ?_⟩,
    ⟨fun z hz => (hereq z hz).symm, fun z hz v w hv hw h => ?_⟩⟩
  · obtain ⟨ν, hν, hd⟩ := herd z hz
    rw [hd v] at h
    exact eq_and_apply_zero_eq_zero_of_reflection hν hv hw (hnormal z _ _ h).symm
  · obtain ⟨ν, hν, hd⟩ := herd z hz
    rw [hd w] at h
    obtain ⟨h1, h2⟩ := eq_and_apply_zero_eq_zero_of_reflection hν hw hv (hnormal z _ _ h)
    exact ⟨h1.symm, h1 ▸ h2⟩

variable {P} {q : ℕ}

/-- A form on pairs with vanishing pull-back where the first point is on a part of the boundary
vanishes there on the vectors tangent to the boundary at the first point. -/
theorem apply_eq_zero_of_pullback_fst {η : P.PairForm q} {z : P.N} {y : P.M}
    (h : Manifold.pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map P.incl id) η (z, y) = 0)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
    (hv : ∀ i, (v i).1 0 = 0) : η (P.incl z, y) v = 0 := by
  have hd := P.smooth_incl.mdifferentiableAt (x := z) (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  choose w hw using fun i => Manifold.LocalCohomology.exists_mfderiv_eq_of_apply_zero hd
    (isBoundaryPoint_incl P z) (P.isBoundary.2.2.2.1 z) (hv i)
  have h1 := DFunLike.congr_fun h (show Fin q → TangentSpace ((𝓡 n).prod (𝓡∂ (n + 1))) (z, y)
    from fun i => ((w i, (v i).2) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1))))
  rw [Manifold.pullback_apply] at h1
  refine Eq.trans (congrArg (η (P.incl z, y)) (funext fun i => ?_)) h1
  rw [mfderiv_prodMap hd mdifferentiableAt_id, mfderiv_id]
  exact Prod.ext (hw i).symm rfl

/-- A form on pairs with vanishing pull-back where the second point is on a part of the boundary
vanishes there on the vectors tangent to the boundary at the second point. -/
theorem apply_eq_zero_of_pullback_snd {η : P.PairForm q} {z : P.N} {x : P.M}
    (h : Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map id P.incl) η (x, z) = 0)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
    (hv : ∀ i, (v i).2 0 = 0) : η (x, P.incl z) v = 0 := by
  have hd := P.smooth_incl.mdifferentiableAt (x := z) (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  choose w hw using fun i => Manifold.LocalCohomology.exists_mfderiv_eq_of_apply_zero hd
    (isBoundaryPoint_incl P z) (P.isBoundary.2.2.2.1 z) (hv i)
  have h1 := DFunLike.congr_fun h (show Fin q → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡 n)) (x, z)
    from fun i => (((v i).1, w i) : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin n)))
  rw [Manifold.pullback_apply] at h1
  refine Eq.trans (congrArg (η (x, P.incl z)) (funext fun i => ?_)) h1
  rw [mfderiv_prodMap mdifferentiableAt_id hd, mfderiv_id]
  exact Prod.ext rfl (hw i).symm

/-- The transpose of a smooth form is smooth. -/
theorem isSmoothForm_transposeForm {η : P.PairForm q}
    (h : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η) :
    Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (transposeForm η) :=
  h.pullback contMDiff_swap

/-- The integrals over small spheres of the mean of two normalised forms, the second transposed
with its sign. -/
theorem tendsto_integral_spherePair_mean {η η' : P.PairForm n} (h : IsSmoothOnTwoPoints P η)
    (h' : IsSmoothOnTwoPoints P η') {y : P.M} (hy : (𝓡∂ (n + 1)).IsInteriorPoint y)
    (hlim : Tendsto (fun r => chartSign P y * Manifold.integral (𝓡 n)
      (Manifold.sphereOrientation n) (Manifold.pullback (𝓡 n)
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) η)) (𝓝[>] 0) (𝓝 1))
    (hlim' : Tendsto (fun r => chartSign P y * Manifold.integral (𝓡 n)
      (Manifold.sphereOrientation n) (Manifold.pullback (𝓡 n)
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) η')) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun r => chartSign P y * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
      (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r)
        ((2⁻¹ : ℝ) • (η + (-1 : ℝ) ^ (n + 1) • transposeForm η')))) (𝓝[>] 0) (𝓝 1) := by
  have hfin : n = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := finrank_euclideanSpace_fin.symm
  have hT := isSmoothOnTwoPoints_transposeForm h'
  have hlimT := ((tendsto_integral_spherePair_transposeForm h' hy hlim').const_mul
    ((-1 : ℝ) ^ (n + 1)))
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at hlimT
  have hsum := (hlim.add hlimT).const_mul (2⁻¹ : ℝ)
  rw [show (2⁻¹ : ℝ) * (1 + 1) = 1 by norm_num] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_contMDiff_spherePair hy] with r hr
  have hs : ∀ {α : P.PairForm n}, IsSmoothOnTwoPoints P α → Manifold.IsSmoothForm (𝓡 n)
      (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) α) :=
    fun hα => Manifold.isSmoothForm_of_forall_contDiffWithinAt fun u =>
      Manifold.contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun u' => hr.1 u')
        (hα.contDiffWithinAt _ (hr.2 u))
  rw [Manifold.pullback_smul, Manifold.integral_smul_top _ hfin, Manifold.pullback_add,
    Manifold.pullback_smul]
  rw [show ((Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) η) +
      (-1 : ℝ) ^ (n + 1) • Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (spherePair P y r) (transposeForm η')) = fun u =>
      Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) η u +
      ((-1 : ℝ) ^ (n + 1) • Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (spherePair P y r) (transposeForm η')) u from rfl,
    Manifold.integral_add_of_continuousInCharts (I := 𝓡 n) (Manifold.sphereOrientation n) (hs h).continuousInCharts
      ((hs hT).const_smul _).continuousInCharts hfin, Manifold.integral_smul_top _ hfin]
  simp only [smul_eq_mul]
  ring

variable (P)

/-- **The symmetric parametrix.** -/
theorem exists_symmetricParametrix :
    ∃ (η G : P.PairForm n) (D : P.PairForm (n + 1)) (W : Set (P.M × P.M)),
      IsSmoothOnTwoPoints P η ∧ VanishesOnParts P univ η ∧
      (∀ y, (𝓡∂ (n + 1)).IsInteriorPoint y →
        Tendsto (fun r => chartSign P y *
          Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
            (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) η))
          (𝓝[>] 0) (𝓝 1)) ∧
      Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D ∧
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D = 0 ∧
      (∀ q, q.1 ≠ q.2 → Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η q = D q) ∧
      (∀ z, D z ∈ Manifold.LocalCohomology.productTangentialZero (P.incl '' P.aPart)
        (P.incl '' P.bPart) (n + 1) z) ∧
      IsOpen W ∧ (∀ x, (𝓡∂ (n + 1)).IsInteriorPoint x → (x, x) ∈ W) ∧
      Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) W G ∧
      ∀ q ∈ W, (η - (-1 : ℝ) ^ (n + 1) • transposeForm η) q = G q := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  obtain ⟨N, A₀, er, hor, hers, hA, hB⟩ := exists_reflectedEmbedding P
  obtain ⟨η₁, γ₁, D₁, U₁, hs₁, hA₁, hB₁, hn₁, hD₁, hd₁, hdη₁, hDA₁, hDB₁, hU₁, hx₁, hγ₁, heq₁⟩ :=
    exists_imageParametrix A₀ hor hers hA hB P.isClopen_aPart
  obtain ⟨η₂, γ₂, D₂, U₂, hs₂, hA₂, hB₂, hn₂, hD₂, hd₂, hdη₂, hDA₂, hDB₂, hU₂, hx₂, hγ₂, heq₂⟩ :=
    exists_imageParametrix A₀ hor hers hA hB P.isClopen_aPart.compl
  rw [compl_compl] at hB₂ hDB₂
  set s : ℝ := (-1) ^ (n + 1) with hs
  have hss : s * s = 1 := by rw [hs, ← mul_pow]; simp
  let η : P.PairForm n := (2⁻¹ : ℝ) • (η₁ + s • transposeForm η₂)
  let D : P.PairForm (n + 1) := (2⁻¹ : ℝ) • (D₁ + s • transposeForm D₂)
  let W : Set (P.M × P.M) := (U₁ ∩ U₂) ∩ Prod.swap ⁻¹' (U₁ ∩ U₂)
  let G : P.PairForm n := (2⁻¹ : ℝ) • ((γ₁ - γ₂) - s • transposeForm (γ₁ - γ₂))
  have hWo : IsOpen W := (hU₁.inter hU₂).inter ((hU₁.inter hU₂).preimage continuous_swap)
  have hDT : Manifold.IsSmoothForm II (transposeForm D₂) := isSmoothForm_transposeForm hD₂
  have h₁₂ : Manifold.IsSmoothFormOn II (U₁ ∩ U₂) (γ₁ - γ₂) :=
    (hγ₁.mono inter_subset_left).sub (hγ₂.mono inter_subset_right)
  refine ⟨η, G, D, W, ?_, ⟨fun z hz y hne _ => ?_, fun z hz x hne _ => ?_⟩,
    fun y hy => tendsto_integral_spherePair_mean hs₁ hs₂ hy (hn₁ y hy) (hn₂ y hy),
    (hD₁.add (hDT.const_smul s)).const_smul _, ?_, fun q hq => ?_,
    fun q => ⟨fun hq v hv => ?_, fun hq v hv => ?_⟩, hWo,
    fun x hx => ⟨⟨hx₁ x hx, hx₂ x hx⟩, hx₁ x hx, hx₂ x hx⟩,
    ((h₁₂.mono inter_subset_left).sub (((h₁₂.pullback hWo (fun q _ => contMDiff_swap q)
      fun q hq => hq.2)).smul s)).smul _, fun q hq => ?_⟩
  · exact isSmoothOnTwoPointsIn_univ_iff.1 (((isSmoothOnTwoPointsIn_univ_iff.2 hs₁).add
      ((isSmoothOnTwoPointsIn_univ_iff.2 (isSmoothOnTwoPoints_transposeForm hs₂)).smul s)).smul _)
  · simp only [η]
    rw [Manifold.pullback_smul, Manifold.pullback_add, Manifold.pullback_smul]
    simp only [Pi.smul_apply, Pi.add_apply]
    rw [hA₁ z hz y hne, pullback_transposeForm_fst_eq_zero (hB₂ z hz y (Ne.symm hne))]
    simp
  · simp only [η]
    rw [Manifold.pullback_smul, Manifold.pullback_add, Manifold.pullback_smul]
    simp only [Pi.smul_apply, Pi.add_apply]
    rw [hB₁ z hz x hne, pullback_transposeForm_snd_eq_zero (hA₂ z hz x (Ne.symm hne))]
    simp
  · funext q
    have hTd : Manifold.extDeriv II (transposeForm D₂) q = 0 := by
      rw [extDeriv_transposeForm (hD₂.contDiffWithinAt _), hd₂, transposeForm,
        Manifold.pullback_zero]
      rfl
    simp only [D, Manifold.extDeriv_smul, Pi.smul_apply]
    rw [Manifold.extDeriv_add_apply ((hD₁.contDiffWithinAt q).differentiableWithinAt (by simp))
      (((hDT.const_smul s).contDiffWithinAt q).differentiableWithinAt (by simp)),
      Manifold.extDeriv_smul, Pi.smul_apply, hTd, hd₁]
    simp
  · have hT := isSmoothOnTwoPoints_transposeForm hs₂
    have hoff : ∀ {α : P.PairForm n}, IsSmoothOnTwoPoints P α →
        Manifold.IsSmoothFormOn II {z : P.M × P.M | z.1 ≠ z.2} α :=
      fun hα z hz => hα.contDiffWithinAt z hz
    simp only [η, D, Manifold.extDeriv_smul, Pi.smul_apply]
    rw [(hoff hs₁).extDeriv_add ((hoff hT).smul s) hq, Manifold.extDeriv_smul, Pi.smul_apply,
      extDeriv_transposeForm (hs₂.contDiffWithinAt _ fun e => hq e.symm), hdη₁ q hq]
    rw [show transposeForm (Manifold.extDeriv II η₂) q = transposeForm D₂ q from
      Manifold.BoundaryKernel.pullback_congr_apply (hdη₂ _ fun e => hq e.symm)]
    rfl
  · obtain ⟨x, y⟩ := q
    obtain ⟨z, hz, rfl⟩ := hq
    refine apply_eq_zero_of_pullback_fst ?_ v hv
    simp only [D]
    rw [Manifold.pullback_smul, Manifold.pullback_add, Manifold.pullback_smul]
    simp only [Pi.smul_apply, Pi.add_apply]
    rw [hDA₁ z hz y, pullback_transposeForm_fst_eq_zero (hDB₂ z hz y)]
    simp
  · obtain ⟨x, y⟩ := q
    obtain ⟨z, hz, rfl⟩ := hq
    refine apply_eq_zero_of_pullback_snd ?_ v hv
    simp only [D]
    rw [Manifold.pullback_smul, Manifold.pullback_add, Manifold.pullback_smul]
    simp only [Pi.smul_apply, Pi.add_apply]
    rw [hDB₁ z hz x, pullback_transposeForm_snd_eq_zero (hDA₂ z hz x)]
    simp
  · obtain ⟨⟨hq1, hq2⟩, hs1, hs2⟩ := hq
    refine ContinuousAlternatingMap.ext fun w => ?_
    have e1 := DFunLike.congr_fun (heq₁ q hq1) w
    have e2 := DFunLike.congr_fun (heq₂ q hq2) w
    have e3 := (DFunLike.congr_fun (heq₁ q.swap hs1) fun i => ((w i).2, (w i).1)).trans
      (ContinuousAlternatingMap.add_apply _ _ _)
    have e4 := (DFunLike.congr_fun (heq₂ q.swap hs2) fun i => ((w i).2, (w i).1)).trans
      (ContinuousAlternatingMap.add_apply _ _ _)
    simp only [ContinuousAlternatingMap.add_apply] at e1 e2
    simp only [η, G, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.add_apply, smul_eq_mul, transposeForm_apply]
    show (2⁻¹ : ℝ) * (η₁ q w + s * η₂ q.swap fun i => ((w i).2, (w i).1)) -
        s * (2⁻¹ * ((η₁ q.swap fun i => ((w i).2, (w i).1)) +
          s * transposeForm η₂ q.swap fun i => ((w i).2, (w i).1))) =
      2⁻¹ * (γ₁ q w - γ₂ q w -
        s * ((γ₁ q.swap fun i => ((w i).2, (w i).1)) - γ₂ q.swap fun i => ((w i).2, (w i).1)))
    rw [show (transposeForm η₂ q.swap fun i => ((w i).2, (w i).1)) = η₂ q w from
      transposeForm_apply η₂ q.swap fun i => ((w i).2, (w i).1)]
    linear_combination (2⁻¹ : ℝ) * e1 - (2⁻¹ : ℝ) * s * e3 + (2⁻¹ : ℝ) * s * e4 -
      (2⁻¹ : ℝ) * e2 - (2⁻¹ : ℝ) * η₂ q w * hss

end FieldTheoryResults.BVBFV
