/-
Holomorphic functions on the irreducible locus of the moduli space are constant.
-/
import Canon.Lemmas.Checks.HitchinSingular.HeisenbergForms
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.Coordinates
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.RatioPairing
import Canon.Lemmas.FurtherNotions.HitchinOperator.Proofs.VelocityPairing
import Canon.Lemmas.FurtherProofs.LaszloCone.ConeCharts
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Scalar

/-!
# Holomorphic functions on the irreducible locus

Hitchin's tensors contract the differential of a holomorphic function that the twists preserve to
holomorphic vector fields that the twists preserve.  At a Heisenberg representation no covector but
zero is in the kernel of all the tensors.  So where no holomorphic vector field but zero is
invariant under the twists, the holomorphic functions on the irreducible locus are constant.

## Main results

* `HitchinSingular.exists_variationPairing_ne_zero`: the kernel of the tensors.
* `HitchinSingular.exists_eq_const`: the functions.
-/

open Complex Filter FurtherTheory.Faithful FlatConnection LowDimensionalTopology.TwistedHodge
open FurtherNotions.HitchinFormula FurtherNotions.HitchinOperator QuantumRep.SUn Disproofs Set Topology
open UpperHalfPlane (upperHalfPlaneSet)
open scoped ContDiff Manifold Matrix MatrixGroups

noncomputable section

namespace HitchinSingular

variable {g n N : ℕ} {d : ZMod n}

/-- **Hitchin's tensors have no common kernel** at a Heisenberg representation. -/
theorem exists_variationPairing_ne_zero (Q : QuantumModuli g n d) (C : TeichmullerCoordinates g N)
    (y : EuclideanSpace ℝ (Fin N)) : ∃ m : irreducibleModuli g n d,
      ∀ mu : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ,
        (∀ X, mu (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X) = I * mu X) →
        mu ≠ 0 → ∃ lam : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ,
          (∀ X, lam (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X) =
            I * lam X) ∧ ∃ i, variationPairing Q C y i m lam mu ≠ 0 := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  have hh := C.isTeichmullerPoint_lift y
  obtain ⟨_, A, B, ρ, hAB, hρ⟩ := exists_tuple_mem_closure hg Q.rank_pos d
  have hp := isProperCocompact_markingHom hg hh
  obtain ⟨χ, hχ⟩ := exists_isCutoff hp
  obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff (two_pos.trans_le hg) ρ
  have hJ := (Q.complexStructureData _ hh ρ.toModuli).2
  refine ⟨ρ.toModuli, fun mu hmu hne => ?_⟩
  obtain ⟨f, hf, hfl⟩ := exists_formInner_eq_of_complex (markingHom_of hg hh) hp hχ hg hh hL
    hJ (ℓ := mu.toLinearMap) hmu
  obtain ⟨z₀, hz₀, hfz⟩ : ∃ z₀ ∈ upperHalfPlaneSet, f z₀ ≠ 0 := by
    by_contra! hn
    obtain ⟨F, -, hF, -⟩ := IsTangentForm.exists_holomorphic hL hg hh hJ
    refine hne (ContinuousLinearMap.ext fun X => ?_)
    have h2 : mu X = formInner χ f (F X) := hfl X _ (hF X)
    rw [h2, ← conj_formInner, hχ.formInner_congr (b' := fun _ => 0) hn, formInner_eq_integral]
    simp
  obtain ⟨b, hb, z₁, hz₁, hbz⟩ := exists_trace_mul_ne_zero hg hh hAB hρ hf hz₀ hfz
  obtain ⟨lam, hlam, hlamb⟩ := exists_higgsCovector hg hh hL hJ hb
  let q : quadraticDifferentials (markingHom (C.lift y)) :=
    ⟨_, indicator_mem_quadraticDifferentials hg hh hf hb⟩
  have hq : ∀ z ∈ upperHalfPlaneSet, q.1 z = (f z * b z).trace := fun z hz =>
    indicator_of_mem hz fun z => (f z * b z).trace
  obtain ⟨v, hv⟩ := exists_sum_variationPairing_ne_zero Q C y hχ {q} fun q' hq' h0 => hbz (by
    rw [Matrix.trace_mul_comm, ← hq z₁ hz₁, ← Finset.mem_singleton.1 hq', h0]
    rfl)
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (hv ρ b f hb hf lam mu (hlamb χ hχ) hfl ⟨q, Finset.mem_singleton_self q, 1, one_ne_zero,
      fun z hz => by rw [hq z hz, one_mul]⟩)
  exact ⟨lam, hlam, i, right_ne_zero_of_mul hi⟩

variable {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N} {y : EuclideanSpace ℝ (Fin N)}

/-- The differential of an invariant holomorphic function is in the kernel of Hitchin's tensors. -/
theorem variationPairing_dComplex_eq_zero
    (hQ : HasNoInvariantField Q (C.isTeichmullerPoint_lift y)) {a : irreducibleModuli g n d → ℂ}
    (ha : letI := Q.charted
      ∀ m, IsHolomorphicFunctionAt (𝓡 (moduliDim g n))
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y)) a m)
    (hinv : ∀ χ m, a (twistModuli χ m) = a m) (i : Fin N) (m : irreducibleModuli g n d)
    (lam : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ) :
    letI := Q.charted
    variationPairing Q C y i m lam (dComplex (𝓡 (moduliDim g n)) a m) = 0 := by
  let := Q.charted
  have := Q.isManifold
  let X (m : irreducibleModuli g n d) : EuclideanSpace ℝ (Fin (moduliDim g n)) :=
    -coordVariation Q C y i m (formVector Q m (reCLM.comp (dComplex (𝓡 (moduliDim g n)) a m)))
  have hX : ∀ m lam, variationPairing Q C y i m lam (dComplex (𝓡 (moduliDim g n)) a m) =
      lam (X m) := fun m lam => (map_neg lam _).symm
  have h0 : X = 0 := by
    refine hQ X (fun f m hf => ?_) fun χ m => ?_
    · have h1 := isHolomorphicFunctionAt_variationPairing (i := i) hf (.of_forall ha)
      simpa only [hX] using h1
    · have hT := (isHolomorphicSelfMap_twistModuli Q (C.isTeichmullerPoint_lift y) χ).1
      have h1 : (dComplex (𝓡 (moduliDim g n)) a (twistModuli χ m)).comp
          (dSelf (𝓡 (moduliDim g n)) (twistModuli χ) m) = dComplex (𝓡 (moduliDim g n)) a m :=
        ContinuousLinearMap.ext fun v => by
          rw [ContinuousLinearMap.comp_apply, ← dComplex_comp_self (ha _).1 hT]
          exact congrArg (fun f => dComplex (𝓡 (moduliDim g n)) f m v) (funext (hinv χ))
      refine PiLp.ext fun j => ofReal_injective ?_
      have h2 := variationPairing_twistModuli (Q := Q) (C := C) (y := y) (i := i) (m := m)
        (lam := ofRealCLM ∘L EuclideanSpace.proj j)
        (mu := dComplex (𝓡 (moduliDim g n)) a (twistModuli χ m)) χ
      rw [h1, hX, hX] at h2
      exact h2.symm
  rw [hX, h0, Pi.zero_apply, map_zero]

/-- Continuous families of matrices are injective near a parameter where they are. -/
theorem eventually_mulVec_eq_zero {X κ : Type*} [TopologicalSpace X] [Finite κ] {r : ℕ}
    {M : X → Matrix κ (Fin r) ℂ} {x : X} (hM : ContinuousAt M x)
    (h : ∀ w, M x *ᵥ w = 0 → w = 0) : ∀ᶠ y in 𝓝 x, ∀ w, M y *ᵥ w = 0 → w = 0 := by
  have := Fintype.ofFinite κ
  let T : Matrix κ (Fin r) ℂ →ₗ[ℂ] (Fin r → ℂ) →L[ℂ] κ → ℂ :=
    (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap
  have hT : Continuous T := T.continuous_of_finiteDimensional
  have h1 := ContinuousLinearMap.isOpen_injective.mem_nhds
    (show Function.Injective (T (M x)) from (injective_iff_map_eq_zero _).2 h)
  filter_upwards [(hT.continuousAt.comp hM).eventually h1] with y hy
  exact (injective_iff_map_eq_zero _).1 hy

/-- Invariant holomorphic functions are constant. -/
theorem exists_eq_const_of_invariant
    (hQ : HasNoInvariantField Q (C.isTeichmullerPoint_lift y)) {a : irreducibleModuli g n d → ℂ}
    (ha : letI := Q.charted
      ∀ m, IsHolomorphicFunctionAt (𝓡 (moduliDim g n))
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y)) a m)
    (hinv : ∀ χ m, a (twistModuli χ m) = a m) : ∃ c, ∀ m, a m = c := by
  let := Q.charted
  have := Q.isManifold
  have hJ := (hasHolomorphicFamilies_charted
    Q.toPrequantumModuli).hasHolomorphicCoordinates.hasHolomorphicFunctionsAt
      (C.isTeichmullerPoint_lift y)
  have := (LaszloCone.hasConeCharts (d := d) Q.two_le_genus
    Q.rank_pos).preconnectedSpace Q.two_le_genus Q.rank_pos
  obtain ⟨m₀, hm₀⟩ := exists_variationPairing_ne_zero Q C y
  obtain ⟨r, c, hm, hc⟩ : ∃ (r : ℕ) (c : OpenPartialHomeomorph (irreducibleModuli g n d)
      (Fin r → ℂ)), m₀ ∈ c.source ∧ IsHolomorphicChart (𝓡 (moduliDim g n))
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y)) c :=
    ⟨_, exists_isHolomorphicChart (hJ m₀) (finrank_eq_two_mul (hJ m₀))⟩
  choose G hG using fun i : Fin N => hc.exists_isVariationTensor i
  -- the coordinate directions
  have hcoord : ∀ x ∈ c.source, ∀ (j : Fin r) (w : Fin r → ℂ),
      dComplex (𝓡 (moduliDim g n)) (fun y => c y j) x
        (rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 (moduliDim g n)) c.symm (c x) w) = w j := fun x hx j w => by
    have h1 : (fun s => c (c.symm s) j) =ᶠ[𝓝 (c x)]
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) j := by
      filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with s hs
      exact congrFun (c.right_inv hs) j
    rw [hc.dComplex_rawDeriv_symm hx (hc.holomorphic x hx j), h1.fderiv_eq,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply]
  let M (s : Fin r → ℂ) : Matrix (Fin N × Fin r) (Fin r) ℂ := .of fun p e => G p.1 e p.2 s
  have h0 : ∀ w, M (c m₀) *ᵥ w = 0 → w = 0 := fun w hw => by
    by_contra hn
    let mu : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ :=
      ∑ e, w e • dComplex (𝓡 (moduliDim g n)) (fun y => c y e) m₀
    have hmu : ∀ v, mu (rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 (moduliDim g n)) c.symm (c m₀) v) =
        ∑ e, w e * v e := fun v => by
      simp only [mu, sum_apply, smul_apply, hcoord m₀ hm, smul_eq_mul]
    have hmuI : ∀ v, mu (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m₀ v) =
        I * mu v := fun v => by
      simp only [mu, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by
        rw [(hc.holomorphic m₀ hm e).2]
        ring
    have hmue : ∀ e, mu (rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 (moduliDim g n)) c.symm (c m₀)
        (Pi.single e 1)) = w e := fun e => by simp [hmu, Pi.single_apply]
    obtain ⟨lam, hlam, i, hi⟩ := hm₀ mu hmuI fun h1 => hn (funext fun e => by
      rw [← hmue, h1, zero_apply, Pi.zero_apply])
    refine hi ?_
    rw [variationPairing_eq_sum hc (hG i) hm hlam hmuI]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
    have h2 : ∑ e, G i e k (c m₀) * w e = 0 := congrFun hw (i, k)
    refine Eq.trans ?_ (mul_eq_zero_of_right (lam (rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 (moduliDim g n))
      c.symm (c m₀) (Pi.single k 1))) h2)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by
      rw [hmue]
      ring
  let F (s : Fin r → ℂ) : ℂ := a (c.symm s)
  have h1 : ∀ s ∈ c.target, M s *ᵥ (fun e => fderiv ℂ F s (Pi.single e 1)) = 0 := fun s hs =>
    funext fun ⟨i, k⟩ => by
      have hx := c.map_target hs
      have h2 := variationPairing_dComplex_eq_zero hQ ha hinv i (c.symm s)
        (dComplex (𝓡 (moduliDim g n)) (fun y => c y k) (c.symm s))
      rw [variationPairing_eq_sum hc (hG i) hx (hc.holomorphic _ hx k).2 (ha _).2] at h2
      simp only [hcoord _ hx, hc.dComplex_rawDeriv_symm hx (ha _)] at h2
      have h3 : ∑ e, G i e k s * fderiv ℂ F s (Pi.single e 1) = 0 := by
        simpa [Pi.single_apply, c.right_inv hs] using h2
      exact h3
  have hMc : ContinuousAt M (c m₀) := continuousAt_pi.2 fun p => continuousAt_pi.2 fun e =>
    ((hG p.1).contDiffOn e p.2).continuousOn.continuousAt (c.open_target.mem_nhds (c.map_source hm))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_mulVec_eq_zero hMc h0).and (c.open_target.mem_nhds (c.map_source hm)))
  obtain ⟨b, hb⟩ := Metric.isOpen_ball.exists_is_const_of_fderiv_eq_zero (𝕜 := ℂ) (f := F)
    (convex_ball (c m₀) ε).isPreconnected (fun s hs => by
      have h2 := hc.differentiableAt (c.map_target (hball s hs).2) (ha _)
      rw [c.right_inv (hball s hs).2] at h2
      exact h2.differentiableWithinAt) fun s hs => by
      have h2 := (hball s hs).1 _ (h1 s (hball s hs).2)
      refine ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun e => LinearMap.ext_ring ?_)
      exact congrFun h2 e
  refine ⟨b, LaszloRigidity.eq_of_eventually_eq hJ ha (x := m₀) ?_⟩
  filter_upwards [(c.continuousAt hm).eventually (Metric.ball_mem_nhds _ hε),
    c.open_source.mem_nhds hm] with x hx hxs
  rw [← hb _ hx]
  exact congrArg a (c.left_inv hxs).symm

/-- **Holomorphic functions on the irreducible locus are constant** when no holomorphic vector field
but zero is invariant under the twists. -/
theorem exists_eq_const {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
    (hQ : HasNoInvariantField Q hh) :
    letI := Q.charted
    ∀ a : irreducibleModuli g n d → ℂ, (∀ m, IsHolomorphicFunctionAt (𝓡 (moduliDim g n))
      (Q.complexStructure h hh) a m) → ∃ c, ∀ m, a m = c := by
  let := Q.charted
  have := Q.isManifold
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  have := (LaszloCone.hasConeCharts (d := d) Q.two_le_genus
    Q.rank_pos).preconnectedSpace Q.two_le_genus Q.rank_pos
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  have hJ : Q.complexStructure (C.lift (C.coord h)) (C.isTeichmullerPoint_lift _) =
      Q.complexStructure h hh := funext fun m => complexStructure_congr Q (C.same_lift_coord h hh) m
  intro a ha
  -- the symmetric functions of the twisted functions
  have key : ∀ t : ℂ, ∃ c, ∀ m, ∏ χ, (t - a (twistModuli χ m)) = c := fun t =>
    exists_eq_const_of_invariant (Q := Q) (C := C) (y := C.coord h)
      (by rwa [HasNoInvariantField, hJ]) (fun m => by
        rw [hJ]
        exact .comp (z := fun m χ => a (twistModuli χ m)) (F := fun z => ∏ χ, (t - z χ))
          (Finset.analyticAt_fun_prod _ fun χ _ => analyticAt_const.sub
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) χ).analyticAt _))
          fun χ => (ha _).comp_self (isHolomorphicSelfMap_twistModuli Q hh χ)) fun χ m => by
      simp only [twistModuli_add]
      exact Equiv.prod_comp (Equiv.addRight χ) fun χ => t - a (twistModuli χ m)
  obtain ⟨m₀⟩ : Nonempty (irreducibleModuli g n d) :=
    ⟨(exists_variationPairing_ne_zero Q C 0).choose⟩
  have hfin : (range a).Finite := (finite_range fun χ => a (twistModuli χ m₀)).subset <| by
    rintro _ ⟨m, rfl⟩
    obtain ⟨c, hc⟩ := key (a m)
    have h0 : c = 0 := by
      rw [← hc m]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) (by rw [twistModuli_zero, sub_self])
    obtain ⟨χ, -, hχ⟩ := Finset.prod_eq_zero_iff.1 ((hc m₀).trans h0)
    exact ⟨χ, (sub_eq_zero.1 hχ).symm⟩
  have hcont : Continuous a := continuous_iff_continuousAt.2 fun m => (ha m).1.continuousAt
  have hsub := not_nontrivial_iff.1 fun hn =>
    (isPreconnected_range hcont).infinite_of_nontrivial hn hfin
  exact ⟨a m₀, fun m => hsub (mem_range_self m) (mem_range_self m₀)⟩

end HitchinSingular

end
