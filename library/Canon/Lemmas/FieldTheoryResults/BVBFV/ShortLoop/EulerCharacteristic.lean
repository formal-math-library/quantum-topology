/-
Short loops and the Euler characteristic.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Lemmas.Manifold.DeRhamPeriods.Dirichlet
import Canon.Lemmas.Manifold.Integral.BoundaryStokes
import Canon.Lemmas.QuantisationTheory.BVBFV.CohomologicalFields
import Canon.Lemmas.RelativeCohomology.PairDimension
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace.ShortLoop
import Canon.FieldTheoryResults.BVBFV.BulkFace

/-!
# Short loops and the Euler characteristic

A form that is assigned to short loops must have the differential given by the residual fields.
On a connected manifold such a form exists if and only if the Euler characteristic vanishes.

## Main results

* `BVBFV.PolarisedManifold.exists_relativeForm_extDeriv_eq_iff`: exact forms of top degree.
* `FieldTheoryResults.BVBFV.ResidualSpace.sum_neg_one_pow_deg`: the residual fields count the Euler
  characteristic.
* `FieldTheoryResults.BVBFV.ResidualSpace.integral_shortLoopDifferential_eq_sum`
* `FieldTheoryResults.BVBFV.ResidualSpace.exists_relativeForm_extDeriv_eq_shortLoopDifferential_iff`
* `FieldTheoryResults.BVBFV.ResidualSpace.exists_extDeriv_eq_shortLoopDifferential_iff`: **on a closed
  connected manifold short loops have a form if and only if the Euler characteristic is zero.**
-/

open scoped Manifold ContDiff
open BVBFV Module QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.PolarisedManifold

variable {n : ℕ} (P : PolarisedManifold n)

/-- On a closed manifold the dimensions of the cohomology are the Betti numbers. -/
theorem finrank_cohomologyA_eq_bettiNumber [IsEmpty P.N] (q : ℕ) :
    finrank ℝ (P.cohomologyA q) = (AlgebraicTopology.bettiNumber q P.M).toNat := by
  rw [← AlgebraicTopology.finrank_relativeCohomology_empty]
  have e := (Manifold.DeRhamPeriods.IsBoundaryEmbedding.of_isBoundary P.smooth_incl
    P.isBoundary).deRhamEquiv P.isClopen_aPart q
  rw [Set.image_eq_empty.2 (Set.eq_empty_of_isEmpty P.aPart)] at e
  exact e.finrank_eq

/-- **A form of top degree on a connected manifold is the differential of one that vanishes on the
boundary** if and only if its integral is zero. -/
theorem exists_relativeForm_extDeriv_eq_iff [ConnectedSpace P.M]
    {θ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    (hθ : Manifold.IsSmoothForm (𝓡∂ (n + 1)) θ) :
    (∃ η ∈ Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl Set.univ n,
      Manifold.extDeriv (𝓡∂ (n + 1)) η = θ) ↔
      Manifold.integral (𝓡∂ (n + 1)) P.orientation θ = 0 := by
  constructor
  · rintro ⟨η, hη, rfl⟩
    rw [P.isBoundary.integral_extDeriv_eq P.smooth_incl hη.1,
      show Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl η = 0 from funext fun y => hη.2 y trivial,
      ← zero_smul ℝ (0 : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℝ),
      Manifold.LocalCohomology.integral_smul_form _ _ _ finrank_euclideanSpace_fin.symm, zero_mul]
  · intro h
    have hb : ∀ y ∈ (Set.univ : Set P.N), Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl θ y = 0 :=
      fun y _ => alternating_eq_zero (Nat.lt_succ_self n) _
    have hd : Manifold.extDeriv (𝓡∂ (n + 1)) θ = 0 :=
      funext fun x => alternating_eq_zero (Nat.lt_succ_self (n + 1)) _
    obtain ⟨η, hη⟩ := Manifold.mem_relativeExactForms_of_integral_wedgeForms_eq_zero
      P.smooth_incl P.incl_spec.2.2 P.incl_spec.2.1 P.incl_spec.1 Set.univ isClopen_univ
      P.orientation (Nat.add_zero (n + 1)) ⟨⟨θ, hθ, hb⟩, LinearMap.mem_ker.2 hd⟩ fun ζ => by
        obtain ⟨x₀⟩ : Nonempty P.M := inferInstance
        rw [Manifold.LocalCohomology.wedgeForms_comm, Nat.mul_zero, pow_zero, one_smul,
          Manifold.LocalCohomology.integral_castForm]
        refine (Manifold.LocalCohomology.pairing_degree_zero (t := ζ.1.1 x₀ ![]) (by simp)
          fun x => Or.inl (Manifold.eq_of_extDeriv_eq_zero ζ.1.2.1 (LinearMap.mem_ker.1 ζ.2) x
            x₀)).trans ?_
        rw [h, mul_zero]
    exact ⟨η.1, η.2, hη⟩

end BVBFV.PolarisedManifold

namespace FieldTheoryResults.BVBFV.ResidualSpace

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)

/-- The homogeneous coefficient vectors of degree `q`. -/
def homogeneousCoefficients (q : ℕ) : Submodule ℝ (W.Res → ℝ) where
  carrier := {a | IsHomogeneous W q a}
  add_mem' h h' r hr := by simp [h r hr, h' r hr]
  zero_mem' _ _ := rfl
  smul_mem' c _ h r hr := by simp [h r hr]

open Classical in
/-- Their dimension is the number of coordinates of degree `q`. -/
theorem finrank_homogeneousCoefficients (q : ℕ) :
    finrank ℝ (W.homogeneousCoefficients q) = Fintype.card {r : W.Res // W.deg r = q} := by
  have e : W.homogeneousCoefficients q ≃ₗ[ℝ] ({r : W.Res // W.deg r = q} → ℝ) :=
    LinearEquiv.ofBijective
      (LinearMap.funLeft ℝ ℝ (Subtype.val : {r : W.Res // W.deg r = q} → W.Res) ∘ₗ
        (W.homogeneousCoefficients q).subtype)
      ⟨fun a b h => Subtype.ext <| funext fun r => by
        by_cases hr : W.deg r = q
        · exact congrFun h ⟨r, hr⟩
        · rw [a.2 r hr, b.2 r hr],
      fun v => ⟨⟨fun r => if hr : W.deg r = q then v ⟨r, hr⟩ else 0, fun r hr => dif_neg hr⟩,
        funext fun r => dif_pos r.2⟩⟩
  rw [e.finrank_eq, finrank_fintype_fun_eq_card]

/-- The boundaries of degree `q + 1`. -/
def boundaries (q : ℕ) : Submodule ℝ (W.Res → ℝ) :=
  (W.homogeneousCoefficients q).map (differentialA W)

/-- The coordinates of degree `q` are counted by cycles and boundaries. -/
theorem finrank_homogeneousCoefficients_eq (q : ℕ) :
    finrank ℝ (W.homogeneousCoefficients q) =
      finrank ℝ (W.boundaries q) + finrank ℝ (cycles W q) := by
  rw [← LinearMap.finrank_range_add_finrank_ker
    ((differentialA W).domRestrict (W.homogeneousCoefficients q)), LinearMap.range_domRestrict]
  refine congrArg (_ + ·) ?_
  rw [← Submodule.finrank_map_subtype_eq]
  exact congrArg (fun K : Submodule ℝ (W.Res → ℝ) => finrank ℝ K)
    (Submodule.ext fun a => ⟨fun ⟨b, hb, e⟩ => e ▸ ⟨b.2, hb⟩, fun ha => ⟨⟨a, ha.1⟩, ha.2, rfl⟩⟩)

/-- The cycles with an exact form are the boundaries. -/
theorem map_ker_classA (q : ℕ) :
    (LinearMap.ker (P.classA (q + 1) ∘ₗ cycleForm W (q + 1))).map (cycles W (q + 1)).subtype =
      W.boundaries q := by
  classical
  refine Submodule.ext fun a => ⟨?_, ?_⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨c, hc⟩ := W.exists_primitive (q + 1) b.1 (cycleForm W (q + 1) b) b.2.1
      (fun x w => formA_apply W (q + 1) b.1 x w) hb
    refine ⟨fun r => if W.deg r = q then c r else 0, fun r hr => if_neg hr, funext fun s => ?_⟩
    rw [differentialA_apply]
    by_cases hs : W.deg s = q + 1
    · refine (Finset.sum_congr rfl fun r _ => ?_).trans (hc s)
      by_cases hr : W.deg r = q
      · rw [if_pos hr]
      · rw [W.differential_eq_zero r s (by omega), mul_zero, mul_zero]
    · refine (Finset.sum_eq_zero fun r _ => ?_).trans (b.2.1 s hs).symm
      by_cases hr : W.deg r = q
      · rw [W.differential_eq_zero r s (by omega), mul_zero]
      · rw [if_neg hr, zero_mul]
  · rintro ⟨c, hc, rfl⟩
    have hZ : differentialA W c ∈ cycles W (q + 1) :=
      ⟨isHomogeneous_differentialA W hc, differentialA_differentialA W c⟩
    exact ⟨⟨_, hZ⟩, LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2
      ⟨formA W q c, extDeriv_formA W q c hc⟩), rfl⟩

/-- In degree zero only the zero cycle has an exact form. -/
theorem ker_classA_zero : LinearMap.ker (P.classA 0 ∘ₗ cycleForm W 0) = ⊥ :=
  LinearMap.ker_eq_bot'.2 fun a ha => by
    obtain ⟨c, hc⟩ := W.exists_primitive 0 a.1 (cycleForm W 0 a) a.2.1
      (fun x w => formA_apply W 0 a.1 x w) ha
    refine Subtype.ext (funext fun s => ?_)
    by_cases hs : W.deg s = 0
    · rw [← hc s]
      exact Finset.sum_eq_zero fun r _ => by rw [W.differential_eq_zero r s (by omega), mul_zero]
    · exact a.2.1 s hs

/-- The number of boundaries of degree `q`. -/
def boundaryRank : ℕ → ℕ
  | 0 => 0
  | q + 1 => finrank ℝ (W.boundaries q)

/-- The cycles of degree `q` are counted by classes and boundaries. -/
theorem finrank_cycles (q : ℕ) :
    finrank ℝ (cycles W q) = finrank ℝ (P.cohomologyA q) + W.boundaryRank q := by
  rw [← LinearMap.finrank_range_add_finrank_ker (P.classA q ∘ₗ cycleForm W q),
    LinearMap.range_eq_top.2 (surjective_classA_cycleForm W q), finrank_top]
  refine congrArg (_ + ·) ?_
  cases q with
  | zero => rw [ker_classA_zero, finrank_bot, boundaryRank]
  | succ q => rw [boundaryRank, ← map_ker_classA, Submodule.finrank_map_subtype_eq]

/-- **The residual fields count the Euler characteristic** of the manifold relative to `∂₁M`. -/
theorem sum_neg_one_pow_deg :
    ∑ r, (-1 : ℤ) ^ W.deg r =
      ∑ q ∈ Finset.range (n + 2), (-1) ^ q * (finrank ℝ (P.cohomologyA q) : ℤ) := by
  classical
  have h1 : ∑ r, (-1 : ℤ) ^ W.deg r = ∑ q ∈ Finset.range (n + 2),
      (-1) ^ q * (finrank ℝ (W.homogeneousCoefficients q) : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 2))
      (g := W.deg) fun r _ => Finset.mem_range.2 (Nat.lt_succ_of_le (W.deg_le r))]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.1 hr).2], Finset.sum_const,
      nsmul_eq_mul, mul_comm, finrank_homogeneousCoefficients, Fintype.card_subtype]
  have h2 : ∀ m, ∑ q ∈ Finset.range m,
      (-1) ^ q * (finrank ℝ (W.homogeneousCoefficients q) : ℤ) =
        ∑ q ∈ Finset.range m, (-1) ^ q * (finrank ℝ (P.cohomologyA q) : ℤ) -
          (-1) ^ m * (W.boundaryRank m : ℤ) := fun m => by
    induction m with
    | zero => simp [boundaryRank]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, finrank_homogeneousCoefficients_eq,
        finrank_cycles]
      simp only [boundaryRank]
      push_cast
      ring
  have h3 : W.boundaries (n + 1) = ⊥ := (Submodule.eq_bot_iff _).2 <| by
    rintro _ ⟨c, hc, rfl⟩
    exact funext fun s => isHomogeneous_differentialA W hc s (by have := W.deg_le s; omega)
  rw [h1, h2, boundaryRank, h3, finrank_bot, Nat.cast_zero, mul_zero, sub_zero]

/-- **The integral of the differential of a short loop** is the Euler characteristic, up to sign. -/
theorem integral_shortLoopDifferential_eq_sum :
    Manifold.integral (𝓡∂ (n + 1)) P.orientation W.shortLoopDifferential =
      (-1) ^ n * ∑ r, (-1 : ℝ) ^ W.deg r := by
  refine (W.integral_sum_wedge _).trans ((Finset.sum_congr rfl fun r _ => ?_).trans
    (Finset.mul_sum _ _ _).symm)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (W.deg_le r)
  rw [← pow_add, ← pow_add, hm, Nat.add_sub_cancel_left]
  exact neg_one_pow_congr (by simp only [Nat.even_add, Nat.even_mul]; tauto)

/-- The differential of a short loop is smooth. -/
theorem isSmoothForm_shortLoopDifferential :
    Manifold.IsSmoothForm (𝓡∂ (n + 1)) W.shortLoopDifferential :=
  Submodule.sum_mem (Manifold.smoothForms (𝓡∂ (n + 1)) P.M (n + 1)) fun r _ =>
    Submodule.smul_mem _ _ (isSmoothForm_castForm _
      (Manifold.WedgeAlgebra.isSmoothForm_wedgeForms (W.chi r).2.1 (W.chiDual r).2.1))

/-- **Short loops on a connected manifold have a form that vanishes on the boundary** if and only if
the Euler characteristic of the manifold relative to `∂₁M` is zero. -/
theorem exists_relativeForm_extDeriv_eq_shortLoopDifferential_iff [ConnectedSpace P.M] :
    (∃ η ∈ Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl Set.univ n,
      Manifold.extDeriv (𝓡∂ (n + 1)) η = W.shortLoopDifferential) ↔
      ∑ q ∈ Finset.range (n + 2), (-1 : ℤ) ^ q * (finrank ℝ (P.cohomologyA q) : ℤ) = 0 := by
  rw [P.exists_relativeForm_extDeriv_eq_iff W.isSmoothForm_shortLoopDifferential,
    integral_shortLoopDifferential_eq_sum, mul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num)),
    ← sum_neg_one_pow_deg W]
  exact_mod_cast Iff.rfl

/-- **Short loops on a closed connected manifold have a form if and only if the Euler characteristic
is zero.** -/
theorem exists_extDeriv_eq_shortLoopDifferential_iff [ConnectedSpace P.M] [IsEmpty P.N] :
    (∃ η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin n]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡∂ (n + 1)) η ∧
        Manifold.extDeriv (𝓡∂ (n + 1)) η = W.shortLoopDifferential) ↔
      AlgebraicTopology.eulerCharacteristic P.M = 0 := by
  have h : AlgebraicTopology.eulerCharacteristic P.M =
      ∑ q ∈ Finset.range (n + 2), (-1) ^ q * (finrank ℝ (P.cohomologyA q) : ℤ) := by
    simp only [AlgebraicTopology.eulerCharacteristic, ← P.finrank_cohomologyA_eq_bettiNumber]
    refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
    refine Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun hlt => hq ?_))
    have : Subsingleton (P.cohomologyA q) :=
      ⟨fun x y => by rw [P.cohomologyA_eq_zero hlt x, P.cohomologyA_eq_zero hlt y]⟩
    simp [finrank_zero_of_subsingleton]
  rw [h, ← W.exists_relativeForm_extDeriv_eq_shortLoopDifferential_iff]
  exact ⟨fun ⟨η, hη, hd⟩ => ⟨η, ⟨hη, fun y => isEmptyElim y⟩, hd⟩,
    fun ⟨η, hη, hd⟩ => ⟨η, hη.1, hd⟩⟩

end FieldTheoryResults.BVBFV.ResidualSpace
