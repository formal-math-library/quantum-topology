/-
Pairings along a seam and pairings of the states of the seam.
-/
import Canon.Lemmas.SharedLemmasB.BVBFV.SeamContraction
import Canon.Lemmas.FieldTheory.BVBFV.SeriesSeamPairing.Unique
import Canon.Lemmas.FieldTheoryResults.BVBFV.GaussianPairing

/-!
# The pairing along a seam

Two manifolds with boundary are glued along a seam.  Let their states depend on the fields there as
two states of the seam do.  Then the pairing of the former along the seam is that of the latter.

## Main definitions

* `FieldTheoryResults.BVBFV.IsSeamFunctional`: a functional depends on the fields on the seam as another one.

## Main results

* `FieldTheoryResults.BVBFV.ae_wedgeValue_eq_of_disjoint`: fields with disjoint supports determine kernels
  almost everywhere.
* `FieldTheoryResults.BVBFV.coeff_eq_of_isGaussianPairing`: **the pairing along a seam is the pairing of the
  states of the seam.**

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Function Filter Manifold
open scoped Manifold ContDiff
open _root_.BVBFV QuantisationTheory.BVBFV SharedLemmasB

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M}

/-- A kernel times a function of the points. -/
def scaledKernel (s : (Fin k → G.S) → ℝ) (κ : SeamKernel G k) : SeamKernel G k :=
  ⟨κ.1, fun y => s y • κ.2.1 y, fun y => s y • κ.2.2 y⟩

/-- It has the degrees of the kernel. -/
theorem isBlockHomogeneous_scaledKernel {deg : Fin k → ℕ} (s : (Fin k → G.S) → ℝ)
    {κ : SeamKernel G k} (hκ : IsBlockHomogeneous G κ deg) :
    IsBlockHomogeneous G (scaledKernel s κ) deg := fun y c w =>
  ⟨(congrArg (s y * ·) (hκ y c w).1).trans (mul_left_comm _ _ _),
    (congrArg (s y * ·) (hκ y c w).2).trans (mul_left_comm _ _ _)⟩

/-- **Kernels with equal integrals against fields with disjoint supports** give equal products
almost everywhere. -/
theorem ae_wedgeValue_eq_of_disjoint {q deg : Fin k → ℕ} (hq : ∀ r, q r + deg r = n)
    {κ κ' : SeamKernel G k} (hκ : IsBlockHomogeneous G κ deg) (hκ' : IsBlockHomogeneous G κ' deg)
    (h : ∀ θ : ∀ r, (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (q r)]→L[ℝ] ℝ,
      (∀ r, IsSmoothForm (𝓡 n) (θ r)) → (∀ r r', r ≠ r' → ∀ s, θ r s = 0 ∨ θ r' s = 0) →
        IsConfigurationIntegrable M.orientation G.seamOrientation
            (kernelIntegrand G (fun y => List.ofFn fun r => seamFactor G (θ r) r y) κ) ∧
        IsConfigurationIntegrable M.orientation G.seamOrientation
            (kernelIntegrand G (fun y => List.ofFn fun r => seamFactor G (θ r) r y) κ') ∧
          configurationIntegral M.orientation G.seamOrientation
              (kernelIntegrand G (fun y => List.ofFn fun r => seamFactor G (θ r) r y) κ) =
            configurationIntegral M.orientation G.seamOrientation
              (kernelIntegrand G (fun y => List.ofFn fun r => seamFactor G (θ r) r y) κ'))
    (c : Fin 0 → M.M) (e : Fin k → G.S) :
    ∀ᵐ u ∂(volume.restrict (configurationTarget (n := n) c e)),
      ∀ (pre post : List (HomForm (PowerVector n k))) (N : ℕ) (w : Fin N → PowerVector n k),
        wedgeValue (pre ++ ⟨κ.1, κ.2.1 (configurationBoundaryPoint e u)⟩ :: post) w =
            wedgeValue (pre ++ ⟨κ'.1, κ'.2.1 (configurationBoundaryPoint e u)⟩ :: post) w ∧
          wedgeValue (pre ++ ⟨κ.1, κ.2.2 (configurationBoundaryPoint e u)⟩ :: post) w =
            wedgeValue (pre ++ ⟨κ'.1, κ'.2.2 (configurationBoundaryPoint e u)⟩ :: post) w := by
  have : SecondCountableTopology G.S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) G.S
  let B := TopologicalSpace.countableBasis G.S
  have hB := TopologicalSpace.isBasis_countableBasis G.S
  have : Countable B := (TopologicalSpace.countable_countableBasis G.S).to_subtype
  choose χ hχ hχs _ using fun U : B =>
    (hB.isOpen U.2).exists_contMDiff_support_eq (I := 𝓡 n) (n := ⊤)
  have key : ∀ U : {U : Fin k → B // ∀ r r', r ≠ r' → Disjoint (U r : Set G.S) (U r')},
      ∀ᵐ u ∂(volume.restrict (configurationTarget (n := n) c e)),
        let s := fun y : Fin k → G.S => ∏ r, χ (U.1 r) (y r)
        ∀ (pre post : List (HomForm (PowerVector n k))) (N : ℕ) (w : Fin N → PowerVector n k),
          wedgeValue (pre ++ ⟨κ.1, s (configurationBoundaryPoint e u) •
              κ.2.1 (configurationBoundaryPoint e u)⟩ :: post) w =
            wedgeValue (pre ++ ⟨κ'.1, s (configurationBoundaryPoint e u) •
              κ'.2.1 (configurationBoundaryPoint e u)⟩ :: post) w ∧
          wedgeValue (pre ++ ⟨κ.1, s (configurationBoundaryPoint e u) •
              κ.2.2 (configurationBoundaryPoint e u)⟩ :: post) w =
            wedgeValue (pre ++ ⟨κ'.1, s (configurationBoundaryPoint e u) •
              κ'.2.2 (configurationBoundaryPoint e u)⟩ :: post) w := by
    intro U
    let s := fun y : Fin k → G.S => ∏ r, χ (U.1 r) (y r)
    refine ae_wedgeValue_eq_of_integral_eq hq (isBlockHomogeneous_scaledKernel s hκ)
      (isBlockHomogeneous_scaledKernel s hκ') (fun θ hθ => ?_) c e
    have hs : ∀ κ₀ : SeamKernel G k,
        kernelIntegrand G (fun y => List.ofFn fun r => seamFactor G (θ r) r y) (scaledKernel s κ₀) =
          kernelIntegrand G (fun y => List.ofFn fun r =>
            seamFactor G (fun x => χ (U.1 r) x • θ r x) r y) κ₀ := fun κ₀ => by
      funext x y w
      have h1 : ∀ {d : ℕ} (a : PowerVector n k [⋀^Fin d]→L[ℝ] ℝ),
          wedgeValue ((List.ofFn fun r => seamFactor G (θ r) r y) ++ [⟨d, s y • a⟩])
              (fun b => (w b).2) =
            wedgeValue ((List.ofFn fun r => seamFactor G (fun x => χ (U.1 r) x • θ r x) r y) ++
              [⟨d, a⟩]) fun b => (w b).2 := fun a => by
        have h2 := wedgeValue_map_smul (List.finRange k) (d := q) (fun r => χ (U.1 r) (y r))
          (fun r => (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q r)]→L[ℝ] ℝ from
            θ r (y r)).compContinuousLinearMap (ContinuousLinearMap.proj r)) [⟨_, a⟩]
          fun b => (w b).2
        simp only [← List.ofFn_eq_map, List.prod_ofFn] at h2
        exact (wedgeValue_smul _ [] (s y) a _).trans h2.symm
      exact congrArg₂ (fun a b : ℝ => (a : ℂ) + Complex.I * b) (h1 _) (h1 _)
    simp only [hs]
    refine h _ (fun r => (hθ r).fun_smul (hχs (U.1 r))) fun r r' hr x => ?_
    by_cases hx : x ∈ (U.1 r : Set G.S)
    · refine Or.inr ?_
      have : x ∉ (U.1 r' : Set G.S) := Set.disjoint_left.1 (U.2 r r' hr) hx
      rw [← hχ, notMem_support] at this
      rw [this, zero_smul]
    · rw [← hχ, notMem_support] at hx
      exact Or.inl (by rw [hx, zero_smul])
  filter_upwards [ae_all_iff.2 key, ae_restrict_mem measurableSet_target] with u hu hut
  have hinj : Injective (configurationBoundaryPoint e u) := hut.2.2.2
  obtain ⟨O, hO, hOd⟩ := (Set.finite_range (configurationBoundaryPoint e u)).t2_separation
  choose U hU hmem hsub using fun r => hB.mem_nhds_iff.1
    ((hO (configurationBoundaryPoint e u r)).2.mem_nhds (hO _).1)
  intro pre post N w
  have hd : ∀ r r', r ≠ r' → Disjoint (U r) (U r') := fun r r' hr =>
    (hOd (Set.mem_range_self r) (Set.mem_range_self r') (hinj.ne hr)).mono (hsub r) (hsub r')
  have h1 := hu ⟨fun r => ⟨U r, hU r⟩, hd⟩ pre post N w
  have h0 : ∏ r, χ ⟨U r, hU r⟩ (configurationBoundaryPoint e u r) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun r _ => (Set.ext_iff.1 (hχ ⟨U r, hU r⟩) _).2 (hmem r)
  simp only [wedgeValue_smul] at h1
  exact ⟨mul_left_cancel₀ h0 h1.1, mul_left_cancel₀ h0 h1.2⟩

variable {ι ρ ρ₁ ρ₂ : Type} {deg : ρ → ℕ} {deg₁ : ρ₁ → ℕ} {deg₂ : ρ₂ → ℕ}

variable (G) in
/-- On one-letter fields on the seam, `𝔸` if `inA` is true and `𝔹` otherwise, the part without
vertices of the functional `Ψ` is the functional `F` of their pull-backs to the seam. -/
def IsSeamFunctional {P : PolarisedManifold n} (j : G.S → P.N) (inA : Bool) {A : Set G.S}
    (F : List (boundarySpace n G.S ι A).Point → LaurentSeries ℂ)
    (Ψ : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing) : Prop :=
  ∀ (k : ℕ) (i : Fin k → ι) (q : Fin k → Fin (n + 1))
    (β : ∀ r, sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) (q r))
    (θ : ∀ r, sideForms n G.S (bif inA then A else Aᶜ) (q r)),
    (∀ r, (θ r).1 = Manifold.pullback (𝓡 n) (𝓡 n) j (β r).1 ∧ ∀ z ∉ Set.range j, (β r).1 z = 0) →
      ∀ e, (PowerSeries.coeff 0 (Ψ (List.ofFn fun r =>
        ⟨Sum.inr (inA, ⟨[i r], List.cons_ne_nil _ _⟩, q r), β r⟩))).coeff e =
          (F (List.ofFn fun r =>
            ⟨Sum.inr (inA, ⟨[i r], List.cons_ne_nil _ _⟩, q r), θ r⟩)).coeff e

/-- **The kernel of the dependence on the seam** is almost everywhere the principal kernel of the
functional of the fields on the seam, up to the sign of its place. -/
theorem IsSeamFunctional.ae_eq {P : PolarisedManifold n} {j : G.S → P.N} {inA : Bool}
    (hj : ∀ {q : ℕ} {θ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin q]→L[ℝ] ℝ},
      Manifold.IsSmoothForm (𝓡 n) θ →
        ∃ β : formsOn P (Set.range j) q, Manifold.pullback (𝓡 n) (𝓡 n) j β.1 = θ)
    (hP : Set.range j ⊆ bif inA then P.aPart else P.aPartᶜ) {A : Set G.S}
    (hA : ∀ s, s ∈ bif inA then A else Aᶜ)
    {F : List (boundarySpace n G.S ι A).Point → LaurentSeries ℂ}
    {Ψ : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (h : IsSeamFunctional G j inA F Ψ)
    {κ : ∀ k, (Fin k → ι) → (Fin k → Fin (n + 1)) → ℕ → ℤ → SeamForm G k}
    (hκ : IsSeamKernel G j inA Ψ [] κ) {i : Fin k → ι} {q : Fin k → Fin (n + 1)} {e : ℤ}
    {μ : ComplexKernel n G.S k}
    (hμ : IsPrincipalKernel A G.seamOrientation F (fun _ => inA) i q e μ)
    (c : Fin 0 → M.M) (e' : Fin k → G.S) :
    ∀ᵐ u ∂(volume.restrict (configurationTarget (n := n) c e')),
      ∀ (pre post : List (HomForm (PowerVector n k))) (N : ℕ) (w : Fin N → PowerVector n k),
        let s := (-1) ^ k * leftSign n fun r => n - (q r : ℕ)
        wedgeValue (pre ++ ⟨(κ k i q 0 e).1,
            (κ k i q 0 e).parts.2.1 (configurationBoundaryPoint e' u)⟩ :: post) w =
          s * wedgeValue (pre ++ ⟨μ.1, μ.2.1 (configurationBoundaryPoint e' u)⟩ :: post) w ∧
        wedgeValue (pre ++ ⟨(κ k i q 0 e).1,
            (κ k i q 0 e).parts.2.2 (configurationBoundaryPoint e' u)⟩ :: post) w =
          s * wedgeValue (pre ++ ⟨μ.1, μ.2.2 (configurationBoundaryPoint e' u)⟩ :: post) w := by
  let s := (-1) ^ k * leftSign n fun r => n - (q r : ℕ)
  have hqn : ∀ r, (q r : ℕ) + (n - (q r : ℕ)) = n := fun r =>
    Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (q r).isLt)
  refine (ae_wedgeValue_eq_of_disjoint hqn (isBlockHomogeneous_parts (hκ k i q 0 e).1)
    (isBlockHomogeneous_scaledKernel (fun _ => s) (κ := μ) hμ.2.1) (fun θ hθ hθd => ?_)
    c e').mono fun u hu pre post N w => ?_
  swap
  · have := hu pre post N w
    simp only [scaledKernel, wedgeValue_smul] at this
    exact this
  choose β hβ using fun r => hj (hθ r)
  have h1 := (hκ k i q 0 e).2 (fun r => ⟨(β r).1, (β r).2.1, fun y hy => (β r).2.2 y
    fun h => hy (hP h)⟩) fun r z hz => (β r).2.2 z hz
  simp only [seamIntegrand_value, hβ, isConfigurationIntegrable_neg,
    configurationIntegral_neg, List.append_nil] at h1
  have h2 := hμ.2.2.2 fun r => ⟨θ r, hθ r, fun y hy => absurd (hA y) hy⟩
  let fs : (Fin k → G.S) → List (HomForm (PowerVector n k)) := fun y =>
    List.ofFn fun r => seamFactor G (θ r) r y
  let K : (Fin k → G.S) → (Fin (0 * (n + 1) + k * n) → PowerVector n k) → ℂ := fun y v =>
    wedgeValue (⟨μ.1, μ.2.1 y⟩ :: fs y) v + Complex.I * wedgeValue (⟨μ.1, μ.2.2 y⟩ :: fs y) v
  have hside : ∀ (y : Fin k → G.S) (a : PowerVector n k [⋀^Fin μ.1]→L[ℝ] ℝ),
      (∀ (c : Fin k → ℝ) w, a (fun b r => c r • w b r) = (∏ r, c r ^ (n - (q r : ℕ))) * a w) →
        ∀ v : Fin (0 * (n + 1) + k * n) → PowerVector n k,
          wedgeValue (fs y ++ [⟨μ.1, s • a⟩]) v = (-1) ^ k * wedgeValue (⟨μ.1, a⟩ :: fs y) v := by
    intro y a ha v
    rw [wedgeValue_smul, wedgeValue_kernel_left, degreeSum_fields]
    by_cases hD : μ.1 = ∑ r, (n - (q r : ℕ))
    · have h3 : s * (-1) ^ (μ.1 * ∑ r, (seamFactor G (θ r) r y).1) = (-1) ^ k := by
        have h4 : leftSign n (fun r => n - (q r : ℕ)) =
            (-1) ^ (μ.1 * ∑ r, (seamFactor G (θ r) r y).1) := by
          rw [leftSign, ← hD]
          exact congrArg (fun m => (-1) ^ (μ.1 * m)) (Finset.sum_congr rfl fun r _ =>
            Nat.sub_sub_self (Nat.lt_succ_iff.1 (q r).isLt))
        rw [← h4, mul_assoc, leftSign_mul_self, mul_one]
      rw [← mul_assoc, h3]
    · rw [PrincipalKernel.eq_zero_of_scaling ha hD, wedgeValue_eq_zero_of_mem (q := μ.1) (by simp)]
      simp
  have hkey : kernelIntegrand G fs (scaledKernel (fun _ => s) μ) =
      fun _ y w => (-1) ^ k * K y fun a => (w a).2 := by
    funext x y w
    refine (congrArg₂ (fun a b : ℝ => (a : ℂ) + Complex.I * b)
      (hside y _ (fun c w => (hμ.2.1 y c w).1) _)
      (hside y _ (fun c w => (hμ.2.1 y c w).2) _)).trans ?_
    push_cast
    ring
  refine ⟨h1.1, (congrArg _ hkey).mpr ((isConfigurationIntegrable_bulk (F := K) M.orientation
    h2.1).mul_left _), Eq.trans ?_ ((congrArg _ hkey).trans ((configurationIntegral_mul_left _ _ _
      _).trans (congrArg _ (configurationIntegral_bulk M.orientation _ K)))).symm⟩
  have h3 := h k i q (fun r => ⟨(β r).1, (β r).2.1, fun y hy => (β r).2.2 y fun h => hy (hP h)⟩)
    (fun r => ⟨θ r, hθ r, fun y hy => absurd (hA y) hy⟩)
    (fun r => ⟨(hβ r).symm, (β r).2.2⟩) e
  have h4 := (h1.2.symm.trans h3).trans (h2.2 hθd)
  have h5 : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  refine Eq.trans ?_ (congrArg ((-1) ^ k * ·) h4)
  rw [← mul_assoc, h5, one_mul]
  rfl

/-- The signs of the two forms of Wick's rule. -/
theorem wickSign_eq (q : Fin k → Fin (n + 1)) :
    (((wickSign n q 0 : ℤˣ) : ℤ) : ℂ) = (-1) ^ (n * k) * pairingSign n (fun _ => false) q := by
  rw [← Int.cast_negOnePow_natCast, pairingSign, interleavingSign, ← Int.cast_mul, ← Int.cast_mul,
    ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add, wickSign]
  refine congrArg (fun m : ℤ => (((m.negOnePow : ℤˣ) : ℤ) : ℂ)) ?_
  simp only [Finset.filter_lt_eq_Ioi, pairingParity, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Bool.false_eq_true, if_false]
  push_cast
  ring_nf

/-- The sum of products of kernels in Wick's rule is a form of top degree. -/
theorem isTopForm_contractionIntegrand (κ₂ κ₁ : (Fin k → Fin (n + 1)) → SeamForm G k) (e : ℤ) :
    IsTopForm (n := n) (contractionIntegrand G κ₂ κ₁ e) := by
  have h := Supplements.isTopForm_sum (n := n) (M := M.M) (N := G.S) Finset.univ
    (F := fun q _ y w => (((wickSign n q e : ℤˣ) : ℤ) : ℂ) *
      (κ₂ q).mulValue (κ₁ fun r => (q r).rev) y fun a => (w a).2)
    fun q _ => Supplements.isTopForm_mul (fun _ _ => _) <| Supplements.isTopForm_add
      (Supplements.isTopForm_add (Supplements.isTopForm_wedgeValue_snd fun _ _ => _)
        (Supplements.isTopForm_mul (fun _ _ => Complex.I)
          (Supplements.isTopForm_wedgeValue_snd fun _ _ => _)))
      (Supplements.isTopForm_mul (fun _ _ => Complex.I) <| Supplements.isTopForm_add
        (Supplements.isTopForm_wedgeValue_snd fun _ _ => _)
        (Supplements.isTopForm_mul (fun _ _ => Complex.I)
          (Supplements.isTopForm_wedgeValue_snd fun _ _ => _)))
  simp only [← zsmul_eq_mul, ← Units.smul_def] at h
  exact h

/-- The product of two kernels is a form of top degree, in any bulk. -/
theorem isTopForm_kernelsProduct (κ κ' : ComplexKernel n G.S k) :
    IsTopForm (n := n) fun (_ : Fin 0 → M.M) y w =>
      kernelsProduct κ κ' Fin.elim0 y fun a => (0, (w a).2) :=
  Supplements.isTopForm_add
    (Supplements.isTopForm_add (Supplements.isTopForm_wedgeValue_snd fun _ _ => _)
      (Supplements.isTopForm_mul (fun _ _ => Complex.I)
        (Supplements.isTopForm_wedgeValue_snd fun _ _ => _)))
    (Supplements.isTopForm_mul (fun _ _ => Complex.I) <| Supplements.isTopForm_add
      (Supplements.isTopForm_wedgeValue_snd fun _ _ => _)
      (Supplements.isTopForm_mul (fun _ _ => Complex.I)
        (Supplements.isTopForm_wedgeValue_snd fun _ _ => _)))

variable [Fintype ι]
  {F : List (boundarySpace n G.S ι ∅).Point → LaurentSeries ℂ}
  {F' : List (boundarySpace n G.S ι ∅ᶜ).Point → LaurentSeries ℂ}
  {Ψ₂ : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing}
  {Ψ₁ : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing}

/-- **The pairing along a seam is the pairing of the states of the seam**, degree by degree. -/
theorem coeff_eq_of_isDegreePairing (h₂ : IsSeamFunctional G G.seam₁ false F Ψ₂)
    (h₁ : IsSeamFunctional G G.seam₂ true F' Ψ₁) {w : StateRing}
    (hw : IsSeamIntegral G Ψ₂ Ψ₁ [] [] w) {z : ℕ → LaurentSeries ℂ}
    (hz : IsDegreePairing ∅ G.seamOrientation F F' z) :
    ∃ m : ℕ, (∀ k, m < k → z k = 0) ∧
      ∀ e, (PowerSeries.coeff 0 w).coeff e = ∑ k ∈ Finset.range (m + 1), (z k).coeff e := by
  obtain ⟨κ₂, κ₁, hκ₂, hκ₁, -, hw⟩ := hw
  choose K K' hK _ hz using hz
  have hint : ∀ k i (e₁ e₂ : ℤ), configurationIntegral M.orientation (-G.seamOrientation)
      (contractionIntegrand G (fun q => κ₂ k i q 0 e₁) (fun q => κ₁ k i q 0 e₂) 0) =
        (-1) ^ ((n + 1) * k) * configurationIntegral (emptyOrientation n) G.seamOrientation
          fun x y w => ∑ b : Fin k → Bool, ∑ q : Fin k → Fin (n + 1),
            pairingSign n b q * kernelsProduct (K k b i q e₁) (K' k b i q e₂) x y w := by
    intro k i e₁ e₂
    let Φ : (Fin k → G.S) → (Fin (0 * (n + 1) + k * n) → PowerVector n k) → ℂ := fun y v =>
      ∑ b : Fin k → Bool, ∑ q : Fin k → Fin (n + 1), pairingSign n b q *
        kernelsProduct (K k b i q e₁) (K' k b i q e₂) Fin.elim0 y fun a => (0, v a)
    refine (configurationIntegral_neg ..).trans ?_
    rw [add_one_mul, pow_add, mul_comm ((-1 : ℂ) ^ (n * k)), mul_assoc]
    refine congrArg _ (Eq.trans ?_ ((configurationIntegral_mul_left _ _ _ _).trans (congrArg _
      (configurationIntegral_bulk M.orientation G.seamOrientation Φ))))
    refine configurationIntegral_congr_ae (isTopForm_contractionIntegrand _ _ _)
      (Supplements.isTopForm_mul (fun _ _ => (-1) ^ (n * k)) <|
        Supplements.isTopForm_sum _ fun b _ => Supplements.isTopForm_sum _ fun q _ =>
          Supplements.isTopForm_mul (fun _ _ => pairingSign n b q)
            (isTopForm_kernelsProduct (K k b i q e₁) (K' k b i q e₂))) fun c e' => ?_
    filter_upwards [eventually_all.2 fun q : Fin k → Fin (n + 1) =>
        h₂.ae_eq (inA := false) G.exists_formsOn_seam₁ G.seam₁_spec.2.2.2.2 Set.notMem_empty hκ₂
          (hK k (fun _ => false) i q e₁).1 c e',
      eventually_all.2 fun q : Fin k → Fin (n + 1) =>
        h₁.ae_eq (inA := true) G.exists_formsOn_seam₂ G.seam₂_spec.2.2.2.2 Set.notMem_empty hκ₁
          (hK k (fun _ => false) i q e₂).2 c e'] with u hu hu' w
    let y := configurationBoundaryPoint e' u
    have hb : Φ y (fun a => (w a).2) = ∑ q : Fin k → Fin (n + 1), pairingSign n (fun _ => false) q *
        kernelsProduct (K k (fun _ => false) i q e₁) (K' k (fun _ => false) i q e₂) Fin.elim0 y
          fun a => (0, (w a).2) :=
      Finset.sum_eq_single (fun _ => false) (fun b _ hb => Finset.sum_eq_zero fun q _ =>
        mul_eq_zero_of_right _ (by
          obtain ⟨a, ha⟩ := Function.ne_iff.1 hb
          have h0 := (hK k b i q e₁).1.1 y fun h => by simpa [ha] using h a
          have hz : ∀ l (v : Fin (0 * (n + 1) + k * n) → PowerVector n k),
              wedgeValue (⟨(K k b i q e₁).1, 0⟩ :: l) v = 0 := fun l =>
            wedgeValue_eq_zero_of_mem List.mem_cons_self
          simp [kernelsProduct, kernelPairing, h0.1, h0.2, hz]))
        fun h => absurd (Finset.mem_univ _) h
    refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_)
      ((Finset.mul_sum _ _ _).symm.trans (congrArg _ hb.symm))
    rw [Units.smul_def, zsmul_eq_mul, wickSign_eq, mul_assoc]
    refine congrArg _ (congrArg _ ?_)
    have hs : (-1 : ℝ) ^ k * leftSign n (fun r => n - (q r : ℕ)) *
        ((-1) ^ k * leftSign n fun r => n - ((q r).rev : ℕ)) = 1 := by
      rw [mul_mul_mul_comm, leftSign_mul_complement fun r => by
        have := (q r).isLt
        simp only [Fin.val_rev]
        omega, mul_one, ← mul_pow]
      norm_num
    have hW : ∀ {a b c : ℝ}, a = (-1) ^ k * leftSign n (fun r => n - (q r : ℕ)) * b →
        b = (-1) ^ k * leftSign n (fun r => n - ((q r).rev : ℕ)) * c → a = c := by
      rintro _ _ c rfl rfl
      rw [← mul_assoc, hs, one_mul]
    have h3 := fun post => hu q [] post _ fun a => (w a).2
    have h4 := fun pre => hu' q pre [] _ fun a => (w a).2
    refine (congrArg₂ (fun x y : ℂ => x + Complex.I * y)
      (congrArg₂ (fun x y : ℝ => (x + Complex.I * y : ℂ))
        (hW (h3 [_]).1 (h4 [_]).1) (hW (h3 [_]).1 (h4 [_]).2))
      (congrArg₂ (fun x y : ℝ => (x + Complex.I * y : ℂ))
        (hW (h3 [_]).2 (h4 [_]).1) (hW (h3 [_]).2 (h4 [_]).2))).trans ?_
    simp only [kernelsProduct, kernelPairing, List.singleton_append]
    ring
  obtain ⟨m, hm, hw⟩ := hw 0
  have h0 : ∀ k i (e₁ e₂ : ℤ), m < k ∨ m < |e₁| →
      configurationIntegral (emptyOrientation n) G.seamOrientation (fun x y w =>
        ∑ b : Fin k → Bool, ∑ q : Fin k → Fin (n + 1),
          pairingSign n b q * kernelsProduct (K k b i q e₁) (K' k b i q e₂) x y w) = 0 := by
    intro k i e₁ e₂ h
    have h1 : contractionIntegrand G (fun q => κ₂ k i q 0 e₁) (fun q => κ₁ k i q 0 e₂) 0 =
        fun _ _ _ => 0 := by
      funext x y v
      exact Finset.sum_eq_zero fun q _ => by
        rw [mulValue_eq_zero (hm k i q 0 le_rfl e₁ h), smul_zero]
    have h2 := hint k i e₁ e₂
    rw [h1] at h2
    refine (mul_eq_zero.1 (h2.symm.trans ?_)).resolve_left (pow_ne_zero _ (by norm_num))
    simpa using configurationIntegral_mul_left M.orientation (-G.seamOrientation) 0 fun _ _ _ => 0
  refine ⟨m, fun k hk => HahnSeries.ext (funext fun e => ?_), fun e => ?_⟩
  · rw [hz]
    simp only [h0 k _ _ _ (Or.inl hk)]
    simp
  · rw [hw]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hz, mul_pow, ← pow_mul, mul_div_right_comm, mul_assoc]
    refine congrArg (_ * ·) (Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (Finset.mul_sum _ _ _).symm)
    rw [zero_add, Finset.range_one, Finset.sum_singleton]
    refine (Finset.sum_congr rfl fun e₁ _ => hint k i e₁ (e - e₁ - k)).trans
      ((Finset.mul_sum _ _ _).symm.trans (congrArg _ (finsum_eq_sum_of_support_subset _
        fun e₁ he => ?_).symm))
    by_contra hne
    rw [Finset.coe_Icc, Set.mem_Icc, ← abs_le] at hne
    exact he (h0 k i e₁ _ (Or.inr (not_le.1 hne)))

/-- **The pairing along a seam is the pairing of the states of the seam.** -/
theorem coeff_eq_of_isGaussianPairing (h₂ : IsSeamFunctional G G.seam₁ false F Ψ₂)
    (h₁ : IsSeamFunctional G G.seam₂ true F' Ψ₁) {w : StateRing}
    (hw : IsSeamIntegral G Ψ₂ Ψ₁ [] [] w) {z : ℕ → LaurentSeries ℂ}
    (hz : IsGaussianPairing G.seamOrientation F F' z) :
    ∃ m : ℕ, (∀ k, m < k → z k = 0) ∧
      ∀ e, (PowerSeries.coeff 0 w).coeff e = ∑ k ∈ Finset.range (m + 1), (z k).coeff e :=
  coeff_eq_of_isDegreePairing h₂ h₁ hw (hz.isDegreePairing isClopen_empty)

end FieldTheoryResults.BVBFV
