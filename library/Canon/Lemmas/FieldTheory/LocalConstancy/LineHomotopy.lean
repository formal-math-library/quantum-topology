/-
A homotopy on the fields of an elliptic complex on the line.
-/
import Canon.Lemmas.Analysis.LineSolutionKernel
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.DegreePart
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.SlotAlgebra
import Canon.Lemmas.FieldTheory.LocalConstancy.LineComplex

/-!
# A homotopy on the fields of an elliptic complex on the line

An operator of degree `-1` has with the differential of an elliptic complex on the line a
commutator with leading coefficient one.  The solution operator of this commutator from a base
point gives a homotopy from the identity to a map that sees the fields near the base point only.

## Main definitions

* `BVTheory.lineOperator`: operators with leading coefficient one.

## Main results

* `BVTheory.IsEllipticComplex.exists_lineHomotopy`: the homotopy.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Filter Metric

noncomputable section

namespace BVTheory

variable {E : FieldBundle 1 (EuclideanSpace ℝ (Fin 1))} {Q A : FieldOp E} {m : ℕ}
  {c : ℕ → ℝ → (Fin E.size → ℝ) →L[ℝ] Fin E.size → ℝ}

/-- The differential operator of order `m` on the line with leading coefficient one and the lower
coefficients `c k`. -/
def lineOperator {N : ℕ} (m : ℕ) (c : ℕ → ℝ → (Fin N → ℝ) →L[ℝ] Fin N → ℝ)
    (u : EuclideanSpace ℝ (Fin 1) → Fin N → ℝ) (x : EuclideanSpace ℝ (Fin 1)) : Fin N → ℝ :=
  iteratedDeriv m (fun t => u (EuclideanSpace.single 0 t)) (x 0) +
    ∑ k ∈ Finset.range m, c k (x 0) (iteratedDeriv k (fun t => u (EuclideanSpace.single 0 t)) (x 0))

/-- A point of the line is its coordinate. -/
theorem single_zero_apply (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace.single 0 (x 0) = x := by
  ext i
  rw [Subsingleton.elim i 0]
  simp

/-- The points between `p` and `x`. -/
theorem single_mem_segment {p x : EuclideanSpace ℝ (Fin 1)} {s : ℝ} (hs : s ∈ uIcc (p 0) (x 0)) :
    (EuclideanSpace.single 0 s : EuclideanSpace ℝ (Fin 1)) ∈ segment ℝ p x := by
  rw [← segment_eq_uIcc] at hs
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hs
  refine ⟨a, b, ha, hb, hab, ?_⟩
  ext i
  rw [Subsingleton.elim i 0]
  simp

/-- The derivatives on the line are those along the coordinate. -/
theorem lineDeriv_eq_iteratedDeriv (k : ℕ) {u : EuclideanSpace ℝ (Fin 1) → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) (x : EuclideanSpace ℝ (Fin 1)) :
    lineDeriv E k u x = iteratedDeriv k (fun t => u (EuclideanSpace.single 0 t)) (x 0) := by
  induction k generalizing x with
  | zero => rw [iteratedDeriv_zero, single_zero_apply]; rfl
  | succ k ih =>
    have hι : HasDerivAt (fun t : ℝ => (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin 1)))
        (EuclideanSpace.single 0 1) (x 0) := by
      have h := (hasDerivAt_id (x 0)).smul_const
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))
      rw [one_smul] at h
      exact h.congr_of_eventuallyEq (.of_forall fun t => by
        ext i
        simp [Subsingleton.elim i 0])
    have e : iteratedDeriv k (fun t => u (EuclideanSpace.single 0 t)) =
        fun t => lineDeriv E k u (EuclideanSpace.single 0 t) := funext fun t => by
      rw [ih, PiLp.single_apply, if_pos rfl]
    have hd : HasFDerivAt (lineDeriv E k u) (fderiv ℝ (lineDeriv E k u) x)
        (EuclideanSpace.single 0 (x 0)) := by
      rw [single_zero_apply]
      exact ((contMDiff_iff_contDiff.1 (contMDiff_lineDeriv k hu)).differentiable
        (by simp) x).hasFDerivAt
    rw [lineDeriv_succ, iteratedDeriv_succ, e]
    exact (hd.comp_hasDerivAt _ hι).deriv.symm

/-- **The solution operator on the fields** from a base point `p`. -/
theorem exists_fieldSolution (hc : ∀ k < m, ContDiff ℝ ∞ (c k))
    (hL : ∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
      Q (A u) + A (Q u) = E.projectField (lineOperator m c u))
    (hQ : IsFieldOperator 1 Q) (hA : IsFieldOperator (-1) A) (p : EuclideanSpace ℝ (Fin 1)) :
    ∃ S : FieldOp E,
      (∀ u v, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
        ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ v → S (u + v) = S u + S v) ∧
      (∀ (a : ℝ) u, S (a • u) = a • S u) ∧
      (∀ (k : ℕ) (Φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1) → Fin E.size → ℝ),
        ContMDiff ((𝓡 k).prod (𝓡 1)) 𝓘(ℝ, Fin E.size → ℝ) ∞
            (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1) => Φ q.1 q.2) →
          ContMDiff ((𝓡 k).prod (𝓡 1)) 𝓘(ℝ, Fin E.size → ℝ) ∞
            fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1) => S (Φ q.1) q.2) ∧
      (∀ u, S (E.projectField u) = S u) ∧ (∀ u, E.projectField (S u) = S u) ∧
      (∀ u x, (∀ y ∈ segment ℝ p x, u y = 0) → S u x = 0) ∧
      ∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
        Q (A (S u)) + A (Q (S u)) = E.projectField u := by
  obtain ⟨G, hadd, hsmul, hfam, hsol, hsupp⟩ := LinearEquationLine.exists_solutionOperator hc (p 0)
  let ι : ℝ → EuclideanSpace ℝ (Fin 1) := fun t => EuclideanSpace.single 0 t
  have hι : ContDiff ℝ ∞ ι := contDiff_euclidean.2 fun i => by
    simp only [ι, Subsingleton.elim i 0, PiLp.single_apply, if_true]
    exact contDiff_id
  let w : (EuclideanSpace ℝ (Fin 1) → Fin E.size → ℝ) → EuclideanSpace ℝ (Fin 1) → Fin E.size → ℝ :=
    fun u x => G (fun t => E.projectField u (ι t)) (x 0)
  have hcont : ∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
      Continuous fun t => E.projectField u (ι t) := fun u hu =>
    (contMDiff_projectField hu).continuous.comp hι.continuous
  have hPw : ∀ {k : ℕ} {Φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1) → Fin E.size → ℝ},
      ContMDiff ((𝓡 k).prod (𝓡 1)) 𝓘(ℝ, Fin E.size → ℝ) ∞
          (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1) => Φ q.1 q.2) →
        ContMDiff ((𝓡 k).prod (𝓡 1)) 𝓘(ℝ, Fin E.size → ℝ) ∞
          fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1) =>
            E.projectField (Φ q.1) q.2 := fun {k Φ} hΦ => contMDiff_pi_space.2 fun a => by
    simp only [FieldBundle.projectField, Matrix.mulVec, dotProduct]
    exact contMDiff_finsetSum fun b _ => ((E.contMDiff_proj a b).comp contMDiff_snd).mul
      (contMDiff_pi_space.1 hΦ b)
  have hfamw : ∀ {k : ℕ} {Φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1) →
      Fin E.size → ℝ}, ContMDiff ((𝓡 k).prod (𝓡 1)) 𝓘(ℝ, Fin E.size → ℝ) ∞
          (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1) => Φ q.1 q.2) →
        ContMDiff ((𝓡 k).prod (𝓡 1)) 𝓘(ℝ, Fin E.size → ℝ) ∞
          fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1) => w (Φ q.1) q.2 :=
    fun {k Φ} hΦ => by
      have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin k) × ℝ =>
          E.projectField (Φ q.1) (ι q.2) := contMDiff_iff_contDiff.1 ((hPw hΦ).comp
        (contDiff_fst.contMDiff.prodMk (hι.comp contDiff_snd).contMDiff))
      have h2 := hfam _ (fun p t => E.projectField (Φ p) (ι t)) h1
      exact h2.contMDiff.comp (contMDiff_fst.prodMk_space
        ((contDiff_piLp_apply 2 (i := (0 : Fin 1))).contMDiff.comp contMDiff_snd))
  refine ⟨fun u => E.projectField (w u), fun u v hu hv => ?_, fun a u => ?_,
    fun k Φ hΦ => hPw (Φ := fun t => w (Φ t)) (hfamw hΦ), fun u => ?_, fun u => projectField_idem _,
    fun u x h0 => ?_, fun u hu => ?_⟩
  · have h1 : w (u + v) = w u + w v := by
      funext x
      have h2 := congrFun (hadd _ _ (hcont u hu) (hcont v hv)) (x 0)
      refine Eq.trans (congrFun (congrArg G (funext fun t => ?_)) (x 0)) h2
      simp [FieldBundle.projectField, Matrix.mulVec_add]
    simp only [h1]
    funext x
    simp [FieldBundle.projectField, Matrix.mulVec_add]
  · have h1 : w (a • u) = a • w u := by
      funext x
      have h2 := congrFun (hsmul a fun t => E.projectField u (ι t)) (x 0)
      refine Eq.trans (congrFun (congrArg G (funext fun t => ?_)) (x 0)) h2
      simp [FieldBundle.projectField, Matrix.mulVec_smul]
    simp only [h1]
    funext x
    simp [FieldBundle.projectField, Matrix.mulVec_smul]
  · simp only [w, projectField_idem]
  · have h1 : w u x = 0 := hsupp _ _ fun s hs => by
      simp [FieldBundle.projectField, h0 _ (single_mem_segment hs), ι]
    simp [FieldBundle.projectField, h1]
  · have hw : ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ (w u) :=
      (hfamw (k := 0) (Φ := fun _ => u) (hu.comp contMDiff_snd)).comp
        ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contMDiff_id)
    have h1 : lineOperator m c (w u) = E.projectField u := by
      funext x
      have h2 := hsol _ (hcont u hu) (x 0)
      simpa [lineOperator, w, ι, single_zero_apply] using h2
    rw [hA.apply_projectField _ hw, hQ.apply_projectField _ hw, hL _ hw, h1, projectField_idem]

/-- A map whose values depend on the argument between `p` and the point vanishes near each point
for which the argument does so near all points between. -/
theorem eventuallyEq_zero_of_segment {n N : ℕ} {p x : EuclideanSpace ℝ (Fin n)}
    {S : (EuclideanSpace ℝ (Fin n) → Fin N → ℝ) → EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    (hS : ∀ u x, (∀ y ∈ segment ℝ p x, u y = 0) → S u x = 0)
    {u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (h : ∀ y ∈ segment ℝ p x, u =ᶠ[𝓝 y] 0) :
    S u =ᶠ[𝓝 x] 0 := by
  have hc : Continuous fun q : EuclideanSpace ℝ (Fin n) × ℝ => p + q.2 • (q.1 - p) := by fun_prop
  have h1 := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := x) (K := Icc (0 : ℝ) 1)
    (P := fun x s => u (p + s • (x - p)) = 0) fun s hs => hc.continuousAt.eventually
      (h _ (segment_eq_image' ℝ p x ▸ mem_image_of_mem _ hs))
  filter_upwards [h1] with z hz
  refine hS u z fun y hy => ?_
  rw [segment_eq_image'] at hy
  obtain ⟨s, hs, rfl⟩ := hy
  exact hz s hs

/-- The homotopy for a commutator with leading coefficient one. -/
theorem exists_lineHomotopy_of_lineOperator (hQ : IsFieldOperator 1 Q)
    (hQ2 : ∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → Q (Q u) = 0)
    (hA : IsFieldOperator (-1) A) (hc : ∀ k < m, ContDiff ℝ ∞ (c k))
    (hL : ∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
      Q (A u) + A (Q u) = E.projectField (lineOperator m c u))
    (hL' : ∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → E.projectField u = u →
      E.projectField (lineOperator m c u) = lineOperator m c u)
    (p : EuclideanSpace ℝ (Fin 1)) (R : ℝ) :
    ∃ H : FieldOp E, IsProperFieldMap H ∧ IsHomogeneousFieldMap (-1) H ∧
      (∀ q r, p ∈ ball q r → KeepsCompactsIn H (ball q r)) ∧
      ∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → u =ᶠ[𝓝 p] 0 →
        ∀ x ∈ ball p R, homotopyRemainder Q H u x = 0 := by
  obtain ⟨S, hadd, hsmul, hfam, hproj, hproj', hsupp, hsol⟩ := exists_fieldSolution hc hL hQ hA p
  have hQp := hQ.isProperFieldMap
  have hAp := hA.isProperFieldMap
  let χ : ContDiffBump p := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have hSs : ∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
      ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ (S u) := fun u hu =>
    (hfam 0 (fun _ => u) (hu.comp contMDiff_snd)).comp
      ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contMDiff_id)
  have hlocal : ∀ {d : ℤ} {B : FieldOp E}, IsFieldOperator d B → ∀ u,
      ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ x, u =ᶠ[𝓝 x] 0 → B u =ᶠ[𝓝 x] 0 :=
    fun hB u hu x h => by
      obtain ⟨r, hr⟩ := hB.isDiffOp
      filter_upwards [h.eventuallyEq_nhds] with y hy
      rw [hr.apply_congr_nhds hu (v := 0) contMDiff_const hy, hr.map_zero]
  let hull : Set (EuclideanSpace ℝ (Fin 1)) → Set (EuclideanSpace ℝ (Fin 1)) := fun C =>
    (fun q : ℝ × EuclideanSpace ℝ (Fin 1) => p + q.1 • (q.2 - p)) '' (Icc 0 1 ×ˢ C)
  have hhull : ∀ C, IsCompact C → IsCompact (hull C) := fun C hC =>
    (isCompact_Icc.prod hC).image (by fun_prop)
  have hseg : ∀ {C : Set (EuclideanSpace ℝ (Fin 1))} {x}, x ∈ C → segment ℝ p x ⊆ hull C :=
    fun {C x} hx => by
      rw [segment_eq_image']
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨(s, x), ⟨hs, hx⟩, rfl⟩
  let H₀ : FieldOp E := fun u => (χ : EuclideanSpace ℝ (Fin 1) → ℝ) • A (S u)
  have hin : ∀ C u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → (∀ y ∈ hull C, u =ᶠ[𝓝 y] 0) →
      ∀ x ∈ C, H₀ u x = 0 := fun C u hu h0 x hx => by
    have h1 := (hlocal hA _ (hSs u hu) x (eventuallyEq_zero_of_segment hsupp fun y hy =>
      h0 y (hseg hx hy))).eq_of_nhds
    simp [H₀, h1]
  have hH₀ : IsProperFieldMap H₀ := by
    refine ⟨fun u v hu hv => ?_, fun a u hu => ?_, fun k Φ hΦ => ?_, fun u hu => ?_, fun u hu => ?_,
      fun C hC => ⟨hull C, hhull C hC, hin C⟩,
      fun C hC => ⟨tsupport χ, χ.hasCompactSupport, fun u _ _ x hx => ?_⟩⟩
    · simp only [H₀, hadd u v hu hv, hAp.map_add _ _ (hSs u hu) (hSs v hv), smul_add]
    · simp only [H₀, hsmul a u, hAp.map_smul a _ (hSs u hu), smul_comm a]
    · exact (χ.contDiff.contMDiff.comp contMDiff_snd).smul (hAp.contMDiff_family k
        (fun t => S (Φ t)) (hfam k Φ hΦ))
    · simp only [H₀, hproj]
    · funext x
      simp [H₀, FieldBundle.projectField, Matrix.mulVec_smul,
        show E.proj x *ᵥ A (S u) x = A (S u) x from congrFun (hA.projectField_apply _ (hSs u hu)) x]
    · simp [H₀, image_eq_zero_of_notMem_tsupport hx]
  have key : ∀ v, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ v → v =ᶠ[𝓝 p] 0 →
      ∀ x ∈ ball p R, homotopyRemainder Q H₀ v x = 0 := fun v hv h0 x hx => by
    have hQv := hQp.contMDiff_apply hv
    have hSp : ∀ u, u =ᶠ[𝓝 p] 0 → S u =ᶠ[𝓝 p] 0 := fun u hu =>
      eventuallyEq_zero_of_segment hsupp fun y hy => by
        rw [segment_same, mem_singleton_iff] at hy
        rwa [hy]
    have hSv := hSs v hv
    have hSQv := hSs _ hQv
    have hQSv := hQp.contMDiff_apply hSv
    have e1 := hsol v hv
    have hK : Q (S v) - S (Q v) = 0 := by
      have e2 := hsol _ hQv
      rw [hQ.projectField_apply _ hv] at e2
      have e3 : Q (A (Q (S v))) = Q v := by
        have h := congrArg Q e1
        rwa [hQp.map_add _ _ (hQp.contMDiff_apply (hAp.contMDiff_apply hSv))
          (hAp.contMDiff_apply hQSv), hQ2 _ (hAp.contMDiff_apply hSv), zero_add,
          hQ.apply_projectField _ hv] at h
      have hKs : ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ (Q (S v) - S (Q v)) := hQSv.sub hSQv
      have hKP : E.projectField (Q (S v) - S (Q v)) = Q (S v) - S (Q v) := by
        have h1 := hQ.projectField_apply _ hSv
        have h2 := hproj' (Q v)
        funext x
        simp only [FieldBundle.projectField, Pi.sub_apply, Matrix.mulVec_sub]
        exact congrArg₂ _ (congrFun h1 x) (congrFun h2 x)
      have hD : lineOperator m c (Q (S v) - S (Q v)) = 0 := by
        rw [← hL' _ hKs hKP, ← hL _ hKs, hAp.map_sub hQSv hSQv, hQp.map_sub hQSv hSQv,
          hQp.map_sub (hAp.contMDiff_apply hQSv) (hAp.contMDiff_apply hSQv), hQ2 _ hSv,
          hAp.map_sub (u := 0) contMDiff_const (hQp.contMDiff_apply hSQv), hAp.map_zero, zero_sub,
          e3, ← sub_eq_add_neg, sub_sub, e2, sub_self]
      have hι : ContDiff ℝ ∞ fun t : ℝ => (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin 1)) :=
        contDiff_euclidean.2 fun i => by
          simp only [Subsingleton.elim i 0, PiLp.single_apply, if_true]
          exact contDiff_id
      have hnear : Q (S v) - S (Q v) =ᶠ[𝓝 p] 0 := by
        filter_upwards [hlocal hQ _ hSv p (hSp v h0), hSp _ (hlocal hQ _ hv p h0)] with y h1 h2
        simp [h1, h2]
      have htend := hι.continuous.tendsto (p 0)
      rw [single_zero_apply] at htend
      have hz := LinearEquationLine.eq_zero_of_eventuallyEq hc
        (u := fun t => (Q (S v) - S (Q v)) (EuclideanSpace.single 0 t)) (t₀ := p 0)
        ((contMDiff_iff_contDiff.1 hKs).comp hι) (fun t => by
          simpa [lineOperator] using congrFun hD (EuclideanSpace.single 0 t))
        (htend.eventually hnear)
      funext y
      have h := congrFun hz (y 0)
      simp only [single_zero_apply] at h
      exact h
    obtain ⟨r, hr⟩ := hQ.isDiffOp
    have hχ : (χ : EuclideanSpace ℝ (Fin 1) → ℝ) =ᶠ[𝓝 x] 1 :=
      χ.eventuallyEq_one_of_mem_ball (ball_subset_ball (by
        show R ≤ |R| + 1
        linarith [le_abs_self R]) hx)
    have h1 : Q (H₀ v) x = Q (A (S v)) x := hr.apply_congr_nhds (hH₀.contMDiff_apply hv)
      (hAp.contMDiff_apply hSv) (by filter_upwards [hχ] with y hy; simp [H₀, hy])
    have h2 : H₀ (Q v) x = A (S (Q v)) x := by simp [H₀, hχ.eq_of_nhds]
    rw [homotopyRemainder, Pi.sub_apply, Pi.sub_apply, h1, h2, ← e1, ← sub_eq_zero.1 hK]
    simp
  refine ⟨degreePartMap (-1) H₀, hH₀.degreePartMap _, isHomogeneousFieldMap_degreePartMap hH₀ _,
    fun q r hp C hCsub hC => ⟨hull C, ?_, hhull C hC, fun u hu h0 x hx => funext fun a => ?_⟩,
    fun u hu h0 x hx => funext fun a => ?_⟩
  · rintro _ ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
    exact (convex_ball q r).add_smul_sub_mem hp (hCsub hx) hs
  · exact congrFun (hin C _ (contMDiff_componentsOfDegree _ hu)
      (fun y hy => componentsOfDegree_eventuallyEq (h0 y hy)) x hx) a
  · rw [homotopyRemainder_degreePartMap hQ.isHomogeneousFieldMap hQp hH₀ hu]
    exact congrFun (key _ (contMDiff_componentsOfDegree _ hu)
      (componentsOfDegree_eventuallyEq h0) x hx) a

/-- **The homotopy of an elliptic complex on the line**: up to a homotopy that keeps compact sets
in the balls around `p`, the fields over a ball are seen near `p` only. -/
theorem IsEllipticComplex.exists_lineHomotopy (hQ : IsEllipticComplex Q)
    (p : EuclideanSpace ℝ (Fin 1)) (R : ℝ) :
    ∃ H : FieldOp E, IsProperFieldMap H ∧ IsHomogeneousFieldMap (-1) H ∧
      (∀ q r, p ∈ ball q r → KeepsCompactsIn H (ball q r)) ∧
      ∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → u =ᶠ[𝓝 p] 0 →
        ∀ x ∈ ball p R, homotopyRemainder Q H u x = 0 := by
  obtain ⟨m, A, c, hA, hc, h⟩ := hQ.exists_lineLaplacian
  have hQf := hQ.isFieldOperator
  have e : ∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ x, Q (A u) x + A (Q u) x +
      (1 - E.proj x) *ᵥ lineDeriv E m (fun y => (1 - E.proj y) *ᵥ u y) x = lineOperator m c u x :=
    fun u hu x => by
      rw [h u hu x, lineOperator, lineDeriv_eq_iteratedDeriv m hu x]
      simp only [lineDeriv_eq_iteratedDeriv _ hu x]
  have hP : ∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ x,
      E.proj x *ᵥ Q (A u) x = Q (A u) x ∧ E.proj x *ᵥ A (Q u) x = A (Q u) x := fun u hu x =>
    ⟨congrFun (hQf.projectField_apply _ (hA.isProperFieldMap.contMDiff_apply hu)) x,
      congrFun (hA.projectField_apply _ (hQf.isProperFieldMap.contMDiff_apply hu)) x⟩
  refine exists_lineHomotopy_of_lineOperator hQf hQ.apply_apply hA hc
    (fun u hu => funext fun x => ?_) (fun u hu hPu => funext fun x => ?_) p R
  · obtain ⟨h1, h2⟩ := hP u hu x
    rw [FieldBundle.projectField, ← e u hu x, Matrix.mulVec_add, Matrix.mulVec_add, h1, h2,
      Matrix.mulVec_mulVec, mul_sub, mul_one, E.proj_mul_proj, sub_self, Matrix.zero_mulVec,
      add_zero]
    rfl
  · obtain ⟨h1, h2⟩ := hP u hu x
    have h0 : (fun y => (1 - E.proj y) *ᵥ u y) = 0 := funext fun y => by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, show E.proj y *ᵥ u y = u y from congrFun hPu y,
        sub_self, Pi.zero_apply]
    have h3 := e u hu x
    rw [h0, lineDeriv_eq_iteratedDeriv m (u := 0) contMDiff_const x] at h3
    simp only [Pi.zero_apply, iteratedDeriv_fun_const_zero, Matrix.mulVec_zero, add_zero] at h3
    rw [FieldBundle.projectField, ← h3, Matrix.mulVec_add, h1, h2]

end BVTheory
