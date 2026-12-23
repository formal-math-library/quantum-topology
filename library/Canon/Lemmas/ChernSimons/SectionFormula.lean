/-
The Chern–Simons invariant of a connection on a bundle with a section.
-/
import Canon.ChernSimons.Classical.Line
import Canon.Geometry.Manifold.ChernSimons.Form
import Canon.Lemmas.ChernSimons.ClassicalLine
import Canon.Lemmas.ChernSimons.Universal.ChernWeilSmooth
import Canon.Lemmas.Gauge.BundleProduct
import Canon.Lemmas.Gauge.ClassifyingCylinder
import Canon.Lemmas.Gauge.PrincipalDivision
import Canon.Lemmas.Gauge.TrivializationForm
import Canon.Lemmas.Geometry.Manifold.ChainCrossIntegral
import Canon.Lemmas.Geometry.Manifold.ChainFibreIntegral
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz

/-!
# The value of the cochain for a bundle with a section

For universal data, a connection `A` on a bundle over a manifold of dimension at most three and a
three-cycle `x`, the value of the cochain on the image of `x` in the universal base does not
depend on the classifying map modulo the integers, and for a bundle with a section `s` it is the
integral over `x` of the pullback by `s` of the Chern–Simons form of `A`.

## Main results

* `Manifold.IsSmoothForm.continuous_sliceContraction`: the contraction with the unit vector of the
  line is continuous in the time.
* `PrincipalBundle.isConnection_universalConnectionSegment`: the segment of two connections is a
  connection on the product with the line.
* `ChernSimons.UniversalData.cochain_pushChain_eq`: independence of the classifying map.
* `ChernSimons.UniversalData.cochain_pushChain_eq_chernSimonsForm`: the formula with a section.
-/

open Bundle MulOpposite Set Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Manifold

/-- The contraction at a point of a smooth form of `ℝ × N` with the unit vector of the line is
continuous in the time. -/
theorem IsSmoothForm.continuous_sliceContraction {E H : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {N : Type}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] {k : ℕ}
    {α : (p : ℝ × N) → TangentSpace (𝓘(ℝ, ℝ).prod J) p [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓘(ℝ, ℝ).prod J) α) (x : N) :
    Continuous fun t : ℝ => (((α (t, x) : (ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℝ).curryLeft
      ((1, 0) : ℝ × E)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ E) :
        E [⋀^Fin k]→L[ℝ] ℝ) :=
  ((hα.sliceContraction x).continuousOn.comp_continuous
    (continuous_id.prodMk continuous_const) fun _ => ⟨mem_univ _, mem_extChartAt_target _⟩).congr
      fun _ => ContinuousAlternatingMap.ext fun u => formInChart_self x _ u

end Manifold

namespace PrincipalBundle

variable {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X] {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E] [IsManifold IP ∞ P.E]
  {hP : P.IsSmooth IX I IP}

/-- The segment of two connections, a form on `ℝ × P`, is a connection on the product of the line
with the bundle. -/
theorem isConnection_universalConnectionSegment
    {A₀ A₁ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
    (h₀ : P.IsConnection I IP hP A₀) (h₁ : P.IsConnection I IP hP A₁) :
    letI := P.prodTotalChartedSpace (H' := HP) (HX := ℝ) ℝ
    haveI := P.isManifold_prodTotal IP 𝓘(ℝ, ℝ) ℝ
    (P.prod ℝ (Homeomorph.refl (ℝ × X))).IsConnection I (𝓘(ℝ, ℝ).prod IP)
      (hP.prod 𝓘(ℝ, ℝ) ℝ) fun q : (P.prod ℝ (Homeomorph.refl (ℝ × X))).E =>
        LieGroup.universalConnectionSegment (𝒜 := ⊤) ⟨A₀, AffineSubspace.mem_top _ _ _⟩
          ⟨A₁, AffineSubspace.mem_top _ _ _⟩ (show ℝ × P.E from q) := by
  let _ := P.prodTotalChartedSpace (H' := HP) (HX := ℝ) ℝ
  have := P.isManifold_prodTotal IP 𝓘(ℝ, ℝ) ℝ
  have c₀ := h₀.prod 𝓘(ℝ, ℝ) ℝ
  have c₁ := h₁.prod 𝓘(ℝ, ℝ) ℝ
  have key : ∀ (q : ℝ × P.E) (v : ℝ × EP),
      LieGroup.universalConnectionSegment (𝒜 := ⊤) (J := IP)
        ⟨A₀, AffineSubspace.mem_top _ _ _⟩ ⟨A₁, AffineSubspace.mem_top _ _ _⟩ q v =
      (1 - q.1) • (A₀ q.2 ∘L mfderiv (𝓘(ℝ, ℝ).prod IP) IP Prod.snd q) v +
        q.1 • (A₁ q.2 ∘L mfderiv (𝓘(ℝ, ℝ).prod IP) IP Prod.snd q) v := by
    intro q v
    show (AffineMap.lineMap A₀ A₁ q.1 : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G)
      q.2 v.2 = _
    rw [AffineMap.lineMap_apply_module, mfderiv_snd]
    rfl
  refine ⟨?_, fun g q v => ?_, fun q ξ => ?_⟩
  · have ht : ContMDiff (𝓘(ℝ, ℝ).prod IP).tangent 𝓘(ℝ, ℝ) ∞
        fun v : TangentBundle (𝓘(ℝ, ℝ).prod IP) (ℝ × P.E) => v.1.1 :=
      contMDiff_fst.comp (contMDiff_proj (TangentSpace (𝓘(ℝ, ℝ).prod IP)))
    exact (((contMDiff_const.sub ht).smul c₀.contMDiff).add (ht.smul c₁.contMDiff)).congr
      fun v => key v.1 v.2
  · refine (key (op g • q) _).trans ?_
    have e := congrArg₂ (fun a b => (1 - (show ℝ × P.E from q).1) • a +
      (show ℝ × P.E from q).1 • b) (c₀.equivariant g q v) (c₁.equivariant g q v)
    refine e.trans ?_
    refine Eq.trans ?_ (congrArg (LieGroup.adjoint I G g⁻¹) (key q v).symm)
    exact ((map_add (LieGroup.adjoint I G g⁻¹) _ _).trans
      (congrArg₂ (· + ·) (map_smul (LieGroup.adjoint I G g⁻¹) _ _)
        (map_smul (LieGroup.adjoint I G g⁻¹) _ _))).symm
  · refine (key q _).trans ?_
    have e := congrArg₂ (fun a b => (1 - (show ℝ × P.E from q).1) • a +
      (show ℝ × P.E from q).1 • b) (c₀.vertical q ξ) (c₁.vertical q ξ)
    refine e.trans ?_
    rw [← add_smul, sub_add_cancel, one_smul]

/-- The group coordinate of a section of a smooth principal bundle. -/
theorem IsSmooth.exists_sectionCoordinate (hP : P.IsSmooth IX I IP) {s : X → P.E}
    (hs : ContMDiff IX IP ∞ s) (hsec : ∀ m, P.proj (s m) = m) :
    ∃ τ : P.E → G, ContMDiff IP I ∞ τ ∧ (∀ (g : G) p, τ (op g • p) = τ p * g) ∧
      ∀ m, τ (s m) = 1 := by
  choose τ hτ using fun p : P.E => P.exists_smul_eq (hsec (P.proj p))
  refine ⟨τ, fun p₀ => ?_, fun g p => ?_, fun m => ?_⟩
  · obtain ⟨e, he, hsm, hes, -⟩ := hP.exists_trivialization (P.proj p₀)
    have hπ := hP.contMDiff_proj
    have h₁ : ContMDiffAt IP I ∞ (fun p => (e (s (P.proj p))).2) p₀ :=
      contMDiffAt_snd.comp p₀ (((hes.contMDiffAt (e.open_source.mem_nhds
        (e.mem_source.mpr ((hsec (P.proj p₀)).symm ▸ he)))).comp p₀
          ((hs.comp hπ).contMDiffAt)))
    have h₂ : ContMDiffAt IP I ∞ (fun p => (e p).2) p₀ :=
      contMDiffAt_snd.comp p₀ (hes.contMDiffAt (e.open_source.mem_nhds (e.mem_source.mpr he)))
    refine (h₁.inv.mul h₂).congr_of_eventuallyEq ?_
    filter_upwards [(hπ.continuous.tendsto p₀).eventually (e.open_baseSet.mem_nhds he)] with p hp
    have h := hsm (s (P.proj p)) (e.mem_source.mpr ((hsec (P.proj p)).symm ▸ hp)) (τ p)
    rw [hτ p] at h
    show τ p = ((e (s (P.proj p))).2)⁻¹ * (e p).2
    rw [h, inv_mul_cancel_left]
  · refine P.smul_left_injective (s (P.proj p)) ?_
    show op (τ (op g • p)) • s (P.proj p) = op (τ p * g) • s (P.proj p)
    rw [op_mul, mul_smul, hτ p]
    have h := hτ (op g • p)
    rwa [P.proj_smul] at h
  · refine P.smul_left_injective (s m) ?_
    show op (τ (s m)) • s m = op (1 : G) • s m
    have h := hτ (s m)
    rw [hsec] at h
    rw [h, op_one, one_smul]

/-- The segment from the diagonal connection to the pullback of a connection is smooth on the
tangent bundle of `ℝ × (P × G)`. -/
theorem contMDiff_diagonalSegment (Θ : P.connections I IP hP) :
    ContMDiff (𝓘(ℝ, ℝ).prod (IP.prod I)).tangent 𝓘(ℝ, E) ∞
      fun v : TangentBundle (𝓘(ℝ, ℝ).prod (IP.prod I)) (ℝ × (P.E × G)) ↦
        @id E (LieGroup.universalConnectionSegment (𝒜 := ⊤)
          ⟨P.diagonalConnection I IP, AffineSubspace.mem_top _ _ _⟩
          ⟨pullbackConnection Θ.1, AffineSubspace.mem_top _ _ _⟩ v.1 v.2) := by
  let J := (𝓘(ℝ, ℝ).prod (IP.prod I))
  have hsnd : ContMDiff J.tangent (IP.prod I).tangent ∞
      (tangentMap J (IP.prod I) (Prod.snd : ℝ × (P.E × G) → P.E × G)) :=
    (contMDiff_snd (n := ∞)).contMDiff_tangentMap (m := ∞) (by simp)
  have h₀ : ContMDiff (IP.prod I).tangent 𝓘(ℝ, E) ∞
      fun w : TangentBundle (IP.prod I) (P.E × G) ↦
        @id E (P.diagonalConnection I IP w.1 w.2) := by
    refine (ContMDiff.comp (LieGroup.contMDiff_maurerCartan (I := I) (G := G))
      ((contMDiff_snd (n := ∞)).contMDiff_tangentMap (m := ∞) (by simp) :
        ContMDiff (IP.prod I).tangent I.tangent ∞
          (tangentMap (IP.prod I) I (Prod.snd : P.E × G → G)))).congr fun w ↦ ?_
    simp only [Function.comp_apply, tangentMap, mfderiv_snd]
    rfl
  have h₁ : ContMDiff (IP.prod I).tangent 𝓘(ℝ, E) ∞
      fun w : TangentBundle (IP.prod I) (P.E × G) ↦
        @id E (pullbackConnection Θ.1 w.1 w.2) :=
    (IsConnection.contMDiff Θ.2).comp (hP.contMDiff_smul.contMDiff_tangentMap (m := ∞) (by simp))
  have hs : ContMDiff J.tangent 𝓘(ℝ, ℝ) ∞
      fun v : TangentBundle J (ℝ × (P.E × G)) ↦ v.1.1 :=
    contMDiff_fst.comp (contMDiff_proj (TangentSpace J))
  refine ((((contMDiff_const (c := (1 : ℝ))).sub hs).smul (h₀.comp hsnd)).add
    (hs.smul (h₁.comp hsnd))).congr fun v ↦ ?_
  show @id E ((AffineMap.lineMap (P.diagonalConnection I IP) (pullbackConnection Θ.1) v.1.1 :
      ∀ q : P.E × G, TangentSpace (IP.prod I) q →L[ℝ] GroupLieAlgebra I G) v.1.2
      (v.2 : ℝ × (EP × E)).2) = _
  rw [AffineMap.lineMap_apply_module]
  show _ = (1 - v.1.1) • @id E (P.diagonalConnection I IP v.1.2
      (mfderiv J (IP.prod I) (Prod.snd : ℝ × (P.E × G) → P.E × G) v.1 v.2)) +
    v.1.1 • @id E (pullbackConnection Θ.1 v.1.2
      (mfderiv J (IP.prod I) (Prod.snd : ℝ × (P.E × G) → P.E × G) v.1 v.2))
  rw [mfderiv_snd]
  rfl

/-- The integrand of the Chern–Simons three-form of a connection at a point is interval
integrable. -/
theorem intervalIntegrable_diagonalSegment [FiniteDimensional ℝ E]
    (pol : LieGroup.invariantForms I G (1 + 1)) (Θ : P.connections I IP hP) (p : P.E) :
    IntervalIntegrable (fun t : ℝ => (((LieGroup.invariantForms.chernWeilForm I
      (𝓘(ℝ, ℝ).prod (IP.prod I)) pol
      (LieGroup.universalConnectionSegment (𝒜 := ⊤)
        ⟨P.diagonalConnection I IP, AffineSubspace.mem_top _ _ _⟩
        ⟨pullbackConnection Θ.1, AffineSubspace.mem_top _ _ _⟩) (t, (p, (1 : G)))).curryLeft
          ((1, 0) : ℝ × (EP × E))).compContinuousLinearMap
            (ContinuousLinearMap.inr ℝ ℝ (EP × E)) : (EP × E) [⋀^Fin (2 * 1 + 1)]→L[ℝ] ℝ))
      MeasureTheory.volume 0 1 := by
  -- naming the smooth four-form keeps the unification small
  have key : ∀ W : (q : ℝ × (P.E × G)) →
      TangentSpace (𝓘(ℝ, ℝ).prod (IP.prod I)) q [⋀^Fin (2 * 1 + 1 + 1)]→L[ℝ] ℝ,
      IsSmoothForm (𝓘(ℝ, ℝ).prod (IP.prod I)) W →
        IntervalIntegrable (fun t : ℝ =>
          (((W (t, (p, (1 : G))) : (ℝ × (EP × E)) [⋀^Fin (2 * 1 + 1 + 1)]→L[ℝ] ℝ).curryLeft
            ((1, 0) : ℝ × (EP × E))).compContinuousLinearMap
              (ContinuousLinearMap.inr ℝ ℝ (EP × E)) : (EP × E) [⋀^Fin (2 * 1 + 1)]→L[ℝ] ℝ))
          MeasureTheory.volume 0 1 :=
    fun W hW =>
      (hW.continuous_sliceContraction (k := 2 * 1 + 1) ((p, 1) : P.E × G)).intervalIntegrable 0 1
  exact key _ (LieGroup.isSmoothForm_chernWeilForm_four pol
    (LieGroup.isSmoothForm_oneForm (contMDiff_diagonalSegment Θ)))

/-- The value of the Chern–Simons form of a connection at a point where its integrand is
integrable, as an integral along the segment from the diagonal connection. -/
theorem chernSimonsForm_apply_eq_integral [FiniteDimensional ℝ E] {k : ℕ}
    (pol : LieGroup.invariantForms I G (k + 1)) (Θ : P.connections I IP hP) (p : P.E)
    (hi : IntervalIntegrable (fun t : ℝ => (((LieGroup.invariantForms.chernWeilForm I
      (𝓘(ℝ, ℝ).prod (IP.prod I)) pol
      (LieGroup.universalConnectionSegment (𝒜 := ⊤)
        ⟨P.diagonalConnection I IP, AffineSubspace.mem_top _ _ _⟩
        ⟨pullbackConnection Θ.1, AffineSubspace.mem_top _ _ _⟩) (t, (p, (1 : G)))).curryLeft
          ((1, 0) : ℝ × (EP × E))).compContinuousLinearMap
            (ContinuousLinearMap.inr ℝ ℝ (EP × E)) : (EP × E) [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ))
      MeasureTheory.volume 0 1)
    (v : Fin (2 * k + 1) → TangentSpace IP p) :
    P.chernSimonsForm I IP pol Θ p v = ∫ t in (0 : ℝ)..1,
      (show (ℝ × (EP × E)) [⋀^Fin (2 * (k + 1))]→L[ℝ] ℝ from
        LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod (IP.prod I)) pol
          (LieGroup.universalConnectionSegment (𝒜 := ⊤)
            ⟨P.diagonalConnection I IP, AffineSubspace.mem_top _ _ _⟩
            ⟨pullbackConnection Θ.1, AffineSubspace.mem_top _ _ _⟩) (t, (p, (1 : G))))
        (Fin.cons ((1, 0) : ℝ × (EP × E)) fun i => ((0 : ℝ), ((v i, 0) : EP × E))) :=
  ((ContinuousAlternatingMap.apply ℝ (EP × E) ℝ
    fun i => ((v i, 0) : EP × E)).intervalIntegral_comp_comm hi).symm

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]

omit [IsManifold IX ∞ X] [IsManifold IP ∞ P.E] [LieGroup I ∞ G] in
/-- The derivative of the cylinder over a map to the total space, read in the product with the
group. -/
theorem mfderiv_cylinderSection {s : M → P.E} (hs : ContMDiff IM IP ∞ s) (q : ℝ × M)
    (v : ℝ × EM) :
    mfderiv (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod (IP.prod I))
        (fun q : ℝ × M => (q.1, (s q.2, (1 : G)))) q v =
      ((v.1, (mfderiv IM IP s q.2 v.2, 0)) : ℝ × (EP × E)) := by
  show mfderiv (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod (IP.prod I))
    (fun r => (r.1, ((s ∘ Prod.snd) r, (1 : G)))) q v = _
  rw [mfderiv_prodMk (contMDiff_fst.mdifferentiableAt (n := ∞) (by simp))
    (((hs.comp contMDiff_snd).prodMk contMDiff_const).mdifferentiableAt (by simp)), mfderiv_fst,
    mfderiv_prodMk ((hs.comp contMDiff_snd).mdifferentiableAt (by simp))
      (contMDiff_const.mdifferentiableAt (n := ∞) (by simp)),
    mfderiv_comp q (hs.mdifferentiableAt (by simp))
      (contMDiff_snd.mdifferentiableAt (n := ∞) (by simp)), mfderiv_snd, mfderiv_const]
  rfl

omit [IsManifold IX ∞ X] [IsManifold IP ∞ P.E] [LieGroup I ∞ G] in
/-- A form pulled back along the cylinder over a map to the total space, on the unit vector of the
line followed by
vectors of the base. -/
theorem pullback_cylinderSection_apply {s : M → P.E} (hs : ContMDiff IM IP ∞ s) {n : ℕ}
    (W : (r : ℝ × (P.E × G)) → TangentSpace (𝓘(ℝ, ℝ).prod (IP.prod I)) r [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (t : ℝ) (m : M) (v : Fin n → EM) :
    (show (ℝ × EM) [⋀^Fin (n + 1)]→L[ℝ] ℝ from
      Manifold.pullback (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod (IP.prod I))
        (fun q : ℝ × M => (q.1, (s q.2, (1 : G)))) W (t, m))
        (Fin.cons ((1, 0) : ℝ × EM) fun i => (0, v i)) =
      (show (ℝ × (EP × E)) [⋀^Fin (n + 1)]→L[ℝ] ℝ from W (t, (s m, (1 : G))))
        (Fin.cons ((1, 0) : ℝ × (EP × E))
          fun i => ((0 : ℝ), ((mfderiv IM IP s m (v i), 0) : EP × E))) := by
  refine congrArg (show (ℝ × (EP × E)) [⋀^Fin (n + 1)]→L[ℝ] ℝ from W (t, (s m, (1 : G))))
    (funext fun j => ?_)
  refine (mfderiv_cylinderSection hs (t, m) _).trans ?_
  induction j using Fin.cases with
  | zero =>
    show ((1, (mfderiv IM IP s m 0, 0)) : ℝ × (EP × E)) = (1, (0, 0))
    rw [map_zero]
    rfl
  | succ i => rfl

/-- The pullback of the Chern–Simons form is the integral along the interval of the
Chern–Weil form of the segment pulled back to the cylinder. -/
theorem pullback_chernSimonsForm_eq_integral [FiniteDimensional ℝ E] {hP : P.IsSmooth IX I IP}
    {k : ℕ} (pol : LieGroup.invariantForms I G (k + 1)) (Θ : P.connections I IP hP) {s : M → P.E}
    (hs : ContMDiff IM IP ∞ s) (m : M)
    (hi : IntervalIntegrable (fun t : ℝ => (((LieGroup.invariantForms.chernWeilForm I
      (𝓘(ℝ, ℝ).prod (IP.prod I)) pol
      (LieGroup.universalConnectionSegment (𝒜 := ⊤)
        ⟨P.diagonalConnection I IP, AffineSubspace.mem_top _ _ _⟩
        ⟨pullbackConnection Θ.1, AffineSubspace.mem_top _ _ _⟩) (t, (s m, (1 : G)))).curryLeft
          ((1, 0) : ℝ × (EP × E))).compContinuousLinearMap
            (ContinuousLinearMap.inr ℝ ℝ (EP × E)) : (EP × E) [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ))
      MeasureTheory.volume 0 1)
    (v : Fin (2 * k + 1) → EM) :
    (show EM [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ from
      Manifold.pullback IM IP s (P.chernSimonsForm I IP pol Θ) m) v =
    ∫ t in (0 : ℝ)..1, (show (ℝ × EM) [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ from
      Manifold.pullback (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod (IP.prod I))
        (fun q : ℝ × M => (q.1, (s q.2, (1 : G))))
        (LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod (IP.prod I)) pol
          (LieGroup.universalConnectionSegment (𝒜 := ⊤)
            ⟨P.diagonalConnection I IP, AffineSubspace.mem_top _ _ _⟩
            ⟨pullbackConnection Θ.1, AffineSubspace.mem_top _ _ _⟩)) (t, m))
        (Matrix.vecCons ((1, 0) : ℝ × EM) fun i => (0, v i)) := by
  refine (chernSimonsForm_apply_eq_integral pol Θ (s m) hi
    fun i => mfderiv IM IP s m (v i)).trans (intervalIntegral.integral_congr fun t _ => ?_)
  exact (pullback_cylinderSection_apply (I := I) (n := 2 * k + 1) hs _ t m v).symm

end PrincipalBundle

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX I IP}
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G} (hA : P.IsConnection I IP hP A)

omit [T2Space X] [SecondCountableTopology X] [FiniteDimensional ℝ EX] in
/-- The values at the two ends of a cylinder over a cycle differ by the integral of the pulled
back form, modulo the integers. -/
theorem cochain_ends_sub {k : ℝ × X → D.B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod IX) D.IB ∞ k)
    {x : SmoothSimplex IX X 3 →₀ ℤ} (hx : chainBoundary 2 x = 0) :
    (D.cochain (pushChain (f := fun m => k (1, m))
        (hk.comp (contMDiff_const.prodMk contMDiff_id)) 3 x) : AddCircle (1 : ℝ)) -
      (D.cochain (pushChain (f := fun m => k (0, m))
        (hk.comp (contMDiff_const.prodMk contMDiff_id)) 3 x) : AddCircle (1 : ℝ)) =
      (chainIntegral (𝓘(ℝ, ℝ).prod IX) (pullback (𝓘(ℝ, ℝ).prod IX) D.IB k D.chernWeilForm)
        (crossOne 3 (Finsupp.single SmoothSimplex.unitPath 1) x) : AddCircle (1 : ℝ)) := by
  have h := chainBoundary_pushChain_crossOne_three hk x
  rw [hx, map_zero, map_zero, add_zero] at h
  rw [← AddCircle.coe_sub, ← map_sub, ← h, ← chainIntegral_pushChain hk]
  exact D.cochain_mod_boundary _

omit [T2Space X] [SecondCountableTopology X] [FiniteDimensional ℝ EX] [IsManifold IX ∞ X] in
/-- The value of the cochain on the image of a chain under a constant map is an integer. -/
theorem cochain_pushChain_const (b : D.B) (x : SmoothSimplex IX X 3 →₀ ℤ) :
    (D.cochain (pushChain (f := fun _ : X => b) contMDiff_const 3 x) : AddCircle (1 : ℝ)) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, AddCircle.coe_add, hc, hd, add_zero]
  | single σ n =>
    have h4 : chainBoundary 3 (Finsupp.single (SmoothSimplex.const D.IB D.B 4 b) n) =
        pushChain (f := fun _ : X => b) contMDiff_const 3 (Finsupp.single σ n) := by
      rw [pushChain_single, ← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
        chainBoundary_single, ← Finsupp.smul_single]
      refine congrArg (n • ·) ?_
      have e : ∀ i : Fin 5, (SmoothSimplex.const D.IB D.B 4 b).comap i.succAbove =
          σ.map (f := fun _ : X => b) contMDiff_const := fun i => Subtype.ext rfl
      simp only [e, Fin.sum_univ_succ, Fin.sum_univ_zero]
      norm_num
    have h := D.cochain_mod_boundary (Finsupp.single (SmoothSimplex.const D.IB D.B 4 b) n)
    rw [chainIntegral_single, SmoothSimplex.integral_const, mul_zero, AddCircle.coe_zero, h4] at h
    exact h

include hA

/-- The value of the cochain on the image of a three-cycle does not depend on the classifying map,
modulo the integers, over a manifold of dimension at most three. -/
theorem cochain_pushChain_eq (hdim : Module.finrank ℝ EX ≤ 3)
    (F₀ F₁ : PrincipalBundle.connectionMaps D.connection A) {f₀ f₁ : X → D.B}
    (hf₀ : ContMDiff IX D.IB ∞ f₀) (hf₁ : ContMDiff IX D.IB ∞ f₁)
    (h₀ : ∀ p, f₀ (P.proj p) = D.bundle.proj (F₀.1 p))
    (h₁ : ∀ p, f₁ (P.proj p) = D.bundle.proj (F₁.1 p))
    {x : SmoothSimplex IX X 3 →₀ ℤ} (hx : chainBoundary 2 x = 0) :
    (D.cochain (pushChain hf₁ 3 x) : AddCircle (1 : ℝ)) = D.cochain (pushChain hf₀ 3 x) := by
  obtain ⟨K, hK, hK0, hK1⟩ := D.exists_homotopy IX hdim IP P hP A hA F₀.1 F₀.2 F₁.1 F₁.2
  obtain ⟨k, hk, hkK⟩ := hP.exists_baseMap_prod D.isSmooth hK.1 hK.2.1
  have hend : ∀ (t : ℝ) (F : P.E → D.bundle.E) (f : X → D.B), (∀ p, K (t, p) = F p) →
      (∀ p, f (P.proj p) = D.bundle.proj (F p)) → ∀ m, k (t, m) = f m := by
    intro t F f hKF hfF m
    obtain ⟨p, rfl⟩ := P.surjective_proj m
    rw [hkK, hKF, hfF]
  have hz : pullback (𝓘(ℝ, ℝ).prod IX) D.IB k D.chernWeilForm = 0 :=
    PrincipalBundle.pullback_chernWeil_baseMap_eq_zero (p := 2) (by omega) D.isSmooth hP
      D.isConnection D.pullback_chernWeilForm F₀.2.1 F₀.2.2.1 F₀.2.2.2 hK.1 hK.2.2 hk hkK
  have h := D.cochain_ends_sub hk hx
  rw [hz, chainIntegral_zero, AddCircle.coe_zero, sub_eq_zero,
    pushChain_congr _ hf₁ (hend 1 _ _ hK1 h₁), pushChain_congr _ hf₀ (hend 0 _ _ hK0 h₀)] at h
  exact h

omit hA [FiniteDimensional ℝ EX] [T2Space X] [SecondCountableTopology X] in
/-- The connection with vanishing pullback by a section has a classifying map over a constant map,
once the universal bundle has a point. -/
theorem exists_trivial_connectionMap (hP : P.IsSmooth IX I IP) (e₀ : D.bundle.E) {s : X → P.E}
    (hs : ContMDiff IX IP ∞ s) (hsec : ∀ m, P.proj (s m) = m) :
    ∃ A₀ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G,
      P.IsConnection I IP hP A₀ ∧
      (∀ m v, A₀ (s m) (mfderiv IX IP s m v) = 0) ∧
      ∃ F₀ : PrincipalBundle.connectionMaps D.connection A₀,
        ∀ p, D.bundle.proj (F₀.1 p) = D.bundle.proj e₀ := by
  obtain ⟨τ, hτ, hτg, hτs⟩ := hP.exists_sectionCoordinate hs hsec
  refine ⟨PrincipalBundle.trivializationForm I IP τ,
    PrincipalBundle.isConnection_trivializationForm hP hτ hτg, fun m v =>
      PrincipalBundle.trivializationForm_mfderiv_eq_zero hτ hτs (hs.mdifferentiableAt (by simp)) v,
    ⟨fun p => op (τ p) • e₀, D.isSmooth.contMDiff_smul.comp (contMDiff_const.prodMk hτ),
      fun g p => ?_, fun p => ?_⟩, fun p => D.bundle.proj_smul _ _⟩
  · show op (τ (op g • p)) • e₀ = op g • op (τ p) • e₀
    rw [hτg, op_mul, mul_smul]
  · refine ContinuousLinearMap.ext fun v => ?_
    refine Eq.trans ?_ (PrincipalBundle.trivializationForm_apply hτ p v).symm
    refine Eq.trans ?_ (D.isConnection.apply_mfderiv_orbit e₀ (τ p) (mfderiv IP I τ p v))
    exact congrArg (D.connection _) (mfderiv_comp_apply_of_eq
      (g := fun z : G => op z • e₀) (f := τ) p
      ((D.isSmooth.contMDiff_smul.comp
        (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
      (hτ.mdifferentiableAt (by simp)) rfl v)

omit hA [FiniteDimensional ℝ EX] [T2Space X] [SecondCountableTopology X] [IsManifold IX ∞ X]
  [IsManifold IP ∞ P.E] in
/-- The slices of a map that pulls the universal connection back to a segment pull it back to the
connections of the segment. -/
theorem slice_mem_connectionMaps
    {A₀ A₁ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G} {K : ℝ × P.E → D.bundle.E}
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod IP) D.IP ∞ K)
    (hKg : ∀ (g : G) t p, K (t, op g • p) = op g • K (t, p))
    (hKA : ∀ q v, D.connection (K q) (mfderiv (𝓘(ℝ, ℝ).prod IP) D.IP K q v) =
      LieGroup.universalConnectionSegment (𝒜 := ⊤) ⟨A₀, AffineSubspace.mem_top _ _ _⟩
        ⟨A₁, AffineSubspace.mem_top _ _ _⟩ q v) (t : ℝ)
    {B : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
    (hB : ∀ p v, (1 - t) • A₀ p v + t • A₁ p v = B p v) :
    (fun p => K (t, p)) ∈ PrincipalBundle.connectionMaps D.connection B := by
  refine ⟨hK.comp (contMDiff_const.prodMk contMDiff_id), fun g p => hKg g t p,
    fun p => ContinuousLinearMap.ext fun v => ?_⟩
  refine Eq.trans ?_ (hB p v)
  refine Eq.trans ?_ ((hKA (t, p) ((0, v) : ℝ × EP)).trans ?_)
  · refine congrArg (D.connection _) ((mfderiv_comp_apply_of_eq (g := K)
      (f := fun p : P.E => (t, p)) p (hK.mdifferentiableAt (by simp))
      ((contMDiff_const.prodMk contMDiff_id).mdifferentiableAt (n := ∞) (by simp)) rfl v).trans ?_)
    rw [mfderiv_prod_right]
    rfl
  · show (AffineMap.lineMap A₀ A₁ t : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G) p v
      = _
    rw [AffineMap.lineMap_apply_module]
    rfl

omit [FiniteDimensional ℝ EX] [T2Space X] [SecondCountableTopology X] in
/-- The Chern–Weil form on the cylinder of a segment from a connection that vanishes along a
section is the pullback of that of the segment from the diagonal connection. -/
theorem pullback_chernWeilForm_segment
    {A₀ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G} {K : ℝ × P.E → D.bundle.E}
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod IP) D.IP ∞ K)
    (hKA : ∀ q v, D.connection (K q) (mfderiv (𝓘(ℝ, ℝ).prod IP) D.IP K q v) =
      LieGroup.universalConnectionSegment (𝒜 := ⊤) ⟨A₀, AffineSubspace.mem_top _ _ _⟩
        ⟨A, AffineSubspace.mem_top _ _ _⟩ q v)
    {s : X → P.E} (hs : ContMDiff IX IP ∞ s)
    (h₀ : ∀ m v, A₀ (s m) (mfderiv IX IP s m v) = 0)
    {k : ℝ × X → D.B} (hkK : ∀ q, k q = D.bundle.proj (K (q.1, s q.2))) :
    pullback (𝓘(ℝ, ℝ).prod IX) D.IB k D.chernWeilForm =
      pullback (𝓘(ℝ, ℝ).prod IX) (𝓘(ℝ, ℝ).prod (IP.prod I))
        (fun q => ((q.1, (s q.2, (1 : G))) : ℝ × (P.E × G)))
        (LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod (IP.prod I)) D.form
          (LieGroup.universalConnectionSegment (𝒜 := ⊤)
            ⟨P.diagonalConnection I IP, AffineSubspace.mem_top _ _ _⟩
            ⟨PrincipalBundle.pullbackConnection A, AffineSubspace.mem_top _ _ _⟩)) := by
  have hS : ContMDiff (𝓘(ℝ, ℝ).prod IX) (𝓘(ℝ, ℝ).prod IP) ∞
      fun q : ℝ × X => (q.1, s q.2) := contMDiff_fst.prodMk (hs.comp contMDiff_snd)
  have hΔ : ContMDiff (𝓘(ℝ, ℝ).prod IX) (𝓘(ℝ, ℝ).prod (IP.prod I)) ∞
      fun q : ℝ × X => (q.1, (s q.2, (1 : G))) :=
    contMDiff_fst.prodMk ((hs.comp contMDiff_snd).prodMk contMDiff_const)
  have hd := fun r => LieGroup.differentiableWithinAt_formInChart
    (PrincipalBundle.contMDiff_diagonalSegment (hP := hP) ⟨A, hA⟩) r
  rw [show k = D.bundle.proj ∘ (K ∘ fun q : ℝ × X => (q.1, s q.2)) from funext hkK,
    pullback_comp (D.isSmooth.contMDiff_proj.mdifferentiable (by simp))
      ((hK.comp hS).mdifferentiable (by simp)), D.pullback_chernWeilForm,
    ← LieGroup.chernWeilForm_comp_mfderiv (hK.comp hS) D.form
      (PrincipalBundle.differentiableWithinAt_formInChart_of_mem_connections D.isConnection),
    ← LieGroup.chernWeilForm_comp_mfderiv hΔ D.form hd]
  congr 1
  funext q
  refine ContinuousLinearMap.ext fun v => ?_
  have hdS : mfderiv (𝓘(ℝ, ℝ).prod IX) (𝓘(ℝ, ℝ).prod IP) (fun q : ℝ × X => (q.1, s q.2)) q v =
      ((v.1, mfderiv IX IP s q.2 v.2) : ℝ × EP) := by
    show mfderiv (𝓘(ℝ, ℝ).prod IX) (𝓘(ℝ, ℝ).prod IP) (fun r => (r.1, (s ∘ Prod.snd) r)) q v = _
    rw [mfderiv_prodMk (contMDiff_fst.mdifferentiableAt (n := ∞) (by simp))
      ((hs.comp contMDiff_snd).mdifferentiableAt (by simp)), mfderiv_fst,
      mfderiv_comp q (hs.mdifferentiableAt (by simp))
        (contMDiff_snd.mdifferentiableAt (n := ∞) (by simp)), mfderiv_snd]
    rfl
  have hdΔ := PrincipalBundle.mfderiv_cylinderSection (P := P) (I := I) hs q v
  refine Eq.trans (congrArg (D.connection _) (mfderiv_comp_apply_of_eq (g := K)
    (f := fun q : ℝ × X => (q.1, s q.2)) q (hK.mdifferentiableAt (by simp))
    (hS.mdifferentiableAt (by simp)) rfl v)) ?_
  refine Eq.trans (hKA _ _) ?_
  show _ = LieGroup.universalConnectionSegment (𝒜 := ⊤)
    ⟨P.diagonalConnection I IP, AffineSubspace.mem_top _ _ _⟩
    ⟨PrincipalBundle.pullbackConnection A, AffineSubspace.mem_top _ _ _⟩ (q.1, (s q.2, 1))
    (mfderiv (𝓘(ℝ, ℝ).prod IX) (𝓘(ℝ, ℝ).prod (IP.prod I))
      (fun q : ℝ × X => (q.1, (s q.2, (1 : G)))) q v)
  rw [hdS, hdΔ]
  show (AffineMap.lineMap A₀ A q.1 : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G)
      (s q.2) (mfderiv IX IP s q.2 v.2) =
    (AffineMap.lineMap (P.diagonalConnection I IP) (PrincipalBundle.pullbackConnection A) q.1 :
      ∀ r : P.E × G, TangentSpace (IP.prod I) r →L[ℝ] GroupLieAlgebra I G) (s q.2, 1)
      ((mfderiv IX IP s q.2 v.2, 0) : EP × E)
  simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, add_apply, smul_apply]
  refine congrArg₂ (· + ·) (congrArg _ ?_) (congrArg _ ?_)
  · refine (h₀ q.2 v.2).trans ?_
    exact (map_zero (mfderiv I I (fun g : G => (1 : G)⁻¹ * g) 1 : E →L[ℝ] E)).symm
  · have hact : ContMDiff (IP.prod I) IP ∞ fun r : P.E × G => op r.2 • r.1 := hP.contMDiff_smul
    have h1 := mfderiv_comp_apply_of_eq (g := fun r : P.E × G => op r.2 • r.1)
      (f := fun p : P.E => (p, (1 : G))) (s q.2) (hact.mdifferentiableAt (by simp))
      ((contMDiff_id.prodMk contMDiff_const).mdifferentiableAt (n := ∞) (by simp)) rfl
      (mfderiv IX IP s q.2 v.2)
    rw [show ((fun r : P.E × G => op r.2 • r.1) ∘ fun p : P.E => (p, (1 : G))) = id from
      funext fun p => by simp, mfderiv_id, mfderiv_prod_left] at h1
    exact (congrArg (A (s q.2)) h1).trans
      (PrincipalBundle.form_apply_congr A (by simp) _).symm

/-- **The Chern–Simons form gives the value of the cochain**: for a section `s` the value on the
image of a three-cycle `x` is the integral over `x` of the pullback by `s` of the Chern–Simons
form of the connection, modulo the integers. -/
theorem cochain_pushChain_eq_chernSimonsForm (hdim : Module.finrank ℝ EX ≤ 3)
    (F : PrincipalBundle.connectionMaps D.connection A) {f : X → D.B}
    (hf : ContMDiff IX D.IB ∞ f) (hfF : ∀ p, f (P.proj p) = D.bundle.proj (F.1 p))
    {s : X → P.E} (hs : ContMDiff IX IP ∞ s) (hsec : ∀ m, P.proj (s m) = m)
    {x : SmoothSimplex IX X 3 →₀ ℤ} (hx : chainBoundary 2 x = 0) :
    (D.cochain (pushChain hf 3 x) : AddCircle (1 : ℝ)) =
      (chainIntegral IX (pullback IX IP s
        (P.chernSimonsForm I IP (k := 1) D.form ⟨A, hA⟩)) x : AddCircle (1 : ℝ)) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨m₀⟩⟩
  · simp [smoothChain_eq_zero x]
  obtain ⟨A₀, hA₀, h₀, F₀, hF₀⟩ := D.exists_trivial_connectionMap hP (F.1 (s m₀)) hs hsec
  have hex : ∃ K : ℝ × P.E → D.bundle.E, ContMDiff (𝓘(ℝ, ℝ).prod IP) D.IP ∞ K ∧
      (∀ (g : G) t p, K (t, op g • p) = op g • K (t, p)) ∧
      ∀ q v, D.connection (K q) (mfderiv (𝓘(ℝ, ℝ).prod IP) D.IP K q v) =
        LieGroup.universalConnectionSegment (𝒜 := ⊤) ⟨A₀, AffineSubspace.mem_top _ _ _⟩
          ⟨A, AffineSubspace.mem_top _ _ _⟩ q v := by
    let _ := P.prodTotalChartedSpace (H' := HP) (HX := ℝ) ℝ
    have := P.isManifold_prodTotal IP 𝓘(ℝ, ℝ) ℝ
    obtain ⟨K, hK⟩ := D.exists_connectionMap (𝓘(ℝ, ℝ).prod IX)
      (show Module.finrank ℝ (ℝ × EX) ≤ 4 by rw [Module.finrank_prod, Module.finrank_self]; omega)
      (𝓘(ℝ, ℝ).prod IP) (P.prod ℝ (Homeomorph.refl (ℝ × X))) (hP.prod 𝓘(ℝ, ℝ) ℝ) _
      (PrincipalBundle.isConnection_universalConnectionSegment hA₀ hA)
    exact ⟨K, hK.1, fun g t p => hK.2.1 g (t, p), fun q v => DFunLike.congr_fun (hK.2.2 q) v⟩
  obtain ⟨K, hK, hKg, hKA⟩ := hex
  obtain ⟨k, hk, hkK⟩ := hP.exists_baseMap_prod D.isSmooth hK hKg
  have hk0 := D.cochain_pushChain_eq hA₀ hdim
    ⟨_, D.slice_mem_connectionMaps hK hKg hKA 0 (B := A₀) fun p v => by simp⟩ F₀
    (f₀ := fun m => k (0, m)) (hk.comp (contMDiff_const.prodMk contMDiff_id))
    (f₁ := fun _ => D.bundle.proj (F.1 (s m₀))) contMDiff_const (fun p => hkK 0 p)
    (fun p => (hF₀ p).symm) hx
  rw [D.cochain_pushChain_const] at hk0
  have hk1 := D.cochain_pushChain_eq hA hdim
    ⟨_, D.slice_mem_connectionMaps hK hKg hKA 1 (B := A) fun p v => by simp⟩ F
    (f₀ := fun m => k (1, m)) (hk.comp (contMDiff_const.prodMk contMDiff_id)) hf
    (fun p => hkK 1 p) hfF hx
  have h := D.cochain_ends_sub hk hx
  rw [← hk1, ← hk0, sub_zero] at h
  rw [h]
  congr 1
  refine chainIntegral_crossOne_unitPath (D.isSmoothForm.pullback hk) (fun m v => ?_) x
  rw [D.pullback_chernWeilForm_segment hA hK hKA hs h₀ (k := k)
    fun q => by rw [← hkK, hsec]]
  exact PrincipalBundle.pullback_chernSimonsForm_eq_integral (k := 1) D.form ⟨A, hA⟩ hs m
    (PrincipalBundle.intervalIntegrable_diagonalSegment D.form ⟨A, hA⟩ (s m)) v

end ChernSimons.UniversalData
