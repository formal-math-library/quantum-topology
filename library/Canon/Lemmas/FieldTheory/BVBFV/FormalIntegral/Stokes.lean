/-
The fibre integral of a Laplacian is the Laplacian of the fibre integral.
-/
import Canon.Lemmas.FieldTheory.BVBFV.FormalIntegral.Parts
import Canon.Lemmas.FurtherNotions.BVBFV.AdaptedDarboux
import Canon.Lemmas.FurtherNotions.BVBFV.DarbouxBasis

/-!
# Stokes's theorem for formal fibre integrals

In a Darboux basis adapted to the fibre the Laplacian is that of the base and a sum of derivatives
along the lines of the Lagrangian.  The integrals of these are zero, and derivatives along the base
pass the integral.

## Main results

* `isFrameValue_laplacian`: the integral of a Laplacian in one frame.
-/

open Module BVBFV FurtherNotions.OddSymplectic
open FurtherNotions.FibreStokes (isotropic isDarbouxBasis_adapted)

noncomputable section

namespace Supplements.FibreIntegral

section Values

variable {K : Type*} [Field K] [Algebra ℂ K] {W : GradedSpace.{0}} {m : ℕ} {deg : Fin m → ℤ}

/-- A contraction of a formal function is a formal function. -/
theorem wickContraction_mem (q : Matrix (Fin m) (Fin m) ℝ)
    {g : List (W.prod (lineSpace deg)).Point → K}
    (hg : g ∈ formalFunctions (W.prod (lineSpace deg)) K) :
    wickContraction deg q W g ∈ formalFunctions (W.prod (lineSpace deg)) K := by
  rw [show wickContraction deg q W g = ∑ r, ∑ s, algebraMap ℝ K (q⁻¹ r s) •
    insertion (linePoint deg W s) (insertion (linePoint deg W r) g) from funext fun l => by
      simp only [wickContraction, Finset.sum_apply, Algebra.smul_def]
      rfl]
  exact Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ =>
    Submodule.smul_mem _ _ (insertion_mem (insertion_mem hg _) _)

/-- The terms of the stationary phase series are formal functions of the parameters. -/
theorem phaseTerm_mem (q : GL (Fin m) ℝ) (s : K) {g : List (W.prod (lineSpace deg)).Point → K}
    (hg : g ∈ formalFunctions (W.prod (lineSpace deg)) K) (k : ℕ) :
    (fun l => phaseTerm deg q s g l k) ∈ formalFunctions W K := by
  have h1 : (wickContraction deg (q : Matrix (Fin m) (Fin m) ℝ) W)^[k] g ∈
      formalFunctions (W.prod (lineSpace deg)) K := by
    induction k with
    | zero => exact hg
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact wickContraction_mem _ ih
  have h2 : (fun l : List W.Point => (wickContraction deg (q : Matrix (Fin m) (Fin m) ℝ) W)^[k] g
      (l.map (parameterPoint deg W))) ∈ formalFunctions W K := by
    refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩ <;>
      simp only [List.map_append, List.map_cons]
    exacts [h1.1 _ _ (Sum.inl i) v v', h1.2.1 _ _ (Sum.inl i) c v, h1.2.2 _ _ _ _]
  convert Submodule.smul_mem _ (algebraMap ℂ K (gaussianIntegral deg q 1) *
    (s ^ (2 * k + ∑ r, ((deg r).negOnePow : ℤ)) *
      algebraMap ℂ K ((Complex.I / 2) ^ k / (k.factorial : ℂ)))) h2 using 1
  funext l
  rw [phaseTerm, expectationValue, PowerSeries.coeff_mk, Pi.smul_apply, smul_eq_mul,
    Algebra.smul_def, Algebra.smul_def, mul_assoc, mul_assoc]

/-- The sum of the stationary phase series is a formal function of the parameters. -/
theorem mem_of_hasSum_phaseTerm [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    {q : GL (Fin m) ℝ} {s : K} {g : List (W.prod (lineSpace deg)).Point → K}
    (hg : g ∈ formalFunctions (W.prod (lineSpace deg)) K) {F₀ : List W.Point → K}
    (h : ∀ l, HasSum (phaseTerm deg q s g l) (F₀ l)) : F₀ ∈ formalFunctions W K := by
  have h1 := phaseTerm_mem q s hg
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · exact (h _).unique (((h _).add (h _)).congr_fun fun k => (h1 k).1 pre post i v v')
  · rw [Algebra.smul_def]
    exact (h _).unique (((h _).mul_left _).congr_fun fun k =>
      ((h1 k).2.1 pre post i c v).trans (Algebra.smul_def _ _))
  · exact (h _).unique (((h _).mul_left _).congr_fun fun k => (h1 k).2.2 pre post x y)

end Values

variable {K : Type*} [Field K] [Algebra ℂ K]

/-- The derivative of the exponential of an even function times a function. -/
theorem insertion_exp_mul {W : GradedSpace.{0}} {S : List W.Point → K}
    (hS : ∀ n, twist n S = S) (x : W.Point) (P : List W.Point → K) :
    insertion x (mul (exp S) P) = mul (exp S) (mul (insertion x S) P + insertion x P) := by
  have hx : insertion x (exp S) = mul (insertion x S) (exp S) := funext fun m => exp_cons hS x m
  funext l
  refine (mul_cons _ _ _ _).trans ?_
  rw [hx, twist_exp hS, ← mul_comm_of_even (twist_exp hS), mul_assoc', mul_add']
  rfl

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}}
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L : ∀ g, Submodule ℝ (V g)}
  {m : ℕ} {u : GradedBasis V₀} {e f : Fin m → Σ g, V g} {v : GradedBasis V}

/-- **The Laplacian on a fibre**: the Laplacian of the base and derivatives along the lines. -/
theorem comap_laplacian {κ : Type*} [Fintype κ] [DecidableEq κ] {d d' : κ → ℤ}
    {x : ∀ i, V₀ (d i)} {ξ : ∀ i, V₀ (d' i)} (hb : IsOddSymplectic b)
    (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k)))
    (had : IsAdapted b Φ L u e f v)
    (hx : IsDarbouxBasis (fun g h => (b g h).compl₁₂ (Φ g) (Φ h)) x ξ fun _ => 1)
    {F : List ((GradedSpace.ofDegrees V).prod B).Point → K} (hF : F ∈ formalFunctions _ K) :
    comap (fibreInclusion Φ e) (laplacian b F) =
      ∑ i, insertion (parameterPoint (fun r => (e r).1) _ (leftPoint B (x i)))
          (insertion (parameterPoint (fun r => (e r).1) _ (leftPoint B (ξ i)))
            (comap (fibreInclusion Φ e) F)) +
        ∑ r, insertion (linePoint (fun r => (e r).1) _ r)
          (comap (fibreInclusion Φ e) (insertion (leftPoint B (isotropic b e f r)) F)) := by
  have hline (r : Fin m) (G : List ((GradedSpace.ofDegrees V).prod B).Point → K) :
      comap (fibreInclusion Φ e) (insertion (leftPoint B (e r).2) G) =
        insertion (linePoint (fun r => (e r).1) _ r) (comap (fibreInclusion Φ e) G) :=
    funext fun l => by
      rw [insertion, comap_cons]
      show _ = (List.map (fun y => comap (fibreInclusion Φ e) (insertion y G) l)
        [leftPoint B ((1 : ℝ) • (e r).2)]).sum
      simp
  have hpar (g : ℤ) (y : V₀ g) (G : List ((GradedSpace.ofDegrees V).prod B).Point → K) :
      comap (fibreInclusion Φ e) (insertion (leftPoint B (Φ g y)) G) =
        insertion (parameterPoint (fun r => (e r).1) _ (leftPoint B y))
          (comap (fibreInclusion Φ e) G) :=
    funext fun l => by
      rw [insertion, comap_cons]
      exact (add_zero _).symm
  rw [(isDarbouxBasis_adapted hb (fun _ _ _ _ => rfl) hL had hx).laplacian_eq hb hF,
    comap_finset_sum, Fintype.sum_sum_type]
  simp only [map_one, one_smul]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun r _ => ?_)
  · exact (hpar _ _ _).trans (congrArg _ (hpar _ _ _))
  · exact hline r _

/-- **The integral of a Laplacian in one frame** is the Laplacian of the integral, if the
derivatives along the vectors dual to the lines have convergent series. -/
theorem isFrameValue_laplacian [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] {s : K}
    (hs : s ≠ 0) {Q : ∀ g h, V g → V h → ℝ} (hQ : IsEvenForm Q) (hb : IsOddSymplectic b)
    (hb₀ : IsOddSymplectic fun g h => (b g h).compl₁₂ (Φ g) (Φ h))
    (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k)))
    (had : IsAdapted b Φ L u e f v) {q : GL (Fin m) ℝ}
    (hq : ∀ r t, q r t = Q (e r).1 (e t).1 (e r).2 (e t).2)
    {F : List ((GradedSpace.ofDegrees V).prod B).Point → K} (hF : F ∈ formalFunctions _ K)
    {F₀ : List ((GradedSpace.ofDegrees V₀).prod B).Point → K}
    {g : List (((GradedSpace.ofDegrees V₀).prod B).prod (lineSpace fun r => (e r).1)).Point → K}
    (hg : g ∈ formalFunctions _ K)
    (hgF : comap (fibreInclusion Φ e) F = mul (exp fun l =>
      lineQuadratic (fun r => (e r).1) q Complex.I _ l • (s ^ 2)⁻¹) g)
    (hF₀ : ∀ l, HasSum (phaseTerm _ q s g l) (F₀ l))
    {c : Fin m →
      List (((GradedSpace.ofDegrees V₀).prod B).prod (lineSpace fun r => (e r).1)).Point → K}
    (hc : ∀ r, c r ∈ formalFunctions _ K)
    (hcF : ∀ r, comap (fibreInclusion Φ e) (insertion (leftPoint B (isotropic b e f r)) F) =
      mul (exp fun l => lineQuadratic (fun r => (e r).1) q Complex.I _ l • (s ^ 2)⁻¹) (c r))
    (hcs : ∀ r l, Summable (phaseTerm _ q s (insertion (linePoint _ _ r) (c r)) l)) :
    IsFrameValue Q s e ((fibreMap Φ e).comap (laplacian b F))
      (laplacian (fun g h => (b g h).compl₁₂ (Φ g) (Φ h)) F₀) := by
  obtain ⟨κ, _, _, d, d', x, ξ, hx⟩ := exists_isDarbouxBasis hb₀
  have hpar (r t : Fin m) (h : q r t ≠ 0) : Even ((e r).1 + (e t).1) := by
    obtain ⟨Q', hQ', hQ⟩ := hQ
    exact (hQ _ _ _ _).2 (by rwa [← hQ', ← hq])
  have hsymm (r t : Fin m) : q r t = koszulSign ℝ (e r).1 (e t).1 * q t r := by
    obtain ⟨Q', hQ', hQ⟩ := hQ
    rw [hq, hq, hQ', hQ']
    exact (hQ _ _ _ _).1
  set E : List (((GradedSpace.ofDegrees V₀).prod B).prod (lineSpace fun r => (e r).1)).Point → K :=
    fun l => lineQuadratic (fun r => (e r).1) q Complex.I _ l • (s ^ 2)⁻¹ with hEdef
  have hE (n : ℤ) : twist n E = E := twist_lineQuadratic_smul hpar _ n
  have hEp (z : ((GradedSpace.ofDegrees V₀).prod B).Point) :
      insertion (parameterPoint (fun r => (e r).1) _ z) E = 0 := by
    funext l
    rcases l with _ | ⟨_, _ | _⟩ <;> exact zero_smul _ _
  refine ⟨q, hq, ∑ i, insertion (parameterPoint (fun r => (e r).1) _ (leftPoint B (x i)))
      (insertion (parameterPoint (fun r => (e r).1) _ (leftPoint B (ξ i))) g) +
    ∑ r, (insertion (linePoint (fun r => (e r).1) _ r) (c r) +
      mul (insertion (linePoint (fun r => (e r).1) _ r) E) (c r)), ?_, ?_, fun l => ?_⟩
  · exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => insertion_mem (insertion_mem hg _) _)
      (Submodule.sum_mem _ fun r _ => Submodule.add_mem _ (insertion_mem (hc r) _)
        (mul_mem (insertion_mem (smul_const_mem (lineQuadratic_mem hsymm _) _) _) (hc r)))
  · refine Eq.trans ?_ (congrArg (mul · _) (exponential_eq_exp _).symm)
    rw [comap_fibreMap e (laplacian_mem hb hF), comap_laplacian hb hL had hx hF, mul_add',
      mul_finset_sum', mul_finset_sum']
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
      (Finset.sum_congr rfl fun r _ => ?_)
    · rw [hgF, insertion_exp_mul hE, hEp, zero_mul', zero_add, insertion_exp_mul hE, hEp, zero_mul',
        zero_add]
    · rw [hcF, insertion_exp_mul hE, add_comm]
  · have hadd {ι : Type} (I : Finset ι) (p : ι →
        List (((GradedSpace.ofDegrees V₀).prod B).prod (lineSpace fun r => (e r).1)).Point → K)
        (k : ℕ) : phaseTerm _ q s (∑ i ∈ I, p i) l k = ∑ i ∈ I, phaseTerm _ q s (p i) l k :=
      map_sum (AddMonoidHom.mk' (fun g => phaseTerm (fun r => (e r).1) q s g l k)
        fun _ _ => phaseTerm_add _ _ l k) p I
    have h1 := (hasSum_sum (s := Finset.univ) fun i _ =>
      (hF₀ (leftPoint B (ξ i) :: leftPoint B (x i) :: l))).add (hasSum_sum (s := Finset.univ)
        fun r _ => hasSum_phaseTerm_parts hpar hsymm hs (hc r) r l (hcs r l))
    rw [Finset.sum_const_zero, add_zero] at h1
    rw [hx.laplacian_eq hb₀ (mem_of_hasSum_phaseTerm hg hF₀), Finset.sum_apply]
    simp only [map_one, one_smul]
    refine h1.congr_fun fun k => ?_
    rw [phaseTerm_add, hadd, hadd]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [phaseTerm_insertion hpar (insertion_mem hg _), phaseTerm_insertion hpar hg]

end Supplements.FibreIntegral
