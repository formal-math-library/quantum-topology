/-
Moving finitely many parameters of a path of families makes the equation of a triangle onto.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.FamilySurjective
import Canon.Lemmas.FloerAnalysis.TRI.AugmentedTriangle
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleDensity

/-!
# Finitely many parameters make the equation of a triangle onto

At a time `τ` between zero and one, moving the parameter in the place `(k, j)` of a perturbed path
of families over the triangle changes the equation at a triangle by the bump `h k (·, τ)` times
the perturbation term of the `j`th field.  Near an interior point off the ends where the triangle
moves and lies in the set where the fields span, combinations of these terms take every value,
with support as small as wished.  So a functional that annihilates the linearised equation and all
of them vanishes, and when that is Fredholm finitely many places make the parametrised equation
onto (Ozsváth and Szabó, proof of Proposition 8.13).

## Main definitions and results

* `FloerAnalysis.TriangleHomotopy.fieldTerm`: a field divided by the automorphism.
* `FloerAnalysis.TriangleHomotopy.movedMember`: the member of moved parameters at one time.
* `FloerAnalysis.TriangleHomotopy.IsPerturbation.fderiv_puncturedMap_moved`: the columns.
* `FloerAnalysis.TriangleHomotopy.IsPerturbation.exists_finset_surjective_fderiv`: the places.
-/

open MeasureTheory Set Filter Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal
open HeegaardFloer.PathCoefficients (coefficients coefficients_comp coefficients_self)
open FloerAnalysis.Continuation FloerAnalysis.FamilySpace
open FloerAnalysis.GLUB (fibreDeriv flatPath flatDeriv)

noncomputable section

namespace FloerAnalysis

open Punctured (PuncturedSections puncturedMap puncturedDomain IsPuncturedCoeff)

/-- Where the endomorphisms `Z j` span, the combinations of their perturbation terms, after
composition with the inverse of an automorphism, take every value at a point where the map
moves. -/
theorem exists_sum_chartPerturbation_eq_of_span {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] {ι : Type*} [Fintype ι] {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {P M : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Z : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {u : ℝ × ℝ → X} {ξ : ℝ × ℝ → Fin d → ℂ} {z : ℝ × ℝ}
    (hfib : (fibreDeriv Φ (z, ξ z)).IsInvertible)
    (hP : ∀ w, flatPath P z.1 (u z) (flatPath P z.1 (u z) w) = -w)
    (hM : (flatPath M z.1 (u z)).IsInvertible)
    (hspan : ∀ L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ∃ α : ι → ℝ, ∑ i, α i • flatPath (Z i) z.1 (u z) = L)
    (ht : flatDeriv (E := Fin d → ℂ) u z (0, 1) ≠ 0) (v : Fin d → ℂ) :
    ∃ α : ι → ℝ, ∑ i, α i • chartPerturbation Φ P
      (fun s x => (Z i s x).comp (M s x).inverse) u ξ z = v := by
  set F : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fibreDeriv Φ (z, ξ z)
  set K : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := flatPath P z.1 (u z)
  set a : Fin d → ℂ := flatDeriv (E := Fin d → ℂ) u z (0, 1)
  set N : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := flatPath M z.1 (u z)
  set W : ι → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun i => flatPath (Z i) z.1 (u z)
  obtain ⟨L, hL⟩ := exists_commutator_eq (j := K) hP ht (F v)
  obtain ⟨α, hα⟩ := hspan (L.comp N)
  refine ⟨α, ?_⟩
  have hsum : ∀ b, ∑ i, α i • W i (N.inverse b) = L b := fun b => by
    have h' : (∑ i, α i • W i) (N.inverse b) = L (N (N.inverse b)) :=
      DFunLike.congr_fun hα (N.inverse b)
    rw [hM.self_apply_inverse] at h'
    simpa using h'
  show ∑ i, α i • F.inverse (W i (N.inverse (K a)) - K (W i (N.inverse a))) = v
  rw [Finset.sum_congr rfl fun i _ => (map_smul F.inverse (α i) _).symm, ← map_sum,
    Finset.sum_congr rfl fun i _ => smul_sub (α i) _ _, Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun i _ => (map_smul K (α i) (W i (N.inverse a))).symm, ← map_sum,
    hsum, hsum, hL, hfib.inverse_apply_self]

/-- A function of the point of the disc with support inside the image of a compact part of the
open strip gives, read in the open strip and continued by zero, one with support there. -/
theorem exists_nhds_disc_support {z : ℝ × ℝ} {W : Set (ℝ × ℝ)} (hz : z ∈ openStrip)
    (hW : W ∈ 𝓝 z) :
    ∃ N ∈ 𝓝 (trianglePoint z), ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K ⊆ W ∩ openStrip ∧
      ∀ q ∈ openStrip, trianglePoint q ∈ N → q ∈ K := by
  obtain ⟨K, hK, hKW, hKc⟩ := local_compact_nhds (inter_mem hW (isOpen_openStrip.mem_nhds hz))
  set g : ℂ → ℝ × ℝ := fun w => ((stripInv w).re, (stripInv w).im) with hg
  have hre : ((z.1 : ℂ) + z.2 * Complex.I).re ∈ Ioo (0 : ℝ) 1 := by rw [re_coord]; exact hz.1
  have hgh : ∀ q ∈ openStrip, g (trianglePoint q) = q := fun q hq => by
    have hre : ((q.1 : ℂ) + q.2 * Complex.I).re ∈ Ioo (0 : ℝ) 1 := by rw [re_coord]; exact hq.1
    simp only [hg, trianglePoint, stripInv_stripMap (Ioo_subset_Icc_self hre)]
    exact Prod.ext (re_coord q) (im_coord q)
  have hlt : ‖trianglePoint z‖ < 1 := norm_stripMap_lt hre.1 hre.2
  have hne : trianglePoint z ≠ -Complex.I := fun e => by simp [e] at hlt
  have hsl : halfPlanePoint (trianglePoint z) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
    rw [im_halfPlanePoint, Complex.normSq_eq_norm_sq]
    exact (div_pos (by nlinarith [norm_nonneg (trianglePoint z)])
      (Complex.normSq_pos.2 (one_sub_I_mul_ne_zero hne))).ne'
  have hd : ContinuousAt g (trianglePoint z) := by
    have h := (StripDisc.contDiffAt_stripInv (n := 0) hne hsl).continuousAt
    exact (Complex.continuous_re.continuousAt.comp h).prodMk
      (Complex.continuous_im.continuousAt.comp h)
  refine ⟨g ⁻¹' K, hd.preimage_mem_nhds (by rwa [hgh z hz]), K, hKc, hKW, fun q hq hmem => ?_⟩
  rwa [mem_preimage, hgh q hq] at hmem

namespace TriangleHomotopy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a₁ a₂ a₃ : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {T : ℝ} {m : ℕ}

/-- The field `Y j` composed with the inverse of the automorphism of the parameters `θ` at the
point `q` of `ℂ × ℝ`. -/
def fieldTerm (Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (h : ℕ → ℂ × ℝ → ℝ) (θ : ℕ → Fin m → ℝ) (q : ℂ × ℝ) (j : Fin m) :
    EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) :=
  fun _ x => (Y j 0 x).comp (conjugator Y (series h θ q) x).inverse

/-- The member of the parameters moved in the places `y`, at the time `τ`. -/
def movedMember (J : ℝ → Family (Fin d → ℂ) (SymmetricProductSpace S d))
    (Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (h : ℕ → ℂ × ℝ → ℝ) (θ : ℕ → Fin m → ℝ) {n : ℕ} (y : Fin n → ℕ × Fin m) (τ : ℝ)
    (a : EuclideanSpace ℝ (Fin n)) : Family (Fin d → ℂ) (SymmetricProductSpace S d) :=
  member J Y h (moved θ y a.ofLp) τ

variable {J : ℝ → Family (Fin d → ℂ) (SymmetricProductSpace S d)}
  {Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {δ : ℝ} {h : ℕ → ℂ × ℝ → ℝ} {O : Set (SymmetricProductSpace S d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y v : SymmetricProductSpace S d}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}

/-- Moving nothing gives the member. -/
theorem movedMember_zero (θ : ℕ → Fin m → ℝ) {n : ℕ} (ys : Fin n → ℕ × Fin m) (τ : ℝ) :
    movedMember J Y h θ ys τ 0 = member J Y h θ τ := by
  rw [movedMember, WithLp.ofLp_zero, moved_zero]

namespace IsPerturbation

variable (H : IsPerturbation a₁ a₂ a₃ B V g Jab Jbc Jac T J Y δ h O) (θ : ℕ → Fin m → ℝ) (τ : ℝ)

include H

/-- In a chart family the moved members at one time give coefficients of the equation. -/
theorem exists_isPuncturedCoeff_movedMember
    (hcoef : HasTriangleCoefficients a₁ a₂ a₃ B V g Jab Jbc Jac T)
    (hc : IsTriangleChart (torus a₁) (torus a₂) (torus a₃) x y v Φ Ψ V₀ W₀ ρ R) {n : ℕ}
    (ys : Fin n → ℕ × Fin m) :
    ∃ R', IsPuncturedCoeff ({0} : Finset ℝ) (univ : Set (EuclideanSpace ℝ (Fin n))) ρ R'
      (triangleLead Φ (movedMember J Y h θ ys τ)) (triangleZero Φ (movedMember J Y h θ ys τ)) := by
  refine hcoef x y v Φ Ψ V₀ W₀ ρ R hc univ
    (fun a => ⟨movedMember J Y h θ ys τ a, H.isTriangleFamily_member _ τ⟩) isOpen_univ fun x₀ => ?_
  have hf : ContDiff ℝ ∞ fun b : EuclideanSpace ℝ (Fin n) × (ℂ × (Fin d → ℂ)) =>
      ((b.1.ofLp, τ), b.2) :=
    (((EuclideanSpace.equiv (Fin n) ℝ).contDiff.comp contDiff_fst).prodMk
      contDiff_const).prodMk contDiff_snd
  exact ((H.contDiffOn_member_moved θ ys x₀).comp hf.contDiffOn
    fun b (hb : b ∈ univ ×ˢ _) => ⟨mem_univ _, hb.2⟩).congr fun _ _ => rfl

/-- Moving the parameters changes the structure at a point by the commutators with combinations
of the fields divided by the automorphism. -/
theorem hasDerivAt_coefficients_movedMember {n : ℕ} (ys : Fin n → ℕ × Fin m) (z : ℂ)
    (x₀ : SymmetricProductSpace S d) (s : ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun r : ℝ => coefficients (fun _ => movedMember J Y h θ ys τ (r • a) z) x₀
        (0, extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x₀))
      (∑ i, a i •
        ((coefficients (fun s x => (h (ys i).1 (z, τ) * (1 / (1 + θ (ys i).1 (ys i).2 ^ 2) / 2)) •
            fieldTerm Y h θ (z, τ) (ys i).2 s x) x₀
            (s, extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x₀)).comp
          (coefficients (fun _ => member J Y h θ τ z) x₀
            (0, extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x₀)) -
        (coefficients (fun _ => member J Y h θ τ z) x₀
            (0, extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x₀)).comp
          (coefficients (fun s x => (h (ys i).1 (z, τ) * (1 / (1 + θ (ys i).1 (ys i).2 ^ 2) / 2)) •
            fieldTerm Y h θ (z, τ) (ys i).2 s x) x₀
            (s, extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x₀)))) 0 := by
  classical
  set κ : Fin n → ℝ := fun i => h (ys i).1 (z, τ) * (1 / (1 + θ (ys i).1 (ys i).2 ^ 2) / 2) with hκ
  set y₀ := extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x₀
  have hy : y₀ ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target := mem_extChartAt_target _
  set Cy : Fin m → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun j =>
    coefficients (Y j) x₀ (0, y₀) with hCy
  set Mi : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    (coefficients (fun _ => conjugator Y (series h θ (z, τ))) x₀ (0, y₀)).inverse with hMi
  have hfield : ∀ i, coefficients (fun s x => κ i • fieldTerm Y h θ (z, τ) (ys i).2 s x) x₀
      (s, y₀) = κ i • (Cy (ys i).2).comp Mi := by
    intro i
    have h1 : coefficients (fieldTerm Y h θ (z, τ) (ys i).2) x₀ (0, y₀) =
        (Cy (ys i).2).comp Mi := by
      rw [hCy, hMi, ← FloerAnalysis.coefficients_inverse
        (A := fun _ => conjugator Y (series h θ (z, τ)))
        (p := ((0 : ℝ), y₀)) hy (H.isInvertible_series θ (z, τ) _)]
      exact coefficients_comp (fun _ => Y (ys i).2 0)
        (fun _ x => (conjugator Y (series h θ (z, τ)) x).inverse) x₀ (p := ((0 : ℝ), y₀)) hy
    rw [← h1]
    exact ContinuousLinearMap.ext fun v => (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀)
      ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y₀)).map_smul (κ i) _
  have hβ := H.bumps.hasDerivAt_series_moved θ ys a.ofLp (z, τ)
  have hder := hasDerivAt_coefficients_perturbed (Y := Y) (J := J τ z) (x₀ := x₀) hβ hy
    (Eventually.of_forall fun r => H.isInvertible_series _ _ _)
  refine (hder.congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)).congr_deriv ?_
  have hb : series h (moved θ ys ((0 : ℝ) • a.ofLp)) (z, τ) = series h θ (z, τ) := by
    rw [zero_smul, moved_zero]
  simp only [hb, ← hMi]
  have hP : coefficients (fun _ => perturbed Y (series h θ (z, τ)) (J τ z)) x₀ (0, y₀) =
      coefficients (fun _ => member J Y h θ τ z) x₀ (0, y₀) := rfl
  rw [hP]
  have hsum : ∑ j, (∑ i, (a i * h (ys i).1 (z, τ) * (1 / (1 + θ (ys i).1 (ys i).2 ^ 2) / 2)) •
      (Pi.single (ys i).2 (1 : ℝ) : Fin m → ℝ)) j • Cy j = ∑ i, (a i * κ i) • Cy (ys i).2 :=
    (Continuation.sum_single_smul _ (fun i => (ys i).2) Cy).trans
      (Finset.sum_congr rfl fun i _ => by rw [hκ, mul_assoc])
  rw [hsum]
  simp only [ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show coefficients (fun s x => κ i • fieldTerm Y h θ (z, τ) (ys i).2 s x) x₀
    (s, y₀) = _ from hfield i]
  simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_sub, smul_smul]

/-- **The columns of the moved members.** -/
theorem fderiv_puncturedMap_moved (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef : HasTriangleCoefficients a₁ a₂ a₃ B V g Jab Jbc Jac T)
    (hc : IsTriangleChart (torus a₁) (torus a₂) (torus a₃) x y v Φ Ψ V₀ W₀ ρ R) {n : ℕ}
    (ys : Fin n → ℕ × Fin m) {u : ℝ × ℝ → SymmetricProductSpace S d}
    {ξ : PuncturedSections d isSpaced_zero p}
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r)
    (hsm : ContDiffOn ℝ ∞ (Punctured.rep ξ) openStrip)
    (hu : ∀ q ∈ openStrip, Φ (q, Punctured.rep ξ q) = u q) (a : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
        (triangleLead Φ (movedMember J Y h θ ys τ)) (triangleZero Φ (movedMember J Y h θ ys τ)))
        (0, ξ) (a, 0) =ᵐ[puncturedMeasure {0}] fun q =>
      ∑ i, (a i * (h (ys i).1 (trianglePoint q, τ) *
          (1 / (1 + θ (ys i).1 (ys i).2 ^ 2) / 2))) • Punctured.scale {0} q •
        chartPerturbation Φ (fun _ => member J Y h θ τ (trianglePoint q))
          (fieldTerm Y h θ (trianglePoint q, τ) (ys i).2) u (Punctured.rep ξ) q := by
  obtain ⟨R', hab⟩ := H.exists_isPuncturedCoeff_movedMember θ τ hcoef hc ys
  obtain ⟨r, hr, hb⟩ := hξ
  have hρ : ∀ q ∈ openStrip, Punctured.rep ξ q ∈ ball (0 : Fin d → ℂ) ρ := fun q _ =>
    mem_ball_zero_iff.2 ((hb q).trans_lt hr)
  have hdom : ((0 : EuclideanSpace ℝ (Fin n)), ξ) ∈ puncturedDomain (p := p) univ ρ :=
    ⟨mem_univ _, r, hr, hb⟩
  have hΦ : ∀ q ∈ openStrip, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ
      (q, Punctured.rep ξ q) := fun q hq => by
    have hmem : (q, Punctured.rep ξ q) ∈ V₀ :=
      hc.subset_source (mk_mem_prod (openStrip_subset_triangleStrip hq) (hρ q hq))
    exact (hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds hmem)).mdifferentiableAt (by simp)
  have hder : ∀ q ∈ openStrip, ∀ a : EuclideanSpace ℝ (Fin n), HasDerivAt
      (fun r : ℝ => coefficients (fun _ => movedMember J Y h θ ys τ (r • a) (trianglePoint q)) (u q)
        (0, extChartAt 𝓘(ℝ, Fin d → ℂ) (u q) (u q))) _ 0 :=
    fun q _ a => H.hasDerivAt_coefficients_movedMember θ τ ys (trianglePoint q) (u q) q.1 a
  have hcol := fderiv_puncturedMap_parameter_of_fields (hC := isSpaced_zero) (p := p)
    (Φ := Φ) (J := member J Y h θ τ) (Jt := movedMember J Y h θ ys τ) (U := univ) (u := u)
    (Y := fun i q s x => (h (ys i).1 (trianglePoint q, τ) *
      (1 / (1 + θ (ys i).1 (ys i).2 ^ 2) / 2)) • fieldTerm Y h θ (trianglePoint q, τ) (ys i).2 s x)
    hab (mem_univ _) hder hΦ hsm hρ hu
  refine (hcol (fun w => Punctured.fderiv_puncturedMap_ae hp hp' hab hdom w) a).trans
    (Eventually.of_forall fun q => Finset.sum_congr rfl fun i _ => ?_)
  refine (congrArg (fun w => a i • Punctured.scale {0} q • w) (FloerAnalysis.chartPerturbation_smul
    (Y := fieldTerm Y h θ (trianglePoint q, τ) (ys i).2) _)).trans ?_
  simp only [smul_smul]
  congr 1
  ring

/-- A bump times the perturbation term of a field is continuous on the open strip. -/
theorem continuousOn_column
    (hcoef : HasTriangleCoefficients a₁ a₂ a₃ B V g Jab Jbc Jac T)
    (hc : IsTriangleChart (torus a₁) (torus a₂) (torus a₃) x y v Φ Ψ V₀ W₀ ρ R)
    {u : ℝ × ℝ → SymmetricProductSpace S d} {ξ : ℝ × ℝ → Fin d → ℂ}
    (hsm : ContDiffOn ℝ ∞ ξ openStrip) (hρ : ∀ q ∈ openStrip, ξ q ∈ ball 0 ρ)
    (hu : ∀ q ∈ openStrip, Φ (q, ξ q) = u q) (i : ℕ × Fin m) :
    ContinuousOn (fun q => (h i.1 (trianglePoint q, τ) * (1 / (1 + θ i.1 i.2 ^ 2) / 2)) •
      chartPerturbation Φ (fun _ => member J Y h θ τ (trianglePoint q))
        (fieldTerm Y h θ (trianglePoint q, τ) i.2) u ξ q) openStrip := by
  obtain ⟨R', hab⟩ := H.exists_isPuncturedCoeff_movedMember θ τ hcoef hc ![i]
  set P := EuclideanSpace ℝ (Fin 1)
  set e : P ≃L[ℝ] (Fin 1 → ℝ) := EuclideanSpace.equiv (Fin 1) ℝ
  set a : P := EuclideanSpace.single 0 1
  set G : (ℝ × ℝ) × (P × TR.Jet d) → Fin d → ℂ := fun z =>
    TR.jetExpr (triangleLead Φ (movedMember J Y h θ ![i] τ))
      (triangleZero Φ (movedMember J Y h θ ![i] τ)) z.1 z.2
  set O' : Set ((ℝ × ℝ) × (P × TR.Jet d)) := openStrip ×ˢ (univ ×ˢ (ball 0 ρ ×ˢ univ))
  have hO : IsOpen O' := isOpen_openStrip.prod (isOpen_univ.prod (isOpen_ball.prod isOpen_univ))
  have hG : ContDiffOn ℝ ∞ G O' := hab.contDiffOn_jetExpr
  set j : ℝ × ℝ → P × TR.Jet d := fun q =>
    (0, (ξ q, fderiv ℝ ξ q (1, 0), fderiv ℝ ξ q (0, 1)))
  have hj : ∀ q ∈ openStrip, (q, j q) ∈ O' := fun q hq => ⟨hq, mem_univ _, hρ q hq, mem_univ _⟩
  have hjc : ContinuousOn j openStrip := by
    have hd := hsm.continuousOn_fderiv_of_isOpen isOpen_openStrip (by simp)
    exact continuousOn_const.prodMk (hsm.continuousOn.prodMk
      ((hd.clm_apply continuousOn_const).prodMk (hd.clm_apply continuousOn_const)))
  have hΦ : ∀ q ∈ openStrip, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ
      (q, ξ q) := fun q hq => by
    have hmem : (q, ξ q) ∈ V₀ :=
      hc.subset_source (mk_mem_prod (openStrip_subset_triangleStrip hq) (hρ q hq))
    exact (hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds hmem)).mdifferentiableAt (by simp)
  refine (((hG.continuousOn_fderiv_of_isOpen hO (by simp)).comp
    (continuousOn_id.prodMk hjc) hj).clm_apply
      (continuousOn_const (c := ((0 : ℝ × ℝ), (a, (0 : TR.Jet d)))))).congr fun q hq => ?_
  have hG' : HasFDerivAt G (fderiv ℝ G (q, j q)) (q, j q) :=
    ((hG.contDiffAt (hO.mem_nhds (hj q hq))).differentiableAt (by simp)).hasFDerivAt
  have hl : HasDerivAt
      (fun r : ℝ => ((q, (r • a, (j q).2)) : (ℝ × ℝ) × (P × TR.Jet d))) (0, (a, 0)) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) q).prodMk
      (((hasDerivAt_id (0 : ℝ)).smul_const a).prodMk (hasDerivAt_const (0 : ℝ) (j q).2))
  have h3 := hG'.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp [j])
  have hfun : ∀ r : ℝ, e.symm (r • e a) = r • a := fun r => by
    rw [← map_smul, e.symm_apply_apply]
  have h1 := TR.hasDerivAt_jetExpr_conjugate (Φ := Φ)
    (J := fun _ => member J Y h θ τ (trianglePoint q))
    (Y := fun _ s x => (h i.1 (trianglePoint q, τ) * (1 / (1 + θ i.1 i.2 ^ 2) / 2)) •
      fieldTerm Y h θ (trianglePoint q, τ) i.2 s x)
    (Jt := fun c _ => movedMember J Y h θ ![i] τ (e.symm c) (trianglePoint q))
    (a := e a) (u := u) (x := q) (ξ := ξ) (by
      simp only [hfun]
      refine (H.hasDerivAt_coefficients_movedMember θ τ ![i] (trianglePoint q) (u q) q.1
        a).congr_deriv ?_
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
      rfl)
    (hΦ q hq)
    ((hsm.contDiffAt (isOpen_openStrip.mem_nhds hq)).differentiableAt (by simp))
    (eventually_of_mem (isOpen_openStrip.mem_nhds hq) hu)
  have h4 := h3.unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun r => by
    simp only [Function.comp_apply, G, TR.jetExpr, TR.chartLead, TR.chartZero, triangleLead,
      triangleZero, hfun]
    rfl))
  simp only [Fin.sum_univ_one] at h4
  refine Eq.symm (h4.trans ?_)
  refine (congrArg (fun w => e a 0 • w) (FloerAnalysis.chartPerturbation_smul
    (Y := fieldTerm Y h θ (trianglePoint q, τ) i.2) _)).trans ?_
  rw [show e a 0 = 1 by
    show (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = 1
    simp, one_smul]

/-- A non-constant triangle of a member at a time between zero and one moves, off the ends and
with values where the fields span, on a non-empty open set of the strip. -/
theorem exists_isOpen_moving (hT : 0 < T) (hO : torus a₁ ⊆ O)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsSmoothTriangle (torus a₁) (torus a₂) (torus a₃) (member J Y h θ τ) x y v u)
    (hne : ∃ z z', u z ≠ u z') :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ openStrip ∧ ∀ q ∈ U,
      trianglePoint q ∈ ball (0 : ℂ) 1 ∩ offEnds T ∧ stripForm u q ∈ O ∧
        flatDeriv (E := Fin d → ℂ) (stripForm u) q (0, 1) ≠ 0 := by
  obtain ⟨hW, hsm, heq⟩ := hu
  obtain ⟨hJs, hJn, -⟩ := H.isTriangleFamily_member θ τ
  have hballP : ball (0 : ℂ) 1 ⊆ puncturedTriangle := fun z hz =>
    ⟨ball_subset_closedBall hz, fun h => by rcases h with rfl | rfl | rfl <;> simp at hz⟩
  have hJs' := hJs.mono (prod_mono hballP Subset.rfl)
  have hsq : ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace S d)
      (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      member J Y h θ τ z q (member J Y h θ τ z q w) = -w := fun z hz =>
    (hJn z (hballP hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  have hf := hsm.mono hballP
  have h1 : diskExtension u 1 ∉ Oᶜ := by
    have hmem : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    rw [show diskExtension u 1 = u ⟨1, hmem⟩ by simp [diskExtension]]
    exact fun h => h (hO (hW.2.2.2.1 ⟨1, hmem⟩ (by simp) (by simp)))
  have hne' := exists_ne_on_ball hne
  obtain ⟨z, hz, hzC, -, hzT⟩ := exists_free_point hJs' hsq hf StripDisc.continuousOn_diskExtension
    heq hne' hT H.isOpen.isClosed_compl h1
  obtain ⟨U, hUo, hUne, hUS, hUp⟩ := exists_free_open hJs' hsq hf heq hne'
    (O := ball (0 : ℂ) 1 ∩ offEnds T ∩ diskExtension u ⁻¹' O)
    ((hf.continuousOn.mono inter_subset_left).isOpen_inter_preimage
      (isOpen_ball.inter (isOpen_offEnds T)) H.isOpen)
    ⟨z, ⟨hz, hzT⟩, not_not.1 hzC⟩ fun w hw => hw.1.1
  rw [← stripForm_eq_cornerForm u] at hUp
  exact ⟨U, hUo, hUne, hUS, fun q hq => ⟨(hUp q hq).1.1, (hUp q hq).1.2, (hUp q hq).2⟩⟩

/-- At a point off the ends of a time between zero and one, the perturbation term of a field is
continuous. -/
theorem continuousAt_chartPerturbation
    (hcoef : HasTriangleCoefficients a₁ a₂ a₃ B V g Jab Jbc Jac T)
    (hc : IsTriangleChart (torus a₁) (torus a₂) (torus a₃) x y v Φ Ψ V₀ W₀ ρ R)
    {u : ℝ × ℝ → SymmetricProductSpace S d} {ξ : ℝ × ℝ → Fin d → ℂ}
    (hsm : ContDiffOn ℝ ∞ ξ openStrip) (hρ : ∀ q ∈ openStrip, ξ q ∈ ball 0 ρ)
    (hu : ∀ q ∈ openStrip, Φ (q, ξ q) = u q) {z : ℝ × ℝ} (hz : z ∈ openStrip)
    (hzT : (trianglePoint z, τ) ∈ support T) (j : Fin m) :
    ContinuousAt (fun q => chartPerturbation Φ (fun _ => member J Y h θ τ (trianglePoint q))
      (fieldTerm Y h θ (trianglePoint q, τ) j) u ξ q) z := by
  obtain ⟨k, -, hk⟩ := H.bumps.exists_mem _ hzT univ univ_mem
  set κ : ℝ := 1 / (1 + θ k j ^ 2) / 2
  have hκ : κ ≠ 0 :=
    (div_pos (div_pos one_pos (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))) two_pos).ne'
  have h1 := (H.continuousOn_column θ τ hcoef hc hsm hρ hu (k, j)).continuousAt
    (isOpen_openStrip.mem_nhds hz)
  have hb : ContinuousAt (fun q : ℝ × ℝ => h k (trianglePoint q, τ)) z := by
    have hre : ((z.1 : ℂ) + z.2 * Complex.I).re ∈ Ioo (0 : ℝ) 1 := by rw [re_coord]; exact hz.1
    have ht : ContinuousAt trianglePoint z :=
      ContinuousAt.comp (x := z) (f := fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * Complex.I)
        (StripDisc.contDiffAt_stripMap (n := 0)
          (exp_pi_I_mul_add_I_ne_zero hre.1.le hre.2.le)).continuousAt
        (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * Complex.I).continuousAt
    exact (H.bumps.contDiff k).continuous.continuousAt.comp (ht.prodMk continuousAt_const)
  have h2 : ContinuousAt (fun q => (h k (trianglePoint q, τ) * κ)⁻¹) z :=
    (hb.mul continuousAt_const).inv₀ (mul_ne_zero hk.ne' hκ)
  refine (h2.smul h1).congr ?_
  filter_upwards [hb.eventually_ne hk.ne'] with q hq
  exact inv_smul_smul₀ (mul_ne_zero hq hκ) _

variable {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {ξ : PuncturedSections d isSpaced_zero p}

/-- A functional that annihilates the range of the linearised equation and all the columns is
zero. -/
theorem eq_zero_of_columns (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef : HasTriangleCoefficients a₁ a₂ a₃ B V g Jab Jbc Jac T) (hT : 0 < T)
    (hO : torus a₁ ⊆ O) (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hu : IsSmoothTriangle (torus a₁) (torus a₂) (torus a₃) (member J Y h θ τ) x y v u)
    (hne : ∃ z z', u z ≠ u z')
    (hc : IsTriangleChart (torus a₁) (torus a₂) (torus a₃) x y v Φ Ψ V₀ W₀ ρ R)
    (hsec : IsTriangleSection Φ ρ (Punctured.rep ξ) u)
    {col : ℕ × Fin m → Lp (Fin d → ℂ) p (puncturedMeasure {0})}
    (hcol : ∀ i : ℕ × Fin m, col i =ᵐ[puncturedMeasure {0}] fun q =>
      (h i.1 (trianglePoint q, τ) * (1 / (1 + θ i.1 i.2 ^ 2) / 2)) • Punctured.scale {0} q •
        chartPerturbation Φ (fun _ => member J Y h θ τ (trianglePoint q))
          (fieldTerm Y h θ (trianglePoint q, τ) i.2) (stripForm u) (Punctured.rep ξ) q)
    {l : Lp (Fin d → ℂ) p (puncturedMeasure {0}) →L[ℝ] ℝ}
    (hl : ∀ g ∈ ((fderiv ℝ (puncturedMap
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h θ τ)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => member J Y h θ τ)) (0, ξ)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
        (PuncturedSections d isSpaced_zero p))).range, l g = 0)
    (hlcol : ∀ i, l (col i) = 0) : l = 0 := by
  classical
  set P₀ := EuclideanSpace ℝ (Fin 0)
  have hballP : ball (0 : ℂ) 1 ⊆ puncturedTriangle := fun z hz =>
    ⟨ball_subset_closedBall hz, fun h => by rcases h with rfl | rfl | rfl <;> simp at hz⟩
  have hs := contMDiffOn_stripForm_openStrip (hu.2.1.mono hballP)
  have hξ := hc.contDiffOn_rep hsec hs
  obtain ⟨r, hr, hb⟩ := hsec.exists_norm_le
  have hρ : ∀ q ∈ openStrip, Punctured.rep ξ q ∈ ball (0 : Fin d → ℂ) ρ := fun q _ =>
    mem_ball_zero_iff.2 ((hb q).trans_lt hr)
  have huq : ∀ q ∈ openStrip, Φ (q, Punctured.rep ξ q) = stripForm u q := fun q hq =>
    (hsec.2 q (openStrip_subset_triangleStrip hq)).symm
  obtain ⟨R', hab⟩ :=
    hcoef.exists_const hc ⟨member J Y h θ τ, H.isTriangleFamily_member θ τ⟩ 0
  have hdom : ((0 : P₀), ξ) ∈ puncturedDomain (p := p) (univ : Set P₀) ρ :=
    ⟨mem_univ _, r, hr, hb⟩
  obtain ⟨Bop, hB, hker⟩ := Punctured.exists_testOperator hp' hab (mem_univ _) hξ hρ
    fun w => Punctured.fderiv_puncturedMap_ae hp hp' hab hdom w
  have hlead : ContDiffOn ℝ 1
      (fun q => triangleLead Φ (fun _ : P₀ => member J Y h θ τ) q (0, Punctured.rep ξ q))
      openStrip :=
    (hab.contDiffOn_lead.comp (contDiffOn_id.prodMk (contDiffOn_const.prodMk hξ))
      fun q hq => ⟨Punctured.openStrip_subset_puncturedStrip hq, mem_univ _, hρ q hq⟩).of_le
        (by simp)
  obtain ⟨M, hMd, hM⟩ : ∃ M : Lp (Fin d → ℂ) p (volume.restrict HeegaardFloer.strip) →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure {0}),
      DenseRange M ∧ ∀ g, M g =ᵐ[puncturedMeasure {0}] fun x => Punctured.scale {0} x • g x :=
    exists_scaleMul (measurable_puncturedDensity _) (one_le_puncturedDensity _) hp.le hp'
  have hac : puncturedMeasure ({0} : Finset ℝ) ≪ volume.restrict HeegaardFloer.strip :=
    withDensity_absolutelyContinuous _ _
  suffices h0 : l.comp M = 0 by
    refine ContinuousLinearMap.ext fun η => ?_
    exact hMd.induction_on η (isClosed_eq l.continuous continuous_zero)
      fun g => DFunLike.congr_fun h0 g
  obtain ⟨U, hUo, hUne, hUs, hU⟩ := H.exists_isOpen_moving θ τ hT hO hu hne
  refine eq_zero_of_cokernel hp.le hp' hlead
    (fun q hq w => hab.sq_lead q (Punctured.openStrip_subset_puncturedStrip hq)
      ((0 : P₀), Punctured.rep ξ q) ⟨mem_univ _, hρ q hq⟩ w) hB (fun f hf hfc hfs hm => ?_)
    ⟨U, hUo, hUne, hUs, fun z hz w₀ => ?_⟩
  · have hae : (M (hm.toLp _) : ℝ × ℝ → Fin d → ℂ) =ᵐ[puncturedMeasure {0}] fun q =>
        Punctured.scale {0} q • (fderiv ℝ f q (1, 0) +
          triangleLead Φ (fun _ : P₀ => member J Y h θ τ) q (0, Punctured.rep ξ q)
            (fderiv ℝ f q (0, 1)) + Bop q (f q)) := by
      filter_upwards [hM (hm.toLp _), hac.ae_le hm.coeFn_toLp] with q h₁ h₂
      rw [h₁, h₂]
    have hm' := (Lp.memLp (M (hm.toLp _))).ae_eq hae
    rw [ContinuousLinearMap.comp_apply,
      show M (hm.toLp _) = hm'.toLp _ from Lp.ext (hae.trans hm'.coeFn_toLp.symm)]
    exact hl _ (hker f hf hfc hfs hm')
  obtain ⟨hzT, hzO, hzt⟩ := hU z hz
  have hzS : (trianglePoint z, τ) ∈ support T := ⟨hzT, hτ⟩
  obtain ⟨α, hα⟩ := exists_sum_chartPerturbation_eq_of_span (Φ := Φ)
    (P := fun _ => member J Y h θ τ (trianglePoint z))
    (M := fun _ => conjugator Y (series h θ (trianglePoint z, τ)))
    (Z := fun j _ => Y j 0) (u := stripForm u) (ξ := Punctured.rep ξ) (z := z)
    (hc.isInvertible _ (hc.rep_mem_source hsec (hUs hz)).2)
    (fun w => ((H.isTriangleFamily_member θ τ).2.1 _ (hballP hzT.1)).1.2.1.1 0
      ⟨le_rfl, zero_le_one⟩ _ w)
    (H.isInvertible_series θ _ _) (H.span _ hzO) hzt w₀
  let G : Fin m → ℝ × ℝ → Fin d → ℂ := fun j q => chartPerturbation Φ
    (fun _ => member J Y h θ τ (trianglePoint q))
    (fieldTerm Y h θ (trianglePoint q, τ) j) (stripForm u) (Punctured.rep ξ) q
  let w : ℝ × ℝ → Fin d → ℂ := fun q => ∑ j, α j • G j q
  refine ⟨w, tendsto_finsetSum _ fun j _ => ((H.continuousAt_chartPerturbation θ τ hcoef hc hξ hρ
    huq (hUs hz) hzS j).const_smul (α j)), hα, fun W₁ hW₁ => ?_⟩
  obtain ⟨N, hN, K, hKc, hKW, hKN⟩ := exists_nhds_disc_support (hUs hz) hW₁
  obtain ⟨k, hksub, hkz⟩ := H.bumps.exists_mem _ hzS (N ×ˢ univ)
    (prod_mem_nhds hN univ_mem)
  set b : ℝ × ℝ → ℝ := fun q => if q ∈ openStrip then h k (trianglePoint q, τ) else 0 with hbdef
  have hbK : ∀ q, b q ≠ 0 → q ∈ K := fun q hq => by
    simp only [hbdef] at hq
    split_ifs at hq with hqS
    · exact hKN q hqS (hksub (subset_tsupport _ hq)).1
    · exact absurd rfl hq
  have hbts : tsupport b ⊆ K := closure_minimal hbK hKc.isClosed
  set κ : Fin m → ℝ := fun j => 1 / (1 + θ k j ^ 2) / 2
  have hκ : ∀ j, κ j ≠ 0 := fun j =>
    (div_pos (div_pos one_pos (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))) two_pos).ne'
  have hrw : ∀ q ∈ openStrip,
      b q • w q = ∑ j, (α j / κ j) • ((h k (trianglePoint q, τ) * κ j) • G j q) := fun q hq => by
    simp only [hbdef, if_pos hq, w, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    field_simp [hκ j]
  have hts : tsupport (fun q => b q • w q) ⊆ tsupport b := tsupport_smul_subset_left _ _
  refine ⟨b, fun q => ?_, ?_, continuous_of_tsupport fun q hq => ?_,
    HasCompactSupport.intro hKc fun q hq => ?_, hts.trans (hbts.trans fun q hq => (hKW hq).1),
    fun hm => ?_⟩
  · simp only [hbdef]
    split_ifs
    exacts [H.bumps.nonneg k _, le_rfl]
  · simp only [hbdef, if_pos (hUs hz)]
    exact hkz
  · have hq' := (hKW (hbts (hts hq))).2
    refine ContinuousAt.congr
      (f := fun q => ∑ j, (α j / κ j) • ((h k (trianglePoint q, τ) * κ j) • G j q)) ?_
      (eventually_of_mem (isOpen_openStrip.mem_nhds hq') fun q hq => (hrw q hq).symm)
    exact tendsto_finsetSum _ fun j _ =>
      (((H.continuousOn_column θ τ hcoef hc hξ hρ huq (k, j)).continuousAt
        (isOpen_openStrip.mem_nhds hq')).tendsto.const_smul (α j / κ j))
  · rw [show b q = 0 from by_contra fun hb => hq (hbK q hb), zero_smul]
  · have hMeq : M (hm.toLp _) = ∑ j, (α j / κ j) • col (k, j) := by
      refine Lp.ext ?_
      have hae := fun j => (Lp.coeFn_smul (α j / κ j) (col (k, j))).trans
        ((hcol (k, j)).const_smul (α j / κ j))
      filter_upwards [hM (hm.toLp _), hac.ae_le hm.coeFn_toLp, ae_all_iff.2 hae,
        Lp.coeFn_finsetSum Finset.univ fun j => (α j / κ j) • col (k, j),
        Punctured.ae_mem_interior ({0} : Finset ℝ)] with q h₁ h₂ h₃ h₄ hqi
      have hq : q ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ hqi
      rw [h₁, h₂, hrw q hq, h₄, Finset.smul_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h₃ j]
      simp only [Pi.smul_apply, G, smul_comm (Punctured.scale {0} q)]
      rfl
    rw [ContinuousLinearMap.comp_apply, hMeq, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, hlcol, smul_zero]

/-- **Finitely many parameters make the equation onto.**  At a non-constant triangle of a member
at a time between zero and one with Fredholm linearisation there are finitely many places such
that the derivative in the parameters and the section is onto whenever these are moved. -/
theorem exists_finset_surjective_fderiv (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef : HasTriangleCoefficients a₁ a₂ a₃ B V g Jab Jbc Jac T)
    (hfred : HasTriangleFredholm a₁ a₂ a₃ B V g Jab Jbc Jac T p) (hT : 0 < T)
    (hO : torus a₁ ⊆ O) (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hu : IsSmoothTriangle (torus a₁) (torus a₂) (torus a₃) (member J Y h θ τ) x y v u)
    (hne : ∃ z z', u z ≠ u z')
    (hc : IsTriangleChart (torus a₁) (torus a₂) (torus a₃) x y v Φ Ψ V₀ W₀ ρ R)
    (hsec : IsTriangleSection Φ ρ (Punctured.rep ξ) u) :
    ∃ Ys : Finset (ℕ × Fin m), ∀ (n : ℕ) (ys : Fin n → ℕ × Fin m), ↑Ys ⊆ range ys →
      Function.Surjective (fderiv ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
        (triangleLead Φ (movedMember J Y h θ ys τ)) (triangleZero Φ (movedMember J Y h θ ys τ)))
        (0, ξ)) := by
  classical
  have hballP : ball (0 : ℂ) 1 ⊆ puncturedTriangle := fun z hz =>
    ⟨ball_subset_closedBall hz, fun h => by rcases h with rfl | rfl | rfl <;> simp at hz⟩
  have hξ := hc.contDiffOn_rep hsec (contMDiffOn_stripForm_openStrip (hu.2.1.mono hballP))
  have huq : ∀ q ∈ openStrip, Φ (q, Punctured.rep ξ q) = stripForm u q := fun q hq =>
    (hsec.2 q (openStrip_subset_triangleStrip hq)).symm
  have hrep := hsec.exists_norm_le
  set col : ℕ × Fin m → Lp (Fin d → ℂ) p (puncturedMeasure {0}) := fun i =>
    fderiv ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
      (triangleLead Φ (movedMember J Y h θ ![i] τ)) (triangleZero Φ (movedMember J Y h θ ![i] τ)))
      (0, ξ) (EuclideanSpace.single 0 1, 0)
  have hcol : ∀ i : ℕ × Fin m, col i =ᵐ[puncturedMeasure {0}] fun q =>
      (h i.1 (trianglePoint q, τ) * (1 / (1 + θ i.1 i.2 ^ 2) / 2)) • Punctured.scale {0} q •
        chartPerturbation Φ (fun _ => member J Y h θ τ (trianglePoint q))
          (fieldTerm Y h θ (trianglePoint q, τ) i.2) (stripForm u) (Punctured.rep ξ) q := fun i =>
    (H.fderiv_puncturedMap_moved θ τ hp hp' hcoef hc ![i] hrep hξ huq _).trans
      (Eventually.of_forall fun q => by simp)
  have hF := hfred ⟨member J Y h θ τ, H.isTriangleFamily_member θ τ⟩ x y v u hu Φ Ψ V₀ W₀ ρ R hc ξ
    hsec
  obtain ⟨k, i, hi⟩ := exists_finite_augmentation hF.isClosed_range hF.finite_coker col
    fun l hl hlcol => H.eq_zero_of_columns θ τ hp hp' hcoef hT hO hτ hu hne hc hsec hcol hl hlcol
  refine ⟨Finset.univ.image i, fun n ys hy η => ?_⟩
  have hj : ∀ a, ∃ b, ys b = i a := fun a =>
    hy (Finset.mem_coe.2 (Finset.mem_image_of_mem i (Finset.mem_univ a)))
  choose b hbi using hj
  set Ty := fderiv ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
    (triangleLead Φ (movedMember J Y h θ ys τ)) (triangleZero Φ (movedMember J Y h θ ys τ)))
    (0, ξ) with hTy
  have hcolumn : ∀ a, Ty (EuclideanSpace.single (b a) 1, 0) = col (i a) := fun a =>
    Lp.ext ((H.fderiv_puncturedMap_moved θ τ hp hp' hcoef hc ys hrep hξ huq _).trans
      (EventuallyEq.trans (Eventually.of_forall fun q => by simp [← hbi a]) (hcol (i a)).symm))
  obtain ⟨R₁, hab⟩ := H.exists_isPuncturedCoeff_movedMember θ τ hcoef hc ys
  have hdom : ((0 : EuclideanSpace ℝ (Fin n)), ξ) ∈ puncturedDomain (p := p) univ ρ :=
    ⟨mem_univ _, hrep⟩
  have hdom₀ : ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈ puncturedDomain (p := p) univ ρ :=
    ⟨mem_univ _, hrep⟩
  obtain ⟨R₀, hab₀⟩ :=
    hcoef.exists_const hc ⟨member J Y h θ τ, H.isTriangleFamily_member θ τ⟩ 0
  have hd : DifferentiableAt ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
      (triangleLead Φ (movedMember J Y h θ ys τ)) (triangleZero Φ (movedMember J Y h θ ys τ)))
      (0, ξ) :=
    ((Punctured.contDiffOn_puncturedMap hp hp' hab).contDiffAt
      ((Punctured.isOpen_puncturedDomain hp hp' hab.isOpen ρ).mem_nhds hdom)).differentiableAt
        (by simp)
  have hd₀ : DifferentiableAt ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => movedMember J Y h θ ys τ 0)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => movedMember J Y h θ ys τ 0))
      ((0 : EuclideanSpace ℝ (Fin 0)), ξ) := by
    rw [movedMember_zero]
    exact ((Punctured.contDiffOn_puncturedMap hp hp' hab₀).contDiffAt
      ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds hdom₀)).differentiableAt
        (by simp)
  have hslice := fderiv_puncturedMap_const Φ (movedMember J Y h θ ys τ) 0
    (0 : EuclideanSpace ℝ (Fin 0)) ξ hd hd₀
  rw [movedMember_zero] at hslice
  obtain ⟨g, ⟨ξ', hξ'⟩, cs, hcs⟩ := hi η
  refine ⟨(∑ a, cs a • EuclideanSpace.single (b a) (1 : ℝ), ξ'), ?_⟩
  have hsplit : ((∑ a, cs a • EuclideanSpace.single (b a) (1 : ℝ), ξ') :
      EuclideanSpace ℝ (Fin n) × PuncturedSections d isSpaced_zero p) =
      (0, ξ') + ∑ a, cs a •
        (EuclideanSpace.single (b a) (1 : ℝ), (0 : PuncturedSections d isSpaced_zero p)) := by
    simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  rw [hsplit, map_add, map_sum, ← hcs]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun a _ => by rw [map_smul, hcolumn a])
  rw [← hξ']
  exact (DFunLike.congr_fun hslice ξ').symm

end IsPerturbation

end TriangleHomotopy

end FloerAnalysis
