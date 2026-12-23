/-
Operators of order one that are numbers at the local holomorphic sections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherNotions.OperatorForm.Order

/-!
# Operators that are numbers at the local holomorphic sections

An operator of order one on the smooth sections of a power of the prequantum line bundle which is a
number at the local holomorphic sections is the sum of this number and of the covariant derivative
along a vector field of type `(0, 1)`, which kills these sections.

## Main results

* `HitchinSingular.exists_field_of_order_one`: the operators of order one.
* `HitchinSingular.exists_antiholomorphic_field`: those that are numbers at the local holomorphic
  sections.
* `HitchinSingular.exists_antiholomorphic_field_iff`: pairs of operators that differ by them.
-/

open Filter FurtherTheory.Faithful FlatConnection FurtherNotions.OperatorForm QuantumRep.SUn
open Disproofs
open scoped ContDiff Manifold MatrixGroups Topology

noncomputable section

namespace HitchinSingular

/-- The covariant derivative along a vector of type `(0, 1)` vanishes where the section is
holomorphic. -/
theorem covField_eq_zero {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h} {Z : Q.ComplexField}
    {s : Q.CircleBundle → ℂ} {p : Q.CircleBundle} (hs : Q.IsHolomorphicAt h hh k s p)
    (hZ : Z.im (Q.projIrr p) = Q.complexStructure h hh (Q.projIrr p) (Z.re (Q.projIrr p))) :
    Q.covField k Z s p = 0 := by
  have h1 : Q.covAlong k s p (Z.im (Q.projIrr p)) =
      Complex.I * Q.covAlong k s p (Z.re (Q.projIrr p)) := by
    rw [hZ]
    exact hs _ _ ((Function.surjInv_eq (Q.surjective_mfderiv_proj p) _).trans
      (congrArg _ (Function.surjInv_eq (Q.surjective_mfderiv_proj p) _).symm))
  rw [QuantumModuli.covField, h1, ← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel]

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+} {r : ℕ}
  {H : Fin r → irreducibleModuli g n d → ℝ}
  {V Y : Fin r → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : Fin r → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  (hF : letI := Q.charted; letI := Q.isManifold;
    IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H V Y W)
  {D : (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)}
  (hDS : ∀ s ∈ Q.smoothSections k, D s ∈ Q.smoothSections k)
  (hD : ∀ s ∈ Q.smoothSections k, ∀ f, Q.IsSmoothFunction f → ∀ p, f (Q.projIrr p) = 0 →
    D (fun q => (f (Q.projIrr q) ^ 2 : ℝ) * s q) p = 0)

include hF hDS hD

/-- **Operators of order one** on the smooth sections are sums `∇_Z + c` for complex vector fields
`Z` and functions `c`. -/
theorem exists_field_of_order_one : ∃ (Z : Q.ComplexField) (c : irreducibleModuli g n d → ℂ),
    ∀ s ∈ Q.smoothSections k, ∀ p, D s p = Q.covField k Z s p + c (Q.projIrr p) * s p := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  let := sectionModule Q k
  have := isScalarTower_sections (Q := Q) (k := k)
  have := smulCommClass_sections (Q := Q) (k := k)
  have hprod : ∀ p (f f' : C^∞⟮𝓡 (moduliDim g n), irreducibleModuli g n d; ℝ⟯),
      f (Q.projIrr p) = 0 → f' (Q.projIrr p) = 0 → ∀ s : Q.smoothSections k,
        D (f • f' • s).1 p = 0 := fun p f f' hf hf' s => by
    have h1 := hD s.1 s.2 (fun m => f m + f' m) (f.contMDiff.add f'.contMDiff) p
      (by rw [hf, hf', add_zero])
    have h2 := hD s.1 s.2 (fun m => f m - f' m) (f.contMDiff.sub f'.contMDiff) p
      (by rw [hf, hf', sub_zero])
    have h3 : (f • f' • s).1 = (4⁻¹ : ℂ) •
        ((fun q => (((f (Q.projIrr q) + f' (Q.projIrr q)) ^ 2 : ℝ) : ℂ) * s.1 q) -
          fun q => (((f (Q.projIrr q) - f' (Q.projIrr q)) ^ 2 : ℝ) : ℂ) * s.1 q) := by
      funext q
      change (f (Q.projIrr q) : ℂ) * (f' (Q.projIrr q) * s.1 q) = 4⁻¹ * (_ - _)
      push_cast
      ring
    rw [h3, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, h1, h2, sub_zero, smul_zero]
  let h : Fin r → C^∞⟮𝓡 (moduliDim g n), irreducibleModuli g n d; ℝ⟯ :=
    fun i => ⟨H i, hF.contMDiff_function i⟩
  let A : Fin r → C^∞⟮𝓡 (moduliDim g n), irreducibleModuli g n d; ℝ⟯ →
      C^∞⟮𝓡 (moduliDim g n), irreducibleModuli g n d; ℝ⟯ := fun i f =>
    ⟨fun m => mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ) f m (Y i m),
      contMDiff_mfderiv_apply f.contMDiff (hF.contMDiff_dual i)⟩
  let N : Fin r → Q.smoothSections k →ₗ[ℂ] Q.smoothSections k := fun i =>
    { toFun := fun s => ⟨fun p => Q.covAlong k s.1 p (Y i (Q.projIrr p)),
        QuantumModuli.covAlong_mem hF (hF.contMDiff_dual i) s.2⟩
      map_add' := fun s s' => Subtype.ext (funext fun p => QuantumModuli.covAlong_add s.2 s'.2 p _)
      map_smul' := fun a s => Subtype.ext (funext fun p => QuantumModuli.covAlong_smul s.2 a p _) }
  obtain ⟨b, c, hb, -, hbc⟩ := exists_eq_sum_of_order_one (h := h) (V := A) (N := N)
    (π := Q.projIrr) (ev := fun p => LinearMap.proj p ∘ₗ (Q.smoothSections k).subtype)
    (fun m f => ContinuousLinearMap.ext fun v => by
      have h1 := congrArg (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) f m) (hF.sum_smul_dual m v)
      simp only [map_sum, map_smul, smul_eq_mul] at h1
      refine h1.symm.trans (Eq.trans ?_ (sum_apply _ _ _).symm)
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
    (fun i f s => Subtype.ext (funext fun p => by
      have h1 : dComplex (𝓡 (moduliDim g n)) (fun m => (f m : ℂ)) (Q.projIrr p)
          (Y i (Q.projIrr p)) = (A i f (Q.projIrr p) : ℂ) :=
        fieldDeriv_clm_comp Complex.ofRealCLM (Y i) (f.contMDiff.mdifferentiableAt (by simp))
      exact (QuantumModuli.covAlong_mul (Complex.ofRealCLM.contMDiff.comp f.contMDiff) s.2 p
        _).trans (congrArg (· * s.1 p + _) h1))) (fun p f s => rfl)
    (fun D hD => exists_multiplier hD) (D := D.restrict hDS) hprod
  obtain ⟨Z, hZ⟩ := exists_complexField (k := k) hF hb
  exact ⟨Z, c, fun s hs p => (hbc p ⟨s, hs⟩).trans (by rw [hZ s hs]; rfl)⟩

/-- **Operators of order one that are numbers at the local holomorphic sections** are sums
`a + ∇_Z` for numbers `a` and vector fields `Z` of type `(0, 1)`. -/
theorem exists_antiholomorphic_field {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {hh : IsTeichmullerPoint h} {a : ℂ}
    (ha : ∀ O, IsOpen O → ∀ s ∈ holomorphicOn Q k h hh O, ∀ p ∈ O, D s p = a * s p) :
    ∃ Z : Q.ComplexField, (∀ m, Z.im m = Q.complexStructure h hh m (Z.re m)) ∧
      ∀ s ∈ Q.smoothSections k, ∀ p, D s p = a * s p + Q.covField k Z s p := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  obtain ⟨Z, c, hZ⟩ := exists_field_of_order_one hF hDS hD
  have hJ := (hasHolomorphicFamilies_charted
    Q.toPrequantumModuli).hasHolomorphicCoordinates.hasHolomorphicFunctionsAt hh
  have hlin := isLinearMap_complexStructure (Q := Q) hh
  have hJJ : ∀ m v, Q.complexStructure h hh m (Q.complexStructure h hh m v) = -v := fun m v =>
    (Q.complexStructureData h hh m).2.1 v
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  have key : ∀ m, Z.im m = Q.complexStructure h hh m (Z.re m) ∧ c m = a := fun m => by
    obtain ⟨e, he, hev⟩ := exists_frame Q h hh k m
    obtain ⟨p, rfl⟩ := surjective_projIrr Q m
    obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 (eventually_comap.1 hev)
    have he0 : e p ≠ 0 := (hO _ hpO p rfl).1
    have h1 : Z.re (Q.projIrr p) +
        Q.complexStructure h hh (Q.projIrr p) (Z.im (Q.projIrr p)) = 0 := by
      by_contra hne
      obtain ⟨f, hf, hfv⟩ := hJ _ _ hne
      obtain ⟨f', hf', hff'⟩ := exists_mem_vanishingFunctions (f := fun x => f x - f (Q.projIrr p))
        (hf.mono fun x hx => hx.sub (.const _)) (sub_self _)
      have hd : dComplex (𝓡 (moduliDim g n)) f' (Q.projIrr p) =
          dComplex (𝓡 (moduliDim g n)) f (Q.projIrr p) := by
        rw [dComplex_congr hff']
        simp only [sub_eq_add_neg]
        rw [dComplex_add hf.self_of_nhds.1 contMDiffAt_const, dComplex_const, add_zero]
      obtain ⟨O', hO', hOo', hpO'⟩ := eventually_nhds_iff.1 hf'.2.1
      have hs : (fun q => f' (Q.projIrr q) * e q) ∈ Q.smoothSections k :=
        complex_mul_mem_smoothSections Q hf'.1 he
      have h2 := ha _ ((hOo.inter hOo').preimage hπ.continuous) _ ⟨hs, fun q hq =>
        (isHolomorphicSectionAt_mul_iff Q.θ k ((hπ q).mdifferentiableAt (by simp))
          (Q.surjective_mfderiv_proj q) (hf'.1 _) ((he.1 q).mdifferentiableAt (by simp))
          (hO _ hq.1 q rfl).1 (hO _ hq.1 q rfl).2).2 (hO' _ hq.2)⟩ p ⟨hpO, hpO'⟩
      rw [hZ _ hs, QuantumModuli.covField_mul hf'.1 he, hf'.2.2, zero_mul, zero_mul, mul_zero,
        mul_zero, add_zero, add_zero, ← hf'.2.1.self_of_nhds.2, ← map_add, hd] at h2
      exact hfv ((mul_eq_zero.1 h2).resolve_right he0)
    have h2 : Z.im (Q.projIrr p) =
        Q.complexStructure h hh (Q.projIrr p) (Z.re (Q.projIrr p)) := by
      rw [eq_neg_of_add_eq_zero_left h1, (hlin _).map_neg, hJJ, neg_neg]
    have h3 := ha _ (hOo.preimage hπ.continuous) e ⟨he, fun q hq => (hO _ hq q rfl).2⟩ p hpO
    rw [hZ e he, covField_eq_zero (hO _ hpO p rfl).2 h2, zero_add] at h3
    exact ⟨h2, mul_right_cancel₀ he0 h3⟩
  exact ⟨Z, fun m => (key m).1, fun s hs p => by rw [hZ s hs, (key _).2, add_comm]⟩

omit hDS hD in
/-- Two operators with one second order part agree up to a number at the local holomorphic sections
exactly if they differ by this number and by the covariant derivative along a vector field of type
`(0, 1)`. -/
theorem exists_antiholomorphic_field_iff {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {hh : IsTeichmullerPoint h} {L L' : (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)}
    (hL : ∀ s ∈ Q.smoothSections k, L s ∈ Q.smoothSections k)
    (hL' : ∀ s ∈ Q.smoothSections k, L' s ∈ Q.smoothSections k) :
    ((∃ a : ℂ, ∀ O, IsOpen O → ∀ s ∈ holomorphicOn Q k h hh O, ∀ p ∈ O,
        L' s p = L s p + a * s p) ∧
      ∀ s ∈ Q.smoothSections k, ∀ f, Q.IsSmoothFunction f → ∀ p, f (Q.projIrr p) = 0 →
        L' (fun q => (f (Q.projIrr q) ^ 2 : ℝ) * s q) p =
          L (fun q => (f (Q.projIrr q) ^ 2 : ℝ) * s q) p) ↔
    ∃ (a : ℂ) (Z : Q.ComplexField), (∀ m, Z.im m = Q.complexStructure h hh m (Z.re m)) ∧
      ∀ s ∈ Q.smoothSections k, ∀ p, L' s p = L s p + a * s p + Q.covField k Z s p := by
  refine ⟨fun ⟨⟨a, ha⟩, h2⟩ => ?_, fun ⟨a, Z, hZ, h⟩ => ⟨⟨a, fun O _ s hs p hp => ?_⟩,
    fun s hs f hf p hp => ?_⟩⟩
  · obtain ⟨Z, hZ, hZs⟩ := exists_antiholomorphic_field (k := k) (hh := hh) (a := a) hF
      (D := L' - L) (fun s hs => sub_mem (hL' s hs) (hL s hs))
      (fun s hs f hf p hp => sub_eq_zero.2 (h2 s hs f hf p hp))
      (fun O hO s hs p hp => sub_eq_iff_eq_add'.2 (ha O hO s hs p hp))
    exact ⟨a, Z, hZ, fun s hs p => by
      rw [add_assoc, ← hZs s hs, LinearMap.sub_apply, Pi.sub_apply, add_sub_cancel]⟩
  · rw [h s hs.1, covField_eq_zero (hs.2 p hp) (hZ _), add_zero]
  · let := Q.charted
    have hf' : ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ fun m => (f m : ℂ) :=
      Complex.ofRealCLM.contMDiff.comp hf
    have h1 := complex_mul_mem_smoothSections Q hf' hs
    have h3 : (fun q => ((f (Q.projIrr q) ^ 2 : ℝ) : ℂ) * s q) =
        fun q => (f (Q.projIrr q) : ℂ) * (f (Q.projIrr q) * s q) := funext fun q => by
      push_cast
      ring
    rw [h3, h _ (complex_mul_mem_smoothSections Q hf' h1),
      QuantumModuli.covField_mul_eq_zero hf' h1 Z (by rw [hp, Complex.ofReal_zero])
        (by rw [hp, Complex.ofReal_zero, zero_mul]), hp, Complex.ofReal_zero, zero_mul, mul_zero,
      add_zero, add_zero]

end HitchinSingular

end
