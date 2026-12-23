import Canon.Algebra.Vertex.Wightman
import Canon.AlgebraicTopology.TQFT.SymmetryType.Minkowski.Sanity
import Canon.Lemmas.ComplementaryLemmas.FreeField.Cyclic
import Canon.Lemmas.ComplementaryLemmas.FreeField.Orientation
import Canon.Lemmas.ComplementaryLemmas.FreeField.Vacuum
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open Complex Minkowski Wightman
open scoped Matrix SchwartzMap InnerProductSpace ContDiff

namespace Minkowski.Sanity

/-- In dimension two the Minkowski form is `⟨x, x⟩ = x₀² - x₁²`. -/
lemma minkowskiForm_fin_two (x : Fin 2 → ℝ) :
    Lorentz.minkowskiForm 2 x = x 0 * x 0 - x 1 * x 1 := by
  simp [Lorentz.minkowskiForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two,
    sub_eq_add_neg]

/-- In dimension three the Minkowski form is `⟨x, x⟩ = x₀² - x₁² - x₂²`. -/
lemma minkowskiForm_fin_three (x : Fin 3 → ℝ) :
    Lorentz.minkowskiForm 3 x = x 0 * x 0 - x 1 * x 1 - x 2 * x 2 := by
  simp [Lorentz.minkowskiForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three,
    sub_eq_add_neg]

/-- In dimension two the complexified form is `⟨z, z⟩ = z₀² - z₁²` (complex bilinear). -/
lemma complexMinkowskiForm_fin_two (z : Fin 2 → ℂ) :
    Lorentz.complexMinkowskiForm 2 z = z 0 * z 0 - z 1 * z 1 := by
  simp [Lorentz.complexMinkowskiForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two,
    sub_eq_add_neg]

/-- In dimension three the complexified form is `⟨z, z⟩ = z₀² - z₁² - z₂²`. -/
lemma complexMinkowskiForm_fin_three (z : Fin 3 → ℂ) :
    Lorentz.complexMinkowskiForm 3 z = z 0 * z 0 - z 1 * z 1 - z 2 * z 2 := by
  simp [Lorentz.complexMinkowskiForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three,
    sub_eq_add_neg]

/-- The time unit vector `e₀` lies in the forward cone `V₊`. -/
lemma e0_mem_futureCone : (![1, 0, 0] : Fin 3 → ℝ) ∈ Lorentz.futureCone 3 := by
  refine ⟨by rw [minkowskiForm_fin_three]; norm_num [Matrix.cons_val_two], fun i hi => ?_⟩
  obtain rfl : i = 0 := Fin.ext hi
  norm_num

/-- A point lies in the backward tube exactly when its imaginary part lies in `-V₊`.
Catalogue: qt-def-backward-tube. -/
theorem mem_backwardTube_iff (n : ℕ) (ζ : Fin n → ℂ) :
    ζ ∈ backwardTube n ↔ (fun i => -(ζ i).im) ∈ Lorentz.futureCone n := by
  constructor
  · rintro ⟨ξ, η, hη, rfl⟩
    convert hη using 1
    funext i
    simp
  · intro h
    refine ⟨fun i => (ζ i).re, _, h, ?_⟩
    funext i
    apply Complex.ext <;> simp

/-- The point `-i e₀ = 0 - i e₀` lies in the backward tube `V - iV₊`.
Catalogue: qt-def-backward-tube. -/
theorem negI_mem_backwardTube : (![-I, 0, 0] : Fin 3 → ℂ) ∈ backwardTube 3 := by
  refine ⟨0, ![1, 0, 0], e0_mem_futureCone, ?_⟩
  funext i
  fin_cases i <;> simp

/-- The point `i e₀`, in the forward tube `V + iV₊`, is not in the backward tube.
Catalogue: qt-def-backward-tube. -/
theorem I_not_mem_backwardTube : (![I, 0, 0] : Fin 3 → ℂ) ∉ backwardTube 3 := by
  rintro ⟨ξ, η, ⟨-, hη⟩, h⟩
  have h0 := congrArg (fun z => (z 0).im) h
  have := hη 0 rfl
  simp at h0
  linarith

/-- The point `-i(e₀ + e₁)`, whose imaginary part is lightlike, is not in the (open) backward tube.
Catalogue: qt-def-backward-tube. -/
theorem lightlike_not_mem_backwardTube : (![-I, -I, 0] : Fin 3 → ℂ) ∉ backwardTube 3 := by
  rintro ⟨ξ, η, ⟨hq, -⟩, h⟩
  have h0 := congrArg (fun z => (z 0).im) h
  have h1 := congrArg (fun z => (z 1).im) h
  simp at h0 h1
  rw [minkowskiForm_fin_three, ← h0, ← h1] at hq
  nlinarith [mul_self_nonneg (η 2)]

/-- No real point lies in the backward tube.
Catalogue: qt-def-backward-tube. -/
theorem real_not_mem_backwardTube (n : ℕ) (ξ : Fin n → ℝ) :
    (fun i => (ξ i : ℂ)) ∉ backwardTube n := by
  rintro ⟨ξ', η, ⟨hq, -⟩, h⟩
  have hη : η = 0 := by
    funext i
    have := congrArg (fun z => (z i).im) h
    simpa using this
  subst hη
  simp at hq

/-- In dimension zero the backward tube is empty (there are no timelike vectors).
Catalogue: qt-def-backward-tube. -/
theorem backwardTube_zero : backwardTube 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro ζ ⟨ξ, η, ⟨hq, -⟩, -⟩
  rw [Subsingleton.elim η 0, map_zero] at hq
  exact lt_irrefl _ hq

/-- The backward tube is a cone: it is stable under multiplication by positive reals.
Catalogue: qt-def-backward-tube. -/
theorem smul_mem_backwardTube (n : ℕ) {t : ℝ} (ht : 0 < t) {ζ : Fin n → ℂ}
    (hζ : ζ ∈ backwardTube n) : (t : ℂ) • ζ ∈ backwardTube n := by
  obtain ⟨ξ, η, ⟨hq, h0⟩, rfl⟩ := hζ
  refine ⟨t • ξ, t • η, ⟨?_, fun i hi => ?_⟩, ?_⟩
  · rw [QuadraticMap.map_smul, smul_eq_mul]
    exact mul_pos (mul_pos ht ht) hq
  · simpa using mul_pos ht (h0 i hi)
  · funext i
    simp
    ring

/-- The backward tube `V - iV₊` is stable under real translations.
Catalogue: qt-def-backward-tube. -/
theorem add_real_mem_backwardTube (n : ℕ) (a : Fin n → ℝ) {ζ : Fin n → ℂ}
    (hζ : ζ ∈ backwardTube n) : (fun i => ζ i + a i) ∈ backwardTube n := by
  obtain ⟨ξ, η, hη, rfl⟩ := hζ
  refine ⟨ξ + a, η, hη, ?_⟩
  funext i
  simp
  ring

/-- A unimodular matrix is a complex Lorentz transformation exactly when it preserves the
complexified Minkowski form `Lorentz.complexMinkowskiForm n`.
Catalogue: qt-def-backward-tube. -/
theorem mem_complexLorentzGroup_iff (n : ℕ) (A : Matrix.SpecialLinearGroup (Fin n) ℂ) :
    A ∈ complexLorentzGroup n ↔ ∀ z : Fin n → ℂ,
      Lorentz.complexMinkowskiForm n ((A : Matrix (Fin n) (Fin n) ℂ) *ᵥ z) =
        Lorentz.complexMinkowskiForm n z := by
  have hdet : Matrix.SpecialLinearGroup.toLin' A ∈
      (LinearEquiv.det : ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) →* ℂˣ).ker := by
    rw [MonoidHom.mem_ker, ← Units.val_inj, LinearEquiv.coe_det,
      Matrix.SpecialLinearGroup.toLin'_to_linearMap, LinearMap.det_toLin', A.2, Units.val_one]
  rw [complexLorentzGroup, Subgroup.mem_comap, Lorentz.complexSpecialOrthogonalGroup,
    Subgroup.mem_inf, and_iff_left hdet]
  change (∀ z, Lorentz.complexMinkowskiForm n (Matrix.SpecialLinearGroup.toLin' A z) =
    Lorentz.complexMinkowskiForm n z) ↔ _
  simp only [Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply]

/-- The backward tube is contained in the domain `D` (first half).
Catalogue: qt-def-backward-tube. -/
theorem backwardTube_subset_extendedTube (n : ℕ) : backwardTube n ⊆ extendedTube n :=
  fun w hw => ⟨1, (complexLorentzGroup n).one_mem, w, hw, Or.inl (by simp)⟩

/-- The domain `D` is stable under `ζ ↦ -ζ`.
Catalogue: qt-def-backward-tube. -/
theorem neg_mem_extendedTube (n : ℕ) {ζ : Fin n → ℂ} (hζ : ζ ∈ extendedTube n) :
    -ζ ∈ extendedTube n := by
  obtain ⟨A, hA, w, hw, h | h⟩ := hζ
  · exact ⟨A, hA, w, hw, Or.inr (by rw [neg_neg]; exact h)⟩
  · exact ⟨A, hA, w, hw, Or.inl h⟩

/-- The point `i e₀ = -(-i e₀)` of `-T` lies in `D`, though not in `T`.
Catalogue: qt-def-backward-tube. -/
theorem I_mem_extendedTube : (![I, 0, 0] : Fin 3 → ℂ) ∈ extendedTube 3 := by
  refine ⟨1, (complexLorentzGroup 3).one_mem, _, negI_mem_backwardTube, Or.inr ?_⟩
  funext i
  fin_cases i <;> simp

/-- In dimension zero the domain `D` is empty.
Catalogue: qt-def-backward-tube. -/
theorem extendedTube_zero : extendedTube 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro ζ ⟨A, -, w, hw, -⟩
  rw [backwardTube_zero] at hw
  exact hw

/-- The complex boost of imaginary rapidity `iπ/2` in the `(x₀, x₁)`-plane. -/
noncomputable def boost : Matrix.SpecialLinearGroup (Fin 3) ℂ :=
  ⟨!![0, I, 0; I, 0, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

/-- The complex boost `(z₀, z₁, z₂) ↦ (i z₁, i z₀, z₂)` is a complex Lorentz transformation.
Catalogue: qt-def-backward-tube. -/
theorem boost_mem_complexLorentzGroup : boost ∈ complexLorentzGroup 3 := by
  rw [mem_complexLorentzGroup_iff]
  intro z
  rw [complexMinkowskiForm_fin_three, complexMinkowskiForm_fin_three]
  simp [boost, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  linear_combination (z 1 * z 1 - z 0 * z 0) * I_mul_I

/-- The diagonal matrix `diag(2, 1/2, 1)`, of determinant one. -/
noncomputable def stretch : Matrix.SpecialLinearGroup (Fin 3) ℂ :=
  ⟨Matrix.diagonal ![2, 1 / 2, 1], by simp [Matrix.det_diagonal, Fin.prod_univ_three]⟩

/-- The unimodular `diag(2, 1/2, 1)` is not a complex Lorentz transformation.
Catalogue: qt-def-backward-tube. -/
theorem stretch_not_mem_complexLorentzGroup : stretch ∉ complexLorentzGroup 3 := by
  intro h
  have := (mem_complexLorentzGroup_iff 3 stretch).1 h ![1, 0, 0]
  rw [complexMinkowskiForm_fin_three, complexMinkowskiForm_fin_three] at this
  norm_num [stretch, Matrix.mulVec_diagonal, Matrix.cons_val_two] at this

/-- The real spacelike vector `e₁` lies in `D`, though not in `T`.
Catalogue: qt-def-jost-points. -/
theorem e1_mem_extendedTube :
    (fun i => ((![0, 1, 0] : Fin 3 → ℝ) i : ℂ)) ∈ extendedTube 3 ∧
      (fun i => ((![0, 1, 0] : Fin 3 → ℝ) i : ℂ)) ∉ backwardTube 3 := by
  refine ⟨⟨boost, boost_mem_complexLorentzGroup, ![-I, 0, 0], negI_mem_backwardTube,
    Or.inl ?_⟩, real_not_mem_backwardTube 3 _⟩
  funext i
  fin_cases i <;> simp [boost, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The real timelike vector `e₀` is not in `D`: `⟨ζ, ζ⟩` is never real and positive on `T`.
Catalogue: qt-def-backward-tube. -/
theorem e0_not_mem_extendedTube :
    (fun i => ((![1, 0, 0] : Fin 3 → ℝ) i : ℂ)) ∉ extendedTube 3 := by
  rintro ⟨A, hA, w, ⟨ξ, η, ⟨hq, hη⟩, rfl⟩, h⟩
  have hA' := (mem_complexLorentzGroup_iff 3 A).1 hA
  have key : Lorentz.complexMinkowskiForm 3 (fun i => (ξ i : ℂ) - I * η i) = 1 := by
    rcases h with h | h
    · rw [← hA', ← h, complexMinkowskiForm_fin_three]; simp
    · rw [← hA', ← h, complexMinkowskiForm_fin_three]; simp
  rw [complexMinkowskiForm_fin_three] at key
  rw [minkowskiForm_fin_three] at hq
  have hre := congrArg re key
  have him := congrArg im key
  simp at hre him
  have h0 := hη 0 rfl
  have e1 : ξ 0 * η 0 = ξ 1 * η 1 + ξ 2 * η 2 := by linarith
  have e2 : (ξ 0 * η 0) ^ 2 = (ξ 1 * η 1 + ξ 2 * η 2) ^ 2 := by rw [e1]
  have e3 : 0 < ξ 0 * ξ 0 - ξ 1 * ξ 1 - ξ 2 * ξ 2 := by nlinarith
  nlinarith [mul_pos e3 (mul_pos h0 h0), sq_nonneg (ξ 1 * η 2 - ξ 2 * η 1),
    mul_nonneg (add_nonneg (mul_self_nonneg (ξ 1)) (mul_self_nonneg (ξ 2))) hq.le]

/-- The spacelike vector `e₁` is a Jost point.
Catalogue: qt-def-jost-points. -/
theorem e1_mem_jostPoints : (![0, 1, 0] : Fin 3 → ℝ) ∈ jostPoints 3 := by
  rw [jostPoints, Set.mem_ofPred_eq, minkowskiForm_fin_three]
  norm_num [Matrix.cons_val_two]

/-- The timelike vector `e₀` is not a Jost point.
Catalogue: qt-def-jost-points. -/
theorem e0_not_mem_jostPoints : (![1, 0, 0] : Fin 3 → ℝ) ∉ jostPoints 3 := by
  rw [jostPoints, Set.mem_ofPred_eq, minkowskiForm_fin_three]
  norm_num [Matrix.cons_val_two]

/-- The origin is not a Jost point.
Catalogue: qt-def-jost-points. -/
theorem zero_not_mem_jostPoints (n : ℕ) : (0 : Fin n → ℝ) ∉ jostPoints n := by
  simp [jostPoints]

/-- In dimension two every Jost point lies in `D`: `ξ = A(-i r e₀)` for the complex
Lorentz transformation `A = i [[s, c], [c, s]]`, `ξ = r (s, c)`, `c² - s² = 1`.
Catalogue: qt-def-jost-points. -/
theorem jostPoints_two_subset_extendedTube (ξ : Fin 2 → ℝ) (hξ : ξ ∈ jostPoints 2) :
    (fun i => (ξ i : ℂ)) ∈ extendedTube 2 := by
  have hq : ξ 0 * ξ 0 - ξ 1 * ξ 1 < 0 := by
    have : Lorentz.minkowskiForm 2 ξ < 0 := hξ
    rwa [minkowskiForm_fin_two] at this
  set r := Real.sqrt (ξ 1 * ξ 1 - ξ 0 * ξ 0)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr2 : r * r = ξ 1 * ξ 1 - ξ 0 * ξ 0 := Real.mul_self_sqrt (by linarith)
  obtain ⟨s, c, hcs, hs, hc⟩ : ∃ s c : ℝ, c * c - s * s = 1 ∧ s * r = ξ 0 ∧ c * r = ξ 1 :=
    ⟨ξ 0 / r, ξ 1 / r, by
      rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, ← hr2,
        div_self (mul_ne_zero hr.ne' hr.ne')],
      div_mul_cancel₀ _ hr.ne', div_mul_cancel₀ _ hr.ne'⟩
  have hcsC : (c : ℂ) * c - s * s = 1 := by exact_mod_cast hcs
  have hsC : (s : ℂ) * r = ξ 0 := by exact_mod_cast hs
  have hcC : (c : ℂ) * r = ξ 1 := by exact_mod_cast hc
  let A : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨!![I * s, I * c; I * c, I * s], by
      rw [Matrix.det_fin_two_of]
      linear_combination ((s : ℂ) * s - c * c) * I_mul_I + hcsC⟩
  have hA : A ∈ complexLorentzGroup 2 := by
    rw [mem_complexLorentzGroup_iff]
    intro z
    rw [complexMinkowskiForm_fin_two, complexMinkowskiForm_fin_two]
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (z 0 * z 0 - z 1 * z 1) * ((s : ℂ) * s - c * c) * I_mul_I +
      (z 0 * z 0 - z 1 * z 1) * hcsC
  have hη : (![r, 0] : Fin 2 → ℝ) ∈ Lorentz.futureCone 2 := by
    refine ⟨by rw [minkowskiForm_fin_two]; simpa using mul_pos hr hr, fun i hi => ?_⟩
    obtain rfl : i = 0 := Fin.ext hi
    simpa using hr
  refine ⟨A, hA, _, ⟨0, ![r, 0], hη, rfl⟩, Or.inl ?_⟩
  funext i
  fin_cases i
  · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (-1 : ℂ) * hsC + ((s : ℂ) * r) * I_mul_I
  · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (-1 : ℂ) * hcC + ((c : ℂ) * r) * I_mul_I

end Minkowski.Sanity

namespace ComplementaryLemmas.WightmanSanity

open MeasureTheory
open FockSpace (Fock)
open FreeField (OneParticle forward)

/-- The type of a real scalar field: the symmetry group is the orthochronous Lorentz group, the
symmetries do not change the values of the field, and all test functions are even. -/
noncomputable def scalarType {n : ℕ} (o : TimeOrientation n) :
    FieldType o (orthochronousGroup o) ℝ where
  lorentz := MonoidHom.id _
  continuous_lorentz := continuous_id
  connectedComponent_le := by
    rw [MonoidHom.range_eq_top.2 Function.surjective_id, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
    exact connectedComponentOfOne_le_orthochronousGroup o
  values := 1
  continuous_values _ := continuous_const
  parity := 1
  parity_comm g := Commute.one_left g
  parity_mul_self := mul_one 1
  lorentz_parity := rfl

section FreeField

variable {k : ℕ} {m : ℝ}

/-- The free scalar field of mass `m > 0` on Minkowski space `ℝ^{1,k}` is a quantum field. It acts
on the bosonic Fock space of its one-particle states. -/
noncomputable def freeField (k : ℕ) (hm : 0 < m) :
    QuantumField (scalarType (forward k)) (Fock (OneParticle (k + 1) m)) where
  domain := FockSpace.domain _
  dense_domain := FockSpace.dense_domain
  vacuum := ⟨FockSpace.vacuum _, FockSpace.vacuum_mem_domain⟩
  norm_vacuum := FockSpace.norm_vacuum
  field :=
    { toFun := fun f => (FreeField.field (k + 1) m f).restrict fun φ _ =>
        FreeField.field_mem_domain f φ
      map_add' := fun f g => LinearMap.ext fun φ => Subtype.ext <|
        congrArg (fun A => A φ.1) (FreeField.field_add f g)
      map_smul' := fun c f => LinearMap.ext fun φ => Subtype.ext <|
        congrArg (fun A => A φ.1) (FreeField.field_smul c f) }
  field_symm f u v := FreeField.inner_field f u.2 v.2
  continuous_coeff u v := FreeField.continuous_inner_field u.2 v.2
  translation := FreeField.translationUnitary k m
  symmetry := FreeField.lorentzUnitary k m
  continuous_translation v := FreeField.continuous_translationRep v
  continuous_symmetry v := FreeField.continuous_lorentzRep
    (fun w => (Units.continuous_val.comp (continuous_subtype_val.comp
      continuous_subtype_val)).matrix_mulVec continuous_const) v
  symmetry_mul_translation A a := Subtype.ext <| ContinuousLinearMap.ext fun φ =>
    FreeField.lorentzRep_translationRep (FreeField.toLorentz k A) (.ofAdd a) φ
  translation_mem a _ hv := FreeField.translationRep_mem_domain a hv
  symmetry_mem A _ hv := FreeField.lorentzRep_mem_domain (FreeField.toLorentz k A) hv
  translation_vacuum a := FreeField.translationRep_vacuum a
  symmetry_vacuum A := FreeField.lorentzRep_vacuum (FreeField.toLorentz k A)
  translation_field a f v := FreeField.translationRep_field a f v.2
  symmetry_field A f f' h v := FreeField.lorentzRep_field (FreeField.toLorentz k A) h v.2
  positive_energy := FreeField.isPositiveEnergy_translationUnitary hm
  commute f g _ h := LinearMap.ext fun φ => Subtype.ext <| FreeField.field_comm hm h φ.2
  anticommute f g hf _ _ := by
    have hf₀ : f = 0 := SchwartzMap.ext fun x => self_eq_neg.1 (hf x)
    rw [hf₀, map_zero, zero_mul, mul_zero, neg_zero]
  vacuum_unique v h := ⟨_, FreeField.eq_smul_vacuum hm h⟩
  vacuum_cyclic D h₀ h := by
    refine FreeField.dense_span_fieldList.mono (Submodule.span_le.2 ?_)
    rintro _ ⟨l, rfl⟩
    induction l with
    | nil => exact ⟨_, h₀, rfl⟩
    | cons f l ih =>
      obtain ⟨v, hv, e⟩ := ih
      exact ⟨_, h f v hv, congrArg (FreeField.field (k + 1) m f) e⟩

/-- The 2-point function of the free scalar field is the integral over the mass shell of the Fourier
transforms of the test functions: `⟨Φ(f)Φ(g)⟩ = ∫ conj f̂(p) ĝ(p)`. -/
theorem twoPointFunction_freeField (hm : 0 < m) (f g : 𝓢(Space (k + 1), ℝ)) :
    (freeField k hm).twoPointFunction f g =
      ∫ p, starRingEnd ℂ (FreeField.wave f p) * FreeField.wave g p
        ∂FreeField.shellMeasure (k + 1) m := by
  have h (f : 𝓢(Space (k + 1), ℝ)) : FreeField.field (k + 1) m f (FockSpace.vacuum _) =
      FockSpace.power 1 (FreeField.create (k + 1) m f) := by
    rw [FreeField.field, LinearMap.add_apply, FockSpace.annihilate_vacuum, add_zero,
      ← FockSpace.power_zero (FreeField.create (k + 1) m f), FockSpace.create_power_self]
  refine ((freeField k hm).field_symm f (freeField k hm).vacuum _).symm.trans ?_
  refine (congrArg₂ (fun u v => ⟪u, v⟫_ℂ) (h f) (h g)).trans ?_
  rw [FockSpace.inner_power, ← FreeField.inner_create]
  simp

end FreeField

variable {n : ℕ} {o : TimeOrientation n} {G E H : Type} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {T : FieldType o G E}

/-- Unitary operators preserve the inner product. -/
theorem inner_unitary (U : unitary (H →L[ℂ] H)) (u v : H) :
    ⟪(U : H →L[ℂ] H) u, (U : H →L[ℂ] H) v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (Unitary.linearIsometryEquiv U).inner_map_map u v

/-- The 2-point function does not change when a unitary operator that fixes the vacuum moves both
test functions. -/
theorem twoPointFunction_unitary (Q : QuantumField T H) (U : unitary (H →L[ℂ] H))
    (hU : ∀ v ∈ Q.domain, (U : H →L[ℂ] H) v ∈ Q.domain) (h₀ : (U : H →L[ℂ] H) Q.vacuum = Q.vacuum)
    {f g f' g' : 𝓢(Space n, E)}
    (hf : ∀ v, (U : H →L[ℂ] H) (Q.field f v) = Q.field f' ⟨(U : H →L[ℂ] H) v, hU v v.2⟩)
    (hg : ∀ v, (U : H →L[ℂ] H) (Q.field g v) = Q.field g' ⟨(U : H →L[ℂ] H) v, hU v v.2⟩) :
    Q.twoPointFunction f' g' = Q.twoPointFunction f g := by
  have h₁ : (⟨(U : H →L[ℂ] H) (Q.field g Q.vacuum), hU _ (Subtype.prop _)⟩ : Q.domain) =
      Q.field g' Q.vacuum :=
    Subtype.ext ((hg Q.vacuum).trans (congrArg (fun v => (Q.field g' v : H)) (Subtype.ext h₀)))
  have h₂ := inner_unitary U Q.vacuum (Q.field f (Q.field g Q.vacuum))
  rw [h₀, hf, h₁] at h₂
  exact h₂

/-- The 2-point function does not change when both test functions are translated. -/
theorem twoPointFunction_compSubConst (Q : QuantumField T H) (a : Space n) (f g : 𝓢(Space n, E)) :
    Q.twoPointFunction (f.compSubConstCLM ℝ a) (g.compSubConstCLM ℝ a) = Q.twoPointFunction f g :=
  twoPointFunction_unitary Q (Q.translation (.ofAdd a)) (Q.translation_mem _)
    (Q.translation_vacuum _) (Q.translation_field _ f) (Q.translation_field _ g)

/-- The 2-point function does not change when a symmetry moves both test functions. -/
theorem twoPointFunction_symmetry (Q : QuantumField T H) (s : G) {f g f' g' : 𝓢(Space n, E)}
    (hf : ∀ x, f' ((T.lorentz s : lorentzGroup n) • x) = T.values s (f x))
    (hg : ∀ x, g' ((T.lorentz s : lorentzGroup n) • x) = T.values s (g x)) :
    Q.twoPointFunction f' g' = Q.twoPointFunction f g :=
  twoPointFunction_unitary Q (Q.symmetry s) (Q.symmetry_mem s) (Q.symmetry_vacuum s)
    (Q.symmetry_field s f f' hf) (Q.symmetry_field s g g' hg)

/-- Every symmetry moves every test function. -/
theorem exists_symmetry (T : FieldType o G E) (s : G) (f : 𝓢(Space n, E)) :
    ∃ f' : 𝓢(Space n, E), ∀ x, f' ((T.lorentz s : lorentzGroup n) • x) = T.values s (f x) := by
  let e : Space n ≃L[ℝ] Space n := (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (Space n)
    (Matrix.GeneralLinearGroup.toLin (T.lorentz s : lorentzGroup n).1)).toContinuousLinearEquiv
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e.symm
    (f.postcompCLM (T.values s : E →L[ℝ] E)), fun x => ?_⟩
  change T.values s (f (e.symm (e x))) = _
  rw [e.symm_apply_apply]

/-- The 2-point function of even test functions with spacelike separated supports is symmetric. -/
theorem twoPointFunction_comm (Q : QuantumField T H) {f g : 𝓢(Space n, E)} (hf : T.IsEven f)
    (h : SpacelikeSeparated f g) : Q.twoPointFunction f g = Q.twoPointFunction g f :=
  congrArg (fun A : Module.End ℂ Q.domain => ⟪(Q.vacuum : H), A Q.vacuum⟫_ℂ)
    (Q.commute f g (Or.inl hf) h)

/-- On the diagonal the 2-point function is `‖Φ(f)Ω‖²`. -/
theorem twoPointFunction_self (Q : QuantumField T H) (f : 𝓢(Space n, E)) :
    Q.twoPointFunction f f = (‖Q.field f Q.vacuum‖ : ℂ) ^ 2 := by
  rw [QuantumField.twoPointFunction, ← Q.field_symm]
  exact inner_self_eq_norm_sq_to_K _

/-- Exchanging the test functions conjugates the 2-point function. -/
theorem conj_twoPointFunction (Q : QuantumField T H) (f g : 𝓢(Space n, E)) :
    starRingEnd ℂ (Q.twoPointFunction f g) = Q.twoPointFunction g f := by
  rw [QuantumField.twoPointFunction, inner_conj_symm, Q.field_symm, Q.field_symm]
  rfl

/-- The energy is positive: a state that translations multiply by the phases `e^{i⟨p, a⟩}` has a
momentum `p` in the closed forward cone, that is, `⟨p, v⟩ ≥ 0` for all `v` in the forward cone. -/
theorem pairing_nonneg (Q : QuantumField T H) {ψ : H} (hψ : ψ ≠ 0) {p : Space n}
    (h : ∀ a : Space n, (Q.translation (.ofAdd a) : H →L[ℂ] H) ψ = exp (I * pairing n p a) • ψ)
    {v : Space n} (hv : v ∈ o.1) : 0 ≤ pairing n p v := by
  obtain ⟨μ, hμ, h₀, hT⟩ := Q.positive_energy ψ
  have hc : Measurable fun q : Space n => pairing n q v :=
    (LinearMap.continuous_of_finiteDimensional ((pairing n).flip v)).measurable
  have h₁ : μ.map (fun q => pairing n q v) = (‖ψ‖₊ ^ 2) • Measure.dirac (pairing n p v) := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_apply_real, charFun_apply_real, integral_map hc.aemeasurable (by fun_prop),
      integral_smul_nnreal_measure, integral_dirac]
    have h₂ := hT (.ofAdd (t • v))
    rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K] at h₂
    have h₃ (q : Space n) : (t : ℂ) * pairing n q v * I = I * pairing n q (t • v) := by
      rw [map_smul, smul_eq_mul, ofReal_mul, mul_comm]
    simp only [h₃]
    refine h₂.symm.trans ?_
    rw [mul_comm]
    simp [NNReal.smul_def]
  have h₂ : (μ.map fun q => pairing n q v) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply hc measurableSet_Iio]
    refine measure_mono_null ?_ h₀
    intro q hq hd
    have h₃ : 0 ≤ pairing n v q := hd hv
    rw [FreeField.pairing_comm] at h₃
    exact absurd (Set.mem_Iio.1 hq) h₃.not_gt
  by_contra hp
  rw [h₁, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_Iio.2 (not_le.1 hp))] at h₂
  simp [hψ] at h₂

/-- The space of states is not zero. -/
theorem nontrivial_states (Q : QuantumField T H) : Nontrivial H :=
  nontrivial_of_ne (Q.vacuum : H) 0 fun h => by
    have h₁ : ‖(Q.vacuum : H)‖ = 1 := Q.norm_vacuum
    simp [h] at h₁

/-- A theory on the plane that only translations act on is excluded: boosts have to act too. -/
theorem isEmpty_fieldType (o : TimeOrientation 2) : IsEmpty (FieldType o Unit ℝ) := by
  refine ⟨fun T => ?_⟩
  have h : boost 1 ∈ Subgroup.connectedComponentOfOne (lorentzGroup 2) := by
    have h₁ := inl_mul_inr_boost_mem_identityComponent 0 1
    rwa [identityComponent, Subgroup.mem_comap, map_mul, SemidirectProduct.rightHom_inl,
      SemidirectProduct.rightHom_inr, one_mul] at h₁
  obtain ⟨_, ⟨s, rfl⟩, h₁⟩ := T.connectedComponent_le h
  have h₂ : boost 1 = 1 := by
    rw [← h₁, Subsingleton.elim s 1, map_one]
    rfl
  have h₃ := congrFun (boost_smul_e₀ 1) 1
  rw [h₂, one_smul] at h₃
  exact (Real.sinh_pos_iff.2 one_pos).ne (by simpa using h₃)

end ComplementaryLemmas.WightmanSanity
