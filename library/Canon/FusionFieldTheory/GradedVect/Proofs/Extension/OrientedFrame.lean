/-
The frame which an orientation and the last time single out.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Local
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SignClasses

/-!
# The frames of oriented surfaces without critical points

Where the last time has no critical point, an oriented surface has a unique class representative
of positive sign whose first vector keeps the level and whose second raises the last time. So the
oriented bordisms without critical points are bordisms with frames, naturally in all indices.

## Main definitions

* `FusionFieldTheory.Extension.levelVectors`: the two vectors, before scaling.
* `FusionFieldTheory.Extension.regularFrame`: oriented bordisms without critical points as framed
  ones.

## Main results

* `FusionFieldTheory.Extension.mk_orientedFrame`: the scaled vectors represent the class.
-/

open CategoryTheory Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat
open CobordismLow.Slices (IsRegular regularSub levelVector sliceVector)
open CobordismLow.Opens (fieldBord value)

noncomputable section

namespace FusionFieldTheory.Extension

/-- The sign of a coset as a number: the determinant. -/
def signDet : C(Signs 2, ℝ) where
  toFun := Quotient.lift (fun g : Matrix.orthogonalGroup (Fin 2) ℝ ↦ g.1.det) fun g h e ↦ by
    have e' : (g⁻¹ * h).1.det = 1 := QuotientGroup.leftRel_apply.1 e
    have e'' : g.1.det * h.1.det = 1 := by
      have e₃ : (g.1ᵀ * h.1).det = 1 := e'
      rwa [Matrix.det_mul, Matrix.det_transpose] at e₃
    calc g.1.det = g.1.det * (g.1.det * h.1.det) := by rw [e'', mul_one]
      _ = h.1.det := by rw [← mul_assoc, det_mul_self_orthogonal, one_mul]
  continuous_toFun := ((continuous_id.matrix_det).comp continuous_subtype_val).quotient_lift _

/-- The determinant of a coset is that of its matrices. -/
@[simp]
theorem signDet_mk (g : Matrix.orthogonalGroup (Fin 2) ℝ) :
    signDet (QuotientGroup.mk g) = g.1.det :=
  rfl

/-- A translated coset. -/
theorem signDet_smul (g : Matrix.orthogonalGroup (Fin 2) ℝ) (s : Signs 2) :
    signDet (g • s) = g.1.det * signDet s := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective s
  change (g.1 * h.1).det = _
  rw [Matrix.det_mul, signDet_mk]

/-- The square of the sign is one. -/
theorem signDet_mul_self (s : Signs 2) : signDet s * signDet s = 1 := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective s
  exact det_mul_self_orthogonal h

/-- The vectors of a signed pair: the signed one which keeps the level, and the combination with
the last times as coefficients. -/
def pairVectors (z : Signs 2 × (Fin 2 → Ambient 2)) : Fin 2 → Ambient 2 :=
  ![signDet z.1 • ((z.2 1).2 1 • z.2 0 - (z.2 0).2 1 • z.2 1),
    (z.2 0).2 1 • z.2 0 + (z.2 1).2 1 • z.2 1]

/-- These vectors do not change when the pair is moved by an orthogonal matrix. -/
theorem pairVectors_smul (g : Matrix.orthogonalGroup (Fin 2) ℝ) (s : Signs 2)
    (w : Fin 2 → Ambient 2) : pairVectors (g • s, Canon.frameSMul g w) = pairVectors (s, w) := by
  have e : ∀ i j, (g.1ᵀ * g.1) i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := fun i j ↦
    congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).1 g.2) i) j
  have e₀₀ := e 0 0
  have e₀₁ := e 0 1
  have e₁₁ := e 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e₀₀ e₀₁ e₁₁
  have hd := det_mul_self_orthogonal g
  rw [Matrix.det_fin_two] at hd
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp only [pairVectors, Matrix.cons_val_zero, Canon.frameSMul, Fin.sum_univ_two,
      signDet_smul, Matrix.det_fin_two, Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul, smul_add, smul_sub, smul_smul]
    match_scalars
    · linear_combination (signDet s * (w 1).2 1) * hd
    · linear_combination (-(signDet s * (w 0).2 1)) * hd
  · simp only [pairVectors, Matrix.cons_val_one, Matrix.cons_val_fin_one, Canon.frameSMul,
      Fin.sum_univ_two, Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      smul_add, smul_smul]
    match_scalars
    · linear_combination (w 0).2 1 * e₀₀ + (w 1).2 1 * e₀₁
    · linear_combination (w 0).2 1 * e₀₁ + (w 1).2 1 * e₁₁

/-- The signed pairs give their vectors continuously. -/
theorem continuous_pairVectors : Continuous pairVectors := by
  refine continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    simp only [pairVectors, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    fun_prop

/-- **The two vectors of a class of signs**: the signed one which keeps the level, and the
combination with the last times as coefficients. -/
def levelVectors : C((structureClassType 2 (Signs 2)).Value, Fin 2 → Ambient 2) where
  toFun := Quotient.lift pairVectors fun z _ ⟨g, h₁, h₂⟩ ↦
    ((congrArg pairVectors (Prod.ext h₁ h₂)).symm.trans (pairVectors_smul g z.1 z.2)).symm
  continuous_toFun := continuous_pairVectors.quotient_lift _

/-- The vectors of the class of a signed pair. -/
theorem levelVectors_mk (s : Signs 2) (w : Fin 2 → Ambient 2) :
    levelVectors (Quotient.mk _ (s, w)) = pairVectors (s, w) :=
  rfl

/-- The last time of the second vector: the square of the length of the last times. -/
theorem pairVectors_one_last (s : Signs 2) (w : Fin 2 → Ambient 2) :
    (pairVectors (s, w) 1).2 1 = (w 0).2 1 ^ 2 + (w 1).2 1 ^ 2 := by
  simp [pairVectors, sq]

/-- The first vector keeps the level. -/
theorem pairVectors_zero_eq (s : Signs 2) (w : Fin 2 → Ambient 2) :
    pairVectors (s, w) 0 = levelVector (signDet s • sliceVector w) := by
  rw [map_smul, CobordismLow.Slices.levelVector_sliceVector]
  rfl

/-- The scaled vectors: the first keeps the level and the second has the length of the last times
as last time. -/
def orientedFrame (c : (structureClassType 2 (Signs 2)).Value) : Fin 2 → Ambient 2 :=
  (√((levelVectors c 1).2 1))⁻¹ • levelVectors c

/-- The first scaled vector keeps the level. -/
theorem orientedFrame_zero_last (c : (structureClassType 2 (Signs 2)).Value) :
    (orientedFrame c 0).2 1 = 0 := by
  induction c using Quotient.inductionOn with | _ z =>
  obtain ⟨s, w⟩ := z
  simp [orientedFrame, levelVectors_mk, pairVectors]
  ring_nf
  simp

/-- The last time of the second scaled vector. -/
theorem orientedFrame_one_last (c : (structureClassType 2 (Signs 2)).Value) :
    (orientedFrame c 1).2 1 = √((levelVectors c 1).2 1) := by
  change (√((levelVectors c 1).2 1))⁻¹ * (levelVectors c 1).2 1 = _
  rw [inv_mul_eq_div, Real.div_sqrt]

/-- The slice vector of the scaled vectors is the signed slice vector of the pair. -/
theorem sliceVector_orientedFrame (s : Signs 2) (w : Fin 2 → Ambient 2)
    (h : (w 0).2 1 ^ 2 + (w 1).2 1 ^ 2 ≠ 0) :
    sliceVector (orientedFrame (Quotient.mk _ (s, w))) = signDet s • sliceVector w := by
  have hinj : Function.LeftInverse CobordismLow.Slices.dropVec (levelVector (n := 1)) := fun e ↦
    Prod.ext rfl (funext fun i ↦ by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl)
  refine hinj.injective ?_
  rw [CobordismLow.Slices.levelVector_sliceVector]
  erw [orientedFrame_zero_last, orientedFrame_one_last]
  rw [zero_smul, sub_zero, ← pairVectors_zero_eq]
  change √(_) • ((√(_))⁻¹ • pairVectors (s, w) 0) = _
  rw [smul_smul, mul_inv_cancel₀, one_smul]
  rw [levelVectors_mk, pairVectors_one_last, Real.sqrt_ne_zero']
  exact lt_of_le_of_ne (by positivity) h.symm

/-- **The scaled vectors with the positive sign represent the class.** -/
theorem mk_orientedFrame (c : (structureClassType 2 (Signs 2)).Value)
    (h : (levelVectors c 1).2 1 ≠ 0) :
    c = Quotient.mk _ ((QuotientGroup.mk 1 : Signs 2), orientedFrame c) := by
  induction c using Quotient.inductionOn with | _ z =>
  obtain ⟨s, w⟩ := z
  rw [levelVectors_mk, pairVectors_one_last] at h
  set a := (w 0).2 1
  set b := (w 1).2 1
  set r := √(a ^ 2 + b ^ 2)
  have hr : r ≠ 0 := Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (by positivity) h.symm)
  have hr2 : r * r = a ^ 2 + b ^ 2 := Real.mul_self_sqrt (by positivity)
  have hs := signDet_mul_self s
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    !![r⁻¹ * (signDet s * b), -(r⁻¹ * (signDet s * a)); r⁻¹ * a, r⁻¹ * b]
  have hM : M * Mᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
      first
        | linear_combination (a ^ 2 + b ^ 2) * hs - hr2
        | linear_combination -hr2
        | ring
  let g : Matrix.orthogonalGroup (Fin 2) ℝ := ⟨M, (Matrix.mem_orthogonalGroup_iff _ _).2 hM⟩
  have hdet : g.1.det = signDet s := by
    change M.det = _
    simp [M, Matrix.det_fin_two]
    field_simp
    linear_combination (-signDet s) * hr2
  refine Quotient.sound ⟨g, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective s
    refine mk_eq_mk_of_det_eq ?_
    change (g.1 * k.1).det = _
    rw [Matrix.det_mul, hdet, signDet_mk,
      det_mul_self_orthogonal]
    simp
  · change Canon.frameSMul g w = (√((pairVectors (s, w) 1).2 1))⁻¹ • pairVectors (s, w)
    rw [pairVectors_one_last]
    refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simp only [Canon.frameSMul, Fin.sum_univ_two, pairVectors, Pi.smul_apply,
        Matrix.cons_val_zero, smul_sub, smul_smul]
      simp [g, M, a, b, r, sub_eq_add_neg]
    · simp only [Canon.frameSMul, Fin.sum_univ_two, pairVectors, Pi.smul_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_add, smul_smul]
      simp [g, M, a, b, r]

section Family

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  (σ : StructuredFamily (fieldStructure (structureClassType 2 (Signs 2))) m k a)

/-- Where there is no critical point the last times of a representing pair are not both zero. -/
theorem levelVectors_last_ne_zero (h : IsRegular σ.family) (p : σ.family.total) :
    (levelVectors (value σ p) 1).2 1 ≠ 0 := by
  obtain ⟨⟨s, w⟩, hsw⟩ := Quotient.exists_rep (value σ p)
  rw [← hsw, levelVectors_mk, pairVectors_one_last]
  intro h0
  have hz : ∀ i, (w i).2 1 = 0 := Fin.forall_fin_two.2
    ⟨pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by nlinarith [sq_nonneg ((w 1).2 1)]) (sq_nonneg _)),
    pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by nlinarith [sq_nonneg ((w 0).2 1)]) (sq_nonneg _))⟩
  obtain ⟨e, he, hew⟩ := h p.1 p.2 fun _ ↦ 1
  obtain ⟨-, hspan⟩ :=
    (σ.str : TangentField _ σ.family.total).isAdmissible p s w hsw.symm
  rw [← hspan] at he
  let T : Ambient 2 →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp (LinearMap.snd ℝ (ℕ → ℝ) _)
  have : Submodule.span ℝ (range w) ≤ LinearMap.ker T :=
    Submodule.span_le.2 (range_subset_iff.2 hz)
  have h₂ : e.2 1 = 0 := this he
  exact one_ne_zero ((hew 1 le_rfl).symm.trans h₂)

/-- The framing by the scaled vectors. -/
def regularFraming (h : IsRegular σ.family) : Framing σ.family.total where
  vec p := orientedFrame (value σ p)
  continuous_vec := by
    have hv : Continuous fun p ↦ levelVectors (value σ p) :=
      levelVectors.continuous.comp (σ.str : TangentField _ σ.family.total).continuous_value
    refine Continuous.smul (((continuous_apply (1 : Fin 2)).comp
      (continuous_snd.comp ((continuous_apply (1 : Fin 2)).comp hv))).sqrt.inv₀ fun p hp ↦ ?_) hv
    refine (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne ?_ (levelVectors_last_ne_zero σ h p).symm)) hp
    obtain ⟨⟨s, w⟩, hsw⟩ := Quotient.exists_rep (value σ p)
    rw [← hsw, levelVectors_mk, pairVectors_one_last]
    positivity
  linearIndependent p := ((σ.str : TangentField _ σ.family.total).isAdmissible p _ _
    (mk_orientedFrame _ (levelVectors_last_ne_zero σ h p))).1
  span_eq p := ((σ.str : TangentField _ σ.family.total).isAdmissible p _ _
    (mk_orientedFrame _ (levelVectors_last_ne_zero σ h p))).2

/-- An oriented family without critical points as a framed one. -/
def framedFamily (h : IsRegular σ.family) : StructuredFamily (framingStructure 2) m k a :=
  ⟨σ.family, regularFraming σ h⟩

end Family

/-- **Oriented bordisms without critical points as framed ones.** -/
def regularFrame : (regularSub (fieldStructure (structureClassType 2 (Signs 2)))).toDiagram ⟶
    (regularSub (framingStructure 2)).toDiagram where
  app d :=
    { app := fun L ↦ ↾fun z ↦ ⟨framedFamily (k := fun i ↦ (d.2.unop i).len) (a := L.unop) z.1 z.2,
        z.2⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext
        (StructuredFamily.eq_of_vec_eq rfl fun p _ _ ↦ rfl) }
  naturality d d' u := by
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
    exact StructuredFamily.eq_of_vec_eq rfl fun p _ _ ↦ rfl

end FusionFieldTheory.Extension
