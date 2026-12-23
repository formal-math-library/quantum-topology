import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.Candidates
import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.Ratio

/-!
# The Hopf map as an equivariant map

With complex conjugation on the complex numbers and a sign on the real ones, the Hopf map is a based
map `S^{1+2σ} → S^{1+σ}`. Its map of fixed points has degree two.
-/

open CategoryTheory Topology OnePoint Set SymmetricSpectrum

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

/-- The coordinates of the source of the Hopf map. -/
noncomputable def hopfSource : (Fin 1 → ℝ) × (Fin 2 → ℝ) ≃ₜ EuclideanSpace ℝ (Fin 1) × ℂ where
  toFun v := (WithLp.toLp 2 fun _ => v.2 0, Complex.equivRealProdCLM.symm (v.1 0, v.2 1))
  invFun w := (fun _ => w.2.re, ![w.1 0, w.2.im])
  left_inv v := by
    ext i
    · fin_cases i; simp
    · fin_cases i <;> simp
  right_inv w := by
    ext i
    · fin_cases i; simp
    · exact Complex.equivRealProdCLM.symm_apply_apply w.2
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine (continuous_pi fun _ => by fun_prop).prodMk (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

/-- The coordinates of the target of the Hopf map. -/
noncomputable def hopfTarget : (Fin 1 → ℝ) × (Fin 1 → ℝ) ≃ₜ ℂ :=
  ((Homeomorph.funUnique (Fin 1) ℝ).prodCongr (Homeomorph.funUnique (Fin 1) ℝ)).trans
    Complex.equivRealProdCLM.toHomeomorph.symm

lemma hopfMap_coe (x : EuclideanSpace ℝ (Fin 1)) {y : ℂ} (h : y ≠ 0) :
    Complex.hopfMap ((x, y) : EuclideanSpace ℝ (Fin 1) × ℂ) = (((‖y‖ ^ 2)⁻¹ •
      ((((‖x‖ ^ 2 + ‖y‖ ^ 2 - 1) / 2 : ℝ) + (x 0 : ℂ) * Complex.I) * star y) : ℂ) : OnePoint ℂ) :=
  if_neg h

lemma hopfMap_zero (x : EuclideanSpace ℝ (Fin 1)) :
    Complex.hopfMap ((x, 0) : EuclideanSpace ℝ (Fin 1) × ℂ) = ∞ :=
  if_pos rfl

/-- The Hopf map commutes with the involutions. -/
lemma hopfMap_conj (x : EuclideanSpace ℝ (Fin 1)) (y : ℂ) :
    Complex.hopfMap ((-x, star y) : EuclideanSpace ℝ (Fin 1) × ℂ) =
      OnePoint.map star (Complex.hopfMap ((x, y) : EuclideanSpace ℝ (Fin 1) × ℂ)) := by
  obtain rfl | h := eq_or_ne y 0
  · rw [star_zero, hopfMap_zero, hopfMap_zero]; rfl
  · rw [hopfMap_coe x h, hopfMap_coe _ (star_ne_zero.2 h)]
    refine congrArg OnePoint.some ?_
    simp [norm_neg]

lemma hopfSource_flip (v : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    hopfSource (v.1, -v.2) = (-(hopfSource v).1, star (hopfSource v).2) := by
  refine Prod.ext ?_ ?_
  · rfl
  · exact Complex.ext rfl rfl

/-- The Hopf map as a map `S^{1+2σ} → S^{1+σ}`. -/
noncomputable def signHopfMap : C(SignSphere 1 2, SignSphere 1 1) :=
  (hopfTarget.symm.onePointCongr : C(OnePoint ℂ, SignSphere 1 1)).comp
    (Complex.hopfMap.comp (hopfSource.onePointCongr :
      C(SignSphere 1 2, OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ))))

lemma isEquivariant_signHopfMap : SignSphere.IsEquivariant signHopfMap := by
  refine ⟨rfl, fun z => ?_⟩
  induction z using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change hopfTarget.symm.onePointCongr (Complex.hopfMap (hopfSource (v.1, -v.2))) =
      SignSphere.flip (hopfTarget.symm.onePointCongr (Complex.hopfMap (hopfSource v)))
    rw [hopfSource_flip, hopfMap_conj]
    generalize Complex.hopfMap (hopfSource v) = w
    induction w using OnePoint.rec <;> rfl

lemma hopfMap_real {t : ℝ} (h : t ≠ 0) :
    Complex.hopfMap (((0 : EuclideanSpace ℝ (Fin 1)), (t : ℂ)) : EuclideanSpace ℝ (Fin 1) × ℂ) =
      (((t - t⁻¹) / 2 : ℝ) : ℂ) := by
  have h' : (t : ℂ) ≠ 0 := by exact_mod_cast h
  rw [hopfMap_coe _ h']
  refine congrArg OnePoint.some ?_
  simp
  field_simp

lemma hopfSource_real (t : ℝ) : hopfSource (fun _ => t, 0) = (0, (t : ℂ)) := by
  refine Prod.ext ?_ (Complex.ext rfl rfl)
  ext i
  simp [hopfSource]

lemma trivDir_eq (t : ℝ) (x y : ℕ → ℝ) : trivDir (t, (x, y)) = (prepend 1 (fun _ => t, x), y) := by
  refine Prod.ext (funext fun i => ?_) rfl
  cases i with
  | zero => rfl
  | succ i =>
    change x i = if h : i + 1 < 1 then t else x (i + 1 - 1)
    rw [dif_neg (by omega), Nat.add_sub_cancel]

/-- On the fixed points the Hopf map is `ratio`. -/
lemma fixed_signHopfMap : fixed (sphereMap signHopfMap) = first trivDir ratio := by
  refine ext_along trivDir fun t ⟨x, y⟩ => ?_
  have h1 : ofSphere signHopfMap (fun _ => t, 0) = hopfTarget.symm.onePointCongr
      (Complex.hopfMap ((0, (t : ℂ)) : EuclideanSpace ℝ (Fin 1) × ℂ)) :=
    congrArg (fun w => hopfTarget.symm.onePointCongr (Complex.hopfMap (OnePoint.some w)))
      (hopfSource_real t)
  obtain rfl | h := eq_or_ne t 0
  · rw [first_infty ratio_zero, trivDir_eq]
    refine fixed_infty y ?_
    rw [← front_zero 1 2]
    refine act_infty (h1.trans ?_) _
    rw [Complex.ofReal_zero, hopfMap_zero]
    rfl
  · rw [first_coe (ratio_of_ne h), trivDir_eq, trivDir_eq]
    refine fixed_coe (z' := 0) ?_
    rw [← front_zero 1 2, ← front_zero 1 1]
    refine act_coe (h1.trans ?_) _
    rw [hopfMap_real h]
    rfl

end ComplementaryLemmas.EquivariantStems
