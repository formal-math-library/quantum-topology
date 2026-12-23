/-
Birman's presentation of the classes of a sphere with four marked points.
-/
import Canon.Lemmas.Checks.Surface.Proofs.SphereFour.HalfTurns
import Canon.Lemmas.Checks.Surface.Witnesses.SphereFour

/-!
# The presentation of the mapping classes of the four-marked sphere

The half turns about neighbouring marked points satisfy the relations of Birman's presentation, and
every relation between them follows from these.

## Main results

* `Checks.SphereFour.RealChart.mulEquiv`: the isomorphism.
-/

noncomputable section

open Set Function Canon Canon.FourPuncturedSphere Matrix
open scoped Manifold ContDiff MatrixGroups
open Export.SphereFour

namespace Checks.SphereFour

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

namespace RealChart

variable {o : ManifoldOrientation (𝓡 2) M} {P : Finset M} (R : RealChart o P)

/-- The diffeomorphism of a word in the half turns of the plane. -/
def word : FreeGroup Bool →* markedDiffeomorphismGroup o (P : Set M) :=
  FreeGroup.lift fun b =>
    (exists_reads_turnDiffeo R.isPlaneChart R.range_chart (FreeGroup.of b)).choose

/-- The word is read as that of the plane and fixes the pole. -/
theorem word_spec (u : FreeGroup Bool) :
    (R.word u : M ≃ₜ M) R.pole = R.pole ∧ Reads R.chart (R.word u) (turnDiffeo u) := by
  induction u using FreeGroup.induction_on with
  | C1 => exact ⟨by rw [map_one]; rfl, by rw [map_one, map_one]; exact fun z => rfl⟩
  | of b =>
    rw [word, FreeGroup.lift_apply_of]
    exact (exists_reads_turnDiffeo R.isPlaneChart R.range_chart (FreeGroup.of b)).choose_spec
  | inv_of b hb =>
    exact ⟨by rw [map_inv]; exact (R.word (.of b) : M ≃ₜ M).symm_apply_eq.2 hb.1.symm,
      by rw [map_inv, map_inv]; exact hb.2.inv⟩
  | mul u v hu hv =>
    exact ⟨by rw [map_mul]; exact (congrArg _ hv.1).trans hu.1,
      by rw [map_mul, map_mul]; exact hu.2.mul hv.2⟩

/-- The mapping class of a word in the half turns. -/
def wordClass : FreeGroup Bool →* Canon.MappingClassGroup o (P : Set M) :=
  (MappingClassGroup.mk o _).comp R.word

/-- A word is trivial exactly when its matrix is scalar. -/
theorem wordClass_eq_one_iff {u : FreeGroup Bool} :
    R.wordClass u = 1 ↔ IsScalar (turnMatrix u) := by
  rw [← turnClass_eq_one_iff, wordClass, MonoidHom.comp_apply, ← map_one (MappingClassGroup.mk o _),
    ← R.word.map_one, mk_eq_mk_iff_of_reads R.isPlaneChart R.range_chart (R.word_spec u).1
      (R.word_spec 1).1 (R.word_spec u).2 (R.word_spec 1).2, map_one turnDiffeo, map_one]
  rfl

/-- A class that fixes the pole is that of a word. -/
theorem exists_wordClass_eq {g : markedDiffeomorphismGroup o (P : Set M)}
    (hg : (g : M ≃ₜ M) R.pole = R.pole) : ∃ u, R.wordClass u = MappingClassGroup.mk o _ g := by
  obtain ⟨h, hh⟩ := exists_reads R.isPlaneChart R.isOrientationPreserving R.range_chart g hg
  obtain ⟨u, hu⟩ := exists_turnClass_eq h
  exact ⟨u, (mk_eq_mk_iff_of_reads R.isPlaneChart R.range_chart (R.word_spec u).1 hg
    (R.word_spec u).2 hh).2 hu⟩

/-- A class that fixes the pole and commutes with both half turns is trivial. -/
theorem mk_eq_one_of_commute {g : markedDiffeomorphismGroup o (P : Set M)}
    (hg : (g : M ≃ₜ M) R.pole = R.pole)
    (hc : ∀ b, Commute (MappingClassGroup.mk o _ g) (R.wordClass (.of b))) :
    MappingClassGroup.mk o _ g = 1 := by
  obtain ⟨u, hu⟩ := R.exists_wordClass_eq hg
  rw [← hu] at hc ⊢
  have key : ∀ b, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (turnMatrix u : Matrix (Fin 2) (Fin 2) ℤ) * turnMatrix (.of b) =
        ε • ((turnMatrix (.of b) : Matrix (Fin 2) (Fin 2) ℤ) * turnMatrix u) := fun b => by
    have h : R.wordClass (u * .of b * (.of b * u)⁻¹) = 1 := by
      rw [map_mul, map_inv, map_mul, map_mul, (hc b).eq, mul_inv_cancel]
    obtain ⟨ε, hε, he⟩ := (R.wordClass_eq_one_iff.1 h).exists_eq
    refine ⟨ε, hε, ?_⟩
    rw [← SpecialLinearGroup.coe_mul, ← map_mul, ← inv_mul_cancel_right (u * .of b) (.of b * u),
      map_mul, SpecialLinearGroup.coe_mul, he, map_mul, SpecialLinearGroup.coe_mul, smul_mul_assoc,
      one_mul]
  obtain ⟨ε, hε, he⟩ := key false
  obtain ⟨δ, hδ, hd⟩ := key true
  have hdet := (turnMatrix u).det_coe
  rw [R.wordClass_eq_one_iff, IsScalar]
  rw [coe_turnMatrix_of_false] at he
  rw [coe_turnMatrix_of_true] at hd
  rw [det_fin_two] at hdet
  have e01 := congrFun (congrFun he 0) 1
  have e00 := congrFun (congrFun he 0) 0
  have d00 := congrFun (congrFun hd 0) 0
  have d10 := congrFun (congrFun hd 1) 0
  have d01 := congrFun (congrFun hd 0) 1
  simp [mul_apply, Fin.sum_univ_two, vecMul, dotProduct] at e00 e01 d00 d10 d01
  have hq : (turnMatrix u : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by
    rcases hε with rfl | rfl <;> omega
  have hr : (turnMatrix u : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
    rcases hδ with rfl | rfl <;> omega
  refine ⟨hq, hr, ?_⟩
  rw [hq, zero_mul, sub_zero] at hdet
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hdet with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]

/-- The four marked points in order. -/
def point : Fin 4 → M := ![R.chart (-1), R.chart 0, R.chart 1, R.pole]

/-- The quarter turn moves each marked point to the next. -/
theorem quarter_point (j : Fin 4) : (R.quarter : M ≃ₜ M) (R.point j) = R.point (j + 1) := by
  fin_cases j
  · exact R.trans_one_points.1
  · exact R.trans_one_points.2
  · exact R.trans_one_exceptional.1
  · exact R.trans_one_exceptional.2

/-- The half turns about neighbouring marked points. -/
def half : Fin 3 → markedDiffeomorphismGroup o (P : Set M) :=
  ![R.word (.of false), R.word (.of true), R.quarter * R.word (.of true) * R.quarter⁻¹]

/-- A half turn exchanges two neighbouring marked points. -/
theorem half_point (i : Fin 3) (j : Fin 4) :
    (R.half i : M ≃ₜ M) (R.point j) = R.point (Equiv.swap i.castSucc i.succ j) := by
  have hr : ∀ b z, (R.word (.of b) : M ≃ₜ M) (R.chart z) = R.chart ((turn b : ℂ ≃ₜ ℂ) z) :=
    fun b z => by
      rw [← (R.word_spec (.of b)).2, turnDiffeo, FreeGroup.lift_apply_of]
  obtain ⟨hl0, hlm, hl1⟩ := turn_apply false
  obtain ⟨hr0, hr1, hrm⟩ := turn_apply true
  simp only [cond_false, cond_true] at hl0 hlm hl1 hr0 hr1 hrm
  have h0 : ∀ j, (R.word (.of false) : M ≃ₜ M) (R.point j) =
      R.point (Equiv.swap 0 1 j) := fun j => by
    fin_cases j
    · exact (hr _ _).trans (congrArg R.chart hlm)
    · exact (hr _ _).trans (congrArg R.chart hl0)
    · exact (hr _ _).trans (congrArg R.chart hl1)
    · exact (R.word_spec _).1
  have h1 : ∀ j, (R.word (.of true) : M ≃ₜ M) (R.point j) =
      R.point (Equiv.swap 1 2 j) := fun j => by
    fin_cases j
    · exact (hr _ _).trans (congrArg R.chart hrm)
    · exact (hr _ _).trans (congrArg R.chart hr0)
    · exact (hr _ _).trans (congrArg R.chart hr1)
    · exact (R.word_spec _).1
  fin_cases i
  · exact h0 j
  · exact h1 j
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, (sub_add_cancel j 1).symm⟩
    show (R.quarter : M ≃ₜ M) ((R.word (.of true) : M ≃ₜ M)
      ((R.quarter : M ≃ₜ M).symm (R.point (k + 1)))) = _
    rw [← R.quarter_point, Homeomorph.symm_apply_apply, h1, R.quarter_point]
    congr 1
    revert k
    decide

/-- The square of the quarter turn is read as `z ↦ -1 / z`. -/
theorem quarter_quarter_chart {z : ℂ} (hz : z ≠ 0) :
    (R.quarter : M ≃ₜ M) ((R.quarter : M ≃ₜ M) (R.chart z)) = R.chart (-1 / z) := by
  show R.trans 1 1 (R.trans 1 1 (R.chart z)) = _
  rcases eq_or_ne z 1 with rfl | h1
  · rw [R.trans_one_exceptional.1, R.trans_one_exceptional.2, div_one]
  · have h : 1 - z ≠ 0 := sub_ne_zero.2 h1.symm
    have h2 : (z + 1) / (1 - z) ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq h]
      intro h3
      exact hz (by linear_combination h3 / 2)
    have h3 : 1 - (z + 1) / (1 - z) ≠ 0 := sub_ne_zero.2 h2.symm
    rw [R.trans_one_chart h1, R.trans_one_chart h2]
    congr 1
    rw [div_eq_div_iff h3 hz]
    field_simp
    ring

/-- The left half turn commutes with its conjugate by the square of the quarter turn: each rests
where the other moves. -/
theorem commute_conj : Commute (R.word (.of false))
    (R.quarter * (R.quarter * R.word (.of false) * R.quarter⁻¹) * R.quarter⁻¹) := by
  set S := R.word (.of false)
  have hS : ∀ z : ℂ, 1 ≤ ‖z + 1 / 2‖ → (S : M ≃ₜ M) (R.chart z) = R.chart z := fun z hz => by
    rw [← (R.word_spec (.of false)).2, turnDiffeo, FreeGroup.lift_apply_of]
    exact congrArg R.chart (turnPath_of_one_le (by simpa [twistCentre] using hz) _)
  have hq : ∀ m, (R.quarter : M ≃ₜ M).symm ((R.quarter : M ≃ₜ M).symm m) =
      (R.quarter : M ≃ₜ M) ((R.quarter : M ≃ₜ M) m) := fun m => by
    rw [Homeomorph.symm_apply_eq, Homeomorph.symm_apply_eq]
    exact (R.iterate_trans m).symm
  have hd : Equiv.Perm.Disjoint (S : M ≃ₜ M).toEquiv
      ((R.quarter * (R.quarter * S * R.quarter⁻¹) * R.quarter⁻¹ :
        markedDiffeomorphismGroup o (P : Set M)) : M ≃ₜ M).toEquiv := fun m => by
    refine or_iff_not_imp_left.2 fun hm => ?_
    show (R.quarter : M ≃ₜ M) ((R.quarter : M ≃ₜ M) ((S : M ≃ₜ M) ((R.quarter : M ≃ₜ M).symm
      ((R.quarter : M ≃ₜ M).symm m)))) = m
    have hfix : (S : M ≃ₜ M) ((R.quarter : M ≃ₜ M).symm ((R.quarter : M ≃ₜ M).symm m)) =
        (R.quarter : M ≃ₜ M).symm ((R.quarter : M ≃ₜ M).symm m) := by
      rw [hq]
      rcases R.eq_pole_or m with rfl | ⟨z, rfl⟩
      · exact absurd (R.word_spec _).1 hm
      · rcases eq_or_ne z 0 with rfl | hz
        · rw [show R.chart 0 = R.point 1 from rfl, R.quarter_point, R.quarter_point]
          exact (R.word_spec _).1
        · rw [R.quarter_quarter_chart hz]
          refine hS _ ?_
          have h1 : ‖z + 1 / 2‖ < 1 := not_le.1 fun h => hm (hS z h)
          have h2 : Complex.normSq (z + 1 / 2) < 1 := by
            rw [Complex.normSq_eq_norm_sq]
            nlinarith [norm_nonneg (z + 1 / 2)]
          rw [show -1 / z + 1 / 2 = (z - 2) / (2 * z) by field_simp; ring, norm_div,
            one_le_div (norm_pos_iff.2 (mul_ne_zero two_ne_zero hz)), Complex.norm_def,
            Complex.norm_def]
          refine Real.sqrt_le_sqrt ?_
          rw [Complex.normSq_apply] at h2 ⊢
          rw [Complex.normSq_apply]
          simp at h2 ⊢
          nlinarith
    rw [hfix, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  exact Subtype.ext (Homeomorph.ext fun m => Equiv.ext_iff.1 hd.commute.eq m)

/-- The word of one letter is read as the half turn. -/
theorem reads_word_of (b : Bool) : Reads R.chart (R.word (.of b)) (turn b) := by
  have h := (R.word_spec (.of b)).2
  rwa [turnDiffeo, FreeGroup.lift_apply_of] at h

/-- The half turns satisfy the relations of Birman's presentation. -/
theorem lift_half_eq_one {x : FreeGroup (Fin 3)} (hx : x ∈ Surface.SphereFour.relators) :
    FreeGroup.lift (fun i => MappingClassGroup.mk o (P : Set M) (R.half i)) x = 1 := by
  set r := MappingClassGroup.mk o (P : Set M) R.quarter with hr
  set a := MappingClassGroup.mk o (P : Set M) (R.half 0) with ha
  set b := MappingClassGroup.mk o (P : Set M) (R.half 1) with hb
  set c := MappingClassGroup.mk o (P : Set M) (R.half 2) with hc
  have hwa : R.wordClass (.of false) = a := rfl
  have hwb : R.wordClass (.of true) = b := rfl
  have hra : r * a * r⁻¹ = b := by
    rw [hr, ha, ← map_inv, ← map_mul, ← map_mul]
    exact R.mk_quarter_conj (R.word_spec _).1 (R.reads_word_of false) (R.word_spec _).1
      (R.reads_word_of true)
  have hrb : r * b * r⁻¹ = c := by
    rw [hr, hb, ← map_inv, ← map_mul, ← map_mul]
    rfl
  have hab : a * b * a = b * a * b := by
    have h : R.wordClass (.of false * .of true * .of false *
        (.of true * .of false * .of true)⁻¹) = 1 := by
      rw [R.wordClass_eq_one_iff]
      norm_num [IsScalar, map_mul, map_inv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
        adjugate_fin_two]
    simpa only [map_mul, map_inv, mul_inv_eq_one, hwa, hwb] using h
  have hbc : b * c * b = c * b * c := by
    have conj : ∀ x y z, r * (x * y * z) * r⁻¹ = r * x * r⁻¹ * (r * y * r⁻¹) * (r * z * r⁻¹) :=
      fun x y z => by group
    have h := congrArg (fun y => r * y * r⁻¹) hab
    rwa [conj, conj, hra, hrb] at h
  have hac : a * c = c * a := by
    have h := (R.commute_conj.map (MappingClassGroup.mk o (P : Set M))).eq
    rwa [show MappingClassGroup.mk o (P : Set M) (R.quarter * (R.quarter * R.word (.of false) *
      R.quarter⁻¹) * R.quarter⁻¹) = c by
        simp only [map_mul, map_inv]
        exact (congrArg (fun y => r * y * r⁻¹) hra).trans hrb] at h
  have hcomm : ∀ {g : markedDiffeomorphismGroup o (P : Set M)}, (g : M ≃ₜ M) R.pole = R.pole →
      MappingClassGroup.mk o _ g * a = a * MappingClassGroup.mk o _ g →
      MappingClassGroup.mk o _ g * b = b * MappingClassGroup.mk o _ g →
      MappingClassGroup.mk o _ g = 1 := fun hg h1 h2 => R.mk_eq_one_of_commute hg fun i => by
    cases i
    · exact h1
    · exact h2
  have hra' : r * a = b * r := by rw [← hra]; group
  have hrb' : r * b = c * r := by rw [← hrb]; group
  have hδ : a * b * c = r := by
    have h := hcomm (g := R.quarter⁻¹ * (R.half 0 * R.half 1 * R.half 2)) (by
      refine (R.quarter : M ≃ₜ M).symm_apply_eq.2 ?_
      show (R.half 0 : M ≃ₜ M) ((R.half 1 : M ≃ₜ M) ((R.half 2 : M ≃ₜ M) (R.point 3))) =
        (R.quarter : M ≃ₜ M) (R.point 3)
      rw [R.half_point, R.half_point, R.half_point, R.quarter_point]
      rfl)
    simp only [map_mul, map_inv] at h
    refine (inv_mul_eq_one.1 (h ?_ ?_)).symm
    · calc r⁻¹ * (a * b * c) * a = r⁻¹ * (a * b * (a * c)) := by rw [hac]; group
        _ = r⁻¹ * b * (a * b * c) := by rw [← mul_assoc (a * b), hab]; group
        _ = a * (r⁻¹ * (a * b * c)) := by rw [← hra]; group
    · calc r⁻¹ * (a * b * c) * b = r⁻¹ * (a * (b * c * b)) := by group
        _ = r⁻¹ * (a * c * b * c) := by rw [hbc]; group
        _ = r⁻¹ * c * (a * b * c) := by rw [hac]; group
        _ = b * (r⁻¹ * (a * b * c)) := by rw [← hrb]; group
  have hε : c * b * a = r⁻¹ := by
    have h := hcomm (g := R.half 2 * R.half 1 * R.half 0 * R.quarter) (by
      show (R.half 2 : M ≃ₜ M) ((R.half 1 : M ≃ₜ M) ((R.half 0 : M ≃ₜ M)
        ((R.quarter : M ≃ₜ M) (R.point 3)))) = R.point 3
      rw [R.quarter_point, R.half_point, R.half_point, R.half_point]
      rfl)
    simp only [map_mul] at h
    refine eq_inv_of_mul_eq_one_left (h ?_ ?_)
    · calc c * b * a * r * a = c * (b * a * b) * r := by rw [mul_assoc _ r, hra']; group
        _ = c * a * b * a * r := by rw [← hab]; group
        _ = a * (c * b * a * r) := by rw [← hac]; group
    · calc c * b * a * r * b = c * b * (a * c) * r := by rw [mul_assoc _ r, hrb']; group
        _ = c * b * c * a * r := by rw [hac]; group
        _ = b * (c * b * a * r) := by rw [← hbc]; group
  simp only [Surface.SphereFour.relators, mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, mul_inv_eq_one]
  · exact hab
  · exact hbc
  · exact hac
  · calc a * b * c * c * b * a = a * b * c * (c * b * a) := by group
      _ = 1 := by rw [hδ, hε, mul_inv_cancel]
  · refine (congrArg (· ^ 4) hδ).trans ?_
    rw [hr, ← map_pow, R.quarter_pow_four, map_one]

/-- The half-twists of the presentation as half turns of the surface. -/
def hom : Surface.SphereFour.Mod →* Canon.MappingClassGroup o (P : Set M) :=
  PresentedGroup.toGroup fun _ => R.lift_half_eq_one

/-- A half-twist goes to the half turn. -/
theorem hom_halfTwist (i : Fin 3) :
    R.hom (Surface.SphereFour.halfTwist i) = MappingClassGroup.mk o _ (R.half i) :=
  PresentedGroup.toGroup.of fun _ => R.lift_half_eq_one

/-- The words in the first two half-twists go to the words in the half turns of the plane. -/
theorem hom_lift (u : FreeGroup Bool) :
    R.hom (FreeGroup.lift (fun b => Surface.SphereFour.halfTwist (cond b 1 0)) u) =
      R.wordClass u := by
  refine DFunLike.congr_fun (f := R.hom.comp (FreeGroup.lift fun b =>
    Surface.SphereFour.halfTwist (cond b 1 0))) (FreeGroup.ext_hom _ _ fun b => ?_) u
  rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, hom_halfTwist]
  cases b <;> rfl

omit [T2Space M] [CompactSpace M] in
/-- The marked points are the four points. -/
theorem exists_equiv_point : ∃ e : Fin 4 ≃ (P : Set M), ∀ j, (e j : M) = R.point j := by
  have hi := R.isPlaneChart.isOpenEmbedding.injective
  have hn := R.chart_ne_pole
  have hinj : Injective R.point := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [point, hn, (hn _).symm, hi.eq_iff] at h ⊢ <;>
      norm_num at h
  have hr : range R.point = (P : Set M) := by
    rw [R.coe_eq]
    ext x
    simp [point, points, eq_comm]
    tauto
  exact ⟨(Equiv.ofInjective _ hinj).trans (Equiv.setCongr hr), fun j => rfl⟩

/-- The homomorphism is bijective. -/
theorem bijective_hom : Bijective R.hom := by
  obtain ⟨f, hf, hfs⟩ := Surface.SphereFour.Sanity.exists_hom_perm
  obtain ⟨e, he⟩ := R.exists_equiv_point
  have hperm : ∀ x, MappingClassGroup.perm o (P : Set M) (R.hom x) = e.permCongrHom (f x) := by
    refine DFunLike.congr_fun (f := (MappingClassGroup.perm o (P : Set M)).comp R.hom)
      (g := e.permCongrHom.toMonoidHom.comp f)
      (MonoidHom.eq_of_eqOn_dense Surface.SphereFour.Sanity.closure_range_halfTwist ?_)
    rintro _ ⟨i, rfl⟩
    refine Equiv.ext fun p => Subtype.ext ?_
    obtain ⟨j, rfl⟩ := e.surjective p
    rw [MonoidHom.comp_apply, hom_halfTwist, MappingClassGroup.coe_perm_mk_apply, he, R.half_point]
    show _ = (e (f _ (e.symm (e j))) : M)
    rw [e.symm_apply_apply, hf, he]
  refine ⟨(injective_iff_map_eq_one _).2 fun x hx => ?_, fun y => ?_⟩
  · have h1 : f x = 1 := e.permCongrHom.injective (by rw [← hperm, hx, map_one, map_one])
    obtain ⟨w, rfl⟩ := exists_squares_of_perm_eq_one hf h1
    have h2 : FreeGroup.lift (fun b => Surface.SphereFour.halfTwist (cond b 1 0) ^ 2) w =
        FreeGroup.lift (fun b => Surface.SphereFour.halfTwist (cond b 1 0)) (squareWord w) := by
      refine DFunLike.congr_fun (g := (FreeGroup.lift fun b =>
        Surface.SphereFour.halfTwist (cond b 1 0)).comp squareWord)
        (FreeGroup.ext_hom _ _ fun b => ?_) w
      simp [squareWord]
    rw [h2, hom_lift, wordClass_eq_one_iff] at hx
    rw [eq_one_of_scalar_squareWord hx, map_one]
  · obtain ⟨g, rfl⟩ := MappingClassGroup.mk_surjective o (P : Set M) y
    obtain ⟨x, hx⟩ : ∃ x, MappingClassGroup.perm o (P : Set M) (R.hom x) (e 3) =
        MappingClassGroup.perm o (P : Set M) (MappingClassGroup.mk o _ g) (e 3) := by
      obtain ⟨x, hx⟩ := hfs (Equiv.swap 3
        (e.symm (MappingClassGroup.perm o (P : Set M) (MappingClassGroup.mk o _ g) (e 3))))
      refine ⟨x, ?_⟩
      rw [hperm, hx]
      show e (Equiv.swap _ _ (e.symm (e 3))) = _
      rw [e.symm_apply_apply, Equiv.swap_apply_left, e.apply_symm_apply]
    obtain ⟨k, hk⟩ := MappingClassGroup.mk_surjective o (P : Set M) (R.hom x)
    have hfix : ((k⁻¹ * g : markedDiffeomorphismGroup o (P : Set M)) : M ≃ₜ M) R.pole = R.pole := by
      refine (k : M ≃ₜ M).symm_apply_eq.2 ?_
      rw [← hk] at hx
      have h := (congrArg Subtype.val hx).symm
      rwa [MappingClassGroup.coe_perm_mk_apply, MappingClassGroup.coe_perm_mk_apply, he] at h
    obtain ⟨u, hu⟩ := R.exists_wordClass_eq hfix
    refine ⟨x * FreeGroup.lift (fun b => Surface.SphereFour.halfTwist (cond b 1 0)) u, ?_⟩
    rw [map_mul, hom_lift, hu, ← hk, ← map_mul, mul_inv_cancel_left]

/-- **Birman's theorem** for four points of a sphere: the half turns about neighbouring marked
points generate the mapping class group, with the relations of the presentation. -/
def mulEquiv : Surface.SphereFour.Mod ≃* Canon.MappingClassGroup o (P : Set M) :=
  MulEquiv.ofBijective R.hom R.bijective_hom

end RealChart

end Checks.SphereFour
