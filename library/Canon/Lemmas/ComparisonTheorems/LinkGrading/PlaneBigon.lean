/-
The link Floer complex of a line and a circle in the plane, which bound one bigon.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.HeegaardFloer.BigonDifferential
import Canon.Lemmas.HeegaardFloer.CoefficientDiffeomorph
import Canon.Lemmas.HeegaardFloer.ComplexTransport

/-!
# A line and a circle in the plane

The real axis and the unit circle without the point `-i` meet in `-1` and `1` and bound one bigon,
the upper half of the unit disc.  The file has the two generators, the Maslov index and the
multiplicities of all classes of Whitney disks in the first symmetric product of the plane, and the
number of holomorphic disks for the complex structure.
-/

open FloerAnalysis HeegaardFloer

open scoped Manifold ContDiff

namespace ComparisonTheorems.LinkGrading.PlaneBigon

/-! ### The generators -/

/-- The real axis, as a family of one curve. -/
abbrev line : Fin 1 → Set ℂ := fun _ => {p | p.im = 0}

/-- The unit circle without the point `-i`, as a family of one curve. -/
abbrev arc : Fin 1 → Set ℂ := fun _ => {p | ‖p‖ = 1 ∧ p ≠ -Complex.I}

/-- The points of the two tori in the plane, carried to its first symmetric product. -/
noncomputable abbrev toSym : ↥(PlaneModel.realAxisTorus ∩ PlaneModel.puncturedCircleTorus) ≃
    ↥(torus line ∩ torus arc) :=
  ComplexTransport.generatorEquiv (CoefficientDiffeomorph.plane ω).toEquiv
    (CoefficientDiffeomorph.plane_apply ω) line arc

/-- The generator `-1`. -/
noncomputable abbrev left : ↥(torus line ∩ torus arc) := toSym PlaneModel.genMinus

/-- The generator `1`. -/
noncomputable abbrev right : ↥(torus line ∩ torus arc) := toSym PlaneModel.genPlus

/-- The two generators differ. -/
theorem left_ne_right : left ≠ right := toSym.injective.ne PlaneModel.genMinus_ne_genPlus

/-- There are no other generators. -/
theorem eq_left_or_eq_right (x : ↥(torus line ∩ torus arc)) : x = left ∨ x = right := by
  obtain ⟨x, rfl⟩ := toSym.surjective x
  exact (PlaneModel.eq_genMinus_or_eq_genPlus x).imp (congrArg _) (congrArg _)

/-- There are finitely many generators. -/
instance : Finite ↥(torus line ∩ torus arc) :=
  Set.finite_univ_iff.1 ((Set.toFinite {left, right}).subset fun x _ => eq_left_or_eq_right x)

/-- An element of the vector space on the two generators is the sum of its two terms. -/
theorem eq_smul_add_smul (c : ↥(torus line ∩ torus arc) →₀ ZMod 2) :
    c = c left • Finsupp.single left 1 + c right • Finsupp.single right 1 := by
  refine Finsupp.ext fun y => ?_
  rcases eq_left_or_eq_right y with rfl | rfl
  · simp [Finsupp.single_eq_of_ne left_ne_right]
  · simp [Finsupp.single_eq_of_ne left_ne_right.symm]

/-! ### The classes of Whitney disks -/

/-- The point `p` lies off the line and the circle. -/
abbrev OffCurves (p : ℂ) : Prop := p.im ≠ 0 ∧ ‖p‖ ≠ 1

/-- The point `p` lies in the bigon. -/
abbrev InBigon (p : ℂ) : Prop := ‖p‖ < 1 ∧ 0 < p.im

/-- A point off the curves and off the bigon lies in the lower half of the disc or outside it. -/
theorem off_of_not_inBigon {p : ℂ} (hp : OffCurves p) (h : ¬ InBigon p) :
    ‖p‖ < 1 ∧ p.im < 0 ∨ 1 < ‖p‖ ∧ p.im ≠ 0 := by
  rcases hp.2.lt_or_gt with h1 | h1
  · exact Or.inl ⟨h1, hp.1.lt_or_gt.resolve_right fun h2 => h ⟨h1, h2⟩⟩
  · exact Or.inr ⟨h1, hp.1⟩

/-- The point `i / 2` lies in the bigon. -/
theorem offCurves_and_inBigon : OffCurves (Complex.I / 2) ∧ InBigon (Complex.I / 2) := by
  have h : ‖Complex.I / 2‖ = 1 / 2 := by simp
  have h' : (Complex.I / 2).im = 1 / 2 := by simp
  rw [OffCurves, InBigon, h, h']
  norm_num

/-- The point `-i / 2` lies off the bigon. -/
theorem offCurves_and_not_inBigon :
    OffCurves (-Complex.I / 2) ∧ ¬ InBigon (-Complex.I / 2) := by
  have h : ‖-Complex.I / 2‖ = 1 / 2 := by simp
  have h' : (-Complex.I / 2).im = -1 / 2 := by simp
  rw [OffCurves, InBigon, h, h']
  norm_num

open Classical in
/-- The function with the value `1` at `-1` and `0` at `1`. -/
noncomputable def grade (x : ↥(torus line ∩ torus arc)) : ℤ := if x = left then 1 else 0

/-- The value at `-1`. -/
theorem grade_left : grade left = 1 := if_pos rfl

/-- The value at `1`. -/
theorem grade_right : grade right = 0 := if_neg left_ne_right.symm

open Classical in
/-- The Maslov index and the multiplicities of a class of Whitney disks are given by its ends: the
class runs `grade x - grade y` times over the bigon. -/
theorem eq_grade_sub_grade (x y : ↥(torus line ∩ torus arc))
    (φ : WhitneyClass (torus line) (torus arc) (x : SymmetricProductSpace ℂ 1) y) :
    (∀ μ, IsMaslovIndex line arc φ μ → μ = grade x - grade y) ∧ ∀ p, OffCurves p →
      ∀ n, IsClassMultiplicity line arc p φ n → n = if InBigon p then grade x - grade y else 0 := by
  obtain ⟨x, rfl⟩ := toSym.surjective x
  obtain ⟨y, rfl⟩ := toSym.surjective y
  obtain ⟨ψ, rfl⟩ := (MaslovTransport.classEquiv (CoefficientDiffeomorph.plane ω).toHomeomorph
    (CoefficientDiffeomorph.plane_apply ω) line arc (x : Fin 1 → ℂ) y).surjective φ
  have hμ := fun μ => ComplexTransport.hasClassMaslovIndex_classEquiv_iff
    (CoefficientDiffeomorph.plane ω) (CoefficientDiffeomorph.plane_apply ω) line arc ψ μ
  have hn := fun p n => ComplexTransport.hasClassMultiplicity_classEquiv_iff
    (CoefficientDiffeomorph.plane ω).toHomeomorph (CoefficientDiffeomorph.plane_apply ω) line arc p
    ψ n
  refine ⟨fun μ h => ?_, fun p hp n h => ?_⟩
  · replace h := (hμ μ).1 h
    rcases PlaneModel.eq_genMinus_or_eq_genPlus x with rfl | rfl <;>
      rcases PlaneModel.eq_genMinus_or_eq_genPlus y with rfl | rfl
    · rw [(PlaneModel.hasClassMaslovIndex_same_iff _ _ _).1 h, sub_self]
    · rw [(PlaneModel.hasClassMaslovIndex_bigon_iff _ _).1 h, grade_left, grade_right, sub_zero]
    · obtain ⟨u, hu, -, h⟩ := h
      rw [(PlaneModel.hasMaslovIndex_iff_neg_one_of_isWhitneyDisk hu).1 h, grade_left, grade_right,
        zero_sub]
    · rw [(PlaneModel.hasClassMaslovIndex_same_iff _ _ _).1 h, sub_self]
  · replace h := (hn p n).1 h
    split_ifs with h1
    · rcases PlaneModel.eq_genMinus_or_eq_genPlus x with rfl | rfl <;>
        rcases PlaneModel.eq_genMinus_or_eq_genPlus y with rfl | rfl
      · rw [PlaneModel.eq_zero_of_hasClassMultiplicity_of_im_pos h1.1 h1.2 h, sub_self]
      · rw [PlaneModel.eq_one_of_hasClassMultiplicity_of_im_pos h1.1 h1.2 h, grade_left,
          grade_right, sub_zero]
      · rw [PlaneModel.eq_neg_one_of_hasClassMultiplicity_of_im_pos h1.1 h1.2 h, grade_left,
          grade_right, zero_sub]
      · rw [PlaneModel.eq_zero_of_hasClassMultiplicity_of_im_pos h1.1 h1.2 h, sub_self]
    · rcases PlaneModel.eq_genMinus_or_eq_genPlus x with rfl | rfl <;>
        rcases PlaneModel.eq_genMinus_or_eq_genPlus y with rfl | rfl <;>
        exact PlaneModel.eq_zero_of_hasClassMultiplicity_of_off (off_of_not_inBigon hp h1) h

/-- The class of the bigon, from `-1` to `1`. -/
noncomputable def bigon :
    WhitneyClass (torus line) (torus arc) (left : SymmetricProductSpace ℂ 1) right :=
  MaslovTransport.classEquiv (CoefficientDiffeomorph.plane ω).toHomeomorph
    (CoefficientDiffeomorph.plane_apply ω) line arc _ _ PlaneModel.bigonClass

/-- The bigon has Maslov index one. -/
theorem isMaslovIndex_bigon_iff (μ : ℤ) : IsMaslovIndex line arc bigon μ ↔ μ = 1 :=
  (ComplexTransport.hasClassMaslovIndex_classEquiv_iff (CoefficientDiffeomorph.plane ω)
    (CoefficientDiffeomorph.plane_apply ω) line arc _ μ).trans
    (PlaneModel.hasClassMaslovIndex_bigon_iff _ μ)

open Classical in
/-- The bigon has multiplicity one at its points and zero at the others. -/
theorem isClassMultiplicity_bigon_iff {p : ℂ} (hp : OffCurves p) (n : ℤ) :
    IsClassMultiplicity line arc p bigon n ↔ n = if InBigon p then 1 else 0 := by
  refine (ComplexTransport.hasClassMultiplicity_classEquiv_iff
    (CoefficientDiffeomorph.plane ω).toHomeomorph (CoefficientDiffeomorph.plane_apply ω) line arc p
    _ n).trans ?_
  split_ifs with h
  · exact PlaneModel.hasClassMultiplicity_bigonClass_iff_of_im_pos h.1 h.2
  · exact PlaneModel.hasClassMultiplicity_bigonClass_iff_of_off (off_of_not_inBigon hp h)

/-- The bigon avoids the points of a family exactly when none of them lies in it. -/
theorem isWFree_bigon_iff {k : ℕ} {w : Fin k → ℂ} (hw : ∀ i, OffCurves (w i)) :
    IsWFree line arc w bigon ↔ ∀ i, ¬ InBigon (w i) := by
  refine forall_congr' fun i => ?_
  simp only [isClassMultiplicity_bigon_iff (hw i)]
  by_cases h : InBigon (w i)
  all_goals simp [h]

/-! ### The holomorphic disks -/

/-- The complex structure of the first symmetric product of the plane. -/
noncomputable abbrev symJ : ℝ → ∀ x : SymmetricProductSpace ℂ 1,
    TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x :=
  fun _ _ => (Complex.I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ

open Classical in
/-- Among the classes from `-1` to `1` of Maslov index one that satisfy `P`, only the bigon has a
holomorphic disk, and it has one. -/
theorem finsum_ncard_left_right
    (P : WhitneyClass (torus line) (torus arc) (left : SymmetricProductSpace ℂ 1) right → Prop) :
    (∑ᶠ φ ∈ {φ | (∀ μ, IsMaslovIndex line arc φ μ ↔ μ = 1) ∧ P φ},
      ((unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) symJ (torus line) (torus arc) left right φ).ncard :
        ZMod 2)) = if P bigon then 1 else 0 := by
  have h1 := ComplexTransport.diskCount_classEquiv (CoefficientDiffeomorph.plane ω)
    (CoefficientDiffeomorph.plane_apply ω) line arc (ModuliTransport.intertwines_smul_I _)
    (PlaneModel.genMinus : Fin 1 → ℂ) (PlaneModel.genPlus : Fin 1 → ℂ)
    (P := fun ψ => (∀ μ, IsMaslovIndex line arc (MaslovTransport.classEquiv
      (CoefficientDiffeomorph.plane ω).toHomeomorph (CoefficientDiffeomorph.plane_apply ω) line arc
      _ _ ψ) μ → μ = 1) ∧ P (MaslovTransport.classEquiv
      (CoefficientDiffeomorph.plane ω).toHomeomorph (CoefficientDiffeomorph.plane_apply ω) line arc
      _ _ ψ))
    (P' := fun φ => (∀ μ, IsMaslovIndex line arc φ μ → μ = 1) ∧ P φ) fun φ => Iff.rfl
  have h2 : (∑ᶠ φ ∈ {φ | (∀ μ, IsMaslovIndex line arc φ μ ↔ μ = 1) ∧ P φ},
      ((unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) symJ (torus line) (torus arc) left right φ).ncard :
        ZMod 2)) = diskCount SymmetricProductSpace.mk line arc symJ
          (left : SymmetricProductSpace ℂ 1) right
          fun φ => (∀ μ, IsMaslovIndex line arc φ μ → μ = 1) ∧ P φ := by
    rw [finsum_mem_def]
    refine finsum_congr fun φ => ?_
    rw [Set.indicator]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd ⟨(h₁.1 1).2 rfl, fun μ => (h₁.1 μ).1, h₁.2⟩ h₂
    · exact absurd ⟨fun μ => ⟨h₂.2.1 μ, fun e => e ▸ h₂.1⟩, h₂.2.2⟩ h₁
    · rfl
  refine h2.trans (h1.trans ?_)
  split_ifs with h
  · exact PlaneModel.diskCount_bigon_of_pos ⟨fun μ => (isMaslovIndex_bigon_iff μ).1, h⟩
  · exact PlaneModel.diskCount_bigon_of_neg fun h' => h h'.2

/-- A class of Maslov index one goes from `-1` to `1`. -/
theorem eq_left_and_eq_right {x y : ↥(torus line ∩ torus arc)}
    {φ : WhitneyClass (torus line) (torus arc) (x : SymmetricProductSpace ℂ 1) y}
    (h : IsMaslovIndex line arc φ 1) : x = left ∧ y = right := by
  have h1 := (eq_grade_sub_grade x y φ).1 1 h
  rcases eq_left_or_eq_right x with rfl | rfl <;> rcases eq_left_or_eq_right y with rfl | rfl <;>
    simp [grade_left, grade_right] at h1 ⊢

open Classical in
/-- A differential that counts the disks of index one in the classes with `P` sends `-1` to `1` when
the bigon has `P`, and to zero otherwise. -/
theorem finsum_single_left (P : ∀ y : ↥(torus line ∩ torus arc),
      WhitneyClass (torus line) (torus arc) (left : SymmetricProductSpace ℂ 1) y → Prop) :
    ∑ᶠ y, Finsupp.single y (∑ᶠ φ ∈ {φ | (∀ μ, IsMaslovIndex line arc φ μ ↔ μ = 1) ∧ P y φ},
      ((unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) symJ (torus line) (torus arc) left y φ).ncard :
        ZMod 2)) = Finsupp.single right (if P right bigon then 1 else 0) := by
  rw [finsum_eq_single _ right, finsum_ncard_left_right]
  intro y hy
  rw [Finsupp.single_eq_zero]
  exact finsum_mem_eq_zero_of_forall_eq_zero fun φ hφ =>
    absurd (eq_left_and_eq_right ((hφ.1 1).2 rfl)).2 hy

/-- A differential that counts disks of index one sends `1` to zero. -/
theorem finsum_single_right (P : ∀ y : ↥(torus line ∩ torus arc),
      WhitneyClass (torus line) (torus arc) (right : SymmetricProductSpace ℂ 1) y → Prop) :
    ∑ᶠ y, Finsupp.single y (∑ᶠ φ ∈ {φ | (∀ μ, IsMaslovIndex line arc φ μ ↔ μ = 1) ∧ P y φ},
      ((unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) symJ (torus line) (torus arc) right y φ).ncard :
        ZMod 2)) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
  rw [Finsupp.single_eq_zero]
  exact finsum_mem_eq_zero_of_forall_eq_zero fun φ hφ =>
    absurd (eq_left_and_eq_right ((hφ.1 1).2 rfl)).1 left_ne_right.symm

end ComparisonTheorems.LinkGrading.PlaneBigon
