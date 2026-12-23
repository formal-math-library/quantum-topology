import Canon.CategoryTheory.Monoidal.Fusion.Core
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.RingTheory.SimpleModule.Rank
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.Monoidal.Rigid.FunctorCategory
import Mathlib.CategoryTheory.Linear.FunctorCategory

noncomputable section

universe w v u

namespace FusionCoreSanity

open CategoryTheory MonoidalCategory

attribute [local instance] LieRing.ofAssociativeRing

/-- The bracket of `ℚ` (commutator bracket) vanishes. -/
lemma lie_rat (x y : ℚ) : ⁅x, y⁆ = 0 := by rw [Ring.lie_def, mul_comm, sub_self]

/-- The coadjoint action on `ℚ*` vanishes. -/
lemma coadjoint_rat (x : ℚ) (ξ : Module.Dual ℚ ℚ) : ⁅x, ξ⁆ = 0 :=
  LinearMap.ext fun y => by simp [lie_rat]

/-- `q(ξ) = ξ(1)²` on `ℚ*`. -/
def qSq : QuadraticForm ℚ (Module.Dual ℚ ℚ) := QuadraticMap.sq.comp (Module.Dual.eval ℚ ℚ 1)

lemma qSq_apply (ξ : Module.Dual ℚ ℚ) : qSq ξ = ξ 1 * ξ 1 := rfl

/-- The metric Lie coalgebra `(ℚ*, ξ ↦ ξ(1)²)`. -/
def metricCoalg : PreMetricLieCoalgebra ℚ ℚ where
  form := qSq
  polar_lie_self x ξ := by rw [coadjoint_rat, QuadraticMap.polar_zero_left]

/-- The pre-metric Lie coalgebra `(ℚ*, 0)`. -/
def zeroCoalg : PreMetricLieCoalgebra ℚ ℚ where
  form := 0
  polar_lie_self x ξ := by rw [coadjoint_rat, QuadraticMap.polar_zero_left]

/-- The zero Lie subcoalgebra. -/
def botS : LieSubcoalgebra ℚ ℚ := ⟨⊥, fun x y _ => by rw [lie_rat]; exact zero_mem _⟩

/-- The whole coalgebra as a Lie subcoalgebra. -/
def topS : LieSubcoalgebra ℚ ℚ := ⟨⊤, fun x y _ => by rw [lie_rat]; exact zero_mem _⟩

lemma mem_ideal_botS (y : ℚ) : y ∈ botS.dualCoannihilatorIdeal := by
  show y ∈ (⊥ : Submodule ℚ (Module.Dual ℚ ℚ)).dualCoannihilator
  rw [Submodule.mem_dualCoannihilator]
  intro φ hφ
  rw [(Submodule.mem_bot ℚ).1 hφ]
  rfl

/-- Degenerate case: `a = 0` is isotropic. Catches an isotropy that asks for a nonzero isotropic
vector (or a nonzero `a`) instead of `q|_a = 0`.
Catalogue: qt-con-pre-metric-lie-g-coalgebra-c-a-associated-to-an-isotropic-li. -/
theorem isIsotropic_botS : botS.IsIsotropic metricCoalg := by
  intro ξ hξ
  rw [(Submodule.mem_bot ℚ).1 hξ]
  exact QuadraticMap.map_zero _

/-- Non-instance: for `q(ξ) = ξ(1)²` the whole coalgebra is not isotropic. Catches an isotropy
that ignores the form (or tests the polar form only off the diagonal).
Catalogue: qt-con-pre-metric-lie-g-coalgebra-c-a-associated-to-an-isotropic-li. -/
theorem not_isIsotropic_topS : ¬ topS.IsIsotropic metricCoalg := by
  intro h
  have h1 : qSq LinearMap.id = 0 := h LinearMap.id Submodule.mem_top
  rw [qSq_apply] at h1
  norm_num at h1

/-- For the zero form the whole coalgebra is isotropic. Catches an isotropy not of the form
`q|_a = 0` (one isotropic vector, or `a = 0` only).
Catalogue: qt-def-maximal-isotropic-lie-subcoalgebra. -/
theorem isIsotropic_topS_zero : topS.IsIsotropic zeroCoalg := fun _ _ => rfl

/-- Test (DGNO Def. 5.3's metric case): for the metric form, `a = 0` is maximal isotropic.
Catches maximality compared against all larger subcoalgebras, not only isotropic ones.
Catalogue: qt-def-maximal-isotropic-lie-subcoalgebra. -/
theorem isMaximalIsotropic_botS : botS.IsMaximalIsotropic metricCoalg := by
  refine ⟨isIsotropic_botS, fun b hb _ ξ hξ => ?_⟩
  have h1 : ξ 1 * ξ 1 = 0 := hb ξ hξ
  have h2 : ξ = 0 :=
    LinearMap.ext_ring ((mul_self_eq_zero.1 h1).trans (LinearMap.zero_apply 1).symm)
  subst h2
  exact zero_mem _

/-- Non-instance: for the zero form, `a = 0` is not maximal isotropic (it lies in the isotropic
`C`). Catches a maximality that drops the comparison (isotropic alone).
Catalogue: qt-def-maximal-isotropic-lie-subcoalgebra. -/
theorem not_isMaximalIsotropic_botS_zero : ¬ botS.IsMaximalIsotropic zeroCoalg := by
  rintro ⟨_, h⟩
  have h1 := h topS isIsotropic_topS_zero bot_le (Submodule.mem_top (x := LinearMap.id))
  have h2 := congrArg (fun f : Module.Dual ℚ ℚ => f 1) ((Submodule.mem_bot ℚ).1 h1)
  simp at h2

/-- `C_0 = C` for the metric form: the reduction along `a = 0`, with `h = g` (the identity case
of the construction). -/
def metricReduction : metricCoalg.Reduction botS ℚ where
  toPreMetricLieCoalgebra := metricCoalg
  proj := botS.dualCoannihilatorIdeal.incl
  proj_surjective y := ⟨⟨y, mem_ideal_botS y⟩, rfl⟩
  proj_eq_zero_iff y := by
    refine ⟨fun hy η _ => ?_, fun H => ?_⟩
    · rw [LieIdeal.incl_apply] at hy
      rw [hy, map_zero]
    · have h1 := H LinearMap.id fun ξ hξ => by
        rw [(Submodule.mem_bot ℚ).1 hξ, QuadraticMap.polar_zero_left]
      simpa using h1
  form_eq ξ η hη := by
    have h1 : η = ξ := LinearMap.ext_ring (hη ⟨1, mem_ideal_botS 1⟩)
    subst h1
    rfl
  action := 0
  action_proj x y := by simp [lie_rat]

/-- Characterisation: no reduction exists along the non-isotropic `a = C`; the laws force
`q|_a = 0`. Catches a `Reduction` whose form law is missing or not tied to `q`.
Catalogue: qt-con-pre-metric-lie-g-coalgebra-c-a-associated-to-an-isotropic-li. -/
theorem isEmpty_reduction_topS : IsEmpty (metricCoalg.Reduction topS ℚ) := by
  refine ⟨fun R => ?_⟩
  have h1 := R.form_eq 0 LinearMap.id fun y =>
    ((Submodule.mem_dualCoannihilator (Φ := topS.toSubmodule) (y : ℚ)).1 y.2 LinearMap.id
      Submodule.mem_top).trans (LinearMap.zero_apply _).symm
  have h2 : metricCoalg.form LinearMap.id = 1 := by
    show qSq LinearMap.id = 1
    rw [qSq_apply]
    norm_num
  rw [QuadraticMap.map_zero, h2] at h1
  exact zero_ne_one h1

/-- `g = ℚ³`, abelian (commutator bracket of a commutative ring). -/
abbrev Q3 : Type := ℚ × ℚ × ℚ

lemma lie_q3 (x y : Q3) : ⁅x, y⁆ = 0 := by rw [Ring.lie_def, mul_comm, sub_self]

lemma coadjoint_q3 (x : Q3) (ξ : Module.Dual ℚ Q3) : ⁅x, ξ⁆ = 0 :=
  LinearMap.ext fun y => by simp [lie_q3]

/-- `q(ξ) = ξ(e₁) ξ(e₂) + ξ(e₃)²` on `ℚ³*`. -/
def qHyp : QuadraticForm ℚ (Module.Dual ℚ Q3) :=
  QuadraticMap.linMulLin (Module.Dual.eval ℚ Q3 (1, 0, 0)) (Module.Dual.eval ℚ Q3 (0, 1, 0)) +
    QuadraticMap.sq.comp (Module.Dual.eval ℚ Q3 (0, 0, 1))

lemma qHyp_apply (ξ : Module.Dual ℚ Q3) :
    qHyp ξ = ξ (1, 0, 0) * ξ (0, 1, 0) + ξ (0, 0, 1) * ξ (0, 0, 1) := rfl

lemma polar_qHyp (ξ η : Module.Dual ℚ Q3) : QuadraticMap.polar qHyp ξ η =
    ξ (1, 0, 0) * η (0, 1, 0) + η (1, 0, 0) * ξ (0, 1, 0) + 2 * (ξ (0, 0, 1) * η (0, 0, 1)) := by
  simp only [QuadraticMap.polar, qHyp_apply, LinearMap.add_apply]
  ring

/-- The pre-metric Lie coalgebra `(ℚ³*, ξ(e₁) ξ(e₂) + ξ(e₃)²)`. -/
def hypCoalg : PreMetricLieCoalgebra ℚ Q3 where
  form := qHyp
  polar_lie_self x ξ := by rw [coadjoint_q3, QuadraticMap.polar_zero_left]

lemma polar_hypCoalg (ξ η : Module.Dual ℚ Q3) : QuadraticMap.polar hypCoalg.form ξ η =
    ξ (1, 0, 0) * η (0, 1, 0) + η (1, 0, 0) * ξ (0, 1, 0) + 2 * (ξ (0, 0, 1) * η (0, 0, 1)) :=
  polar_qHyp ξ η

/-- `e₁* ∈ ℚ³*`. -/
def e1d : Module.Dual ℚ Q3 := LinearMap.fst ℚ ℚ (ℚ × ℚ)

/-- The isotropic line `a = ℚ e₁*`. -/
def lineS : LieSubcoalgebra ℚ Q3 := ⟨ℚ ∙ e1d, fun x y _ => by rw [lie_q3]; exact zero_mem _⟩

lemma mem_ideal_lineS (y : Q3) : y ∈ lineS.dualCoannihilatorIdeal ↔ y.1 = 0 := by
  show y ∈ (ℚ ∙ e1d).dualCoannihilator ↔ _
  rw [Submodule.mem_dualCoannihilator]
  refine ⟨fun h => h e1d (Submodule.mem_span_singleton_self _), fun h φ hφ => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hφ
  simp [e1d, h]

/-- `a = ℚ e₁*` is isotropic. -/
theorem isIsotropic_lineS : lineS.IsIsotropic hypCoalg := by
  intro ξ hξ
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hξ
  show qHyp (c • e1d) = 0
  simp [qHyp_apply, e1d]

/-- `proj : J = {y₁ = 0} ↠ ℚ`, `y ↦ y₃`, with kernel `ann(a^⊥) = ℚ e₂`. -/
def hypProj : lineS.dualCoannihilatorIdeal →ₗ⁅ℚ⁆ ℚ where
  toFun y := (y : Q3).2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {y z} := by
    have h : (⁅y, z⁆ : lineS.dualCoannihilatorIdeal) = 0 := Subtype.ext (lie_q3 y z)
    simp only [h, lie_rat]
    rfl

/-- The reduction of `(ℚ³*, ξ(e₁) ξ(e₂) + ξ(e₃)²)` along the isotropic line `a = ℚ e₁*`:
`C_a = a^⊥/a ≅ (ℚ*, ξ ↦ ξ(1)²)` (DGNO §5.1, `C_a := a^⊥/a` for an isotropic `a`; here `a ≠ 0`
and `C_a ≠ 0`, the hyperbolic plane is cancelled). -/
def hypReduction : hypCoalg.Reduction lineS ℚ where
  toPreMetricLieCoalgebra := metricCoalg
  proj := hypProj
  proj_surjective t := ⟨⟨(0, 0, t), (mem_ideal_lineS _).2 rfl⟩, rfl⟩
  proj_eq_zero_iff y := by
    have hy1 : (y : Q3).1 = 0 := (mem_ideal_lineS _).1 y.2
    refine ⟨fun hy η H => ?_, fun H => ?_⟩
    · have h2 : η (0, 1, 0) = 0 := by
        have := H e1d (Submodule.mem_span_singleton_self _)
        rw [polar_hypCoalg] at this
        simpa [e1d] using this
      have hy' : (y : Q3) = (y : Q3).2.1 • ((0, 1, 0) : Q3) := by
        ext
        · simp [hy1]
        · simp
        · change (y : Q3).2.2 = _ at hy
          simp [hy]
      rw [hy', map_smul, h2, smul_zero]
    · have h1 := H ((LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ))) fun ξ hξ => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hξ
        rw [polar_hypCoalg]
        simp [e1d]
      exact h1
  form_eq ξ η hη := by
    have h2 := hη ⟨(0, 1, 0), (mem_ideal_lineS _).2 rfl⟩
    have h3 := hη ⟨(0, 0, 1), (mem_ideal_lineS _).2 rfl⟩
    change η (0, 1, 0) = ξ 0 at h2
    change η (0, 0, 1) = ξ 1 at h3
    show qSq ξ = qHyp η
    rw [qSq_apply, qHyp_apply, h2, h3, map_zero, mul_zero, zero_add]
  action := 0
  action_proj x y := by
    have h : (⁅x, y⁆ : lineS.dualCoannihilatorIdeal) = 0 := Subtype.ext (lie_q3 x y)
    rw [h, map_zero]
    rfl

/-- Test (DGNO §5.1): the isotropic line `a = ℚ e₁*` is maximal isotropic for
`ξ(e₁) ξ(e₂) + ξ(e₃)²` (a larger isotropic `b` would contain `ξ + t e₁*` with `ξ(e₂) ≠ 0` or
`ξ(e₃) ≠ 0`), although `q` is non-degenerate. Catches maximality compared with smaller isotropic
subcoalgebras instead of larger ones, and a maximal isotropic `a` forced to be `0` for metric `C`.
Catalogue: qt-def-maximal-isotropic-lie-subcoalgebra. -/
theorem isMaximalIsotropic_lineS : lineS.IsMaximalIsotropic hypCoalg := by
  refine ⟨isIsotropic_lineS, fun b hb hle ξ hξ => ?_⟩
  have he : e1d ∈ b.toSubmodule := hle (Submodule.mem_span_singleton_self _)
  have h0 : qHyp ξ = 0 := hb ξ hξ
  have h1 : qHyp (ξ + e1d) = 0 := hb _ (add_mem hξ he)
  rw [qHyp_apply] at h0 h1
  simp only [LinearMap.add_apply, e1d, LinearMap.fst_apply] at h1
  have h2 : ξ (0, 1, 0) = 0 := by linear_combination h1 - h0
  have h3 : ξ (0, 0, 1) = 0 := by
    rw [h2, mul_zero, zero_add] at h0
    exact mul_self_eq_zero.1 h0
  show ξ ∈ ℚ ∙ e1d
  refine Submodule.mem_span_singleton.2 ⟨ξ (1, 0, 0), LinearMap.ext fun y => ?_⟩
  have hy : y = y.1 • ((1, 0, 0) : Q3) + y.2.1 • ((0, 1, 0) : Q3) + y.2.2 • ((0, 0, 1) : Q3) := by
    ext <;> simp
  conv_rhs => rw [hy]
  simp only [map_add, map_smul, h2, h3, smul_eq_mul, mul_zero, add_zero, LinearMap.smul_apply,
    e1d, LinearMap.fst_apply, mul_comm]

/-- The core of `(ℚ³*, ξ(e₁) ξ(e₂) + ξ(e₃)²)` along the maximal isotropic line `a = ℚ e₁*`:
`C_a ≅ (ℚ*, ξ ↦ ξ(1)²)`, the hyperbolic plane cancelled (DGNO Definition 5.3, `a ≠ 0`, `C_a ≠ C`). -/
def hypCore : hypCoalg.Core ℚ := ⟨lineS, isMaximalIsotropic_lineS, hypReduction⟩

/-- The core of the anisotropic coalgebra `(ℚ*, ξ ↦ ξ(1)²)`: itself, along `a = 0`. -/
def metricCore : metricCoalg.Core ℚ := ⟨botS, isMaximalIsotropic_botS, metricReduction⟩

/-- The core of an anisotropic Lie coalgebra (no nonzero isotropic Lie subcoalgebra, as
`(ℚ*, ξ(1)²)`) is itself (`a = 0`, `C_a = C` with its form). A metric `C` need not be anisotropic:
`hypCoalg` is metric with core `hypCore`. Catches a core whose subcoalgebra is not tied to maximal
isotropy, or whose form is not `q`.
Catalogue: qt-def-core-of-a-pre-metric-lie-coalgebra. -/
theorem exists_core_metric :
    ∃ c : metricCoalg.Core ℚ, c.subcoalgebra = botS ∧ c.reduction.form = metricCoalg.form :=
  ⟨metricCore, rfl, rfl⟩

/-- For the zero form on a one-dimensional `C`, the core is zero: none has `h = ℚ`. Catches a
core not requiring maximality, a reduction not required surjective (`a^⊥` for `a^⊥/a`), and `J`
taken as all of `g` instead of `ann(a)`.
Catalogue: qt-def-core-of-a-pre-metric-lie-coalgebra. -/
theorem isEmpty_core_zero : IsEmpty (zeroCoalg.Core ℚ) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨y, hy⟩ := c.reduction.proj_surjective 1
  have htop : topS.toSubmodule ≤ c.subcoalgebra.toSubmodule :=
    c.isMaximalIsotropic.2 topS isIsotropic_topS_zero le_top
  have hy0 : y = 0 := by
    apply Subtype.ext
    have h1 := (Submodule.mem_dualCoannihilator (Φ := c.subcoalgebra.toSubmodule) (y : ℚ)).1 y.2
      LinearMap.id (htop Submodule.mem_top)
    simpa using h1
  rw [hy0, map_zero] at hy
  exact zero_ne_one hy

section OuterImage

variable {K : Type u} [Field K] {g : Type v} [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  {C : PreMetricLieCoalgebra K g} {h : Type v} [LieRing h] [LieAlgebra K h] [FiniteDimensional K h]

/-- Characterisation: `h_a = 0` iff `g` acts on the core by inner derivations only. Catches an
image taken in `Der(C_a)` instead of `Der(C_a)/Int(C_a)`.
Catalogue: qt-def-image-h-a-of-the-dual-lie-algebra-in-outer-metric-preserving. -/
theorem outerImage_eq_bot_iff (c : C.Core h) : c.outerImage = ⊥ ↔
    ∀ x, ∃ z : h, LieDerivation.ad K h z = c.reduction.action x := by
  rw [_root_.eq_bot_iff]
  constructor
  · intro H x
    rw [← LieDerivation.mem_ad_idealRange_iff]
    exact LieSubmodule.Quotient.mk_eq_zero'.1 ((LieSubalgebra.mem_bot _).1 (H ⟨x, rfl⟩))
  · rintro H _ ⟨x, rfl⟩
    exact (LieSubalgebra.mem_bot _).2 (LieSubmodule.Quotient.mk_eq_zero'.2
      (LieDerivation.mem_ad_idealRange_iff.2 (H x)))

end OuterImage

/-- For the metric core of `ℚ*` (trivial action), `h_a = 0`. Catches an `h_a` that is
not the image of the action (all of `Der/Int` is `ℚ ≠ 0` here).
Catalogue: qt-def-image-h-a-of-the-dual-lie-algebra-in-outer-metric-preserving. -/
theorem outerImage_core_metric : metricCore.outerImage = ⊥ :=
  (outerImage_eq_bot_iff _).2 fun _ => ⟨0, by simp [metricCore, metricReduction]⟩

section Types

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C]

/-- Non-instance: a symmetric category is not simple. Catches a simplicity that drops
⸢not symmetric⸣ (which would make `sVec`-like symmetric categories simple).
Catalogue: qt-def-simple-braided-fusion-category. -/
theorem not_isSimple_of_isSymmetric [RightRigidCategory C] (h : BraidedCategory.mugerCenter C = ⊤) :
    ¬ BraidedCategory.IsSimple C := fun hs => hs.2.1 h

/-- Non-instance: a pointed category is not simple. Catches a simplicity that drops
⸢not pointed⸣.
Catalogue: qt-def-simple-braided-fusion-category. -/
theorem not_isSimple_of_isPointed [RightRigidCategory C] (h : IsPointed C) :
    ¬ BraidedCategory.IsSimple C := fun hs => hs.1 h

/-- Characterisation (DGNO Def. 5.32): in a simple `C`, a class `P` containing `𝟙` and closed
under `⊗`, duals, direct summands and direct sums (a fusion subcategory) that contains a simple
`X ≇ 𝟙` contains every object. Catches a definition of simplicity whose generation clause is
dropped or weakened.
Catalogue: qt-def-simple-braided-fusion-category. -/
theorem forall_of_isSimple [RightRigidCategory C] (hs : BraidedCategory.IsSimple C)
    (P : ObjectProperty C) (h1 : P (𝟙_ C)) (hT : ObjectProperty.TensorLE P P P)
    (hD : ∀ X, P X → P Xᘁ) (hR : P.IsStableUnderRetracts)
    (hS : P.IsClosedUnderColimitsOfShape (Discrete Limits.WalkingPair)) {X : C} (hX : Simple X)
    (hne : IsEmpty (X ≅ 𝟙_ C)) (hPX : P X) (Y : C) : P Y := by
  have hA : (fun Z => Nonempty (Z ≅ X)) ≤ P := fun _ ⟨e⟩ => hR.of_retract (Retract.ofIso e) hPX
  have hP : P ∈ {Q : ObjectProperty C | (fun Z => Nonempty (Z ≅ X)) ≤ Q ∧
      (fun Z => Nonempty (Z ≅ X)) ≤ Q ∧ Q (𝟙_ C) ∧ ObjectProperty.TensorLE Q Q Q ∧
      (∀ X, Q X → Q Xᘁ) ∧ Q.IsStableUnderRetracts ∧
      Q.IsClosedUnderColimitsOfShape (Discrete Limits.WalkingPair)} :=
    ⟨hA, hA, h1, hT, hD, hR, hS⟩
  exact sInf_le hP Y (hs.2.2 X hX hne Y)

/-- Degenerate case: `𝟙` lies in `C_pt ∩ (C_pt)'`. Catches a wrong sign or a missing inverse in
the centralizing condition (the double braiding of `𝟙` is the identity).
Catalogue: qt-def-ordinary-super-ising-type-of-a-braided-fusion-category. -/
theorem isPointedCentral_unit : BraidedCategory.IsPointedCentral (𝟙_ C) :=
  ⟨⟨𝟙_ C, ⟨λ_ _⟩⟩, fun Y _ _ => by
    simp [braiding_tensorUnit_left, braiding_tensorUnit_right]⟩

/-- Characterisation (DGNO Cor. 5.29, exclusivity): ordinary and Ising type exclude each other.
Catches an ordinary type without `C_pt ∩ (C_pt)' = Vec`, an Ising type with `Vec` for `sVec`,
and an `sVec` allowing `δ ≅ 𝟙`.
Catalogue: qt-def-ordinary-super-ising-type-of-a-braided-fusion-category. -/
theorem not_isOrdinaryType_and_isIsingType :
    ¬ (BraidedCategory.IsOrdinaryType k C ∧ BraidedCategory.IsIsingType k C) := by
  rintro ⟨⟨_, h1, _⟩, ⟨_, _, δ, hs, hP, hne, _⟩⟩
  exact hne.false (h1 δ hs hP).some

end Types

section Vec

variable (k : Type w) [Field k]

/-- Every simple object of `ModuleCat k` is `≅ 𝟙 = k`. -/
lemma nonempty_iso_unit_of_simple (X : ModuleCat.{w} k) (hX : Simple X) :
    Nonempty (X ≅ 𝟙_ (ModuleCat.{w} k)) := by
  have h1 : Module.finrank k X = 1 :=
    isSimpleModule_iff_finrank_eq_one.1 ((simple_iff_isSimpleModule' X).1 hX)
  have : Module.Finite k X := Module.finite_of_finrank_pos (by rw [h1]; exact Nat.one_pos)
  exact ⟨(LinearEquiv.ofFinrankEq X k (by rw [h1, Module.finrank_self])).toModuleIso⟩

/-- `𝟙 = k` is simple in `ModuleCat k`. -/
lemma simple_tensorUnit : Simple (𝟙_ (ModuleCat.{w} k)) :=
  (simple_iff_isSimpleModule (R := k) (M := k)).2 inferInstance

/-- Degenerate case the conventions decide: `Vec_k` is of ordinary type (weakly anisotropic,
`C_pt ∩ (C_pt)' = C' = Vec`: its only simple is `𝟙`). Shows ordinary type is satisfiable; catches
an ordinary type asking for a nontrivial simple or a wrong weak anisotropy.
Catalogue: qt-def-ordinary-super-ising-type-of-a-braided-fusion-category. -/
theorem isOrdinaryType_moduleCat : BraidedCategory.IsOrdinaryType k (ModuleCat.{w} k) :=
  ⟨fun _ _ _ _ _ Y _ _ hY => nonempty_iso_unit_of_simple k Y hY,
    fun X hX _ => nonempty_iso_unit_of_simple k X hX,
    fun X hX _ => nonempty_iso_unit_of_simple k X hX⟩

/-- Every simple object of `FGModuleCat k` is `≅ 𝟙 = k`: a nonzero `v` gives a nonzero mono
`k → X`, `c ↦ c • v`. -/
lemma fg_nonempty_iso_unit_of_simple (X : FGModuleCat.{w} k) (hX : Simple X) :
    Nonempty (X ≅ 𝟙_ (FGModuleCat.{w} k)) := by
  obtain ⟨v, hv⟩ : ∃ v : X, v ≠ 0 := by
    by_contra! H
    exact id_nonzero X (by ext x; exact H x)
  let f : 𝟙_ (FGModuleCat.{w} k) ⟶ X :=
    ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton k X v))
  have hmono : Mono f := by
    apply (ObjectProperty.ι _).mono_of_mono_map
    rw [ModuleCat.mono_iff_injective]
    intro a b hab
    exact smul_left_injective k hv hab
  have hf : f ≠ 0 := fun h0 => hv (by
    have := congrArg (fun φ : 𝟙_ (FGModuleCat.{w} k) ⟶ X => φ.hom.hom (1 : k)) h0
    simpa using (show (1 : k) • v = 0 from this))
  have := isIso_of_mono_of_nonzero hf
  exact ⟨(asIso f).symm⟩

/-- Degenerate case the conventions decide: `Vec_k` (finite-dimensional, so rigid) is not simple,
being pointed (its only simple `k ≅ 𝟙` is invertible). Catches a simplicity that drops
⸢not pointed⸣.
Catalogue: qt-def-simple-braided-fusion-category. -/
theorem not_isSimple_fgModuleCat : ¬ BraidedCategory.IsSimple (FGModuleCat.{w} k) := fun hs =>
  hs.1 fun X hX => ⟨𝟙_ _, ⟨ρ_ X ≪≫ (fg_nonempty_iso_unit_of_simple k X hX).some⟩,
    ⟨λ_ X ≪≫ (fg_nonempty_iso_unit_of_simple k X hX).some⟩⟩

end Vec

/-- Check: `(1, 0) ≠ 0` is isotropic for the hyperbolic form. Catches the diagonal form `ζ^{x²}`
(anisotropic-looking) in place of `ζ^{xy}`.
Catalogue: qt-con-hyperbolic-quadratic-form. -/
theorem hyperbolic_one_zero (p : ℕ) [Fact p.Prime] {k : Type w} [Field k] {ζ : kˣ}
    (hζ : IsPrimitiveRoot ζ p) : QuadraticMap.hyperbolic p hζ (1, 0) = 0 := by
  simp

/-- The associated bicharacter pairs `(1, 0)` with `(0, 1)` to `ζ`. Catches a wrong bilinear
form (diagonal, or `ζ^{-xy}`).
Catalogue: qt-con-hyperbolic-quadratic-form. -/
theorem polar_hyperbolic (p : ℕ) [hp : Fact p.Prime] {k : Type w} [Field k] {ζ : kˣ}
    (hζ : IsPrimitiveRoot ζ p) :
    QuadraticMap.polar (QuadraticMap.hyperbolic p hζ) (1, 0) (0, 1) = Additive.ofMul ζ := by
  have h1 : (1 : ZMod p).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.out.one_lt]
  simp [QuadraticMap.polar, h1]

/-- Test (metric part): `b((1, 0), (0, 1)) ≠ 1`, so `(1, 0)` is not in the radical. Catches
a degenerate (e.g. diagonal or trivial) form.
Catalogue: qt-con-hyperbolic-quadratic-form. -/
theorem polar_hyperbolic_ne_zero (p : ℕ) [hp : Fact p.Prime] {k : Type w} [Field k] {ζ : kˣ}
    (hζ : IsPrimitiveRoot ζ p) :
    QuadraticMap.polar (QuadraticMap.hyperbolic p hζ) (1, 0) (0, 1) ≠ 0 := by
  rw [polar_hyperbolic, Ne, ofMul_eq_zero]
  exact hζ.ne_one hp.out.one_lt

/-- The polar form of the hyperbolic form: `b(v, w) = ζ^{v₁w₂ + w₁v₂}`. -/
lemma polar_hyperbolic_apply (p : ℕ) [hp : Fact p.Prime] {k : Type w} [Field k] {ζ : kˣ}
    (hζ : IsPrimitiveRoot ζ p) (v w : ZMod p × ZMod p) :
    QuadraticMap.polar (QuadraticMap.hyperbolic p hζ) v w =
      Additive.ofMul (ζ ^ (v.1 * w.2 + w.1 * v.2).val) := by
  have hm : ∀ n : ℕ, ζ ^ (n % p) = ζ ^ n := fun n => by
    rw [hζ.eq_orderOf]; exact pow_mod_orderOf ζ n
  have key : ∀ x y : ZMod p, ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := fun x y => by
    rw [ZMod.val_add, hm, pow_add]
  simp only [QuadraticMap.polar, QuadraticMap.hyperbolic_apply, Prod.fst_add, Prod.snd_add]
  rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, ← ofMul_mul, ← ofMul_mul, ← key, ← key]
  congr 2
  exact congrArg ZMod.val (by ring)

/-- Test (⸢H is metric⸣): the polar form of the hyperbolic form is non-degenerate, every
`v ≠ 0` pairing nontrivially with `(0, 1)` or `(1, 0)`. Catches a degenerate form (trivial, or
the diagonal `ζ^{x²}`, whose radical contains `(0, 1)`).
Catalogue: qt-con-hyperbolic-quadratic-form. -/
theorem exists_polar_hyperbolic_ne_zero (p : ℕ) [hp : Fact p.Prime] {k : Type w} [Field k]
    {ζ : kˣ} (hζ : IsPrimitiveRoot ζ p) :
    ∀ v : ZMod p × ZMod p, v ≠ 0 →
      ∃ w, QuadraticMap.polar (QuadraticMap.hyperbolic p hζ) v w ≠ 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have key : ∀ x : ZMod p, x ≠ 0 → Additive.ofMul (ζ ^ x.val) ≠ 0 := fun x hx h =>
    hx ((ZMod.val_eq_zero x).1 (Nat.eq_zero_of_dvd_of_lt
      ((hζ.pow_eq_one_iff_dvd _).1 (ofMul_eq_zero.1 h)) (ZMod.val_lt x)))
  rintro ⟨x, y⟩ hv
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := fun hy => hv (by rw [hy]; rfl)
    refine ⟨(1, 0), ?_⟩
    rw [polar_hyperbolic_apply]
    simpa using key y hy
  · refine ⟨(0, 1), ?_⟩
    rw [polar_hyperbolic_apply]
    simpa using key x hx

/-- Degenerate case: a zero Lie subcoalgebra is isotropic for every form. Catches an isotropy
that asks for a nonzero isotropic vector instead of `q|_a = 0`.
Catalogue: qt-con-pre-metric-lie-g-coalgebra-c-a-associated-to-an-isotropic-li. -/
theorem isIsotropic_of_eq_bot : ∀ (g : Type) [LieRing g] [LieAlgebra ℚ g]
    [FiniteDimensional ℚ g] (C : PreMetricLieCoalgebra ℚ g) (a : LieSubcoalgebra ℚ g),
    a.toSubmodule = ⊥ → a.IsIsotropic C := by
  intro g _ _ _ C a ha ξ hξ
  rw [ha, Submodule.mem_bot] at hξ
  rw [hξ, QuadraticMap.map_zero]

/-- Characterisation: for an anisotropic form, `a = 0` is maximal isotropic. Catches maximality
compared against every larger subcoalgebra instead of the larger isotropic ones.
Catalogue: qt-def-maximal-isotropic-lie-subcoalgebra. -/
theorem isMaximalIsotropic_of_anisotropic : ∀ (g : Type) [LieRing g] [LieAlgebra ℚ g]
    [FiniteDimensional ℚ g] (C : PreMetricLieCoalgebra ℚ g) (a : LieSubcoalgebra ℚ g),
    (∀ ξ, C.form ξ = 0 → ξ = 0) → a.toSubmodule = ⊥ → a.IsMaximalIsotropic C := by
  intro g _ _ _ C a hC ha
  refine ⟨isIsotropic_of_eq_bot g C a ha, fun b hb _ ξ hξ => ?_⟩
  rw [ha, hC ξ (hb ξ hξ)]
  exact zero_mem _

/-- Characterisation: a subcoalgebra strictly inside an isotropic one is not maximal isotropic.
Catches maximality compared with smaller isotropic subcoalgebras instead of larger ones.
Catalogue: qt-def-maximal-isotropic-lie-subcoalgebra. -/
theorem not_isMaximalIsotropic_of_lt : ∀ (g : Type) [LieRing g] [LieAlgebra ℚ g]
    [FiniteDimensional ℚ g] (C : PreMetricLieCoalgebra ℚ g) (a b : LieSubcoalgebra ℚ g),
    b.IsIsotropic C → a.toSubmodule < b.toSubmodule → ¬ a.IsMaximalIsotropic C := by
  intro g _ _ _ C a b hb hlt ha
  exact hlt.not_ge (ha.2 b hb hlt.le)

/-- Degenerate case: for `a = C` the ideal `J = ann(a)` is zero. Catches `J` taken as all of `g`.
Catalogue: qt-con-pre-metric-lie-g-coalgebra-c-a-associated-to-an-isotropic-li. -/
theorem eq_zero_of_mem_dualCoannihilatorIdeal_top : ∀ (g : Type) [LieRing g] [LieAlgebra ℚ g]
    [FiniteDimensional ℚ g] (a : LieSubcoalgebra ℚ g), a.toSubmodule = ⊤ →
    ∀ y : g, y ∈ a.dualCoannihilatorIdeal → y = 0 := by
  intro g _ _ _ a ha y hy
  have hy' : y ∈ a.toSubmodule.dualCoannihilator := hy
  rw [ha, Submodule.mem_dualCoannihilator] at hy'
  exact (Module.forall_dual_apply_eq_zero_iff ℚ y).1 fun φ => hy' φ Submodule.mem_top

/-- Degenerate case: along `a = C` (so `J = 0`) no reduction has a nonzero `h`. Catches a
`Reduction` whose `proj` need not be onto (`a^⊥` in place of `a^⊥/a`).
Catalogue: qt-con-pre-metric-lie-g-coalgebra-c-a-associated-to-an-isotropic-li. -/
theorem isEmpty_reduction_of_eq_top : ∀ (g : Type) [LieRing g] [LieAlgebra ℚ g]
    [FiniteDimensional ℚ g] (C : PreMetricLieCoalgebra ℚ g) (a : LieSubcoalgebra ℚ g)
    (h : Type) [LieRing h] [LieAlgebra ℚ h] [FiniteDimensional ℚ h] [Nontrivial h],
    a.toSubmodule = ⊤ → IsEmpty (C.Reduction a h) := by
  intro g _ _ _ C a h _ _ _ _ ha
  refine ⟨fun R => ?_⟩
  obtain ⟨z, hz⟩ := exists_ne (0 : h)
  obtain ⟨y, rfl⟩ := R.proj_surjective z
  have hy : y = 0 := Subtype.ext (eq_zero_of_mem_dualCoannihilatorIdeal_top g a ha y y.2)
  exact hz (by rw [hy, map_zero])

/-- Characterisation: the form of a reduction is `q_a(ξ) = q(η)` for every extension `η` of
`ξ ∘ proj`. Catches a sign flip in the induced form (`q_a(ξ) = -q(η)`).
Catalogue: qt-con-pre-metric-lie-g-coalgebra-c-a-associated-to-an-isotropic-li. -/
theorem reduction_form_eq : ∀ (g : Type) [LieRing g] [LieAlgebra ℚ g] [FiniteDimensional ℚ g]
    (C : PreMetricLieCoalgebra ℚ g) (a : LieSubcoalgebra ℚ g) (h : Type) [LieRing h]
    [LieAlgebra ℚ h] [FiniteDimensional ℚ h] (R : C.Reduction a h) (ξ : Module.Dual ℚ h)
    (η : Module.Dual ℚ g), (∀ y : a.dualCoannihilatorIdeal, η y = ξ (R.proj y)) →
    R.form ξ = C.form η := fun _ _ _ _ _ _ _ _ _ _ R => R.form_eq

/-- Characterisation: the subcoalgebra of a core is maximal isotropic. Catches a core that drops
maximal isotropy (any reduction `C_a` would then be a core).
Catalogue: qt-def-core-of-a-pre-metric-lie-coalgebra. -/
theorem isMaximalIsotropic_core_subcoalgebra : ∀ (g : Type) [LieRing g] [LieAlgebra ℚ g]
    [FiniteDimensional ℚ g] (C : PreMetricLieCoalgebra ℚ g) (h : Type) [LieRing h]
    [LieAlgebra ℚ h] [FiniteDimensional ℚ h] (c : C.Core h),
    c.subcoalgebra.IsMaximalIsotropic C := fun _ _ _ _ _ _ _ _ _ c => c.isMaximalIsotropic

/-- Characterisation: if `g` acts on the core by inner derivations only, then `h_a = 0`. Catches an
image taken in `Der(C_a)` instead of `Der(C_a)/Int(C_a)` (it fails for `so(3)` acting on itself).
Catalogue: qt-def-image-h-a-of-the-dual-lie-algebra-in-outer-metric-preserving. -/
theorem outerImage_eq_bot_of_inner : ∀ (g : Type) [LieRing g] [LieAlgebra ℚ g]
    [FiniteDimensional ℚ g] (C : PreMetricLieCoalgebra ℚ g) (h : Type) [LieRing h]
    [LieAlgebra ℚ h] [FiniteDimensional ℚ h] (c : C.Core h),
    (∀ x, ∃ z : h, LieDerivation.ad ℚ h z = c.reduction.action x) → c.outerImage = ⊥ :=
  fun _ _ _ _ _ _ _ _ _ c H => (outerImage_eq_bot_iff c).2 H

/-- Degenerate case: `𝟙` of `Vec_ℚ` lies in `C_pt ∩ (C_pt)'`. Catches a double braiding `-1` in
place of `1` in the centralizing condition.
Catalogue: qt-def-ordinary-super-ising-type-of-a-braided-fusion-category. -/
theorem isPointedCentral_unit_moduleCat :
    BraidedCategory.IsPointedCentral (𝟙_ (ModuleCat.{0} ℚ)) := isPointedCentral_unit

/-- Non-instance: `Vec_ℚ` is not of Ising type (`C_pt ∩ (C_pt)' = Vec ≠ sVec`). Catches an Ising
type with `Vec` in place of `sVec`.
Catalogue: qt-def-ordinary-super-ising-type-of-a-braided-fusion-category. -/
theorem not_isIsingType_moduleCat_rat :
    ¬ BraidedCategory.IsIsingType ℚ (ModuleCat.{0} ℚ) :=
  fun ⟨_, _, δ, hs, _, hne, _⟩ => hne.false (nonempty_iso_unit_of_simple ℚ δ hs).some

/-- Non-instance: the simples of `Vec_{𝔽₂}` do not form `sVec`, though there `c_{𝟙,𝟙} = 1 = -1`.
Catches an `sVec` allowing `δ ≅ 𝟙`.
Catalogue: qt-def-ordinary-super-ising-type-of-a-braided-fusion-category. -/
theorem not_isSuperVecOn_moduleCat_zmod_two :
    ¬ BraidedCategory.IsSuperVecOn (C := ModuleCat.{0} (ZMod 2)) (fun _ => True) :=
  fun ⟨δ, hs, _, hne, _⟩ => hne.false (nonempty_iso_unit_of_simple (ZMod 2) δ hs).some

/-- Check, `p = 2` over `ℚ`: `(1, 0)` is isotropic. Catches the diagonal form `ζ^{x²}` in place
of `ζ^{xy}`.
Catalogue: qt-con-hyperbolic-quadratic-form. -/
theorem hyperbolic_one_zero_rat : ∀ (ζ : ℚˣ) (hζ : IsPrimitiveRoot ζ 2),
    QuadraticMap.hyperbolic 2 hζ (1, 0) = 0 := fun _ hζ => hyperbolic_one_zero 2 hζ

/-- Non-instance: pairs of finite-dimensional `ℚ`-spaces with the pointwise tensor product
(`Discrete (Fin 2) ⥤ FGModuleCat ℚ`, i.e. `Vec_ℚ × Vec_ℚ`) are symmetric, so not simple. They
are not pointed (`(ℚ, 0)` is simple with no tensor inverse) and every object lies in the fusion
subcategory generated by any simple, so this catches a simplicity that drops ⸢not symmetric⸣.
Catalogue: qt-def-simple-braided-fusion-category. -/
theorem not_isSimple_discrete_fgModuleCat :
    ¬ BraidedCategory.IsSimple (Discrete (Fin 2) ⥤ FGModuleCat.{0} ℚ) := fun hs =>
  hs.2.1 (funext fun X => propext (iff_of_true (fun Y => SymmetricCategory.symmetry X Y) trivial))

section FusionTypes

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C]

/-- Non-instance: a symmetric category is not a simple braided fusion category. Catches a
simplicity that drops ⸢not symmetric⸣.
Catalogue: qt-def-simple-braided-fusion-category. -/
theorem not_isSimpleFusion_of_isSymmetric (h : BraidedCategory.mugerCenter C = ⊤) :
    ¬ BraidedCategory.IsSimpleFusion k C := fun hs => hs.2.2.1 h

/-- Characterisation (DGNO Def. 5.32, one direction): in a simple braided fusion category, a class
`P` containing `𝟙` and closed under `⊗`, duals, direct summands and direct sums that contains a
simple `X ≇ 𝟙` contains every object. Catches a simplicity whose generation clause is dropped.
Catalogue: qt-def-simple-braided-fusion-category. -/
theorem forall_of_isSimpleFusion (hs : BraidedCategory.IsSimpleFusion k C)
    (P : ObjectProperty C) (h1 : P (𝟙_ C)) (hT : ObjectProperty.TensorLE P P P)
    (hD : ∀ X, P X → P Xᘁ) (hR : P.IsStableUnderRetracts)
    (hS : P.IsClosedUnderColimitsOfShape (Discrete Limits.WalkingPair)) {X : C} (hX : Simple X)
    (hne : IsEmpty (X ≅ 𝟙_ C)) (hPX : P X) (Y : C) : P Y :=
  forall_of_isSimple hs.2 P h1 hT hD hR hS hX hne hPX Y

/-- Characterisation (DGNO Cor. 5.29, exclusivity) for the printed notions: ordinary and Ising
type exclude each other.
Catalogue: qt-def-ordinary-super-ising-type-of-a-braided-fusion-category. -/
theorem not_isOrdinaryTypeFusion_and_isIsingTypeFusion :
    ¬ (BraidedCategory.IsOrdinaryTypeFusion k C ∧ BraidedCategory.IsIsingTypeFusion k C) :=
  fun h => not_isOrdinaryType_and_isIsingType ⟨h.1.2, h.2.2⟩

end FusionTypes

section FusionVec

variable (k : Type w) [Field k]

/-- The unit `k` of `FGModuleCat k` is simple (it is simple in `ModuleCat k`). -/
lemma fg_simple_tensorUnit : Simple (𝟙_ (FGModuleCat.{w} k)) :=
  haveI : Simple ((forget₂ (FGModuleCat.{w} k) (ModuleCat.{w} k)).obj (𝟙_ _)) := simple_tensorUnit k
  Functor.simple_of_simple_obj (forget₂ (FGModuleCat.{w} k) (ModuleCat.{w} k)) _

/-- `dim_k Hom(X, Y) = dim X · dim Y` in `FGModuleCat k`. -/
lemma fg_finrank_hom (X Y : FGModuleCat.{w} k) :
    Module.finrank k (X ⟶ Y) = Module.finrank k X * Module.finrank k Y :=
  ((InducedCategory.homLinearEquiv (R := k)).trans ModuleCat.homLinearEquiv).finrank_eq.trans
    (Module.finrank_linearMap k k X Y)

/-- The unit of `FGModuleCat k` is the line `k`. -/
lemma fg_finrank_tensorUnit : Module.finrank k (𝟙_ (FGModuleCat.{w} k)) = 1 :=
  Module.finrank_self k

/-- The bicone exhibiting `X` as `k ^ dim X` through a basis. -/
noncomputable def fgBasisBicone (X : FGModuleCat.{w} k) :
    Limits.Bicone (fun _ : Fin (Module.finrank k X) => 𝟙_ (FGModuleCat.{w} k)) where
  pt := X
  π i := FGModuleCat.ofHom ((Module.finBasis k X).coord i)
  ι i := FGModuleCat.ofHom (LinearMap.toSpanSingleton k X (Module.finBasis k X i))
  ι_π i j := by
    split_ifs with h
    · subst h
      ext
      change (Module.finBasis k X).coord i ((1 : k) • Module.finBasis k X i) = (1 : k)
      simp
    · ext
      change (Module.finBasis k X).coord j ((1 : k) • Module.finBasis k X i) = (0 : k)
      simp [h]

/-- The basis bicone is a biproduct. -/
noncomputable def fgBasisBiconeIsBilimit (X : FGModuleCat.{w} k) : (fgBasisBicone k X).IsBilimit :=
  Limits.isBilimitOfTotal _ (by
    ext x
    have h := (ModuleCat.isFG.{w} k).ι.map_sum
      (fun j => (fgBasisBicone k X).π j ≫ (fgBasisBicone k X).ι j) Finset.univ
    rw [← ObjectProperty.ι_map, h, ModuleCat.hom_sum, LinearMap.sum_apply]
    simp only [ObjectProperty.ι_map, FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_id]
    exact (Module.finBasis k X).sum_repr x)

/-- `Vec_k` is a fusion category, for any rigid structure on `FGModuleCat k`. -/
theorem isFusionCategory_fgModuleCat [RigidCategory (FGModuleCat.{w} k)] :
    IsFusionCategory k (FGModuleCat.{w} k) where
  finiteDimensional_hom X Y := inferInstance
  exists_iso_biproduct_simple X :=
    haveI : Limits.HasBiproduct fun _ : Fin (Module.finrank k X) => 𝟙_ (FGModuleCat.{w} k) :=
      Limits.HasBiproduct.mk ⟨_, fgBasisBiconeIsBilimit k X⟩
    ⟨Module.finrank k X, fun _ => 𝟙_ _, fun _ => fg_simple_tensorUnit k,
      ⟨Limits.biproduct.uniqueUpToIso _ (fgBasisBiconeIsBilimit k X)⟩⟩
  exists_simple_representatives :=
    ⟨1, fun _ => 𝟙_ _, fun X hX => ⟨0, fg_nonempty_iso_unit_of_simple k X hX⟩⟩
  finrank_end_tensorUnit := by
    rw [fg_finrank_hom, fg_finrank_tensorUnit, mul_one]

/-- Degenerate case the conventions decide: `Vec_k` is a braided fusion category of ordinary
type (its only simple is `𝟙`). Shows the printed ordinary type is satisfiable; catches an
ordinary type asking for a nontrivial simple, or a fusion clause `Vec_k` fails.
Catalogue: qt-def-ordinary-super-ising-type-of-a-braided-fusion-category. -/
theorem isOrdinaryTypeFusion_fgModuleCat [RigidCategory (FGModuleCat.{w} k)] :
    BraidedCategory.IsOrdinaryTypeFusion k (FGModuleCat.{w} k) :=
  ⟨isFusionCategory_fgModuleCat k, fun _ _ _ _ _ Y _ _ hY => fg_nonempty_iso_unit_of_simple k Y hY,
    fun X hX _ => fg_nonempty_iso_unit_of_simple k X hX,
    fun X hX _ => fg_nonempty_iso_unit_of_simple k X hX⟩

/-- Non-instance: `Vec_k` is not a simple braided fusion category, being pointed. Catches a
simplicity that drops ⸢not pointed⸣.
Catalogue: qt-def-simple-braided-fusion-category. -/
theorem not_isSimpleFusion_fgModuleCat [RigidCategory (FGModuleCat.{w} k)] :
    ¬ BraidedCategory.IsSimpleFusion k (FGModuleCat.{w} k) := fun hs =>
  hs.2.1 fun X hX => ⟨𝟙_ _, ⟨ρ_ X ≪≫ (fg_nonempty_iso_unit_of_simple k X hX).some⟩,
    ⟨λ_ X ≪≫ (fg_nonempty_iso_unit_of_simple k X hX).some⟩⟩

/-- Non-instance: `Vec_k` is not of Ising type (`C_pt ∩ (C_pt)' = Vec ≠ sVec`). Catches an Ising
type with `Vec` in place of `sVec`.
Catalogue: qt-def-ordinary-super-ising-type-of-a-braided-fusion-category. -/
theorem not_isIsingTypeFusion_fgModuleCat [RigidCategory (FGModuleCat.{w} k)] :
    ¬ BraidedCategory.IsIsingTypeFusion k (FGModuleCat.{w} k) :=
  fun ⟨_, _, _, δ, hs, _, hne, _⟩ => hne.false (fg_nonempty_iso_unit_of_simple k δ hs).some

end FusionVec

/-- Test (the fusion clause of ordinary type): there is a braided abelian rigid `ℝ`-linear
category, `Vec_ℂ` with its real scalars, that meets the conditions `IsOrdinaryType ℝ` (every
simple is `≅ 𝟙`) and whose `End(𝟙)` has `ℝ`-dimension `2`, so it is not of ordinary type as a
braided fusion category over `ℝ`. Catches an ordinary type without the fusion clause.
Catalogue: qt-def-ordinary-super-ising-type-of-a-braided-fusion-category. -/
theorem exists_isOrdinaryType_not_isOrdinaryTypeFusion :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Abelian C) (_ : Linear ℝ C)
      (_ : MonoidalCategory C) (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℝ C)
      (_ : RigidCategory C) (_ : BraidedCategory C),
      BraidedCategory.IsOrdinaryType ℝ C ∧ ¬ BraidedCategory.IsOrdinaryTypeFusion ℝ C ∧
        Module.finrank ℝ (𝟙_ C ⟶ 𝟙_ C) = 2 := by
  let L : Linear ℝ (FGModuleCat.{0} ℂ) :=
    { homModule := fun _ _ => inferInstance
      smul_comp := fun _ _ _ r f g => Linear.smul_comp _ _ _ (r : ℂ) f g
      comp_smul := fun _ _ _ f r g => Linear.comp_smul _ _ _ f (r : ℂ) g }
  have ML : MonoidalLinear ℝ (FGModuleCat.{0} ℂ) :=
    { whiskerLeft_smul := fun X _ _ r f => MonoidalLinear.whiskerLeft_smul X (r : ℂ) f
      smul_whiskerRight := fun r _ _ f X => MonoidalLinear.smul_whiskerRight (r : ℂ) f X }
  let R : RigidCategory (FGModuleCat.{0} ℂ) := BraidedCategory.rigidCategoryOfRightRigidCategory
  have hdim : Module.finrank ℝ (𝟙_ (FGModuleCat.{0} ℂ) ⟶ 𝟙_ (FGModuleCat.{0} ℂ)) = 2 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, fg_finrank_hom,
      fg_finrank_tensorUnit, mul_one, mul_one]
  refine ⟨FGModuleCat.{0} ℂ, inferInstance, inferInstance, L, inferInstance, inferInstance, ML, R,
    inferInstance, ⟨fun _ _ _ _ _ Y _ _ hY => fg_nonempty_iso_unit_of_simple ℂ Y hY,
    fun X hX _ => fg_nonempty_iso_unit_of_simple ℂ X hX,
    fun X hX _ => fg_nonempty_iso_unit_of_simple ℂ X hX⟩, fun h => ?_, hdim⟩
  have h1 := h.1.finrank_end_tensorUnit
  rw [hdim] at h1
  exact absurd h1 (by norm_num)

end FusionCoreSanity
