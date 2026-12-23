/-
Tests of push-pull field theories.
-/
import Canon.Bordism.FieldFibreProduct.Sanity
import Canon.Bordism.PushPull
import Canon.Lemmas.MeasureTheory.LpCount
import Canon.Lemmas.MeasureTheory.LpFinite
import Canon.Lemmas.Topology.ContinuousMapDiscrete
import Canon.MeasureTheory.PushPullWithKernel
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Tests of push-pull field theories

* The measures determine the linear maps (`IsPushPullFamily.unique`), the integrals have to exist
  (`IsPushPullFamily.isFiniteMeasure`), and the linear map of each bordism is the push-pull
  quantization of its correspondence of fields with the action zero
  (`IsPushPullFamily.isPushPullWithKernel_zero`).
* A parameter, with the same fields on every manifold and any measure: the identity maps are
  the theory (`isPushPullFamily_const_id`).
* Finitely many classes of fields, counted: the theory exists (`isPushPullFamily_pushPullCount`) and
  its linear maps sum over the fields of the bordism (`IsPushPullFamily.apply_count`).
* Gluing: where the fields are local, the linear map of a glued bordism is the composite of the
  linear maps of the two pieces (`IsPushPullFamily.map_glue_count`,
  `IsPushPullFamily.map_glue_of_isFibreProductOfFields`).
* The sigma model with a finite target: its theory exists, is unique and obeys the gluing law
  at every gluing (`existsUnique_isPushPullFamily_sigmaModel`,
  `IsPushPullFamily.map_glue_sigmaModel`); the linear map of a cylinder is the identity
  (`IsPushPullFamily.map_cylinder_sigmaModel`); the linear map of a bordism with empty outgoing
  end sends `1` to the number of maps to the target (`IsPushPullFamily.apply_one_sigmaModel`), which
  for the interval is the number of points of the target
  (`IsPushPullFamily.apply_one_evaluationInterval`).  The zero maps are not its theory
  (`not_isPushPullFamily_zero_sigmaModel`), and for the target `ℕ` there is no theory
  (`not_exists_isPushPullFamily_sigmaModel_nat`).
* The theory itself: its maps are unique (`IsPushPull.unique`) and a functor to complex vector
  spaces (`IsPushPull.functor`); a parameter and the sigma model are push-pull theories
  (`isPushPull_const_id`, `existsUnique_isPushPull_sigmaModel`).  One field with weights has a
  theory if and only if the cylinders have weight `1` and the weights multiply at every gluing
  (`exists_isPushPull_weightMeasure_iff`).
* No theories: without invertible symmetries (`not_isPushPull_arrow`) or locality
  (`not_isPushPull_trivialBundles`), for bordisms of measure zero, whose cylinders act by zero
  (`not_exists_isPushPull_weightMeasure_zero`), and for measures which do not fit at gluings
  (`not_exists_isPushPull_unevenWeight`).
* Symmetries: maps joined by symmetries are one field (`exists_isPushPullFamily_gaugedMaps`).
* Finitely many classes of fields with weights: the theory exists
  (`isPushPullFamily_pushPullFinite`), its linear maps are weighted sums over the fields
  (`IsPushPullFamily.apply_finite`), and the gluing law holds when the measures are compatible with
  the gluing (`IsPushPullFamily.map_glue_finite`).
* A gauge theory: the trivial bundles, weighed by the inverse of the number of their gauge
  transformations, have exactly one theory (`existsUnique_isPushPullFamily_trivialBundles`); it
  obeys the gluing law where the bundles are local (`IsPushPullFamily.map_glue_trivialBundles`), and
  the interval gives the inverse of the order of the group
  (`IsPushPullFamily.apply_one_trivialBundles_evaluationInterval`).  At the circle cut into two
  intervals the trivial bundles are not local, and there the gluing law fails
  (`IsPushPullFamily.map_glue_circle_trivialBundles_ne`).
-/

noncomputable section

namespace Unoriented

namespace BordismB

universe v u

open CategoryTheory MeasureTheory Opposite

open scoped ComplexConjugate InnerProductSpace

variable {m : ℕ}

/-! ### The operators are determined by the measures -/

/-- **Uniqueness.**  The measures determine the operators: two families of operators which are
both the push-pull theory of the same measures are equal. -/
theorem IsPushPullFamily.unique {F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u}}
    [∀ A : Restriction m, MeasurableSpace (FieldClass F A)]
    {μ : ∀ A : Restriction m, Measure (FieldClass F A)}
    {Z Z' : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, BordismB Y₀ Y₁ →
      (Lp ℂ 2 (μ Y₀.toRestriction) →ₗ[ℂ] Lp ℂ 2 (μ Y₁.toRestriction))}
    (h : IsPushPullFamily F μ Z) (h' : IsPushPullFamily F μ Z') : Z = Z' := by
  funext Y₀ Y₁ X
  refine LinearMap.ext fun φ => ext_inner_left ℂ fun ψ => ?_
  have e₁ := (h X φ ψ (Lp.memLp φ) (Lp.memLp ψ)).2
  have e₂ := (h' X φ ψ (Lp.memLp φ) (Lp.memLp ψ)).2
  rw [Lp.toLp_coeFn, Lp.toLp_coeFn] at e₁ e₂
  exact e₁.trans e₂.symm

/-- **The integrals exist.**  When the fields on the two ends of a bordism have finite total
measure, so have the fields on the bordism: the constant function `1` is square-integrable on
both ends, and its push-pull is an integral of the constant `1` over the fields on the
bordism. -/
theorem IsPushPullFamily.isFiniteMeasure {F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u}}
    [∀ A : Restriction m, MeasurableSpace (FieldClass F A)]
    {μ : ∀ A : Restriction m, Measure (FieldClass F A)}
    {Z : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, BordismB Y₀ Y₁ →
      (Lp ℂ 2 (μ Y₀.toRestriction) →ₗ[ℂ] Lp ℂ 2 (μ Y₁.toRestriction))}
    (h : IsPushPullFamily F μ Z) {Y₀ Y₁ : ClosedManifold m} (X : BordismB Y₀ Y₁)
    [IsFiniteMeasure (μ Y₀.toRestriction)] [IsFiniteMeasure (μ Y₁.toRestriction)] :
    IsFiniteMeasure (μ X.toRestriction) := by
  have hint := (h X (fun _ => 1) (fun _ => 1) (memLp_const 1) (memLp_const 1)).1
  simp only [map_one, mul_one] at hint
  exact (integrable_const_iff.1 hint).resolve_left one_ne_zero

/-- **One bordism at a time.**  In a push-pull theory the operator of every bordism `X` is the
push-pull quantization of the correspondence of the fields on `X` and on its two ends, with the
action zero, so with the kernel `e^{iS} = 1`. -/
theorem IsPushPullFamily.isPushPullWithKernel_zero {F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u}}
    [∀ A : Restriction m, MeasurableSpace (FieldClass F A)]
    {μ : ∀ A : Restriction m, Measure (FieldClass F A)}
    {Z : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, BordismB Y₀ Y₁ →
      (Lp ℂ 2 (μ Y₀.toRestriction) →ₗ[ℂ] Lp ℂ 2 (μ Y₁.toRestriction))}
    (h : IsPushPullFamily F μ Z) {Y₀ Y₁ : ClosedManifold m} (X : BordismB Y₀ Y₁) :
    IsPushPullWithKernel (μ X.toRestriction) (μ Y₀.toRestriction) (μ Y₁.toRestriction)
      (FieldClass.restrict F X.inEndHom) (FieldClass.restrict F X.outEndHom) (fun _ => 0)
      (Z X) := by
  intro f g hf hg
  have key := h X f (star g) hf hg.star
  simpa using key

/-! ### A parameter: the same fields on every manifold -/

/-- The fields of a parameter, the same on every manifold, are local. -/
theorem isFibreProductOfFields_const (C : Cat.{v, u}) {Y₀ Y₁ Y₂ : ClosedManifold m}
    (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂) :
    IsFibreProductOfFields ((Functor.const (Restriction m)ᵒᵖ).obj C) X X' := by
  rw [isFibreProductOfFields_iff]
  refine ⟨fun a b φ => ⟨a, Iso.refl a, φ, ?_⟩, fun w w' f g hfg => ⟨f, ⟨rfl, ?_⟩, fun k hk => hk.1⟩⟩
  · change 𝟙 a ≫ φ.hom = 𝟙 a ≫ φ.hom
    rfl
  · change f ≫ 𝟙 w' = 𝟙 w ≫ g at hfg
    exact (Category.comp_id f).symm.trans (hfg.trans (Category.id_comp g))

section Parameter

variable (C : Cat.{v, u}) [MeasurableSpace (Quotient (isIsomorphicSetoid C))]

/-- When every manifold has the same fields, the classes of fields on a manifold carry the
measurable sets of the classes of these fields. -/
local instance constFieldClassMeasurableSpace (A : Restriction m) :
    MeasurableSpace (FieldClass ((Functor.const (Restriction m)ᵒᵖ).obj C) A) :=
  ‹MeasurableSpace (Quotient (isIsomorphicSetoid C))›

/-- **A parameter.**  Let the fields be the same on every manifold and restrict by the
identity, as a parameter of a theory does, and take one measure on their classes, any measure.
Then the identity maps are the push-pull theory: for square-integrable `f` and `g` the function
`conj g * f` is integrable, and its integral is the inner product of `g` and `f`. -/
theorem isPushPullFamily_const_id (μ₀ : Measure (Quotient (isIsomorphicSetoid C))) :
    IsPushPullFamily ((Functor.const (Restriction m)ᵒᵖ).obj C) (fun _ => μ₀)
      fun _ _ _ => (LinearMap.id : Lp ℂ 2 μ₀ →ₗ[ℂ] Lp ℂ 2 μ₀) := by
  intro Y₀ Y₁ X f g hf hg
  have hres : ∀ {A B : Restriction m} (k : A ⟶ B)
      (Φ : FieldClass ((Functor.const (Restriction m)ᵒᵖ).obj C) B),
      FieldClass.restrict ((Functor.const (Restriction m)ᵒᵖ).obj C) k Φ = Φ := by
    intro A B k Φ
    induction Φ using Quotient.inductionOn with
    | _ x => rfl
  have key : ∀ (f' g' : Quotient (isIsomorphicSetoid C) → ℂ) (hf' : MemLp f' 2 μ₀)
      (hg' : MemLp g' 2 μ₀), ⟪hg'.toLp g', hf'.toLp f'⟫_ℂ = ∫ Φ, conj (g' Φ) * f' Φ ∂μ₀ := by
    intro f' g' hf' hg'
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf'.coeFn_toLp, hg'.coeFn_toLp] with x hx hy
    simp [hx, hy, mul_comm]
  simp only [hres]
  exact ⟨hg.star.integrable_mul hf, key f g hf hg⟩

/-- **A parameter is a theory.**  The same groupoid of fields on every manifold with one measure:
the identity maps are its push-pull theory. -/
theorem isPushPull_const_id [IsGroupoid C] (μ₀ : Measure (Quotient (isIsomorphicSetoid C))) :
    IsPushPull ((Functor.const (Restriction m)ᵒᵖ).obj C) (fun _ => μ₀)
      fun _ _ _ => (LinearMap.id : Lp ℂ 2 μ₀ →ₗ[ℂ] Lp ℂ 2 μ₀) :=
  ⟨fun _ => ‹IsGroupoid C›, fun _ _ _ X X' => isFibreProductOfFields_const C X X',
    isPushPullFamily_const_id C μ₀, fun _ => rfl, fun _ _ _ _ _ => rfl⟩

end Parameter

/-! ### Finitely many fields, counted -/

section count

/-- In the tests every set of isomorphism classes of fields is measurable. -/
local instance fieldClassMeasurableSpace (F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u})
    (A : Restriction m) : MeasurableSpace (FieldClass F A) :=
  ⊤

local instance fieldClassDiscreteMeasurableSpace (F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u})
    (A : Restriction m) : DiscreteMeasurableSpace (FieldClass F A) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

variable (F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u}) [∀ A : Restriction m, Finite (FieldClass F A)]

open Classical in
/-- The sum over the fields of a bordism `X` with a given restriction to the outgoing end: the
function `b ↦ ∑ f (s Φ)` over the classes `Φ` of fields on `X` with `t Φ = b`. -/
def fibreSum ⦃Y₀ Y₁ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁) :
    (FieldClass F Y₀.toRestriction → ℂ) →ₗ[ℂ] (FieldClass F Y₁.toRestriction → ℂ) :=
  haveI := Fintype.ofFinite (FieldClass F X.toRestriction)
  { toFun := fun f b => ∑ Φ : FieldClass F X.toRestriction,
      if FieldClass.restrict F X.outEndHom Φ = b then f (FieldClass.restrict F X.inEndHom Φ) else 0
    map_add' := fun f g => funext fun b => by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun Φ _ => by split_ifs <;> simp
    map_smul' := fun c f => funext fun b => by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun Φ _ => by split_ifs <;> simp }

/-- When every manifold has finitely many classes of fields, which are counted, the operator of
a bordism `X` is summation over the fields on `X`. -/
def pushPullCount ⦃Y₀ Y₁ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁) :
    Lp ℂ 2 (Measure.count : Measure (FieldClass F Y₀.toRestriction)) →ₗ[ℂ]
      Lp ℂ 2 (Measure.count : Measure (FieldClass F Y₁.toRestriction)) :=
  (lpCountEquiv (FieldClass F Y₁.toRestriction)).symm.toLinearMap ∘ₗ fibreSum F X ∘ₗ
    (lpCountEquiv (FieldClass F Y₀.toRestriction)).toLinearMap

/-- The values of the operator that sums over the fields: the value of its image of `f` on a
class `b` of fields on the outgoing end is the sum of `f (s Φ)` over the classes `Φ` of fields
on the bordism with `t Φ = b`. -/
theorem pushPullCount_apply ⦃Y₀ Y₁ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁)
    (f : FieldClass F Y₀.toRestriction → ℂ) (hf : MemLp f 2 Measure.count)
    (b : FieldClass F Y₁.toRestriction) :
    (pushPullCount F X (hf.toLp f) : FieldClass F Y₁.toRestriction → ℂ) b = fibreSum F X f b := by
  have h₁ : pushPullCount F X (hf.toLp f) =
      (lpCountEquiv (FieldClass F Y₁.toRestriction)).symm
        (fibreSum F X (lpCountEquiv (FieldClass F Y₀.toRestriction) (hf.toLp f))) := rfl
  have h₂ : lpCountEquiv (FieldClass F Y₀.toRestriction) (hf.toLp f) = f :=
    (lpCountEquiv (FieldClass F Y₀.toRestriction)).apply_symm_apply f
  rw [h₁, h₂, ← lpCountEquiv_apply, LinearEquiv.apply_symm_apply]

/-- **Finitely many fields.**  When every closed manifold and every bordism has finitely many
classes of fields and the measures count them, the push-pull theory exists: its operators sum
over the fields of the bordism. -/
theorem isPushPullFamily_pushPullCount :
    IsPushPullFamily F (fun _ => Measure.count) (pushPullCount F) := by
  classical
  intro Y₀ Y₁ X f g hf hg
  let _ : Fintype (FieldClass F X.toRestriction) := Fintype.ofFinite _
  let _ : Fintype (FieldClass F Y₁.toRestriction) := Fintype.ofFinite _
  refine ⟨Integrable.of_finite, ?_⟩
  rw [inner_lp_count, integral_count]
  have hg' : ∀ b, (hg.toLp g : FieldClass F Y₁.toRestriction → ℂ) b = g b :=
    Measure.ae_count_iff.1 (MemLp.coeFn_toLp hg)
  simp only [hg', pushPullCount_apply]
  change ∑ b, conj (g b) * ∑ Φ : FieldClass F X.toRestriction,
      (if FieldClass.restrict F X.outEndHom Φ = b then f (FieldClass.restrict F X.inEndHom Φ)
        else 0) = _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Φ _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- When the fields are finitely many and counted, the operators of the push-pull theory sum
over the fields of the bordism: the coefficient of the operator of `X` between a class `a` of
fields on the incoming end and a class `b` on the outgoing end is the number of classes of
fields on `X` that restrict to `a` and to `b`. -/
theorem IsPushPullFamily.apply_count
    {Z : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, BordismB Y₀ Y₁ →
      (Lp ℂ 2 (Measure.count : Measure (FieldClass F Y₀.toRestriction)) →ₗ[ℂ]
        Lp ℂ 2 (Measure.count : Measure (FieldClass F Y₁.toRestriction)))}
    (h : IsPushPullFamily F (fun _ => Measure.count) Z) ⦃Y₀ Y₁ : ClosedManifold m⦄
    (X : BordismB Y₀ Y₁) (f : FieldClass F Y₀.toRestriction → ℂ) (hf : MemLp f 2 Measure.count)
    (b : FieldClass F Y₁.toRestriction) :
    (Z X (hf.toLp f) : FieldClass F Y₁.toRestriction → ℂ) b = fibreSum F X f b := by
  rw [h.unique (isPushPullFamily_pushPullCount F)]
  exact pushPullCount_apply F X f hf b

/-! ### Gluing: the composite of two bordisms -/

omit [∀ A : Restriction m, Finite (FieldClass F A)] in
/-- Restricting a class of fields along a composite map is restricting twice. -/
theorem FieldClass.restrict_comp {A B C : Restriction m} (f : A ⟶ B) (g : B ⟶ C)
    (Φ : FieldClass F C) :
    FieldClass.restrict F (f ≫ g) Φ = FieldClass.restrict F f (FieldClass.restrict F g Φ) := by
  induction Φ using Quotient.inductionOn with
  | _ x => exact congrArg (Quotient.mk _) (Functor.congr_obj (restrictFields_comp F f g) x)

/-- The incoming end of a glued bordism is the incoming end of its first piece. -/
theorem inEndHom_glue {Y₀ Y₁ Y₂ : ClosedManifold m} (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂) :
    (glue X X').inEndHom = X.inEndHom ≫ glueLeftHom X X' :=
  WideSubcategory.hom_ext _ rfl

/-- The outgoing end of a glued bordism is the outgoing end of its second piece. -/
theorem outEndHom_glue {Y₀ Y₁ Y₂ : ClosedManifold m} (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂) :
    (glue X X').outEndHom = X'.outEndHom ≫ glueRightHom X X' :=
  WideSubcategory.hom_ext _ rfl

/-- Summing over the fields of a glued bordism is summing over the fields of the first piece and
then over those of the second, when a class of fields on the glued bordism is the same as a
pair of classes on the two pieces with the same restriction to the common boundary. -/
theorem fibreSum_glue {Y₀ Y₁ Y₂ : ClosedManifold m} (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂)
    (hloc : ∀ (a : FieldClass F X.toRestriction) (b : FieldClass F X'.toRestriction),
      FieldClass.restrict F X.outEndHom a = FieldClass.restrict F X'.inEndHom b →
        ∃! w : FieldClass F (glue X X').toRestriction,
          FieldClass.restrict F (glueLeftHom X X') w = a ∧
            FieldClass.restrict F (glueRightHom X X') w = b) :
    fibreSum F (glue X X') = fibreSum F X' ∘ₗ fibreSum F X := by
  classical
  refine LinearMap.ext fun f => funext fun c => ?_
  let _ : Fintype (FieldClass F X.toRestriction) := Fintype.ofFinite _
  let _ : Fintype (FieldClass F X'.toRestriction) := Fintype.ofFinite _
  let _ : Fintype (FieldClass F (glue X X').toRestriction) := Fintype.ofFinite _
  have hcomm : ∀ w : FieldClass F (glue X X').toRestriction,
      FieldClass.restrict F X.outEndHom (FieldClass.restrict F (glueLeftHom X X') w) =
        FieldClass.restrict F X'.inEndHom (FieldClass.restrict F (glueRightHom X X') w) := by
    intro w
    rw [← FieldClass.restrict_comp, ← FieldClass.restrict_comp, outEndHom_comp_glueLeftHom]
  let e : FieldClass F (glue X X').toRestriction ≃
      {p : FieldClass F X.toRestriction × FieldClass F X'.toRestriction //
        FieldClass.restrict F X.outEndHom p.1 = FieldClass.restrict F X'.inEndHom p.2} :=
    Equiv.ofBijective
      (fun w => ⟨(FieldClass.restrict F (glueLeftHom X X') w,
        FieldClass.restrict F (glueRightHom X X') w), hcomm w⟩)
      ⟨fun w w' h => by
        have h₁ := congrArg (fun p => p.1.1) h
        have h₂ := congrArg (fun p => p.1.2) h
        exact (hloc _ _ (hcomm w')).unique ⟨h₁, h₂⟩ ⟨rfl, rfl⟩,
      fun p => by
        obtain ⟨w, ⟨h₁, h₂⟩, -⟩ := hloc p.1.1 p.1.2 p.2
        exact ⟨w, Subtype.ext (Prod.ext h₁ h₂)⟩⟩
  let G : FieldClass F X.toRestriction × FieldClass F X'.toRestriction → ℂ := fun p =>
    if FieldClass.restrict F X'.outEndHom p.2 = c then f (FieldClass.restrict F X.inEndHom p.1)
    else 0
  have hL : fibreSum F (glue X X') f c = ∑ w, G (e w).1 := by
    change ∑ w : FieldClass F (glue X X').toRestriction,
      (if FieldClass.restrict F (glue X X').outEndHom w = c then
        f (FieldClass.restrict F (glue X X').inEndHom w) else 0) = _
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [outEndHom_glue, inEndHom_glue, FieldClass.restrict_comp, FieldClass.restrict_comp]
    rfl
  have hR : (fibreSum F X' ∘ₗ fibreSum F X) f c =
      ∑ p : FieldClass F X.toRestriction × FieldClass F X'.toRestriction,
        if FieldClass.restrict F X.outEndHom p.1 = FieldClass.restrict F X'.inEndHom p.2 then G p
        else 0 := by
    rw [Fintype.sum_prod_type_right]
    change ∑ b : FieldClass F X'.toRestriction,
      (if FieldClass.restrict F X'.outEndHom b = c then
        ∑ a : FieldClass F X.toRestriction,
          (if FieldClass.restrict F X.outEndHom a = FieldClass.restrict F X'.inEndHom b then
            f (FieldClass.restrict F X.inEndHom a) else 0) else 0) = _
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : FieldClass.restrict F X'.outEndHom b = c
    · simp only [G, hb, if_true]
    · simp only [G, hb, if_false, ite_self, Finset.sum_const_zero]
  calc fibreSum F (glue X X') f c = ∑ w, G (e w).1 := hL
    _ = ∑ p : {p : FieldClass F X.toRestriction × FieldClass F X'.toRestriction //
          FieldClass.restrict F X.outEndHom p.1 = FieldClass.restrict F X'.inEndHom p.2}, G p.1 :=
      Equiv.sum_comp e fun p => G p.1
    _ = ∑ p ∈ Finset.univ.filter fun p : FieldClass F X.toRestriction ×
          FieldClass F X'.toRestriction => FieldClass.restrict F X.outEndHom p.1 =
            FieldClass.restrict F X'.inEndHom p.2, G p :=
      (Finset.sum_subtype _ (fun p => by simp) G).symm
    _ = ∑ p : FieldClass F X.toRestriction × FieldClass F X'.toRestriction,
          if FieldClass.restrict F X.outEndHom p.1 = FieldClass.restrict F X'.inEndHom p.2
          then G p else 0 := Finset.sum_filter _ _
    _ = (fibreSum F X' ∘ₗ fibreSum F X) f c := hR.symm

/-- The operators that sum over the fields compose at a gluing where the classes of fields on
the glued bordism are the pairs of classes on the pieces that agree on the common boundary. -/
theorem pushPullCount_glue {Y₀ Y₁ Y₂ : ClosedManifold m} (X : BordismB Y₀ Y₁)
    (X' : BordismB Y₁ Y₂)
    (hloc : ∀ (a : FieldClass F X.toRestriction) (b : FieldClass F X'.toRestriction),
      FieldClass.restrict F X.outEndHom a = FieldClass.restrict F X'.inEndHom b →
        ∃! w : FieldClass F (glue X X').toRestriction,
          FieldClass.restrict F (glueLeftHom X X') w = a ∧
            FieldClass.restrict F (glueRightHom X X') w = b) :
    pushPullCount F (glue X X') = pushPullCount F X' ∘ₗ pushPullCount F X := by
  refine LinearMap.ext fun φ => ?_
  change (lpCountEquiv _).symm (fibreSum F (glue X X') (lpCountEquiv _ φ)) =
    (lpCountEquiv _).symm (fibreSum F X' (lpCountEquiv _
      ((lpCountEquiv _).symm (fibreSum F X (lpCountEquiv _ φ)))))
  rw [LinearEquiv.apply_symm_apply, fibreSum_glue F X X' hloc]
  rfl

/-- **The gluing law.**  Let the fields be finitely many and counted, and let a class of fields
on the glue of two bordisms be the same as a pair of classes of fields on the two pieces with
the same restriction to the common boundary.  Then the operator of the glued bordism in the
push-pull theory is the composite of the operators of the pieces. -/
theorem IsPushPullFamily.map_glue_count
    {Z : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, BordismB Y₀ Y₁ →
      (Lp ℂ 2 (Measure.count : Measure (FieldClass F Y₀.toRestriction)) →ₗ[ℂ]
        Lp ℂ 2 (Measure.count : Measure (FieldClass F Y₁.toRestriction)))}
    (h : IsPushPullFamily F (fun _ => Measure.count) Z) {Y₀ Y₁ Y₂ : ClosedManifold m}
    (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂)
    (hloc : ∀ (a : FieldClass F X.toRestriction) (b : FieldClass F X'.toRestriction),
      FieldClass.restrict F X.outEndHom a = FieldClass.restrict F X'.inEndHom b →
        ∃! w : FieldClass F (glue X X').toRestriction,
          FieldClass.restrict F (glueLeftHom X X') w = a ∧
            FieldClass.restrict F (glueRightHom X X') w = b) :
    Z (glue X X') = Z X' ∘ₗ Z X := by
  obtain rfl := h.unique (isPushPullFamily_pushPullCount F)
  exact pushPullCount_glue F X X' hloc

/-! ### Fields without symmetries -/

section NoSymmetries

variable (S : (Restriction m)ᵒᵖ ⥤ Type u)

/-- For a system of fields without symmetries, given by the set of fields on every manifold, a
class of fields is one field. -/
def fieldClassEquiv (A : Restriction m) : S.obj (op A) ≃ FieldClass (S ⋙ typeToCat) A where
  toFun x := Quotient.mk _ (Discrete.mk x)
  invFun := Quotient.lift (fun d : Discrete (S.obj (op A)) => d.as) fun _ _ ⟨e⟩ =>
    Discrete.eq_of_hom e.hom
  left_inv _ := rfl
  right_inv Φ := by
    induction Φ using Quotient.inductionOn with
    | _ d => rfl

/-- Finitely many fields without symmetries have finitely many classes. -/
instance finite_fieldClass_typeToCat [∀ A : Restriction m, Finite (S.obj (op A))]
    (A : Restriction m) : Finite (FieldClass (S ⋙ typeToCat) A) :=
  Finite.of_equiv _ (fieldClassEquiv S A)

/-- The class of a restricted field is the restriction of the class of the field. -/
theorem restrict_fieldClassEquiv {A B : Restriction m} (f : A ⟶ B) (x : S.obj (op B)) :
    FieldClass.restrict (S ⋙ typeToCat) f (fieldClassEquiv S B x) =
      fieldClassEquiv S A (S.map f.op x) :=
  rfl

/-- **The gluing law for local fields.**  Let the fields have no symmetries, be finitely many on
every manifold and be counted.  At a gluing of two bordisms where the fields are local, the
operator of the glued bordism in the push-pull theory is the composite of the operators of the
two pieces. -/
theorem IsPushPullFamily.map_glue_of_isFibreProductOfFields
    [∀ A : Restriction m, Finite (S.obj (op A))]
    {Z : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, BordismB Y₀ Y₁ →
      (Lp ℂ 2 (Measure.count : Measure (FieldClass (S ⋙ typeToCat) Y₀.toRestriction)) →ₗ[ℂ]
        Lp ℂ 2 (Measure.count : Measure (FieldClass (S ⋙ typeToCat) Y₁.toRestriction)))}
    (h : IsPushPullFamily (S ⋙ typeToCat) (fun _ => Measure.count) Z) {Y₀ Y₁ Y₂ : ClosedManifold m}
    (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂)
    (hloc : IsFibreProductOfFields (S ⋙ typeToCat) X X') :
    Z (glue X X') = Z X' ∘ₗ Z X := by
  rw [isFibreProductOfFields_typeToCat_iff] at hloc
  refine h.map_glue_count (S ⋙ typeToCat) X X' fun a b hab => ?_
  obtain ⟨a, rfl⟩ := (fieldClassEquiv S _).surjective a
  obtain ⟨b, rfl⟩ := (fieldClassEquiv S _).surjective b
  rw [restrict_fieldClassEquiv, restrict_fieldClassEquiv] at hab
  obtain ⟨w, ⟨hw₁, hw₂⟩, huniq⟩ := hloc a b ((fieldClassEquiv S _).injective hab)
  refine ⟨fieldClassEquiv S _ w, ⟨?_, ?_⟩, fun w' hw' => ?_⟩
  · rw [restrict_fieldClassEquiv, hw₁]
  · rw [restrict_fieldClassEquiv, hw₂]
  · obtain ⟨w', rfl⟩ := (fieldClassEquiv S _).surjective w'
    rw [restrict_fieldClassEquiv, restrict_fieldClassEquiv] at hw'
    rw [huniq w' ⟨(fieldClassEquiv S _).injective hw'.1, (fieldClassEquiv S _).injective hw'.2⟩]

end NoSymmetries

/-! ### The sigma model with a finite target -/

section SigmaModel

variable (T : Type) [TopologicalSpace T] [DiscreteTopology T] [Finite T]

/-- The sigma model with a finite discrete target has finitely many fields on every closed
manifold and on every bordism. -/
instance finite_sigmaModel (A : Restriction m) : Finite ((sigmaModel (m := m) T).obj (op A)) := by
  obtain ⟨Y | ⟨Y₀, Y₁, X⟩⟩ := A
  · have : LocallyConnectedSpace Y.carrier :=
      ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin m)) _
    exact ContinuousMap.finite_of_compactSpace Y.carrier T
  · have : LocallyConnectedSpace X.carrier :=
      ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (m + 1)) _
    exact ContinuousMap.finite_of_compactSpace X.carrier T

/-- **The sigma model with a finite target.**  Count the continuous maps from every closed
manifold and from every bordism to a finite discrete space `T`.  These measures have exactly one
push-pull theory. -/
theorem existsUnique_isPushPullFamily_sigmaModel :
    ∃! Z : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, BordismB Y₀ Y₁ →
      (Lp ℂ 2 (Measure.count : Measure (FieldClass (sigmaModel T ⋙ typeToCat) Y₀.toRestriction))
        →ₗ[ℂ] Lp ℂ 2
          (Measure.count : Measure (FieldClass (sigmaModel T ⋙ typeToCat) Y₁.toRestriction))),
      IsPushPullFamily (sigmaModel T ⋙ typeToCat) (fun _ => Measure.count) Z :=
  ⟨_, isPushPullFamily_pushPullCount _, fun _ h => h.unique (isPushPullFamily_pushPullCount _)⟩

/-- **The sigma model is a field theory.**  In the push-pull theory of the sigma model with a
finite target, the operator of every glued bordism is the composite of the operators of its two
pieces. -/
theorem IsPushPullFamily.map_glue_sigmaModel
    {Z : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, BordismB Y₀ Y₁ →
      (Lp ℂ 2 (Measure.count : Measure (FieldClass (sigmaModel T ⋙ typeToCat) Y₀.toRestriction))
        →ₗ[ℂ] Lp ℂ 2
          (Measure.count : Measure (FieldClass (sigmaModel T ⋙ typeToCat) Y₁.toRestriction)))}
    (h : IsPushPullFamily (sigmaModel T ⋙ typeToCat) (fun _ => Measure.count) Z)
    {Y₀ Y₁ Y₂ : ClosedManifold m} (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂) :
    Z (glue X X') = Z X' ∘ₗ Z X :=
  h.map_glue_of_isFibreProductOfFields _ X X' (isFibreProductOfFields_sigmaModel T X X')

omit [Finite T] in
/-- A continuous map from the cylinder over `Y` to a discrete space does not depend on the
coordinate along the cylinder: its value at a point is its value on the incoming end. -/
theorem sigma_cylinder_apply (Y : ClosedManifold m) (φ : C((cylinder Y).carrier, T))
    (p : (cylinder Y).carrier) (t : Set.Icc (0 : ℝ) 1) :
    φ p = φ ((cylinderDiffeomorph Y).symm (t, (cylinderDiffeomorph Y p).2)) := by
  have hcont : Continuous fun s : Set.Icc (0 : ℝ) 1 =>
      φ ((cylinderDiffeomorph Y).symm (s, (cylinderDiffeomorph Y p).2)) :=
    φ.continuous.comp ((cylinderDiffeomorph Y).symm.continuous.comp
      (continuous_id.prodMk continuous_const))
  have h := PreconnectedSpace.constant (inferInstance : PreconnectedSpace (Set.Icc (0 : ℝ) 1))
    hcont (x := (cylinderDiffeomorph Y p).1) (y := t)
  simpa using h

/-- **Cylinders give the identity.**  In the push-pull theory of the sigma model with a finite
target, the operator of the cylinder over a closed manifold is the identity: a map from the
cylinder to the target is the same as a map from the manifold. -/
theorem IsPushPullFamily.map_cylinder_sigmaModel
    {Z : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, BordismB Y₀ Y₁ →
      (Lp ℂ 2 (Measure.count : Measure (FieldClass (sigmaModel T ⋙ typeToCat) Y₀.toRestriction))
        →ₗ[ℂ] Lp ℂ 2
          (Measure.count : Measure (FieldClass (sigmaModel T ⋙ typeToCat) Y₁.toRestriction)))}
    (h : IsPushPullFamily (sigmaModel T ⋙ typeToCat) (fun _ => Measure.count) Z)
    (Y : ClosedManifold m) : Z (cylinder Y) = LinearMap.id := by
  classical
  have hin : ∀ (φ : C((cylinder Y).carrier, T)) (p : (cylinder Y).carrier),
      φ p = φ ((cylinder Y).inEnd (cylinderDiffeomorph Y p).2) := by
    intro φ p
    rw [sigma_cylinder_apply T Y φ p ⟨0, by simp⟩, ← cylinderDiffeomorph_inCollar_zero,
      Diffeomorph.symm_apply_apply]
    rfl
  have hout : ∀ (φ : C((cylinder Y).carrier, T)) (p : (cylinder Y).carrier),
      φ p = φ ((cylinder Y).outEnd (cylinderDiffeomorph Y p).2) := by
    intro φ p
    rw [sigma_cylinder_apply T Y φ p ⟨1, by simp⟩, ← cylinderDiffeomorph_outCollar_zero,
      Diffeomorph.symm_apply_apply]
    rfl
  have hst : ∀ Φ : FieldClass (sigmaModel T ⋙ typeToCat) (cylinder Y).toRestriction,
      FieldClass.restrict (sigmaModel T ⋙ typeToCat) (cylinder Y).outEndHom Φ =
        FieldClass.restrict (sigmaModel T ⋙ typeToCat) (cylinder Y).inEndHom Φ := by
    intro Φ
    obtain ⟨φ, rfl⟩ := (fieldClassEquiv (sigmaModel T) _).surjective Φ
    let φ' : C((cylinder Y).carrier, T) := φ
    rw [restrict_fieldClassEquiv, restrict_fieldClassEquiv]
    refine congrArg _ (ContinuousMap.ext fun y => ?_)
    have hy : (cylinderDiffeomorph Y ((cylinder Y).outEnd y)).2 = y :=
      congrArg Prod.snd (cylinderDiffeomorph_outCollar_zero y)
    change φ' ((cylinder Y).outEnd y) = φ' ((cylinder Y).inEnd y)
    rw [hin φ' ((cylinder Y).outEnd y), hy]
  have hinj : Function.Injective
      (FieldClass.restrict (sigmaModel T ⋙ typeToCat) (cylinder Y).inEndHom) := by
    intro Φ Ψ hΦΨ
    obtain ⟨φ, rfl⟩ := (fieldClassEquiv (sigmaModel T) _).surjective Φ
    obtain ⟨ψ, rfl⟩ := (fieldClassEquiv (sigmaModel T) _).surjective Ψ
    let φ' : C((cylinder Y).carrier, T) := φ
    let ψ' : C((cylinder Y).carrier, T) := ψ
    rw [restrict_fieldClassEquiv, restrict_fieldClassEquiv] at hΦΨ
    have hφψ := (fieldClassEquiv (sigmaModel T) _).injective hΦΨ
    refine congrArg _ (ContinuousMap.ext fun p => ?_)
    change φ' p = ψ' p
    rw [hin φ' p, hin ψ' p]
    exact congrArg (fun a : C(Y.carrier, T) => a (cylinderDiffeomorph Y p).2) hφψ
  have hsurj : Function.Surjective
      (FieldClass.restrict (sigmaModel T ⋙ typeToCat) (cylinder Y).inEndHom) := by
    intro b
    obtain ⟨a, rfl⟩ := (fieldClassEquiv (sigmaModel T) _).surjective b
    let a' : C(Y.carrier, T) := a
    let φ : (sigmaModel (m := m) T).obj (op (cylinder Y).toRestriction) :=
      (⟨fun p => a' (cylinderDiffeomorph Y p).2,
        a'.continuous.comp (continuous_snd.comp (cylinderDiffeomorph Y).continuous)⟩ :
          C((cylinder Y).carrier, T))
    refine ⟨fieldClassEquiv (sigmaModel T) _ φ, ?_⟩
    rw [restrict_fieldClassEquiv]
    refine congrArg _ (ContinuousMap.ext fun y => ?_)
    have hy : (cylinderDiffeomorph Y ((cylinder Y).inEnd y)).2 = y :=
      congrArg Prod.snd (cylinderDiffeomorph_inCollar_zero y)
    change a' (cylinderDiffeomorph Y ((cylinder Y).inEnd y)).2 = a' y
    rw [hy]
  let _ : Fintype (FieldClass (sigmaModel T ⋙ typeToCat) (cylinder Y).toRestriction) :=
    Fintype.ofFinite _
  refine LinearMap.ext fun ψ => (lpCountEquiv _).injective (funext fun b => ?_)
  have key := h.apply_count _ (cylinder Y) ψ (Lp.memLp ψ) b
  rw [Lp.toLp_coeFn] at key
  change (Z (cylinder Y) ψ : _ → ℂ) b = (ψ : _ → ℂ) b
  rw [key]
  obtain ⟨Φ₀, hΦ₀⟩ := hsurj b
  simp only [fibreSum, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single Φ₀]
  · rw [if_pos ((hst Φ₀).trans hΦ₀), hΦ₀]
  · intro Φ _ hne
    exact if_neg fun hΦ => hne (hinj (((hst Φ).symm.trans hΦ).trans hΦ₀.symm))
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **The number of maps.**  In the push-pull theory of the sigma model with a finite target
`T`, the operator of a bordism `X` whose outgoing end is empty sends the constant function `1`
of the fields on the incoming end to the number of the continuous maps from `X` to `T`.  For a
closed manifold `X`, with both ends empty, this number is its partition function. -/
theorem IsPushPullFamily.apply_one_sigmaModel
    {Z : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, BordismB Y₀ Y₁ →
      (Lp ℂ 2 (Measure.count : Measure (FieldClass (sigmaModel T ⋙ typeToCat) Y₀.toRestriction))
        →ₗ[ℂ] Lp ℂ 2
          (Measure.count : Measure (FieldClass (sigmaModel T ⋙ typeToCat) Y₁.toRestriction)))}
    (h : IsPushPullFamily (sigmaModel T ⋙ typeToCat) (fun _ => Measure.count) Z)
    {Y₀ Y₁ : ClosedManifold m} [IsEmpty Y₁.carrier] (X : BordismB Y₀ Y₁)
    (hone : MemLp (1 : FieldClass (sigmaModel T ⋙ typeToCat) Y₀.toRestriction → ℂ) 2
      Measure.count)
    (b : FieldClass (sigmaModel T ⋙ typeToCat) Y₁.toRestriction) :
    (Z X (hone.toLp 1) : FieldClass (sigmaModel T ⋙ typeToCat) Y₁.toRestriction → ℂ) b =
      Nat.card C(X.carrier, T) := by
  classical
  rw [h.apply_count]
  let _ : Fintype (FieldClass (sigmaModel T ⋙ typeToCat) X.toRestriction) := Fintype.ofFinite _
  have hsub : Subsingleton (FieldClass (sigmaModel T ⋙ typeToCat) Y₁.toRestriction) :=
    (fieldClassEquiv (sigmaModel T) Y₁.toRestriction).symm.subsingleton_congr.2
      ⟨fun f g => ContinuousMap.ext fun y => isEmptyElim (y : Y₁.carrier)⟩
  simp only [fibreSum, LinearMap.coe_mk, AddHom.coe_mk, Pi.one_apply]
  simp only [hsub.elim _ b, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← Nat.card_eq_fintype_card,
    ← Nat.card_congr (fieldClassEquiv (sigmaModel T) X.toRestriction)]
  rfl

/-- **A value.**  The interval with both end points incoming is a bordism from two points to
the manifold without points.  In the push-pull theory of the sigma model with a finite target
`T`, its operator sends the constant function `1` to the number of points of `T`: a map from
the interval to `T` is constant. -/
theorem IsPushPullFamily.apply_one_evaluationInterval
    {Z : ∀ ⦃Y₀ Y₁ : ClosedManifold 0⦄, BordismB Y₀ Y₁ →
      (Lp ℂ 2 (Measure.count : Measure (FieldClass (sigmaModel T ⋙ typeToCat) Y₀.toRestriction))
        →ₗ[ℂ] Lp ℂ 2
          (Measure.count : Measure (FieldClass (sigmaModel T ⋙ typeToCat) Y₁.toRestriction)))}
    (h : IsPushPullFamily (sigmaModel T ⋙ typeToCat) (fun _ => Measure.count) Z)
    (hone : MemLp (1 : FieldClass (sigmaModel T ⋙ typeToCat)
      (_root_.BordismB.positivePoint.sum _root_.BordismB.negativePoint).forget.toRestriction → ℂ)
        2 Measure.count)
    (b : FieldClass (sigmaModel T ⋙ typeToCat)
      (_root_.BordismB.ClosedOrientedManifold.empty 0).forget.toRestriction) :
    (Z _root_.BordismB.evaluationInterval.forget (hone.toLp 1) :
      FieldClass (sigmaModel T ⋙ typeToCat)
        (_root_.BordismB.ClosedOrientedManifold.empty 0).forget.toRestriction → ℂ) b =
      Nat.card T := by
  have : IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty 0).forget.carrier :=
    inferInstanceAs (IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty 0).carrier)
  have hpt : ConnectedSpace _root_.BordismB.positivePoint.carrier :=
    inferInstanceAs (ConnectedSpace (EuclideanSpace ℝ (Fin 0)))
  have hconn : ConnectedSpace _root_.BordismB.evaluationInterval.forget.carrier :=
    _root_.BordismB.connectedSpace_cylinder _root_.BordismB.positivePoint
  rw [h.apply_one_sigmaModel T _root_.BordismB.evaluationInterval.forget hone b,
    ContinuousMap.natCard_of_connectedSpace]

/-- **Not every family of operators.**  The zero operators are not the push-pull theory of the
sigma model with a finite non-empty target. -/
theorem not_isPushPullFamily_zero_sigmaModel [Nonempty T] :
    ¬ IsPushPullFamily (sigmaModel (m := 0) T ⋙ typeToCat) (fun _ => Measure.count)
      fun _ _ _ => 0 := by
  intro h
  let b : FieldClass (sigmaModel (m := 0) T ⋙ typeToCat)
      (_root_.BordismB.ClosedOrientedManifold.empty 0).forget.toRestriction :=
    fieldClassEquiv (sigmaModel T) _ (ContinuousMap.const _ (Classical.arbitrary T))
  have h₁ := h.apply_one_evaluationInterval T MemLp.of_discrete b
  rw [LinearMap.zero_apply, Measure.ae_count_iff.1 (Lp.coeFn_zero _ _ _) b, Pi.zero_apply] at h₁
  exact Nat.card_pos.ne' (by exact_mod_cast h₁.symm)

end SigmaModel

/-- **Infinitely many fields.**  Count the maps from the closed manifolds of dimension `0` and
from the bordisms between them to the natural numbers.  These measures have no push-pull
theory: the manifold without points has one map, of measure `1`, and the circle, cut into two
intervals, has infinitely many, so the constant function `1` has no integral over the fields on
the circle. -/
theorem not_exists_isPushPullFamily_sigmaModel_nat :
    ¬ ∃ Z : ∀ ⦃Y₀ Y₁ : ClosedManifold 0⦄, BordismB Y₀ Y₁ →
      (Lp ℂ 2 (Measure.count : Measure (FieldClass (sigmaModel ℕ ⋙ typeToCat) Y₀.toRestriction))
        →ₗ[ℂ] Lp ℂ 2
          (Measure.count : Measure (FieldClass (sigmaModel ℕ ⋙ typeToCat) Y₁.toRestriction))),
      IsPushPullFamily (sigmaModel ℕ ⋙ typeToCat) (fun _ => Measure.count) Z := by
  rintro ⟨Z, h⟩
  let E : ClosedManifold 0 := (_root_.BordismB.ClosedOrientedManifold.empty 0).forget
  have hE : IsEmpty E.carrier :=
    inferInstanceAs (IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty 0).carrier)
  let X : BordismB E E :=
    glue (_root_.BordismB.cylinder _root_.BordismB.positivePoint).bendIn.forget
      _root_.BordismB.evaluationInterval.forget
  have hsub : Subsingleton C(E.carrier, ℕ) :=
    ⟨fun f g => ContinuousMap.ext fun y => isEmptyElim y⟩
  have hfin : Finite (FieldClass (sigmaModel ℕ ⋙ typeToCat) E.toRestriction) :=
    Finite.of_equiv C(E.carrier, ℕ) (fieldClassEquiv (sigmaModel ℕ) E.toRestriction)
  have hX := h.isFiniteMeasure X
  let x₀ : X.carrier := glueInl _ _
    ((_root_.BordismB.cylinder _root_.BordismB.positivePoint).bendIn.forget.outEnd
      (Sum.inl (0 : EuclideanSpace ℝ (Fin 0))))
  have hmaps : Infinite C(X.carrier, ℕ) :=
    Infinite.of_injective (fun n : ℕ => ContinuousMap.const X.carrier n) fun a b hab =>
      DFunLike.congr_fun hab x₀
  have hinf : Infinite (FieldClass (sigmaModel ℕ ⋙ typeToCat) X.toRestriction) :=
    (fieldClassEquiv (sigmaModel ℕ) X.toRestriction).infinite_iff.1 hmaps
  exact measure_ne_top
    (Measure.count : Measure (FieldClass (sigmaModel ℕ ⋙ typeToCat) X.toRestriction)) Set.univ
    (Measure.count_apply_infinite Set.infinite_univ)

/-! ### Symmetries count -/

section Symmetries

/-- Maps to `T` with a symmetry between any two of them: the fields on a manifold are the
continuous maps from the manifold to `T`, they restrict by composition, and from every field to
every field there is exactly one symmetry.  Such are the sections of a trivial principal bundle,
which the gauge transformations carry to one another. -/
def gaugedMaps (T : Type) [TopologicalSpace T] : (Restriction m)ᵒᵖ ⥤ Cat.{0, 0} where
  obj A := Cat.of (Codiscrete C(A.unop.obj.carrier, T))
  map {A _} f := (Codiscrete.functor fun φ : Codiscrete C(A.unop.obj.carrier, T) =>
    φ.as.comp (Restriction.toContinuousMap f.unop)).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

variable (T : Type) [TopologicalSpace T] [Nonempty T]

/-- All the maps to a non-empty `T` with a symmetry between any two form one class of fields. -/
instance unique_fieldClass_gaugedMaps (A : Restriction m) :
    Unique (FieldClass (gaugedMaps T) A) where
  default := Quotient.mk _
    (Codiscrete.mk (ContinuousMap.const A.obj.carrier (Classical.arbitrary T)))
  uniq Φ := by
    induction Φ using Quotient.inductionOn with
    | _ x => exact Quotient.sound ⟨Codiscrete.iso _ _⟩

/-- **Fields joined by a symmetry are one field.**  Take the maps to a non-empty space `T` with
a symmetry between any two of them, and count the classes of fields.  The push-pull theory
exists, and the operator of every bordism sends the constant function `1` to the constant
function `1`: the maps from the bordism to `T`, however many, are one class of fields. -/
theorem exists_isPushPullFamily_gaugedMaps :
    ∃ Z : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, BordismB Y₀ Y₁ →
      (Lp ℂ 2 (Measure.count : Measure (FieldClass (gaugedMaps T) Y₀.toRestriction)) →ₗ[ℂ]
        Lp ℂ 2 (Measure.count : Measure (FieldClass (gaugedMaps T) Y₁.toRestriction))),
      IsPushPullFamily (gaugedMaps T) (fun _ => Measure.count) Z ∧
        ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁)
          (hone : MemLp (1 : FieldClass (gaugedMaps T) Y₀.toRestriction → ℂ) 2 Measure.count)
          (b : FieldClass (gaugedMaps T) Y₁.toRestriction),
          (Z X (hone.toLp 1) : FieldClass (gaugedMaps T) Y₁.toRestriction → ℂ) b = 1 := by
  refine ⟨pushPullCount (gaugedMaps T), isPushPullFamily_pushPullCount _, fun Y₀ Y₁ X hone b => ?_⟩
  rw [pushPullCount_apply]
  simp only [fibreSum, LinearMap.coe_mk, AddHom.coe_mk, Pi.one_apply,
    eq_iff_true_of_subsingleton, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  rw [(@Fintype.card_eq_one_iff _ (Fintype.ofFinite _)).2
    ⟨default, fun Φ => Subsingleton.elim _ _⟩, Nat.cast_one]

end Symmetries

/-! ### Finitely many fields, weighted -/

section Weighted

variable (μ : ∀ A : Restriction m, Measure (FieldClass F A))

open Classical in
/-- The weighted sum over the fields of a bordism `X` with a given restriction to the outgoing
end: the function `b ↦ (∑ μ_X {Φ} * f (s Φ)) / μ_{Y₁} {b}`, the sum over the classes `Φ` of
fields on `X` with `t Φ = b`. -/
def weightedFibreSum ⦃Y₀ Y₁ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁) :
    (FieldClass F Y₀.toRestriction → ℂ) →ₗ[ℂ] (FieldClass F Y₁.toRestriction → ℂ) :=
  haveI := Fintype.ofFinite (FieldClass F X.toRestriction)
  { toFun := fun f b => ((μ Y₁.toRestriction).real {b} : ℂ)⁻¹ *
      ∑ Φ : FieldClass F X.toRestriction, if FieldClass.restrict F X.outEndHom Φ = b then
        ((μ X.toRestriction).real {Φ} : ℂ) * f (FieldClass.restrict F X.inEndHom Φ) else 0
    map_add' := fun f g => funext fun b => by
      simp only [Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun Φ _ => by split_ifs <;> simp [mul_add]
    map_smul' := fun c f => funext fun b => by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun Φ _ => by split_ifs <;> ring }

variable [∀ A : Restriction m, IsFiniteMeasure (μ A)]
  (hμ : ∀ (A : Restriction m) (a : FieldClass F A), μ A {a} ≠ 0)

/-- When every manifold has finitely many classes of fields, each of positive finite measure,
the operator of a bordism `X` is weighted summation over the fields on `X`. -/
def pushPullFinite ⦃Y₀ Y₁ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁) :
    Lp ℂ 2 (μ Y₀.toRestriction) →ₗ[ℂ] Lp ℂ 2 (μ Y₁.toRestriction) :=
  (lpFiniteEquiv (μ Y₁.toRestriction) (hμ _)).symm.toLinearMap ∘ₗ weightedFibreSum F μ X ∘ₗ
    (lpFiniteEquiv (μ Y₀.toRestriction) (hμ _)).toLinearMap

/-- The values of the operator that sums over the fields with weights. -/
theorem pushPullFinite_apply ⦃Y₀ Y₁ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁)
    (f : FieldClass F Y₀.toRestriction → ℂ) (hf : MemLp f 2 (μ Y₀.toRestriction))
    (b : FieldClass F Y₁.toRestriction) :
    (pushPullFinite F μ hμ X (hf.toLp f) : FieldClass F Y₁.toRestriction → ℂ) b =
      weightedFibreSum F μ X f b := by
  have h₁ : pushPullFinite F μ hμ X (hf.toLp f) =
      (lpFiniteEquiv (μ Y₁.toRestriction) (hμ _)).symm
        (weightedFibreSum F μ X (lpFiniteEquiv (μ Y₀.toRestriction) (hμ _) (hf.toLp f))) := rfl
  have h₂ : lpFiniteEquiv (μ Y₀.toRestriction) (hμ _) (hf.toLp f) = f :=
    (lpFiniteEquiv (μ Y₀.toRestriction) (hμ _)).apply_symm_apply f
  rw [h₁, h₂, ← lpFiniteEquiv_apply (hμ _), LinearEquiv.apply_symm_apply]

/-- **Finitely many fields with weights.**  When every closed manifold and every bordism has
finitely many classes of fields, each of positive finite measure, the push-pull theory exists:
its operators sum over the fields of the bordism with the weights given by the measures. -/
theorem isPushPullFamily_pushPullFinite : IsPushPullFamily F μ (pushPullFinite F μ hμ) := by
  classical
  intro Y₀ Y₁ X f g hf hg
  let _ : Fintype (FieldClass F X.toRestriction) := Fintype.ofFinite _
  let _ : Fintype (FieldClass F Y₁.toRestriction) := Fintype.ofFinite _
  refine ⟨Integrable.of_finite, ?_⟩
  rw [inner_lp_finite, integral_fintype Integrable.of_finite]
  have hg' : ∀ b, (hg.toLp g : FieldClass F Y₁.toRestriction → ℂ) b = g b :=
    (ae_iff_forall_of_singleton_ne_zero (hμ _)).1 (MemLp.coeFn_toLp hg)
  have hm : ∀ b : FieldClass F Y₁.toRestriction, ((μ Y₁.toRestriction).real {b} : ℂ) ≠ 0 :=
    fun b => Complex.ofReal_ne_zero.2
      (ENNReal.toReal_ne_zero.2 ⟨hμ _ b, measure_ne_top _ _⟩)
  simp only [hg', pushPullFinite_apply]
  change ∑ b, ((μ Y₁.toRestriction).real {b} : ℂ) * (conj (g b) *
    (((μ Y₁.toRestriction).real {b} : ℂ)⁻¹ * ∑ Φ : FieldClass F X.toRestriction,
      (if FieldClass.restrict F X.outEndHom Φ = b then
        ((μ X.toRestriction).real {Φ} : ℂ) * f (FieldClass.restrict F X.inEndHom Φ) else 0))) = _
  have step : ∀ b : FieldClass F Y₁.toRestriction,
      ((μ Y₁.toRestriction).real {b} : ℂ) * (conj (g b) *
        (((μ Y₁.toRestriction).real {b} : ℂ)⁻¹ * ∑ Φ : FieldClass F X.toRestriction,
          (if FieldClass.restrict F X.outEndHom Φ = b then
            ((μ X.toRestriction).real {Φ} : ℂ) * f (FieldClass.restrict F X.inEndHom Φ)
          else 0))) =
      ∑ Φ : FieldClass F X.toRestriction, (if FieldClass.restrict F X.outEndHom Φ = b then
        (μ X.toRestriction).real {Φ} • (conj (g (FieldClass.restrict F X.outEndHom Φ)) *
          f (FieldClass.restrict F X.inEndHom Φ)) else 0) := by
    intro b
    rw [mul_left_comm, mul_inv_cancel_left₀ (hm b), Finset.mul_sum]
    refine Finset.sum_congr rfl fun Φ _ => ?_
    split_ifs with hΦ
    · rw [hΦ, Complex.real_smul]
      ring
    · rw [mul_zero]
  simp only [step]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Φ _ => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

include hμ in
/-- When the fields are finitely many, each class of positive finite measure, the operators of
the push-pull theory sum over the fields of the bordism with the weights of the measures: the
value on a class `b` of the image of `f` is the sum of `μ_X {Φ} * f (s Φ)` over the classes `Φ`
of fields on the bordism with `t Φ = b`, divided by `μ_{Y₁} {b}`. -/
theorem IsPushPullFamily.apply_finite
    {Z : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, BordismB Y₀ Y₁ →
      (Lp ℂ 2 (μ Y₀.toRestriction) →ₗ[ℂ] Lp ℂ 2 (μ Y₁.toRestriction))}
    (h : IsPushPullFamily F μ Z) ⦃Y₀ Y₁ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁)
    (f : FieldClass F Y₀.toRestriction → ℂ) (hf : MemLp f 2 (μ Y₀.toRestriction))
    (b : FieldClass F Y₁.toRestriction) :
    (Z X (hf.toLp f) : FieldClass F Y₁.toRestriction → ℂ) b = weightedFibreSum F μ X f b := by
  rw [h.unique (isPushPullFamily_pushPullFinite F μ hμ)]
  exact pushPullFinite_apply F μ hμ X f hf b

include hμ in
/-- **The gluing law for measures compatible with gluing.**  Let the fields be finitely many,
each class of positive finite measure, and let the measures be compatible with a gluing of two
bordisms in this sense: for classes `a` and `b` of fields on the two pieces with the same
restriction `c` to the common boundary, the measure of the classes of fields on the glued
bordism that restrict to `a` and to `b`, times the measure of `c`, is the product of the
measures of `a` and of `b`.  Then the operator of the glued bordism in the push-pull theory is
the composite of the operators of the pieces. -/
theorem IsPushPullFamily.map_glue_finite
    {Z : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, BordismB Y₀ Y₁ →
      (Lp ℂ 2 (μ Y₀.toRestriction) →ₗ[ℂ] Lp ℂ 2 (μ Y₁.toRestriction))}
    (h : IsPushPullFamily F μ Z) {Y₀ Y₁ Y₂ : ClosedManifold m} (X : BordismB Y₀ Y₁)
    (X' : BordismB Y₁ Y₂)
    (hcompat : ∀ (a : FieldClass F X.toRestriction) (b : FieldClass F X'.toRestriction),
      FieldClass.restrict F X.outEndHom a = FieldClass.restrict F X'.inEndHom b →
        μ (glue X X').toRestriction {w | FieldClass.restrict F (glueLeftHom X X') w = a ∧
            FieldClass.restrict F (glueRightHom X X') w = b} *
          μ Y₁.toRestriction {FieldClass.restrict F X.outEndHom a} =
        μ X.toRestriction {a} * μ X'.toRestriction {b}) :
    Z (glue X X') = Z X' ∘ₗ Z X := by
  classical
  obtain rfl := h.unique (isPushPullFamily_pushPullFinite F μ hμ)
  refine LinearMap.ext fun φ => ?_
  change (lpFiniteEquiv _ (hμ _)).symm
      (weightedFibreSum F μ (glue X X') (lpFiniteEquiv _ (hμ _) φ)) =
    (lpFiniteEquiv _ (hμ _)).symm (weightedFibreSum F μ X' (lpFiniteEquiv _ (hμ _)
      ((lpFiniteEquiv _ (hμ _)).symm (weightedFibreSum F μ X (lpFiniteEquiv _ (hμ _) φ)))))
  rw [LinearEquiv.apply_symm_apply]
  congr 1
  generalize lpFiniteEquiv (μ Y₀.toRestriction) (hμ _) φ = f
  funext c
  let _ : Fintype (FieldClass F X.toRestriction) := Fintype.ofFinite _
  let _ : Fintype (FieldClass F X'.toRestriction) := Fintype.ofFinite _
  let _ : Fintype (FieldClass F (glue X X').toRestriction) := Fintype.ofFinite _
  have hcomm : ∀ w : FieldClass F (glue X X').toRestriction,
      FieldClass.restrict F X.outEndHom (FieldClass.restrict F (glueLeftHom X X') w) =
        FieldClass.restrict F X'.inEndHom (FieldClass.restrict F (glueRightHom X X') w) := by
    intro w
    rw [← FieldClass.restrict_comp, ← FieldClass.restrict_comp, outEndHom_comp_glueLeftHom]
  have hm : ∀ y : FieldClass F Y₁.toRestriction, ((μ Y₁.toRestriction).real {y} : ℂ) ≠ 0 :=
    fun y => Complex.ofReal_ne_zero.2
      (ENNReal.toReal_ne_zero.2 ⟨hμ _ y, measure_ne_top _ _⟩)
  -- the measure of the classes on the glued bordism over a pair of classes on the pieces
  have hK : ∀ (a : FieldClass F X.toRestriction) (b : FieldClass F X'.toRestriction),
      (∑ w : FieldClass F (glue X X').toRestriction,
        if FieldClass.restrict F (glueLeftHom X X') w = a ∧
            FieldClass.restrict F (glueRightHom X X') w = b then
          ((μ (glue X X').toRestriction).real {w} : ℂ) else 0) =
      if FieldClass.restrict F X.outEndHom a = FieldClass.restrict F X'.inEndHom b then
        ((μ X.toRestriction).real {a} : ℂ) * ((μ X'.toRestriction).real {b} : ℂ) *
          ((μ Y₁.toRestriction).real {FieldClass.restrict F X.outEndHom a} : ℂ)⁻¹
      else 0 := by
    intro a b
    split_ifs with hab
    · have h₁ := congrArg ENNReal.toReal (hcompat a b hab)
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at h₁
      have h₂ : (μ (glue X X').toRestriction).real
          {w | FieldClass.restrict F (glueLeftHom X X') w = a ∧
            FieldClass.restrict F (glueRightHom X X') w = b} =
          ∑ w : FieldClass F (glue X X').toRestriction,
            if FieldClass.restrict F (glueLeftHom X X') w = a ∧
                FieldClass.restrict F (glueRightHom X X') w = b then
              (μ (glue X X').toRestriction).real {w} else 0 := by
        rw [← Finset.sum_filter, sum_measureReal_singleton]
        congr 1
        ext w
        simp
      rw [eq_mul_inv_iff_mul_eq₀ (hm _)]
      have h₃ : (μ (glue X X').toRestriction).real
          {w | FieldClass.restrict F (glueLeftHom X X') w = a ∧
            FieldClass.restrict F (glueRightHom X X') w = b} *
          (μ Y₁.toRestriction).real {FieldClass.restrict F X.outEndHom a} =
          (μ X.toRestriction).real {a} * (μ X'.toRestriction).real {b} := h₁
      rw [h₂] at h₃
      have h₄ := congrArg Complex.ofReal h₃
      simp only [Complex.ofReal_mul, Complex.ofReal_sum, apply_ite Complex.ofReal,
        Complex.ofReal_zero] at h₄
      exact h₄
    · refine Finset.sum_eq_zero fun w _ => if_neg fun hw => hab ?_
      rw [← hw.1, ← hw.2]
      exact hcomm w
  change ((μ Y₂.toRestriction).real {c} : ℂ)⁻¹ *
      ∑ w : FieldClass F (glue X X').toRestriction,
        (if FieldClass.restrict F (glue X X').outEndHom w = c then
          ((μ (glue X X').toRestriction).real {w} : ℂ) *
            f (FieldClass.restrict F (glue X X').inEndHom w) else 0) =
    ((μ Y₂.toRestriction).real {c} : ℂ)⁻¹ * ∑ b : FieldClass F X'.toRestriction,
      (if FieldClass.restrict F X'.outEndHom b = c then
        ((μ X'.toRestriction).real {b} : ℂ) *
          (((μ Y₁.toRestriction).real {FieldClass.restrict F X'.inEndHom b} : ℂ)⁻¹ *
            ∑ a : FieldClass F X.toRestriction,
              (if FieldClass.restrict F X.outEndHom a = FieldClass.restrict F X'.inEndHom b then
                ((μ X.toRestriction).real {a} : ℂ) * f (FieldClass.restrict F X.inEndHom a)
              else 0)) else 0)
  congr 1
  have hL : ∑ w : FieldClass F (glue X X').toRestriction,
        (if FieldClass.restrict F (glue X X').outEndHom w = c then
          ((μ (glue X X').toRestriction).real {w} : ℂ) *
            f (FieldClass.restrict F (glue X X').inEndHom w) else 0) =
      ∑ b : FieldClass F X'.toRestriction, ∑ a : FieldClass F X.toRestriction,
        (∑ w : FieldClass F (glue X X').toRestriction,
          if FieldClass.restrict F (glueLeftHom X X') w = a ∧
              FieldClass.restrict F (glueRightHom X X') w = b then
            ((μ (glue X X').toRestriction).real {w} : ℂ) else 0) *
          (if FieldClass.restrict F X'.outEndHom b = c then
            f (FieldClass.restrict F X.inEndHom a) else 0) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [ite_and, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [outEndHom_glue, inEndHom_glue, FieldClass.restrict_comp, FieldClass.restrict_comp]
    simp only [mul_ite, mul_zero]
  have hR : ∑ b : FieldClass F X'.toRestriction,
      (if FieldClass.restrict F X'.outEndHom b = c then
        ((μ X'.toRestriction).real {b} : ℂ) *
          (((μ Y₁.toRestriction).real {FieldClass.restrict F X'.inEndHom b} : ℂ)⁻¹ *
            ∑ a : FieldClass F X.toRestriction,
              (if FieldClass.restrict F X.outEndHom a = FieldClass.restrict F X'.inEndHom b then
                ((μ X.toRestriction).real {a} : ℂ) * f (FieldClass.restrict F X.inEndHom a)
              else 0)) else 0) =
      ∑ b : FieldClass F X'.toRestriction, ∑ a : FieldClass F X.toRestriction,
        (if FieldClass.restrict F X.outEndHom a = FieldClass.restrict F X'.inEndHom b then
          ((μ X.toRestriction).real {a} : ℂ) * ((μ X'.toRestriction).real {b} : ℂ) *
            ((μ Y₁.toRestriction).real {FieldClass.restrict F X.outEndHom a} : ℂ)⁻¹
        else 0) *
          (if FieldClass.restrict F X'.outEndHom b = c then
            f (FieldClass.restrict F X.inEndHom a) else 0) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : FieldClass.restrict F X'.outEndHom b = c
    · simp only [hb, if_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with hab
      · rw [hab]
        ring
      · simp
    · simp only [hb, if_false, mul_zero, Finset.sum_const_zero]
  rw [hL, hR]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [hK a b]

end Weighted

/-! ### Gauge symmetries weigh a field -/

section GaugeWeights

open scoped ENNReal

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G]
  [Finite G]

/-- The trivial bundle is the only class of fields of the trivial bundles. -/
instance unique_fieldClass_trivialBundles (A : Restriction m) :
    Unique (FieldClass (trivialBundles G) A) where
  default := (Quotient.mk _ (SingleObj.star C(A.obj.carrier, G)) :
    FieldClass (trivialBundles G) A)
  uniq Φ := by
    induction Φ using Quotient.inductionOn with
    | _ x => rfl

/-- The measure that weighs a field by its symmetries: the trivial bundle on a manifold has the
inverse of the number of its gauge transformations as measure. -/
def gaugeMeasure (A : Restriction m) : Measure (FieldClass (trivialBundles G) A) :=
  (Nat.card C(A.obj.carrier, G) : ℝ≥0∞)⁻¹ • Measure.count

omit [IsTopologicalGroup G] in
/-- A manifold has finitely many gauge transformations, and at least one. -/
theorem natCard_gaugeTransformations_ne_zero (A : Restriction m) :
    Nat.card C(A.obj.carrier, G) ≠ 0 :=
  haveI : Finite C(A.obj.carrier, G) := finite_sigmaModel G A
  haveI : Nonempty C(A.obj.carrier, G) := ⟨1⟩
  Nat.card_pos.ne'

instance isFiniteMeasure_gaugeMeasure (A : Restriction m) : IsFiniteMeasure (gaugeMeasure G A) :=
  Measure.smul_finite _ (ENNReal.inv_ne_top.2
    (Nat.cast_ne_zero.2 (natCard_gaugeTransformations_ne_zero G A)))

omit [DiscreteTopology G] [Finite G] in
/-- The measure of the trivial bundle. -/
theorem gaugeMeasure_singleton (A : Restriction m) (a : FieldClass (trivialBundles G) A) :
    gaugeMeasure G A {a} = (Nat.card C(A.obj.carrier, G) : ℝ≥0∞)⁻¹ := by
  rw [gaugeMeasure, Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

omit [DiscreteTopology G] [Finite G] in
/-- The trivial bundle has positive measure. -/
theorem gaugeMeasure_singleton_ne_zero (A : Restriction m)
    (a : FieldClass (trivialBundles G) A) : gaugeMeasure G A {a} ≠ 0 := by
  rw [gaugeMeasure_singleton]
  exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)

/-- **Gauge symmetries weigh a field.**  Take the trivial bundles with a finite structure group
`G` and their gauge transformations, and give the trivial bundle on every manifold the inverse
of the number of its gauge transformations as measure.  In the push-pull theory the operator of
a bordism `X` sends the constant function `1` to the number of gauge transformations of the
outgoing end divided by the number of gauge transformations of `X`. -/
theorem IsPushPullFamily.apply_one_trivialBundles
    {Z : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, BordismB Y₀ Y₁ →
      (Lp ℂ 2 (gaugeMeasure G Y₀.toRestriction) →ₗ[ℂ] Lp ℂ 2 (gaugeMeasure G Y₁.toRestriction))}
    (h : IsPushPullFamily (trivialBundles G) (gaugeMeasure G) Z) ⦃Y₀ Y₁ : ClosedManifold m⦄
    (X : BordismB Y₀ Y₁)
    (hone : MemLp (1 : FieldClass (trivialBundles G) Y₀.toRestriction → ℂ) 2
      (gaugeMeasure G Y₀.toRestriction))
    (b : FieldClass (trivialBundles G) Y₁.toRestriction) :
    (Z X (hone.toLp 1) : FieldClass (trivialBundles G) Y₁.toRestriction → ℂ) b =
      (Nat.card C(Y₁.carrier, G) : ℂ) / (Nat.card C(X.carrier, G) : ℂ) := by
  classical
  rw [h.apply_finite (trivialBundles G) (gaugeMeasure G) (gaugeMeasure_singleton_ne_zero G)]
  let _ : Fintype (FieldClass (trivialBundles G) X.toRestriction) := Fintype.ofFinite _
  simp only [weightedFibreSum, LinearMap.coe_mk, AddHom.coe_mk, Pi.one_apply, mul_one,
    eq_iff_true_of_subsingleton, if_true]
  rw [Finset.sum_eq_single (default : FieldClass (trivialBundles G) X.toRestriction)
    (fun Φ _ hΦ => absurd (Subsingleton.elim _ _) hΦ) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Measure.real, gaugeMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast
  rw [inv_inv, div_eq_mul_inv]

omit [DiscreteTopology G] [Finite G] in
/-- Counting gauge transformations at a gluing where the trivial bundles are local: the pairs
of gauge transformations of the two pieces are as many as the pairs of a gauge transformation
of the common boundary and a gauge transformation of the glued bordism. -/
theorem natCard_gaugeTransformations_glue {Y₀ Y₁ Y₂ : ClosedManifold m} (X : BordismB Y₀ Y₁)
    (X' : BordismB Y₁ Y₂) (hloc : IsFibreProductOfFields (trivialBundles G) X X') :
    Nat.card C(X.carrier, G) * Nat.card C(X'.carrier, G) =
      Nat.card C(Y₁.carrier, G) * Nat.card C((glue X X').carrier, G) := by
  rw [isFibreProductOfFields_trivialBundles_iff] at hloc
  choose α β hαβ using hloc
  have hq : ∀ φ : C(Y₁.carrier, G), (β φ).comp X'.inEnd * ((α φ).comp X.outEnd)⁻¹ = φ :=
    fun φ => ContinuousMap.ext fun y => (hαβ φ y).symm
  rw [← Nat.card_prod, ← Nat.card_prod]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun p : C(Y₁.carrier, G) × C((glue X X').carrier, G) =>
      (α p.1 * p.2.comp (glueLeft X X'), β p.1 * p.2.comp (glueRight X X')))
    ⟨fun p p' hpp' => ?_, fun ab => ?_⟩)).symm
  · have h₁ : α p.1 * p.2.comp (glueLeft X X') = α p'.1 * p'.2.comp (glueLeft X X') :=
      congrArg Prod.fst hpp'
    have h₂ : β p.1 * p.2.comp (glueRight X X') = β p'.1 * p'.2.comp (glueRight X X') :=
      congrArg Prod.snd hpp'
    have key : ∀ r : C(Y₁.carrier, G) × C((glue X X').carrier, G),
        (β r.1 * r.2.comp (glueRight X X')).comp X'.inEnd *
          ((α r.1 * r.2.comp (glueLeft X X')).comp X.outEnd)⁻¹ = r.1 := by
      intro r
      rw [ContinuousMap.mul_comp, ContinuousMap.mul_comp, ContinuousMap.comp_assoc,
        ContinuousMap.comp_assoc, glueLeft_comp_outEnd, mul_inv_rev, mul_assoc,
        mul_inv_cancel_left, hq]
    have hφ : p.1 = p'.1 := by rw [← key p, ← key p', h₁, h₂]
    rw [hφ] at h₁ h₂
    have hw := (existsUnique_continuousMap_glue X X' (p'.2.comp (glueLeft X X'))
      (p'.2.comp (glueRight X X')) (by
        rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, glueLeft_comp_outEnd])).unique
      ⟨mul_left_cancel h₁, mul_left_cancel h₂⟩ ⟨rfl, rfl⟩
    exact Prod.ext hφ hw
  · obtain ⟨a, b⟩ := ab
    let φ : C(Y₁.carrier, G) := b.comp X'.inEnd * (a.comp X.outEnd)⁻¹
    have hagree : ((α φ)⁻¹ * a).comp X.outEnd = ((β φ)⁻¹ * b).comp X'.inEnd := by
      have h := hq φ
      rw [ContinuousMap.mul_comp, ContinuousMap.mul_comp, ContinuousMap.inv_comp,
        ContinuousMap.inv_comp]
      have h' : (β φ).comp X'.inEnd * ((α φ).comp X.outEnd)⁻¹ =
          b.comp X'.inEnd * (a.comp X.outEnd)⁻¹ := h
      rw [mul_inv_eq_iff_eq_mul, mul_assoc] at h'
      rw [h']
      group
    obtain ⟨w, ⟨hw₁, hw₂⟩, -⟩ := existsUnique_continuousMap_glue X X' _ _ hagree
    refine ⟨(φ, w), Prod.ext ?_ ?_⟩
    · change α φ * w.comp (glueLeft X X') = a
      rw [hw₁, mul_inv_cancel_left]
    · change β φ * w.comp (glueRight X X') = b
      rw [hw₂, mul_inv_cancel_left]

/-- **The gluing law for a gauge theory.**  Take the trivial bundles with a finite structure
group and their gauge transformations, the trivial bundle weighed by the inverse of the number
of its gauge transformations.  At a gluing of two bordisms where these fields are local, as
stacks, the operator of the glued bordism in the push-pull theory is the composite of the
operators of the two pieces: there the weights are compatible with the gluing. -/
theorem IsPushPullFamily.map_glue_trivialBundles
    {Z : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, BordismB Y₀ Y₁ →
      (Lp ℂ 2 (gaugeMeasure G Y₀.toRestriction) →ₗ[ℂ] Lp ℂ 2 (gaugeMeasure G Y₁.toRestriction))}
    (h : IsPushPullFamily (trivialBundles G) (gaugeMeasure G) Z) {Y₀ Y₁ Y₂ : ClosedManifold m}
    (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂)
    (hloc : IsFibreProductOfFields (trivialBundles G) X X') :
    Z (glue X X') = Z X' ∘ₗ Z X := by
  refine h.map_glue_finite (trivialBundles G) (gaugeMeasure G)
    (gaugeMeasure_singleton_ne_zero G) X X' fun a b _ => ?_
  have hset : {w : FieldClass (trivialBundles G) (glue X X').toRestriction |
      FieldClass.restrict (trivialBundles G) (glueLeftHom X X') w = a ∧
        FieldClass.restrict (trivialBundles G) (glueRightHom X X') w = b} = {default} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, eq_iff_true_of_subsingleton, and_self]
  rw [hset, gaugeMeasure_singleton, gaugeMeasure_singleton, gaugeMeasure_singleton,
    gaugeMeasure_singleton]
  change ((Nat.card C((glue X X').carrier, G) : ℝ≥0∞))⁻¹ * ((Nat.card C(Y₁.carrier, G) : ℝ≥0∞))⁻¹ =
    ((Nat.card C(X.carrier, G) : ℝ≥0∞))⁻¹ * ((Nat.card C(X'.carrier, G) : ℝ≥0∞))⁻¹
  rw [← ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    ← ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    ← Nat.cast_mul, ← Nat.cast_mul, natCard_gaugeTransformations_glue G X X' hloc, mul_comm]

/-- **A gauge theory.**  For the trivial bundles with a finite structure group, weighed by the
inverse of the number of their gauge transformations, there is exactly one push-pull theory. -/
theorem existsUnique_isPushPullFamily_trivialBundles :
    ∃! Z : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, BordismB Y₀ Y₁ →
      (Lp ℂ 2 (gaugeMeasure G Y₀.toRestriction) →ₗ[ℂ] Lp ℂ 2 (gaugeMeasure G Y₁.toRestriction)),
      IsPushPullFamily (trivialBundles G) (gaugeMeasure G) Z :=
  ⟨_, isPushPullFamily_pushPullFinite _ _ (gaugeMeasure_singleton_ne_zero G), fun _ h =>
    h.unique (isPushPullFamily_pushPullFinite _ _ (gaugeMeasure_singleton_ne_zero G))⟩

/-- Gluing a cylinder to a bordism: there the trivial bundles are local, so the operator of the
glued bordism is the composite of the operators of the bordism and of the cylinder. -/
theorem IsPushPullFamily.map_glue_cylinder_trivialBundles
    {Z : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, BordismB Y₀ Y₁ →
      (Lp ℂ 2 (gaugeMeasure G Y₀.toRestriction) →ₗ[ℂ] Lp ℂ 2 (gaugeMeasure G Y₁.toRestriction))}
    (h : IsPushPullFamily (trivialBundles G) (gaugeMeasure G) Z) {Y₀ Y₁ : ClosedManifold m}
    (X : BordismB Y₀ Y₁) : Z (glue X (cylinder Y₁)) = Z (cylinder Y₁) ∘ₗ Z X :=
  h.map_glue_trivialBundles G X (cylinder Y₁) (isFibreProductOfFields_trivialBundles_cylinder G X)

/-- **A value.**  For the interval with both end points incoming, the operator sends the
constant function `1` to the inverse of the number of elements of `G`: the interval has one
gauge transformation for every element of `G`, the manifold without points has one. -/
theorem IsPushPullFamily.apply_one_trivialBundles_evaluationInterval
    {Z : ∀ ⦃Y₀ Y₁ : ClosedManifold 0⦄, BordismB Y₀ Y₁ →
      (Lp ℂ 2 (gaugeMeasure G Y₀.toRestriction) →ₗ[ℂ] Lp ℂ 2 (gaugeMeasure G Y₁.toRestriction))}
    (h : IsPushPullFamily (trivialBundles G) (gaugeMeasure G) Z)
    (hone : MemLp (1 : FieldClass (trivialBundles G)
      (_root_.BordismB.positivePoint.sum _root_.BordismB.negativePoint).forget.toRestriction → ℂ)
        2 (gaugeMeasure G _))
    (b : FieldClass (trivialBundles G)
      (_root_.BordismB.ClosedOrientedManifold.empty 0).forget.toRestriction) :
    (Z _root_.BordismB.evaluationInterval.forget (hone.toLp 1) :
      FieldClass (trivialBundles G)
        (_root_.BordismB.ClosedOrientedManifold.empty 0).forget.toRestriction → ℂ) b =
      (Nat.card G : ℂ)⁻¹ := by
  have hE : IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty 0).forget.carrier :=
    inferInstanceAs (IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty 0).carrier)
  have hpt : ConnectedSpace _root_.BordismB.positivePoint.carrier :=
    inferInstanceAs (ConnectedSpace (EuclideanSpace ℝ (Fin 0)))
  have hconn : ConnectedSpace _root_.BordismB.evaluationInterval.forget.carrier :=
    _root_.BordismB.connectedSpace_cylinder _root_.BordismB.positivePoint
  have h₁ : Nat.card C((_root_.BordismB.ClosedOrientedManifold.empty 0).forget.carrier, G) = 1 :=
    Nat.card_eq_one_iff_unique.2
      ⟨⟨fun f g => ContinuousMap.ext fun y => isEmptyElim y⟩, ⟨1⟩⟩
  rw [h.apply_one_trivialBundles G _root_.BordismB.evaluationInterval.forget hone b, h₁,
    ContinuousMap.natCard_of_connectedSpace, Nat.cast_one, one_div]

/-- **Where the fields are not local the gluing law fails.**  Cut the circle into two
intervals.  For a finite group `G` with more than one element the trivial bundles are not local
at this gluing, and the operator of the circle is not the composite of the operators of the two
intervals: the composite is the identity of the line, while the circle has at least two gauge
transformations, so its operator divides by their number. -/
theorem IsPushPullFamily.map_glue_circle_trivialBundles_ne [Nontrivial G]
    {Z : ∀ ⦃Y₀ Y₁ : ClosedManifold 0⦄, BordismB Y₀ Y₁ →
      (Lp ℂ 2 (gaugeMeasure G Y₀.toRestriction) →ₗ[ℂ] Lp ℂ 2 (gaugeMeasure G Y₁.toRestriction))}
    (h : IsPushPullFamily (trivialBundles G) (gaugeMeasure G) Z) :
    Z (glue (_root_.BordismB.cylinder _root_.BordismB.positivePoint).bendIn.forget
        _root_.BordismB.evaluationInterval.forget) ≠
      Z _root_.BordismB.evaluationInterval.forget ∘ₗ
        Z (_root_.BordismB.cylinder _root_.BordismB.positivePoint).bendIn.forget := by
  classical
  intro heq
  let E : ClosedManifold 0 := (_root_.BordismB.ClosedOrientedManifold.empty 0).forget
  let P : ClosedManifold 0 :=
    (_root_.BordismB.positivePoint.sum _root_.BordismB.negativePoint).forget
  let C : BordismB E P := (_root_.BordismB.cylinder _root_.BordismB.positivePoint).bendIn.forget
  let V : BordismB P E := _root_.BordismB.evaluationInterval.forget
  have hE : IsEmpty E.carrier :=
    inferInstanceAs (IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty 0).carrier)
  have hpt : ConnectedSpace _root_.BordismB.positivePoint.carrier :=
    inferInstanceAs (ConnectedSpace (EuclideanSpace ℝ (Fin 0)))
  have hconnV : ConnectedSpace V.carrier :=
    _root_.BordismB.connectedSpace_cylinder _root_.BordismB.positivePoint
  have hconnC : ConnectedSpace C.carrier :=
    _root_.BordismB.connectedSpace_cylinder _root_.BordismB.positivePoint
  have cE : Nat.card C(E.carrier, G) = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨⟨fun f g => ContinuousMap.ext fun y => isEmptyElim y⟩, ⟨1⟩⟩
  have cV : Nat.card C(V.carrier, G) = Nat.card G := ContinuousMap.natCard_of_connectedSpace _ _
  have cC : Nat.card C(C.carrier, G) = Nat.card G := ContinuousMap.natCard_of_connectedSpace _ _
  have cP : Nat.card G * Nat.card G ≤ Nat.card C(P.carrier, G) := by
    have : Finite C(P.carrier, G) := finite_sigmaModel G P.toRestriction
    rw [← Nat.card_prod]
    refine Nat.card_le_card_of_injective (fun p : G × G =>
      (⟨Sum.elim (fun _ => p.1) (fun _ => p.2),
        Continuous.sumElim continuous_const continuous_const⟩ : C(P.carrier, G)))
      fun p q hpq => ?_
    have h₁ := DFunLike.congr_fun hpq (Sum.inl (0 : EuclideanSpace ℝ (Fin 0)))
    have h₂ := DFunLike.congr_fun hpq (Sum.inr (0 : EuclideanSpace ℝ (Fin 0)))
    exact Prod.ext h₁ h₂
  have cS : 2 ≤ Nat.card C((glue C V).carrier, G) := by
    have : Finite C((glue C V).carrier, G) := finite_sigmaModel G (glue C V).toRestriction
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    let x₀ : (glue C V).carrier :=
      glueInl _ _ (C.outEnd (Sum.inl (0 : EuclideanSpace ℝ (Fin 0))))
    have : Nontrivial C((glue C V).carrier, G) :=
      ⟨⟨ContinuousMap.const _ g, 1, fun hc => hg (DFunLike.congr_fun hc x₀)⟩⟩
    exact Finite.one_lt_card_iff_nontrivial.2 inferInstance
  have hone : MemLp (1 : FieldClass (trivialBundles G) E.toRestriction → ℂ) 2
      (gaugeMeasure G E.toRestriction) := MemLp.of_discrete
  let b : FieldClass (trivialBundles G) E.toRestriction := default
  have vL := h.apply_one_trivialBundles G (glue C V) hone b
  set ψ := Z C (hone.toLp 1) with hψ
  have vC : ∀ p, (ψ : FieldClass (trivialBundles G) P.toRestriction → ℂ) p =
      (Nat.card C(P.carrier, G) : ℂ) / (Nat.card C(C.carrier, G) : ℂ) := fun p =>
    h.apply_one_trivialBundles G C hone p
  have vV := h.apply_finite (trivialBundles G) (gaugeMeasure G)
    (gaugeMeasure_singleton_ne_zero G) V ψ (Lp.memLp ψ) b
  rw [Lp.toLp_coeFn] at vV
  rw [heq, LinearMap.comp_apply, ← hψ, vV] at vL
  let _ : Fintype (FieldClass (trivialBundles G) V.toRestriction) := Fintype.ofFinite _
  simp only [weightedFibreSum, LinearMap.coe_mk, AddHom.coe_mk, vC,
    eq_iff_true_of_subsingleton, if_true] at vL
  rw [Finset.sum_eq_single (default : FieldClass (trivialBundles G) V.toRestriction)
    (fun Φ _ hΦ => absurd (Subsingleton.elim _ _) hΦ) (fun h => absurd (Finset.mem_univ _) h)]
    at vL
  simp only [Measure.real, gaugeMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    at vL
  have cE' : Nat.card C(E.toDomain.carrier, G) = 1 := cE
  have cV' : Nat.card C(V.toDomain.carrier, G) = Nat.card G := cV
  rw [cE', cV', cC] at vL
  have hG : 0 < Nat.card G := Nat.card_pos
  have hG' : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hG.ne'
  have hS' : (Nat.card C((glue C V).carrier, G) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (by omega)
  push_cast at vL
  field_simp at vL
  norm_cast at vL
  nlinarith [Nat.mul_le_mul cP cS]

end GaugeWeights

/-! ### Push-pull quantum field theories -/

section Theory

open scoped ENNReal NNReal

section

variable {F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u}}
  [∀ A : Restriction m, MeasurableSpace (FieldClass F A)]
  {μ : ∀ A : Restriction m, Measure (FieldClass F A)}
  {Z Z' : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, (Y₀ ⟶ Y₁) →
    (Lp ℂ 2 (μ Y₀.toRestriction) →ₗ[ℂ] Lp ℂ 2 (μ Y₁.toRestriction))}

/-- The maps of a push-pull theory are determined by the measures. -/
theorem IsPushPull.unique (h : IsPushPull F μ Z) (h' : IsPushPull F μ Z') : Z = Z' := by
  funext Y₀ Y₁ f
  obtain ⟨X, rfl⟩ := Hom.exists_rep f
  exact congrFun (congrFun (congrFun (h.isPushPullFamily.unique h'.isPushPullFamily) Y₀) Y₁) X

/-- A push-pull theory is a functor from the bordism category to complex vector spaces: a closed
manifold goes to the square-integrable functions of its fields. -/
def IsPushPull.functor (h : IsPushPull F μ Z) : ClosedManifold m ⥤ ModuleCat ℂ where
  obj Y := ModuleCat.of ℂ (Lp ℂ 2 (μ Y.toRestriction))
  map f := ModuleCat.ofHom (Z f)
  map_id Y := congrArg ModuleCat.ofHom (h.map_id Y)
  map_comp f g := congrArg ModuleCat.ofHom (h.map_comp f g)

/-- The linear map of a cylinder is the identity. -/
theorem IsPushPull.map_cylinder (h : IsPushPull F μ Z) (Y : ClosedManifold m) :
    Z (Hom.mk (cylinder Y) : Y ⟶ Y) = LinearMap.id :=
  h.map_id Y

/-- The class of a glued bordism is the composite of the classes of its two pieces. -/
theorem mk_comp_mk {Y₀ Y₁ Y₂ : ClosedManifold m} (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂) :
    ((Hom.mk X : Y₀ ⟶ Y₁) ≫ (Hom.mk X' : Y₁ ⟶ Y₂) : Y₀ ⟶ Y₂) = Hom.mk (glue X X') :=
  Hom.comp_eq_of_isComp ⟨X, X', _, _, _, rfl, rfl, rfl, isGluing_glue X X'⟩

/-- The linear map of a glued bordism is the composite of the linear maps of its two pieces. -/
theorem IsPushPull.map_glue (h : IsPushPull F μ Z) {Y₀ Y₁ Y₂ : ClosedManifold m}
    (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂) :
    Z (Hom.mk (glue X X') : Y₀ ⟶ Y₂) = Z (Hom.mk X' : Y₁ ⟶ Y₂) ∘ₗ Z (Hom.mk X : Y₀ ⟶ Y₁) := by
  rw [← h.map_comp, mk_comp_mk]

end

omit [∀ A : Restriction m, Finite (FieldClass F A)] in
/-- Restricting a class of fields along the identity changes nothing. -/
theorem FieldClass.restrict_id (A : Restriction m) (Φ : FieldClass F A) :
    FieldClass.restrict F (𝟙 A) Φ = Φ := by
  induction Φ using Quotient.inductionOn with
  | _ x => exact congrArg (Quotient.mk _) (by simp [restrictFields])

/-- Diffeomorphic bordisms have the same sums over their fields: a diffeomorphism which respects the
two ends carries the fields of one bordism to those of the other. -/
theorem fibreSum_eq_of_equiv {Y₀ Y₁ : ClosedManifold m} {X X' : BordismB Y₀ Y₁} (h : X.Equiv X') :
    fibreSum F X = fibreSum F X' := by
  classical
  obtain ⟨ψ, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩⟩ := h
  let i := isoOfDiffeomorph ψ
  have hi : X.inEndHom ≫ i.hom = X'.inEndHom :=
    WideSubcategory.hom_ext _
      (funext fun y => hin _ (by simpa [Manifold.halfLineMk_val_zero] using hε))
  have ho : X.outEndHom ≫ i.hom = X'.outEndHom :=
    WideSubcategory.hom_ext _
      (funext fun y => hout _ (by simpa [Manifold.halfLineMk_val_zero] using hε'))
  let _ : Fintype (FieldClass F X.toRestriction) := Fintype.ofFinite _
  let _ : Fintype (FieldClass F X'.toRestriction) := Fintype.ofFinite _
  let e : FieldClass F X'.toRestriction ≃ FieldClass F X.toRestriction :=
    { toFun := FieldClass.restrict F i.hom
      invFun := FieldClass.restrict F i.inv
      left_inv := fun Φ => by
        rw [← FieldClass.restrict_comp, i.inv_hom_id, FieldClass.restrict_id]
      right_inv := fun Φ => by
        rw [← FieldClass.restrict_comp, i.hom_inv_id, FieldClass.restrict_id] }
  refine LinearMap.ext fun f => funext fun b => ?_
  refine (Fintype.sum_equiv e _ _ fun Φ => ?_).symm
  rw [← hi, ← ho, FieldClass.restrict_comp, FieldClass.restrict_comp]
  rfl

/-- When every manifold has finitely many classes of fields, which are counted, the operator of a
class of bordisms: summation over the fields on a bordism of the class. -/
def pushPullCountClass ⦃Y₀ Y₁ : ClosedManifold m⦄ (f : Y₀ ⟶ Y₁) :
    Lp ℂ 2 (Measure.count : Measure (FieldClass F Y₀.toRestriction)) →ₗ[ℂ]
      Lp ℂ 2 (Measure.count : Measure (FieldClass F Y₁.toRestriction)) :=
  Quotient.lift (fun X : BordismB Y₀ Y₁ => pushPullCount F X)
    (fun _ _ h => by unfold pushPullCount; rw [fibreSum_eq_of_equiv F h]) f

/-- **The sigma model with a finite target is a push-pull quantum field theory**, and the only
one of its measures. -/
theorem existsUnique_isPushPull_sigmaModel (T : Type) [TopologicalSpace T] [DiscreteTopology T]
    [Finite T] :
    ∃! Z : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, (Y₀ ⟶ Y₁) →
      (Lp ℂ 2 (Measure.count : Measure (FieldClass (sigmaModel T ⋙ typeToCat) Y₀.toRestriction))
        →ₗ[ℂ] Lp ℂ 2
          (Measure.count : Measure (FieldClass (sigmaModel T ⋙ typeToCat) Y₁.toRestriction))),
      IsPushPull (sigmaModel T ⋙ typeToCat) (fun _ => Measure.count) Z := by
  have h := isPushPullFamily_pushPullCount (m := m) (sigmaModel T ⋙ typeToCat)
  refine ⟨pushPullCountClass _,
    ⟨fun A => ?_, fun _ _ _ X X' => isFibreProductOfFields_sigmaModel T X X', h,
      fun Y => h.map_cylinder_sigmaModel T Y, fun Y₀ Y₁ Y₂ f g => ?_⟩, fun Z' h' => ?_⟩
  · change IsGroupoid (Discrete _)
    infer_instance
  · obtain ⟨X, rfl⟩ := Hom.exists_rep f
    obtain ⟨X', rfl⟩ := Hom.exists_rep g
    rw [mk_comp_mk]
    exact h.map_glue_sigmaModel T X X'
  · funext Y₀ Y₁ f
    obtain ⟨X, rfl⟩ := Hom.exists_rep f
    exact congrFun (congrFun (congrFun (h'.isPushPullFamily.unique h) Y₀) Y₁) X

/-- The zero maps are not the theory of the sigma model. -/
theorem not_isPushPull_zero_sigmaModel (T : Type) [TopologicalSpace T] [DiscreteTopology T]
    [Finite T] [Nonempty T] :
    ¬ IsPushPull (sigmaModel (m := 0) T ⋙ typeToCat) (fun _ => Measure.count)
      fun _ _ _ => 0 :=
  fun h => not_isPushPullFamily_zero_sigmaModel T h.isPushPullFamily

/-- **Symmetries have to be invertible.**  Two fields with an arrow from the first to the second
but none back are no stack: whatever their measures, they have no push-pull theory. -/
theorem not_isPushPull_arrow
    {μ : ∀ A : Restriction 0,
      Measure (FieldClass ((Functor.const (Restriction 0)ᵒᵖ).obj (Cat.of (Fin 2))) A)}
    {Z : ∀ ⦃Y₀ Y₁ : ClosedManifold 0⦄, (Y₀ ⟶ Y₁) →
      (Lp ℂ 2 (μ Y₀.toRestriction) →ₗ[ℂ] Lp ℂ 2 (μ Y₁.toRestriction))} :
    ¬ IsPushPull ((Functor.const (Restriction 0)ᵒᵖ).obj (Cat.of (Fin 2))) μ Z := by
  intro h
  have hg : IsGroupoid (Fin 2) := h.isGroupoid (ClosedManifold.empty 0).toRestriction
  exact absurd (leOfHom (inv (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))) (by decide)

/-- **Fields have to be local.**  The trivial bundles with a finite structure group of more than
one element are not local at the circle cut into two intervals, so no measures on them, not even
zero, have a push-pull theory. -/
theorem not_isPushPull_trivialBundles (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] [Nontrivial G]
    {μ : ∀ A : Restriction 0, Measure (FieldClass (trivialBundles G) A)}
    {Z : ∀ ⦃Y₀ Y₁ : ClosedManifold 0⦄, (Y₀ ⟶ Y₁) →
      (Lp ℂ 2 (μ Y₀.toRestriction) →ₗ[ℂ] Lp ℂ 2 (μ Y₁.toRestriction))} :
    ¬ IsPushPull (trivialBundles G) μ Z :=
  fun h => not_isFibreProductOfFields_trivialBundles_circle G (h.isFibreProductOfFields _ _)

/-- A global parameter, which is nothing on the empty manifold, is not local: no measures on it
have a push-pull theory. -/
theorem not_isPushPull_globalParameter
    {μ : ∀ A : Restriction 0, Measure (FieldClass (globalParameter ⋙ typeToCat) A)}
    {Z : ∀ ⦃Y₀ Y₁ : ClosedManifold 0⦄, (Y₀ ⟶ Y₁) →
      (Lp ℂ 2 (μ Y₀.toRestriction) →ₗ[ℂ] Lp ℂ 2 (μ Y₁.toRestriction))} :
    ¬ IsPushPull (globalParameter ⋙ typeToCat) μ Z :=
  fun h => not_isFibreProductOfFields_globalParameter_intervals (h.isFibreProductOfFields _ _)

/-- The measure of the one field of a parameter with one value: `1` on a closed manifold, and the
weight `w f` on the bordisms of the class `f`. -/
def weightMeasure (w : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, (Y₀ ⟶ Y₁) → ℝ≥0) (A : Restriction m) :
    Measure (FieldClass ((Functor.const (Restriction m)ᵒᵖ).obj (Cat.of (Discrete PUnit.{1}))) A) :=
  match A.obj with
  | .inl _ => Measure.count
  | .inr X => (w (Hom.mk X.2.2) : ℝ≥0∞) • Measure.count

/-- The classes of the one field of a parameter with one value. -/
abbrev OneField : Type :=
  Quotient (isIsomorphicSetoid (Discrete PUnit.{1}))

local instance : MeasurableSpace OneField :=
  ⊤

/-- The multiplication by the weight of a class of bordisms. -/
def weightMap (w : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, (Y₀ ⟶ Y₁) → ℝ≥0) ⦃Y₀ Y₁ : ClosedManifold m⦄
    (f : Y₀ ⟶ Y₁) :
    Lp ℂ 2 (weightMeasure w Y₀.toRestriction) →ₗ[ℂ] Lp ℂ 2 (weightMeasure w Y₁.toRestriction) :=
  ((w f : ℂ) • LinearMap.id :
    Lp ℂ 2 (Measure.count : Measure OneField) →ₗ[ℂ] Lp ℂ 2 (Measure.count : Measure OneField))

/-- For one field with weights the push-pull of a bordism is the multiplication by its weight. -/
theorem isPushPullFamily_weightMap (w : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, (Y₀ ⟶ Y₁) → ℝ≥0) :
    IsPushPullFamily ((Functor.const (Restriction m)ᵒᵖ).obj (Cat.of (Discrete PUnit.{1})))
      (weightMeasure w) fun _ _ X => weightMap w (Hom.mk X) := by
  intro Y₀ Y₁ X f g hf hg
  have key : ∀ (f' g' : OneField → ℂ) (hf' : MemLp f' 2 Measure.count)
      (hg' : MemLp g' 2 Measure.count) (c : ℝ≥0),
      Integrable (fun Φ => conj (g' Φ) * f' Φ) ((c : ℝ≥0∞) • Measure.count) ∧
        ⟪hg'.toLp g', (c : ℂ) • hf'.toLp f'⟫_ℂ =
          ∫ Φ, conj (g' Φ) * f' Φ ∂((c : ℝ≥0∞) • Measure.count) := by
    intro f' g' hf' hg' c
    have h : ⟪hg'.toLp g', hf'.toLp f'⟫_ℂ = ∫ Φ, conj (g' Φ) * f' Φ ∂Measure.count := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf'.coeFn_toLp, hg'.coeFn_toLp] with x hx hy
      simp [hx, hy, mul_comm]
    refine ⟨(hg'.star.integrable_mul hf').smul_measure ENNReal.coe_ne_top, ?_⟩
    rw [inner_smul_right, h, integral_smul_measure]
    simp
  have hres : ∀ {A B : Restriction m} (k : A ⟶ B)
      (Φ : FieldClass ((Functor.const (Restriction m)ᵒᵖ).obj (Cat.of (Discrete PUnit.{1}))) B),
      FieldClass.restrict ((Functor.const (Restriction m)ᵒᵖ).obj (Cat.of (Discrete PUnit.{1}))) k
        Φ = Φ := fun k Φ => by
    induction Φ using Quotient.inductionOn with
    | _ x => rfl
  simp only [hres]
  exact key f g hf hg (w (Hom.mk X))

/-- **One field with weights.**  Take one field on every manifold, of measure `1` on the closed
manifolds and of a weight on every bordism, which depends on the class of the bordism.  There is a
push-pull theory if and only if the cylinders have weight `1` and the weights multiply at every
gluing. -/
theorem exists_isPushPull_weightMeasure_iff
    (w : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, (Y₀ ⟶ Y₁) → ℝ≥0) :
    (∃ Z : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, (Y₀ ⟶ Y₁) →
        (Lp ℂ 2 (weightMeasure w Y₀.toRestriction) →ₗ[ℂ]
          Lp ℂ 2 (weightMeasure w Y₁.toRestriction)),
      IsPushPull ((Functor.const (Restriction m)ᵒᵖ).obj (Cat.of (Discrete PUnit.{1})))
        (weightMeasure w) Z) ↔
    (∀ Y : ClosedManifold m, w (𝟙 Y) = 1) ∧
      ∀ ⦃Y₀ Y₁ Y₂ : ClosedManifold m⦄ (f : Y₀ ⟶ Y₁) (g : Y₁ ⟶ Y₂), w (f ≫ g) = w f * w g := by
  have hfin : Finite OneField := Quotient.finite _
  have hone : MemLp (fun _ : OneField => (1 : ℂ)) 2 Measure.count := MemLp.of_discrete
  let u : Lp ℂ 2 (Measure.count : Measure OneField) := hone.toLp _
  have hu : u ≠ 0 := fun h0 => by
    have h1 : (u : OneField → ℂ) (Quotient.mk _ ⟨PUnit.unit⟩) = 1 :=
      Measure.ae_count_iff.1 (MemLp.coeFn_toLp hone) _
    rw [h0] at h1
    exact zero_ne_one ((Measure.ae_count_iff.1 (Lp.coeFn_zero ℂ 2 _) _).symm.trans h1)
  constructor
  · rintro ⟨Z, h⟩
    have hZ : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄ (f : Y₀ ⟶ Y₁), Z f = weightMap w f := fun Y₀ Y₁ f => by
      obtain ⟨X, rfl⟩ := Hom.exists_rep f
      exact congrFun (congrFun (congrFun
        (h.isPushPullFamily.unique (isPushPullFamily_weightMap w)) Y₀) Y₁) X
    refine ⟨fun Y => ?_, fun Y₀ Y₁ Y₂ f g => ?_⟩
    · have e := LinearMap.congr_fun ((hZ (𝟙 Y)).symm.trans (h.map_id Y)) u
      have e' : (w (𝟙 Y) : ℂ) • u = (1 : ℂ) • u := e.trans (one_smul ℂ u).symm
      exact_mod_cast smul_left_injective ℂ hu e'
    · have e := LinearMap.congr_fun ((hZ (f ≫ g)).symm.trans
        ((h.map_comp f g).trans (by rw [hZ f, hZ g]))) u
      have s : (weightMap w g ∘ₗ weightMap w f) u = (w g : ℂ) • (w f : ℂ) • u := rfl
      have e' : (w (f ≫ g) : ℂ) • u = ((w g : ℂ) * (w f : ℂ)) • u :=
        e.trans (s.trans (smul_smul _ _ u))
      have e'' := smul_left_injective ℂ hu e'
      rw [mul_comm]
      exact_mod_cast e''
  · rintro ⟨h₁, h₂⟩
    refine ⟨weightMap w, fun A => ?_, fun _ _ _ X X' => isFibreProductOfFields_const _ X X',
      isPushPullFamily_weightMap w, fun Y => ?_, fun Y₀ Y₁ Y₂ f g => ?_⟩
    · change IsGroupoid (Discrete PUnit.{1})
      infer_instance
    · refine LinearMap.ext fun (v : Lp ℂ 2 (Measure.count : Measure OneField)) => ?_
      change (w (𝟙 Y) : ℂ) • v = v
      rw [h₁, NNReal.coe_one, Complex.ofReal_one, one_smul]
    · refine LinearMap.ext fun (v : Lp ℂ 2 (Measure.count : Measure OneField)) => ?_
      change (w (f ≫ g) : ℂ) • v = (w g : ℂ) • (w f : ℂ) • v
      rw [h₂, smul_smul, NNReal.coe_mul, Complex.ofReal_mul, mul_comm]

/-- **Cylinders have to act by the identity.**  One field of measure `1` on the closed manifolds and
of measure zero on the bordisms has linear maps, all zero, and they compose at every gluing; but the
state spaces are not zero, so the map of a cylinder is not the identity and there is no push-pull
theory. -/
theorem not_exists_isPushPull_weightMeasure_zero :
    ¬ ∃ Z : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, (Y₀ ⟶ Y₁) →
        (Lp ℂ 2 (weightMeasure (fun _ _ _ => 0) Y₀.toRestriction) →ₗ[ℂ]
          Lp ℂ 2 (weightMeasure (fun _ _ _ => 0) Y₁.toRestriction)),
      IsPushPull ((Functor.const (Restriction m)ᵒᵖ).obj (Cat.of (Discrete PUnit.{1})))
        (weightMeasure fun _ _ _ => 0) Z := by
  rw [exists_isPushPull_weightMeasure_iff]
  exact fun h => zero_ne_one (h.1 (ClosedManifold.empty m))

open Classical in
/-- The weight `1` on the invertible classes of bordisms, among them those of the cylinders, and `2`
on the others. -/
def unevenWeight ⦃Y₀ Y₁ : ClosedManifold m⦄ (f : Y₀ ⟶ Y₁) : ℝ≥0 :=
  if IsIso f then 1 else 2

/-- The class of a bordism with points whose incoming end has none is not invertible. -/
theorem not_isIso_mk {Y₀ Y₁ : ClosedManifold m} [IsEmpty Y₀.carrier] (X : BordismB Y₀ Y₁)
    [Nonempty X.carrier] : ¬ IsIso (C := ClosedManifold m) (X := Y₀) (Y := Y₁) (Hom.mk X) := by
  intro h
  obtain ⟨g, hg, -⟩ := h.out
  obtain ⟨X', rfl⟩ := Hom.exists_rep g
  rw [mk_comp_mk] at hg
  obtain ⟨ψ, -⟩ : (glue X X').Equiv (cylinder Y₀) := Quotient.exact hg
  exact isEmptyElim (cylinderDiffeomorph Y₀ (ψ (glueInl X X' (Classical.arbitrary X.carrier)))).2

/-- **Measures have to be compatible with gluing.**  One field of weight `1` on the closed
manifolds and on the invertible bordisms and of weight `2` on the other bordisms has linear maps,
which are the identity for the cylinders, but they do not compose: the circle has weight `2`, and so
have two circles.  There is no push-pull theory. -/
theorem not_exists_isPushPull_unevenWeight :
    ¬ ∃ Z : ∀ ⦃Y₀ Y₁ : ClosedManifold 0⦄, (Y₀ ⟶ Y₁) →
        (Lp ℂ 2 (weightMeasure unevenWeight Y₀.toRestriction) →ₗ[ℂ]
          Lp ℂ 2 (weightMeasure unevenWeight Y₁.toRestriction)),
      IsPushPull ((Functor.const (Restriction 0)ᵒᵖ).obj (Cat.of (Discrete PUnit.{1})))
        (weightMeasure unevenWeight) Z := by
  rw [exists_isPushPull_weightMeasure_iff]
  rintro ⟨-, h⟩
  let E : ClosedManifold 0 := (_root_.BordismB.ClosedOrientedManifold.empty 0).forget
  have hE : IsEmpty E.carrier :=
    inferInstanceAs (IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty 0).carrier)
  let X : BordismB E E :=
    glue (_root_.BordismB.cylinder _root_.BordismB.positivePoint).bendIn.forget
      _root_.BordismB.evaluationInterval.forget
  have x₀ : X.carrier := glueInl _ _
    ((_root_.BordismB.cylinder _root_.BordismB.positivePoint).bendIn.forget.outEnd
      (Sum.inl (0 : EuclideanSpace ℝ (Fin 0))))
  have hX : Nonempty X.carrier := ⟨x₀⟩
  have hXX : Nonempty (glue X X).carrier := ⟨glueInl X X x₀⟩
  have key := h (Hom.mk X : E ⟶ E) (Hom.mk X : E ⟶ E)
  rw [mk_comp_mk, unevenWeight, unevenWeight, if_neg (not_isIso_mk X),
    if_neg (not_isIso_mk (glue X X))] at key
  norm_num at key

end Theory

end count

end BordismB

end Unoriented

end
