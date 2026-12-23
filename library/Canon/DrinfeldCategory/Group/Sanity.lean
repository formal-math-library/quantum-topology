import Canon.DrinfeldCategory.Group
import Canon.Associator.Drinfeld.Sanity
import Canon.DrinfeldCategory.Associator.Sanity
import Canon.Lemmas.DrinfeldCategory.AssociatorEval
import Canon.Lemmas.DrinfeldCategory.AssociatorValues
import Canon.Lemmas.DrinfeldCategory.Braided
import Canon.Lemmas.DrinfeldCategory.Standard
import Canon.Lemmas.LinearAlgebraicGroup.Connected
import Canon.Lemmas.LinearAlgebraicGroup.Differential
import Canon.Lemmas.LinearAlgebraicGroup.ExpDensity
import Canon.Lemmas.LinearAlgebraicGroup.GroupClosure
import Canon.Lemmas.LinearAlgebraicGroup.OneParameter
import Canon.LinearAlgebraicGroup.Basic.Sanity
import Canon.Lie.KZAssociator.Sanity
import Canon.Lie.Casimir.Sanity
import Canon.LinearAlgebraicGroup.Representation.Sanity
import Canon.LinearAlgebraicGroup.LieAlgebra.Sanity
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Tests for the formal representation category and the Drinfeld category of a group

* Setting: every Lie algebra with an associator has the Drinfeld category of all topologically
  free modules and of every property closed under tensor products, each of these a braided
  monoidal full subcategory of the first by its inclusion, which is an equivalence for all; the category of a group is
  the restriction; connected reductive groups have one; for the disconnected group `{1, -1}` two
  different characters have the same differential.
* Objects: the formal representations of `G` are the modules `V⟦ħ⟧` of the rational
  representations of `G` of finite dimension; the standard representation, the determinant and
  its inverse are examples, a module of infinite rank, a module whose action depends on `ħ` and a
  module of `GL 1 ℂ` of weight `1 / 2` are not.
* Morphisms of the full subcategory: the series of maps commuting with the Lie algebra; for
  every closed connected group these are the series of maps of representations of the group,
  and the representation behind an object is unique.  Setting `ħ = 0` gives the maps of
  representations back.  The unit is a formal representation of every subgroup.
* The category `Rep_ħ G`, set up from the representations of the group and the series of their
  maps without the Lie algebra, is equivalent to the formal representations for every closed
  connected group, linearly over `ℂ⟦ħ⟧`.
* The linear structure over `ℂ⟦ħ⟧`: the Cauchy product of a series of scalars with a morphism,
  restricted from the category of all topologically free modules; a multiple of an identity is
  invertible exactly when the constant term of the series is not zero, so `ħ` is not invertible.
* The Drinfeld category: it exists for every Drinfeld associator `Φ` of a symmetric invariant
  tensor, in particular for the values of Drinfeld associators in two free variables, for `Φ_KZ`
  and, on a torus, for `Φ = 1`.  A series that is not a Drinfeld associator has none: not `0`,
  and not `1` for `GL 2 ℂ` with twice the Casimir tensor of the trace form; neither has a tensor
  that is not symmetric or not invariant.  The structure is unique; the associativity constraint
  is the action of `Φ`, which is `1 + ħ² / 24 [t₁₂, t₂₃]` modulo `ħ³`, and the braiding is the
  flip after `exp (ħ t / 2)`, with their values on the standard representation of `GL n ℂ`.
-/

namespace TopologicallyFreeLieModule.DrinfeldCategorySanity

open CategoryTheory MonoidalCategory
open scoped Matrix.Norms.L2Operator TensorProduct

universe u

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type u} [LieRing g] [LieAlgebra k g]
  {P : ObjectProperty (TopologicallyFreeLieModule k g)} {t : g ⊗[k] g}
  {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}

/-- Every property that the unit has and tensor products keep cuts out a Drinfeld category, for
every Drinfeld associator of every Lie algebra. -/
theorem exists_isDrinfeldCategory (hu : P (unit k g))
    (ht : ∀ {X Y}, P X → P Y → P (TopologicallyFreeLieModule.tensorObj X Y))
    (h : LieAlgebra.IsDrinfeldAssociator k g t Φ) :
    ∃ (mD : MonoidalCategory P.FullSubcategory)
      (bD : @BraidedCategory P.FullSubcategory _ mD),
      @IsDrinfeldCategory _ _ _ _ _ P _ t Φ mD bD := by
  obtain ⟨M, B, hM, hB⟩ := h.braided
  replace hM := hM.struct
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := M
  cases hM
  let mD : MonoidalCategory P.FullSubcategory :=
    { toMonoidalCategoryStruct := IsDrinfeldCategory.monoidalStruct hu ht Φ
      tensorHom_def := fun f g => ObjectProperty.hom_ext _ (h1 f.hom g.hom)
      id_tensorHom_id := fun X₁ X₂ => ObjectProperty.hom_ext _ (h2 X₁.obj X₂.obj)
      tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ =>
        ObjectProperty.hom_ext _ (h3 f₁.hom f₂.hom g₁.hom g₂.hom)
      whiskerLeft_id := fun X Y => ObjectProperty.hom_ext _ (h4 X.obj Y.obj)
      id_whiskerRight := fun X Y => ObjectProperty.hom_ext _ (h5 X.obj Y.obj)
      associator_naturality := fun f₁ f₂ f₃ =>
        ObjectProperty.hom_ext _ (h6 f₁.hom f₂.hom f₃.hom)
      leftUnitor_naturality := fun f => ObjectProperty.hom_ext _ (h7 f.hom)
      rightUnitor_naturality := fun f => ObjectProperty.hom_ext _ (h8 f.hom)
      pentagon := fun W X Y Z => ObjectProperty.hom_ext _ (h9 W.obj X.obj Y.obj Z.obj)
      triangle := fun X Y => ObjectProperty.hom_ext _ (h10 X.obj Y.obj) }
  let bD : @BraidedCategory P.FullSubcategory _ mD :=
    { braiding := fun V W => P.isoMk (B.braiding V.obj W.obj)
      braiding_naturality_right := fun X _ _ f =>
        ObjectProperty.hom_ext _ (B.braiding_naturality_right X.obj f.hom)
      braiding_naturality_left := fun f Z =>
        ObjectProperty.hom_ext _ (B.braiding_naturality_left f.hom Z.obj)
      hexagon_forward := fun X Y Z =>
        ObjectProperty.hom_ext _ (B.hexagon_forward X.obj Y.obj Z.obj)
      hexagon_reverse := fun X Y Z =>
        ObjectProperty.hom_ext _ (B.hexagon_reverse X.obj Y.obj Z.obj) }
  exact ⟨mD, bD, h, hu, ht, rfl, fun V W =>
    heq_of_eq (ObjectProperty.hom_ext _ (eq_of_heq (hB V.obj W.obj)))⟩

/-- All topologically free modules of a Lie algebra form the Drinfeld category of `(g, t, Φ)`
exactly when `Φ` is a Drinfeld associator of `(g, t)`. -/
theorem exists_top_iff : (∃ (mD : MonoidalCategory
      (⊤ : ObjectProperty (TopologicallyFreeLieModule k g)).FullSubcategory)
      (bD : @BraidedCategory
        (⊤ : ObjectProperty (TopologicallyFreeLieModule k g)).FullSubcategory _ mD),
      @IsDrinfeldCategory _ _ _ _ _ ⊤ _ t Φ mD bD) ↔
    LieAlgebra.IsDrinfeldAssociator k g t Φ :=
  ⟨fun ⟨_, _, h⟩ => h.1, exists_isDrinfeldCategory trivial fun _ _ => trivial⟩

/-- Two structures of the Drinfeld category on one property are equal. -/
theorem unique {mD mD' : MonoidalCategory P.FullSubcategory}
    {bD : @BraidedCategory P.FullSubcategory _ mD}
    {bD' : @BraidedCategory P.FullSubcategory _ mD'}
    (h : @IsDrinfeldCategory _ _ _ _ _ P _ t Φ mD bD)
    (h' : @IsDrinfeldCategory _ _ _ _ _ P _ t Φ mD' bD') :
    mD = mD' ∧ HEq bD bD' := by
  obtain ⟨_, _, _, hM, hB⟩ := h
  obtain ⟨_, _, _, hM', hB'⟩ := h'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := mD
  obtain ⟨h1', h2', h3', h4', h5', h6', h7', h8', h9', h10'⟩ := mD'
  cases hM
  cases hM'
  refine ⟨rfl, heq_of_eq ?_⟩
  obtain ⟨b, b1, b2, b3, b4⟩ := bD
  obtain ⟨b', b1', b2', b3', b4'⟩ := bD'
  have hb : b = b' := by
    funext V W
    exact Iso.ext (eq_of_heq ((hB V W).trans (hB' V W).symm))
  cases hb
  rfl

/-- A property that the unit does not have cuts out no Drinfeld category. -/
theorem not_isDrinfeldCategory_of_not_unit (hP : ¬ P (unit k g))
    [MonoidalCategory P.FullSubcategory] [BraidedCategory P.FullSubcategory] :
    ¬ IsDrinfeldCategory P t Φ :=
  fun h => hP h.2.1

/-- **The one category `C`.**  A Drinfeld category on any property is a full braided monoidal
subcategory of the braided monoidal category of all topologically free modules that `Φ` and
`exp (ħ t / 2)` give: the inclusion is a braided monoidal functor, and for the property that every
module has it is an equivalence. -/
theorem inclusion_braided [mD : MonoidalCategory P.FullSubcategory]
    [bD : BraidedCategory P.FullSubcategory] (h : IsDrinfeldCategory P t Φ) :
    ∃ (M : MonoidalCategory (TopologicallyFreeLieModule k g))
      (B : @BraidedCategory (TopologicallyFreeLieModule k g) _ M),
      IsDrinfeldMonoidal k g Φ M ∧
      (∀ X Y, HEq (B.braiding X Y).hom (braidHom k g t X Y)) ∧
      Nonempty (@Functor.Braided _ _ mD bD _ _ M B P.ι) ∧
      (P = ⊤ → P.ι.IsEquivalence) := by
  obtain ⟨hA, hu, ht, hmD, hbD⟩ := h
  obtain ⟨M, B, hM, hB⟩ := hA.braided
  refine ⟨M, B, hM, hB, ?_, fun hP => ?_⟩
  · have hs := hM.struct
    clear hM
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := M
    cases hs
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := mD
    cases hmD
    let M' : MonoidalCategory (TopologicallyFreeLieModule k g) :=
      @MonoidalCategory.mk _ _ (drinfeldStruct k g Φ) m1 m2 m3 m4 m5 m6 m7 m8 m9 m10
    let D' : MonoidalCategory P.FullSubcategory :=
      @MonoidalCategory.mk _ _ (IsDrinfeldCategory.monoidalStruct hu ht Φ)
        d1 d2 d3 d4 d5 d6 d7 d8 d9 d10
    let F : P.ι.Monoidal := Functor.CoreMonoidal.toMonoidal
      { εIso := Iso.refl _
        μIso := fun _ _ => Iso.refl _
        μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
        μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
        associativity := fun X Y Z => by
          dsimp
          erw [id_whiskerRight, whiskerLeft_id]
          exact ((Category.id_comp _).trans (Category.id_comp _)).trans
            (((congrArg _ (Category.comp_id _)).trans (Category.comp_id _)).symm.trans rfl)
        left_unitality := fun X => by
          simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp]
          exact (Category.id_comp _).symm
        right_unitality := fun X => by
          simp only [Iso.refl_hom, whiskerLeft_id, Category.id_comp]
          exact (Category.id_comp _).symm }
    refine ⟨{ F with braided := fun V W => ?_ }⟩
    have e : P.ι.map (β_ V W).hom = (β_ V.obj W.obj).hom :=
      (congrArg (fun f => f.hom) (eq_of_heq (hbD V W))).trans (eq_of_heq (hB V.obj W.obj)).symm
    exact (Category.id_comp _).trans (e.trans (Category.comp_id _).symm)
  · subst hP
    have : (⊤ : ObjectProperty (TopologicallyFreeLieModule k g)).ι.EssSurj :=
      ⟨fun X => ⟨⟨X, trivial⟩, ⟨Iso.refl _⟩⟩⟩
    exact { }

end TopologicallyFreeLieModule.DrinfeldCategorySanity

namespace LinearAlgebraicGroup

open CategoryTheory MonoidalCategory
open scoped Matrix.Norms.L2Operator TensorProduct

variable {n : Type} [Fintype n] [DecidableEq n] (G : Subgroup (GL n ℂ))

namespace IsFormalRep

section Objects

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {G}

/-- The space of constant terms of an object of the formal representation category has finite
dimension. -/
theorem finite_V (V : (IsFormalRep G).FullSubcategory) : Module.Finite ℂ V.obj.V :=
  V.property.1

/-- On an object of the formal representation category the Lie algebra acts by series without
terms of positive degree in `ħ`. -/
theorem coeff_ρ_succ (V : (IsFormalRep G).FullSubcategory) (A : lieAlgebra G) (k : ℕ) :
    PowerSeries.coeff (k + 1) (V.obj.ρ A) = 0 := by
  rw [V.property.2.1 A, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero k)]

/-- The action of the Lie algebra on an object, as a series of linear maps, is the constant
series of its constant term. -/
theorem ofSeries_ρ (V : (IsFormalRep G).FullSubcategory) (A : lieAlgebra G) :
    FormalHom.ofSeries (V.obj.ρ A) =
      FormalHom.const (PowerSeries.constantCoeff (V.obj.ρ A)) := by
  funext k
  rw [FormalHom.ofSeries_apply]
  rcases k with _ | k
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rfl
  · rw [coeff_ρ_succ]
    rfl

/-- Every object comes from a rational representation of the group: the constant terms of the
action are the differential of a rational representation of `G` on the space of constant
terms. -/
theorem exists_isRational (V : (IsFormalRep G).FullSubcategory) :
    ∃ R : Representation ℂ G V.obj.V, IsRational G R ∧
      IsDifferential G R fun A => PowerSeries.constantCoeff (V.obj.ρ A) :=
  V.property.2.2

variable (G)

/-- The object of the formal representation category given by a rational representation `R` of
`G` on a space `V` of finite dimension with differential `r`, a representation of the Lie
algebra of `G`: the module `V⟦ħ⟧` on which the Lie algebra acts through `r`, constantly in
`ħ`. -/
noncomputable def ofRepresentation
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (R : Representation ℂ G V) (r : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V) (hR : IsRational G R)
    (hr : IsDifferential G R r) : (IsFormalRep G).FullSubcategory :=
  ⟨TopologicallyFreeLieModule.ofLieHom r, ofLieHom_spec G R r hR hr⟩

/-- The action of the Lie algebra on the object of a rational representation is the constant
series of the differential. -/
theorem ofRepresentation_ρ
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (R : Representation ℂ G V) (r : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V) (hR : IsRational G R)
    (hr : IsDifferential G R r) (A : lieAlgebra G) :
    (ofRepresentation G R r hR hr).obj.ρ A = PowerSeries.C (r A) :=
  TopologicallyFreeLieModule.ofLieHom_ρ r A

/-- The action of the Lie algebra of `G` on column vectors, as a representation of this Lie
algebra. -/
noncomputable def standardAction : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ (n → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix n n ℂ ≃ₐ[ℂ] Module.End ℂ (n → ℂ)).toAlgHom.toLieHom.comp
    (lieAlgebra G).incl

theorem standardAction_apply (A : lieAlgebra G) :
    standardAction G A = Matrix.toLin' (A : Matrix n n ℂ) :=
  rfl

/-- An example: the standard representation of `G` on `ℂⁿ` is an object of the formal
representation category, for every subgroup `G`. -/
noncomputable def standard :
    (IsFormalRep G).FullSubcategory :=
  ofRepresentation G (RepresentationSanity.stdRep G) (standardAction G)
    (RepresentationSanity.isRational_stdRep G) (RepresentationSanity.isDifferential_stdRep G)

/-- On the standard object a matrix of the Lie algebra acts on the coefficients of a series of
column vectors by multiplication. -/
theorem standard_ρ
    (A : lieAlgebra G) :
    (standard G).obj.ρ A = PowerSeries.C (Matrix.toLin' (A : Matrix n n ℂ)) :=
  TopologicallyFreeLieModule.ofLieHom_ρ (standardAction G) A

/-- An example: the standard representation `ℂⁿ` of a subgroup `G` of `GL n ℂ` is an object of
the formal representation category: there is an object whose space of constant terms is `ℂⁿ`,
on which a matrix of the Lie algebra acts by multiplication on column vectors. -/
theorem exists_standard :
    ∃ (S : (IsFormalRep G).FullSubcategory) (e : S.obj.V ≃ₗ[ℂ] (n → ℂ)), ∀ (A : lieAlgebra G)
        (v : S.obj.V),
      e (PowerSeries.constantCoeff (S.obj.ρ A) v) = Matrix.mulVec (A : Matrix n n ℂ) (e v) := by
  refine ⟨standard G, LinearEquiv.refl ℂ (n → ℂ), fun A v => ?_⟩
  refine (congrArg (fun a : PowerSeries (Module.End ℂ (n → ℂ)) =>
    PowerSeries.constantCoeff a v) (standard_ρ G A)).trans ?_
  change PowerSeries.constantCoeff (PowerSeries.C (Matrix.toLin' (A : Matrix n n ℂ))) v = _
  rw [PowerSeries.constantCoeff_C]
  exact Matrix.toLin'_apply (A : Matrix n n ℂ) v

/-- An example: every rational representation `R` of `G` on a space `V` of finite dimension
whose differential `r` is a representation of the Lie algebra gives an object, with space of
constant terms `V` and with the Lie algebra acting through `r`. -/
theorem exists_of_isDifferential
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (R : Representation ℂ G V) (r : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V) (hR : IsRational G R)
    (hr : IsDifferential G R r) :
    ∃ (S : (IsFormalRep G).FullSubcategory) (e : S.obj.V ≃ₗ[ℂ] V), ∀ (A : lieAlgebra G)
        (v : S.obj.V),
      e (PowerSeries.constantCoeff (S.obj.ρ A) v) = r A (e v) := by
  refine ⟨ofRepresentation G R r hR hr, LinearEquiv.refl ℂ V, fun A v => ?_⟩
  refine (congrArg (fun a : PowerSeries (Module.End ℂ V) =>
    PowerSeries.constantCoeff a v) (ofRepresentation_ρ G R r hR hr A)).trans ?_
  rw [PowerSeries.constantCoeff_C]
  rfl

end Objects

section NonExamples

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {G}

/-- A topologically free module whose space of constant terms has infinite dimension is not an
object of the formal representation category. -/
theorem obj_ne_of_not_finite (X : TopologicallyFreeLieModule ℂ (lieAlgebra G))
    (h : ¬ Module.Finite ℂ X.V) (V : (IsFormalRep G).FullSubcategory) : V.obj ≠ X := by
  rintro rfl
  exact h V.property.1

/-- A topologically free module on which some element of the Lie algebra acts by a series with
a term of positive degree in `ħ` is not an object of the formal representation category. -/
theorem obj_ne_of_coeff_ne_zero (X : TopologicallyFreeLieModule ℂ (lieAlgebra G))
    (A : lieAlgebra G) (k : ℕ) (h : PowerSeries.coeff (k + 1) (X.ρ A) ≠ 0)
        (V : (IsFormalRep G).FullSubcategory) :
    V.obj ≠ X := by
  rintro rfl
  exact h (coeff_ρ_succ V A k)

/-- A function `c` of a real variable with `c (t + s) = c t * c s`, `c 0 = 1` and derivative
`a` at `0` has the value `exp a` at `1`. -/
theorem eq_exp_of_hasDerivAt_of_mul {c : ℝ → ℂ} {a : ℂ} (h0 : HasDerivAt c a 0)
    (hmul : ∀ t s, c (t + s) = c t * c s) (hone : c 0 = 1) : c 1 = Complex.exp a := by
  have hd : ∀ t, HasDerivAt c (c t * a) t := by
    intro t
    have h1 : HasDerivAt (fun s => c t * c s) (c t * a) 0 := h0.const_mul (c t)
    have h2 : HasDerivAt (fun s => c (t + s)) (c t * a) 0 :=
      h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => hmul t s)
    have h3 : HasDerivAt (fun s => c (t + s)) (c t * a) (t - t) := by rwa [sub_self]
    have h4 := h3.comp_sub_const t t
    simpa using h4
  have he : ∀ t : ℝ, HasDerivAt (fun t : ℝ => c t * Complex.exp (-((t : ℂ) * a))) 0 t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => -((t : ℂ) * a)) (-a) t := by
      have h := (((hasDerivAt_id t).ofReal_comp).mul_const a).neg
      have h' : HasDerivAt (fun t : ℝ => -((t : ℂ) * a)) (-(((1 : ℝ) : ℂ) * a)) t := h
      rwa [Complex.ofReal_one, one_mul] at h'
    have h2 := (hd t).mul h1.cexp
    have h3 : c t * a * Complex.exp (-((t : ℂ) * a)) +
        c t * (Complex.exp (-((t : ℂ) * a)) * -a) = 0 := by ring
    rw [h3] at h2
    exact h2
  have hconst := is_const_of_deriv_eq_zero (fun t => (he t).differentiableAt)
    (fun t => (he t).deriv) 1 0
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, neg_zero,
    Complex.exp_zero, mul_one, hone] at hconst
  have h5 : c 1 = c 1 * Complex.exp (-a) * Complex.exp a := by
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [h5, hconst, one_mul]

/-- **The weights of `GL 1 ℂ` are integers.**  On an object of rank one of the formal
representation category of `GL 1 ℂ` a `1 × 1` matrix acts by an integer multiple of its entry:
the Lie algebra action is the differential of a character of the group, and the one-parameter
group of the matrix `2πi` closes up at time `1`. -/
theorem exists_int_weight_of_finrank_eq_one
    (V : (IsFormalRep (⊤ : Subgroup (GL (Fin 1) ℂ))).FullSubcategory)
    (hV : Module.finrank ℂ V.obj.V = 1) :
    ∃ m : ℤ, ∀ A : lieAlgebra (⊤ : Subgroup (GL (Fin 1) ℂ)),
      V.obj.ρ A = PowerSeries.C
        (((m : ℂ) * (A : Matrix (Fin 1) (Fin 1) ℂ) 0 0) • (1 : Module.End ℂ V.obj.V)) := by
  obtain ⟨-, hconst, R, -, hDiff⟩ := V.property
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 hV
  have hscal : ∀ (f : Module.End ℂ V.obj.V) (c : ℂ), c • v = f v → f = c • 1 := by
    intro f c hf
    refine LinearMap.ext fun u => ?_
    obtain ⟨d, rfl⟩ := hspan u
    rw [map_smul, ← hf, LinearMap.smul_apply, Module.End.one_apply, smul_comm]
  choose χ hχ using fun g : (⊤ : Subgroup (GL (Fin 1) ℂ)) => hspan (R g v)
  choose w hw using fun A : lieAlgebra (⊤ : Subgroup (GL (Fin 1) ℂ)) =>
    hspan (PowerSeries.constantCoeff (V.obj.ρ A) v)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ V.obj.V, φ v ≠ 0 := by
    by_contra hcon
    exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 fun φ => not_not.1 fun h => hcon ⟨φ, h⟩)
  have hχmul : ∀ g h, χ (g * h) = χ g * χ h := by
    intro g h
    have h1 : χ (g * h) • v = (χ g * χ h) • v := by
      rw [hχ, map_mul, Module.End.mul_apply, ← hχ h, map_smul, ← hχ g, smul_smul, mul_comm]
    exact smul_left_injective ℂ hv h1
  have hχone : χ 1 = 1 := by
    have h1 : χ 1 • v = (1 : ℂ) • v := by rw [hχ, map_one, Module.End.one_apply, one_smul]
    exact smul_left_injective ℂ hv h1
  have hwlin : ∀ (c : ℂ) (A : lieAlgebra (⊤ : Subgroup (GL (Fin 1) ℂ))),
      w (c • A) = c * w A := by
    intro c A
    have hcc : PowerSeries.constantCoeff (c • V.obj.ρ A) =
        c • PowerSeries.constantCoeff (V.obj.ρ A) := by
      rw [Algebra.smul_def, map_mul, PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C,
        ← Algebra.smul_def]
    have h1 : w (c • A) • v = (c * w A) • v := by
      rw [hw, map_smul, hcc, LinearMap.smul_apply, ← hw A, smul_smul]
    exact smul_left_injective ℂ hv h1
  have hder : ∀ (A : lieAlgebra (⊤ : Subgroup (GL (Fin 1) ℂ)))
      (γ : ℝ → (⊤ : Subgroup (GL (Fin 1) ℂ))),
      (∀ t : ℝ, ((γ t : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) =
        NormedSpace.exp (t • (A : Matrix (Fin 1) (Fin 1) ℂ))) →
      HasDerivAt (fun t : ℝ => χ (γ t)) (w A) 0 := by
    intro A γ hγ
    have h1 := hDiff A γ hγ v φ
    have h2 : HasDerivAt (fun t : ℝ => χ (γ t) * φ v) (w A * φ v) 0 := by
      refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      · rw [← hw A, map_smul, smul_eq_mul]
      · change χ (γ t) * φ v = φ (R (γ t) v)
        rw [← hχ, map_smul, smul_eq_mul]
    have h3 := h2.mul_const (φ v)⁻¹
    simp only [mul_assoc, mul_inv_cancel₀ hφ, mul_one] at h3
    exact h3
  let A₀ : lieAlgebra (⊤ : Subgroup (GL (Fin 1) ℂ)) :=
    ⟨(2 * Real.pi * Complex.I : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ),
      RepresentationSanity.mem_lieAlgebra_top _⟩
  obtain ⟨γ, hγ⟩ := RepresentationSanity.exists_oneParameter_top
    ((2 * Real.pi * Complex.I : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
  have hγmul : ∀ t s : ℝ, γ (t + s) = γ t * γ s := by
    intro t s
    refine Subtype.ext (Units.ext ?_)
    rw [Subgroup.coe_mul, Units.val_mul, hγ, hγ, hγ, add_smul]
    exact Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left t |>.smul_right s)
  have hγ0 : γ 0 = 1 := by
    refine Subtype.ext (Units.ext ?_)
    rw [hγ, zero_smul, NormedSpace.exp_zero]
    rfl
  have hγ1 : γ 1 = 1 := by
    refine Subtype.ext (Units.ext ?_)
    rw [hγ, one_smul, exp_two_pi_I_smul_one]
    rfl
  have hexp : (1 : ℂ) = Complex.exp (w A₀) := by
    have h := eq_exp_of_hasDerivAt_of_mul (c := fun t : ℝ => χ (γ t)) (hder A₀ γ hγ)
      (fun t s => by rw [hγmul, hχmul]) (by rw [hγ0, hχone])
    rw [← h, hγ1, hχone]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 hexp.symm
  refine ⟨m, fun A => ?_⟩
  have hA : A = ((A : Matrix (Fin 1) (Fin 1) ℂ) 0 0 / (2 * Real.pi * Complex.I)) • A₀ := by
    refine Subtype.ext ?_
    ext i j
    fin_cases i
    fin_cases j
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    simp [A₀, hpi]
  have hwA : w A = (m : ℂ) * (A : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    rw [hA, hwlin, hm]
    simp [A₀]
    field_simp
  rw [hconst A, ← hwA]
  exact congrArg _ (hscal _ _ (hw A))

variable (G)

/-- The multiples of the trace, as representations of the Lie algebra of `G` on `ℂ`: a matrix
`A` acts by the scalar `c * tr A`.  For `c = 1` this is the differential of the determinant. -/
noncomputable def traceAction (c : ℂ) : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ ℂ where
  toFun A := (c * Matrix.trace (A : Matrix n n ℂ)) • LinearMap.id
  map_add' A B := by
    change (c * Matrix.trace ((A : Matrix n n ℂ) + (B : Matrix n n ℂ))) • LinearMap.id = _
    rw [Matrix.trace_add, mul_add, add_smul]
  map_smul' a A := by
    change (c * Matrix.trace (a • (A : Matrix n n ℂ))) • LinearMap.id = _
    rw [Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, smul_smul, mul_left_comm]
  map_lie' {A B} := by
    rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, Matrix.trace_sub,
      Matrix.trace_mul_comm, sub_self, mul_zero, zero_smul,
      LieRing.of_associative_ring_bracket, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm (c * Matrix.trace (A : Matrix n n ℂ)), sub_self]

theorem traceAction_apply (c : ℂ) (A : lieAlgebra G) :
    traceAction G c A = (c * Matrix.trace (A : Matrix n n ℂ)) • LinearMap.id :=
  rfl

/-- The topologically free module `ℂ⟦ħ⟧` on which a matrix `A` of the Lie algebra of `G` acts by
the scalar `c * tr A`. -/
noncomputable def traceModule (c : ℂ) : TopologicallyFreeLieModule ℂ (lieAlgebra G) :=
  TopologicallyFreeLieModule.ofLieHom (traceAction G c)

theorem traceModule_ρ (c : ℂ) (A : lieAlgebra G) :
    (traceModule G c).ρ A =
      PowerSeries.C ((c * Matrix.trace (A : Matrix n n ℂ)) • (1 : Module.End ℂ ℂ)) :=
  TopologicallyFreeLieModule.ofLieHom_ρ (traceAction G c) A

/-- An example: the determinant character of `G` is an object of the formal representation
category, the module of rank one on which a matrix of the Lie algebra acts by its trace. -/
theorem exists_obj_eq_traceModule_one :
    ∃ V : (IsFormalRep G).FullSubcategory, V.obj = traceModule G 1 := by
  have h : IsDifferential G (RepresentationSanity.detRep G) (traceAction G 1) := by
    have h1 : (fun A : lieAlgebra G => (traceAction G 1 A : Module.End ℂ ℂ)) =
        fun A : lieAlgebra G => Matrix.trace (A : Matrix n n ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) :=
      funext fun A => by rw [traceAction_apply, one_mul]
    change IsDifferential G _ fun A : lieAlgebra G => (traceAction G 1 A : Module.End ℂ ℂ)
    rw [h1]
    exact RepresentationSanity.isDifferential_detRep G
  exact ⟨ofRepresentation G (RepresentationSanity.detRep G) (traceAction G 1)
    (RepresentationSanity.isRational_detRep G) h, rfl⟩

/-- An example: the inverse of the determinant character of `G` is an object of the formal
representation category, the module of rank one on which a matrix of the Lie algebra acts by
minus its trace. -/
theorem exists_obj_eq_traceModule_neg_one :
    ∃ V : (IsFormalRep G).FullSubcategory, V.obj = traceModule G (-1) := by
  have h : IsDifferential G (RepresentationSanity.detInvRep G) (traceAction G (-1)) := by
    have h1 : (fun A : lieAlgebra G => (traceAction G (-1) A : Module.End ℂ ℂ)) =
        fun A : lieAlgebra G =>
          (-Matrix.trace (A : Matrix n n ℂ)) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) :=
      funext fun A => by rw [traceAction_apply, neg_one_mul]
    change IsDifferential G _ fun A : lieAlgebra G => (traceAction G (-1) A : Module.End ℂ ℂ)
    rw [h1]
    exact RepresentationSanity.isDifferential_detInvRep G
  exact ⟨ofRepresentation G (RepresentationSanity.detInvRep G) (traceAction G (-1))
    (RepresentationSanity.isRational_detInvRep G) h, rfl⟩

/-- A non-example: the group `GL 1 ℂ` has no formal representation of rank one on which a
`1 × 1` matrix acts by `c` times its entry unless `c` is an integer.  These modules of the Lie
algebra do not come from the group; for `c = 1 / 2` the group would have to act by a square
root of the determinant. -/
theorem obj_ne_traceModule_of_not_int (c : ℂ) (hc : ∀ m : ℤ, (m : ℂ) ≠ c)
    (V : (IsFormalRep (⊤ : Subgroup (GL (Fin 1) ℂ))).FullSubcategory) :
    V.obj ≠ traceModule (⊤ : Subgroup (GL (Fin 1) ℂ)) c := by
  intro h
  have hV : Module.finrank ℂ V.obj.V = 1 := by
    rw [h]
    exact Module.finrank_self ℂ
  obtain ⟨m, hm⟩ := exists_int_weight_of_finrank_eq_one V hV
  obtain ⟨V, hVp⟩ := V
  change V = _ at h
  subst h
  have h1 := (traceModule_ρ (⊤ : Subgroup (GL (Fin 1) ℂ)) c
    ⟨1, RepresentationSanity.mem_lieAlgebra_top 1⟩).symm.trans
      (hm ⟨1, RepresentationSanity.mem_lieAlgebra_top 1⟩)
  change PowerSeries.C ((c * Matrix.trace (1 : Matrix (Fin 1) (Fin 1) ℂ)) •
    (1 : Module.End ℂ ℂ)) = PowerSeries.C (((m : ℂ) * (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0) •
      (1 : Module.End ℂ ℂ)) at h1
  have h2 := congrArg (fun f : Module.End ℂ ℂ => f 1) (PowerSeries.C_injective h1)
  simp at h2
  exact hc m h2.symm

/-- The half of the trace is not the differential of a character of `GL 1 ℂ`. -/
theorem obj_ne_traceModule_half (V : (IsFormalRep (⊤ : Subgroup (GL (Fin 1) ℂ))).FullSubcategory) :
    V.obj ≠ traceModule (⊤ : Subgroup (GL (Fin 1) ℂ)) (1 / 2) := by
  refine obj_ne_traceModule_of_not_int (1 / 2) (fun m hm => ?_) V
  have h2 : ((2 * m : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    push_cast
    rw [hm]
    norm_num
  have h3 := Int.cast_injective h2
  omega

/-- The homomorphism from the Lie algebra of `G` to the power series of endomorphisms of `ℂ`
sending a matrix `A` to `ħ * tr A`. -/
noncomputable def hbarTraceAction : lieAlgebra G →ₗ⁅ℂ⁆ PowerSeries (Module.End ℂ ℂ) where
  toFun := fun A => Matrix.trace (A : Matrix n n ℂ) •
    (PowerSeries.X : PowerSeries (Module.End ℂ ℂ))
  map_add' := fun A B => by
    change Matrix.trace ((A : Matrix n n ℂ) + (B : Matrix n n ℂ)) • PowerSeries.X = _
    rw [Matrix.trace_add, add_smul]
  map_smul' := fun a A => by
    change Matrix.trace (a • (A : Matrix n n ℂ)) • PowerSeries.X = _
    rw [Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, smul_smul]
  map_lie' := fun {A B} => by
    rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, Matrix.trace_sub,
      Matrix.trace_mul_comm, sub_self, zero_smul, LieRing.of_associative_ring_bracket,
      smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (Matrix.trace (A : Matrix n n ℂ)),
      sub_self]

/-- The topologically free module `ℂ⟦ħ⟧` on which a matrix `A` of the Lie algebra of `G` acts by
`ħ * tr A`: a module whose action is not constant in `ħ`. -/
noncomputable def hbarTraceModule : TopologicallyFreeLieModule ℂ (lieAlgebra G) :=
  TopologicallyFreeLieModule.ofFormalAction ℂ (hbarTraceAction G)

theorem hbarTraceModule_ρ (A : lieAlgebra G) :
    (hbarTraceModule G).ρ A = Matrix.trace (A : Matrix n n ℂ) •
      (PowerSeries.X : PowerSeries (Module.End ℂ ℂ)) :=
  TopologicallyFreeLieModule.ρ_ofFormalAction_apply ℂ (hbarTraceAction G) A

/-- A non-example: the module on which a matrix `A` acts by `ħ * tr A` is a topologically free
module of the Lie algebra of `GL n ℂ` but not an object of the formal representation category:
its action is not constant in `ħ`. -/
theorem obj_ne_hbarTraceModule [Nonempty n]
    (V : (IsFormalRep (⊤ : Subgroup (GL n ℂ))).FullSubcategory) :
    V.obj ≠ hbarTraceModule (⊤ : Subgroup (GL n ℂ)) := by
  refine obj_ne_of_coeff_ne_zero _ ⟨1, RepresentationSanity.mem_lieAlgebra_top 1⟩ 0 ?_ V
  rw [hbarTraceModule_ρ]
  intro h
  have h1 : PowerSeries.coeff 1 (Matrix.trace (1 : Matrix n n ℂ) •
      (PowerSeries.X : PowerSeries (Module.End ℂ ℂ))) = (Fintype.card n : ℂ) • 1 := by
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_one_X, mul_one, Matrix.trace_one, Algebra.algebraMap_eq_smul_one]
  have h2 := congrArg (fun f : Module.End ℂ ℂ => f 1) (h1.symm.trans h)
  simp only [LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul, mul_one] at h2
  exact Fintype.card_ne_zero (Nat.cast_eq_zero.1 h2)

/-- A non-example: the series with coefficients in a space of infinite dimension, with the zero
action of the Lie algebra, are a topologically free module but not an object of the formal
representation category. -/
theorem obj_ne_of_finsupp (V : (IsFormalRep G).FullSubcategory) :
    V.obj ≠ TopologicallyFreeLieModule.ofFormalAction (ℕ →₀ ℂ) 0 := by
  refine obj_ne_of_not_finite _ (fun h => ?_) V
  have h' : Module.Finite ℂ (ℕ →₀ ℂ) := h
  have h1 : Module.rank ℂ (ℕ →₀ ℂ) < Cardinal.aleph0 := Module.rank_lt_aleph0 ℂ (ℕ →₀ ℂ)
  simp at h1

/-- An example: the unit module `ℂ⟦ħ⟧` with the zero action is an object of the formal
representation category; it comes from the trivial representation of the group. -/
theorem exists_obj_eq_unit :
    ∃ V : (IsFormalRep G).FullSubcategory, V.obj = TopologicallyFreeLieModule.unit ℂ
        (lieAlgebra G) :=
  ⟨⟨_, isFormalRep_unit G⟩, rfl⟩

end NonExamples

section Morphisms

attribute [local instance] LieRing.ofAssociativeRing

variable {G}

/-- A series of linear maps between two objects is a morphism exactly when each of its
coefficients commutes with the action of the Lie algebra on the spaces of constant terms: the
morphisms are the series in `ħ` of maps of representations of the Lie algebra. -/
theorem isEquivariant_iff (V W : (IsFormalRep G).FullSubcategory)
    (f : ℕ → (V.obj.V →ₗ[ℂ] W.obj.V)) :
    TopologicallyFreeLieModule.IsEquivariant V.obj W.obj f ↔
      ∀ (A : lieAlgebra G) (k : ℕ), f k ∘ₗ PowerSeries.constantCoeff (V.obj.ρ A) =
        PowerSeries.constantCoeff (W.obj.ρ A) ∘ₗ f k := by
  unfold TopologicallyFreeLieModule.IsEquivariant
  refine forall_congr' fun A => ?_
  rw [ofSeries_ρ, ofSeries_ρ, FormalHom.comp_const, FormalHom.const_comp]
  exact funext_iff

/-- Each coefficient of a morphism commutes with the action of the Lie algebra. -/
theorem hom_coeff_comm {V W : (IsFormalRep G).FullSubcategory} (f : V ⟶ W) (A : lieAlgebra G)
    (k : ℕ) :
    f.hom.1 k ∘ₗ PowerSeries.constantCoeff (V.obj.ρ A) =
      PowerSeries.constantCoeff (W.obj.ρ A) ∘ₗ f.hom.1 k :=
  (isEquivariant_iff V W f.hom.1).1 f.hom.2 A k

/-- Every series of linear maps that commute with the action of the Lie algebra is the series of
coefficients of a morphism. -/
theorem exists_hom_of_coeff_comm (V W : (IsFormalRep G).FullSubcategory)
    (f : ℕ → (V.obj.V →ₗ[ℂ] W.obj.V))
    (hf : ∀ (A : lieAlgebra G) (k : ℕ), f k ∘ₗ PowerSeries.constantCoeff (V.obj.ρ A) =
      PowerSeries.constantCoeff (W.obj.ρ A) ∘ₗ f k) :
    ∃ φ : V ⟶ W, φ.hom.1 = f :=
  ⟨ObjectProperty.homMk ⟨f, (isEquivariant_iff V W f).2 hf⟩, rfl⟩

/-- A linear map that intertwines two pairs of endomorphisms intertwines their commutators. -/
theorem comp_commutator {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] (f : M →ₗ[ℂ] N) {a b : Module.End ℂ M} {a' b' : Module.End ℂ N}
    (ha : f ∘ₗ a = a' ∘ₗ f) (hb : f ∘ₗ b = b' ∘ₗ f) :
    f ∘ₗ (a * b - b * a) = (a' * b' - b' * a') ∘ₗ f := by
  have ha' : ∀ v, f (a v) = a' (f v) := fun v => LinearMap.congr_fun ha v
  have hb' : ∀ v, f (b v) = b' (f v) := fun v => LinearMap.congr_fun hb v
  ext v
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.mul_apply, map_sub, ha', hb']

/-- The elements of the Lie algebra whose actions on two objects are intertwined by a given
linear map between the spaces of constant terms form a Lie subalgebra. -/
def intertwined (V W : (IsFormalRep G).FullSubcategory) (f : V.obj.V →ₗ[ℂ] W.obj.V) :
    LieSubalgebra ℂ (lieAlgebra G) where
  carrier := {A | f ∘ₗ PowerSeries.constantCoeff (V.obj.ρ A) =
    PowerSeries.constantCoeff (W.obj.ρ A) ∘ₗ f}
  add_mem' := fun {A B} hA hB => by
    change f ∘ₗ PowerSeries.constantCoeff (V.obj.ρ A) = _ at hA
    change f ∘ₗ PowerSeries.constantCoeff (V.obj.ρ B) = _ at hB
    change f ∘ₗ PowerSeries.constantCoeff (V.obj.ρ (A + B)) = _
    rw [map_add, map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hA, hB]
  zero_mem' := by
    change f ∘ₗ PowerSeries.constantCoeff (V.obj.ρ 0) = _
    rw [map_zero, map_zero, map_zero, map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  smul_mem' := fun a {A} hA => by
    change f ∘ₗ PowerSeries.constantCoeff (V.obj.ρ A) = _ at hA
    change f ∘ₗ PowerSeries.constantCoeff (V.obj.ρ (a • A)) = _
    have hV : PowerSeries.constantCoeff (V.obj.ρ (a • A)) =
        a • PowerSeries.constantCoeff (V.obj.ρ A) := by
      rw [map_smul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hW : PowerSeries.constantCoeff (W.obj.ρ (a • A)) =
        a • PowerSeries.constantCoeff (W.obj.ρ A) := by
      rw [map_smul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [hV, hW, LinearMap.comp_smul, LinearMap.smul_comp, hA]
  lie_mem' := fun {A B} hA hB => by
    change f ∘ₗ PowerSeries.constantCoeff (V.obj.ρ A) = _ at hA
    change f ∘ₗ PowerSeries.constantCoeff (V.obj.ρ B) = _ at hB
    change f ∘ₗ PowerSeries.constantCoeff (V.obj.ρ ⁅A, B⁆) = _
    rw [LieHom.map_lie, LieHom.map_lie, Ring.lie_def, Ring.lie_def, map_sub, map_sub, map_mul,
      map_mul, map_mul, map_mul]
    exact comp_commutator f hA hB

theorem mem_intertwined (V W : (IsFormalRep G).FullSubcategory) (f : V.obj.V →ₗ[ℂ] W.obj.V)
    (A : lieAlgebra G) :
    A ∈ intertwined V W f ↔ f ∘ₗ PowerSeries.constantCoeff (V.obj.ρ A) =
      PowerSeries.constantCoeff (W.obj.ρ A) ∘ₗ f :=
  Iff.rfl

/-- A linear map that commutes with representations of `G` whose differentials are the actions
of the Lie algebra on two objects commutes with these actions. -/
theorem intertwined_eq_top (V W : (IsFormalRep G).FullSubcategory) (R : Representation ℂ G V.obj.V)
    (R' : Representation ℂ G W.obj.V)
    (hR : IsDifferential G R fun A => PowerSeries.constantCoeff (V.obj.ρ A))
    (hR' : IsDifferential G R' fun A => PowerSeries.constantCoeff (W.obj.ρ A))
    (f : V.obj.V →ₗ[ℂ] W.obj.V) (hf : ∀ g : G, f ∘ₗ R g = R' g ∘ₗ f) :
    intertwined V W f = ⊤ := by
  have hle : LieSubalgebra.lieSpan ℂ (Matrix n n ℂ) (Gauge.lieAlgebra (matrices G)) ≤
      (intertwined V W f).map (lieAlgebra G).incl := by
    refine LieSubalgebra.lieSpan_le.2 fun x hx => ?_
    refine (LieSubalgebra.mem_map _ _ _).2 ⟨⟨x, LieSubalgebra.subset_lieSpan hx⟩, ?_, rfl⟩
    have hx' := hx
    choose γ hγ using hx'
    rw [mem_intertwined]
    refine LinearMap.ext fun v => ?_
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro ψ
    rw [map_sub, sub_eq_zero]
    have h1 := hR ⟨x, LieSubalgebra.subset_lieSpan hx⟩ (fun t => ⟨γ t, (hγ t).1⟩)
      (fun t => (hγ t).2) v (ψ ∘ₗ f)
    have h2 := hR' ⟨x, LieSubalgebra.subset_lieSpan hx⟩ (fun t => ⟨γ t, (hγ t).1⟩)
      (fun t => (hγ t).2) (f v) ψ
    have h3 : (fun t : ℝ => (ψ ∘ₗ f) (R ⟨γ t, (hγ t).1⟩ v)) =
        fun t : ℝ => ψ (R' ⟨γ t, (hγ t).1⟩ (f v)) :=
      funext fun t => congrArg ψ (LinearMap.congr_fun (hf ⟨γ t, (hγ t).1⟩) v)
    rw [h3] at h1
    exact h1.unique h2
  rw [eq_top_iff]
  intro A _
  obtain ⟨B, hB, hBA⟩ := (LieSubalgebra.mem_map _ _ _).1 (hle A.2)
  have hBA' : B = A := Subtype.ext hBA
  rw [← hBA']
  exact hB

/-- Maps of representations of the group are morphisms: a linear map between the spaces of
constant terms of two objects that commutes with representations of `G` whose differentials are
the actions of the Lie algebra gives a morphism, constant in `ħ`. -/
theorem exists_hom_of_group_comm (V W : (IsFormalRep G).FullSubcategory)
    (R : Representation ℂ G V.obj.V)
    (R' : Representation ℂ G W.obj.V)
    (hR : IsDifferential G R fun A => PowerSeries.constantCoeff (V.obj.ρ A))
    (hR' : IsDifferential G R' fun A => PowerSeries.constantCoeff (W.obj.ρ A))
    (f : V.obj.V →ₗ[ℂ] W.obj.V) (hf : ∀ g : G, f ∘ₗ R g = R' g ∘ₗ f) :
    ∃ φ : V ⟶ W, φ.hom.1 = FormalHom.const f := by
  have htop := intertwined_eq_top V W R R' hR hR' f hf
  have hcomm : ∀ (A : lieAlgebra G) (k : ℕ),
      FormalHom.const f k ∘ₗ PowerSeries.constantCoeff (V.obj.ρ A) =
        PowerSeries.constantCoeff (W.obj.ρ A) ∘ₗ FormalHom.const f k := by
    intro A k
    rcases k with _ | k
    · have hA : A ∈ intertwined V W f := by
        rw [htop]
        exact LieSubalgebra.mem_top A
      exact (mem_intertwined V W f A).1 hA
    · rw [FormalHom.const_succ, LinearMap.zero_comp, LinearMap.comp_zero]
  exact exists_hom_of_coeff_comm V W (FormalHom.const f) hcomm

/-- Conversely, the morphisms are maps of representations of the group on the subgroup generated
by the one-parameter groups `t ↦ exp (t A)` of `G`: each coefficient of a morphism commutes with
the representations of `G` whose differentials are the actions of the Lie algebra.  A connected
group is generated by its one-parameter groups. -/
theorem hom_coeff_comm_of_mem_closure {V W : (IsFormalRep G).FullSubcategory}
    (R : Representation ℂ G V.obj.V)
    (R' : Representation ℂ G W.obj.V)
    (hR : IsDifferential G R fun A => PowerSeries.constantCoeff (V.obj.ρ A))
    (hR' : IsDifferential G R' fun A => PowerSeries.constantCoeff (W.obj.ρ A))
    (φ : V ⟶ W) (k : ℕ) (g : G)
    (hg : g ∈ Subgroup.closure {h : G | ∃ (A : lieAlgebra G) (γ : ℝ → G),
      (∀ t : ℝ, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • (A : Matrix n n ℂ))) ∧
        γ 1 = h}) :
    φ.hom.1 k ∘ₗ R g = R' g ∘ₗ φ.hom.1 k :=
  haveI : Module.Finite ℂ W.obj.V := W.property.1
  hR.comp_of_mem_closure hR' (φ.hom.1 k) (fun A => hom_coeff_comm φ A k) g hg

/-- For the whole group `GL n ℂ`, which is generated by its one-parameter groups, the morphisms
of the formal representation category are the series in `ħ` of maps of representations of the
group: every coefficient of a morphism commutes with the action of every element of the
group. -/
theorem hom_coeff_group_comm_of_eq_top (hG : G = ⊤) {V W : (IsFormalRep G).FullSubcategory}
    (R : Representation ℂ G V.obj.V) (R' : Representation ℂ G W.obj.V)
    (hR : IsDifferential G R fun A => PowerSeries.constantCoeff (V.obj.ρ A))
    (hR' : IsDifferential G R' fun A => PowerSeries.constantCoeff (W.obj.ρ A))
    (φ : V ⟶ W) (k : ℕ) (g : G) : φ.hom.1 k ∘ₗ R g = R' g ∘ₗ φ.hom.1 k :=
  hom_coeff_comm_of_mem_closure R R' hR hR' φ k g (by
    rw [closure_oneParameter_eq_top hG]
    exact Subgroup.mem_top g)

/-- **The source's morphisms.**  For every subgroup `G` that is closed and connected in the Zariski
topology the morphisms of the formal representation category are the series in `ħ` of maps of
representations of the group, `Hom_G(V, W)⟦ħ⟧`: the exponentials of the Lie algebra are Zariski
dense in `G`, so that every coefficient of a morphism commutes with every element of the group. -/
theorem hom_coeff_group_comm
    (hcl : @IsClosed _ (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
    (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
    {V W : (IsFormalRep G).FullSubcategory}
    (R : Representation ℂ G V.obj.V) (R' : Representation ℂ G W.obj.V)
    (hRr : IsRational G R) (hR'r : IsRational G R')
    (hR : IsDifferential G R fun A => PowerSeries.constantCoeff (V.obj.ρ A))
    (hR' : IsDifferential G R' fun A => PowerSeries.constantCoeff (W.obj.ρ A))
    (φ : V ⟶ W) (k : ℕ) (g : G) : φ.hom.1 k ∘ₗ R g = R' g ∘ₗ φ.hom.1 k := by
  refine LinearMap.ext fun v => ?_
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ψ
  obtain ⟨f₁, hf₁, e₁⟩ := hRr v (ψ ∘ₗ φ.hom.1 k)
  obtain ⟨f₂, hf₂, e₂⟩ := hR'r (φ.hom.1 k v) ψ
  have hv : ∀ h : G, f₁ (h : GL n ℂ) - f₂ (h : GL n ℂ) =
      ψ ((φ.hom.1 k ∘ₗ R h) v - (R' h ∘ₗ φ.hom.1 k) v) := fun h => by
    rw [← e₁ h, ← e₂ h, map_sub]
    rfl
  have key : ∀ y ∈ Subgroup.closure (expUnit '' (lieAlgebra G : Set (Matrix n n ℂ))),
      (f₁ - f₂) y = 0 := by
    intro y hy
    have hle : Subgroup.closure (expUnit '' (lieAlgebra G : Set (Matrix n n ℂ))) ≤
        (Subgroup.closure {h : G | ∃ (A : lieAlgebra G) (γ : ℝ → G),
          (∀ t : ℝ, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • (A : Matrix n n ℂ))) ∧
            γ 1 = h}).map G.subtype := by
      rw [Subgroup.closure_le]
      rintro _ ⟨X, hX, rfl⟩
      refine ⟨⟨expUnit X, expUnit_mem_of_mem_lieAlgebra hcl hX⟩, Subgroup.subset_closure
        ⟨⟨X, hX⟩, fun t => ⟨expUnit (t • X), expUnit_mem_of_mem_lieAlgebra hcl ?_⟩,
          fun t => rfl, Subtype.ext (congrArg expUnit (one_smul ℝ X))⟩, rfl⟩
      rw [← algebraMap_smul ℂ t X]
      exact (lieAlgebra G).smul_mem _ hX
    obtain ⟨h, hh, rfl⟩ := hle hy
    rw [Pi.sub_apply, Subgroup.coe_subtype, hv,
      hom_coeff_comm_of_mem_closure R R' hR hR' φ k h hh, sub_self, map_zero]
  rw [← hv g]
  exact eq_zero_of_forall_mem_closure_exp hcl hconn (sub_mem hf₁ hf₂) key g.2

/-- For the whole group `GL n ℂ`, a linear map between the spaces of constant terms of two
objects is a morphism, constant in `ħ`, exactly when it is a map of representations of the
group: the source's category of representations of the group is given back. -/
theorem exists_hom_const_iff_of_eq_top (hG : G = ⊤) (V W : (IsFormalRep G).FullSubcategory)
    (R : Representation ℂ G V.obj.V) (R' : Representation ℂ G W.obj.V)
    (hR : IsDifferential G R fun A => PowerSeries.constantCoeff (V.obj.ρ A))
    (hR' : IsDifferential G R' fun A => PowerSeries.constantCoeff (W.obj.ρ A))
    (f : V.obj.V →ₗ[ℂ] W.obj.V) :
    (∃ φ : V ⟶ W, φ.hom.1 = FormalHom.const f) ↔ ∀ g : G, f ∘ₗ R g = R' g ∘ₗ f := by
  refine ⟨?_, exists_hom_of_group_comm V W R R' hR hR' f⟩
  rintro ⟨φ, hφ⟩ g
  have h := hom_coeff_group_comm_of_eq_top hG R R' hR hR' φ 0 g
  rw [hφ, FormalHom.const_zero] at h
  exact h

/-- The representation of the group behind an object is not a choice: for the whole group
`GL n ℂ`, two representations on the space of constant terms of an object whose differentials
are the action of the Lie algebra are equal. -/
theorem representation_unique_of_eq_top (hG : G = ⊤) (V : (IsFormalRep G).FullSubcategory)
    (R R' : Representation ℂ G V.obj.V)
    (hR : IsDifferential G R fun A => PowerSeries.constantCoeff (V.obj.ρ A))
    (hR' : IsDifferential G R' fun A => PowerSeries.constantCoeff (V.obj.ρ A)) : R = R' := by
  refine MonoidHom.ext fun g => ?_
  have h := hom_coeff_group_comm_of_eq_top hG R R' hR hR' (𝟙 V) 0 g
  exact h

/-- For a closed connected group the representation behind a formal representation is not a
choice: two rational representations on the space of constant terms of an object whose
differentials are the action of the Lie algebra are equal. -/
theorem representation_unique
    (hcl : @IsClosed _ (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
    (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
    (V : (IsFormalRep G).FullSubcategory) (R R' : Representation ℂ G V.obj.V)
    (hRr : IsRational G R) (hR'r : IsRational G R')
    (hR : IsDifferential G R fun A => PowerSeries.constantCoeff (V.obj.ρ A))
    (hR' : IsDifferential G R' fun A => PowerSeries.constantCoeff (V.obj.ρ A)) : R = R' := by
  refine MonoidHom.ext fun g => ?_
  have h := hom_coeff_group_comm hcl hconn R R' hRr hR'r hR hR' (𝟙 V) 0 g
  exact h

/-- **The morphisms from `V` to `W` are `Hom_G(V, W)⟦ħ⟧`**, for a closed connected group: a series
of linear maps is the series of coefficients of a morphism exactly when every coefficient commutes
with the action of every element of the group. -/
theorem exists_hom_iff_group_comm
    (hcl : @IsClosed _ (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
    (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
    (V W : (IsFormalRep G).FullSubcategory)
    (R : Representation ℂ G V.obj.V) (R' : Representation ℂ G W.obj.V)
    (hRr : IsRational G R) (hR'r : IsRational G R')
    (hR : IsDifferential G R fun A => PowerSeries.constantCoeff (V.obj.ρ A))
    (hR' : IsDifferential G R' fun A => PowerSeries.constantCoeff (W.obj.ρ A))
    (f : ℕ → (V.obj.V →ₗ[ℂ] W.obj.V)) :
    (∃ φ : V ⟶ W, φ.hom.1 = f) ↔ ∀ (k : ℕ) (g : G), f k ∘ₗ R g = R' g ∘ₗ f k := by
  refine ⟨?_, fun hf => exists_hom_of_coeff_comm V W f fun A k => ?_⟩
  · rintro ⟨φ, rfl⟩
    exact hom_coeff_group_comm hcl hconn R R' hRr hR'r hR hR' φ
  · obtain ⟨φ, hφ⟩ := exists_hom_of_group_comm V W R R' hR hR' (f k) (hf k)
    have h := hom_coeff_comm φ A 0
    rw [hφ, FormalHom.const_zero] at h
    exact h

end Morphisms

section Generality

attribute [local instance] LieRing.ofAssociativeRing

variable {G}

/-- The trivial representation: the unit module is a formal representation of every subgroup, for
instance of the disconnected group `{1, -1}`. -/
theorem isFormalRep_unit_zpowers_neg_one :
    IsFormalRep (Subgroup.zpowers (-1 : GL (Fin 1) ℂ))
      (TopologicallyFreeLieModule.unit ℂ (lieAlgebra (Subgroup.zpowers (-1 : GL (Fin 1) ℂ)))) :=
  isFormalRep_unit _

end Generality

section Linear

variable {G}

/-- A series of scalars multiplies a morphism by the Cauchy product: the coefficient of `ħ ^ k`
of `s • f` is the sum of the `sᵢ • fⱼ` over `i + j = k`. -/
theorem smul_hom_coeff {V W : (IsFormalRep G).FullSubcategory} (s : PowerSeries ℂ) (f : V ⟶ W)
    (k : ℕ) :
    (s • f).hom.1 k = ∑ p ∈ Finset.antidiagonal k, PowerSeries.coeff p.1 s • f.hom.1 p.2 := by
  change (s • f.hom).1 k = _
  rw [TopologicallyFreeLieModule.smul_val, FormalHom.comp_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [FormalHom.ofSeries_apply, PowerSeries.coeff_map]
  ext v
  simp [Algebra.algebraMap_eq_smul_one]

/-- The series `ħ` multiplies a morphism by shifting its coefficients: the coefficient of
`ħ ^ (k + 1)` of `ħ • f` is the coefficient of `ħ ^ k` of `f`. -/
theorem X_smul_hom_coeff_succ {V W : (IsFormalRep G).FullSubcategory} (f : V ⟶ W) (k : ℕ) :
    ((PowerSeries.X : PowerSeries ℂ) • f).hom.1 (k + 1) = f.hom.1 k := by
  rw [smul_hom_coeff, Finset.sum_eq_single (1, k)]
  · rw [PowerSeries.coeff_one_X, one_smul]
  · rintro ⟨i, j⟩ _ hne
    have hi : i ≠ 1 := fun h => hne (by
      subst h
      rename_i hmem
      rw [Finset.mem_antidiagonal] at hmem
      exact Prod.ext rfl (by omega))
    rw [PowerSeries.coeff_X, if_neg hi, zero_smul]
  · intro h
    exact absurd (Finset.mem_antidiagonal.2 (by omega)) h

/-- The morphism `ħ • f` has no constant term. -/
theorem X_smul_hom_coeff_zero {V W : (IsFormalRep G).FullSubcategory} (f : V ⟶ W) :
    ((PowerSeries.X : PowerSeries ℂ) • f).hom.1 0 = 0 := by
  rw [smul_hom_coeff, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    PowerSeries.coeff_zero_X, zero_smul]

/-- A constant series multiplies each coefficient of a morphism. -/
theorem C_smul_hom_coeff {V W : (IsFormalRep G).FullSubcategory} (c : ℂ) (f : V ⟶ W) (k : ℕ) :
    ((PowerSeries.C c : PowerSeries ℂ) • f).hom.1 k = c • f.hom.1 k := by
  rw [smul_hom_coeff, Finset.sum_eq_single (0, k)]
  · rw [PowerSeries.coeff_zero_C]
  · rintro ⟨i, j⟩ _ hne
    have hi : i ≠ 0 := fun h => hne (by
      subst h
      rename_i hmem
      rw [Finset.mem_antidiagonal] at hmem
      exact Prod.ext rfl (by omega))
    rw [PowerSeries.coeff_C, if_neg hi, zero_smul]
  · intro h
    exact absurd (Finset.mem_antidiagonal.2 (by omega)) h

/-- The coefficient of `ħ ^ k` of the multiple `s • 𝟙` of an identity morphism is the
multiplication by the coefficient of `ħ ^ k` of `s`. -/
theorem smul_id_hom_coeff (V : (IsFormalRep G).FullSubcategory) (s : PowerSeries ℂ) (k : ℕ) :
    (s • 𝟙 V).hom.1 k = PowerSeries.coeff k s • LinearMap.id := by
  rw [smul_hom_coeff, Finset.sum_eq_single (k, 0)]
  · rfl
  · rintro ⟨i, j⟩ _ hne
    have hj : j ≠ 0 := fun h => hne (by
      subst h
      rename_i hmem
      rw [Finset.mem_antidiagonal] at hmem
      exact Prod.ext (by omega) rfl)
    change PowerSeries.coeff i s • FormalHom.const LinearMap.id j = 0
    rw [FormalHom.const_of_ne _ hj, smul_zero]
  · intro h
    exact absurd (Finset.mem_antidiagonal.2 (by omega)) h

/-- The series of scalars act faithfully: on an object that is not zero, a series `s` with
`s • 𝟙 = 0` is `0`.  In particular `ħ • 𝟙` is not zero: the category is linear over `ℂ⟦ħ⟧`, not
only over `ℂ`. -/
theorem smul_id_eq_zero_iff (V : (IsFormalRep G).FullSubcategory) [Nontrivial V.obj.V]
    (s : PowerSeries ℂ) :
    s • 𝟙 V = 0 ↔ s = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  ext k
  have h1 := smul_id_hom_coeff V s k
  rw [h] at h1
  obtain ⟨v, hv⟩ := exists_ne (0 : V.obj.V)
  have h2 := LinearMap.congr_fun h1 v
  rw [LinearMap.smul_apply, LinearMap.id_apply] at h2
  rw [map_zero]
  by_contra hne
  exact hv ((smul_eq_zero.1 h2.symm).resolve_left hne)

/-- The endomorphisms of an object of rank one, for instance of the unit object `ℂ⟦ħ⟧`, are
the series of scalars: every endomorphism is `s • 𝟙` for a unique series `s`. -/
theorem existsUnique_eq_smul_id (U : (IsFormalRep G).FullSubcategory)
    (hU : Module.finrank ℂ U.obj.V = 1)
    (f : U ⟶ U) : ∃! s : PowerSeries ℂ, f = s • 𝟙 U := by
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 hU
  choose c hc using fun k => hspan (f.hom.1 k v)
  have hf : ∀ k, f.hom.1 k = c k • LinearMap.id := fun k => by
    ext w
    obtain ⟨a, rfl⟩ := hspan w
    rw [map_smul, ← hc k, LinearMap.smul_apply, LinearMap.id_apply, smul_comm]
  refine ⟨PowerSeries.mk c, ?_, fun s hs => ?_⟩
  · apply ObjectProperty.hom_ext
    apply Subtype.ext
    funext k
    rw [smul_id_hom_coeff, PowerSeries.coeff_mk, hf k]
  · ext k
    have h1 := smul_id_hom_coeff U s k
    rw [← hs, hf k] at h1
    have h2 := LinearMap.congr_fun h1 v
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply] at h2
    rw [PowerSeries.coeff_mk]
    exact (smul_left_injective ℂ hv h2).symm

/-- The linear structure is that of the category of topologically free modules, restricted to
the full subcategory: the underlying morphism of `s • f` is the multiple `s • f.hom` there. -/
theorem smul_hom {V W : (IsFormalRep G).FullSubcategory} (s : PowerSeries ℂ) (f : V ⟶ W) :
    (s • f).hom = s • f.hom :=
  rfl

/-- A multiple `s • 𝟙` of the identity of an object that is not zero is an isomorphism exactly
when the constant term of `s` is not zero: the scalars of the category are the power series. -/
theorem isIso_smul_id_iff (V : (IsFormalRep G).FullSubcategory) [Nontrivial V.obj.V]
    (s : PowerSeries ℂ) :
    IsIso (s • 𝟙 V) ↔ PowerSeries.constantCoeff s ≠ 0 := by
  constructor
  · intro h hs
    have h1 : s • inv (s • 𝟙 V) = 𝟙 V := by
      rw [← Category.id_comp (inv (s • 𝟙 V)), ← Linear.smul_comp, IsIso.hom_inv_id]
    have h2 := smul_hom_coeff s (inv (s • 𝟙 V)) 0
    rw [h1, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hs, zero_smul] at h2
    have h3 := smul_id_hom_coeff V 1 0
    rw [one_smul, PowerSeries.coeff_zero_one, one_smul] at h3
    obtain ⟨v, hv⟩ := exists_ne (0 : V.obj.V)
    exact hv (LinearMap.congr_fun (h3.symm.trans h2) v)
  · intro hs
    obtain ⟨u, rfl⟩ : IsUnit s :=
      PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hs)
    refine ⟨⟨(↑u⁻¹ : PowerSeries ℂ) • 𝟙 V, ?_, ?_⟩⟩
    · rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, Units.mul_inv,
        one_smul]
    · rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, Units.inv_mul,
        one_smul]

/-- The series `ħ` is not invertible on an object that is not zero: the category is linear over
the power series and not over the Laurent series. -/
theorem not_isIso_X_smul_id (V : (IsFormalRep G).FullSubcategory) [Nontrivial V.obj.V] :
    ¬ IsIso ((PowerSeries.X : PowerSeries ℂ) • 𝟙 V) := by
  rw [isIso_smul_id_iff, PowerSeries.constantCoeff_X]
  exact fun h => h rfl

/-- A concrete object that is not zero: the standard representation of `GL n ℂ`, `n` not empty,
is an object of rank `n` on which `ħ` is not invertible and acts injectively. -/
theorem exists_finrank_eq_card_not_isIso_X_smul [Nonempty n] :
    ∃ S : (IsFormalRep (⊤ : Subgroup (GL n ℂ))).FullSubcategory,
      Module.finrank ℂ S.obj.V = Fintype.card n ∧
        ¬ IsIso ((PowerSeries.X : PowerSeries ℂ) • 𝟙 S) ∧
          ∀ s : PowerSeries ℂ, s • 𝟙 S = 0 ↔ s = 0 := by
  let S := standard (⊤ : Subgroup (GL n ℂ))
  have : Nontrivial S.obj.V := inferInstanceAs (Nontrivial (n → ℂ))
  exact ⟨S, Module.finrank_pi ℂ, not_isIso_X_smul_id S, smul_id_eq_zero_iff S⟩

/-- Setting `ħ = 0` gives back the maps of the constant terms: a morphism has no constant term
exactly when it is `ħ` times a morphism. -/
theorem hom_coeff_zero_eq_zero_iff {V W : (IsFormalRep G).FullSubcategory} (f : V ⟶ W) :
    f.hom.1 0 = 0 ↔ ∃ g : V ⟶ W, f = (PowerSeries.X : PowerSeries ℂ) • g := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := exists_hom_of_coeff_comm V W (fun k => f.hom.1 (k + 1))
      fun A k => hom_coeff_comm f A (k + 1)
    refine ⟨g, ObjectProperty.hom_ext _ (Subtype.ext (funext fun k => ?_))⟩
    rcases k with _ | k
    · rw [X_smul_hom_coeff_zero, h]
    · rw [X_smul_hom_coeff_succ, hg]
  · rintro ⟨g, rfl⟩
    exact X_smul_hom_coeff_zero g

end Linear

section Existence

attribute [local instance] LieRing.ofAssociativeRing

/-- **The Drinfeld category exists for every Drinfeld associator.**  For a subgroup `G` of
`GL n ℂ` and a Drinfeld associator `Φ` of
its Lie algebra with the tensor `t`, the formal representations of `G` have a braided monoidal
structure that is the one of the Drinfeld category of `(G, t, Φ)`. -/
theorem exists_isDrinfeldCategory_of_isDrinfeldAssociator
    {t : lieAlgebra G ⊗[ℂ] lieAlgebra G}
    {Φ : PowerSeries (⨂[ℂ] (_ : Fin 3), UniversalEnvelopingAlgebra ℂ (lieAlgebra G))}
    (h : LieAlgebra.IsDrinfeldAssociator ℂ (lieAlgebra G) t Φ) :
    ∃ (mD : MonoidalCategory (IsFormalRep G).FullSubcategory)
      (bD : @BraidedCategory (IsFormalRep G).FullSubcategory _ mD),
      @TopologicallyFreeLieModule.IsDrinfeldCategory _ _ _ _ _ (IsFormalRep G) _ t Φ mD bD :=
  TopologicallyFreeLieModule.DrinfeldCategorySanity.exists_isDrinfeldCategory
    (isFormalRep_unit G) (isFormalRep_tensorObj G) h

/-- **The Drinfeld category of the Knizhnik–Zamolodchikov associator.**  For a group
and every symmetric invariant tensor `t` on its Lie algebra, the series
`Φ_KZ(ħ t₁₂, ħ t₂₃)` is one choice of the associator. -/
theorem exists_isDrinfeldCategory
    (t : lieAlgebra G ⊗[ℂ] lieAlgebra G) (ht : LieAlgebra.IsSymmInvariantTensor ℂ t) :
    ∃ (mD : MonoidalCategory (IsFormalRep G).FullSubcategory)
      (bD : @BraidedCategory (IsFormalRep G).FullSubcategory _ mD),
      @TopologicallyFreeLieModule.IsDrinfeldCategory _ _ _ _ _ (IsFormalRep G) _ t (LieAlgebra.kzAssociator (lieAlgebra G) t) mD bD :=
  exists_isDrinfeldCategory_of_isDrinfeldAssociator G
    (LieAlgebra.isDrinfeldAssociator_kzAssociator ht)

/-- The datum of the source given back: a Drinfeld associator `φ(A, B)` in two free variables
with parameter `1`, group-like with the pentagon and hexagon relations, has the Drinfeld category
in which the constraint is the action of `φ(ħ t₁₂, ħ t₂₃)`. -/
theorem exists_isDrinfeldCategory_eval
    {φ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (hφ : Associator.IsDrinfeldAssociator (1 : ℂ) φ)
    (t : lieAlgebra G ⊗[ℂ] lieAlgebra G) (ht : LieAlgebra.IsSymmInvariantTensor ℂ t) :
    ∃ (mD : MonoidalCategory (IsFormalRep G).FullSubcategory)
      (bD : @BraidedCategory (IsFormalRep G).FullSubcategory _ mD),
      @TopologicallyFreeLieModule.IsDrinfeldCategory _ _ _ _ _ (IsFormalRep G) _ t (Associator.eval φ
        (UniversalEnvelopingAlgebra.legPair ℂ (lieAlgebra G) 3 0 1 t)
        (UniversalEnvelopingAlgebra.legPair ℂ (lieAlgebra G) 3 1 2 t)) mD bD := by
  refine exists_isDrinfeldCategory_of_isDrinfeldAssociator G
    ((hφ.isAlgAssociator_eval ht).isDrinfeldAssociator ht ?_ ?_)
  · rw [Associator.coeff_eval, Associator.DrinfeldSanity.component_one_of_isDrinfeldAssociator hφ, map_zero]
  · rw [Associator.coeff_eval, Associator.DrinfeldSanity.component_two_of_isDrinfeldAssociator hφ]
    simp [Algebra.smul_def]

/-- The tensor of the statement of the Kohno–Drinfeld theorem: for a symmetric invariant form `κ`
with Casimir tensor `t`, the tensor `2 t` is symmetric and invariant. -/
theorem isSymmInvariantTensor_two_nsmul_casimirTensor (κ : LinearMap.BilinForm ℂ (lieAlgebra G))
    (hs : κ.IsSymm) (hinv : κ.lieInvariant (lieAlgebra G)) :
    LieAlgebra.IsSymmInvariantTensor ℂ (2 • LieAlgebra.casimirTensor κ) := by
  obtain ⟨h1, h2⟩ := LieAlgebra.isSymmInvariantTensor_casimirTensor κ hs hinv
  exact ⟨by rw [map_nsmul, h1], fun x => by rw [lie_nsmul, h2 x, smul_zero]⟩

/-- The Drinfeld category of the statement of the Kohno–Drinfeld theorem exists: for a
group `G` and a symmetric invariant form `κ` on its Lie algebra with Casimir tensor
`t`, the formal representations of `G` have the braided monoidal structure of the Drinfeld
category of the tensor `2 t`. -/
theorem exists_isDrinfeldCategory_two_nsmul_casimirTensor
    (κ : LinearMap.BilinForm ℂ (lieAlgebra G)) (hs : κ.IsSymm)
    (hinv : κ.lieInvariant (lieAlgebra G)) :
    ∃ (mD : MonoidalCategory (IsFormalRep G).FullSubcategory)
      (bD : @BraidedCategory (IsFormalRep G).FullSubcategory _ mD),
      @TopologicallyFreeLieModule.IsDrinfeldCategory _ _ _ _ _ (IsFormalRep G) _ (2 • LieAlgebra.casimirTensor κ)
        (LieAlgebra.kzAssociator (lieAlgebra G) (2 • LieAlgebra.casimirTensor κ)) mD bD :=
  exists_isDrinfeldCategory G _
    (isSymmInvariantTensor_two_nsmul_casimirTensor G κ hs hinv)

/-- The Drinfeld category of a subgroup of `GL n ℂ` for the trace form
`⟨x, y⟩ = tr (x y)` exists. -/
theorem exists_isDrinfeldCategory_traceForm
  :
    ∃ (mD : MonoidalCategory (IsFormalRep G).FullSubcategory)
      (bD : @BraidedCategory (IsFormalRep G).FullSubcategory _ mD),
      @TopologicallyFreeLieModule.IsDrinfeldCategory _ _ _ _ _ (IsFormalRep G) _ (2 • LieAlgebra.casimirTensor (traceForm G))
        (LieAlgebra.kzAssociator (lieAlgebra G) (2 • LieAlgebra.casimirTensor (traceForm G)))
        mD bD := by
  refine exists_isDrinfeldCategory_two_nsmul_casimirTensor G (traceForm G)
    ⟨fun x y => ?_⟩ fun x y z => ?_
  · rw [traceForm_apply, traceForm_apply, Matrix.trace_mul_comm]
  · rw [traceForm_apply, traceForm_apply, LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket,
      Ring.lie_def, Ring.lie_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.trace_sub, neg_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.trace_mul_cycle x.1 y.1 z.1, Matrix.trace_mul_cycle z.1 x.1 y.1]

/-- An example of the source's kind: the Drinfeld category of the group `GL n ℂ` for the trace form `⟨x, y⟩ = tr (x y)` exists.  On the
standard representation its associativity constraint and its braiding are computed below. -/
theorem exists_isDrinfeldCategory_traceForm_top :
    ∃ (mD : MonoidalCategory (IsFormalRep (⊤ : Subgroup (GL n ℂ))).FullSubcategory)
      (bD : @BraidedCategory (IsFormalRep (⊤ : Subgroup (GL n ℂ))).FullSubcategory _ mD),
      @TopologicallyFreeLieModule.IsDrinfeldCategory _ _ _ _ _
        (IsFormalRep (⊤ : Subgroup (GL n ℂ))) _
        (2 • LieAlgebra.casimirTensor (traceForm (⊤ : Subgroup (GL n ℂ))))
        (LieAlgebra.kzAssociator (lieAlgebra (⊤ : Subgroup (GL n ℂ)))
          (2 • LieAlgebra.casimirTensor (traceForm (⊤ : Subgroup (GL n ℂ))))) mD bD :=
  exists_isDrinfeldCategory_traceForm ⊤

/-- A tensor that is not symmetric gives no Drinfeld category, whatever the series. -/
theorem not_isDrinfeldCategory_of_comm_ne (t : lieAlgebra G ⊗[ℂ] lieAlgebra G)
    (ht : TensorProduct.comm ℂ (lieAlgebra G) (lieAlgebra G) t ≠ t)
    (Φ : PowerSeries (⨂[ℂ] (_ : Fin 3), UniversalEnvelopingAlgebra ℂ (lieAlgebra G)))
    [mD : MonoidalCategory (IsFormalRep G).FullSubcategory]
    [bD : BraidedCategory (IsFormalRep G).FullSubcategory] : ¬ TopologicallyFreeLieModule.IsDrinfeldCategory (IsFormalRep G) t Φ :=
  fun ⟨hΦ, _⟩ => ht hΦ.symmInvariant.1

/-- A tensor that is not invariant gives no Drinfeld category, whatever the series. -/
theorem not_isDrinfeldCategory_of_lie_ne_zero (t : lieAlgebra G ⊗[ℂ] lieAlgebra G)
    (x : lieAlgebra G) (ht : ⁅x, t⁆ ≠ 0)
    (Φ : PowerSeries (⨂[ℂ] (_ : Fin 3), UniversalEnvelopingAlgebra ℂ (lieAlgebra G)))
    [mD : MonoidalCategory (IsFormalRep G).FullSubcategory]
    [bD : BraidedCategory (IsFormalRep G).FullSubcategory] : ¬ TopologicallyFreeLieModule.IsDrinfeldCategory (IsFormalRep G) t Φ :=
  fun ⟨hΦ, _⟩ => ht (hΦ.symmInvariant.2 x)

/-- The series `0`, which is not invertible, gives no Drinfeld category: no constraint is put in
the place of a series that has no action as an isomorphism. -/
theorem not_isDrinfeldCategory_zero_series (t : lieAlgebra G ⊗[ℂ] lieAlgebra G)
    [mD : MonoidalCategory (IsFormalRep G).FullSubcategory]
    [bD : BraidedCategory (IsFormalRep G).FullSubcategory] : ¬ TopologicallyFreeLieModule.IsDrinfeldCategory (IsFormalRep G) t 0 :=
  fun ⟨hΦ, _⟩ => LieAlgebra.not_isDrinfeldAssociator_zero t hΦ

/-- The series `1` gives no Drinfeld category of `GL 2 ℂ` for twice the Casimir tensor of the
trace form: an associator of this tensor has the term `ħ² / 6` times a difference of two cyclic
permutations on the cube of the standard representation, and `1` has none. -/
theorem not_isDrinfeldCategory_one_traceForm_top
    [mD : MonoidalCategory (IsFormalRep (⊤ : Subgroup (GL (Fin 2) ℂ))).FullSubcategory]
    [bD : BraidedCategory (IsFormalRep (⊤ : Subgroup (GL (Fin 2) ℂ))).FullSubcategory] :
    ¬ TopologicallyFreeLieModule.IsDrinfeldCategory (IsFormalRep (⊤ : Subgroup (GL (Fin 2) ℂ)))
      (2 • LieAlgebra.casimirTensor (traceForm (⊤ : Subgroup (GL (Fin 2) ℂ)))) 1 := by
  rintro ⟨hΦ, _⟩
  let X := TopologicallyFreeLieModule.ofLieHom
    (standardAction (⊤ : Subgroup (GL (Fin 2) ℂ)))
  let u : Fin 2 → ℂ := Pi.single 0 1
  let w : Fin 2 → ℂ := Pi.single 1 1
  have h1 := associator_hom_val_two_apply_of_isDrinfeldAssociator X
    (LinearEquiv.refl ℂ (Fin 2 → ℂ)) rfl (traceForm_apply _)
    (constantCoeff_ofLieHom_standardAction_apply _) 2 hΦ u u w
  have h0 := TopologicallyFreeLieModule.associator_hom_val_apply_of_isDrinfeldAssociator X X X
    hΦ 2 ((u ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] w)
  rw [map_one, PowerSeries.coeff_one, if_neg (by decide)] at h0
  have hz : (((2 : ℕ) : ℂ) ^ 2 / 24) • (w ⊗ₜ[ℂ] (u ⊗ₜ[ℂ] u) - u ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] u)) =
      (0 : (Fin 2 → ℂ) ⊗[ℂ] ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ))) := h1.symm.trans h0
  have hc : ((2 : ℕ) : ℂ) ^ 2 / 24 ≠ 0 := by norm_num
  have h2 := congrArg (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (LinearMap.proj 1)
    (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (LinearMap.proj 0) (LinearMap.proj 0)))
    ((smul_eq_zero.1 hz).resolve_left hc)
  simp [u, w] at h2

/-- An example: for the tensor `0` the Drinfeld category of a group exists.  It
is the category of formal representations with the tensor product of representations, the
reassociation of tensor products as associativity constraint and the flip as braiding. -/
theorem exists_isDrinfeldCategory_zero
  :
    ∃ (mD : MonoidalCategory (IsFormalRep G).FullSubcategory)
      (bD : @BraidedCategory (IsFormalRep G).FullSubcategory _ mD),
      @TopologicallyFreeLieModule.IsDrinfeldCategory _ _ _ _ _ (IsFormalRep G) _ 0 1 mD bD :=
  exists_isDrinfeldCategory_of_isDrinfeldAssociator G
    LieAlgebra.isDrinfeldAssociator_zero_one

/-- In an abelian Lie algebra every tensor is invariant. -/
theorem lie_tensor_eq_zero_of_isLieAbelian [IsLieAbelian (lieAlgebra G)]
    (x : lieAlgebra G) (t : lieAlgebra G ⊗[ℂ] lieAlgebra G) : ⁅x, t⁆ = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => exact lie_zero x
  | tmul a b =>
    rw [TensorProduct.LieModule.lie_tmul_right, trivial_lie_zero, trivial_lie_zero,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  | add a b ha hb => rw [lie_add, ha, hb, add_zero]

/-- An example of the source's kind: for a group with an abelian Lie algebra,
for instance a torus, and every symmetric tensor `t`, the Drinfeld category exists.  The
series `1` is an associator of an abelian Lie algebra, so that the associativity constraint is the
reassociation of tensor products; the braiding is the flip after `exp (ħ t / 2)`. -/
theorem exists_isDrinfeldCategory_of_isLieAbelian [IsLieAbelian (lieAlgebra G)]
    (t : lieAlgebra G ⊗[ℂ] lieAlgebra G)
    (ht : TensorProduct.comm ℂ (lieAlgebra G) (lieAlgebra G) t = t) :
    ∃ (mD : MonoidalCategory (IsFormalRep G).FullSubcategory)
      (bD : @BraidedCategory (IsFormalRep G).FullSubcategory _ mD),
      @TopologicallyFreeLieModule.IsDrinfeldCategory _ _ _ _ _ (IsFormalRep G) _ t 1 mD bD :=
  exists_isDrinfeldCategory_of_isDrinfeldAssociator G
    (LieAlgebra.isDrinfeldAssociator_one_of_isLieAbelian ht)

/-- The Lie algebra of a group of `1 × 1` matrices is abelian. -/
theorem isLieAbelian_lieAlgebra_fin_one (T : Subgroup (GL (Fin 1) ℂ)) :
    IsLieAbelian (lieAlgebra T) := by
  refine ⟨fun x y => Subtype.ext ?_⟩
  rw [LieSubalgebra.coe_bracket]
  ext i j
  fin_cases i
  fin_cases j
  simp [Ring.lie_def, Matrix.mul_apply, mul_comm]

/-- An example of the source's kind: the Drinfeld category of the group `GL 1 ℂ`, the torus of
rank one, exists for every symmetric tensor on its Lie algebra, in particular for twice the
Casimir tensor of a symmetric form, as in the Kohno–Drinfeld theorem. -/
theorem exists_isDrinfeldCategory_fin_one
    (κ : LinearMap.BilinForm ℂ (lieAlgebra (⊤ : Subgroup (GL (Fin 1) ℂ)))) (hs : κ.IsSymm) :
    ∃ (mD : MonoidalCategory (IsFormalRep (⊤ : Subgroup (GL (Fin 1) ℂ))).FullSubcategory)
      (bD : @BraidedCategory (IsFormalRep (⊤ : Subgroup (GL (Fin 1) ℂ))).FullSubcategory _ mD),
      @TopologicallyFreeLieModule.IsDrinfeldCategory _ _ _ _ _
        (IsFormalRep (⊤ : Subgroup (GL (Fin 1) ℂ))) _ (2 • LieAlgebra.casimirTensor κ) 1 mD bD :=
  haveI := isLieAbelian_lieAlgebra_fin_one (⊤ : Subgroup (GL (Fin 1) ℂ))
  exists_isDrinfeldCategory_of_isLieAbelian ⊤ _
    (by rw [map_nsmul, LieAlgebra.comm_casimirTensor κ hs])

end Existence

section Consequences

variable {G}
variable {t : lieAlgebra G ⊗[ℂ] lieAlgebra G}
  {Φ : PowerSeries (⨂[ℂ] (_ : Fin 3), UniversalEnvelopingAlgebra ℂ (lieAlgebra G))}

/-- In the Drinfeld category the unit object is the module `ℂ⟦ħ⟧` with the zero action. -/
theorem isDrinfeldCategory_tensorUnit_obj [mD : MonoidalCategory (IsFormalRep G).FullSubcategory]
    [bD : BraidedCategory (IsFormalRep G).FullSubcategory] (h : TopologicallyFreeLieModule.IsDrinfeldCategory (IsFormalRep G) t Φ) :
    (𝟙_ (IsFormalRep G).FullSubcategory).obj = TopologicallyFreeLieModule.unit ℂ (lieAlgebra G) :=
  let ⟨_, _, _, hM, _⟩ := h
  congrArg (fun S : MonoidalCategoryStruct (IsFormalRep G).FullSubcategory => S.tensorUnit.obj)
    hM

/-- In the Drinfeld category the tensor product of two objects is the tensor product of the
underlying modules, on which the Lie algebra acts by `x ⊗ 1 + 1 ⊗ x`. -/
theorem isDrinfeldCategory_tensorObj_obj [mD : MonoidalCategory (IsFormalRep G).FullSubcategory]
    [bD : BraidedCategory (IsFormalRep G).FullSubcategory] (h : TopologicallyFreeLieModule.IsDrinfeldCategory (IsFormalRep G) t Φ)
    (V W : (IsFormalRep G).FullSubcategory) :
    (V ⊗ W).obj = TopologicallyFreeLieModule.tensorObj V.obj W.obj :=
  let ⟨_, _, _, hM, _⟩ := h
  congrArg (fun S : MonoidalCategoryStruct (IsFormalRep G).FullSubcategory =>
    (S.tensorObj V W).obj) hM

/-- In the Drinfeld category the associativity constraint is the reassociation of the tensor
product followed by the action of the series `Φ` itself: no default value enters. -/
theorem isDrinfeldCategory_associator_hom [mD : MonoidalCategory (IsFormalRep G).FullSubcategory]
    [bD : BraidedCategory (IsFormalRep G).FullSubcategory] (h : TopologicallyFreeLieModule.IsDrinfeldCategory (IsFormalRep G) t Φ)
    (U V W : (IsFormalRep G).FullSubcategory) :
    HEq (α_ U V W).hom.hom.1
      (FormalHom.comp
        (FormalHom.ofSeries (TopologicallyFreeLieModule.actSeries₃ U.obj V.obj W.obj
          Φ))
        (FormalHom.const (TensorProduct.assoc ℂ U.obj.V V.obj.V W.obj.V).toLinearMap)) := by
  obtain ⟨ht, _, _, hM, _⟩ := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := mD
  cases hM
  change HEq (TopologicallyFreeLieModule.assocSeries _ U.obj V.obj W.obj) _
  rw [TopologicallyFreeLieModule.assocSeries, TopologicallyFreeLieModule.assocUnit_of_isUnit
    ht.isUnit ht.invariant]

/-- In the Drinfeld category the braiding is the action of `exp (ħ t / 2)` followed by the flip
of the two factors: no default value enters. -/
theorem isDrinfeldCategory_braiding_hom [mD : MonoidalCategory (IsFormalRep G).FullSubcategory]
    [bD : BraidedCategory (IsFormalRep G).FullSubcategory] (h : TopologicallyFreeLieModule.IsDrinfeldCategory (IsFormalRep G) t Φ)
    (V W : (IsFormalRep G).FullSubcategory) :
    HEq (β_ V W).hom.hom.1
      (FormalHom.comp (FormalHom.const (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap)
        (FormalHom.ofSeries (TopologicallyFreeLieModule.actSeries₂ V.obj W.obj
          (UniversalEnvelopingAlgebra.expHalf ℂ (lieAlgebra G) t)))) := by
  obtain ⟨ht, _, _, hM, hB⟩ := h
  have hb : TopologicallyFreeLieModule.braidTensor t = t := if_pos ht.symmInvariant.2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := mD
  cases hM
  have h2 := eq_of_heq (hB V W)
  rw [h2]
  change HEq (FormalHom.comp (FormalHom.const (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap)
    (FormalHom.ofSeries (TopologicallyFreeLieModule.actSeries₂ V.obj W.obj
      (UniversalEnvelopingAlgebra.expHalf ℂ (lieAlgebra G)
        (TopologicallyFreeLieModule.braidTensor t))))) _
  rw [hb]

/-- The Drinfeld category structure is unique: two braided monoidal structures on the formal
representations that are both the structure of the Drinfeld category of `(G, t, Φ)` are equal. -/
theorem isDrinfeldCategory_unique_formalRep {mD mD' : MonoidalCategory (IsFormalRep G).FullSubcategory}
    {bD : @BraidedCategory (IsFormalRep G).FullSubcategory _ mD}
    {bD' : @BraidedCategory (IsFormalRep G).FullSubcategory _ mD'}
    (h : @TopologicallyFreeLieModule.IsDrinfeldCategory _ _ _ _ _ (IsFormalRep G) _ t Φ mD bD)
    (h' : @TopologicallyFreeLieModule.IsDrinfeldCategory _ _ _ _ _ (IsFormalRep G) _ t Φ mD' bD') :
    mD = mD' ∧ HEq bD bD' :=
  TopologicallyFreeLieModule.DrinfeldCategorySanity.unique h h'

end Consequences

section Values

open Matrix

variable {G}

/-- Modulo `ħ` the associativity constraint of the Drinfeld category is the reassociation of the
tensor product, for every associator. -/
theorem associator_coeff_zero {t : lieAlgebra G ⊗[ℂ] lieAlgebra G}
    {Φ : PowerSeries (⨂[ℂ] (_ : Fin 3), UniversalEnvelopingAlgebra ℂ (lieAlgebra G))}
    (h : LieAlgebra.IsDrinfeldAssociator ℂ (lieAlgebra G) t Φ)
    (U V W : (IsFormalRep G).FullSubcategory) (z : (U.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] W.obj.V) :
    ((TopologicallyFreeLieModule.IsDrinfeldCategory.monoidalStruct (isFormalRep_unit G)
      (isFormalRep_tensorObj G) Φ).associator
        U V W).hom.hom.1 0 z =
      TensorProduct.assoc ℂ U.obj.V V.obj.V W.obj.V z := by
  refine (TopologicallyFreeLieModule.associator_hom_val_apply_of_isDrinfeldAssociator
    U.obj V.obj W.obj h 0 z).trans ?_
  rw [TopologicallyFreeLieModule.coeff_zero_actSeries₃_of_coeff_zero U.obj V.obj W.obj
    h.coeff_zero]
  rfl

/-- The associativity constraint of the Drinfeld category has no term of degree one in `ħ`, for
every associator. -/
theorem associator_coeff_one {t : lieAlgebra G ⊗[ℂ] lieAlgebra G}
    {Φ : PowerSeries (⨂[ℂ] (_ : Fin 3), UniversalEnvelopingAlgebra ℂ (lieAlgebra G))}
    (h : LieAlgebra.IsDrinfeldAssociator ℂ (lieAlgebra G) t Φ)
    (U V W : (IsFormalRep G).FullSubcategory) (z : (U.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] W.obj.V) :
    ((TopologicallyFreeLieModule.IsDrinfeldCategory.monoidalStruct (isFormalRep_unit G)
      (isFormalRep_tensorObj G) Φ).associator
        U V W).hom.hom.1 1 z = 0 := by
  refine (TopologicallyFreeLieModule.associator_hom_val_apply_of_isDrinfeldAssociator
    U.obj V.obj W.obj h 1 z).trans ?_
  rw [TopologicallyFreeLieModule.coeff_one_actSeries₃_of_coeff U.obj V.obj W.obj
    h.coeff_zero h.coeff_one]
  rfl

/-- The commutator of two sums of operators on a triple tensor product, the first acting on the
first two factors and the second on the last two. -/
theorem commutator_sum_apply {ι : Type*} [Fintype ι] {L M N : Type*} [AddCommGroup L]
    [Module ℂ L] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] (c : ℂ)
    (P Q : Module.End ℂ (L ⊗[ℂ] (M ⊗[ℂ] N))) (p : ι → Module.End ℂ L)
    (q q' : ι → Module.End ℂ M) (r : ι → Module.End ℂ N)
    (hP : P = ∑ i, TensorProduct.map (p i) ((q i).rTensor N))
    (hQ : Q = ∑ j, (TensorProduct.map (q' j) (r j)).lTensor L) (u : L) (v : M) (w : N) :
    (c • (P * Q - Q * P)) (u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w)) =
      c • ∑ i, ∑ j, p i u ⊗ₜ[ℂ] ((q i (q' j v) - q' j (q i v)) ⊗ₜ[ℂ] r j w) := by
  subst hP hQ
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
    LinearMap.sum_apply, map_sum, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
    LinearMap.rTensor_tmul]
  congr 1
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← TensorProduct.tmul_sub, ← TensorProduct.sub_tmul]

/-- The term of degree two of the associativity constraint of the Drinfeld category of an
associator of the tensor `t = ∑ i, a i ⊗ b i`, on all objects: the coefficient of `ħ²` sends
`(u ⊗ v) ⊗ w` to `(1 / 24) ∑ i j, a i u ⊗ ([b i, a j] v ⊗ b j w)`.  This is `[t₁₂, t₂₃] / 24`
applied to `u ⊗ (v ⊗ w)`, as in the source. -/
theorem associator_coeff_two (t : lieAlgebra G ⊗[ℂ] lieAlgebra G)
    {Φ : PowerSeries (⨂[ℂ] (_ : Fin 3), UniversalEnvelopingAlgebra ℂ (lieAlgebra G))}
    (h : LieAlgebra.IsDrinfeldAssociator ℂ (lieAlgebra G) t Φ) {ι : Type*} [Fintype ι] (a b : ι → lieAlgebra G)
    (hab : t = ∑ i, a i ⊗ₜ[ℂ] b i) (U V W : (IsFormalRep G).FullSubcategory)
    (u : U.obj.V) (v : V.obj.V) (w : W.obj.V) :
    ((TopologicallyFreeLieModule.IsDrinfeldCategory.monoidalStruct (isFormalRep_unit G)
      (isFormalRep_tensorObj G) Φ).associator
        U V W).hom.hom.1 2
        ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w) =
      (1 / 24 : ℂ) • ∑ i, ∑ j,
        PowerSeries.constantCoeff (U.obj.ρ (a i)) u ⊗ₜ[ℂ]
          ((PowerSeries.constantCoeff (V.obj.ρ (b i))
              (PowerSeries.constantCoeff (V.obj.ρ (a j)) v) -
            PowerSeries.constantCoeff (V.obj.ρ (a j))
              (PowerSeries.constantCoeff (V.obj.ρ (b i)) v)) ⊗ₜ[ℂ]
            PowerSeries.constantCoeff (W.obj.ρ (b j)) w) := by
  have h01 : PowerSeries.constantCoeff (TopologicallyFreeLieModule.act₃ U.obj V.obj W.obj
      (UniversalEnvelopingAlgebra.legPair ℂ (lieAlgebra G) 3 0 1 t)) =
      ∑ i, TensorProduct.map (PowerSeries.constantCoeff (U.obj.ρ (a i)))
        ((PowerSeries.constantCoeff (V.obj.ρ (b i))).rTensor W.obj.V) := by
    rw [hab]
    refine (congrArg (fun x => PowerSeries.constantCoeff
      (TopologicallyFreeLieModule.act₃ U.obj V.obj W.obj x))
      (map_sum (UniversalEnvelopingAlgebra.legPair ℂ (lieAlgebra G) 3 0 1) _ _)).trans ?_
    refine (congrArg PowerSeries.constantCoeff
      (map_sum (TopologicallyFreeLieModule.act₃ U.obj V.obj W.obj) _ _)).trans ?_
    refine (map_sum PowerSeries.constantCoeff _ _).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    exact TopologicallyFreeLieModule.constantCoeff_act₃_legPair_zero_one_tmul U.obj V.obj W.obj
      (a i) (b i)
  have h12 : PowerSeries.constantCoeff (TopologicallyFreeLieModule.act₃ U.obj V.obj W.obj
      (UniversalEnvelopingAlgebra.legPair ℂ (lieAlgebra G) 3 1 2 t)) =
      ∑ j, (TensorProduct.map (PowerSeries.constantCoeff (V.obj.ρ (a j)))
        (PowerSeries.constantCoeff (W.obj.ρ (b j)))).lTensor U.obj.V := by
    rw [hab]
    refine (congrArg (fun x => PowerSeries.constantCoeff
      (TopologicallyFreeLieModule.act₃ U.obj V.obj W.obj x))
      (map_sum (UniversalEnvelopingAlgebra.legPair ℂ (lieAlgebra G) 3 1 2) _ _)).trans ?_
    refine (congrArg PowerSeries.constantCoeff
      (map_sum (TopologicallyFreeLieModule.act₃ U.obj V.obj W.obj) _ _)).trans ?_
    refine (map_sum PowerSeries.constantCoeff _ _).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    exact TopologicallyFreeLieModule.constantCoeff_act₃_legPair_one_two_tmul U.obj V.obj W.obj
      (a j) (b j)
  have key : ((TopologicallyFreeLieModule.IsDrinfeldCategory.monoidalStruct (isFormalRep_unit G)
      (isFormalRep_tensorObj G) Φ).associator
        U V W).hom.hom.1 2
      ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w) =
      PowerSeries.coeff 2 (TopologicallyFreeLieModule.actSeries₃ U.obj V.obj W.obj Φ)
        (u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w)) :=
    TopologicallyFreeLieModule.associator_hom_val_apply_of_isDrinfeldAssociator
      U.obj V.obj W.obj h 2 ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w)
  refine key.trans ((congrArg (fun T : Module.End ℂ (U.obj.V ⊗[ℂ] (V.obj.V ⊗[ℂ] W.obj.V)) =>
    T (u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w))) (TopologicallyFreeLieModule.coeff_two_actSeries₃_of_isDrinfeldAssociator
      U.obj V.obj W.obj h)).trans ?_)
  rw [show algebraMap ℚ ℂ (1 / 24) = 1 / 24 by rw [map_div₀, map_one, map_ofNat]]
  exact commutator_sum_apply (1 / 24) _ _ _ _ _ _ h01 h12 u v w

/-- A value: for the group `GL n ℂ` with the trace form `⟨x, y⟩ = tr (x y)`, with Casimir tensor
`t`, and the standard representation `S = ℂⁿ`, the coefficient of `ħ²` of the associativity
constraint `(S ⊗ S) ⊗ S → S ⊗ (S ⊗ S)` of the Drinfeld category of any
associator of the tensor `2 t` of the Kohno–Drinfeld theorem sends `(u ⊗ v) ⊗ w` to `(w ⊗ (u ⊗ v) - v ⊗ (w ⊗ u)) / 6`.  This is
`[2 t₁₂, 2 t₂₃] / 24` applied to `u ⊗ (v ⊗ w)`, the tensor `t` acting on `S ⊗ S` by the exchange
of the two factors. -/
theorem associator_coeff_two_standard (hG : G = ⊤) (κ : LinearMap.BilinForm ℂ (lieAlgebra G))
    (hκ : ∀ x y : lieAlgebra G, κ x y = Matrix.trace ((x : Matrix n n ℂ) * (y : Matrix n n ℂ)))
    (S : (IsFormalRep G).FullSubcategory) (e : S.obj.V ≃ₗ[ℂ] (n → ℂ))
    (hS : ∀ (A : lieAlgebra G) (v : S.obj.V),
      e (PowerSeries.constantCoeff (S.obj.ρ A) v) = (A : Matrix n n ℂ) *ᵥ e v)
    {Φ : PowerSeries (⨂[ℂ] (_ : Fin 3), UniversalEnvelopingAlgebra ℂ (lieAlgebra G))}
    (hΦ : LieAlgebra.IsDrinfeldAssociator ℂ (lieAlgebra G) (2 • LieAlgebra.casimirTensor κ) Φ)
    (u v w : S.obj.V) :
    ((TopologicallyFreeLieModule.IsDrinfeldCategory.monoidalStruct (isFormalRep_unit G)
      (isFormalRep_tensorObj G) Φ).associator
        S S S).hom.hom.1 2 ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w) =
      (1 / 6 : ℂ) • (w ⊗ₜ[ℂ] (u ⊗ₜ[ℂ] v) - v ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] u)) := by
  have h := associator_hom_val_two_apply_of_isDrinfeldAssociator S.obj e hG hκ hS 2 hΦ u v w
  rw [show ((2 : ℕ) : ℂ) ^ 2 / 24 = 1 / 6 by norm_num] at h
  exact h

/-- Modulo `ħ` the braiding of the Drinfeld category is the exchange of the two factors. -/
theorem braidingHom_coeff_zero (t : lieAlgebra G ⊗[ℂ] lieAlgebra G)
    (V W : (IsFormalRep G).FullSubcategory) (z : V.obj.V ⊗[ℂ] W.obj.V) :
    (TopologicallyFreeLieModule.IsDrinfeldCategory.braidingHom (isFormalRep_tensorObj G) t V W).hom.1 0 z = TensorProduct.comm ℂ V.obj.V W.obj.V z :=
  TopologicallyFreeLieModule.braidHom_val_zero_apply V.obj W.obj _ z

/-- A value: for the group `GL n ℂ` with the trace form `⟨x, y⟩ = tr (x y)`, with Casimir tensor
`t`, and the standard representation `S = ℂⁿ`, the braiding `S ⊗ S → S ⊗ S` of the Drinfeld
category of the tensor `2 t` of the Kohno–Drinfeld theorem is `flip ∘ exp (ħ P)` for the exchange
`P` of the two factors: its coefficient of `ħ ^ N` sends `u ⊗ v` to `v ⊗ u / N!` for even `N` and
to `u ⊗ v / N!` for odd `N`.  So the braiding is `cosh ħ · P + sinh ħ`, with the eigenvalues
`q = exp ħ` on symmetric tensors and `- q⁻¹` on antisymmetric tensors. -/
theorem braidingHom_coeff_standard (hG : G = ⊤) (κ : LinearMap.BilinForm ℂ (lieAlgebra G))
    (hκ : ∀ x y : lieAlgebra G, κ x y = Matrix.trace ((x : Matrix n n ℂ) * (y : Matrix n n ℂ)))
    (S : (IsFormalRep G).FullSubcategory) (e : S.obj.V ≃ₗ[ℂ] (n → ℂ))
    (hS : ∀ (A : lieAlgebra G) (v : S.obj.V),
      e (PowerSeries.constantCoeff (S.obj.ρ A) v) = (A : Matrix n n ℂ) *ᵥ e v)
    (N : ℕ) (u v : S.obj.V) :
    (TopologicallyFreeLieModule.IsDrinfeldCategory.braidingHom (isFormalRep_tensorObj G) (2 • LieAlgebra.casimirTensor κ) S S).hom.1 N
        (u ⊗ₜ[ℂ] v) =
      (N.factorial : ℂ)⁻¹ • (if Even N then v ⊗ₜ[ℂ] u else u ⊗ₜ[ℂ] v) := by
  have h := braidHom_nsmul_casimirTensor_apply S.obj e hG hκ S.property.2.1 hS 2 N u v
  have h2 : ((2 : ℕ) : ℂ) ^ N / (2 ^ N * (N.factorial : ℂ)) = (N.factorial : ℂ)⁻¹ := by
    have hN : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N.factorial_ne_zero
    push_cast
    field_simp
  rw [h2] at h
  exact h

/-- The normalisation of the source: for the group `GL n ℂ` and the Casimir tensor `t` of the
trace form itself, the braiding of the Drinfeld category on the standard representation is
`flip ∘ exp (ħ P / 2)`: its coefficient of `ħ` sends `u ⊗ v` to `u ⊗ v / 2`. -/
theorem braidingHom_coeff_one_standard (hG : G = ⊤) (κ : LinearMap.BilinForm ℂ (lieAlgebra G))
    (hκ : ∀ x y : lieAlgebra G, κ x y = Matrix.trace ((x : Matrix n n ℂ) * (y : Matrix n n ℂ)))
    (S : (IsFormalRep G).FullSubcategory) (e : S.obj.V ≃ₗ[ℂ] (n → ℂ))
    (hS : ∀ (A : lieAlgebra G) (v : S.obj.V),
      e (PowerSeries.constantCoeff (S.obj.ρ A) v) = (A : Matrix n n ℂ) *ᵥ e v)
    (u v : S.obj.V) :
    (TopologicallyFreeLieModule.IsDrinfeldCategory.braidingHom (isFormalRep_tensorObj G) (LieAlgebra.casimirTensor κ) S S).hom.1 1 (u ⊗ₜ[ℂ] v) =
      (1 / 2 : ℂ) • (u ⊗ₜ[ℂ] v) := by
  have h := braidHom_nsmul_casimirTensor_apply S.obj e hG hκ S.property.2.1 hS 1 1 u v
  have h1 : ((1 : ℕ) : ℂ) ^ 1 / (2 ^ 1 * ((Nat.factorial 1 : ℕ) : ℂ)) = 1 / 2 := by norm_num
  rw [one_smul, h1, if_neg Nat.not_even_one] at h
  exact h

/-- Something that fails it: a braided monoidal structure on the formal representations of
`GL n ℂ` that is the Drinfeld category of the tensor `0`, with the flip as braiding, is not the
Drinfeld category of twice the Casimir tensor of the trace form: on the standard representation
the braiding of the latter has the term `ħ` of degree one, and the flip has none. -/
theorem not_isDrinfeldCategory_of_isDrinfeldCategory_zero [Nonempty n] (hG : G = ⊤)
    (κ : LinearMap.BilinForm ℂ (lieAlgebra G))
    (hκ : ∀ x y : lieAlgebra G, κ x y = Matrix.trace ((x : Matrix n n ℂ) * (y : Matrix n n ℂ)))
    [mD : MonoidalCategory (IsFormalRep G).FullSubcategory]
    [bD : BraidedCategory (IsFormalRep G).FullSubcategory]
    {Φ₀ Φ : PowerSeries (⨂[ℂ] (_ : Fin 3), UniversalEnvelopingAlgebra ℂ (lieAlgebra G))}
    (h0 : TopologicallyFreeLieModule.IsDrinfeldCategory (IsFormalRep G) 0 Φ₀) :
    ¬ TopologicallyFreeLieModule.IsDrinfeldCategory (IsFormalRep G) (2 • LieAlgebra.casimirTensor κ) Φ := by
  intro h
  obtain ⟨-, _, _, -, hB⟩ := h
  obtain ⟨-, _, _, -, hB0⟩ := h0
  obtain ⟨S, e, hS⟩ := exists_standard G
  obtain ⟨i⟩ := ‹Nonempty n›
  have hb : TopologicallyFreeLieModule.IsDrinfeldCategory.braidingHom (isFormalRep_tensorObj G) 0 S S =
      TopologicallyFreeLieModule.IsDrinfeldCategory.braidingHom (isFormalRep_tensorObj G) (2 • LieAlgebra.casimirTensor κ) S S :=
    eq_of_heq ((hB0 S S).symm.trans (hB S S))
  have h1 := braidingHom_coeff_standard hG κ hκ S e hS 1 (e.symm (Pi.single i 1))
    (e.symm (Pi.single i 1))
  rw [← hb] at h1
  have h2 : (TopologicallyFreeLieModule.IsDrinfeldCategory.braidingHom (isFormalRep_tensorObj G) 0 S S).hom.1 1
      (e.symm (Pi.single i 1) ⊗ₜ[ℂ] e.symm (Pi.single i 1)) = 0 := by
    change (TopologicallyFreeLieModule.braidHom ℂ (lieAlgebra G) 0 S.obj S.obj).1 1
        (e.symm (Pi.single i 1) ⊗ₜ[ℂ] e.symm (Pi.single i 1)) = 0
    rw [TopologicallyFreeLieModule.braidHom_zero_val]
    rfl
  have h3 : ((Nat.factorial 1 : ℕ) : ℂ)⁻¹ •
      (if Even 1 then e.symm (Pi.single i 1) ⊗ₜ[ℂ] e.symm (Pi.single i 1)
        else e.symm (Pi.single i 1) ⊗ₜ[ℂ] e.symm (Pi.single i 1)) =
      (0 : S.obj.V ⊗[ℂ] S.obj.V) := h1.symm.trans h2
  have h4 := congrArg (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map
    ((LinearMap.proj i : (n → ℂ) →ₗ[ℂ] ℂ) ∘ₗ e.toLinearMap)
    ((LinearMap.proj i : (n → ℂ) →ₗ[ℂ] ℂ) ∘ₗ e.toLinearMap)) h3
  simp at h4

end Values

section Setting

attribute [local instance] LieRing.ofAssociativeRing

/-- **The Drinfeld category of the group inside that of its Lie algebra.**  The category of all
topologically free `𝔤`-modules has a braided monoidal structure with constraint the action of `Φ`
and braiding `flip ∘ exp (ħ t / 2)`; the Drinfeld category of `G` is its restriction to the full
subcategory on the representations of `G`: same tensor product, same constraint, same braiding. -/
theorem exists_restriction_of_isDrinfeldCategory
    {t : lieAlgebra G ⊗[ℂ] lieAlgebra G}
    {Φ : PowerSeries (⨂[ℂ] (_ : Fin 3), UniversalEnvelopingAlgebra ℂ (lieAlgebra G))}
    [mD : MonoidalCategory (IsFormalRep G).FullSubcategory]
    [bD : BraidedCategory (IsFormalRep G).FullSubcategory] (h : TopologicallyFreeLieModule.IsDrinfeldCategory (IsFormalRep G) t Φ) :
    ∃ (M : MonoidalCategory (TopologicallyFreeLieModule ℂ (lieAlgebra G)))
      (B : @BraidedCategory (TopologicallyFreeLieModule ℂ (lieAlgebra G)) _ M),
      TopologicallyFreeLieModule.IsDrinfeldMonoidal ℂ (lieAlgebra G) Φ M ∧
      (∀ X Y, HEq (B.braiding X Y).hom
        (TopologicallyFreeLieModule.braidHom ℂ (lieAlgebra G) t X Y)) ∧
      (∀ V W : (IsFormalRep G).FullSubcategory,
        (V ⊗ W).obj = M.tensorObj V.obj W.obj) ∧
      (∀ U V W : (IsFormalRep G).FullSubcategory,
        HEq (α_ U V W).hom.hom (M.associator U.obj V.obj W.obj).hom) ∧
      ∀ V W : (IsFormalRep G).FullSubcategory,
        HEq (β_ V W).hom.hom (B.braiding V.obj W.obj).hom := by
  obtain ⟨ht, _, _, hMD, hBD⟩ := h
  obtain ⟨M, B, hDM, hB⟩ := ht.braided
  have hi := hDM.invariant
  have hp := hDM.pentagon
  have hc := hDM.map_counitAt
  have hu := hDM.isUnit
  have hM := hDM.struct
  clear hDM
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := M
  cases hM
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := mD
  cases hMD
  refine ⟨_, B, TopologicallyFreeLieModule.IsDrinfeldMonoidal.of_struct hu hi hp hc rfl, hB, fun V W => rfl, fun U V W => HEq.rfl, fun V W => ?_⟩
  refine HEq.trans ?_ (hB V.obj W.obj).symm
  exact heq_of_eq (congrArg (fun f => f.hom) (eq_of_heq (hBD V W)))

/-- **Why the group is connected.**  The group `{1, -1}` has two different rational characters,
the trivial one and the sign, with one differential, zero: the identity of `ℂ` commutes with the
Lie algebra and is not a map of these representations, so that the modules of the Lie algebra,
with the maps commuting with it, are no deformation of the representations of this group. -/
theorem exists_ne_of_isDifferential_zero :
    ∃ R R' : Representation ℂ (Subgroup.zpowers (-1 : GL (Fin 1) ℂ)) ℂ,
      IsRational _ R ∧ IsRational _ R' ∧
      IsDifferential _ R (fun _ => 0) ∧ IsDifferential _ R' (fun _ => 0) ∧
      ∃ g, R g ≠ R' g := by
  have := finite_zpowers_neg_one (n := Fin 1)
  refine ⟨Representation.trivial ℂ _ ℂ, RepresentationSanity.detRep _, isRational_trivial _,
    RepresentationSanity.isRational_detRep _, isDifferential_trivial _, ?_,
    ⟨-1, Subgroup.mem_zpowers _⟩, fun h => ?_⟩
  · intro A γ hγ v φ
    have h := RepresentationSanity.isDifferential_detRep _ A γ hγ v φ
    have hA : (A : Matrix (Fin 1) (Fin 1) ℂ) = 0 := by
      have hmem : (A : Matrix (Fin 1) (Fin 1) ℂ) ∈ lieAlgebra _ := A.2
      exact (LieSubalgebra.mem_bot _).1 ((lieAlgebra_eq_bot_of_finite
        (Subgroup.zpowers (-1 : GL (Fin 1) ℂ))).le hmem)
    simpa [hA] using h
  · have h1 := congrArg (fun f : Module.End ℂ ℂ => f 1) h
    norm_num [RepresentationSanity.detRep] at h1

end Setting

end IsFormalRep

end LinearAlgebraicGroup

namespace LinearAlgebraicGroup.IsFormalRep

open CategoryTheory
open scoped Matrix.Norms.L2Operator

open RepresentationSanity in
/-- Rationality: a formal representation of rank one of the group of the matrices
`!![1, a; 0, 1]` has the action zero on `!![0, 1; 0, 0]`, the exponential character not being
rational. -/
theorem weight_eq_zero_of_unitriangular (V : (IsFormalRep unitriangular).FullSubcategory)
    (hV : Module.finrank ℂ V.obj.V = 1) (A : lieAlgebra unitriangular)
    (hA : (A : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 0, 0]) :
    PowerSeries.constantCoeff (V.obj.ρ A) = 0 := by
  obtain ⟨-, -, R, hR, hd⟩ := V.property
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 hV
  let u : ℂ → unitriangular := fun a =>
    ⟨Matrix.GeneralLinearGroup.upperRightHom a, Multiplicative.ofAdd a, rfl⟩
  have hu : ∀ a b, u a * u b = u (a + b) := fun a b =>
    Subtype.ext (Units.ext (by simp [u, add_comm]))
  refine LinearMap.ext fun w => ?_
  obtain ⟨x, rfl⟩ := hspan w
  rw [map_smul, LinearMap.zero_apply]
  refine smul_eq_zero_of_right x ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
  obtain ⟨f, hf, hfg⟩ := hR v φ
  obtain ⟨p, hp⟩ := RepresentationSanity.exists_polynomial_of_mem_regularFunctions hf
  have hc : ∀ a, φ (R (u a) v) = p.eval a := fun a => (hfg (u a)).trans (hp a)
  have hsq : !![(0 : ℂ), 1; 0, 0] * !![(0 : ℂ), 1; 0, 0] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hγ : ∀ t : ℝ, (((u (t : ℂ)) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp (t • (A : Matrix (Fin 2) (Fin 2) ℂ)) := fun t => by
    have hexp : ∀ x : Matrix (Fin 2) (Fin 2) ℂ, x * x = 0 → NormedSpace.exp x = 1 + x := by
      intro x hx
      rw [NormedSpace.exp_eq_tsum_rat]
      simp only
      rw [tsum_eq_sum (s := Finset.range 2)]
      · simp [Finset.sum_range_succ]
      · intro k hk
        obtain ⟨j, rfl⟩ : ∃ j, k = 2 + j :=
          Nat.exists_eq_add_of_le (by simpa [Nat.succ_le_iff] using hk)
        rw [pow_add, pow_two, hx, zero_mul, smul_zero]
    rw [hA, hexp (t • !![(0 : ℂ), 1; 0, 0]) (by rw [smul_mul_smul_comm, hsq, smul_zero])]
    ext i j; fin_cases i <;> fin_cases j <;> simp [u]
  have key : ∀ a, p.eval a = p.eval 0 := by
    intro a
    by_cases hp0 : p = 0
    · simp [hp0]
    obtain ⟨χ, hχ⟩ := hspan (R (u a) v)
    have hcomp : p.comp (Polynomial.X + Polynomial.C a) = Polynomial.C χ * p :=
      Polynomial.funext fun b => by
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_C, ← hc, ← hc, ← hu, map_mul, Module.End.mul_apply,
          ← hχ, map_smul, map_smul, smul_eq_mul]
    have hl := congrArg Polynomial.leadingCoeff hcomp
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero),
      Polynomial.leadingCoeff_X_add_C, one_pow, mul_one] at hl
    have h1 : χ = 1 := (mul_eq_right₀ (Polynomial.leadingCoeff_ne_zero.2 hp0)).1 hl.symm
    have := congrArg (Polynomial.eval 0) hcomp
    simpa [h1] using this
  have hd' := hd A (fun t => u (t : ℂ)) hγ v φ
  simp only [hc, key] at hd'
  exact hd'.unique (hasDerivAt_const 0 (p.eval 0))

section Equivalence

attribute [local instance] LieRing.ofAssociativeRing

variable {n : Type} [Fintype n] [DecidableEq n] (G : Subgroup (GL n ℂ))

/-- A rational representation of the group `G` on a complex vector space of finite dimension, as
an object of the category `Rep_ħ G` in which the group acts: this category is set up without the
Lie algebra of `G`, to compare the formal representations with it. -/
structure GroupRep where
  /-- The space of the representation. -/
  V : Type
  /-- The space is an additive group. -/
  [addCommGroup : AddCommGroup V]
  /-- The space is a complex vector space. -/
  [module : Module ℂ V]
  /-- The space has finite dimension. -/
  [finite : Module.Finite ℂ V]
  /-- The action of the group. -/
  R : Representation ℂ G V
  /-- The representation is rational. -/
  isRational : IsRational G R

namespace GroupRep

attribute [local instance] addCommGroup module finite

variable {G}

/-- The series in `ħ` of maps of representations from `X` to `Y`, as a subgroup of the series of
linear maps. -/
def homSubgroup (X Y : GroupRep G) : AddSubgroup (ℕ → (X.V →ₗ[ℂ] Y.V)) where
  carrier := {f | ∀ (k : ℕ) (g : G), f k ∘ₗ X.R g = Y.R g ∘ₗ f k}
  add_mem' {f f'} hf hf' k g := by
    rw [Pi.add_apply, LinearMap.add_comp, LinearMap.comp_add, hf, hf']
  zero_mem' k g := by rw [Pi.zero_apply, LinearMap.zero_comp, LinearMap.comp_zero]
  neg_mem' {f} hf k g := by rw [Pi.neg_apply, LinearMap.neg_comp, LinearMap.comp_neg, hf]

theorem comp_mem {X Y Z : GroupRep G} {f : ℕ → (X.V →ₗ[ℂ] Y.V)} {f' : ℕ → (Y.V →ₗ[ℂ] Z.V)}
    (hf : f ∈ homSubgroup X Y) (hf' : f' ∈ homSubgroup Y Z) :
    FormalHom.comp f' f ∈ homSubgroup X Z := fun k g => by
  rw [FormalHom.comp_apply, FormalHom.sum_comp, FormalHom.comp_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, hf', LinearMap.comp_assoc]

theorem smul_mem {X Y : GroupRep G} (s : PowerSeries ℂ) {f : ℕ → (X.V →ₗ[ℂ] Y.V)}
    (hf : f ∈ homSubgroup X Y) :
    FormalHom.comp (FormalHom.ofSeries (s.map (algebraMap ℂ (Module.End ℂ Y.V)))) f ∈
      homSubgroup X Y := fun k g => by
  rw [FormalHom.comp_apply, FormalHom.sum_comp, FormalHom.comp_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [FormalHom.ofSeries_apply, PowerSeries.coeff_map, LinearMap.comp_assoc, hf,
    ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
  exact congrArg (· ∘ₗ f p.2) (Algebra.commute_algebraMap_left _ (Y.R g))

/-- The category `Rep_ħ G`: the morphisms are the series in `ħ` of maps of representations of `G`,
composed by the Cauchy product. -/
instance : Category (GroupRep G) where
  Hom X Y := homSubgroup X Y
  id X := ⟨FormalHom.const LinearMap.id, fun k g => by
    rcases k with _ | k
    · rfl
    · rw [FormalHom.const_succ, LinearMap.zero_comp, LinearMap.comp_zero]⟩
  comp f f' := ⟨FormalHom.comp f'.1 f.1, comp_mem f.2 f'.2⟩
  id_comp f := Subtype.ext (FormalHom.comp_const_id f.1)
  comp_id f := Subtype.ext (FormalHom.const_id_comp f.1)
  assoc f f' f'' := Subtype.ext (FormalHom.comp_assoc f''.1 f'.1 f.1).symm

instance (X Y : GroupRep G) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (homSubgroup X Y))

instance : Preadditive (GroupRep G) where
  add_comp _ _ _ f f' h := Subtype.ext (FormalHom.comp_add h.1 f.1 f'.1)
  comp_add _ _ _ f h h' := Subtype.ext (FormalHom.add_comp h.1 h'.1 f.1)

/-- A series of scalars multiplies a series of maps of representations by the Cauchy product. -/
noncomputable instance (X Y : GroupRep G) : Module (PowerSeries ℂ) (X ⟶ Y) where
  smul s f := ⟨_, smul_mem s f.2⟩
  one_smul f := Subtype.ext (TopologicallyFreeLieModule.smul_one_val f.1)
  mul_smul s s' f := Subtype.ext (TopologicallyFreeLieModule.mul_smul_val s s' f.1)
  smul_zero _ := Subtype.ext (FormalHom.comp_zero _)
  smul_add _ f f' := Subtype.ext (FormalHom.comp_add _ f.1 f'.1)
  add_smul s s' f := Subtype.ext (TopologicallyFreeLieModule.add_smul_val s s' f.1)
  zero_smul f := Subtype.ext (TopologicallyFreeLieModule.zero_smul_val f.1)

noncomputable instance : Linear (PowerSeries ℂ) (GroupRep G) where
  smul_comp _ _ _ s f h := Subtype.ext (TopologicallyFreeLieModule.comp_smul_val h.1 s f.1)
  comp_smul _ _ _ f s h := Subtype.ext (FormalHom.comp_assoc _ h.1 f.1)

/-- The formal representation of a rational representation of a Zariski closed group: the Lie
algebra acts by the differential. -/
noncomputable def toFormalRep (hcl : @IsClosed _ (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
    (X : GroupRep G) : (IsFormalRep G).FullSubcategory :=
  ofRepresentation G X.R (X.isRational.exists_lieHom_isDifferential hcl).choose X.isRational
    (X.isRational.exists_lieHom_isDifferential hcl).choose_spec

theorem isDifferential_toFormalRep
    (hcl : @IsClosed _ (zariskiTopology n ℂ) (G : Set (GL n ℂ))) (X : GroupRep G) :
    IsDifferential G X.R fun A => PowerSeries.constantCoeff ((X.toFormalRep hcl).obj.ρ A) := by
  have h := (X.isRational.exists_lieHom_isDifferential hcl).choose_spec
  have e : ∀ A, PowerSeries.constantCoeff ((X.toFormalRep hcl).obj.ρ A) =
      (X.isRational.exists_lieHom_isDifferential hcl).choose A := fun A =>
    (congrArg PowerSeries.constantCoeff (ofRepresentation_ρ G X.R _ X.isRational h A)).trans
      (PowerSeries.constantCoeff_C _)
  exact (funext e : _ = fun A => _) ▸ h

/-- For a closed connected group the series of maps of representations are the morphisms of
formal representations. -/
theorem isEquivariant_iff_mem (hcl : @IsClosed _ (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
    (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ))) {X Y : GroupRep G}
    (f : ℕ → (X.V →ₗ[ℂ] Y.V)) :
    TopologicallyFreeLieModule.IsEquivariant (X.toFormalRep hcl).obj (Y.toFormalRep hcl).obj f ↔
      f ∈ homSubgroup X Y :=
  ⟨fun h => (exists_hom_iff_group_comm hcl hconn (X.toFormalRep hcl) (Y.toFormalRep hcl) X.R Y.R
      X.isRational Y.isRational (X.isDifferential_toFormalRep hcl)
      (Y.isDifferential_toFormalRep hcl) f).1 ⟨ObjectProperty.homMk ⟨f, h⟩, rfl⟩,
    fun h => by
      obtain ⟨φ, rfl⟩ := (exists_hom_iff_group_comm hcl hconn (X.toFormalRep hcl)
        (Y.toFormalRep hcl) X.R Y.R X.isRational Y.isRational (X.isDifferential_toFormalRep hcl)
        (Y.isDifferential_toFormalRep hcl) f).2 h
      exact φ.hom.2⟩

/-- The functor from `Rep_ħ G` to the formal representations: a representation of the closed
connected group `G` goes to its differential, and a series of linear maps to itself. -/
noncomputable def toFormalRepFunctor
    (hcl : @IsClosed _ (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
    (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ))) :
    GroupRep G ⥤ (IsFormalRep G).FullSubcategory where
  obj X := X.toFormalRep hcl
  map f := ObjectProperty.homMk ⟨f.1, (isEquivariant_iff_mem hcl hconn f.1).2 f.2⟩

end GroupRep

/-- **The source's category given back.** For a closed connected group `G` the formal
representations are equivalent to the category `Rep_ħ G` of the rational representations of `G` of
finite dimension and the series in `ħ` of their maps: the functor that replaces the action of the
group by its differential and keeps every series of linear maps is an equivalence, linear over
`ℂ⟦ħ⟧`. -/
theorem isEquivalence_toFormalRepFunctor
    (hcl : @IsClosed _ (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
    (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ))) :
    (GroupRep.toFormalRepFunctor hcl hconn).IsEquivalence ∧
      ∃ _ : (GroupRep.toFormalRepFunctor hcl hconn).Additive,
        (GroupRep.toFormalRepFunctor hcl hconn).Linear (PowerSeries ℂ) := by
  have h1 : (GroupRep.toFormalRepFunctor hcl hconn).Faithful :=
    ⟨fun {X Y f f'} h => Subtype.ext (congrArg (fun φ => φ.hom.1) h)⟩
  have h2 : (GroupRep.toFormalRepFunctor hcl hconn).Full :=
    ⟨fun {X Y} φ => ⟨⟨φ.hom.1, (GroupRep.isEquivariant_iff_mem hcl hconn φ.hom.1).1 φ.hom.2⟩, rfl⟩⟩
  have h3 : (GroupRep.toFormalRepFunctor hcl hconn).EssSurj := ⟨fun V => by
    obtain ⟨hfin, hc, R, hR, hr⟩ := V.property
    let X : GroupRep G := { V := V.obj.V, R := R, isRational := hR }
    have hid : ∀ (k : ℕ) (g : G), FormalHom.const LinearMap.id k ∘ₗ R g =
        R g ∘ₗ FormalHom.const LinearMap.id k := (𝟙 X : X ⟶ X).2
    obtain ⟨φ, hφ⟩ := (exists_hom_iff_group_comm hcl hconn (X.toFormalRep hcl) V R R hR hR
      (X.isDifferential_toFormalRep hcl) hr _).2 hid
    obtain ⟨ψ, hψ⟩ := (exists_hom_iff_group_comm hcl hconn V (X.toFormalRep hcl) R R hR hR
      hr (X.isDifferential_toFormalRep hcl) _).2 hid
    refine ⟨X, ⟨⟨φ, ψ, ObjectProperty.hom_ext _ (Subtype.ext ?_),
      ObjectProperty.hom_ext _ (Subtype.ext ?_)⟩⟩⟩
    · change FormalHom.comp ψ.hom.1 φ.hom.1 = FormalHom.const LinearMap.id
      rw [hφ, hψ]
      exact FormalHom.comp_const_id _
    · change FormalHom.comp φ.hom.1 ψ.hom.1 = FormalHom.const LinearMap.id
      rw [hφ, hψ]
      exact FormalHom.comp_const_id _⟩
  exact ⟨{ }, ⟨fun {X Y f f'} => rfl⟩, ⟨fun {X Y} f s => rfl⟩⟩

end Equivalence

end LinearAlgebraicGroup.IsFormalRep
