/-
Tests for monoidal right modules over a braided category.
-/
import Canon.FurtherTheory.MonoidalRightModule
import Canon.Lemmas.CategoryTheory.Monoidal.OppositeLinear
import Canon.Lemmas.DrinfeldCenter.Forget
import Canon.Lemmas.FurtherTheory.ConjugateScalars
import Canon.Lemmas.FurtherTheory.HalfBraidings
import Canon.Lemmas.FurtherTheory.TensorCat.CentreFactors
import Canon.Lemmas.TensorCat.Dual.SeparableMop
import Canon.Lemmas.TensorCat.DrinfeldCenterColimit
import Canon.Lemmas.TensorCat.DualLines
import Canon.Lemmas.TensorCat.EvaluationLines
import Canon.Lemmas.TensorCat.SimpleFamily
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.SingleBraiding
import Canon.Lemmas.TensorCat.VecG.ToricCenter
import Canon.PrTensor.Central
import Canon.TensorCat.CentralBimodule
import Canon.TensorCat.DrinfeldCenter.Embedding
import Canon.TensorCat.DrinfeldCenter.MonoidalOpposite
import Canon.TensorCat.TC.Bicategory
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# Tests for monoidal right modules

* The source's datum gives a module and is recovered from it: a linear right exact braided
  functor to the centre.
* The source's second form of the datum: over a category with finite colimits and right exact
  tensor product, monoidal right modules are the same as central functors, linear right exact
  monoidal functors `f` to the category itself with half-braidings on their values.
* The action: `(x, a) ↦ x ⊗ f a` is a monoidal functor and makes `P` an ordinary right module.
* Reversal: with the reversed tensor product a monoidal right module becomes a monoidal left
  module.
* Examples: a braided category is a right module over itself, with its braiding as half-braiding,
  so the semion category, a fusion category that is not symmetric; a linear monoidal category is a
  right module over its centre; the bimodule endofunctors of a bimodule category are one over the
  centre of the category acting on the right, and with the reversed composition over that of the
  other; the second factor of a monoidal bimodule acts as a monoidal right module.
* Values: a scalar self-braiding is kept, scalars on morphisms are kept and epimorphisms go to
  epimorphisms.
* Non-examples: the semion category with the inverse braiding as half-braiding; complex conjugation
  on the semion category, which is additive, braided and right exact but not linear; the constant
  functor at a non-zero unit; the identity of the centre of the toric code is a module over the
  centre and not over its reverse; evaluation at zero on polynomial lines, which is not right exact;
  a functor on lines over the dual numbers that keeps products and multiples but not sums.
-/

noncomputable section

namespace FurtherTheory.MonoidalRightModuleSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TensorCat

universe w v u v₁ u₁

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] {P : LinearMonoidalCat.{w, v, u} k}

/-- Example. The source's datum, a linear right exact braided monoidal functor to the centre, is a
monoidal right module. -/
def ofBraidedFunctor (F : A ⥤ DrinfeldCenter P) [F.Braided] [F.Additive] [F.Linear k]
    [Limits.PreservesFiniteColimits F] : MonoidalRightModule k A P where
  functor := F
  additive := inferInstance
  linear := inferInstance
  preservesFiniteColimits := inferInstance
  braided X Y := Functor.LaxBraided.braided (F := F) X Y

/-- Characterisation. A monoidal right module is the source's datum. -/
theorem isBraided_functor (S : MonoidalRightModule k A P) :
    (∃ B : S.functor.Braided, B.toMonoidal = S.monoidal) ∧
      S.functor.Additive ∧ S.functor.Linear k ∧ Limits.PreservesFiniteColimits S.functor :=
  ⟨⟨{ toMonoidal := S.monoidal, braided := fun X Y => S.braided X Y }, rfl⟩, S.additive,
    S.linear, S.preservesFiniteColimits⟩

/-- The functor `f` from `A` to `P` of a monoidal right module, without the half-braidings. -/
abbrev under (S : MonoidalRightModule k A P) : A ⥤ P.carrier :=
  S.functor ⋙ DrinfeldCenter.forget P.carrier

/-- The tensorator of `f` underlies that of the functor to the centre. -/
theorem μ_under (S : MonoidalRightModule k A P) (a b : A) :
    μ (under S) a b = (DrinfeldCenter.forget P.carrier).map (μ S.functor a b) :=
  (comp_μ _ _ a b).trans (Category.id_comp _)

section Central

/-- The source's second form of the datum, a central functor from `A` to `P`: a linear right exact
monoidal functor `f` with half-braidings `c_{a,y} : f a ⊗ y ≅ y ⊗ f a`, natural in `a` and `y`, such
that `c_{a ⊗ b,y}` moves first `f b` and then `f a` past `y` and the braiding of `a` and `b` becomes
`c_{a,f b}`. -/
structure CentralFunctor (k : Type w) [Field k] (A : Type u₁) [Category.{v₁} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] [BraidedCategory A] (P : LinearMonoidalCat.{w, v, u} k) where
  /-- The functor `f`. -/
  functor : A ⥤ P.carrier
  /-- Its monoidal structure. -/
  monoidal : functor.Monoidal
  additive : functor.Additive
  linear : functor.Linear k
  preservesFiniteColimits : Limits.PreservesFiniteColimits functor
  /-- The half-braiding `c_{a,-}` of the value at `a`. -/
  halfBraiding : ∀ a, HalfBraiding (functor.obj a)
  naturality : ∀ {a b : A} (g : a ⟶ b) (y : P.carrier),
    functor.map g ▷ y ≫ ((halfBraiding b).β y).hom = ((halfBraiding a).β y).hom ≫ y ◁ functor.map g
  tensor : ∀ (a b : A) (y : P.carrier), μ functor a b ▷ y ≫ ((halfBraiding (a ⊗ b)).β y).hom =
    (α_ _ _ _).hom ≫ functor.obj a ◁ ((halfBraiding b).β y).hom ≫ (α_ _ _ _).inv ≫
      ((halfBraiding a).β y).hom ▷ functor.obj b ≫ (α_ _ _ _).hom ≫ y ◁ μ functor a b
  braided : ∀ a b : A, μ functor a b ≫ functor.map (β_ a b).hom =
    ((halfBraiding a).β (functor.obj b)).hom ≫ μ functor b a

/-- The central functor of a monoidal right module. -/
def toCentralFunctor [Limits.HasFiniteColimits P.carrier]
    [∀ y : P.carrier, Limits.PreservesFiniteColimits (tensorLeft y)]
    [∀ y : P.carrier, Limits.PreservesFiniteColimits (tensorRight y)]
    (S : MonoidalRightModule k A P) : CentralFunctor k A P where
  functor := under S
  monoidal := inferInstance
  additive := have := S.additive; inferInstance
  linear := have := S.linear; inferInstance
  preservesFiniteColimits :=
    have := S.preservesFiniteColimits
    have := DrinfeldCenter.preservesFiniteColimits_forget (C := P.carrier)
    Limits.comp_preservesFiniteColimits _ _
  halfBraiding a := (show Center P.carrier from S.functor.obj a).2
  naturality g y := DrinfeldCenter.halfBraiding_comm (S.functor.map g) y
  tensor a b y := by
    rw [μ_under]
    refine (DrinfeldCenter.halfBraiding_comm (μ S.functor a b) y).trans ?_
    refine (congrArg (· ≫ _) (DrinfeldCenter.halfBraiding_tensorObj _ _ y)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans (congrArg _
      ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))))))
  braided a b := by
    rw [μ_under, μ_under]
    have h := congrArg (DrinfeldCenter.forget P.carrier).map (S.braided a b)
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h

/-- The monoidal right module of a central functor. -/
def ofCentralFunctor [∀ y : P.carrier, Limits.PreservesFiniteColimits (tensorRight y)]
    (f : CentralFunctor k A P) : MonoidalRightModule k A P :=
  letI := f.monoidal
  letI F : A ⥤ DrinfeldCenter P.carrier :=
    HalfBraidings.lift f.functor f.halfBraiding f.naturality
  { functor := F
    monoidal := HalfBraidings.liftMonoidal f.functor f.halfBraiding f.naturality f.tensor
    additive := ⟨DrinfeldCenter.hom_ext f.additive.map_add⟩
    linear := { map_smul := fun g r => DrinfeldCenter.hom_ext (f.linear.map_smul g r) }
    preservesFiniteColimits :=
      have : Limits.PreservesFiniteColimits (F ⋙ DrinfeldCenter.forget P.carrier) :=
        f.preservesFiniteColimits
      DrinfeldCenter.preservesFiniteColimits_of_comp_forget F
    braided := fun a b => DrinfeldCenter.hom_ext (f.braided a b) }

theorem module_ext {S T : MonoidalRightModule k A P} (h : S.functor = T.functor)
    (h' : S.monoidal ≍ T.monoidal) : S = T := by
  cases S
  cases T
  cases h
  cases h'
  rfl

theorem centralFunctor_ext {f g : CentralFunctor k A P} (h : f.functor = g.functor)
    (hc : f.halfBraiding ≍ g.halfBraiding) (h' : f.monoidal ≍ g.monoidal) : f = g := by
  cases f
  cases g
  cases h
  cases hc
  cases h'
  rfl

/-- Characterisation. Over a category with finite colimits and right exact tensor product, as a
finite monoidal category has, monoidal right modules are the same as central functors. -/
def equivCentralFunctor [Limits.HasFiniteColimits P.carrier]
    [∀ y : P.carrier, Limits.PreservesFiniteColimits (tensorLeft y)]
    [∀ y : P.carrier, Limits.PreservesFiniteColimits (tensorRight y)] :
    MonoidalRightModule k A P ≃ CentralFunctor k A P where
  toFun := toCentralFunctor
  invFun := ofCentralFunctor
  left_inv _ := module_ext rfl (heq_of_eq (HalfBraidings.monoidal_ext
    (DrinfeldCenter.hom_ext (Category.id_comp _))
    (funext fun _ => funext fun _ => DrinfeldCenter.hom_ext (Category.id_comp _))))
  right_inv _ := centralFunctor_ext rfl HEq.rfl (heq_of_eq (HalfBraidings.monoidal_ext
    (Category.id_comp _) (funext fun _ => funext fun _ => Category.id_comp _)))

end Central

section Action

attribute [local instance] endofunctorMonoidalCategory

/-- The action `(x, a) ↦ x ⊗ f a` of `A` on `P`. -/
def action (S : MonoidalRightModule k A P) : P.carrier × A ⥤ P.carrier :=
  (𝟭 P.carrier).prod (under S) ⋙ tensor P.carrier

/-- Property. The action is a monoidal functor from `P × A` to `P`. -/
@[instance_reducible]
def actionMonoidal (S : MonoidalRightModule k A P) : (action S).Monoidal :=
  let T : P.carrier × DrinfeldCenter P.carrier ⥤ P.carrier := HalfBraidings.tensorCenter P.carrier
  letI : T.Monoidal := HalfBraidings.tensorCenterMonoidal
  (inferInstance : ((𝟭 P.carrier).prod S.functor ⋙ T).Monoidal)

/-- Value. The tensorator `(x ⊗ f a) ⊗ (y ⊗ f b) ⟶ (x ⊗ y) ⊗ f (a ⊗ b)` of the action moves `f a`
past `y` by its half-braiding. -/
theorem μ_action (S : MonoidalRightModule k A P) (x y : P.carrier) (a b : A) :
    (actionMonoidal S).μ (x, a) (y, b) =
      (α_ x ((under S).obj a) (y ⊗ (under S).obj b)).hom ≫
        x ◁ ((α_ ((under S).obj a) y ((under S).obj b)).inv ≫
          (DrinfeldCenter.halfBraiding (S.functor.obj a) y).hom ▷ (under S).obj b ≫
            (α_ y ((under S).obj a) ((under S).obj b)).hom) ≫
          (α_ x y ((under S).obj a ⊗ (under S).obj b)).inv ≫ (x ⊗ y) ◁ μ (under S) a b := by
  let T : P.carrier × DrinfeldCenter P.carrier ⥤ P.carrier := HalfBraidings.tensorCenter P.carrier
  let _ : T.Monoidal := HalfBraidings.tensorCenterMonoidal
  refine (comp_μ ((𝟭 P.carrier).prod S.functor) T (x, a) (y, b)).trans ?_
  exact (congrArg (_ ≫ ·) ((id_tensorHom (x ⊗ y) _).trans
    (congrArg ((x ⊗ y) ◁ ·) (μ_under S a b).symm))).trans
      ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _)))

/-- Property. Without the braiding of `A` and the tensor product of `P`, the action makes `P` an
ordinary right module category over `A`. -/
@[instance_reducible]
def rightAction (S : MonoidalRightModule k A P) : MonoidalRightAction A P.carrier :=
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (under S ⋙ MonoidalRightAction.curriedAction P.carrier P.carrier)

theorem rightAction_obj (S : MonoidalRightModule k A P) (x : P.carrier) (a : A) :
    (rightAction S).actionObj x a = (action S).obj (x, a) :=
  rfl

/-- Value. The associator `(x ⊗ f a) ⊗ f b ⟶ x ⊗ f (a ⊗ b)` of the right module. -/
theorem rightAction_associator (S : MonoidalRightModule k A P) (x : P.carrier) (a b : A) :
    ((rightAction S).actionAssocIso x a b).inv =
      (α_ x ((under S).obj a) ((under S).obj b)).hom ≫ x ◁ μ (under S) a b :=
  congrArg (fun t => NatTrans.app t x)
    (comp_μ (under S) (MonoidalRightAction.curriedAction P.carrier P.carrier) a b)

/-- Value. The unit constraint `x ⟶ x ⊗ f 𝟙` of the right module. -/
theorem rightAction_unitor (S : MonoidalRightModule k A P) (x : P.carrier) :
    ((rightAction S).actionUnitIso x).inv = (ρ_ x).inv ≫ x ◁ ε (under S) :=
  congrArg (fun t => NatTrans.app t x)
    (comp_ε (under S) (MonoidalRightAction.curriedAction P.carrier P.carrier))

end Action

/-- Value. A scalar self-braiding is kept, not inverted. -/
theorem braiding_of_scalar (S : MonoidalRightModule k A P) (a : A) (q : k)
    (h : (β_ a a).hom = q • 𝟙 (a ⊗ a)) :
    (β_ (S.functor.obj a) (S.functor.obj a)).hom = q • 𝟙 _ := by
  have := S.linear
  have h0 := S.braided a a
  rw [h, Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Category.comp_id] at h0
  rw [← cancel_mono (μ S.functor a a), ← h0, Linear.smul_comp, Category.id_comp]

/-- Value. A multiple of an identity goes to the same multiple of an identity. -/
theorem map_smul_id (S : MonoidalRightModule k A P) (r : k) (a : A) :
    S.functor.map (r • 𝟙 a) = r • 𝟙 (S.functor.obj a) := by
  have := S.linear
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]

/-- Property. Epimorphisms go to epimorphisms. -/
theorem epi_map (S : MonoidalRightModule k A P) {a a' : A} (f : a ⟶ a') [Epi f] :
    Epi (S.functor.map f) :=
  haveI := S.preservesFiniteColimits
  inferInstance

section Braided

/-- Example. A linear braided category with right exact tensor product is a monoidal right module
over itself, by the functor that equips an object with the half-braiding given by the braiding. -/
def braidedModule (B : LinearMonoidalCat.{w, v, u} k) [BraidedCategory B.carrier]
    [∀ y : B.carrier, Limits.PreservesFiniteColimits (tensorRight y)] :
    MonoidalRightModule k B.carrier B :=
  have : (DrinfeldCenter.ofBraided B.carrier).Additive := ⟨DrinfeldCenter.hom_ext rfl⟩
  have : (DrinfeldCenter.ofBraided B.carrier).Linear k :=
    { map_smul := fun _ _ => DrinfeldCenter.hom_ext rfl }
  have : Limits.PreservesFiniteColimits
      (DrinfeldCenter.ofBraided B.carrier ⋙ DrinfeldCenter.forget B.carrier) :=
    (inferInstance : Limits.PreservesFiniteColimits (𝟭 B.carrier))
  have := DrinfeldCenter.preservesFiniteColimits_of_comp_forget (DrinfeldCenter.ofBraided B.carrier)
  ofBraidedFunctor (DrinfeldCenter.ofBraided B.carrier)

theorem halfBraiding_braidedModule (B : LinearMonoidalCat.{w, v, u} k) [BraidedCategory B.carrier]
    [∀ y : B.carrier, Limits.PreservesFiniteColimits (tensorRight y)] (x y : B.carrier) :
    DrinfeldCenter.halfBraiding ((braidedModule B).functor.obj x) y = β_ x y :=
  rfl

open VecG groupCohomology

/-- The semion category: complex vector spaces graded by `ℤ/2`, where the associator of three odd
lines is `-1` and the braiding of two odd lines is `i`. -/
abbrev semionCat : LinearMonoidalCat.{0} ℂ :=
  { carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle semion) }

/-- The semion, the odd line of the semion category. -/
abbrev oddLine : semionCat.carrier :=
  single ℂ (mulAbelianCocycles₃.toCocycle semion) genTwo

theorem braiding_oddLine : (β_ oddLine oddLine).hom = Complex.I • 𝟙 (oddLine ⊗ oddLine) :=
  (braiding_hom_single_self semion genTwo).trans (by
    rw [semion_braid, if_pos ⟨rfl, rfl⟩]
    rfl)

theorem preservesFiniteColimits_semionCat (y : semionCat.carrier) :
    Limits.PreservesFiniteColimits (tensorRight y) := by
  let _ := IsMultitensor.rigidCategory ℂ semionCat.carrier
  have := (tensorRightAdjunction y yᘁ).isLeftAdjoint
  infer_instance

/-- Example. The semion category is a monoidal right module over itself. -/
def semionModule : MonoidalRightModule ℂ semionCat.carrier semionCat :=
  haveI := preservesFiniteColimits_semionCat
  braidedModule semionCat

/-- Value. The semion acts with half-braiding `i` on itself. -/
theorem halfBraiding_semionModule :
    (DrinfeldCenter.halfBraiding (semionModule.functor.obj oddLine) oddLine).hom =
      Complex.I • 𝟙 (oddLine ⊗ oddLine) :=
  braiding_oddLine

/-- Non-example. With the inverse braiding as half-braiding the semion category is no monoidal right
module over itself. -/
theorem not_module_inverse_braiding :
    ¬ ∃ S : MonoidalRightModule ℂ semionCat.carrier semionCat,
      Nonempty (S.functor ≅ DrinfeldCenter.ofReverseBraided semionCat.carrier) := by
  rintro ⟨S, ⟨e⟩⟩
  have h : (β_ oddLine oddLine).inv = Complex.I • 𝟙 (oddLine ⊗ oddLine) :=
    congrArg (DrinfeldCenter.forget semionCat.carrier).map (braiding_self_eq_smul_of_iso
      (e.app oddLine) (braiding_of_scalar S oddLine Complex.I braiding_oddLine))
  have h2 : (1 : ℂ) • 𝟙 (oddLine ⊗ oddLine) = (-1 : ℂ) • 𝟙 (oddLine ⊗ oddLine) := by
    rw [one_smul, ← Complex.I_mul_I, mul_smul, ← h, ← Category.comp_id (β_ oddLine oddLine).inv,
      ← Linear.comp_smul, ← braiding_oddLine, Iso.inv_hom_id]
  have h3 : (2 : ℂ) • 𝟙 (oddLine ⊗ oddLine) = 0 := by
    rw [show (2 : ℂ) = 1 - -1 by norm_num, sub_smul, h2, sub_self]
  exact id_single_tensor_single_ne_zero genTwo genTwo
    ((smul_eq_zero.1 h3).resolve_left two_ne_zero)

/-- Complex conjugation on the semion category, with the braiding as half-braiding. -/
abbrev semionConjugation : ConjugateScalars semionCat.carrier ⥤ DrinfeldCenter semionCat :=
  conjugation semionCat.carrier ⋙ DrinfeldCenter.ofBraided semionCat.carrier

/-- Non-example. Complex conjugation on the semion category is additive, braided and right exact,
but it turns scalars into their conjugates and underlies no monoidal right module. -/
theorem not_module_conjugation :
    semionConjugation.Additive ∧ Nonempty semionConjugation.Braided ∧
      Limits.PreservesFiniteColimits semionConjugation ∧
        ¬ ∃ S : MonoidalRightModule ℂ (ConjugateScalars semionCat.carrier) semionCat,
          Nonempty (S.functor ≅ semionConjugation) := by
  have : (DrinfeldCenter.ofBraided semionCat.carrier).Additive := ⟨DrinfeldCenter.hom_ext rfl⟩
  have : Limits.PreservesFiniteColimits (DrinfeldCenter.ofBraided semionCat.carrier) :=
    semionModule.preservesFiniteColimits
  refine ⟨inferInstance, ⟨inferInstance⟩, Limits.comp_preservesFiniteColimits _ _, ?_⟩
  rintro ⟨S, ⟨e⟩⟩
  let a : ConjugateScalars semionCat.carrier := oddLine ⊗ oddLine
  have h : (Complex.I • 𝟙 (S.functor.obj a)) ≫ e.hom.app a =
      e.hom.app a ≫ (starRingEnd ℂ Complex.I • 𝟙 _) := by
    rw [← map_smul_id]
    exact e.hom.naturality (Complex.I • 𝟙 a)
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id, Complex.conj_I,
    ← sub_eq_zero, ← sub_smul, sub_neg_eq_add, ← two_mul] at h
  have h0 := (smul_eq_zero.1 h).resolve_left (by simp)
  have h1 : e.inv.app a ≫ e.hom.app a = 0 := by rw [h0, Limits.comp_zero]
  rw [e.inv_hom_id_app] at h1
  exact id_single_tensor_single_ne_zero genTwo genTwo
    (congrArg (DrinfeldCenter.forget semionCat.carrier).map h1)

end Braided

/-- Example. A linear monoidal category is a monoidal right module over its centre, by the
identity functor. -/
def centreModule (P : LinearMonoidalCat.{w, v, u} k) :
    MonoidalRightModule k (DrinfeldCenter P) P :=
  ofBraidedFunctor (𝟭 (DrinfeldCenter P))

theorem centreModule_functor (P : LinearMonoidalCat.{w, v, u} k) :
    (centreModule P).functor = 𝟭 (DrinfeldCenter P) :=
  rfl

section Endofunctors

open MonoidalLeftAction

variable {C D : FinTensorCat.{w, v, u} k}

/-- Example, the source's. The bimodule endofunctors of a finite bimodule category `M` from `C` to
`D`, with `F ⊗ G = G ∘ F`, are a monoidal right module over the centre of `C`. -/
def endofunctorModule (M : FinBimodCat k C D) :
    MonoidalRightModule k (DrinfeldCenter C.carrier) M.oppositeEndCat :=
  letI : (CentreFactors.left M).Braided := M.leftCentreBraided
  have := CentreFactors.additive_left M
  have := CentreFactors.linear_left M
  have := CentreFactors.preservesFiniteColimits_left M
  ofBraidedFunctor (CentreFactors.left M)

/-- Value. A central object `z` gives the endofunctor `z ⊙ₗ -`. -/
theorem endofunctorModule_obj (M : FinBimodCat k C D) (z : DrinfeldCenter C.carrier)
    (m : M.carrier) :
    ((FinBimodCat.oppositeEndCat.toHom M).obj
      ((under (endofunctorModule M)).obj z)).toFunctor.obj m =
        ((DrinfeldCenter.forget C.carrier).obj z ⊙ₗ m : M.carrier) :=
  rfl

end Endofunctors

section Reverse

/-- The category `P` with the reversed tensor product. -/
def reverseCat (P : LinearMonoidalCat.{w, v, u} k) : LinearMonoidalCat.{w, v, u} k where
  carrier := P.carrierᴹᵒᵖ
  preadditive := Preadditive.monoidalOpposite
  linear := Linear.monoidalOpposite k
  monoidalPreadditiveB := MonoidalPreadditive.monoidalOpposite
  monoidalLinear := MonoidalLinear.monoidalOpposite k

/-- Property. With the reversed tensor product a monoidal right module over `A` becomes a monoidal
left module over `A`, that is, a right module over `A` with the reversed braiding. -/
def reverseModule (S : MonoidalRightModule k A P) :
    @MonoidalRightModule k _ A _ _ _ _ (reverseBraiding A) (reverseCat P) :=
  let G : DrinfeldCenter P ⥤ DrinfeldCenter (reverseCat P) :=
    DrinfeldCenter.toMonoidalOpposite P.carrier
  letI : G.Monoidal := DrinfeldCenter.toMonoidalOppositeMonoidal P.carrier
  have : G.IsEquivalence := (DrinfeldCenter.mopEquivalence P.carrier).isEquivalence_functor
  have : G.Additive := ⟨DrinfeldCenter.hom_ext rfl⟩
  have : G.Linear k := { map_smul := fun _ _ => DrinfeldCenter.hom_ext rfl }
  have := S.additive
  have := S.linear
  have := S.preservesFiniteColimits
  @MonoidalRightModule.mk k _ A _ _ _ _ (reverseBraiding A) (reverseCat P) (S.functor ⋙ G)
    inferInstance inferInstance inferInstance (Limits.comp_preservesFiniteColimits _ _)
    (fun a b => by
      have h : μ S.functor a b ≫ S.functor.map (β_ b a).inv =
          (β_ (S.functor.obj b) (S.functor.obj a)).inv ≫ μ S.functor b a := by
        rw [Iso.eq_inv_comp, ← reassoc_of% (S.braided b a), ← Functor.map_comp, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id, Category.comp_id]
      have h' : μ G (S.functor.obj a) (S.functor.obj b) ≫
          G.map (β_ (S.functor.obj b) (S.functor.obj a)).inv =
            (β_ (G.obj (S.functor.obj a)) (G.obj (S.functor.obj b))).hom ≫
              μ G (S.functor.obj b) (S.functor.obj a) :=
        DrinfeldCenter.μ_toMonoidalOpposite_map_braiding _ _ _
      change μ (S.functor ⋙ G) a b ≫ (S.functor ⋙ G).map (β_ b a).inv =
        (β_ ((S.functor ⋙ G).obj a) ((S.functor ⋙ G).obj b)).hom ≫ μ (S.functor ⋙ G) b a
      rw [comp_μ, comp_μ, Category.assoc, Functor.comp_map, ← Functor.map_comp, h,
        Functor.map_comp, reassoc_of% h']
      rfl)

/-- Value. The reversed module sends an object to the same object of `P`. -/
theorem reverseModule_obj (S : MonoidalRightModule k A P) (a : A) :
    ((DrinfeldCenter.forget P.carrierᴹᵒᵖ).obj
      (@MonoidalRightModule.functor k _ A _ _ _ _ (reverseBraiding A) _ (reverseModule S) |>.obj
        a)).unmop = (under S).obj a :=
  rfl

open MonoidalRightAction

variable {C D : FinTensorCat.{w, v, u} k}

/-- Example, the source's. The bimodule endofunctors of a finite bimodule category `M` from `C` to
`D`, with `F ⊗ G = F ∘ G`, are a monoidal right module over the centre of `D`. -/
def endofunctorRightModule (M : FinBimodCat k C D) :
    MonoidalRightModule k (DrinfeldCenter D.carrier) M.endCat :=
  let B : BraidedCategory (DrinfeldCenter D.carrier) := reverseBraiding (DrinfeldCenter D.carrier)
  letI : @Functor.Braided _ _ _ B _ _ _ _ (CentreFactors.right M) := M.rightCentreBraided
  have := CentreFactors.additive_right M
  have := CentreFactors.linear_right M
  have := CentreFactors.preservesFiniteColimits_right M
  let S : @MonoidalRightModule k _ (DrinfeldCenter D.carrier) _ _ _ _ B M.oppositeEndCat :=
    @ofBraidedFunctor k _ (DrinfeldCenter D.carrier) _ _ _ _ B M.oppositeEndCat
      (CentreFactors.right M) _ _ _ _
  @reverseModule k _ (DrinfeldCenter D.carrier) _ _ _ _ B M.oppositeEndCat S

/-- Value. A central object `w` gives the endofunctor `- ⊙ᵣ w`. -/
theorem endofunctorRightModule_obj (M : FinBimodCat k C D) (w : DrinfeldCenter D.carrier)
    (m : M.carrier) :
    ((FinBimodCat.endCat.toHom M).obj
      ((under (endofunctorRightModule M)).obj w)).toFunctor.obj m =
        (m ⊙ᵣ (DrinfeldCenter.forget D.carrier).obj w : M.carrier) :=
  rfl

end Reverse

/-- Non-example. The constant functor at a non-zero unit underlies no monoidal right module. -/
theorem functor_ne_const (S : MonoidalRightModule k A P)
    (h : 𝟙 (𝟙_ (DrinfeldCenter P)) ≠ 0) :
    S.functor ≠ (Functor.const A).obj (𝟙_ (DrinfeldCenter P)) := fun e => by
  have := S.additive
  have h0 : S.functor.map (0 : 𝟙_ A ⟶ 𝟙_ A) = 0 := S.functor.map_zero _ _
  rw [e] at h0
  exact h h0

section Bimodule

attribute [local instance] PrTensor.sectRMonoidal

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B]

/-- Example, linking the two notions. With the unit in the first variable a monoidal bimodule is
a monoidal right module over the second category. -/
def ofCentralBimodule (Q : CentralBimodule.{w, v, u} k A B) :
    MonoidalRightModule k B Q.carrier where
  functor := Prod.sectR (𝟙_ A) B ⋙ Q.functor
  additive := Q.additive_right _
  linear := Q.linear_right _
  preservesFiniteColimits := Q.preservesFiniteColimits_right _
  braided X Y := by
    have h := Q.isProdBraided (𝟙_ A) (𝟙_ A) X Y
    have he : μ (Prod.sectR (𝟙_ A) B) X Y ≫ (Prod.sectR (𝟙_ A) B).map (β_ X Y).hom =
        Prod.mkHom (β_ (𝟙_ A) (𝟙_ A)).inv (β_ X Y).hom ≫ μ (Prod.sectR (𝟙_ A) B) Y X := by
      refine Prod.ext ?_ ?_
      · change (λ_ (𝟙_ A)).hom ≫ 𝟙 _ = (β_ (𝟙_ A) (𝟙_ A)).inv ≫ (λ_ (𝟙_ A)).hom
        rw [Category.comp_id, Iso.eq_inv_comp, braiding_leftUnitor, unitors_equal]
      · change 𝟙 _ ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id]
    change (μ Q.functor _ _ ≫ Q.functor.map (μ (Prod.sectR (𝟙_ A) B) X Y)) ≫
        Q.functor.map ((Prod.sectR (𝟙_ A) B).map (β_ X Y).hom) =
      (β_ (Q.functor.obj (𝟙_ A, X)) (Q.functor.obj (𝟙_ A, Y))).hom ≫
        μ Q.functor _ _ ≫ Q.functor.map (μ (Prod.sectR (𝟙_ A) B) Y X)
    exact (Category.assoc _ _ _).trans
      ((congrArg (μ Q.functor _ _ ≫ ·) ((Q.functor.map_comp _ _).symm.trans
        ((congrArg Q.functor.map he).trans (Q.functor.map_comp _ _)))).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))))

theorem ofCentralBimodule_obj (Q : CentralBimodule.{w, v, u} k A B) (b : B) :
    (ofCentralBimodule Q).functor.obj b = Q.functor.obj (𝟙_ A, b) :=
  rfl

end Bimodule

/-- The toric code. -/
abbrev toricCode : FinTensorCat.{0, 0, 1} ℚ :=
  FinTensorCat.vecG ℚ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ)

/-- The toric code as a linear monoidal category. -/
abbrev toricLinear : LinearMonoidalCat.{0, 0, 1} ℚ :=
  { carrier := toricCode.carrier }

/-- Two central objects of the toric code have a braiding that differs from the reversed one. -/
theorem exists_braiding_ne_reverse :
    ∃ a b : DrinfeldCenter toricCode.carrier, (β_ a b).hom ≠ (β_ b a).inv := by
  obtain ⟨X, hs, -, hm, -, -, h⟩ := VecG.exists_toric_simples_drinfeldCenter ℚ two_ne_zero
  refine ⟨X (1, 0), X (0, 1), fun e => ?_⟩
  replace h := ((congrArg (· ≫ (β_ (X (0, 1)) (X (1, 0))).hom) e).trans
    (Iso.inv_hom_id _)).symm.trans h
  obtain ⟨i⟩ := hm (1, 0) (0, 1)
  have := hs ((1, 0) + (0, 1))
  have : Simple (X (1, 0) ⊗ X (0, 1)) := Simple.of_iso i.symm
  have e₃ : (2 : ℚ) • 𝟙 (X (1, 0) ⊗ X (0, 1)) = 0 :=
    ((two_smul _ _).trans (congrArg (· + 𝟙 (X (1, 0) ⊗ X (0, 1))) h)).trans (by simp)
  exact id_nonzero _ ((smul_eq_zero.1 e₃).resolve_left two_ne_zero)

/-- Non-example. The identity functor of the centre of the toric code underlies no monoidal right
module over the centre with the reversed braiding: the orientation of the braiding matters. -/
theorem not_module_reversed :
    letI R := reverseBraiding (DrinfeldCenter toricLinear)
    ∀ B : BraidedCategory (DrinfeldCenter toricLinear), B = R →
      ¬ ∃ S : MonoidalRightModule ℚ (DrinfeldCenter toricLinear) toricLinear,
        ∃ e : S.functor ≅ 𝟭 _, ∀ a b : DrinfeldCenter toricLinear,
          μ S.functor (self := S.monoidal.toLaxMonoidal) a b ≫ e.hom.app (a ⊗ b) =
            (e.hom.app a ⊗ₘ e.hom.app b) := by
  have hnat : ∀ {X X' Y Y' : DrinfeldCenter toricLinear} (f : X ⟶ Y) (g : X' ⟶ Y'),
      (f ⊗ₘ g) ≫ (β_ Y Y').hom = (β_ X X').hom ≫ (g ⊗ₘ f) :=
    fun f g => BraidedCategory.braiding_naturality f g
  let := reverseBraiding (DrinfeldCenter toricLinear)
  rintro _ rfl ⟨S, e, he⟩
  obtain ⟨a, b, hab⟩ := exists_braiding_ne_reverse
  apply hab
  have h3 := congrArg (· ≫ e.hom.app (b ⊗ a)) (S.braided a b)
  simp only [Category.assoc] at h3
  rw [e.hom.naturality, reassoc_of% (he a b), he b a] at h3
  have h4 := hnat (e.hom.app a) (e.hom.app b)
  exact ((cancel_epi _).1 (h3.trans h4.symm)).symm

section RightExact

open EvaluationLines

attribute [local instance] EvaluationLines.linear

/-- Non-example. Evaluation at zero sends the epimorphism `X` of polynomial lines to zero, so no
monoidal right module has it as functor. -/
theorem not_module_evaluation :
    ¬ ∃ S : MonoidalRightModule ℚ PolyLine (P := { carrier := RatLine }),
      Nonempty (S.functor ≅ Prod.sectL PolyLine line ⋙ EvaluationLines.functor) := by
  rintro ⟨S, ⟨e⟩⟩
  have := epi_ofX
  have := epi_map S ofX
  apply not_epi_map_left
  have h : Epi ((Prod.sectL PolyLine line ⋙ EvaluationLines.functor).map ofX) := by
    rw [show (Prod.sectL PolyLine line ⋙ EvaluationLines.functor).map ofX =
        e.inv.app line ≫ S.functor.map ofX ≫ e.hom.app line by simp]
    infer_instance
  exact h

end RightExact

section Additive

open DualLines

attribute [local instance] DualLines.linear DualLines.monoidalLinear

/-- Non-example. On lines over the dual numbers `ℚ[ε]` the functor to the centre that sends the
scalar `a + b ε` to `a - b ε` for `a ≠ 0`, and `b ε` to itself, is braided and right exact and keeps
rational multiples, but it is not additive and underlies no monoidal right module. -/
theorem not_module_dualLines :
    Nonempty DualLines.functor.Braided ∧ DualLines.functor.Linear ℚ ∧
      Limits.PreservesFiniteColimits DualLines.functor ∧
        ¬ ∃ S : MonoidalRightModule ℚ DualLine { carrier := DualLine },
          Nonempty (S.functor ≅ DualLines.functor) :=
  ⟨⟨inferInstance⟩, linear_functor, preservesFiniteColimits_functor, fun ⟨S, ⟨e⟩⟩ =>
    have := S.additive
    not_additive_functor (Functor.additive_of_iso e)⟩

end Additive

end FurtherTheory.MonoidalRightModuleSanity

end
