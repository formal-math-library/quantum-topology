import Canon.CategoryTheory.Bicategory.IdempotentCompletion.Deloop
import Canon.CategoryTheory.Monoidal.TensorOver
import Canon.TensorCat.SeparableAlgebra
import Canon.TensorCat.SeparableAlgebra.Sanity
import Canon.TensorCat.VecG
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.DualNumber

/-!
# Tests for the idempotent completion of a delooping

The algebras of the objects are the separable algebras of `A`, all of them; the bimodules of
the 1-morphisms from `P` to `Q` are all the bimodules over the two algebras, with the same maps;
the identity gives the regular bimodule, composition the tensor product over the algebra in
the middle, and the objects and 1-morphisms of the delooping give the trivial algebra and the
objects of `A`. The two truth values, with disjunction as tensor product, have an algebra other
than the unit. In rational vector spaces the group algebra of the group with two elements and the
noncommutative algebra of two-by-two matrices are algebras of objects, and the dual numbers are
not.  In vector spaces graded by the group with two elements, a fusion category other than
vector spaces, the graded group algebra is the algebra of an object.
-/

namespace CategoryTheory.Bicategory.DeloopSanity

universe v u

open CategoryTheory MonoidalCategory MonoidalOpposite SeparableMonad MonadBimod
open scoped _root_.CategoryTheory.MonObj

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

section Algebra

/-- The algebra of an object is separable. -/
theorem isSeparable (P : SeparableMonad (MonoidalDelooping A)) :
    TensorCat.IsSeparableAlgebra P.algebra.X :=
  isSeparableAlgebra_algebra P

/-- The 1-morphism of the delooping that carries an algebra. -/
abbrev monadHom (R : Mon A) : MonoidalDelooping.star A ⟶ MonoidalDelooping.star A :=
  mop R.X

/-- An algebra as a monad in the delooping. -/
@[instance_reducible]
def monadOfAlgebra (R : Mon A) : MonObj (monadHom R) where
  one := η[R.X].mop
  mul := μ[R.X].mop
  one_mul := congrArg Quiver.Hom.mop (MonObj.mul_one R.X)
  mul_one := congrArg Quiver.Hom.mop (MonObj.one_mul R.X)
  mul_assoc := congrArg Quiver.Hom.mop ((Iso.inv_comp_eq _).2 (MonObj.mul_assoc R.X)).symm

/-- A separable algebra as an object of the completion. -/
noncomputable def ofAlgebra (R : Mon A) (h : TensorCat.IsSeparableAlgebra R.X) :
    SeparableMonad (MonoidalDelooping A) :=
  letI := monadOfAlgebra R
  { obj := MonoidalDelooping.star A
    p := monadHom R
    separable :=
      ⟨{ sec := h.choose.mop
         sec_mul := congrArg Quiver.Hom.mop h.choose_spec.1
         mul_sec_dom := congrArg Quiver.Hom.mop h.choose_spec.2.2.symm
         mul_sec_cod := congrArg Quiver.Hom.mop h.choose_spec.2.1.symm }⟩ }

/-- Every separable algebra is the algebra of an object. -/
theorem exists_algebra_iso (R : Mon A) (h : TensorCat.IsSeparableAlgebra R.X) :
    ∃ P : SeparableMonad (MonoidalDelooping A), Nonempty (P.algebra ≅ R) :=
  ⟨ofAlgebra R h, ⟨Iso.refl _⟩⟩

/-- The identity monad gives the trivial algebra. -/
theorem algebra_trivial_X :
    (SeparableMonad.trivial (MonoidalDelooping.star A)).algebra.X = 𝟙_ A :=
  rfl

end Algebra

section Bimodule

variable {P Q R : SeparableMonad (MonoidalDelooping A)}

/-- A bimodule over the algebras as a 1-morphism of the completion. -/
def ofBimod (N : Bimod Q.algebra P.algebra) : MonadBimod P.p Q.p where
  X := mop N.X
  actDom := N.actRight.mop
  one_actDom := by
    refine (Iso.inv_comp_eq _).2 ?_
    exact (congrArg Quiver.Hom.mop N.actRight_one).trans (Category.comp_id _).symm
  mul_actDom := congrArg Quiver.Hom.mop N.right_assoc
  actCod := N.actLeft.mop
  actCod_one := by
    refine (Iso.inv_comp_eq _).2 ?_
    exact (congrArg Quiver.Hom.mop N.one_actLeft).trans (Category.comp_id _).symm
  actCod_assoc := congrArg Quiver.Hom.mop N.left_assoc
  middle_assoc := congrArg Quiver.Hom.mop ((Iso.eq_inv_comp _).2 N.middle_assoc.symm)

/-- The bimodule of a 1-morphism, functorially in maps of bimodules. -/
def bimodFunctor (P Q : SeparableMonad (MonoidalDelooping A)) :
    MonadBimod P.p Q.p ⥤ Bimod Q.algebra P.algebra where
  obj M := bimod M
  map f :=
    { hom := Quiver.Hom.unmop (C := A) f.hom
      left_act_hom := congrArg Quiver.Hom.unmop f.commCod
      right_act_hom := congrArg Quiver.Hom.unmop f.commDom }

/-- Every bimodule over the algebras is the bimodule of a 1-morphism. -/
theorem exists_bimod_iso (N : Bimod Q.algebra P.algebra) :
    ∃ M : MonadBimod P.p Q.p, Nonempty (bimod M ≅ N) :=
  ⟨ofBimod N, ⟨Iso.refl _⟩⟩

/-- The 1-morphisms with their 2-morphisms are the category of bimodules over the algebras. -/
theorem isEquivalence_bimodFunctor (P Q : SeparableMonad (MonoidalDelooping A)) :
    (bimodFunctor P Q).IsEquivalence := by
  have : (bimodFunctor P Q).Faithful :=
    ⟨fun h => MonadBimod.hom_ext (congrArg Quiver.Hom.mop (congrArg Bimod.Hom.hom h))⟩
  have : (bimodFunctor P Q).Full :=
    ⟨fun g => ⟨{ hom := g.hom.mop
                 commDom := congrArg Quiver.Hom.mop g.right_act_hom
                 commCod := congrArg Quiver.Hom.mop g.left_act_hom }, rfl⟩⟩
  have : (bimodFunctor P Q).EssSurj := ⟨fun N => ⟨ofBimod N, ⟨Iso.refl _⟩⟩⟩
  exact {}

/-- The identity of an object gives the regular bimodule of its algebra. -/
theorem nonempty_bimod_regular_iso (P : SeparableMonad (MonoidalDelooping A)) :
    Nonempty (bimod (MonadBimod.regular P.p) ≅ Bimod.regular P.algebra) :=
  ⟨Iso.refl _⟩

/-- A 1-morphism of the delooping gives the object of `A`. -/
theorem bimod_ofHom_X (X : A) :
    (bimod (P := SeparableMonad.trivial (MonoidalDelooping.star A))
      (Q := SeparableMonad.trivial (MonoidalDelooping.star A)) (MonadBimod.ofHom (mop X))).X =
      X :=
  rfl

variable [IsIdempotentComplete A]

open IdempotentCompletion in
/-- The composite of `M` and then `N` is the tensor product `N ⊗ M` over the algebra in the
middle. -/
noncomputable def compTensorOver (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p) :
    TensorOver (bimod N).actRight (bimod M).actLeft where
  pt := (bimod (IdempotentCompletion.comp M N)).X
  π := Quiver.Hom.unmop (C := A) (rel M N).π
  condition := by
    have h := congrArg Quiver.Hom.unmop (rel M N).balanced
    exact h.symm
  existsUnique_desc {Z} f hf := by
    refine ⟨Quiver.Hom.unmop (C := A) ((rel M N).ι ≫ f.mop),
      congrArg Quiver.Hom.unmop (?_ : (rel M N).π ≫ (rel M N).ι ≫ f.mop = f.mop), fun g hg =>
        congrArg Quiver.Hom.unmop (?_ : g.mop = (rel M N).ι ≫ f.mop)⟩
    · refine ((reassoc_of% (rel M N).π_ι) f.mop).trans ?_
      exact relIdem_comp_eq_self Q.sep M.toMonadLMod N.toMonadRMod f.mop
        (congrArg Quiver.Hom.mop hf.symm)
    · exact ((reassoc_of% (rel M N).ι_π) g.mop).symm.trans
        (congrArg ((rel M N).ι ≫ ·) (congrArg Quiver.Hom.mop hg))

open IdempotentCompletion in
/-- The composite is a tensor product over the algebra in the middle, on which the two outer
algebras act through the factors. -/
theorem exists_tensorOver_comp (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p) :
    ∃ (o : TensorOver (bimod N).actRight (bimod M).actLeft)
      (e : o.pt ≅ (bimod (IdempotentCompletion.comp M N)).X),
      R.algebra.X ◁ (o.π ≫ e.hom) ≫ (bimod (IdempotentCompletion.comp M N)).actLeft =
          (MonoidalCategory.associator _ _ _).inv ≫ (bimod N).actLeft ▷ (bimod M).X ≫ o.π ≫ e.hom ∧
        (o.π ≫ e.hom) ▷ P.algebra.X ≫ (bimod (IdempotentCompletion.comp M N)).actRight =
          (MonoidalCategory.associator _ _ _).hom ≫ (bimod N).X ◁ (bimod M).actRight ≫ o.π ≫ e.hom := by
  refine ⟨compTensorOver M N, Iso.refl _, ?_⟩
  erw [Category.comp_id]
  exact ⟨(congrArg Quiver.Hom.unmop ((rel M N).πHom.commCod)).symm.trans (Category.assoc _ _ _),
    (congrArg Quiver.Hom.unmop ((rel M N).πHom.commDom)).symm.trans (Category.assoc _ _ _)⟩

end Bimodule

section Example

/-- The two truth values with disjunction as tensor product. -/
@[instance_reducible]
def boolMonoidal : MonoidalCategory Bool where
  tensorObj a b := a || b
  tensorUnit := false
  whiskerLeft a _ _ f := homOfLE (by have := leOfHom f; revert this; revert a; decide +revert)
  whiskerRight f b := homOfLE (by have := leOfHom f; revert this; revert b; decide +revert)
  tensorHom f g :=
    homOfLE (by have h := leOfHom f; have h' := leOfHom g; revert h h'; decide +revert)
  associator a b c := eqToIso (Bool.or_assoc a b c)
  leftUnitor a := eqToIso (Bool.false_or a)
  rightUnitor a := eqToIso (Bool.or_false a)
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

attribute [local instance] boolMonoidal

/-- Truth is an algebra, disjunction being its multiplication. -/
def trueAlgebra : Mon Bool where
  X := true
  mon :=
    { one := homOfLE (show false ≤ true by decide)
      mul := homOfLE (show (true || true) ≤ true by decide)
      one_mul := Subsingleton.elim _ _
      mul_one := Subsingleton.elim _ _
      mul_assoc := Subsingleton.elim _ _ }

/-- Truth is the algebra of an object, and it is not the unit. -/
theorem exists_algebra_ne_unit : ∃ P : SeparableMonad (MonoidalDelooping Bool),
    Nonempty (P.algebra ≅ trueAlgebra) ∧ IsEmpty (P.algebra.X ≅ 𝟙_ Bool) := by
  obtain ⟨P, ⟨e⟩⟩ := exists_algebra_iso trueAlgebra
    ⟨homOfLE (show true ≤ (true || true) by decide), Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact ⟨P, ⟨e⟩, ⟨fun i => absurd (leOfHom (e.inv.hom ≫ i.hom)) (show ¬ true ≤ false by decide)⟩⟩

end Example

section Vect

open scoped TensorProduct
open ModuleCat.MonModuleEquivalenceAlgebra

/-- An algebra object isomorphic to a separable one is separable. -/
theorem isSeparableAlgebra_of_monIso {R S : Mon A} (f : R ≅ S)
    (hR : TensorCat.IsSeparableAlgebra R.X) : TensorCat.IsSeparableAlgebra S.X := by
  obtain ⟨P, ⟨e⟩⟩ := exists_algebra_iso R hR
  obtain ⟨s, h1, h2, h3⟩ := isSeparable P
  let g : P.algebra.X ≅ S.X := (Mon.forget A).mapIso (e ≪≫ f)
  have hg : μ[P.algebra.X] ≫ g.hom = (g.hom ⊗ₘ g.hom) ≫ μ[S.X] :=
    IsMonHom.mul_hom (e ≪≫ f).hom.hom
  refine ⟨g.inv ≫ s ≫ (g.hom ⊗ₘ g.hom), ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, ← hg, reassoc_of% h1, Iso.inv_hom_id]
  · rw [← cancel_epi (g.hom ⊗ₘ g.hom), ← reassoc_of% hg, Iso.hom_inv_id_assoc, ← reassoc_of% h2]
    simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      Iso.hom_inv_id_assoc]
    rw [show (g.hom ⊗ₘ s ≫ (g.hom ⊗ₘ g.hom)) = (𝟙 P.algebra.X ⊗ₘ s) ≫
      (g.hom ⊗ₘ (g.hom ⊗ₘ g.hom)) by rw [tensorHom_comp_tensorHom, Category.id_comp], Category.assoc, associator_inv_naturality_assoc]
    simp only [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, hg]
  · rw [← cancel_epi (g.hom ⊗ₘ g.hom), ← reassoc_of% hg, Iso.hom_inv_id_assoc, ← reassoc_of% h3]
    simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      Iso.hom_inv_id_assoc]
    rw [show (s ≫ (g.hom ⊗ₘ g.hom) ⊗ₘ g.hom) = (s ⊗ₘ 𝟙 P.algebra.X) ≫
      ((g.hom ⊗ₘ g.hom) ⊗ₘ g.hom) by
      rw [tensorHom_comp_tensorHom, Category.id_comp], Category.assoc, associator_naturality_assoc]
    simp only [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, hg]

/-- The group algebra of the group with two elements. -/
abbrev GroupAlgebraZ2 : Type := MonoidAlgebra ℚ (Multiplicative (ZMod 2))

/-- The group algebra `ℚ[ℤ/2]` is separable, with idempotent `½(1 ⊗ 1 + g ⊗ g)`. -/
theorem isSeparableAlgebra_groupAlgebraZ2 : Frobenius.IsSeparableAlgebra ℚ GroupAlgebraZ2 := by
  let g : GroupAlgebraZ2 := MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd (1 : ZMod 2))
  have hg : g * g = 1 := by
    rw [← map_mul, ← map_one (MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)))]
    exact congrArg _ (by decide)
  refine ⟨(2⁻¹ : ℚ) • ((1 : GroupAlgebraZ2) ⊗ₜ[ℚ] 1 + g ⊗ₜ[ℚ] g), fun w => ?_, ?_⟩
  · induction w using MonoidAlgebra.induction_on with
    | of a =>
      obtain rfl | rfl : a = 1 ∨ a = Multiplicative.ofAdd (1 : ZMod 2) := by revert a; decide
      · rw [map_one, ← Algebra.TensorProduct.one_def, one_mul, mul_one]
      · simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        rw [show MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd (1 : ZMod 2)) * g = 1 from hg]
        exact congrArg _ (add_comm _ _)
    | add x y hx hy =>
      rw [TensorProduct.add_tmul, TensorProduct.tmul_add, mul_add, add_mul, hx, hy]
    | smul r x hx =>
      rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_mul_assoc, mul_smul_comm r, hx]
  · rw [map_smul, map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, one_mul, hg]
    module

/-- The group algebra `ℚ[ℤ/2]` is the algebra of an object of the completion of the delooping
of rational vector spaces, and it is not the trivial algebra: its dimension is two. -/
theorem exists_algebra_groupAlgebraZ2 : ∃ P : SeparableMonad (MonoidalDelooping (ModuleCat.{0} ℚ)),
    Nonempty (P.algebra ≅ inverse.obj (AlgCat.of ℚ GroupAlgebraZ2)) ∧
      IsEmpty (P.algebra.X ≅ 𝟙_ (ModuleCat.{0} ℚ)) := by
  obtain ⟨P, ⟨e⟩⟩ := exists_algebra_iso (inverse.obj (AlgCat.of ℚ GroupAlgebraZ2))
    (TensorCat.isSeparableAlgebra_moduleCat_iff.2 isSeparableAlgebra_groupAlgebraZ2)
  refine ⟨P, ⟨e⟩, ⟨fun i => ?_⟩⟩
  have h := (((Mon.forget _).mapIso e).symm ≪≫ i).toLinearEquiv.finrank_eq
  have h2 : Module.finrank ℚ GroupAlgebraZ2 = 2 := by
    rw [(MonoidAlgebra.coeffLinearEquiv ℚ).finrank_eq, Module.finrank_finsupp_self]
    rfl
  exact absurd ((h2.symm.trans h).trans (Module.finrank_self ℚ)) (by decide)

/-- The two-by-two matrices, with their product in its own order, are the algebra of an
object. -/
theorem exists_algebra_matrix : ∃ P : SeparableMonad (MonoidalDelooping (ModuleCat.{0} ℚ)),
    P.algebra = inverse.obj (AlgCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
  ⟨ofAlgebra (inverse.obj (AlgCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)))
    (TensorCat.isSeparableAlgebra_matrix ℚ 2), rfl⟩

/-- The algebra keeps the order of its factors: the object made of the two-by-two matrices has
the matrices as its algebra, not their opposite. -/
theorem algebra_ofAlgebra_matrix
    (h : TensorCat.IsSeparableAlgebra (inverse.obj (AlgCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))).X) :
    (ofAlgebra (inverse.obj (AlgCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))) h).algebra =
      inverse.obj (AlgCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
  rfl

/-- The dual numbers are the algebra of no object. -/
theorem isEmpty_algebra_iso_dualNumber (P : SeparableMonad (MonoidalDelooping (ModuleCat.{0} ℚ))) :
    IsEmpty (P.algebra ≅ inverse.obj (AlgCat.of ℚ (DualNumber ℚ))) :=
  ⟨fun e => TensorCat.not_isSeparableAlgebra_dualNumber ℚ
    (isSeparableAlgebra_of_monIso e (isSeparable P))⟩

end Vect

section Graded

open TensorCat

/-- The group with two elements. -/
abbrev ZTwo : Type := Multiplicative (ZMod 2)

/-- Rational vector spaces graded by the group with two elements. -/
abbrev GradedVectZ2 : Type 1 :=
  VecG ℚ (1 : groupCohomology.mulCocycles₃ ZTwo ℚˣ)

/-- The object with one basis vector in each degree. -/
abbrev gradedGroupObj : GradedVectZ2 := VecG.Obj.of ℚ _ ZTwo id

/-- Two morphisms are equal when their finitely many entries are seen to be. -/
theorem hom_eq_of_decide {X Y : VecG.Obj ℚ (1 : groupCohomology.mulCocycles₃ ZTwo ℚˣ)} (f g : X ⟶ Y)
    (h : ∀ i, decide (∀ j, VecG.mat f i j = VecG.mat g i j) = true) : f = g :=
  VecG.hom_ext fun i => of_decide_eq_true (h i)

/-- The graded group algebra of the group with two elements. -/
@[instance_reducible]
def gradedGroupMon : MonObj gradedGroupObj where
  one := VecG.ofMat (Matrix.of fun _ g => if g = 1 then 1 else 0) (by
    intro i j h; exact if_neg fun e => h e.symm)
  mul := VecG.ofMat (Matrix.of fun p g => if p.1 * p.2 = g then 1 else 0) (by
    intro i j h; exact if_neg fun e => h e)
  one_mul := hom_eq_of_decide _ _ (by decide +kernel)
  mul_one := hom_eq_of_decide _ _ (by decide +kernel)
  mul_assoc := hom_eq_of_decide _ _ (by decide +kernel)

attribute [local instance] gradedGroupMon

/-- The graded group algebra is separable, with section `g ↦ ½ ∑_{ab = g} a ⊗ b`. -/
theorem isSeparableAlgebra_gradedGroup : TensorCat.IsSeparableAlgebra gradedGroupObj := by
  exact ⟨VecG.ofMat (Matrix.of fun g p => if p.1 * p.2 = g then (1 / 2 : ℚ) else 0)
    (fun i j h => if_neg fun e => h e.symm),
    hom_eq_of_decide _ _ (by decide +kernel), hom_eq_of_decide _ _ (by decide +kernel),
    hom_eq_of_decide _ _ (by decide +kernel)⟩

/-- In graded vector spaces the graded group algebra is the algebra of an object; its basis vector
of odd degree keeps it from being a sum of copies of the unit. -/
theorem exists_algebra_gradedGroup : ∃ P : SeparableMonad (MonoidalDelooping GradedVectZ2),
    Nonempty (P.algebra ≅ Mon.mk gradedGroupObj) ∧ IsEmpty (P.algebra.X ≅ 𝟙_ GradedVectZ2) := by
  obtain ⟨P, ⟨e⟩⟩ := exists_algebra_iso (Mon.mk gradedGroupObj) isSeparableAlgebra_gradedGroup
  refine ⟨P, ⟨e⟩, ⟨fun i => ?_⟩⟩
  have j := ((Mon.forget _).mapIso e).symm ≪≫ i
  have hodd : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  have h := congrFun (congrFun (congrArg VecG.mat j.hom_inv_id)
    (Multiplicative.ofAdd (1 : ZMod 2))) (Multiplicative.ofAdd (1 : ZMod 2))
  erw [VecG.mat_comp_apply, VecG.mat_id, Matrix.one_apply_eq] at h
  rw [Finset.sum_eq_zero] at h
  · exact zero_ne_one h
  · intro u _
    rw [VecG.mat_eq_zero j.hom (i := Multiplicative.ofAdd (1 : ZMod 2)) (j := u) hodd, zero_mul]

end Graded

end CategoryTheory.Bicategory.DeloopSanity
