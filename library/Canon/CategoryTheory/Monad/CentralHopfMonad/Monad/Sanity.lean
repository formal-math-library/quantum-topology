/-
Tests for the monad and the opmonoidal structure of a centralizer.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.CenterAction.Sanity
import Canon.CategoryTheory.Monad.CentralHopfMonad.Functor.Sanity
import Canon.CategoryTheory.Monad.CentralHopfMonad.Monad
import Canon.CategoryTheory.Monad.CentralHopfMonad.RMatrix.Sanity
import Canon.CategoryTheory.Monad.CentralHopfMonad.Sanity
import Canon.Lemmas.CategoryTheory.CentralMonad.Bimonad
import Canon.Lemmas.CategoryTheory.CentralMonad.CentreIso
import Canon.Lemmas.CategoryTheory.CentralMonad.Fusion
import Canon.Lemmas.CategoryTheory.CentralMonad.PeriodicMap
import Canon.Lemmas.CategoryTheory.CentralMonad.ScaledLegs
import Canon.Lemmas.FurtherTheory.CentralHopfMonad.ScaledComul
import Canon.Lemmas.Hopf.DoubleCenter.CentralIso
import Canon.Lemmas.TensorCat.ModuleAdjoint.RightAction

/-!
# Tests for the monad of a centralizer

* Its maps have the defining values on the legs, and with the opmonoidal structure it is a
  bimonad, whose unit is opmonoidal.
* A half-braiding gives a module of it, and every module comes from exactly one half-braiding.
* It is a quasitriangular Hopf monad, and its category of modules is isomorphic to the centre
  over the category, strictly compatibly with the tensor product.
* For the representations of the group of order two over `ℚ` it is not the identity monad, and
  its counit is not invertible.
* For those representations two centralizers with one functor and one unit have monads with
  different multiplications, and functors with different comultiplications: the equations on the
  legs are what determines them.
* The isomorphism of its modules with the centre carries the braiding of the centre to the
  morphisms given by the R-matrix.
* For the representations of a finite-dimensional Hopf algebra it is induction to the Drinfeld
  double as a bimonad: the product of the double gives the multiplication, the coproduct and the counit give
  the opmonoidal structure.
* For the periodic monotone maps of `ℤ` it is the closure onto the translations by even
  integers, and only these carry modules.
* In a category with one object it has the maps of the structure, which are not identities, and
  two centralizers with the same functor there have different monads.
-/

noncomputable section

namespace CategoryTheory.CentralHopfMonadSanity

open MonoidalCategory Limits

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
variable {Z : Centralizer C} (s : Z.Structure)

/-- The monad has the endofunctor of the centralizer, with unit the leg at the unit object. -/
theorem toMonad_unit (V : C) :
    s.toMonad.obj V = Z.functor.obj V ∧
      s.toMonad.η.app V =
        (ρ_ V).inv ≫ ((λ_ V).inv ≫ (rightDualUnitIso C).inv ▷ V) ▷ 𝟙_ C ≫ Z.ι V (𝟙_ C) :=
  ⟨rfl, s.η_eq V⟩

/-- The multiplication of the monad sends two legs to the leg at the tensor product. -/
theorem toMonad_mul (V X Y : C) :
    (Yᘁ ◁ Z.ι V X) ▷ Y ≫ Z.ι (Z.functor.obj V) Y ≫ s.toMonad.μ.app V =
      𝟙 _ ⊗≫ (rightDualTensorIso X Y).inv ▷ V ▷ (X ⊗ Y) ≫ Z.ι V (X ⊗ Y) :=
  s.ι_μ V X Y

/-- The opmonoidal structure makes the monad a bimonad whose comultiplication has the legs
`(i^V_X ⊗ i^W_X)(∨X ⊗ V ⊗ coev_X ⊗ W ⊗ X)`. -/
theorem oplaxMonoidal_isBimonad :
    s.toMonad.IsBimonad ∧
      ∀ V W X : C, Z.ι (V ⊗ W) X ≫ Functor.OplaxMonoidal.δ s.toMonad.toFunctor V W =
        𝟙 _ ⊗≫ ((Xᘁ : C) ⊗ V) ◁ η_ X Xᘁ ▷ (W ⊗ X) ⊗≫ (Z.ι V X ⊗ₘ Z.ι W X) :=
  ⟨s.isBimonad, s.ι_δ⟩

/-- The counit of the opmonoidal structure has the evaluations as legs. -/
theorem oplaxMonoidal_counit (X : C) :
    Z.ι (𝟙_ C) X ≫ Functor.OplaxMonoidal.η s.toMonad.toFunctor =
      (ρ_ (Xᘁ : C)).hom ▷ X ≫ ε_ X Xᘁ :=
  s.ι_ε X

/-- The unit of the monad is opmonoidal. -/
theorem unit_comul (V W : C) :
    s.toMonad.η.app (V ⊗ W) ≫ Functor.OplaxMonoidal.δ s.toMonad.toFunctor V W =
        s.η.app V ⊗ₘ s.η.app W ∧
      s.toMonad.η.app (𝟙_ C) ≫ Functor.OplaxMonoidal.η s.toMonad.toFunctor = 𝟙 (𝟙_ C) :=
  ⟨s.isBimonad.unit_δ V W, s.isBimonad.unit_counit⟩

/-- A half-braiding gives a module of the monad. -/
theorem exists_module (M : Center C) :
    ∃ A : s.toMonad.Algebra, ∃ e : A.A = M.1,
      A.a ≫ eqToHom e = eqToHom (congrArg s.toMonad.obj e) ≫ Z.centerAction M := by
  refine ⟨⟨M.1, Z.centerAction M, (CenterActionSanity.centerAction_module s M).1, (CenterActionSanity.centerAction_module s M).2⟩,
    rfl, ?_⟩
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Every module of the monad comes from exactly one half-braiding. -/
theorem existsUnique_halfBraiding_of_module (A : s.toMonad.Algebra) :
    ∃! b : HalfBraiding A.A, Z.centerAction ⟨A.A, b⟩ = A.a :=
  CenterActionSanity.existsUnique_halfBraiding s A.A A.a A.unit A.assoc

/-- The maps of the monad and of the opmonoidal functor are the unique morphisms with the defining
equations on the legs, and do not depend on `s`. -/
theorem toMonad_maps_unique (V W : C) :
    (∀ m : (Z.cowedge (Z.cowedge V).pt).pt ⟶ (Z.cowedge V).pt,
      (∀ X Y, ((Yᘁ : C) ◁ Z.ι V X) ▷ Y ≫ Z.ι (Z.cowedge V).pt Y ≫ m =
        𝟙 _ ⊗≫ (rightDualTensorIso X Y).inv ▷ V ▷ (X ⊗ Y) ≫ Z.ι V (X ⊗ Y)) →
      m = s.toMonad.μ.app V) ∧
    (∀ d : Z.functor.obj (V ⊗ W) ⟶ Z.functor.obj V ⊗ Z.functor.obj W,
      (∀ X, Z.ι (V ⊗ W) X ≫ d =
        𝟙 _ ⊗≫ ((Xᘁ : C) ⊗ V) ◁ η_ X Xᘁ ▷ (W ⊗ X) ⊗≫ (Z.ι V X ⊗ₘ Z.ι W X)) →
      d = Functor.OplaxMonoidal.δ s.toMonad.toFunctor V W) ∧
    (∀ e : Z.functor.obj (𝟙_ C) ⟶ 𝟙_ C,
      (∀ X, Z.ι (𝟙_ C) X ≫ e = (ρ_ (Xᘁ : C)).hom ▷ X ≫ ε_ X Xᘁ) →
      e = Functor.OplaxMonoidal.η s.toMonad.toFunctor) :=
  ⟨fun m hm => (Z.eq_mu V m hm).trans (s.μ_app V).symm,
    fun d hd => Z.hom_ext fun X => (hd X).trans (s.ι_δ V W X).symm,
    fun e he => Z.hom_ext fun X => (he X).trans (s.ι_ε X).symm⟩

/-- The monad is a Hopf monad: both fusion operators are invertible. -/
theorem toMonad_isHopfMonad : s.toMonad.IsHopfMonad := by
  have := s.isBimonad
  refine { isIso_leftFusion := fun X Y => ?_, isIso_rightFusion := fun X Y => ?_ }
  · change IsIso (s.δ X ((Z.cowedge Y).pt) ≫ (Z.cowedge X).pt ◁ s.μ.app Y)
    rw [s.δ_eq, s.μ_app]
    exact CentralMonad.isIso_comul_mu_left Z.conjCoend X Y
  · change IsIso (s.δ ((Z.cowedge X).pt) Y ≫ s.μ.app X ▷ (Z.cowedge Y).pt)
    rw [s.δ_eq, s.μ_app]
    exact CentralMonad.isIso_comul_mu_right Z.conjCoend X Y

/-- The Hopf monad is quasitriangular, with the R-matrix `(η_Y ⊗ i^X_Y)(coev_Y ⊗ X ⊗ Y)`. -/
theorem toMonad_quasitriangular : ∃ _ : s.toMonad.IsHopfMonad, s.toMonad.IsRMatrix s.rMatrix :=
  ⟨toMonad_isHopfMonad s, haveI := toMonad_isHopfMonad s
    { natural := RMatrixSanity.rMatrix_natural s
      comm_δ := RMatrixSanity.rMatrix_comm s
      tensor_left := RMatrixSanity.rMatrix_tensor_left s
      tensor_right := RMatrixSanity.rMatrix_tensor_right s
      unit_left := RMatrixSanity.rMatrix_unit_left s
      unit_right := RMatrixSanity.rMatrix_unit_right s }⟩

/-- The module of a half-braiding. -/
def moduleOfCenter : Center C ⥤ s.toMonad.Algebra where
  obj M := ⟨M.1, Z.centerAction M, (CenterActionSanity.centerAction_module s M).1,
    (CenterActionSanity.centerAction_module s M).2⟩
  map {M N} f :=
    { f := f.f
      h := CenterActionSanity.centerAction_natural Z f }

/-- The modules are the centre: the functor `(M, σ) ↦ (M, r_σ)` lies over `C` and is an
equivalence that is bijective on objects. -/
theorem toMonad_modules_center :
    moduleOfCenter s ⋙ s.toMonad.forget = Center.forget C ∧
      (moduleOfCenter s).IsEquivalence ∧ Function.Bijective (moduleOfCenter s).obj := by
  have hinj : Function.Injective (moduleOfCenter s).obj := by
    rintro ⟨V, b⟩ ⟨W, b'⟩ h
    obtain rfl : V = W := congrArg Monad.Algebra.A h
    obtain ⟨_, _, huniq⟩ := existsUnique_halfBraiding_of_module s ((moduleOfCenter s).obj ⟨V, b'⟩)
    have ha : Z.centerAction ⟨V, b⟩ = Z.centerAction ⟨V, b'⟩ := by
      injection h
    exact Sigma.ext rfl (heq_of_eq ((huniq b ha).trans (huniq b' rfl).symm))
  have hsurj : Function.Surjective (moduleOfCenter s).obj := fun A => by
    obtain ⟨V, a, hu, ha⟩ := A
    obtain ⟨b, rfl, _⟩ : ∃! b : HalfBraiding V, Z.centerAction ⟨V, b⟩ = a :=
      existsUnique_halfBraiding_of_module s ⟨V, a, hu, ha⟩
    exact ⟨⟨V, b⟩, rfl⟩
  have : (moduleOfCenter s).Faithful :=
    ⟨fun {M N f g} h => Center.Hom.ext (congrArg Monad.Algebra.Hom.f h)⟩
  have : (moduleOfCenter s).Full :=
    ⟨fun {M N} g => by
      obtain ⟨f', hf'⟩ := (CenterActionSanity.centerAction_natural_iff Z (M := M) (N := N) g.f).1 g.h
      exact ⟨f', Monad.Algebra.Hom.ext hf'⟩⟩
  have : (moduleOfCenter s).EssSurj :=
    ⟨fun A => let ⟨M, hM⟩ := hsurj A; ⟨M, ⟨eqToIso hM⟩⟩⟩
  exact ⟨rfl, {}, hinj, hsurj⟩

/-- The isomorphism of the modules with the centre is strict for the tensor product and the unit
object. -/
theorem toMonad_modules_center_strict (M N : Center C) :
    Z.centerAction (M ⊗ N) =
      Functor.OplaxMonoidal.δ s.toMonad.toFunctor M.1 N.1 ≫
        (Z.centerAction M ⊗ₘ Z.centerAction N) :=
  CenterActionSanity.centerAction_tensor s M N

/-- The isomorphism of the centre with the modules is braided: it is bijective on objects, fully
faithful, strict for the unit object and the tensor product, and carries the braiding of the
centre to `(s ⊗ r) R_{M,N}`, which is an isomorphism. -/
theorem toMonad_modules_centre_braided :
    (moduleOfCenter s).IsEquivalence ∧ Function.Bijective (moduleOfCenter s).obj ∧
      ((moduleOfCenter s).obj (𝟙_ (Center C))).a =
        Functor.OplaxMonoidal.η s.toMonad.toFunctor ∧
      ∀ M N : Center C,
        ((moduleOfCenter s).obj (M ⊗ N)).a =
            Functor.OplaxMonoidal.δ s.toMonad.toFunctor M.1 N.1 ≫
              (((moduleOfCenter s).obj M).a ⊗ₘ ((moduleOfCenter s).obj N).a) ∧
          ((moduleOfCenter s).map (β_ M N).hom).f =
            s.rMatrix M.1 N.1 ≫
              (((moduleOfCenter s).obj N).a ⊗ₘ ((moduleOfCenter s).obj M).a) ∧
          IsIso (s.rMatrix M.1 N.1 ≫
            (((moduleOfCenter s).obj N).a ⊗ₘ ((moduleOfCenter s).obj M).a)) :=
  ⟨(toMonad_modules_center s).2.1, (toMonad_modules_center s).2.2,
    CenterActionSanity.centerAction_unit s,
    fun M N => ⟨CenterActionSanity.centerAction_tensor s M N,
      (RMatrixSanity.rMatrix_centerAction s M N).symm,
      (RMatrixSanity.rMatrix_modules s _ _ ((moduleOfCenter s).obj M).unit
        ((moduleOfCenter s).obj M).assoc ((moduleOfCenter s).obj N).unit
        ((moduleOfCenter s).obj N).assoc).1⟩⟩

end General

section DrinfeldDouble

open Hopf Hopf.FDRep

open scoped TensorProduct

variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The duals of the representations of a Hopf algebra, with the tensor product reversed. -/
@[instance_reducible]
def hopfRigid : RigidCategory (FDRep k H)ᴹᵒᵖ :=
  letI : LeftRigidCategory (FDRep k H) := FDRep.rigidCategory.toLeftRigidCategory
  letI : RightRigidCategory (FDRep k H)ᴹᵒᵖ := MonoidalOpposite.rightRigidCategory (FDRep k H)
  letI : LeftRigidCategory (FDRep k H)ᴹᵒᵖ := TensorCat.leftRigidCategoryMop (FDRep k H)
  { }

attribute [local instance] hopfRigid

/-- The source's example: for the representations of a finite-dimensional Hopf algebra `H` the
monad with its opmonoidal structure is `X ↦ D(H) ⊗_H X`, by an isomorphism of bimonads. -/
theorem toMonad_drinfeldDouble (Z : Centralizer (FDRep k H)ᴹᵒᵖ) (s : Z.Structure) :
    Nonempty {e : s.toMonad ≅ (inductionMonad (DrinfeldDouble.inrBialgHom k H)).mop //
      Monad.IsBimonadHom e.hom} := by
  obtain ⟨e, he, -, -⟩ := DoubleCenter.exists_iso_inductionMonad s
  exact ⟨⟨e, he⟩⟩

/-- Along that isomorphism the unit is `x ↦ 1 ⊗ x` and the multiplication is the product of the
double: `b ⊗ (c ⊗ x) ↦ b c ⊗ x`. -/
theorem toMonad_drinfeldDouble_mul (Z : Centralizer (FDRep k H)ᴹᵒᵖ) (s : Z.Structure) :
    Nonempty (s.toMonad ≅ (inductionMonad (DrinfeldDouble.inrBialgHom k H)).mop) ∧
      ∀ (X : FDRep k H) (b c : DrinfeldDouble k H) (x : X.V),
        ((inductionMonad (DrinfeldDouble.inrBialgHom k H)).η.app X).1 x =
            inducedMk (DoubleCenter.inclusionHom k H) X 1 x ∧
          ((inductionMonad (DrinfeldDouble.inrBialgHom k H)).μ.app X).1
              (inducedMk (DoubleCenter.inclusionHom k H) _ b
                (inducedMk (DoubleCenter.inclusionHom k H) X c x)) =
            inducedMk (DoubleCenter.inclusionHom k H) X (b * c) x :=
  ⟨(toMonad_drinfeldDouble k H Z s).map Subtype.val, fun X b c x =>
    ⟨inductionMonad_η_apply _ X x, inductionMonad_μ_inducedMk _ X b c x⟩⟩

/-- Along that isomorphism the comultiplication is the coproduct of the double,
`b ⊗ (x ⊗ y) ↦ b • ((1 ⊗ x) ⊗ (1 ⊗ y))`. -/
theorem toMonad_drinfeldDouble_comul (Z : Centralizer (FDRep k H)ᴹᵒᵖ) (s : Z.Structure) :
    Nonempty (s.toMonad ≅ (inductionMonad (DrinfeldDouble.inrBialgHom k H)).mop) ∧
      ∀ (X Y : FDRep k H) (b : DrinfeldDouble k H) (x : X.V) (y : Y.V),
        (Functor.OplaxMonoidal.δ (inductionMonad (DrinfeldDouble.inrBialgHom k H)).toFunctor X Y).1
            (inducedMk (DoubleCenter.inclusionHom k H) (X ⊗ Y) b (x ⊗ₜ[k] y)) =
          tensorRep (inducedObj (DoubleCenter.inclusionHom k H) X).ρ
            (inducedObj (DoubleCenter.inclusionHom k H) Y).ρ b
            (inducedMk (DoubleCenter.inclusionHom k H) X 1 x ⊗ₜ[k]
              inducedMk (DoubleCenter.inclusionHom k H) Y 1 y) :=
  ⟨(toMonad_drinfeldDouble k H Z s).map Subtype.val, fun X Y b x y =>
    inductionMonad_δ_inducedMk _ X Y b x y⟩

/-- Along that isomorphism the counit is the counit of the double, `b ⊗ t ↦ ε(b) t`. -/
theorem toMonad_drinfeldDouble_counit (Z : Centralizer (FDRep k H)ᴹᵒᵖ) (s : Z.Structure) :
    Nonempty (s.toMonad ≅ (inductionMonad (DrinfeldDouble.inrBialgHom k H)).mop) ∧
      ∀ (b : DrinfeldDouble k H) (t : k),
        (Functor.OplaxMonoidal.η (inductionMonad (DrinfeldDouble.inrBialgHom k H)).toFunctor).1
            (inducedMk (DoubleCenter.inclusionHom k H) (𝟙_ (FDRep k H)) b t) =
          Coalgebra.counit (R := k) b * t :=
  ⟨(toMonad_drinfeldDouble k H Z s).map Subtype.val, fun b t =>
    inductionMonad_counit_inducedMk _ b t⟩

end DrinfeldDouble

section Periodic

open PeriodicMap

/-- The values on the periodic maps, where there is no braiding: the monad sends `v` to the least
translation by an even integer above it, so the translation by one to that by two, which is not
its value at the unit tensored with it; its multiplication is invertible, and `v` carries a
module exactly when it is such a translation. -/
theorem toMonad_periodic (Z : Centralizer PeriodicMap) (s : Z.Structure) (v : PeriodicMap) :
    s.toMonad.obj v = v.bound ∧ s.toMonad.obj (shift 1) = shift 2 ∧
      s.toMonad.obj (shift 1) ≠ s.toMonad.obj (𝟙_ PeriodicMap) ⊗ shift 1 ∧
      IsIso (s.toMonad.μ.app v) ∧
      ((∃ A : s.toMonad.Algebra, A.A = v) ↔ v = v.bound) := by
  refine ⟨CentralizerFunctorSanity.obj_eq_bound Z v, (CentralizerFunctorSanity.obj_shift_one Z).1,
    (CentralizerFunctorSanity.obj_ne_tensor_unit Z).1,
    ⟨⟨s.toMonad.η.app (s.toMonad.obj v), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩,
    ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨A, rfl⟩
    have hle : A.A.bound ⟶ A.A :=
      eqToHom (CentralizerFunctorSanity.obj_eq_bound Z A.A).symm ≫ A.a
    have hge : A.A ⟶ A.A.bound :=
      s.toMonad.η.app A.A ≫ eqToHom (CentralizerFunctorSanity.obj_eq_bound Z A.A)
    exact PeriodicMap.ext (le_antisymm hge.down.1 hle.down.1)
      (le_antisymm hge.down.2 hle.down.2)
  · exact ⟨⟨v, eqToHom ((CentralizerFunctorSanity.obj_eq_bound Z v).trans h.symm),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩

end Periodic

section GroupAlgebra

open GroupAlgebraExample

attribute [local instance] rigid

/-- The representations have a centralizer with a structure, and its monad is not the identity
monad: the unit is not invertible. -/
theorem exists_toMonad_not_identity :
    ∃ (Z : Centralizer R) (s : Z.Structure), ¬ IsIso (s.toMonad.η.app (𝟙_ R)) ∧
      ¬ IsIso (Functor.OplaxMonoidal.η s.toMonad.toFunctor) :=
  ⟨sample, sample.centralStructure, not_isIso_unit _,
    fun h => not_iso_unit sample ⟨@asIso _ _ _ _ _ h⟩⟩

/-- The monad of the representations is not the identity monad. -/
theorem toMonad_not_identity (Z : Centralizer R) (s : Z.Structure) :
    ¬ IsIso (s.toMonad.η.app (𝟙_ R)) :=
  not_isIso_unit s

/-- The multiplication of the monad of the representations is not invertible. -/
theorem toMonad_mul_not_isIso (Z : Centralizer R) (s : Z.Structure) :
    ¬ IsIso (s.toMonad.μ.app (𝟙_ R)) :=
  not_isIso_mul s

/-- The counit of the opmonoidal functor of the representations is not invertible. -/
theorem not_isIso_counit (Z : Centralizer R) (s : Z.Structure) :
    ¬ IsIso (Functor.OplaxMonoidal.η s.toMonad.toFunctor) := fun h =>
  not_iso_unit Z ⟨@asIso _ _ _ _ (Functor.OplaxMonoidal.η s.toMonad.toFunctor) h⟩

/-- The multiplication follows the legs: two centralizers of the representations have the same
functor and the same unit, and monads with different multiplications. -/
theorem toMonad_mul_follows_legs :
    ∃ (Z Z' : Centralizer R) (s : Z.Structure) (s' : Z'.Structure),
      Z.functor = Z'.functor ∧ HEq s.toMonad.η s'.toMonad.η ∧
        ¬ HEq s.toMonad.μ s'.toMonad.μ :=
  exists_structures_same_unit

/-- The comultiplication follows the legs as well: two centralizers of the representations have
the same functor and the same unit and opmonoidal structures with different comultiplications, so
that the unit being opmonoidal does not determine the comultiplication. -/
theorem toMonad_comul_follows_legs :
    ∃ (Z Z' : Centralizer R) (s : Z.Structure) (s' : Z'.Structure),
      Z.functor = Z'.functor ∧ HEq s.toMonad.η s'.toMonad.η ∧
        ¬ HEq (Functor.OplaxMonoidal.δ s.toMonad.toFunctor (𝟙_ R) (𝟙_ R))
            (Functor.OplaxMonoidal.δ s'.toMonad.toFunctor (𝟙_ R) (𝟙_ R)) := by
  have hF : sample.functor = (sample.transport (scale sample)).functor :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun V W f => by
      change sample.map f = 𝟙 _ ≫ (sample.transport (scale sample)).map f ≫ 𝟙 _
      rw [sample.map_transport (scale sample) (scale_natural sample) f]
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ⟨sample, sample.transport (scale sample), sample.centralStructure,
    (sample.transport (scale sample)).centralStructure, hF,
    FurtherTheory.CentralHopfMonad.scaled_unit_heq _ _ hF, fun h => ?_⟩
  · exact FurtherTheory.CentralHopfMonad.scaled_comul_ne _ _ (eq_of_heq h).symm

end GroupAlgebra

end CategoryTheory.CentralHopfMonadSanity

end

noncomputable section

namespace CategoryTheory.CentralMonadSanity

open MonoidalCategory Limits Opposite

/-- A category with one object `pt`. -/
structure Pt : Type where

/-- The object. -/
abbrev Pt.pt : Pt := ⟨⟩

/-- The endomorphisms of `pt` are the integers modulo two under addition. -/
instance ptCategory : Category Pt where
  Hom _ _ := ZMod 2
  id _ := (0 : ZMod 2)
  comp {_ _ _} (f : ZMod 2) (g : ZMod 2) := (f + g : ZMod 2)
  id_comp f := zero_add (M := ZMod 2) f
  comp_id f := add_zero (M := ZMod 2) f
  assoc f g h := add_assoc (G := ZMod 2) f g h

/-- Morphisms can be compared. -/
instance (X Y : Pt) : DecidableEq (X ⟶ Y) := inferInstanceAs (DecidableEq (ZMod 2))

/-- There are two morphisms. -/
instance (X Y : Pt) : Fintype (X ⟶ Y) := inferInstanceAs (Fintype (ZMod 2))

/-- The tensor product of morphisms is the sum. -/
instance ptMonoidal : MonoidalCategory Pt where
  tensorObj _ _ := Pt.pt
  whiskerLeft _ _ _ (f : ZMod 2) := f
  whiskerRight {_ _} (f : ZMod 2) _ := f
  tensorHom {_ _ _ _} (f : ZMod 2) (g : ZMod 2) := (f + g : ZMod 2)
  tensorUnit := Pt.pt
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def f g := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := add_add_add_comm (G := ZMod 2) f₁ f₂ g₁ g₂
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    revert f₁ f₂ f₃
    cases X₁; cases X₂; cases X₃; cases Y₁; cases Y₂; cases Y₃
    decide
  leftUnitor_naturality {X Y} f := by revert f; cases X; cases Y; decide
  rightUnitor_naturality {X Y} f := by revert f; cases X; cases Y; decide
  pentagon W X Y Z := by cases W; cases X; cases Y; cases Z; decide
  triangle X Y := by cases X; cases Y; decide

/-- The only object is its own dual, with zero evaluation and coevaluation. -/
instance ptRigid : RightRigidCategory Pt where
  rightDual X :=
    { rightDual := Pt.pt
      exact :=
        { coevaluation' := (0 : ZMod 2)
          evaluation' := (0 : ZMod 2)
          coevaluation_evaluation' := by cases X; decide
          evaluation_coevaluation' := by cases X; decide } }

/-- A centralizer of `Pt`: the coend is `pt`, with all legs one. -/
def ptCentralizer : Centralizer Pt where
  cowedge V := Cowedge.mk (F := conjBifunctor V) Pt.pt (fun _ => (1 : ZMod 2)) fun X Y f => by
    revert f; cases V; cases X; cases Y; decide
  isColimit V := Multicofork.IsColimit.mk _
    (fun s => ((1 : ZMod 2) + Multicofork.π s Pt.pt : ZMod 2))
    (fun s j => by
      cases j
      exact (add_assoc (G := ZMod 2) 1 1 _).symm.trans (zero_add (M := ZMod 2) _))
    (fun s m hm => ((add_assoc (G := ZMod 2) 1 1 m).symm.trans (zero_add (M := ZMod 2) m)).symm.trans
      (congrArg (fun t : ZMod 2 => 1 + t) (hm Pt.pt)))

/-- The functor of this centralizer is the identity on morphisms. -/
theorem ptCentralizer_map {X Y : Pt} (f : X ⟶ Y) : ptCentralizer.map f = f := by
  have h := ptCentralizer.ι_map f Pt.pt
  cases X; cases Y
  revert h
  generalize ptCentralizer.map f = b
  revert b f
  decide

/-- Its structure, with all four maps one. -/
def ptStructure : ptCentralizer.Structure where
  μ :=
    { app := fun _ => (1 : ZMod 2)
      naturality := fun X Y f => by
        cases X; cases Y
        change ptCentralizer.map (ptCentralizer.map f) ≫ _ = _ ≫ ptCentralizer.map f
        rw [ptCentralizer_map, ptCentralizer_map]
        revert f
        decide }
  η :=
    { app := fun _ => (1 : ZMod 2)
      naturality := fun X Y f => by
        cases X; cases Y
        change f ≫ _ = _ ≫ ptCentralizer.map f
        rw [ptCentralizer_map]
        revert f
        decide }
  δ _ _ := (1 : ZMod 2)
  ε := (1 : ZMod 2)
  δ_natural {V V' W W'} f g := by
    cases V; cases V'; cases W; cases W'
    change ptCentralizer.map _ ≫ _ =
      _ ≫ MonoidalCategoryStruct.tensorHom (ptCentralizer.map f) (ptCentralizer.map g)
    rw [ptCentralizer_map, ptCentralizer_map, ptCentralizer_map]
    revert f g
    decide
  ι_μ V X Y := by cases V; cases X; cases Y; decide
  η_eq V := by cases V; decide
  ι_δ V W X := by cases V; cases W; cases X; decide
  ι_ε X := by cases X; decide

/-- The unit of the monad of this centralizer is the unit of the structure, not an identity. -/
theorem pt_toMonad_unit :
    ptStructure.toMonad.η.app Pt.pt = (1 : ZMod 2) :=
  rfl

/-- Its multiplication is that of the structure, not an identity. -/
theorem pt_toMonad_mul :
    ptStructure.toMonad.μ.app Pt.pt = (1 : ZMod 2) :=
  rfl

/-- The comultiplication of its opmonoidal functor is that of the structure, not an identity. -/
theorem pt_oplaxMonoidal_comul :
    Functor.OplaxMonoidal.δ ptStructure.toMonad.toFunctor Pt.pt Pt.pt = (1 : ZMod 2) :=
  rfl

/-- The counit of its opmonoidal functor is that of the structure, not an identity. -/
theorem pt_oplaxMonoidal_counit :
    Functor.OplaxMonoidal.η ptStructure.toMonad.toFunctor = (1 : ZMod 2) :=
  rfl

/-- A second centralizer of `Pt`: the coend is `pt`, with all legs zero. -/
def ptCentralizerZero : Centralizer Pt where
  cowedge V := Cowedge.mk (F := conjBifunctor V) Pt.pt (fun _ => (0 : ZMod 2)) fun X Y f => by
    revert f; cases V; cases X; cases Y; decide
  isColimit V := Multicofork.IsColimit.mk _
    (fun s => (Multicofork.π s Pt.pt : ZMod 2))
    (fun s j => by
      cases j
      exact zero_add (M := ZMod 2) _)
    (fun s m hm => (zero_add (M := ZMod 2) m).symm.trans (hm Pt.pt))

/-- The functor of the second centralizer is the identity on morphisms. -/
theorem ptCentralizerZero_map {X Y : Pt} (f : X ⟶ Y) : ptCentralizerZero.map f = f := by
  have h := ptCentralizerZero.ι_map f Pt.pt
  cases X; cases Y
  revert h
  generalize ptCentralizerZero.map f = b
  revert b f
  decide

/-- The two centralizers have the same functor. -/
theorem ptCentralizer_functor_eq : ptCentralizer.functor = ptCentralizerZero.functor :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun X Y f => by
    change ptCentralizer.map f = 𝟙 _ ≫ ptCentralizerZero.map f ≫ 𝟙 _
    rw [ptCentralizer_map, ptCentralizerZero_map, Category.id_comp, Category.comp_id]

/-- Its structure, with all four maps zero. -/
def ptStructureZero : ptCentralizerZero.Structure where
  μ :=
    { app := fun _ => (0 : ZMod 2)
      naturality := fun X Y f => by
        cases X; cases Y
        change ptCentralizerZero.map (ptCentralizerZero.map f) ≫ _ =
          _ ≫ ptCentralizerZero.map f
        rw [ptCentralizerZero_map, ptCentralizerZero_map]
        revert f
        decide }
  η :=
    { app := fun _ => (0 : ZMod 2)
      naturality := fun X Y f => by
        cases X; cases Y
        change f ≫ _ = _ ≫ ptCentralizerZero.map f
        rw [ptCentralizerZero_map]
        revert f
        decide }
  δ _ _ := (0 : ZMod 2)
  ε := (0 : ZMod 2)
  δ_natural {V V' W W'} f g := by
    cases V; cases V'; cases W; cases W'
    change ptCentralizerZero.map _ ≫ _ =
      _ ≫ MonoidalCategoryStruct.tensorHom (ptCentralizerZero.map f) (ptCentralizerZero.map g)
    rw [ptCentralizerZero_map, ptCentralizerZero_map, ptCentralizerZero_map]
    revert f g
    decide
  ι_μ V X Y := by cases V; cases X; cases Y; decide
  η_eq V := by cases V; decide
  ι_δ V W X := by cases V; cases W; cases X; decide
  ι_ε X := by cases X; decide

/-- Unit and multiplication of the monad follow the legs of the centralizer: they are one for the
legs one and zero for the legs zero, although both centralizers have one functor and both pairs
satisfy the laws of a monad on it. -/
theorem pt_toMonad_follows_legs :
    ptStructure.toMonad.η.app Pt.pt = (1 : ZMod 2) ∧
      ptStructure.toMonad.μ.app Pt.pt = (1 : ZMod 2) ∧
      ptStructureZero.toMonad.η.app Pt.pt = (0 : ZMod 2) ∧
      ptStructureZero.toMonad.μ.app Pt.pt = (0 : ZMod 2) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Comultiplication and counit follow the legs as well, although both pairs are opmonoidal
structures on the one functor. -/
theorem pt_oplaxMonoidal_follows_legs :
    Functor.OplaxMonoidal.δ ptStructure.toMonad.toFunctor Pt.pt Pt.pt = (1 : ZMod 2) ∧
      Functor.OplaxMonoidal.η ptStructure.toMonad.toFunctor = (1 : ZMod 2) ∧
      Functor.OplaxMonoidal.δ ptStructureZero.toMonad.toFunctor Pt.pt Pt.pt = (0 : ZMod 2) ∧
      Functor.OplaxMonoidal.η ptStructureZero.toMonad.toFunctor = (0 : ZMod 2) :=
  ⟨rfl, rfl, rfl, rfl⟩

end CategoryTheory.CentralMonadSanity

end
