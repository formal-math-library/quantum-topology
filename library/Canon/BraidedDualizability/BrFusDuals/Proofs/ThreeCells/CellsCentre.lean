/-
Generalised inverses in the Drinfeld centre of an ind-completion of a multifusion category.
-/
import Canon.Lemmas.DrinfeldCenter.CharZeroSeparable
import Canon.Lemmas.Semisimple.Projective
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Centralizer

/-!
# Generalised inverses at compact objects of a Drinfeld centre

Let `C` be the ind-completion of a multifusion category in characteristic zero. The compact
objects form a multifusion category, whose Drinfeld centre has all morphisms von Neumann regular.
A morphism between compact objects commutes with half-braidings as soon as it does so at the
compact objects, as the tensor product is cocontinuous. So every morphism of the centre of `C`
between objects with compact underlying objects is regular.

* `BraidedDualizability.ThreeCells.isMultifusion_of_isMultifusionCategory`: the two notions of
  a multifusion category agree in this direction.
* `BraidedDualizability.ThreeCells.exists_comp_comp_eq_of_compact`: regularity.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Corollary 2.6.8.
-/

namespace BraidedDualizability.ThreeCells

open CategoryTheory Limits MonoidalCategory TensorCat

universe w v u

attribute [local instance] Cardinal.fact_isRegular_aleph0

section Multifusion

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- A multifusion category given by semisimplicity through finite direct sums is one given as a
semisimple finite multitensor category. -/
theorem isMultifusion_of_isMultifusionCategory [Canon.IsMultifusionCategory k C] :
    IsMultifusion k C :=
  have hC : ∀ Y : C, IsSemisimpleObject Y := fun Y => by
    obtain ⟨n, S, hS, b, hb, he⟩ := Canon.IsSemisimpleCategory.isSemisimpleObject Y
    exact IsSemisimpleObject.of_bicone ⟨n, S, b, hS, hb, he⟩
  { abelian := ⟨inferInstance, rfl⟩
    finite_hom := fun X Y => Canon.IsMultifusionCategory.finiteDimensional_hom X Y
    hasFiniteLength := fun X => by
      have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
      obtain ⟨n, S, hS, b, hb, he⟩ := Canon.IsSemisimpleCategory.isSemisimpleObject X
      exact hasFiniteLength_of_exists_bicone_simple ⟨n, S, b, hS, hb, he⟩
    rigid := ⟨inferInstance⟩
    monoidalPreadditiveB := inferInstance
    monoidalLinear := inferInstance
    isSemisimpleObject := hC
    enoughProjectives := ⟨fun X =>
      have := CategoryTheory.Semisimple.projective_of_isSemisimple hC X
      ⟨{ p := X, f := 𝟙 X }⟩⟩
    finite_simples := by
      have := Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
      refine ⟨Nat.card (Canon.SimpleClass C),
        fun i => ((Finite.equivFin (Canon.SimpleClass C)).symm i).rep,
        fun i => inferInstance, fun X hX => ?_⟩
      refine ⟨Finite.equivFin _ (Canon.SimpleClass.mk X), ?_⟩
      obtain ⟨e⟩ := Canon.SimpleClass.rep_mk X
      exact ⟨e.symm ≪≫ eqToIso (by simp only [Equiv.symm_apply_apply])⟩ }

end Multifusion

variable {k : Type w} [Field k] [CharZero k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- An object of the centre with compact underlying object, as an object of the centre of the
compact objects. -/
noncomputable def compactPart [(isCardinalPresentable C Cardinal.aleph0.{v}).IsMonoidal]
    (X : DrinfeldCenter C) (hX : IsFinitelyPresentable.{v} ((DrinfeldCenter.forget C).obj X)) :
    DrinfeldCenter (isCardinalPresentable C Cardinal.aleph0.{v}).FullSubcategory :=
  DrinfeldCenter.mk ⟨(DrinfeldCenter.forget C).obj X, hX⟩
    { β := fun U => ObjectProperty.isoMk _ (DrinfeldCenter.halfBraiding X U.obj)
      monoidal := fun U U' =>
        ObjectProperty.hom_ext _ (DrinfeldCenter.halfBraiding_tensor X U.obj U'.obj)
      naturality := fun f =>
        ObjectProperty.hom_ext _ (DrinfeldCenter.halfBraiding_naturality X f.hom) }

variable [Canon.IsIndMultifusionCategory k C]

include k in
/-- In characteristic zero a morphism of the Drinfeld centre of the ind-completion of a
multifusion category between objects with compact underlying objects is von Neumann regular. -/
theorem exists_comp_comp_eq_of_compact {X Y : DrinfeldCenter C}
    (hX : IsFinitelyPresentable.{v} ((DrinfeldCenter.forget C).obj X))
    (hY : IsFinitelyPresentable.{v} ((DrinfeldCenter.forget C).obj Y)) (φ : X ⟶ Y) :
    ∃ ψ : Y ⟶ X, φ ≫ ψ ≫ φ = φ := by
  let P := isCardinalPresentable C Cardinal.aleph0.{v}
  have : P.IsClosedUnderSubobjects :=
    Canon.IsIndFiniteSemisimple.isClosedUnderSubobjects_compact k
  have : P.IsClosedUnderQuotients :=
    Canon.IsIndFiniteSemisimple.isClosedUnderQuotients_compact k
  have : P.ContainsZero := Canon.IsIndFiniteSemisimple.containsZero_compact
  have : P.IsClosedUnderFiniteProducts :=
    Canon.IsIndFiniteSemisimple.isClosedUnderFiniteProducts_compact k
  have : P.IsMonoidal := Canon.IsIndMultifusionCategory.isMonoidal_compact k
  obtain ⟨_⟩ := Canon.IsIndMultifusionCategory.nonempty_rigidCategory_compact k (C := C)
  have : Canon.IsMultifusionCategory k P.FullSubcategory :=
    Canon.IsIndMultifusionCategory.isMultifusionCategory_compact k
  have : IsMultifusion k P.FullSubcategory := isMultifusion_of_isMultifusionCategory k _
  let φ₀ : compactPart X hX ⟶ compactPart Y hY :=
    DrinfeldCenter.homMk (ObjectProperty.homMk ((DrinfeldCenter.forget C).map φ)) fun U =>
      ObjectProperty.hom_ext _ (DrinfeldCenter.halfBraiding_comm φ U.obj)
  obtain ⟨ψ₀, hψ₀⟩ := DrinfeldCenter.exists_comp_comp_eq_of_charZero k φ₀
  let a : (DrinfeldCenter.forget C).obj Y ⟶ (DrinfeldCenter.forget C).obj X :=
    ((DrinfeldCenter.forget _).map ψ₀).hom
  have := Canon.IsIndMultifusionCategory.preservesColimits_tensorLeft (k := k)
    ((DrinfeldCenter.forget C).obj Y)
  let η : tensorLeft ((DrinfeldCenter.forget C).obj Y) ⟶
      tensorRight ((DrinfeldCenter.forget C).obj X) :=
    { app := fun U => a ▷ U ≫ (DrinfeldCenter.halfBraiding X U).hom
      naturality := fun U U' f => by
        dsimp
        rw [whisker_exchange_assoc, DrinfeldCenter.halfBraiding_naturality, Category.assoc] }
  let η' : tensorLeft ((DrinfeldCenter.forget C).obj Y) ⟶
      tensorRight ((DrinfeldCenter.forget C).obj X) :=
    { app := fun U => (DrinfeldCenter.halfBraiding Y U).hom ≫ U ◁ a
      naturality := fun U U' f => by
        dsimp
        rw [DrinfeldCenter.halfBraiding_naturality_assoc, Category.assoc, whisker_exchange] }
  have hη : η = η' := Canon.IsIndFiniteSemisimple.natTrans_ext_compact k fun U hU =>
    congrArg (·.hom) (DrinfeldCenter.halfBraiding_comm ψ₀ (⟨U, hU⟩ : P.FullSubcategory))
  refine ⟨DrinfeldCenter.homMk a fun U => congrArg (fun t => t.app U) hη, ?_⟩
  apply DrinfeldCenter.hom_ext
  simp only [Functor.map_comp, DrinfeldCenter.forget_map_homMk]
  exact congrArg (·.hom) (congrArg (DrinfeldCenter.forget _).map hψ₀)

end BraidedDualizability.ThreeCells
