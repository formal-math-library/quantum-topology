import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.PointedBraided.SelfBraiding
import Canon.Lemmas.TensorCat.PointedBraided.Transport
import Canon.TensorCat.PreMetricGroupOf

/-!
# The pre-metric group of a pointed braided fusion category

Drinfeld, Gelaki, Nikshych and Ostrik (*On braided fusion categories I*, 2.11) attach to a pointed
braided fusion category the group of its classes of simple objects, with the braiding of a simple
object with itself as its quadratic form.

* `Checks.PreMetricGroup.IsClassMap`: a map that sends a simple object to its class, for a
  pre-metric group obtained in this way.
* `Checks.PreMetricGroup.isPreMetricGroupOf_iff`: the pre-metric groups of the category are those
  with such a map.
* `Checks.PreMetricGroup.IsClassMap.doubleBraiding`: the double braiding of two simple objects is
  the value of the bicharacter of the form at their classes.
* `Checks.PreMetricGroup.IsClassMap.exists_hom`: a braided functor induces exactly one
  homomorphism of the groups that follows it on the classes of simple objects, and this
  homomorphism carries one quadratic form to the other.
-/

universe w v v' u u' x x'

namespace Checks.PreMetricGroup

open CategoryTheory MonoidalCategory TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C]

/-- The map `cl` identifies the isomorphism classes of simple objects with the elements of the
pre-metric group `P`, the tensor product with the sum, and the braiding of a simple object with
itself with the value of the quadratic form at its class. -/
structure IsClassMap (P : _root_.PreMetricGroup.{x} kˣ) (cl : {X : C // Simple X} → P.carrier) :
    Prop where
  surjective : Function.Surjective cl
  eq_iff : ∀ X Y, cl X = cl Y ↔ Nonempty (X.1 ≅ Y.1)
  tensor : ∀ X Y Z, Nonempty (Z.1 ≅ X.1 ⊗ Y.1) → cl Z = cl X + cl Y
  braiding : ∀ X, (β_ X.1 X.1).hom = ((P.form (cl X)).toMul : k) • 𝟙 (X.1 ⊗ X.1)

variable [IsAlgClosed k] [IsFusion k C] {P : _root_.PreMetricGroup.{x} kˣ}

/-- The pre-metric groups of a pointed braided fusion category are its group of classes of simple
objects with the braiding of a simple object with itself. -/
theorem isPreMetricGroupOf_iff (hC : IsPointed C) : IsPreMetricGroupOf k C P ↔
    ∃ cl : {X : C // Simple X} → P.carrier, IsClassMap P cl := by
  refine ⟨fun ⟨f, hf, hb⟩ => ?_, fun ⟨cl, h⟩ => ?_⟩
  · choose g hg using fun X : {X : C // Simple X} => hf.exists_iso X.1 X.2
    refine ⟨fun X => (g X).toAdd, fun a => ?_, fun X Y => ?_, fun X Y Z ⟨e⟩ => ?_, fun X => ?_⟩
    · let X : {X : C // Simple X} := ⟨f (Multiplicative.ofAdd a), hf.simple _⟩
      exact ⟨X, congrArg Multiplicative.toAdd (hf.nonempty_iso_iff.1 (hg X)).symm⟩
    · refine Multiplicative.toAdd.injective.eq_iff.trans ⟨fun hXY => ?_, fun ⟨e⟩ => ?_⟩
      · exact ⟨(hg X).some ≪≫ eqToIso (congrArg f hXY) ≪≫ (hg Y).some.symm⟩
      · exact hf.eq_of_iso ((hg X).some.symm ≪≫ e ≪≫ (hg Y).some)
    · refine congrArg Multiplicative.toAdd (hf.eq_of_iso (g := g Z) (h := g X * g Y) ?_)
      exact (hg Z).some.symm ≪≫ e ≪≫ ((hg X).some ⊗ᵢ (hg Y).some) ≪≫ (hf.tensor_iso _ _).some
    · exact hb _ _ (hg X)
  · choose f hf using h.surjective
    have key (X : C) (hX : Simple X) (a : P.carrier) :
        Nonempty (X ≅ (f a).1) ↔ cl ⟨X, hX⟩ = a := by
      rw [← h.eq_iff ⟨X, hX⟩ (f a), hf]
    refine ⟨fun a => (f a.toAdd).1, ⟨fun a => (f a.toAdd).2, fun X hX => ?_, fun a b => ?_, hC,
      inferInstance⟩, fun a X ⟨e⟩ => ?_⟩
    · exact ⟨Multiplicative.ofAdd (cl ⟨X, hX⟩), (key X hX _).2 rfl, fun b hb =>
        congrArg Multiplicative.ofAdd ((key X hX _).1 hb).symm⟩
    · have := (f a.toAdd).2
      have := (f b.toAdd).2
      have hs := (hC _ (f a.toAdd).2).simple_tensor_left k (f b.toAdd).1
      refine (key _ hs _).2 ((h.tensor (f a.toAdd) (f b.toAdd) ⟨_, hs⟩ ⟨Iso.refl _⟩).trans ?_)
      rw [hf, hf]
      rfl
    · have hX : Simple X := @Simple.of_iso _ _ _ _ _ (f a.toAdd).2 e
      rw [← (key X hX _).1 ⟨e⟩]
      exact h.braiding ⟨X, hX⟩

namespace IsClassMap

variable {cl : {X : C // Simple X} → P.carrier}

/-- The double braiding of two simple objects of a pointed braided fusion category is the value
of the bicharacter `b (a, a') = q (a + a') / (q a * q a')` at their classes. -/
theorem doubleBraiding (h : IsClassMap P cl) (hC : IsPointed C) (X Y : {X : C // Simple X}) :
    (β_ X.1 Y.1).hom ≫ (β_ Y.1 X.1).hom =
      ((P.form.polarBilin (cl X) (cl Y)).toMul : k) • 𝟙 (X.1 ⊗ Y.1) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := X.2
  have := Y.2
  have hs := (hC _ X.2).simple_tensor_left k Y.1
  have ht := (hC _ Y.2).simple_tensor_left k X.1
  obtain ⟨m, hm⟩ := endomorphism_simple_eq_smul_id k ((β_ X.1 Y.1).hom ≫ (β_ Y.1 X.1).hom)
  have h1 := (h.braiding ⟨_, ht⟩).symm.trans
    (braiding_tensor_self_of_smul (h.braiding Y) (h.braiding X) hm.symm)
  have hst := (hC _ ht).simple_tensor_left k (Y.1 ⊗ X.1)
  have h2 := smul_id_injective_of_simple _ h1
  rw [h.tensor Y X ⟨_, ht⟩ ⟨Iso.refl _⟩, add_comm] at h2
  rw [← hm, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, toMul_sub, toMul_sub,
    Units.val_div_eq_div_val, Units.val_div_eq_div_val, h2]
  congr 1
  field_simp

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D] {P' : _root_.PreMetricGroup.{x'} kˣ}
  {cl' : {X : D // Simple X} → P'.carrier}

/-- A braided functor of pointed braided fusion categories induces exactly one map of their
pre-metric groups that follows it on the classes of simple objects; this map is a homomorphism
and carries one quadratic form to the other. -/
theorem exists_hom (h : IsClassMap P cl) (hC : IsPointed C) (h' : IsClassMap P' cl') (F : C ⥤ D)
    [F.Braided] [F.Additive] [F.Linear k] :
    ∃ φ : P.carrier →+ P'.carrier, (∀ a, P'.form (φ a) = P.form a) ∧
      ∀ ψ : P.carrier → P'.carrier,
        (∀ X Y, Nonempty (Y.1 ≅ F.obj X.1) → cl' Y = ψ (cl X)) ↔ ψ = φ := by
  choose f hf using h.surjective
  have hF (X : {X : C // Simple X}) : Simple (F.obj X.1) := by
    have := IsFusion.simple_unit k D
    have := ((hC _ X.2).map F).simple_tensor_left k (𝟙_ D)
    exact Simple.of_iso (ρ_ (F.obj X.1)).symm
  let φ (a : P.carrier) : P'.carrier := cl' ⟨F.obj (f a).1, hF _⟩
  have hφ (X : {X : C // Simple X}) (Y : {Y : D // Simple Y}) (e : Nonempty (Y.1 ≅ F.obj X.1)) :
      cl' Y = φ (cl X) := by
    obtain ⟨i⟩ := (h.eq_iff X (f (cl X))).1 (hf _).symm
    exact (h'.eq_iff _ _).2 ⟨e.some ≪≫ F.mapIso i⟩
  refine ⟨AddMonoidHom.mk' φ fun a b => ?_, fun a => ?_, fun ψ => ⟨fun hψ => ?_, ?_⟩⟩
  · have := (f b).2
    have hs := (hC _ (f a).2).simple_tensor_left k (f b).1
    have h1 := h.tensor (f a) (f b) ⟨_, hs⟩ ⟨Iso.refl _⟩
    rw [hf, hf] at h1
    rw [← h1, ← hφ ⟨_, hs⟩ ⟨_, hF _⟩ ⟨Iso.refl _⟩]
    exact h'.tensor _ _ _ ⟨(Functor.Monoidal.μIso F _ _).symm⟩
  · have := hF (f a)
    have hs := ((hC _ (f a).2).map F).simple_tensor_left k (F.obj (f a).1)
    have h1 := (h'.braiding ⟨F.obj (f a).1, hF _⟩).symm.trans
      (map_braiding_self_eq_smul F (h.braiding (f a)))
    have h2 := Units.ext (smul_id_injective_of_simple _ h1)
    rw [hf] at h2
    exact h2
  · funext a
    exact (congrArg ψ (hf a)).symm.trans (hψ (f a) ⟨_, hF _⟩ ⟨Iso.refl _⟩).symm
  · rintro rfl
    exact hφ

end IsClassMap

end Checks.PreMetricGroup
