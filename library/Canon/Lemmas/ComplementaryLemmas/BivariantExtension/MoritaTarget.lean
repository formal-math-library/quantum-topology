/-
The Morita bicategory as a target of the bivariant extension.
-/
import Canon.Lemmas.ComplementaryLemmas.BivariantExtension.Cotensor
import Canon.Lemmas.ComplementaryLemmas.BivariantExtension.LocallyPresentable
import Canon.Lemmas.ComplementaryLemmas.BivariantExtension.Tensor
import Canon.Lemmas.ComplementaryLemmas.BivariantExtension.TensorHom

/-!
# The Morita bicategory as a target of the bivariant extension

Gaitsgory and Rozenblyum extend a functor out of a category of correspondences when the
hom-categories of its target are presentable and pointed, composition preserves colimits in each
variable, and the target has a zero object and tensors and cotensors with the arrow. For a
commutative ring `k` the Morita bicategory of `k`-algebras, bimodules and maps of bimodules has
these properties.
-/

universe u

open CategoryTheory Limits Morita Bicategory

namespace ComplementaryLemmas.BivariantExtension

variable {k : Type u} [CommRing k]

/-- The zero bimodule. -/
def zeroBimodule (A B : Alg2.{u} k) : A ⟶ B :=
  BimoduleCat.of (X := PUnit.{u + 1})
    { lsmul := AlgHom.ofLinearMap 0 (LinearMap.ext fun _ => rfl)
        fun _ _ => LinearMap.ext fun _ => rfl
      rsmul := AlgHom.ofLinearMap 0 (LinearMap.ext fun _ => rfl)
        fun _ _ => LinearMap.ext fun _ => rfl
      lsmul_rsmul := fun _ _ _ => rfl }

/-- A bimodule with one element is a zero object. -/
theorem isZero_of_subsingleton {A B : Alg2.{u} k} (M : A ⟶ B) [Subsingleton M.carrier] :
    IsZero M where
  unique_to N := ⟨⟨⟨BimoduleCat.Hom.mk' 0
      ⟨fun _ _ => (map_zero _).symm, fun _ _ => (map_zero _).symm⟩⟩,
    fun f => BimoduleCat.Hom.ext (LinearMap.ext fun x => by
      rw [Subsingleton.elim x 0, map_zero, map_zero])⟩⟩
  unique_from N := ⟨⟨⟨BimoduleCat.Hom.mk' 0
      ⟨fun _ _ => (map_zero _).symm, fun _ _ => (map_zero _).symm⟩⟩,
    fun f => BimoduleCat.Hom.ext (LinearMap.ext fun x => Subsingleton.elim _ _)⟩⟩

/-- The categories of bimodules are pointed. -/
theorem hasZeroObject_bimodules (A B : Alg2.{u} k) : HasZeroObject (A ⟶ B) :=
  ⟨⟨zeroBimodule A B, @isZero_of_subsingleton k _ A B _ (inferInstanceAs (Subsingleton PUnit))⟩⟩

variable (k) in
/-- The zero algebra. -/
abbrev zeroAlg : Alg2.{u} k := Alg2.of k PUnit.{u + 1}

/-- The bimodules over the zero algebra on the left are zero. -/
theorem isZero_of_zeroAlg_left {A : Alg2.{u} k} (M : zeroAlg k ⟶ A) : IsZero M :=
  @isZero_of_subsingleton k _ _ _ M ⟨fun x y => by
    have h (z : M.carrier) : z = 0 := by
      have h₁ : M.str.lsmul 1 z = z := by rw [map_one, Module.End.one_apply]
      have h₂ : M.str.lsmul 0 z = 0 := by rw [map_zero, LinearMap.zero_apply]
      exact h₁.symm.trans h₂
    rw [h x, h y]⟩

/-- The bimodules over the zero algebra on the right are zero. -/
theorem isZero_of_zeroAlg_right {A : Alg2.{u} k} (M : A ⟶ zeroAlg k) : IsZero M :=
  @isZero_of_subsingleton k _ _ _ M ⟨fun x y => by
    have h (z : M.carrier) : z = 0 := by
      have h₁ : M.str.rsmul 1 z = z := by rw [map_one, Module.End.one_apply]
      have h₂ : M.str.rsmul 0 z = 0 := by rw [map_zero, LinearMap.zero_apply]
      exact h₁.symm.trans h₂
    rw [h x, h y]⟩

/-- Two zero objects are isomorphic in exactly one way. -/
theorem nonempty_unique_iso {C : Type*} [Category C] {X Y : C} (hX : IsZero X) (hY : IsZero Y) :
    Nonempty (Unique (X ≅ Y)) :=
  ⟨⟨⟨hX.iso hY⟩, fun _ => Iso.ext (hX.eq_of_src _ _)⟩⟩

variable (k) in
/-- The zero algebra is a zero object of the Morita bicategory: the maps from it and to it form a
contractible groupoid. -/
theorem exists_zero_alg2 : ∃ Z : Alg2.{u} k, ∀ A : Alg2.{u} k,
    (Nonempty (Z ⟶ A) ∧ ∀ f g : Z ⟶ A, Nonempty (Unique (f ≅ g))) ∧
      (Nonempty (A ⟶ Z) ∧ ∀ f g : A ⟶ Z, Nonempty (Unique (f ≅ g))) :=
  ⟨zeroAlg k, fun A =>
    ⟨⟨⟨zeroBimodule _ A⟩, fun f g =>
      nonempty_unique_iso (isZero_of_zeroAlg_left f) (isZero_of_zeroAlg_left g)⟩,
    ⟨⟨zeroBimodule A _⟩, fun f g =>
      nonempty_unique_iso (isZero_of_zeroAlg_right f) (isZero_of_zeroAlg_right g)⟩⟩⟩

/-- The core of an equivalence is an equivalence. -/
theorem isEquivalence_core {C D : Type*} [Category C] [Category D] (F : C ⥤ D) [F.IsEquivalence] :
    F.core.IsEquivalence :=
  F.asEquivalence.core.isEquivalence_functor

/-- The Morita bicategory has tensors with the arrow. -/
theorem exists_tensor_alg2 (A : Alg2.{u} k) : ∃ (T : Alg2.{u} k) (i₀ i₁ : A ⟶ T) (u : i₀ ⟶ i₁),
    ∀ B : Alg2.{u} k, (precompArrow u B).core.IsEquivalence :=
  ⟨triangularAlg A, lowRowHom A, topRowHom A, rowMap A, fun _ => isEquivalence_core _⟩

/-- The Morita bicategory has cotensors with the arrow. -/
theorem exists_cotensor_alg2 (A : Alg2.{u} k) : ∃ (T : Alg2.{u} k) (p₀ p₁ : T ⟶ A) (u : p₀ ⟶ p₁),
    ∀ C : Alg2.{u} k, (postcompArrow C u).core.IsEquivalence :=
  ⟨triangularAlg A, leftColumnHom A, rightColumnHom A, columnMap A, fun _ => isEquivalence_core _⟩

/-- The conditions that Gaitsgory and Rozenblyum put on the target of the bivariant extension, for
the Morita bicategory: presentable (with respect to the sets of the universe of the algebras) and
pointed hom-categories, composition preserving colimits in each variable, a zero object, and tensors
and cotensors with the arrow. -/
theorem bivariantExtensionTarget_alg2 :
    (∀ A B : Alg2.{u} k, IsLocallyPresentable.{u} (A ⟶ B) ∧ HasZeroObject (A ⟶ B)) ∧
    (∀ {A' A : Alg2.{u} k} (B : Alg2.{u} k) (M : A' ⟶ A),
      PreservesColimitsOfSize.{u, u} (precomp B M)) ∧
    ∀ (A : Alg2.{u} k) {B B' : Alg2.{u} k} (N : B ⟶ B'),
      PreservesColimitsOfSize.{u, u} (postcomp A N) :=
  ⟨fun _ _ => ⟨isLocallyPresentable_bimoduleCat, hasZeroObject_bimodules _ _⟩,
    fun B M => have := isLeftAdjoint_precomp (C := B) M; inferInstance,
    fun A _ _ N => have := isLeftAdjoint_postcomp (A := A) N; inferInstance⟩

end ComplementaryLemmas.BivariantExtension
