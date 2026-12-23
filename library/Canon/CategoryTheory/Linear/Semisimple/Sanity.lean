import Canon.CategoryTheory.Linear.Semisimple
import Canon.Lemmas.TensorCat.CoproductNoetherian
import Canon.Lemmas.TensorCat.CyclicTwoRep
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.ModuleLength
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SemisimpleModuleCat
import Canon.Lemmas.TensorCat.SimpleBicone
import Canon.TensorCat.Basic
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.Data.ZMod.Basic

/-!
# Tests for semisimple objects, presemisimple and semisimple categories

* General facts: a zero object and a simple object are semisimple, semisimplicity is invariant
  under isomorphism, a nonzero semisimple object has a simple direct summand, and in a
  presemisimple category the endomorphisms of a simple object have no zero divisors.
* Example: the finite-dimensional vector spaces over a field form a semisimple category.
* Non-examples: the abelian group `ℤ` is not a semisimple object; the one-object category on
  the ring `ℤ/4` satisfies the decomposition clause but not the composition clause of
  presemisimplicity; the one-object category on the field `ℤ/3` is presemisimple but not
  semisimple, having no zero object; the category of abelian groups is additive and idempotent
  complete but not semisimple.
* Schur's lemma: in a presemisimple category a morphism between simple objects that is not zero
  is invertible. So a presemisimple category with finite biproducts is idempotent complete.
* Maschke's theorem: the finite-dimensional representations of a finite group form a semisimple
  category when the order of the group is invertible; in characteristic two those of the group of
  order two do not.
* Link with `TensorCat.IsSemisimpleObject`, a finite direct sum of simple objects: the two
  notions agree, so a presemisimple category is semisimple in the sense of
  `TensorCat.IsSemisimple`. For abelian categories the two notions of a semisimple category agree.
-/

namespace CategoryTheory

universe v u

open Limits

section General

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A zero object is semisimple: it is the empty direct sum. -/
theorem isSemisimpleObject_of_isZero {X : C} (h : IsZero X) : IsSemisimpleObject X :=
  ⟨0, Fin.elim0,
    { pt := X
      π := fun i => i.elim0
      ι := fun i => i.elim0
      ι_π := fun i => i.elim0 }, fun i => i.elim0,
    ⟨isBilimitOfTotal _ (by rw [Fin.sum_univ_zero]; exact h.eq_of_src _ _)⟩, ⟨Iso.refl _⟩⟩

/-- A simple object is semisimple: it is a direct sum with one summand. -/
theorem isSemisimpleObject_of_simple (X : C) [Simple X] : IsSemisimpleObject X :=
  ⟨1, fun _ => X,
    { pt := X
      π := fun _ => 𝟙 X
      ι := fun _ => 𝟙 X
      ι_π := fun i j => by rw [Subsingleton.elim i j]; simp }, fun _ => inferInstance,
    ⟨isBilimitOfTotal _ (by simp)⟩, ⟨Iso.refl _⟩⟩

/-- Semisimplicity of an object is invariant under isomorphism. -/
theorem IsSemisimpleObject.of_iso {X Y : C} (h : IsSemisimpleObject X) (e : X ≅ Y) :
    IsSemisimpleObject Y := by
  obtain ⟨n, S, b, hS, hb, ⟨i⟩⟩ := h
  exact ⟨n, S, b, hS, hb, ⟨i ≪≫ e⟩⟩

/-- A semisimple object that is not zero has a simple direct summand: a simple object `S` with
maps `ι : S ⟶ X` and `π : X ⟶ S` such that `ι ≫ π = 𝟙 S`. -/
theorem IsSemisimpleObject.exists_simple_retract {X : C} (h : IsSemisimpleObject X)
    (hX : ¬IsZero X) : ∃ (S : C) (_ : Simple S) (ι : S ⟶ X) (π : X ⟶ S), ι ≫ π = 𝟙 S := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  rcases n with _ | n
  · refine absurd ((IsZero.iff_id_eq_zero _).2 ?_) hX
    have h0 : 𝟙 b.pt = 0 := by rw [← IsBilimit.total hb, Fin.sum_univ_zero]
    rw [← cancel_epi e.hom, Category.comp_id, comp_zero, ← Category.id_comp e.hom, h0, zero_comp]
  · exact ⟨S 0, hS 0, b.ι 0 ≫ e.hom, e.inv ≫ b.π 0, by simp⟩

/-- In a presemisimple category the endomorphisms of a simple object have no zero divisors. -/
theorem IsPresemisimple.noZeroDivisors_end [IsPresemisimple C] (S : C) [Simple S] :
    NoZeroDivisors (End S) :=
  ⟨fun {f g} h => by
    by_contra hfg
    rw [not_or] at hfg
    exact IsPresemisimple.comp_ne_zero (f := g) (g := f) hfg.2 hfg.1 h⟩

/-- Schur's lemma in a presemisimple category: a morphism between simple objects that is not
zero is an isomorphism. It is a monomorphism, because a morphism into its source that it kills is
zero on each simple summand of the domain by the composition clause, and a monomorphism into a
simple object that is not zero is invertible. -/
theorem IsPresemisimple.isIso_of_ne_zero [IsPresemisimple C] {S T : C} [Simple S] [Simple T]
    (f : S ⟶ T) (hf : f ≠ 0) : IsIso f := by
  have : Mono f := by
    refine ⟨fun {X} g h hgh => ?_⟩
    obtain ⟨n, A, b, hA, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
    have hd : (g - h) ≫ f = 0 := by rw [Preadditive.sub_comp, hgh, sub_self]
    have hi : ∀ i, b.ι i ≫ e.hom ≫ (g - h) = 0 := fun i => by
      have := hA i
      by_contra hne
      exact IsPresemisimple.comp_ne_zero hne hf (by rw [Category.assoc, Category.assoc, hd,
        comp_zero, comp_zero])
    have h0 : e.hom ≫ (g - h) = 0 := by
      rw [← Category.id_comp (e.hom ≫ (g - h)), ← IsBilimit.total hb, Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun i _ => by rw [Category.assoc, hi i, comp_zero]
    have h1 : g - h = 0 := by
      rw [← Category.id_comp (g - h), ← e.inv_hom_id, Category.assoc, h0, comp_zero]
    exact sub_eq_zero.1 h1
  exact isIso_of_mono_of_nonzero hf

/-- In a presemisimple category the endomorphisms of a simple object other than zero are
invertible: the endomorphism ring of a simple object is a division ring. -/
theorem IsPresemisimple.isUnit_end_of_ne_zero [IsPresemisimple C] (S : C) [Simple S] (f : End S)
    (hf : f ≠ 0) : IsUnit f :=
  have := IsPresemisimple.isIso_of_ne_zero (show S ⟶ S from f) hf
  (isUnit_iff_isIso f).2 this

open scoped ZeroObject in
/-- In a presemisimple category with finite biproducts every idempotent of a finite biproduct of
simple objects splits. If it is not zero, one of its components is an isomorphism between two
summands; this splits off a simple object, and the rest is an idempotent of the biproduct without
the second summand. -/
theorem IsPresemisimple.exists_splitting [IsPresemisimple C] [HasFiniteBiproducts C] {n : ℕ}
    (S : Fin n → C) [∀ i, Simple (S i)] (e : ⨁ S ⟶ ⨁ S) (he : e ≫ e = e) :
    ∃ (Y : C) (i : Y ⟶ ⨁ S) (p : ⨁ S ⟶ Y), i ≫ p = 𝟙 Y ∧ p ≫ i = e := by
  have := hasZeroObject_of_hasFiniteBiproducts C
  have := hasBinaryBiproducts_of_finite_biproducts C
  induction n with
  | zero =>
    exact ⟨0, 0, 0, (isZero_zero C).eq_of_src _ _, biproduct.hom_ext _ _ fun i => i.elim0⟩
  | succ n ih =>
    by_cases h0 : e = 0
    · exact ⟨0, 0, 0, (isZero_zero C).eq_of_src _ _, by rw [h0, comp_zero]⟩
    obtain ⟨j, i, hf⟩ : ∃ j i, biproduct.ι S j ≫ e ≫ biproduct.π S i ≠ 0 := by
      by_contra! h
      exact h0 (biproduct.hom_ext _ _ fun i => biproduct.hom_ext' _ _ fun j => by
        rw [h, zero_comp, comp_zero])
    have := IsPresemisimple.isIso_of_ne_zero _ hf
    obtain ⟨a, b, hab, hae, heb, hbi⟩ : ∃ (a : S j ⟶ ⨁ S) (b : ⨁ S ⟶ S j), a ≫ b = 𝟙 _ ∧
        a ≫ e = a ∧ e ≫ b = b ∧ b ≫ a ≫ biproduct.π S i = e ≫ biproduct.π S i :=
      ⟨biproduct.ι S j ≫ e, e ≫ biproduct.π S i ≫ inv (biproduct.ι S j ≫ e ≫ biproduct.π S i),
        by simp only [Category.assoc, reassoc_of% he]; simpa only [Category.assoc] using
          IsIso.hom_inv_id (biproduct.ι S j ≫ e ≫ biproduct.π S i),
        by rw [Category.assoc, he], by rw [reassoc_of% he],
        by simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
    set r : ⨁ S ⟶ ⨁ S := e - b ≫ a with hr
    have har : a ≫ r = 0 := by rw [hr, Preadditive.comp_sub, hae, reassoc_of% hab, sub_self]
    have hrb : r ≫ b = 0 := by
      rw [hr, Preadditive.sub_comp, heb, Category.assoc, hab, Category.comp_id, sub_self]
    have hrr : r ≫ r = r := by
      conv_lhs => rw [hr]
      rw [Preadditive.sub_comp, Category.assoc, har, comp_zero, sub_zero, hr, Preadditive.comp_sub,
        he, reassoc_of% heb]
    have hri : r ≫ biproduct.π S i = 0 := by
      rw [hr, Preadditive.sub_comp, Category.assoc, hbi, sub_self]
    let κ : (⨁ fun k => S (i.succAbove k)) ⟶ ⨁ S :=
      biproduct.desc fun k => biproduct.ι S (i.succAbove k)
    let ρ : ⨁ S ⟶ ⨁ fun k => S (i.succAbove k) :=
      biproduct.lift fun k => biproduct.π S (i.succAbove k)
    have hρκ : r ≫ ρ ≫ κ = r := by
      conv_rhs => rw [← Category.comp_id r, ← biproduct.total, Fin.sum_univ_succAbove _ i,
        Preadditive.comp_add, reassoc_of% hri, zero_comp, zero_add]
      rw [biproduct.lift_desc]
    obtain ⟨Y, i', p', h1, h2⟩ := ih (fun k => S (i.succAbove k)) (κ ≫ r ≫ ρ) (by
      simp only [Category.assoc, reassoc_of% hρκ, reassoc_of% hrr])
    refine ⟨Y ⊞ S j, biprod.desc (i' ≫ κ ≫ r) a, biprod.lift (r ≫ ρ ≫ p') b, ?_, ?_⟩
    · have h3 : i' ≫ κ ≫ r ≫ r ≫ ρ ≫ p' = 𝟙 Y := by
        rw [reassoc_of% hrr, ← Category.assoc r, ← Category.assoc κ, ← h2, Category.assoc, h1,
          Category.comp_id, h1]
      ext <;> simp [h3, hrb, hab, reassoc_of% har]
    · rw [biprod.lift_desc]
      simp only [Category.assoc, reassoc_of% h2, reassoc_of% hρκ, hrr]
      rw [hr, sub_add_cancel]

variable (C) in
/-- A presemisimple category with finite biproducts is idempotent complete: the last clause in the
definition of a semisimple category follows from the others. -/
theorem IsPresemisimple.isIdempotentComplete [IsPresemisimple C] [HasFiniteBiproducts C] :
    IsIdempotentComplete C := by
  refine ⟨fun X e he => ?_⟩
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨φ⟩⟩ := IsPresemisimple.isSemisimpleObject X
  let ψ : ⨁ S ≅ X := (biproduct.uniqueUpToIso S hb).symm ≪≫ φ
  obtain ⟨Y, i, p, h1, h2⟩ := IsPresemisimple.exists_splitting S (ψ.hom ≫ e ≫ ψ.inv)
    (by simp [reassoc_of% he])
  refine ⟨Y, i ≫ ψ.hom, ψ.inv ≫ p, by simp [h1], ?_⟩
  rw [Category.assoc, reassoc_of% h2]
  simp

/-- In a semisimple category every object is isomorphic to the biproduct of a finite family of
simple objects. -/
theorem IsSemisimpleCategory.exists_iso_biproduct [IsSemisimpleCategory C] (X : C) :
    ∃ (n : ℕ) (S : Fin n → C), (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
  exact ⟨n, S, hS, ⟨e.symm ≪≫ (biproduct.uniqueUpToIso S hb).symm.symm⟩⟩

/-- A semisimple category has a zero object. -/
theorem hasZeroObject_of_isSemisimpleCategory [IsSemisimpleCategory C] : HasZeroObject C :=
  hasZeroObject_of_hasFiniteBiproducts C

/-- An additive presemisimple category is semisimple: its idempotents split by themselves. So the
semisimple categories are the additive presemisimple ones. -/
theorem isSemisimpleCategory_iff :
    IsSemisimpleCategory C ↔ IsPresemisimple C ∧ HasFiniteBiproducts C :=
  ⟨fun _ => ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ =>
    { idempotents_split := (IsPresemisimple.isIdempotentComplete C).idempotents_split }⟩

end General

section VectorSpaces

variable (k : Type) [Field k]

/-- The line `k` is a simple object of the category of finite-dimensional vector spaces. -/
theorem simple_fgModuleCat_self : Simple (FGModuleCat.of k k) := by
  have : Simple ((forget₂ (FGModuleCat.{0} k) (ModuleCat.{0} k)).obj (FGModuleCat.of k k)) :=
    simple_of_finrank_eq_one (k := k) (Module.finrank_self k)
  exact (forget₂ (FGModuleCat k) (ModuleCat k)).simple_of_simple_obj _

/-- Every finite-dimensional vector space is a semisimple object: a basis makes it a direct sum
of copies of the line `k`. -/
theorem isSemisimpleObject_fgModuleCat (V : FGModuleCat.{0} k) : IsSemisimpleObject V := by
  have : Simple (FGModuleCat.of k k) := simple_fgModuleCat_self k
  let b := Module.finBasis k V
  refine ⟨Module.finrank k V, fun _ => FGModuleCat.of k k,
    { pt := V
      π := fun i => FGModuleCat.ofHom (b.coord i)
      ι := fun i => FGModuleCat.ofHom (LinearMap.toSpanSingleton k V (b i))
      ι_π := fun i j => ?_ }, fun _ => inferInstance, ⟨isBilimitOfTotal _ ?_⟩, ⟨Iso.refl _⟩⟩
  · ext
    change b.coord j ((1 : k) • b i) = _
    rw [one_smul, Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  · ext v
    change ((forget₂ (FGModuleCat.{0} k) (ModuleCat.{0} k)).map _).hom v = v
    rw [Functor.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
    exact b.sum_repr v

/-- The finite-dimensional vector spaces over a field form a presemisimple category. -/
theorem isPresemisimple_fgModuleCat : IsPresemisimple (FGModuleCat.{0} k) :=
  { isSemisimpleObject := isSemisimpleObject_fgModuleCat k
    comp_ne_zero := fun {X Y Z} _ _ _ {f g} hf hg hfg => by
      have := isIso_of_hom_simple hf
      exact hg (by rw [← IsIso.inv_hom_id_assoc f g, hfg, comp_zero]) }

/-- The finite-dimensional vector spaces over a field form a semisimple category. -/
theorem isSemisimpleCategory_fgModuleCat : IsSemisimpleCategory (FGModuleCat.{0} k) :=
  { toIsPresemisimple := isPresemisimple_fgModuleCat k
    toHasFiniteBiproducts := Abelian.hasFiniteBiproducts
    toIsIdempotentComplete := inferInstance }

end VectorSpaces

section Integers

/-- The abelian group `ℤ` is not a semisimple object of the category of abelian groups: it is
not zero, and it has no simple direct summand because a nonzero subgroup of `ℤ` contains a
smaller nonzero subgroup. -/
theorem not_isSemisimpleObject_int : ¬IsSemisimpleObject (ModuleCat.of ℤ ℤ) := by
  intro h
  have hZ : ¬IsZero (ModuleCat.of ℤ ℤ) := fun hz => by
    have h1 : (1 : ℤ) = 0 := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom 1)
      ((IsZero.iff_id_eq_zero _).1 hz)
    exact one_ne_zero h1
  obtain ⟨S, hS, ι, π, hιπ⟩ := h.exists_simple_retract hZ
  have := IsSimpleModule.nontrivial ℤ S
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  have hinj : Function.Injective ι.hom := fun a b hab => by
    have ha := congrArg (fun f : S ⟶ S => f.hom a) hιπ
    have hb := congrArg (fun f : S ⟶ S => f.hom b) hιπ
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
      at ha hb
    rw [← ha, ← hb, hab]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ι.hom x := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := fun h0 => hx (hinj ((hm.symm.trans h0).trans (map_zero _).symm))
  have h2x : x + x ≠ 0 := fun h0 => by
    have h3 : m + m = 0 := by
      have := congrArg ι.hom h0
      rwa [map_add, map_zero, ← hm] at this
    omega
  have htop : Submodule.span ℤ {x + x} = ⊤ :=
    (eq_bot_or_eq_top _).resolve_left fun hbot =>
      h2x ((Submodule.span_singleton_eq_bot).1 hbot)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (htop ▸ Submodule.mem_top : x ∈ _)
  have h1 : c * (m + m) = m := by
    have := congrArg ι.hom hc
    rwa [ι.hom.map_smul, map_add, ← hm] at this
  have h2 : (2 * c - 1) * m = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h2 with h | h
  · omega
  · exact hm0 h

/-- The category of abelian groups is not presemisimple. -/
theorem not_isPresemisimple_moduleCat_int : ¬IsPresemisimple (ModuleCat.{0} ℤ) := fun h =>
  not_isSemisimpleObject_int (h.isSemisimpleObject _)

/-- The category of abelian groups is not semisimple, although it is additive and idempotent
complete. -/
theorem not_isSemisimpleCategory_moduleCat_int : ¬IsSemisimpleCategory (ModuleCat.{0} ℤ) :=
  fun h => not_isPresemisimple_moduleCat_int h.toIsPresemisimple

end Integers

section OneObject

/-- The object of the one-object category on a nontrivial commutative ring in which every
element is a unit or a zero divisor is simple. -/
theorem simple_singleObj {R : Type} [CommRing R] [Nontrivial R]
    (hR : ∀ r : R, IsUnit r ∨ ∃ s : R, s ≠ 0 ∧ r * s = 0) (X : SingleObj R) : Simple X :=
  ⟨fun {Y} f _ => by
    constructor
    · intro hf h0
      obtain ⟨g, hfg, -⟩ := hf.out
      rw [h0, zero_comp] at hfg
      exact one_ne_zero (α := R) hfg.symm
    · intro hf
      rcases hR f with hu | ⟨s, hs, hfs⟩
      · obtain ⟨u, hu⟩ := hu
        exact ⟨⟨(↑u⁻¹ : R), by
          constructor
          · change (↑u⁻¹ : R) * f = 1
            rw [← hu]; exact u.inv_mul
          · change f * (↑u⁻¹ : R) = 1
            rw [← hu]; exact u.mul_inv⟩⟩
      · have h1 : (show Y ⟶ Y from s) ≫ f = (show Y ⟶ Y from (0 : R)) ≫ f := by
          change f * s = f * 0
          rw [hfs, mul_zero]
        exact absurd ((cancel_mono f).1 h1) hs⟩

/-- Every object of such a one-object category is semisimple. -/
theorem isSemisimpleObject_singleObj {R : Type} [CommRing R] [Nontrivial R]
    (hR : ∀ r : R, IsUnit r ∨ ∃ s : R, s ≠ 0 ∧ r * s = 0) (X : SingleObj R) :
    IsSemisimpleObject X :=
  have := simple_singleObj hR X
  isSemisimpleObject_of_simple X

/-- The one-object category on the ring `ℤ/4` is not presemisimple, although each of its objects
is a finite direct sum of simple objects: the nonzero endomorphism `2` of its simple object has
square zero. -/
theorem not_isPresemisimple_singleObj_zmod_four : ¬IsPresemisimple (SingleObj (ZMod 4)) := by
  intro h
  have : Fact (1 < 4) := ⟨by norm_num⟩
  have hR : ∀ r : ZMod 4, IsUnit r ∨ ∃ s : ZMod 4, s ≠ 0 ∧ r * s = 0 := by decide
  have := simple_singleObj hR (SingleObj.star (ZMod 4))
  have h2 : (show SingleObj.star (ZMod 4) ⟶ SingleObj.star (ZMod 4) from (2 : ZMod 4)) ≠ 0 := by
    change (2 : ZMod 4) ≠ 0
    decide
  refine h.comp_ne_zero h2 h2 ?_
  change (2 : ZMod 4) * 2 = 0
  decide

/-- The one-object category on the field `ℤ/3` is presemisimple. -/
theorem isPresemisimple_singleObj_zmod_three : IsPresemisimple (SingleObj (ZMod 3)) :=
  have : Fact (1 < 3) := ⟨by norm_num⟩
  have hR : ∀ r : ZMod 3, IsUnit r ∨ ∃ s : ZMod 3, s ≠ 0 ∧ r * s = 0 := by decide
  have hmul : ∀ f g : ZMod 3, f ≠ 0 → g ≠ 0 → g * f ≠ 0 := by decide
  { isSemisimpleObject := isSemisimpleObject_singleObj hR
    comp_ne_zero := fun {X Y Z} _ _ _ {f g} hf hg => hmul f g hf hg }

open ZeroObject in
/-- The one-object category on the field `ℤ/3` is not semisimple: it is presemisimple but has no
zero object, so it is not additive. -/
theorem not_isSemisimpleCategory_singleObj_zmod_three :
    ¬IsSemisimpleCategory (SingleObj (ZMod 3)) := by
  intro h
  have := hasZeroObject_of_isSemisimpleCategory (C := SingleObj (ZMod 3))
  have h0 : 𝟙 (0 : SingleObj (ZMod 3)) = 0 := (IsZero.iff_id_eq_zero _).1 (isZero_zero _)
  have h1 : (1 : ZMod 3) = 0 := h0
  exact absurd h1 (by decide)

end OneObject

section TensorCatLink

/-- Link. The semisimple objects in the present sense are those of
`TensorCat.IsSemisimpleObject`: both are the direct sums of finitely many simple objects. -/
theorem isSemisimpleObject_iff_tensorCat_isSemisimpleObject {C : Type u} [Category.{v} C]
    [Preadditive C] (X : C) : IsSemisimpleObject X ↔ TensorCat.IsSemisimpleObject X :=
  ⟨fun ⟨n, S, b, hS, hb, ⟨e⟩⟩ => ⟨n, S, b, hS, hb, ⟨e.symm⟩⟩,
    fun ⟨n, S, b, hS, hb, ⟨e⟩⟩ => ⟨n, S, b, hS, hb, ⟨e.symm⟩⟩⟩

/-- Link. In a presemisimple category every object is semisimple in the sense of
`TensorCat.IsSemisimpleObject`: the category is semisimple in the sense of
`TensorCat.IsSemisimple`. -/
theorem IsPresemisimple.tensorCat_isSemisimple (C : Type u) [Category.{v} C] [Preadditive C]
    [IsPresemisimple C] : TensorCat.IsSemisimple C :=
  ⟨fun X => (isSemisimpleObject_iff_tensorCat_isSemisimpleObject X).1
    (IsPresemisimple.isSemisimpleObject X)⟩

/-- Link. An abelian category is a semisimple category in the present sense exactly when it is one
in the sense of `TensorCat.IsSemisimple`, where each object is a direct sum of finitely many simple
objects: finite biproducts and the splitting of idempotents are at hand, and by Schur's lemma
morphisms between simple objects that are not zero are invertible. -/
theorem isSemisimpleCategory_iff_tensorCat_isSemisimple (C : Type u) [Category.{v} C]
    [Abelian C] : IsSemisimpleCategory C ↔ TensorCat.IsSemisimple C := by
  refine ⟨fun _ => IsPresemisimple.tensorCat_isSemisimple C, fun h => ?_⟩
  exact
    { isSemisimpleObject := fun X =>
        (isSemisimpleObject_iff_tensorCat_isSemisimpleObject X).2 (h.isSemisimpleObject X)
      comp_ne_zero := fun {X Y Z} _ _ _ {f g} hf hg hfg => by
        have := isIso_of_hom_simple hf
        exact hg (by rw [← IsIso.inv_hom_id_assoc f g, hfg, comp_zero])
      toHasFiniteBiproducts := Abelian.hasFiniteBiproducts
      toIsIdempotentComplete := inferInstance }

end TensorCatLink

section Representations

/-- The representations of a finite group on finite-dimensional vector spaces form a semisimple
category when the order of the group is invertible in the field. -/
theorem isSemisimpleCategory_fdRep (k G : Type u) [Field k] [Group G] [Finite G]
    [NeZero (Nat.card G : k)] : IsSemisimpleCategory (FDRep k G) :=
  (isSemisimpleCategory_iff_tensorCat_isSemisimple _).2 ⟨TensorCat.fdRep_isSemisimpleObject⟩

/-- Over a field of characteristic two the representations of the group of order two do not form
a semisimple category: the plane in which the generator exchanges the coordinates is not a direct
sum of simple representations. -/
theorem not_isSemisimpleCategory_fdRep_cyclicTwo (k : Type u) [Field k] [CharP k 2] :
    ¬IsSemisimpleCategory (FDRep k (Multiplicative (ZMod 2))) := fun h => by
  obtain ⟨n, S, b, hS, hb, ⟨e⟩⟩ := h.isSemisimpleObject (TensorCat.swapPlane k)
  exact TensorCat.swapPlane_not_exists_bicone_simple k ⟨n, S, b, hS, hb, ⟨e.symm⟩⟩

end Representations

end CategoryTheory
