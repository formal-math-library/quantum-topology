import Canon.CategoryTheory.Abelian.GrothendieckClass
import Canon.Lemmas.Grothendieck.AdditiveFunction
import Canon.Lemmas.Grothendieck.PrincipalIdealDomain
import Canon.TensorCat.Grothendieck
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the canonical map to the Grothendieck group

Throughout, `C` is an abelian category and `χ` is the map `grothendieckClass` from the objects
of `C` to the group `K(C)`.

* `χ` is additive on short exact sequences; so the class of a zero object is zero, isomorphic
  objects have the same class and the class of a direct sum is the sum of the classes.
* The universal property: a function on the objects of `C` with values in an abelian group
  that is additive on short exact sequences factors through `χ` by exactly one homomorphism.
  The classes of the objects generate `K(C)`.
* Finitely generated modules over a principal ideal domain `R`, for instance finite-dimensional
  vector spaces over a field: `K` is the group of integers, and `χ` is the rank.  The class of
  `R` is not zero.  Over the integers the class of the group with two elements is zero, though
  the group is not.
* The values of the map go to the classes in the Grothendieck ring of a monoidal abelian
  category.
-/

namespace CategoryTheory

namespace Abelian

namespace GrothendieckClassSanity

open CategoryTheory.Limits ZeroObject

universe v u

section General

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **Additivity.** For a short exact sequence `0 → X₁ → X₂ → X₃ → 0` the class of the middle
term is the sum of the classes of the two ends. -/
theorem grothendieckClass_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    grothendieckClass S.X₂ = grothendieckClass S.X₁ + grothendieckClass S.X₃ := by
  have h : FreeAbelianGroup.of S.X₂ - FreeAbelianGroup.of S.X₁ - FreeAbelianGroup.of S.X₃ ∈
      grothendieckClassRelations C := AddSubgroup.subset_closure ⟨S, hS, rfl⟩
  have h' : (QuotientAddGroup.mk (FreeAbelianGroup.of S.X₂ - FreeAbelianGroup.of S.X₁ -
      FreeAbelianGroup.of S.X₃) : FreeAbelianGroup C ⧸ grothendieckClassRelations C) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 h
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_sub, sub_eq_zero] at h'
  exact h'

/-- The class of the zero object is zero. -/
theorem grothendieckClass_zero : grothendieckClass (0 : C) = 0 := by
  have hS : (ShortComplex.mk (𝟙 (0 : C)) (0 : (0 : C) ⟶ 0) (by simp)).ShortExact :=
    .mk' (ShortComplex.exact_of_isZero_X₂ _ (isZero_zero C)) inferInstance
      (epi_of_target_iso_zero _ (Iso.refl (0 : C)))
  have h := grothendieckClass_shortExact hS
  exact add_eq_left.1 h.symm

/-- Isomorphic objects have the same class. -/
theorem grothendieckClass_eq_of_iso {X Y : C} (e : X ≅ Y) :
    grothendieckClass X = grothendieckClass Y := by
  have hS : (ShortComplex.mk e.hom (0 : Y ⟶ 0) (by simp)).ShortExact :=
    .mk' ((ShortComplex.exact_iff_epi _ rfl).2 (inferInstanceAs (Epi e.hom)))
      (inferInstanceAs (Mono e.hom)) (epi_of_target_iso_zero _ (Iso.refl (0 : C)))
  have h := grothendieckClass_shortExact hS
  change grothendieckClass Y = grothendieckClass X + grothendieckClass 0 at h
  rw [grothendieckClass_zero, add_zero] at h
  exact h.symm

/-- The class of a direct sum is the sum of the classes. -/
theorem grothendieckClass_biprod (X Y : C) :
    grothendieckClass (X ⊞ Y) = grothendieckClass X + grothendieckClass Y :=
  grothendieckClass_shortExact (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact

/-- The classes of the objects generate the group. -/
theorem closure_range_grothendieckClass :
    AddSubgroup.closure (Set.range (grothendieckClass (C := C))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  induction a using FreeAbelianGroup.induction_on with
  | zero => exact zero_mem _
  | of X => exact AddSubgroup.subset_closure ⟨X, rfl⟩
  | neg X h => exact neg_mem h
  | add x y hx hy => exact add_mem hx hy

/-- **The universal property.** A function `f` on the objects of `C` with values in an abelian
group which is additive on short exact sequences factors through the canonical map by exactly
one homomorphism of groups. -/
theorem existsUnique_addMonoidHom {A : Type*} [AddCommGroup A] (f : C → A)
    (hf : ∀ S : ShortComplex C, S.ShortExact → f S.X₂ = f S.X₁ + f S.X₃) :
    ∃! φ : GrothendieckClassGroup C →+ A, ∀ X : C, φ (grothendieckClass X) = f X := by
  have hle : grothendieckClassRelations C ≤ (FreeAbelianGroup.lift f).ker := by
    apply (AddSubgroup.closure_le _).2
    rintro _ ⟨S, hS, rfl⟩
    simp [hf S hS]
  refine ⟨QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) hle, fun X => ?_, fun ψ hψ => ?_⟩
  · exact (QuotientAddGroup.lift_mk' _ _ _).trans (by simp)
  · refine AddMonoidHom.eq_of_eqOn_dense closure_range_grothendieckClass ?_
    rintro _ ⟨X, rfl⟩
    exact (hψ X).trans ((QuotientAddGroup.lift_mk' _ _ _).trans (by simp)).symm

/-- For a monoidal abelian category the classes in the Grothendieck ring
`TensorCat.GrothendieckRing` are the images of the classes in the Grothendieck group, under a
surjective homomorphism of groups. -/
theorem exists_addMonoidHom_grothendieckRing [MonoidalCategory C] :
    ∃ φ : GrothendieckClassGroup C →+ TensorCat.GrothendieckRing C,
      Function.Surjective φ ∧
        ∀ X : C, φ (grothendieckClass X) = TensorCat.GrothendieckRing.mk X := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_addMonoidHom
    (fun X : C => TensorCat.GrothendieckRing.mk X)
    (fun S hS => TensorCat.GrothendieckRing.mk_shortExact hS)
  refine ⟨φ, fun x => ?_, hφ⟩
  induction x using TensorCat.GrothendieckRing.induction_on with
  | h_mk X => exact ⟨_, hφ X⟩
  | h_add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add φ a b⟩
  | h_neg x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨-a, map_neg φ a⟩

end General

section Modules

/-- **Finitely generated modules over a principal ideal domain.** The group of classes of the
finitely generated modules over a principal ideal domain `R`, for instance of the
finite-dimensional vector spaces over a field, is the group of integers, and the class of a
module is its rank. -/
theorem exists_addEquiv_int_fgModuleCat (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] :
    ∃ e : GrothendieckClassGroup (FGModuleCat.{u} R) ≃+ ℤ,
      ∀ X : FGModuleCat.{u} R, e (grothendieckClass X) = Module.finrank R X := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_addMonoidHom
    (fun X : FGModuleCat.{u} R => (Module.finrank R X : ℤ)) (fun S hS => by
      rw [TensorCat.GrothendieckRing.finrank_of_fgModuleCat_shortExact R hS, Nat.cast_add])
  have hgen : ∀ x : GrothendieckClassGroup (FGModuleCat.{u} R),
      ∃ n : ℤ, x = n • grothendieckClass (FGModuleCat.of R R) := by
    intro x
    have hx : x ∈ AddSubgroup.closure (Set.range (grothendieckClass (C := FGModuleCat.{u} R))) := by
      rw [closure_range_grothendieckClass]
      exact AddSubgroup.mem_top x
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨X, rfl⟩ := hy
      exact ⟨_, FGModuleCat.additive_eq_finrank_zsmul
        (fun S hS => grothendieckClass_shortExact hS) X⟩
    | zero => exact ⟨0, (zero_smul _ _).symm⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨b, rfl⟩ := hz
      exact ⟨a + b, (add_smul a b _).symm⟩
    | neg y _ hy =>
      obtain ⟨a, rfl⟩ := hy
      exact ⟨-a, (neg_smul a _).symm⟩
  have hone : φ (grothendieckClass (FGModuleCat.of R R)) = 1 := by
    rw [hφ]
    exact congrArg Nat.cast (Module.finrank_self R)
  refine ⟨AddEquiv.ofBijective φ ⟨?_, fun n => ?_⟩, hφ⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨n, rfl⟩ := hgen x
    rw [map_zsmul, hone, smul_eq_mul, mul_one] at hx
    rw [hx, zero_smul]
  · exact ⟨n • grothendieckClass (FGModuleCat.of R R), by
      rw [map_zsmul, hone, smul_eq_mul, mul_one]⟩

/-- The class of the ring, as a module over itself, is not zero: the canonical map is not
trivial. -/
theorem grothendieckClass_ne_zero (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] : grothendieckClass (FGModuleCat.of R R) ≠ 0 := by
  obtain ⟨e, he⟩ := exists_addEquiv_int_fgModuleCat R
  intro h
  have h1 := he (FGModuleCat.of R R)
  rw [h, map_zero] at h1
  have h2 : Module.finrank R (FGModuleCat.of R R) = 1 := Module.finrank_self R
  rw [h2] at h1
  exact zero_ne_one h1

/-- **Classes do not determine objects.** The group with two elements is not a zero object of
the category of finitely generated abelian groups, but its class is zero: it is the quotient
of the integers by a subgroup isomorphic to the integers. -/
theorem grothendieckClass_zmod_two :
    grothendieckClass (FGModuleCat.of ℤ (ZMod 2)) = 0 ∧
      ¬ IsZero (FGModuleCat.of ℤ (ZMod 2)) := by
  constructor
  · have h := FGModuleCat.additive_eq_finrank_zsmul (R := ℤ)
      (c := fun X : FGModuleCat.{0} ℤ => grothendieckClass X)
      (fun S hS => grothendieckClass_shortExact hS) (FGModuleCat.of ℤ (ZMod 2))
    have h0 : Module.finrank ℤ (FGModuleCat.of ℤ (ZMod 2)) = 0 := by
      apply Module.IsTorsion.finrank_eq_zero
      intro x
      refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero two_ne_zero⟩, ?_⟩
      change (2 : ℤ) • x = 0
      have hx : ∀ y : ZMod 2, (2 : ℤ) • y = 0 := by decide
      exact hx x
    rw [h, h0, Nat.cast_zero, zero_smul]
  · rw [TensorCat.FiniteModules.isZero_iff_subsingleton]
    exact not_subsingleton (ZMod 2)

end Modules

end GrothendieckClassSanity

end Abelian

end CategoryTheory
