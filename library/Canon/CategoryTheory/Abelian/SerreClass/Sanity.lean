import Canon.CategoryTheory.Abelian.SerreClass
import Mathlib.Algebra.Category.Grp.IsFinite
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Data.ZMod.Basic

/-!
# Tests for Serre subcategories

The notion is compared with Mathlib's `IsSerreClass`, evaluated on the finite abelian groups, and
refuted on three classes of abelian groups: the empty class, the groups killed by `2` (closed under
subgroups and quotients, not under extensions) and the groups without `2`-torsion (closed under
subgroups and extensions, not under quotients).
-/

namespace CategoryTheory.ObjectProperty.SerreSanity

universe v u

open CategoryTheory Limits ZeroObject

section General

variable {C : Type u} [Category.{v} C] [Abelian C] {P : ObjectProperty C}

/-- A Serre subcategory is the same thing as a Serre class of Mathlib: a class of objects that
holds a zero object and is closed under subobjects, quotients and extensions. -/
theorem isSerreSubcategory_iff_isSerreClass (P : ObjectProperty C) :
    P.IsSerreSubcategory ↔ P.IsSerreClass := by
  constructor
  · rintro ⟨⟨X₀, hX₀⟩, h⟩
    have sub : ∀ {X Y : C} (f : X ⟶ Y) [Mono f], P Y → P X := fun f _ hY =>
      ((h (ShortComplex.mk f (cokernel.π f) (cokernel.condition f))
        { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f) }).1 hY).1
    have quot : ∀ {X Y : C} (f : X ⟶ Y) [Epi f], P X → P Y := fun f _ hX =>
      ((h (ShortComplex.mk (kernel.ι f) f (kernel.condition f))
        { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f) }).1 hX).2
    have : Mono (0 : (0 : C) ⟶ X₀) := mono_of_source_iso_zero _ (Iso.refl _)
    exact
      { exists_zero := ⟨0, isZero_zero C, sub (0 : (0 : C) ⟶ X₀) hX₀⟩
        prop_of_mono := fun f _ hY => sub f hY
        prop_of_epi := fun f _ hX => quot f hX
        prop_X₂_of_shortExact := fun hS h₁ h₃ => (h _ hS).2 ⟨h₁, h₃⟩ }
  · intro _
    obtain ⟨Z, -, hZ⟩ := P.exists_prop_of_containsZero
    exact ⟨⟨Z, hZ⟩, fun S hS => P.prop_iff_of_shortExact hS⟩

/-- A Serre subcategory holds every zero object. -/
theorem prop_of_isZero (h : P.IsSerreSubcategory) {X : C} (hX : IsZero X) : P X := by
  have := (isSerreSubcategory_iff_isSerreClass P).1 h
  exact P.prop_of_isZero hX

/-- A Serre subcategory is closed under subobjects. -/
theorem prop_of_mono (h : P.IsSerreSubcategory) {X Y : C} (f : X ⟶ Y) [Mono f] (hY : P Y) :
    P X := by
  have := (isSerreSubcategory_iff_isSerreClass P).1 h
  exact P.prop_of_mono f hY

/-- A Serre subcategory is closed under quotients. -/
theorem prop_of_epi (h : P.IsSerreSubcategory) {X Y : C} (f : X ⟶ Y) [Epi f] (hX : P X) :
    P Y := by
  have := (isSerreSubcategory_iff_isSerreClass P).1 h
  exact P.prop_of_epi f hX

/-- A Serre subcategory is closed under isomorphisms: it is a strictly full subcategory. -/
theorem prop_iff_of_iso (h : P.IsSerreSubcategory) {X Y : C} (e : X ≅ Y) : P X ↔ P Y :=
  ⟨prop_of_mono h e.inv, prop_of_mono h e.hom⟩

/-- A direct sum lies in a Serre subcategory exactly when both summands do. -/
theorem prop_biprod_iff (h : P.IsSerreSubcategory) (X Y : C) : P (X ⊞ Y) ↔ P X ∧ P Y :=
  h.2 (ShortComplex.mk (biprod.inl : X ⟶ X ⊞ Y) biprod.snd biprod.inl_snd)
    (ShortComplex.Splitting.shortExact
      { r := biprod.fst
        s := biprod.inr
        f_r := biprod.inl_fst
        s_g := biprod.inr_snd
        id := by simp [biprod.total] })

/-- The whole category is a Serre subcategory of itself. -/
theorem isSerreSubcategory_top : (⊤ : ObjectProperty C).IsSerreSubcategory :=
  (isSerreSubcategory_iff_isSerreClass _).2 inferInstance

/-- The zero objects form a Serre subcategory. -/
theorem isSerreSubcategory_isZero : IsSerreSubcategory (IsZero (C := C)) :=
  (isSerreSubcategory_iff_isSerreClass _).2 inferInstance

/-- The intersection of two Serre subcategories is a Serre subcategory. -/
theorem isSerreSubcategory_inf {Q : ObjectProperty C} (hP : P.IsSerreSubcategory)
    (hQ : Q.IsSerreSubcategory) : IsSerreSubcategory (fun X => P X ∧ Q X) :=
  ⟨⟨0, prop_of_isZero hP (isZero_zero C), prop_of_isZero hQ (isZero_zero C)⟩, fun S hS =>
    ⟨fun h => ⟨⟨((hP.2 S hS).1 h.1).1, ((hQ.2 S hS).1 h.2).1⟩,
        ((hP.2 S hS).1 h.1).2, ((hQ.2 S hS).1 h.2).2⟩,
      fun h => ⟨(hP.2 S hS).2 ⟨h.1.1, h.2.1⟩, (hQ.2 S hS).2 ⟨h.1.2, h.2.2⟩⟩⟩⟩

end General

/-- The finite abelian groups form a Serre subcategory of the category of abelian groups. -/
theorem isSerreSubcategory_isFinite : AddCommGrpCat.isFinite.{u}.IsSerreSubcategory :=
  (isSerreSubcategory_iff_isSerreClass _).2 inferInstance

/-- The empty class of abelian groups is not a Serre subcategory. -/
theorem not_isSerreSubcategory_empty :
    ¬ IsSerreSubcategory (fun _ : AddCommGrpCat.{0} => False) :=
  fun h => h.1.elim fun _ hX => hX

/-- The abelian groups killed by `2`. -/
def killedByTwo : ObjectProperty AddCommGrpCat.{0} := fun M => ∀ m : M, m + m = 0

/-- The abelian groups without `2`-torsion. -/
def noTwoTorsion : ObjectProperty AddCommGrpCat.{0} := fun M => ∀ m : M, m + m = 0 → m = 0

/-- The homomorphism `ℤ/2 → ℤ/4`, `x ↦ 2x`. -/
def twoTimes : ZMod 2 →+ ZMod 4 :=
  AddMonoidHom.mk' (fun x : ZMod 2 => (2 : ZMod 4) * (x.val : ZMod 4)) (by decide)

/-- The extension `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`, with maps `x ↦ 2x` and reduction modulo `2`. -/
def zmodFour : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (AddCommGrpCat.ofHom twoTimes)
    (AddCommGrpCat.ofHom (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom)
    (by ext x; revert x; decide)

/-- `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0` is short exact. -/
theorem zmodFour_shortExact : zmodFour.ShortExact := by
  have hf : Mono zmodFour.f := by
    rw [AddCommGrpCat.mono_iff_injective]
    change Function.Injective twoTimes
    decide
  have hg : Epi zmodFour.g := by
    rw [AddCommGrpCat.epi_iff_surjective]
    change Function.Surjective (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2))
    decide
  refine ShortComplex.ShortExact.mk' ?_ hf hg
  rw [ShortComplex.ab_exact_iff]
  change ∀ x₂ : ZMod 4, (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)) x₂ = 0 →
    ∃ x₁ : ZMod 2, twoTimes x₁ = x₂
  decide

/-- `ℤ/2` is killed by `2`. -/
theorem killedByTwo_zmod_two : killedByTwo (AddCommGrpCat.of (ZMod 2)) := by
  change ∀ m : ZMod 2, m + m = 0
  decide

/-- `ℤ/4` is not killed by `2`. -/
theorem not_killedByTwo_zmod_four : ¬ killedByTwo (AddCommGrpCat.of (ZMod 4)) := fun h =>
  absurd (h (1 : ZMod 4)) (by decide)

/-- The groups killed by `2` are not a Serre subcategory: `ℤ/4` is an extension of `ℤ/2` by
`ℤ/2`. -/
theorem not_isSerreSubcategory_killedByTwo : ¬ killedByTwo.IsSerreSubcategory := fun h =>
  not_killedByTwo_zmod_four
    ((h.2 zmodFour zmodFour_shortExact).2 ⟨killedByTwo_zmod_two, killedByTwo_zmod_two⟩)

/-- `ℤ` has no `2`-torsion. -/
theorem noTwoTorsion_int : noTwoTorsion (AddCommGrpCat.of ℤ) := by
  change ∀ m : ℤ, m + m = 0 → m = 0
  intro m hm
  omega

/-- `ℤ/2` has `2`-torsion. -/
theorem not_noTwoTorsion_zmod_two : ¬ noTwoTorsion (AddCommGrpCat.of (ZMod 2)) := fun h =>
  absurd (h (1 : ZMod 2) (by decide)) (by decide)

/-- The groups without `2`-torsion are not a Serre subcategory: `ℤ/2` is a quotient of `ℤ`. -/
theorem not_isSerreSubcategory_noTwoTorsion : ¬ noTwoTorsion.IsSerreSubcategory := fun h => by
  have : Epi (AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2))) :=
    (AddCommGrpCat.epi_iff_surjective _).2 (ZMod.intCast_surjective (n := 2))
  exact not_noTwoTorsion_zmod_two
    (prop_of_epi h (AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2))) noTwoTorsion_int)

end CategoryTheory.ObjectProperty.SerreSanity
