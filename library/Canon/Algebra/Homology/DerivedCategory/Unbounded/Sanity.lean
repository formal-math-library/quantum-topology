import Canon.Algebra.Homology.DerivedCategory.Unbounded
import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.Localization
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Monomorphisms
import Mathlib.CategoryTheory.Abelian.Monomorphisms
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.CompleteBooleanAlgebra

universe v u

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra

namespace ChainComplex

/-- `ℤ[n]` is `ℤ` in degree `n`. -/
theorem intSingle_X_self (n : ℤ) : Nonempty ((intSingle n).X n ≅ AddCommGrpCat.of ℤ) :=
  ⟨HomologicalComplex.singleObjXSelf _ _ _⟩

/-- `ℤ[n]` vanishes in every degree `k ≠ n`. -/
theorem isZero_intSingle_X (n k : ℤ) (hk : k ≠ n) : IsZero ((intSingle n).X k) :=
  HomologicalComplex.isZero_single_obj_X _ _ _ _ hk

section TwoTerm

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]

/-- `E(u, n)` has `X₀` in degree `n`, `X` in degree `n - 1`, and differential `u`. -/
theorem twoTerm_d {X₀ X : C} (u : X₀ ⟶ X) (n : ℤ) :
    ∃ (e₀ : (twoTerm u n).X n ≅ X₀) (e₁ : (twoTerm u n).X (n - 1) ≅ X),
      (twoTerm u n).d n (n - 1) = e₀.hom ≫ u ≫ e₁.inv :=
  ⟨_, _, HomologicalComplex.double_d _ _ (by omega)⟩

/-- `E(u, n)` vanishes outside degrees `n` and `n - 1`. -/
theorem isZero_twoTerm_X {X₀ X : C} (u : X₀ ⟶ X) (n k : ℤ) (h₀ : k ≠ n) (h₁ : k ≠ n - 1) :
    IsZero ((twoTerm u n).X k) :=
  HomologicalComplex.isZero_double_X _ _ _ h₀ h₁

/-- The printed collection `C₀` at an object `X` lies in the class `generatingCofibrations C`,
which takes the monomorphisms into every object. -/
theorem generatingCofibrationsAt_le_generatingCofibrations (X : C) :
    generatingCofibrationsAt X ≤ generatingCofibrations C := by
  intro K L φ hφ
  obtain ⟨⟨⟨X₀, u, hu⟩, n⟩⟩ := hφ
  unfold generatingCofibrations
  exact MorphismProperty.ofHoms.mk
    (f := fun p : {f : Arrow C // Mono f.hom} × ℤ ↦ twoTermToDisk p.1.1.hom p.2)
    (⟨Arrow.mk u, hu⟩, n)

/-- Every map in `generatingCofibrations C` is a monomorphism of complexes. -/
theorem mono_of_generatingCofibrations {K L : ChainComplex C ℤ} (φ : K ⟶ L)
    (hφ : generatingCofibrations C φ) : Mono φ := by
  have hcomp : ∀ {P Q R : C} (a : P ⟶ Q) (b : Q ⟶ R), Mono a → Mono b → Mono (a ≫ b) :=
    fun _ _ ha hb ↦ ⟨fun _ _ w ↦
      ha.right_cancellation _ _ (hb.right_cancellation _ _ (by simpa using w))⟩
  have hiso : ∀ {P Q : C} (e : P ≅ Q), Mono e.hom := fun e ↦
    ⟨fun _ _ w ↦ by simpa using congrArg (· ≫ e.inv) w⟩
  have hinv : ∀ {P Q : C} (e : P ≅ Q), Mono e.inv := fun e ↦ hiso e.symm
  obtain ⟨⟨⟨f, hf⟩, n⟩⟩ := hφ
  apply HomologicalComplex.mono_of_mono_f
  intro k
  by_cases h₀ : k = n
  · subst h₀
    rw [twoTermToDisk, twoTermHom, HomologicalComplex.mkHomFromDouble_f₀]
    exact hcomp _ _ (hiso _) (hcomp _ _ hf (hinv _))
  by_cases h₁ : k = n - 1
  · subst h₁
    rw [twoTermToDisk, twoTermHom, HomologicalComplex.mkHomFromDouble_f₁]
    exact hcomp _ _ (hiso _) (hcomp _ _ (hiso (Iso.refl _)) (hinv _))
  exact ⟨fun _ _ _ ↦ (HomologicalComplex.isZero_double_X _ _ k h₀ h₁).eq_of_tgt _ _⟩

/-- The differential `E(X, n)_n ⟶ E(X, n)_{n-1}` is an isomorphism. -/
theorem isIso_twoTermDisk_d (X : C) (n : ℤ) : IsIso ((twoTermDisk X n).d n (n - 1)) := by
  have h := HomologicalComplex.double_d (𝟙 X)
    (show (ComplexShape.down ℤ).Rel n (n - 1) by simp) (by omega)
  change IsIso ((HomologicalComplex.double (𝟙 X)
    (show (ComplexShape.down ℤ).Rel n (n - 1) by simp)).d n (n - 1))
  rw [h]
  infer_instance

/-- A chain map out of `E(X, n)` is determined by its degree-`n` component. -/
theorem disk_hom_ext (X : C) (n : ℤ) {K : ChainComplex C ℤ} {φ ψ : twoTermDisk X n ⟶ K}
    (h : φ.f n = ψ.f n) : φ = ψ := by
  have := isIso_twoTermDisk_d X n
  have h₁ : φ.f (n - 1) = ψ.f (n - 1) := by
    rw [← cancel_epi ((twoTermDisk X n).d n (n - 1)), ← φ.comm, ← ψ.comm, h]
  exact HomologicalComplex.from_double_hom_ext (f := 𝟙 X)
    (hi₀₁ := show (ComplexShape.down ℤ).Rel n (n - 1) by simp) h h₁

end TwoTerm

section Disk

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- `E(X, n)` is contractible: its identity is homotopic to `0`. -/
theorem disk_contractible (X : C) (n : ℤ) : Nonempty (Homotopy (𝟙 (twoTermDisk X n)) 0) := by
  have hn : (ComplexShape.down ℤ).Rel n (n - 1) := Int.sub_add_cancel n 1
  have hne : n ≠ n - 1 := by omega
  let e₀ : (twoTermDisk X n).X n ≅ X := HomologicalComplex.doubleXIso₀ (𝟙 X) hn
  let e₁ : (twoTermDisk X n).X (n - 1) ≅ X := HomologicalComplex.doubleXIso₁ (𝟙 X) hn hne
  have hd : (twoTermDisk X n).d n (n - 1) = e₀.hom ≫ e₁.inv := by
    rw [show (twoTermDisk X n).d n (n - 1) = e₀.hom ≫ 𝟙 X ≫ e₁.inv from
      HomologicalComplex.double_d _ _ hne, Category.id_comp]
  refine ⟨{ hom := fun i j ↦ if h : i = n - 1 ∧ j = n then
          eqToHom (by rw [h.1]) ≫ e₁.hom ≫ e₀.inv ≫ eqToHom (by rw [h.2]) else 0
            zero := fun i j hij ↦ dif_neg fun h ↦ hij (by rw [h.1, h.2]; exact hn)
            comm := fun i ↦ ?_ }⟩
  by_cases h₀ : i = n
  · subst h₀
    rw [dNext_eq _ hn, prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i from rfl),
      dif_pos ⟨rfl, rfl⟩, dif_neg (by omega), zero_comp, add_zero, HomologicalComplex.zero_f,
      add_zero, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, hd,
      Category.assoc, e₁.inv_hom_id_assoc, e₀.hom_inv_id, HomologicalComplex.id_f]
  by_cases h₁ : i = n - 1
  · subst h₁
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (n - 1) (n - 1 - 1) from
        Int.sub_add_cancel _ 1),
      prevD_eq _ hn, dif_neg (by omega), comp_zero, zero_add, HomologicalComplex.zero_f, add_zero,
      dif_pos ⟨rfl, rfl⟩, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, hd,
      Category.assoc, e₀.inv_hom_id_assoc, e₁.hom_inv_id, HomologicalComplex.id_f]
  · exact (HomologicalComplex.isZero_double_X (𝟙 X) hn i h₀ h₁).eq_of_src _ _

end Disk

section InjectiveModel

variable (A : Type u) [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{v} A]

/-- Inverting the weak equivalences of `InjectiveModel A` gives Mathlib's category of
complexes up to quasi-isomorphism (the homotopy category of `D(A)`). -/
theorem injectiveModel_isLocalization
    [(HomologicalComplex.quasiIso A (ComplexShape.down ℤ)).HasLocalization] :
    (HomologicalComplexUpToQuasiIso.Q : ChainComplex A ℤ ⥤ _).IsLocalization
      (weakEquivalences (InjectiveModel A)) := by
  change HomologicalComplexUpToQuasiIso.Q.IsLocalization
    (HomologicalComplex.quasiIso A (ComplexShape.down ℤ))
  infer_instance

/-- The maps `E(u, n) ⟶ E(𝟙 X, n)` of `generatingCofibrations A` are cofibrations of
`InjectiveModel A`. -/
theorem generatingCofibrations_le_cofibrations :
    (generatingCofibrations A : MorphismProperty (InjectiveModel A)) ≤
      cofibrations (InjectiveModel A) :=
  fun _ _ f hf ↦ (le_sInf (fun _ hW ↦ hW.1) : generatingCofibrations A ≤
    MorphismProperty.weakSaturation.{v} (generatingCofibrations A)) f hf

/-- Every cofibration of `InjectiveModel A` is a monomorphism of complexes (the easy half of
Lurie, Higher Algebra, Proposition 1.3.5.3): monomorphisms of `ChainComplex A ℤ` form a weakly
saturated class containing `C₀`. -/
theorem cofibrations_le_monomorphisms :
    cofibrations (InjectiveModel A) ≤ MorphismProperty.monomorphisms (InjectiveModel A) := by
  have : MorphismProperty.IsWeaklySaturated.{v}
      (MorphismProperty.monomorphisms (ChainComplex A ℤ)) := {}
  exact sInf_le ⟨fun _ _ φ hφ ↦ mono_of_generatingCofibrations φ hφ, this⟩

end InjectiveModel

end ChainComplex

namespace CategoryTheory.MorphismProperty

/-- Quasi-isomorphisms of homological complexes form a class of quasi-isomorphisms. -/
theorem isQuasiIsoClass_quasiIso (A : Type u) [Category.{v} A] [Abelian A] {ι : Type}
    (c : ComplexShape ι) : (HomologicalComplex.quasiIso A c).IsQuasiIsoClass :=
  { toIsStableUnderComposition := inferInstance
    isomorphisms_le := isomorphisms_le_of_containsIdentities _ }

/-- A class of quasi-isomorphisms is exactly a multiplicative class that respects isomorphisms
(Mathlib's `IsMultiplicative` and `RespectsIso`). -/
theorem isQuasiIsoClass_iff {C : Type u} [Category.{v} C] (W : MorphismProperty C) :
    W.IsQuasiIsoClass ↔ W.IsMultiplicative ∧ W.RespectsIso := by
  constructor
  · intro h
    exact ⟨{ id_mem := fun X ↦ h.isomorphisms_le _ (isomorphisms.infer_property _) },
      respectsIso_of_isStableUnderComposition h.isomorphisms_le⟩
  · rintro ⟨_, _⟩
    exact { isomorphisms_le := isomorphisms_le_of_containsIdentities W }

/-- The empty class is not a class of quasi-isomorphisms in a nonempty category. -/
theorem not_isQuasiIsoClass_bot {C : Type u} [Category.{v} C] [Nonempty C] :
    ¬ (⊥ : MorphismProperty C).IsQuasiIsoClass := fun h ↦ by
  obtain ⟨X⟩ := ‹Nonempty C›
  exact h.isomorphisms_le (𝟙 X) (isomorphisms.infer_property _)

/-- In the poset `Set ℕ` with every morphism a weak equivalence, `{0}` and `{1}` are
quasi-isomorphic through the zigzag `{0} ⟶ {0, 1} ⟵ {1}`, though there is no map between them. -/
theorem quasiIsomorphic_singleton_zero_one :
    (⊤ : MorphismProperty (Set ℕ)).QuasiIsomorphic {0} {1} :=
  .trans _ ({0, 1} : Set ℕ) _ (.rel _ _ ⟨homOfLE (by simp), top_apply _⟩)
    (.symm _ _ (.rel _ _ ⟨homOfLE (by simp), top_apply _⟩))

/-- With `W` the isomorphisms, quasi-isomorphic means isomorphic. -/
theorem quasiIsomorphic_isomorphisms_iff {C : Type u} [Category.{v} C] (c c' : C) :
    (isomorphisms C).QuasiIsomorphic c c' ↔ Nonempty (c ≅ c') := by
  unfold QuasiIsomorphic
  constructor
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨f, hf⟩ := h
      have : IsIso f := hf
      exact ⟨asIso f⟩
    | refl a => exact ⟨Iso.refl a⟩
    | symm a b _ ih => exact ih.map Iso.symm
    | trans a b c _ _ ih₁ ih₂ => exact ⟨ih₁.some.trans ih₂.some⟩
  · rintro ⟨e⟩
    exact .rel _ _ ⟨e.hom, isomorphisms.infer_property _⟩

end CategoryTheory.MorphismProperty

namespace ChainComplex

section QuasiIsoModel

open ZeroObject

/-- `E(ℚ, 0) = [ℚ --𝟙--> ℚ]` (degrees `0` and `-1`), a chain complex of `ℚ`-vector spaces of
total rank `2`. -/
noncomputable abbrev ratDisk : ChainComplex (ModuleCat.{0} ℚ) ℤ :=
  twoTermDisk (ModuleCat.of ℚ ℚ) 0

/-- `E(ℚ, 0)` is homotopy equivalent to the zero complex (it is contractible,
`disk_contractible`). -/
noncomputable def ratDiskHomotopyEquiv : HomotopyEquiv ratDisk 0 where
  hom := 0
  inv := 0
  homotopyHomInvId :=
    (Homotopy.ofEq zero_comp).trans (disk_contractible (ModuleCat.of ℚ ℚ) 0).some.symm
  homotopyInvHomId := Homotopy.ofEq ((isZero_zero _).eq_of_src _ _)

/-- The zero map `ratDisk ⟶ 0` is a quasi-isomorphism of complexes of `ℚ`-vector spaces. -/
theorem quasiIso_ratDisk_to_zero :
    HomologicalComplex.quasiIso (ModuleCat.{0} ℚ) (ComplexShape.down ℤ) (0 : ratDisk ⟶ 0) :=
  (HomologicalComplex.mem_quasiIso_iff _).2 ratDiskHomotopyEquiv.quasiIso_hom

/-- The quasi-isomorphism `E(ℚ, 0) ⟶ 0` is not an isomorphism: `E(ℚ, 0)` is not a zero
complex, its degree-`0` term being `ℚ`. So the quasi-isomorphisms strictly contain the
isomorphisms. -/
theorem not_isIso_ratDisk_to_zero : ¬ IsIso (0 : ratDisk ⟶ 0) := fun _ ↦ by
  have hz : IsZero ratDisk := (isZero_zero _).of_iso (asIso (0 : ratDisk ⟶ 0))
  have h0 : IsZero (ratDisk.X 0) :=
    (HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.down ℤ) 0).map_isZero hz
  have hq : IsZero (ModuleCat.of ℚ ℚ) := h0.of_iso
    (HomologicalComplex.doubleXIso₀ (𝟙 (ModuleCat.of ℚ ℚ))
      (ComplexShape.down_mk (0 : ℤ) (0 - 1) (Int.sub_add_cancel 0 1))).symm
  exact one_ne_zero (@Subsingleton.elim ℚ (ModuleCat.isZero_of_iff_subsingleton.1 hq) 1 0)

/-- `E(ℚ, 0) ≃ 0` in Costello's sense: connected by a chain of quasi-isomorphisms. -/
theorem quasiIsomorphic_ratDisk_zero :
    (HomologicalComplex.quasiIso (ModuleCat.{0} ℚ) (ComplexShape.down ℤ)).QuasiIsomorphic
      ratDisk 0 :=
  Relation.EqvGen.rel _ _ ⟨0, quasiIso_ratDisk_to_zero⟩

end QuasiIsoModel

end ChainComplex

namespace CategoryTheory.MorphismProperty

/-- The quasi-isomorphisms of chain complexes of `ℚ`-vector spaces form a class of
quasi-isomorphisms (Costello's `Z⁰A` for `A = Comp_ℚ`): `isQuasiIsoClass_quasiIso` at the named
carrier `ModuleCat ℚ`. The class has content: `quasiIso_ratDisk_to_zero` and
`not_isIso_ratDisk_to_zero` exhibit a quasi-isomorphism `E(ℚ, 0) ⟶ 0` that is not an
isomorphism. -/
theorem isQuasiIsoClass_quasiIso_rat :
    (HomologicalComplex.quasiIso (ModuleCat.{0} ℚ) (ComplexShape.down ℤ)).IsQuasiIsoClass :=
  isQuasiIsoClass_quasiIso (ModuleCat.{0} ℚ) (ComplexShape.down ℤ)

end CategoryTheory.MorphismProperty

namespace ChainComplex

/-- The quasi-isomorphisms of `ChainComplex (ModuleCat ℚ) ℤ` form a class of quasi-isomorphisms
(`CategoryTheory.MorphismProperty.isQuasiIsoClass_quasiIso_rat`). Non-degenerate: the quasi-isomorphism `E(ℚ, 0) ⟶ 0` is not an
isomorphism (`quasiIso_ratDisk_to_zero`, `not_isIso_ratDisk_to_zero`).
Catalogue: qt-def-category-with-a-notion-of-quasi-isomorphism-quasi-isomorphic. -/
theorem isQuasiIsoClass_quasiIso_rat :
    (HomologicalComplex.quasiIso (ModuleCat.{0} ℚ) (ComplexShape.down ℤ)).IsQuasiIsoClass :=
  CategoryTheory.MorphismProperty.isQuasiIsoClass_quasiIso_rat

/-- A chain map out of `ℤ[n]` into a chain complex (homological indexing, `ComplexShape.down ℤ`)
is determined by its degree-`n` component, `ℤ[n]` being concentrated in degree `n`. Catches an
`intSingle` built in the cohomological convention (a cochain complex, not an object of
`ChainComplex AddCommGrpCat ℤ`).
Catalogue: qt-not-chain-complex-z-n-concentrated-in-degree-n. -/
theorem intSingle_hom_ext (n : ℤ) {K : ChainComplex AddCommGrpCat.{0} ℤ}
    {φ ψ : intSingle n ⟶ K} (h : φ.f n = ψ.f n) : φ = ψ :=
  HomologicalComplex.from_single_hom_ext h

end ChainComplex

namespace ChainComplex

/-- `ℤ[1]` has `ℤ` in degree `1`. Catches an `intSingle` built in the cohomological degree `-n`:
that one agrees with the right one on `ℤ[0]`, but puts `ℤ[1]` in degree `-1`, leaving degree `1`
zero.
Catalogue: qt-not-chain-complex-z-n-concentrated-in-degree-n. -/
theorem intSingle_one_X_one : Nonempty ((intSingle 1).X 1 ≅ AddCommGrpCat.of ℤ) :=
  intSingle_X_self 1

/-- Every map of `C₀` between chain complexes of `ℚ`-vector spaces is a monomorphism. Catches a
`C₀` indexed by epimorphisms `u` instead of monomorphisms: `ℚ ⟶ 0` is epi, and
`E(ℚ ⟶ 0, 0) ⟶ E(𝟙 0, 0)` is not mono, its degree-`0` component being `ℚ ⟶ 0`.
Catalogue: qt-con-the-two-term-chain-complex-e-u-n-attached-to-a-monomorphism. -/
theorem mono_of_generatingCofibrations_rat :
    ∀ {K L : ChainComplex (ModuleCat.{0} ℚ) ℤ} (φ : K ⟶ L),
      generatingCofibrations (ModuleCat.{0} ℚ) φ → Mono φ :=
  fun φ hφ ↦ mono_of_generatingCofibrations φ hφ

section HomotopyAgreement

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Mathlib's `Homotopy u 0` is the source's nullhomotopy of `u : Z ⟶ F`: a family of maps
`h_m : Z_m ⟶ F_{m+1}` with `u = dh + hd` in every degree `m` (the degree `m - 1 + 1` of
`h_{m-1}`'s target identified with `m`).
Catalogue: qt-def-chain-homotopy-nullhomotopic-chain-map. -/
theorem nonempty_homotopy_zero_iff {Z F : ChainComplex C ℤ} (u : Z ⟶ F) :
    Nonempty (Homotopy u 0) ↔ ∃ h : ∀ m : ℤ, Z.X m ⟶ F.X (m + 1), ∀ m : ℤ,
      u.f m = Z.d m (m - 1) ≫ h (m - 1) ≫ (F.XIsoOfEq (Int.sub_add_cancel m 1)).hom +
        h m ≫ F.d (m + 1) m := by
  have key : ∀ (H : ∀ i j, Z.X i ⟶ F.X j) (a p q : ℤ) (e : p = q),
      H a p ≫ (F.XIsoOfEq e).hom = H a q := by
    rintro H a p q rfl
    simp
  constructor
  · rintro ⟨H⟩
    refine ⟨fun m ↦ H.hom m (m + 1), fun m ↦ ?_⟩
    have hm := H.comm m
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel m (m - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (m + 1) m by simp)] at hm
    rw [hm, key H.hom]
    simp
  · rintro ⟨h, hh⟩
    refine ⟨{ hom := fun i j ↦ if hij : i + 1 = j then h i ≫ (F.XIsoOfEq hij).hom else 0
              zero := fun i j hij ↦ dif_neg hij
              comm := fun m ↦ ?_ }⟩
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel m (m - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (m + 1) m by simp)]
    rw [dif_pos (Int.sub_add_cancel m 1), dif_pos rfl, hh m]
    simp

end HomotopyAgreement

end ChainComplex

