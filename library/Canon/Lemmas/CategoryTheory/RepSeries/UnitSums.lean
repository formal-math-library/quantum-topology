/-
Direct sums of copies of the unit object, in vector spaces and in representations.
-/
import Mathlib.RepresentationTheory.FDRep
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Direct sums of copies of the unit object

In an abelian monoidal category the objects that are isomorphic to a direct sum of finitely
many copies of the unit object form the trivial tensor subcategory.  This file describes them
in the two families of examples that the tests of nilpotent tensor categories use:

* every finite-dimensional vector space is such a sum (`exists_iso_biproduct_unit_fgModuleCat`);
* a finite-dimensional representation of a group is such a sum exactly when every group
  element acts on it as the identity (`exists_iso_biproduct_unit_iff_forall_ρ_eq_id`);
* a simple object that is such a sum is isomorphic to the unit object
  (`nonempty_iso_unit_of_simple_of_iso_biproduct`).

It also proves that on a simple representation a group element whose action commutes with
the whole action and squares to the identity acts as the identity or as minus the identity
(`ρ_eq_id_or_eq_neg_id_of_simple`), and that a group element acting on a representation `X`
by a scalar of square one acts as the identity on `X ⊗ Xᘁ` (`tensor_rightDual_ρ_eq_id`).
-/

open CategoryTheory MonoidalCategory Limits

universe v u

namespace CategoryTheory.RepSeries

attribute [local instance] Abelian.hasFiniteBiproducts

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

/-- A simple object that is isomorphic to a direct sum of finitely many copies of the unit
object is isomorphic to the unit object. -/
theorem nonempty_iso_unit_of_simple_of_iso_biproduct {X : C} [Simple X] {m : ℕ}
    (e : X ≅ ⨁ fun _ : Fin m => 𝟙_ C) : Nonempty (X ≅ 𝟙_ C) := by
  cases m with
  | zero =>
    have hZ : IsZero (⨁ fun _ : Fin 0 => 𝟙_ C) :=
      (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun j => Fin.elim0 j)
    exact absurd (hZ.of_iso e) (Simple.not_isZero X)
  | succ n =>
    let f : 𝟙_ C ⟶ X := biproduct.ι (fun _ : Fin (n + 1) => 𝟙_ C) 0 ≫ e.inv
    have hf : f ≠ 0 := fun h0 => by
      have h1 : biproduct.ι (fun _ : Fin (n + 1) => 𝟙_ C) 0 = 0 := by
        have h2 : f ≫ e.hom = 0 := by rw [h0, zero_comp]
        simpa only [f, Category.assoc, Iso.inv_hom_id, Category.comp_id] using h2
      have h3 : 𝟙 (𝟙_ C) = 0 := by
        rw [← biproduct.ι_π_self (fun _ : Fin (n + 1) => 𝟙_ C) 0, h1, zero_comp]
      have h4 : 𝟙 (⨁ fun _ : Fin (n + 1) => 𝟙_ C) = 0 :=
        biproduct.hom_ext _ _ fun j => by
          rw [Category.id_comp, zero_comp, ← Category.comp_id (biproduct.π _ j), h3, comp_zero]
      exact Simple.not_isZero X (((IsZero.iff_id_eq_zero _).2 h4).of_iso e)
    have := isIso_of_mono_of_nonzero hf
    exact ⟨(asIso f).symm⟩

end Abelian

section Vec

variable {k : Type u} [Field k]

/-- The bicone that exhibits a finite-dimensional vector space with a basis indexed by
`Fin m` as a direct sum of `m` copies of the line. -/
noncomputable def basisBicone (X : FGModuleCat.{u} k) {m : ℕ} (b : Module.Basis (Fin m) k X) :
    Bicone fun _ : Fin m => 𝟙_ (FGModuleCat.{u} k) where
  pt := X
  ι i := FGModuleCat.ofHom (LinearMap.toSpanSingleton k X (b i))
  π i := FGModuleCat.ofHom (b.coord i)
  ι_π i j := by
    apply FGModuleCat.hom_ext
    ext
    change b.coord j (LinearMap.toSpanSingleton k X (b i) 1) = _
    rw [LinearMap.toSpanSingleton_apply, one_smul, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : i = j
    · subst h
      simp
    · rw [if_neg h, dif_neg h]
      rfl

/-- The bicone of a basis is total: the sum of its projections followed by its inclusions is
the identity. -/
theorem basisBicone_total (X : FGModuleCat.{u} k) {m : ℕ} (b : Module.Basis (Fin m) k X) :
    ∑ j, (basisBicone X b).π j ≫ (basisBicone X b).ι j = 𝟙 X := by
  apply FGModuleCat.hom_ext
  ext v
  have h : ∀ (s : Finset (Fin m)),
      (∑ j ∈ s, (basisBicone X b).π j ≫ (basisBicone X b).ι j).hom.hom v =
        ∑ j ∈ s, b.coord j v • b j := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl
  rw [h]
  exact b.sum_repr v

/-- Every finite-dimensional vector space is isomorphic to a direct sum of finitely many
copies of the line, the unit object of the category of finite-dimensional vector spaces. -/
theorem exists_iso_biproduct_unit_fgModuleCat (X : FGModuleCat.{u} k) :
    ∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ (FGModuleCat.{u} k)) :=
  ⟨Module.finrank k X, ⟨biproduct.uniqueUpToIso _
    (isBilimitOfTotal (basisBicone X (Module.finBasis k X)) (basisBicone_total X _))⟩⟩

end Vec

section Rep

variable {k : Type u} [Field k] {G : Type u} [Group G]

/-- The bicone that exhibits a finite-dimensional representation on which every group element
acts as the identity, with a basis indexed by `Fin m`, as a direct sum of `m` copies of the
unit representation. -/
noncomputable def trivialBicone (X : Action (FGModuleCat.{u} k) G) (hX : ∀ g, X.ρ g = 𝟙 X.V)
    {m : ℕ} (b : Module.Basis (Fin m) k X.V) :
    Bicone fun _ : Fin m => 𝟙_ (Action (FGModuleCat.{u} k) G) where
  pt := X
  ι i := ⟨(basisBicone X.V b).ι i, fun g =>
    (Category.id_comp _).trans ((Category.comp_id _).symm.trans (by rw [hX g]; rfl))⟩
  π i := ⟨(basisBicone X.V b).π i, fun g =>
    (by rw [hX g]; rfl : X.ρ g ≫ (basisBicone X.V b).π i = 𝟙 _ ≫ (basisBicone X.V b).π i).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)⟩
  ι_π i j := by
    apply Action.Hom.ext
    change (basisBicone X.V b).ι i ≫ (basisBicone X.V b).π j = _
    rw [(basisBicone X.V b).ι_π]
    by_cases h : i = j
    · subst h
      simp
    · rw [dif_neg h, dif_neg h]
      rfl

/-- A finite-dimensional representation on which every group element acts as the identity is
isomorphic to a direct sum of finitely many copies of the unit representation. -/
theorem exists_iso_biproduct_unit_of_forall_ρ_eq_id (X : Action (FGModuleCat.{u} k) G)
    (hX : ∀ g, X.ρ g = 𝟙 X.V) :
    ∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ (Action (FGModuleCat.{u} k) G)) := by
  refine ⟨Module.finrank k X.V, ⟨biproduct.uniqueUpToIso _
    (isBilimitOfTotal (trivialBicone X hX (Module.finBasis k X.V)) ?_)⟩⟩
  apply Action.Hom.ext
  rw [Action.sum_hom]
  exact basisBicone_total X.V _

/-- A finite-dimensional representation that is isomorphic to a direct sum of finitely many
copies of the unit representation has every group element acting as the identity. -/
theorem ρ_eq_id_of_iso_biproduct_unit {X : Action (FGModuleCat.{u} k) G} {m : ℕ}
    (e : X ≅ ⨁ fun _ : Fin m => 𝟙_ (Action (FGModuleCat.{u} k) G)) (g : G) : X.ρ g = 𝟙 X.V := by
  set B := ⨁ fun _ : Fin m => 𝟙_ (Action (FGModuleCat.{u} k) G) with hB
  have hι : ∀ j : Fin m, (biproduct.ι (fun _ : Fin m => 𝟙_ (Action (FGModuleCat.{u} k) G)) j).hom ≫
      B.ρ g = (biproduct.ι (fun _ : Fin m => 𝟙_ (Action (FGModuleCat.{u} k) G)) j).hom := fun j => by
    have h := (biproduct.ι (fun _ : Fin m => 𝟙_ (Action (FGModuleCat.{u} k) G)) j).comm g
    rw [← h]
    simp
  have htot : ∑ j : Fin m, (biproduct.π (fun _ : Fin m => 𝟙_ (Action (FGModuleCat.{u} k) G)) j).hom ≫
      (biproduct.ι (fun _ : Fin m => 𝟙_ (Action (FGModuleCat.{u} k) G)) j).hom = 𝟙 B.V := by
    have h := congrArg Action.Hom.hom
      (biproduct.total (f := fun _ : Fin m => 𝟙_ (Action (FGModuleCat.{u} k) G)))
    rw [Action.sum_hom] at h
    exact h
  have hBρ : B.ρ g = 𝟙 B.V := by
    calc B.ρ g = (𝟙 B.V) ≫ B.ρ g := (Category.id_comp _).symm
      _ = 𝟙 B.V := by
        rw [← htot, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Category.assoc, hι]
  have h1 := e.hom.comm g
  rw [hBρ, Category.comp_id] at h1
  have h2 : Mono e.hom.hom := by
    have : IsIso e.hom.hom := (Action.forget _ _).map_isIso e.hom
    infer_instance
  rw [← cancel_mono e.hom.hom, h1, Category.id_comp]

/-- A finite-dimensional representation is isomorphic to a direct sum of finitely many copies
of the unit representation exactly when every group element acts on it as the identity. -/
theorem exists_iso_biproduct_unit_iff_forall_ρ_eq_id (X : Action (FGModuleCat.{u} k) G) :
    (∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ (Action (FGModuleCat.{u} k) G))) ↔
      ∀ g, X.ρ g = 𝟙 X.V :=
  ⟨fun ⟨_, ⟨e⟩⟩ g => ρ_eq_id_of_iso_biproduct_unit e g,
    exists_iso_biproduct_unit_of_forall_ρ_eq_id X⟩

/-- On a simple finite-dimensional representation, a group element whose action commutes with
the action of every group element and squares to the identity acts as the identity or as minus
the identity. -/
theorem ρ_eq_id_or_eq_neg_id_of_simple (X : Action (FGModuleCat.{u} k) G) [Simple X] (g : G)
    (hcomm : ∀ h : G, X.ρ h ≫ X.ρ g = X.ρ g ≫ X.ρ h) (hsq : X.ρ g ≫ X.ρ g = 𝟙 X.V) :
    X.ρ g = 𝟙 X.V ∨ X.ρ g = -𝟙 X.V := by
  let r : X.V ⟶ X.V := X.ρ g
  have hr : ∀ h : G, X.ρ h ≫ r = r ≫ X.ρ h := hcomm
  have hrr : r ≫ r = 𝟙 X.V := hsq
  let φ : X ⟶ X := ⟨r - 𝟙 X.V, fun h => by
    rw [Preadditive.comp_sub, Preadditive.sub_comp, hr h, Category.comp_id, Category.id_comp]⟩
  let ψ : X ⟶ X := ⟨r + 𝟙 X.V, fun h => by
    rw [Preadditive.comp_add, Preadditive.add_comp, hr h, Category.comp_id, Category.id_comp]⟩
  have hφψ : φ ≫ ψ = 0 := by
    apply Action.Hom.ext
    change (r - 𝟙 X.V) ≫ (r + 𝟙 X.V) = 0
    rw [Preadditive.sub_comp, Preadditive.comp_add, Preadditive.comp_add, hrr, Category.comp_id,
      Category.id_comp, Category.id_comp]
    abel
  by_cases hφ : φ = 0
  · left
    have h : r - 𝟙 X.V = 0 := congrArg Action.Hom.hom hφ
    exact sub_eq_zero.1 h
  · right
    have := isIso_of_hom_simple hφ
    have hψ : ψ = 0 := by
      rw [← cancel_epi φ, hφψ, comp_zero]
    have h : r + 𝟙 X.V = 0 := congrArg Action.Hom.hom hψ
    exact eq_neg_of_add_eq_zero_left h

/-- The right mate of a scalar multiple of an identity is the same multiple of the identity. -/
theorem rightAdjointMate_smul_id {C : Type*} [Category C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (X : C) [HasRightDual X]
    (c : k) : (c • 𝟙 X)ᘁ = c • 𝟙 Xᘁ := by
  rw [← rightAdjointMate_id]
  simp only [rightAdjointMate, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul]

/-- A group element that acts on a finite-dimensional representation `X` by a scalar of
square one acts as the identity on the tensor product of `X` with its right dual. -/
theorem tensor_rightDual_ρ_eq_id (X : Action (FGModuleCat.{u} k) G) (g : G) (c : k)
    (hc : c * c = 1) (hg : X.ρ g = c • 𝟙 X.V) : (X ⊗ Xᘁ).ρ g = 𝟙 (X ⊗ Xᘁ).V := by
  have hinv : X.ρ g⁻¹ = c • 𝟙 X.V := by
    have h1 : X.ρ g ≫ X.ρ g⁻¹ = 𝟙 X.V := by
      rw [← End.mul_def, ← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [hg, Linear.smul_comp, Category.id_comp] at h1
    calc X.ρ g⁻¹ = (c * c) • X.ρ g⁻¹ := by rw [hc, one_smul]
      _ = c • (c • X.ρ g⁻¹) := (smul_smul _ _ _).symm
      _ = c • 𝟙 X.V := by rw [h1]
  rw [Action.tensor_ρ, Action.rightDual_ρ, hg, hinv, rightAdjointMate_smul_id]
  change (c • 𝟙 X.V) ⊗ₘ (c • 𝟙 (X.V)ᘁ) = 𝟙 (X.V ⊗ (X.V)ᘁ)
  rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, hc, one_smul, id_whiskerRight, whiskerLeft_id,
    Category.comp_id]

end Rep

end CategoryTheory.RepSeries
