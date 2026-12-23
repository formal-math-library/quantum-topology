import Canon.CategoryTheory.Monoidal.Center.Modularization
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Field.ZMod
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.RepresentationTheory.FDRep

noncomputable section

namespace CategoryTheory.ModularizationWidening.SemisimpleTensor

open MonoidalCategory Limits Multiplicative

/-- The ambient category `Rep_{𝔽₂}(ℤ/2)` of finite-dimensional modular representations.
See more: Müger, On the structure of modular categories, §2.1, unnumbered (p. 4).

Catalogue: qt-def-semisimple-tensor-subcategory. -/
abbrev RepF2 : Type 1 := FDRep (ZMod 2) (Multiplicative (ZMod 2))

/-- Left duals of `Rep_{𝔽₂}(ℤ/2)` through the symmetric braiding: `ᘁX = Xᘁ`.
See more: Müger, On the structure of modular categories, §2.1, unnumbered (p. 4).

Catalogue: qt-def-semisimple-tensor-subcategory. -/
instance leftRigidRepF2 : LeftRigidCategory RepF2 :=
  BraidedCategory.leftRigidCategoryOfRightRigidCategory

/-- The *trivial-isotypic* objects: every group element acts as the identity.
See more: Müger, On the structure of modular categories, §2.1, unnumbered (p. 4).

Catalogue: qt-def-semisimple-tensor-subcategory. -/
def trivialIsotypic : ObjectProperty RepF2 :=
  fun X => ∀ g : Multiplicative (ZMod 2), Action.ρ X g = 𝟙 X.V

/-- The trivial-isotypic objects form a semisimple tensor subcategory of `Rep_{𝔽₂}(ℤ/2)`: closed
under retracts, binary direct sums, tensor products and left duals.
See more: Müger, On the structure of modular categories, §2.1, unnumbered (p. 4).
Catalogue: qt-def-semisimple-tensor-subcategory. -/
theorem isSemisimpleTensorSubcategory_trivialIsotypic :
    trivialIsotypic.IsSemisimpleTensorSubcategory where
  isStableUnderRetracts := ⟨fun {X Y} r hY g =>
    calc Action.ρ X g = Action.ρ X g ≫ (r.i ≫ r.r).hom := by
          rw [r.retract, Action.id_hom, Category.comp_id]
      _ = (Action.ρ X g ≫ r.i.hom) ≫ r.r.hom := by rw [Action.comp_hom, Category.assoc]
      _ = (r.i.hom ≫ Action.ρ Y g) ≫ r.r.hom := by rw [r.i.comm]
      _ = r.i.hom ≫ r.r.hom := by rw [hY g, Category.comp_id]
      _ = 𝟙 X.V := by rw [← Action.comp_hom, r.retract, Action.id_hom]⟩
  prop_biprod {X Y} _ hX hY g :=
    calc Action.ρ (X ⊞ Y) g
        = Action.ρ (X ⊞ Y) g ≫ ((biprod.fst : X ⊞ Y ⟶ X) ≫ biprod.inl +
            (biprod.snd : X ⊞ Y ⟶ Y) ≫ biprod.inr).hom := by
          rw [biprod.total, Action.id_hom, Category.comp_id]
      _ = (Action.ρ (X ⊞ Y) g ≫ (biprod.fst : X ⊞ Y ⟶ X).hom) ≫ (biprod.inl : X ⟶ X ⊞ Y).hom +
            (Action.ρ (X ⊞ Y) g ≫ (biprod.snd : X ⊞ Y ⟶ Y).hom) ≫
              (biprod.inr : Y ⟶ X ⊞ Y).hom := by
          simp only [Action.add_hom, Action.comp_hom, Preadditive.comp_add, Category.assoc]
      _ = ((biprod.fst : X ⊞ Y ⟶ X).hom ≫ Action.ρ X g) ≫ (biprod.inl : X ⟶ X ⊞ Y).hom +
            ((biprod.snd : X ⊞ Y ⟶ Y).hom ≫ Action.ρ Y g) ≫ (biprod.inr : Y ⟶ X ⊞ Y).hom := by
          rw [(biprod.fst : X ⊞ Y ⟶ X).comm, (biprod.snd : X ⊞ Y ⟶ Y).comm]
      _ = (biprod.fst : X ⊞ Y ⟶ X).hom ≫ (biprod.inl : X ⟶ X ⊞ Y).hom +
            (biprod.snd : X ⊞ Y ⟶ Y).hom ≫ (biprod.inr : Y ⟶ X ⊞ Y).hom := by
          rw [hX g, hY g, Category.comp_id, Category.comp_id]
      _ = (𝟙 (X ⊞ Y) : X ⊞ Y ⟶ X ⊞ Y).hom := by
          rw [← biprod.total, Action.add_hom, Action.comp_hom, Action.comp_hom]
      _ = 𝟙 (X ⊞ Y).V := Action.id_hom _
  prop_tensor {X Y} hX hY g := by
    show Action.ρ X g ⊗ₘ Action.ρ Y g = 𝟙 (X.V ⊗ Y.V)
    rw [hX g, hY g, MonoidalCategory.id_tensorHom_id]
  prop_leftDual {X} hX g := by
    show Action.ρ (Xᘁ : RepF2) g = 𝟙 _
    exact (Action.rightDual_ρ X g).trans (by rw [hX]; exact rightAdjointMate_id)

/-- The Jordan block `(x, y) ↦ (x + y, y)` on `𝔽₂²`, an involution in characteristic `2`.
See more: Müger, On the structure of modular categories, §2.1, unnumbered (p. 4).

Catalogue: qt-def-semisimple-tensor-subcategory. -/
def jordanMap : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun v i := v i + if i = 0 then v 1 else 0
  map_add' v w := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The Jordan block squares to the identity over `𝔽₂`.
See more: Müger, On the structure of modular categories, §2.1, unnumbered (p. 4).

Catalogue: qt-def-semisimple-tensor-subcategory. -/
theorem jordanMap_mul_self : jordanMap * jordanMap = LinearMap.id := by
  refine LinearMap.ext fun v => funext fun i => ?_
  have h2 : v 1 + v 1 = 0 := CharTwo.add_self_eq_zero (v 1)
  fin_cases i
  · show v 0 + v 1 + (v 1 + 0) = v 0
    rw [add_zero, add_assoc, h2, add_zero]
  · show v 1 + 0 + 0 = v 1
    rw [add_zero, add_zero]

/-- The representation of `ℤ/2` on `𝔽₂²` whose generator acts by the Jordan block.
See more: Müger, On the structure of modular categories, §2.1, unnumbered (p. 4).

Catalogue: qt-def-semisimple-tensor-subcategory. -/
def jordanRep : Representation (ZMod 2) (Multiplicative (ZMod 2)) (Fin 2 → ZMod 2) where
  toFun a := if a = 1 then LinearMap.id else jordanMap
  map_one' := if_pos rfl
  map_mul' a b := by
    have hc : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = ofAdd 1 := fun a => by
      obtain ⟨b, rfl⟩ : ∃ b : ZMod 2, ofAdd b = a := ⟨toAdd a, rfl⟩
      fin_cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hg : (ofAdd 1 : Multiplicative (ZMod 2)) * ofAdd 1 = 1 := rfl
    have hne : (ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
    rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl
    · simp only [mul_one, if_true]; rfl
    · simp only [one_mul, if_true, if_neg hne]; rfl
    · simp only [mul_one, if_true, if_neg hne]; rfl
    · simp only [hg, if_true, if_neg hne, jordanMap_mul_self]

/-- The Jordan block `J`, a two-dimensional object of `Rep_{𝔽₂}(ℤ/2)`.
See more: Müger, On the structure of modular categories, §2.1, unnumbered (p. 4).

Catalogue: qt-def-semisimple-tensor-subcategory. -/
abbrev jordan : RepF2 := FDRep.of jordanRep

/-- The generator acts on `J` by the Jordan block.
See more: Müger, On the structure of modular categories, §2.1, unnumbered (p. 4).

Catalogue: qt-def-semisimple-tensor-subcategory. -/
theorem jordanRep_ofAdd_one : jordanRep (ofAdd 1) = jordanMap := by
  have hne : (ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
  simp only [jordanRep, MonoidHom.coe_mk, OneHom.coe_mk, if_neg hne]

/-- The vector `(1, 0)` of `J` is fixed by the group.
See more: Müger, On the structure of modular categories, §2.1, unnumbered (p. 4).

Catalogue: qt-def-semisimple-tensor-subcategory. -/
theorem jordanRep_single (g : Multiplicative (ZMod 2)) :
    jordanRep g (Pi.single 0 1) = Pi.single 0 1 := by
  by_cases hg : g = 1
  · simp only [jordanRep, MonoidHom.coe_mk, OneHom.coe_mk, if_pos hg, LinearMap.id_apply]
  · simp only [jordanRep, MonoidHom.coe_mk, OneHom.coe_mk, if_neg hg]
    funext j
    fin_cases j <;> rfl

/-- The invariant line `𝟙 ⟶ J`, `c ↦ (c, 0)`.
See more: Müger, On the structure of modular categories, §2.1, unnumbered (p. 4).

Catalogue: qt-def-semisimple-tensor-subcategory. -/
def invariantLine : 𝟙_ RepF2 ⟶ jordan where
  hom := FGModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) (Fin 2 → ZMod 2) (Pi.single 0 1))
  comm g := by
    apply FGModuleCat.hom_ext
    refine LinearMap.ext fun c => funext fun i => ?_
    show LinearMap.toSpanSingleton (ZMod 2) (Fin 2 → ZMod 2) (Pi.single 0 1) c i =
      jordanRep g (LinearMap.toSpanSingleton (ZMod 2) (Fin 2 → ZMod 2) (Pi.single 0 1) c) i
    rw [LinearMap.toSpanSingleton_apply, map_smul, jordanRep_single]

/-- The invariant line `𝟙 ⟶ J` is a monomorphism: `c ↦ (c, 0)` is injective.
See more: Müger, On the structure of modular categories, §2.1, unnumbered (p. 4).

Catalogue: qt-def-semisimple-tensor-subcategory. -/
theorem mono_invariantLine : Mono invariantLine :=
  ⟨fun {Z} a b h => by
    apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    refine LinearMap.ext fun z => ?_
    have h0 := congrArg (fun φ : Z ⟶ jordan => φ.hom.hom z 0) h
    change LinearMap.toSpanSingleton (ZMod 2) (Fin 2 → ZMod 2) (Pi.single 0 1) (a.hom.hom z) 0 =
      LinearMap.toSpanSingleton (ZMod 2) (Fin 2 → ZMod 2) (Pi.single 0 1) (b.hom.hom z) 0 at h0
    simpa [LinearMap.toSpanSingleton_apply] using h0⟩

/-- The invariant line `𝟙 ⟶ J` has no retraction: an equivariant `r : J → 𝟙` satisfies
`r(x + y, y) = r(x, y)`, so `r(1, 0) = 0`, against `r(1, 0) = 1`.
See more: Müger, On the structure of modular categories, §2.1, unnumbered (p. 4).

Catalogue: qt-def-semisimple-tensor-subcategory. -/
theorem not_isSplitMono_invariantLine : ¬ IsSplitMono invariantLine := by
  rintro ⟨⟨⟨r, hr⟩⟩⟩
  have h1 := congrArg (fun φ : 𝟙_ RepF2 ⟶ 𝟙_ RepF2 => φ.hom.hom (1 : ZMod 2)) hr
  change r.hom.hom (LinearMap.toSpanSingleton (ZMod 2) (Fin 2 → ZMod 2) (Pi.single 0 1) 1) =
    (1 : ZMod 2) at h1
  rw [LinearMap.toSpanSingleton_apply, one_smul] at h1
  have h2 := congrArg (fun φ => φ.hom (Pi.single 1 1 : Fin 2 → ZMod 2)) (r.comm (ofAdd 1))
  change r.hom.hom (jordanRep (ofAdd 1) (Pi.single 1 1)) = r.hom.hom (Pi.single 1 1) at h2
  have hJ : jordanMap (Pi.single 1 1) = Pi.single 0 1 + Pi.single 1 1 := by
    funext j
    fin_cases j <;> rfl
  rw [jordanRep_ofAdd_one, hJ, map_add] at h2
  have h3 : r.hom.hom (Pi.single 0 1) = (0 : ZMod 2) :=
    add_right_cancel (h2.trans (zero_add _).symm)
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (h1.symm.trans h3)

/-- The unit `𝟙` is trivial-isotypic.
See more: Müger, On the structure of modular categories, §2.1, unnumbered (p. 4).

Catalogue: qt-def-semisimple-tensor-subcategory. -/
theorem trivialIsotypic_tensorUnit : trivialIsotypic (𝟙_ RepF2) :=
  fun _ => rfl

/-- The Jordan block is not trivial-isotypic: the generator moves `(0, 1)` to `(1, 1)`.
See more: Müger, On the structure of modular categories, §2.1, unnumbered (p. 4).

Catalogue: qt-def-semisimple-tensor-subcategory. -/
theorem not_trivialIsotypic_jordan : ¬ trivialIsotypic jordan := fun h => by
  have h1 := congrArg (fun f => f.hom (Pi.single 1 1 : Fin 2 → ZMod 2) 0) (h (ofAdd 1))
  change jordanRep (ofAdd 1) (Pi.single 1 1) 0 = (Pi.single 1 1 : Fin 2 → ZMod 2) 0 at h1
  rw [jordanRep_ofAdd_one] at h1
  exact absurd h1 (by decide)

/-- The widening: in `Rep_{𝔽₂}(ℤ/2)` the trivial-isotypic objects form a semisimple
tensor subcategory in the library's sense, non-degenerate (it holds `𝟙`, not the Jordan block
`J`); and the ambient category is not semisimple, which Müger's definition presupposes: the
monomorphism `𝟙 ⟶ J` does not split, whereas in a semisimple category every monomorphism splits.
See more: Müger, On the structure of modular categories, §2.1, unnumbered (p. 4).
Catalogue: qt-def-semisimple-tensor-subcategory. -/
theorem isSemisimpleTensorSubcategory_of_not_semisimple :
    trivialIsotypic.IsSemisimpleTensorSubcategory ∧ trivialIsotypic (𝟙_ RepF2) ∧
      ¬ trivialIsotypic jordan ∧
      ¬ ∀ {X Y : RepF2} (f : X ⟶ Y), Mono f → IsSplitMono f :=
  ⟨isSemisimpleTensorSubcategory_trivialIsotypic, trivialIsotypic_tensorUnit,
    not_trivialIsotypic_jordan,
    fun h => not_isSplitMono_invariantLine (h invariantLine mono_invariantLine)⟩

end CategoryTheory.ModularizationWidening.SemisimpleTensor
