import Canon.Lemmas.ClassicalLanglands.AlgebraicStack.ClassifyingStack
import Canon.Lemmas.ClassicalLanglands.StackPoints.AutomorphismGroup

/-!
# The automorphism group of the point of a classifying stack

A map from a torsor to the trivial torsor on the base is a function on the torsor with values in
the group that turns the action into right multiplication. The group acts on these functions by
left multiplication, simply transitively, so it is the automorphism group of the trivial torsor.

## Main results

* `ClassicalLanglands.ClassifyingStack.exists_equiv`: the automorphism group of the point of `BG`
  is `G`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open scoped MonObj

namespace ClassicalLanglands.ClassifyingStack

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {a b : Bun (𝟙_ (Over B)) G}

/-- The function on a torsor of a map to the trivial torsor on the base. -/
def coordinate (m : a ⟶ point G) : a.torsor.tot ⟶ G :=
  (m.map.hom : a.torsor.tot ⟶ (𝟙_ (Over B) ⊗ 𝟙_ (Over B)) ⊗ G) ≫ snd _ G

theorem act_coordinate (m : a ⟶ point G) :
    a.torsor.act ≫ coordinate m = (fst _ G ≫ coordinate m) * snd _ G :=
  act_comp_snd m.map rfl

theorem coordinate_injective {m m' : a ⟶ point G} (h : coordinate m = coordinate m') : m = m' :=
  Bun.Hom.ext' (toUnit_unique _ _) (CartesianMonoidalCategory.hom_ext (Y := G) _ _
    (hom_ext_unit (toUnit_unique _ _)) h)

/-- A point of the group multiplies the maps to the trivial torsor on the left. -/
def translateMap (g : a.base ⟶ G) (m : a ⟶ point G) : a ⟶ point G where
  base := toUnit _
  map := toTrivial _ _ ((a.torsor.proj ≫ snd _ _ ≫ g) * coordinate m) (by
    rw [MonObj.comp_mul, act_coordinate, reassoc_of% a.torsor.act_proj, MonObj.comp_mul, mul_assoc])

theorem coordinate_translateMap (g : a.base ⟶ G) (m : a ⟶ point G) :
    coordinate (translateMap g m) = (a.torsor.proj ≫ snd _ _ ≫ g) * coordinate m :=
  lift_snd _ _

theorem translateMap_mul (g h : a.base ⟶ G) (m : a ⟶ point G) :
    translateMap (g * h) m = translateMap g (translateMap h m) :=
  coordinate_injective (by simp only [coordinate_translateMap, MonObj.comp_mul, mul_assoc])

theorem comp_translateMap (f : a ⟶ b) (g : b.base ⟶ G) (m : b ⟶ point G) :
    f ≫ translateMap g m = translateMap (f.base ≫ g) (f ≫ m) := by
  have h (m' : b ⟶ point G) : coordinate (f ≫ m') = f.map.hom ≫ coordinate m' :=
    Category.assoc _ _ _
  refine coordinate_injective ?_
  rw [h, coordinate_translateMap, coordinate_translateMap, h, MonObj.comp_mul,
    reassoc_of% f.map.isPullback.w, whiskerLeft_snd_assoc]

/-- **The group acts simply transitively** on the maps to the trivial torsor. -/
theorem existsUnique_translateMap (m m' : a ⟶ point G) :
    ∃! g : a.base ⟶ G, translateMap g m = m' := by
  let φ : a.torsor.tot ⟶ (𝟙_ (Over B) ⊗ 𝟙_ (Over B)) ⊗ G := m.map.hom
  let q : a.base ⟶ 𝟙_ (Over B) := m.base
  have hφ : IsPullback φ a.torsor.proj (fst (𝟙_ (Over B) ⊗ 𝟙_ (Over B)) G)
    ((𝟙_ (Over B)) ◁ q) := m.map.isPullback
  let s : 𝟙_ (Over B) ⊗ a.base ⟶ a.torsor.tot :=
    hφ.lift (lift ((𝟙_ (Over B)) ◁ q) 1) (𝟙 _) (by rw [lift_fst, Category.id_comp])
  have hs₁ : s ≫ coordinate m = 1 := by
    change s ≫ φ ≫ snd _ G = 1
    rw [IsPullback.lift_fst_assoc, lift_snd]
  have hs₂ : s ≫ a.torsor.proj = 𝟙 _ := IsPullback.lift_snd _ _ _ _
  have hX : snd (𝟙_ (Over B)) a.base ≫ lift (toUnit _) (𝟙 _) = 𝟙 _ := hom_ext_unit (by simp)
  have hunit : lift (a.torsor.proj ≫ s) (coordinate m) ≫ a.torsor.act = 𝟙 a.torsor.tot := by
    refine hφ.hom_ext (CartesianMonoidalCategory.hom_ext _ _
      (hom_ext_unit (toUnit_unique _ _)) ?_) ?_
    · change (_ ≫ _) ≫ coordinate m = _ ≫ coordinate m
      rw [Category.assoc, act_coordinate, MonObj.comp_mul, lift_fst_assoc, lift_snd, Category.assoc,
        hs₁, MonObj.comp_one, one_mul, Category.id_comp]
    · rw [Category.assoc, a.torsor.act_proj, lift_fst_assoc, Category.assoc, hs₂,
        Category.comp_id, Category.id_comp]
  refine ⟨lift (toUnit _) (𝟙 _) ≫ s ≫ coordinate m', coordinate_injective ?_, ?_⟩
  · have h := congrArg (· ≫ coordinate m') hunit
    simp only [Category.assoc, act_coordinate, MonObj.comp_mul, lift_fst_assoc, lift_snd,
      Category.id_comp] at h
    rw [coordinate_translateMap, reassoc_of% hX, h]
  · rintro g rfl
    rw [coordinate_translateMap, MonObj.comp_mul, hs₁, mul_one, reassoc_of% hs₂, lift_snd_assoc,
      Category.id_comp]

variable (B) in
instance isIso_point_hom : IsIso ((toBase G).obj (point G)).hom :=
  inferInstanceAs (IsIso (𝟙 B))

/-- **The automorphism group of the point of `BG` is `G`.** -/
theorem exists_equiv {k : Type u} [Field k] (G : Over (Spec (CommRingCat.of k))) [GrpObj G]
    [Flat G.hom] [LocallyOfFinitePresentation G.hom] :
    ∃ e : ∀ a : Over (point G), ((toBase G).obj a.left ⟶ G) ≃* ((toBase G).mapAut a.left).ker,
      ∀ (a b : Over (point G)) (f : a ⟶ b) (g : (toBase G).obj b.left ⟶ G),
        (e a ((toBase G).map f.left ≫ g)).1.hom ≫ f.left = f.left ≫ (e b g).1.hom :=
  Functor.exists_equiv_of_simplyTransitive translateMap translateMap_mul comp_translateMap
    existsUnique_translateMap

end ClassicalLanglands.ClassifyingStack
