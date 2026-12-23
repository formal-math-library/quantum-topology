/-
The ends of a row of tori.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Frame

/-!
# The ends of a row of tori

In the closed surface `u ≫ T^g ≫ e` the two tubes of the first torus are one, by the twist moving
round the bend of `u ≫ Δ`, and so are those of the last torus, by the Ribbon relation at `m ≫ e`.
The necks at the two ends bound discs, so their twists are trivial.

## Main results

* `MappingClass.surfaceHom_leftTube_first`, `MappingClass.surfaceHom_leftTube_last`.
* `MappingClass.surfaceHom_twist_first`, `MappingClass.surfaceHom_twist_last`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

variable {N : SymMonBicat.{w, v, u}} (D : ModularObjectData N)

/-- Automorphisms of the first torus which agree after the cup agree on the surface. -/
theorem surfaceHom_torusAt_first {x y : Aut (torus D)}
    (e : beforeHom D.unit (torus D) x = beforeHom D.unit (torus D) y) :
    ∀ g : ℕ, surfaceHom D g (torusAt D g 1 x) = surfaceHom D g (torusAt D g 1 y)
  | 0 => rfl
  | g + 1 => by
    have k : ∀ z : Aut (torus D), (surfaceHom D (g + 1) (torusAt D (g + 1) 1 z)).hom =
        D.unit ◁ (z.hom ▷ tower D g) ▷ D.counit := fun z => rfl
    refine Iso.ext ?_
    rw [k, k]
    have e' : D.unit ◁ x.hom = D.unit ◁ y.hom := congrArg Iso.hom e
    generalize x.hom = s, y.hom = t at e' ⊢
    calc D.unit ◁ (s ▷ tower D g) ▷ D.counit
        = 𝟙 _ ⊗≫ (D.unit ◁ s) ▷ (tower D g ≫ D.counit) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [e']; bicategory

/-- Automorphisms of the last torus which agree before the cap agree on the row and its cap. -/
theorem afterHom_torusAt_last {x y : Aut (torus D)}
    (e : afterHom (torus D) D.counit x = afterHom (torus D) D.counit y) :
    ∀ g : ℕ, afterHom (tower D g) D.counit (torusAt D g g x) =
      afterHom (tower D g) D.counit (torusAt D g g y)
  | 0 => rfl
  | 1 => by
    have e' : x.hom ▷ D.counit = y.hom ▷ D.counit := congrArg Iso.hom e
    refine Iso.ext ?_
    show (x.hom ▷ 𝟙 D.obj) ▷ D.counit = (y.hom ▷ 𝟙 D.obj) ▷ D.counit
    generalize x.hom = s, y.hom = t at e' ⊢
    calc (s ▷ 𝟙 D.obj) ▷ D.counit
        = 𝟙 _ ⊗≫ s ▷ D.counit ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [e']; bicategory
  | g + 2 => by
    have ih : (torusAt D (g + 1) (g + 1) x).hom ▷ D.counit =
        (torusAt D (g + 1) (g + 1) y).hom ▷ D.counit :=
      congrArg Iso.hom (afterHom_torusAt_last e (g + 1))
    refine Iso.ext ?_
    show (torus D ◁ (torusAt D (g + 1) (g + 1) x).hom) ▷ D.counit =
      (torus D ◁ (torusAt D (g + 1) (g + 1) y).hom) ▷ D.counit
    rw [whisker_assoc, whisker_assoc, ih]

/-- **`e ▷ e = d ▷ e`**: after the torus the cap moves the twist from one tube to the other. -/
theorem afterHom_counit_leftTube (hL : D.RibbonLaw) :
    afterHom (torus D) D.counit (leftTube D) = afterHom (torus D) D.counit (rightTube D) := by
  have key : ∀ x : Aut (𝟙 (N.monoidal.tensorObj D.obj D.obj)),
      (afterHom (torus D) D.counit (insertHom D.comul D.mul x)).hom =
        (α_ D.comul D.mul D.counit).hom ≫ D.comul ◁ inLoop x.hom (D.mul ≫ D.counit) ≫
          (α_ D.comul D.mul D.counit).inv := fun x => by
    simp only [afterHom_hom, insertHom_hom, inLoop]
    generalize x.hom = f
    bicategory
  refine Iso.ext ?_
  simp only [leftTube, rightTube, key]
  refine congrArg (fun t => (α_ D.comul D.mul D.counit).hom ≫ D.comul ◁ t ≫
    (α_ D.comul D.mul D.counit).inv) ?_
  show inLoop (pairLoop _ D.twist.hom (𝟙 _)) _ = inLoop (pairLoop _ (𝟙 _) D.twist.hom) _
  simp only [inLoop, pairLoop, comp_whiskerRight]
  rw [hL]

/-- The twist is trivial on the cap, as it is on the cup. -/
theorem inLoop_twist_counit (hu : D.unit ◁ D.twist.hom = 𝟙 _) (hB : D.BiadjointLaw) :
    inLoop D.twist.hom D.counit = 𝟙 D.counit := by
  have hz := hB.2.1.2
  have hμ : D.mu ≫ D.twist.hom = D.mu := by
    have hu' : outLoop D.unit D.twist.hom = 𝟙 D.unit := by simp [outLoop, hu]
    calc D.mu ≫ D.twist.hom = D.mu ≫ outLoop (𝟙 _) D.twist.hom := by
          rw [outLoop_one, inLoop_one]
      _ = outLoop (D.counit ≫ D.unit) D.twist.hom ≫ D.mu := (outLoop_natural _ _).symm
      _ = D.mu := by rw [outLoop_comp₂, hu', whiskerLeft_id]; exact Category.id_comp _
  calc inLoop D.twist.hom D.counit
      = (ρ_ D.counit).inv ≫ rightZigzag D.nu D.mu ≫ D.twist.hom ▷ D.counit ≫
          (λ_ D.counit).hom := by rw [hz]; simp [inLoop]
    _ = 𝟙 _ ⊗≫ D.counit ◁ D.nu ⊗≫ (D.mu ≫ D.twist.hom) ▷ D.counit ⊗≫ 𝟙 _ := by
        simp only [rightZigzag]; bicategory
    _ = (ρ_ D.counit).inv ≫ rightZigzag D.nu D.mu ≫ (λ_ D.counit).hom := by
        rw [hμ]; simp only [rightZigzag]; bicategory
    _ = 𝟙 D.counit := by rw [hz]; simp

/-- A loop which is trivial on the cup is trivial at the first neck. -/
theorem surfaceHom_neckAt_first {x : Aut (𝟙 D.obj)} (hx : D.unit ◁ x.hom = 𝟙 _) (g : ℕ) :
    surfaceHom D g (neckAt D g 0 x) = 1 := by
  have h : neckAt D g 0 = (carryHom (λ_ (tower D g))).comp
      (afterHom (𝟙 D.obj) (tower D g)) := by cases g <;> rfl
  rw [h]
  refine Iso.ext ?_
  show D.unit ◁ (((λ_ (tower D g)).inv ≫ x.hom ▷ tower D g ≫ (λ_ (tower D g)).hom) ▷
    D.counit) = 𝟙 _
  generalize x.hom = t at hx ⊢
  calc _ = 𝟙 _ ⊗≫ (D.unit ◁ t) ▷ (tower D g ≫ D.counit) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [hx]; bicategory

/-- A loop which is trivial on the cap is trivial at the last neck. -/
theorem afterHom_neckAt_last {x : Aut (𝟙 D.obj)} (hx : inLoop x.hom D.counit = 𝟙 _) :
    ∀ g : ℕ, afterHom (tower D g) D.counit (neckAt D g g x) = 1
  | 0 => by
    refine Iso.ext ?_
    show ((λ_ (𝟙 D.obj)).inv ≫ x.hom ▷ 𝟙 D.obj ≫ (λ_ (𝟙 D.obj)).hom) ▷ D.counit = 𝟙 _
    generalize x.hom = t at hx ⊢
    calc _ = 𝟙 _ ⊗≫ inLoop t D.counit ⊗≫ 𝟙 _ := by simp only [inLoop]; bicategory
      _ = _ := by rw [hx]; bicategory
  | g + 1 => by
    have ih : (neckAt D g g x).hom ▷ D.counit = 𝟙 _ :=
      congrArg Iso.hom (afterHom_neckAt_last hx g)
    refine Iso.ext ?_
    show (torus D ◁ (neckAt D g g x).hom) ▷ D.counit = 𝟙 _
    rw [whisker_assoc, ih]
    simp

/-- **On the first torus the tubes are one.** -/
theorem surfaceHom_leftTube_first (hL : D.RibbonLaw) (hB : D.BiadjointLaw) (g : ℕ) :
    surfaceHom D g (torusAt D g 1 (leftTube D)) = surfaceHom D g (torusAt D g 1 (rightTube D)) :=
  surfaceHom_torusAt_first D (beforeHom_unit_leftTube D hL hB) g

/-- **On the last torus the tubes are one.** -/
theorem surfaceHom_leftTube_last (hL : D.RibbonLaw) (g : ℕ) :
    surfaceHom D g (torusAt D g g (leftTube D)) = surfaceHom D g (torusAt D g g (rightTube D)) :=
  congrArg (beforeHom D.unit (tower D g ≫ D.counit))
    (afterHom_torusAt_last D (afterHom_counit_leftTube D hL) g)

/-- **The first neck bounds a disc.** -/
theorem surfaceHom_twist_first (hu : D.unit ◁ D.twist.hom = 𝟙 _) (g : ℕ) :
    surfaceHom D g (neckAt D g 0 D.twist) = 1 :=
  surfaceHom_neckAt_first D hu g

/-- **The last neck bounds a disc.** -/
theorem surfaceHom_twist_last (hu : D.unit ◁ D.twist.hom = 𝟙 _) (hB : D.BiadjointLaw) (g : ℕ) :
    surfaceHom D g (neckAt D g g D.twist) = 1 :=
  (congrArg (beforeHom D.unit (tower D g ≫ D.counit))
    (afterHom_neckAt_last D (inLoop_twist_counit D hu hB) g)).trans (map_one _)

end BordismPresentation.MappingClass
