/-
The two-sided action along a monoidal functor and its balanced functors of two variables.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.InductionBalancing
import Canon.Lemmas.TensorCat.Dual.BalancedDataConj
import Canon.Lemmas.TensorCat.Dual.TwoSidedAction
import Canon.Other.Proofs.Lemmas.Category.Monoidal.OppositeMap

/-!
# The chain of induction along a monoidal functor

For a monoidal functor `F : D ⥤ C`, pairs `(d, c)` act on `C` by `z ↦ (F d ⊗ z) ⊗ c`, and
`(y, (d, c)) ↦ (F d ⊗ F y) ⊗ c` is balanced over the two-sided action of `Dᴹᵒᵖ × D` on `D`.
Every functor with such a balancing is this one followed by `z ↦ Γ (𝟙, (𝟙, z))`
(`BraidedDualizability.TensBridge.inductionDataIso`).
-/

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.TensBridge

universe v u v₁ u₁

attribute [local instance] twoSidedRightAction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u} [Category.{v} D]
  [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal]

/-- The pairs `(a, b)` read in `Dᴹᵒᵖ × C` through `F`. -/
abbrev inductionGenerators : Dᴹᵒᵖ × D ⥤ Dᴹᵒᵖ × C :=
  (𝟭 Dᴹᵒᵖ).prod F

/-- The pairs `(d, c)` read in `Cᴹᵒᵖ × C` through `F`. -/
abbrev inductionPairs : Dᴹᵒᵖ × C ⥤ Cᴹᵒᵖ × C :=
  (Canon.mopMap F).prod (𝟭 C)

/-- The right action `z ◁ (d, c) = (F d ⊗ z) ⊗ c` of `Dᴹᵒᵖ × C` on `C`. -/
@[instance_reducible]
def inductionRightAction : MonoidalRightAction (Dᴹᵒᵖ × C) C :=
  Canon.restrictRightAction (inductionPairs F) C

/-- `F` carries the two-sided action on `D` to the action of the pairs on `C`. -/
def inductionLinearOver :
    letI := inductionRightAction F
    RightLinearOver (inductionGenerators F) F :=
  letI := inductionRightAction F
  { iso := fun y x => (Functor.Monoidal.μIso F (x.1.unmop ⊗ y) x.2).symm ≪≫
      whiskerRightIso (Functor.Monoidal.μIso F x.1.unmop y).symm (F.obj x.2)
    naturality_left := fun {y y'} g x => by
      change F.map ((x.1.unmop ◁ g) ▷ x.2) ≫ δ F _ _ ≫ δ F _ _ ▷ F.obj x.2 =
        (δ F _ _ ≫ δ F _ _ ▷ F.obj x.2) ≫ (F.obj x.1.unmop ◁ F.map g) ▷ F.obj x.2
      rw [← δ_natural_left_assoc, Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight,
        δ_natural_right]
    naturality_right := fun y {x x'} f => by
      change F.map ((f.1.unmop ▷ y) ⊗ₘ f.2) ≫ δ F _ _ ≫ δ F _ _ ▷ F.obj x'.2 =
        (δ F _ _ ≫ δ F _ _ ▷ F.obj x.2) ≫ ((F.map f.1.unmop ▷ F.obj y) ⊗ₘ F.map f.2)
      rw [← δ_natural_assoc, Category.assoc, tensorHom_def', tensorHom_def',
        Category.assoc, ← comp_whiskerRight, ← whisker_exchange_assoc, ← comp_whiskerRight,
        δ_natural_left]
    associativity := fun y x x' => by
      obtain ⟨⟨a⟩, b⟩ := x
      obtain ⟨⟨a'⟩, b'⟩ := x'
      change (δ F ((a' ⊗ a) ⊗ y) (b ⊗ b') ≫ δ F (a' ⊗ a) y ▷ F.obj (b ⊗ b')) ≫
          ((F.map (𝟙 (a' ⊗ a)) ▷ F.obj y) ⊗ₘ δ F b b') ≫
            ((δ F a' a ▷ F.obj y) ⊗ₘ 𝟙 (F.obj b ⊗ F.obj b')) ≫
              (α_ ((F.obj a' ⊗ F.obj a) ⊗ F.obj y) (F.obj b) (F.obj b')).inv ≫
                ((α_ (F.obj a') (F.obj a) (F.obj y)).hom ▷ F.obj b ≫
                  (α_ (F.obj a') (F.obj a ⊗ F.obj y) (F.obj b)).hom) ▷ F.obj b' =
        F.map ((α_ ((a' ⊗ a) ⊗ y) b b').inv ≫
            ((α_ a' a y).hom ▷ b ≫ (α_ a' (a ⊗ y) b).hom) ▷ b') ≫
          (δ F (a' ⊗ ((a ⊗ y) ⊗ b)) b' ≫ δ F a' ((a ⊗ y) ⊗ b) ▷ F.obj b') ≫
            (F.obj a' ◁ (δ F (a ⊗ y) b ≫ δ F a y ▷ F.obj b)) ▷ F.obj b'
      simp only [tensorHom_def', F.map_id, id_whiskerRight, Category.id_comp, Category.comp_id,
        whiskerLeft_id, F.map_comp, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
        associator_inv_naturality_left_assoc]
      have h₁ : δ F ((a' ⊗ a) ⊗ y) (b ⊗ b') ≫ F.obj ((a' ⊗ a) ⊗ y) ◁ δ F b b' ≫
          (α_ _ (F.obj b) (F.obj b')).inv =
            F.map (α_ ((a' ⊗ a) ⊗ y) b b').inv ≫ δ F _ b' ≫ δ F _ b ▷ F.obj b' := by
        rw [← cancel_mono (α_ (F.obj ((a' ⊗ a) ⊗ y)) (F.obj b) (F.obj b')).hom]
        simp
      rw [reassoc_of% h₁, ← δ_natural_left_assoc, ← δ_natural_left_assoc]
      congr 2
      simp only [← comp_whiskerRight]
      congr 1
      rw [← Functor.OplaxMonoidal.associativity_assoc, ← δ_natural_left_assoc,
        ← associator_naturality_middle]
      simp only [← comp_whiskerRight_assoc]
      rw [Functor.OplaxMonoidal.associativity]
    unitality := fun y => by
      change (δ F (𝟙_ D ⊗ y) (𝟙_ D) ≫ δ F (𝟙_ D) y ▷ F.obj (𝟙_ D)) ≫
          ((F.map (𝟙 (𝟙_ D)) ▷ F.obj y) ⊗ₘ η F) ≫
            ((η F ▷ F.obj y) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ (𝟙_ C ⊗ F.obj y)).hom ≫ (λ_ (F.obj y)).hom =
        F.map ((ρ_ (𝟙_ D ⊗ y)).hom ≫ (λ_ y).hom)
      simp only [tensorHom_def', F.map_id, id_whiskerRight, Category.comp_id, whiskerLeft_id,
        Category.id_comp, Category.assoc, F.map_comp]
      rw [rightUnitor_naturality_assoc, ← whisker_exchange_assoc, rightUnitor_naturality_assoc,
        Functor.OplaxMonoidal.right_unitality_hom_assoc,
        Functor.OplaxMonoidal.left_unitality_hom] }

/-- The left action of `Dᴹᵒᵖ × D` on the pairs, through `F`. -/
@[instance_reducible]
def inductionLeftAction : MonoidalLeftAction (Dᴹᵒᵖ × D) (Dᴹᵒᵖ × C) :=
  Canon.restrictLeftAction (inductionGenerators F) (Dᴹᵒᵖ × C)

/-- The functor `(y, (d, c)) ↦ (F d ⊗ F y) ⊗ c`, balanced over `Dᴹᵒᵖ × D`. -/
def inductionData :
    letI := inductionLeftAction F
    BalancedData (Dᴹᵒᵖ × D) D (Dᴹᵒᵖ × C) C :=
  letI := inductionRightAction F
  actionData (inductionGenerators F) (inductionLinearOver F)

/-- At the unit object, `c ↦ (𝟙, c)` followed by `inductionData` is the identity of `C`. -/
def inductionDataUnitIso :
    letI := inductionLeftAction F
    Prod.sectR (mop (𝟙_ D)) C ⋙ (inductionData F).functor.obj (𝟙_ D) ≅ 𝟭 C :=
  letI := inductionLeftAction F
  letI := inductionRightAction F
  NatIso.ofComponents
    (fun c => whiskerRightIso
        (((Functor.Monoidal.εIso F).symm ⊗ᵢ (Functor.Monoidal.εIso F).symm) ≪≫ λ_ _) c ≪≫ λ_ c)
    (fun {c c'} g => by
      change ((F.map (𝟙 (𝟙_ D)) ▷ F.obj (𝟙_ D)) ⊗ₘ g) ≫
          ((η F ⊗ₘ η F) ≫ (λ_ (𝟙_ C)).hom) ▷ c' ≫ (λ_ c').hom =
        (((η F ⊗ₘ η F) ≫ (λ_ (𝟙_ C)).hom) ▷ c ≫ (λ_ c).hom) ≫ g
      rw [F.map_id, id_whiskerRight, id_tensorHom, whisker_exchange_assoc,
        leftUnitor_naturality, Category.assoc])

namespace InductionChain

variable {L : Type u₁} [Category.{v₁} L]

/-- `Γ (d ⊗ y, (𝟙, c)) ≅ Γ (y, (d, c))`, moving `d` across. -/
def slideIso
    (Γ : letI := inductionLeftAction F; BalancedData (Dᴹᵒᵖ × D) D (Dᴹᵒᵖ × C) L)
    (y d : D) (c : C) :
    letI := inductionLeftAction F
    (Γ.functor.obj (d ⊗ y)).obj (mop (𝟙_ D), c) ≅ (Γ.functor.obj y).obj (mop d, c) :=
  letI := inductionLeftAction F
  Γ.conj (m := y) (x := (mop d, 𝟙_ D)) (ρ_ (d ⊗ y)).symm
    (Iso.prod (λ_ d).mop (whiskerRightIso (Functor.Monoidal.εIso F).symm c ≪≫ λ_ c))

/-- `Γ (y, (𝟙, c)) ≅ Γ (𝟙, (𝟙, F y ⊗ c))`, moving `y` across. -/
def gatherIso
    (Γ : letI := inductionLeftAction F; BalancedData (Dᴹᵒᵖ × D) D (Dᴹᵒᵖ × C) L)
    (y : D) (c : C) :
    letI := inductionLeftAction F
    (Γ.functor.obj y).obj (mop (𝟙_ D), c) ≅
      (Γ.functor.obj (𝟙_ D)).obj (mop (𝟙_ D), F.obj y ⊗ c) :=
  letI := inductionLeftAction F
  Γ.conj (m := 𝟙_ D) (x := (mop (𝟙_ D), y))
    ((λ_ y).symm ≪≫ whiskerRightIso (λ_ (𝟙_ D)).symm y)
    (Iso.prod (λ_ (𝟙_ D)).mop (Iso.refl (F.obj y ⊗ c)))

/-- `Γ (d ⊗ ((a ⊗ y) ⊗ b), (𝟙, c)) ≅ Γ ((d ⊗ a) ⊗ y, (𝟙, F b ⊗ c))`, moving `b` across. -/
def passIso
    (Γ : letI := inductionLeftAction F; BalancedData (Dᴹᵒᵖ × D) D (Dᴹᵒᵖ × C) L)
    (y d a b : D) (c : C) :
    letI := inductionLeftAction F
    (Γ.functor.obj (d ⊗ ((a ⊗ y) ⊗ b))).obj (mop (𝟙_ D), c) ≅
      (Γ.functor.obj ((d ⊗ a) ⊗ y)).obj (mop (𝟙_ D), F.obj b ⊗ c) :=
  letI := inductionLeftAction F
  Γ.conj (m := (d ⊗ a) ⊗ y) (x := (mop (𝟙_ D), b))
    ((α_ d (a ⊗ y) b).symm ≪≫ whiskerRightIso (α_ d a y).symm b ≪≫
      whiskerRightIso (λ_ ((d ⊗ a) ⊗ y)).symm b)
    (Iso.prod (λ_ (𝟙_ D)).mop (Iso.refl (F.obj b ⊗ c)))

/-- Moving `d` and then `(a, b)` is moving `b` and then `d ⊗ a`. -/
theorem slideIso_comp_balancing
    (Γ : letI := inductionLeftAction F; BalancedData (Dᴹᵒᵖ × D) D (Dᴹᵒᵖ × C) L)
    (y d a b : D) (c : C) :
    letI := inductionLeftAction F
    (slideIso F Γ ((a ⊗ y) ⊗ b) d c).hom ≫ (Γ.balancing y (mop a, b) (mop d, c)).hom =
      (passIso F Γ y d a b c).hom ≫ (slideIso F Γ y (d ⊗ a) (F.obj b ⊗ c)).hom := by
  let := inductionLeftAction F
  let p : d ⊗ ((a ⊗ y) ⊗ b) ≅ ((d ⊗ a) ⊗ y) ⊗ b :=
    (α_ d (a ⊗ y) b).symm ≪≫ whiskerRightIso (α_ d a y).symm b
  let q : ((mop (d ⊗ a), b) : Dᴹᵒᵖ × D) ⊙ₗ ((mop (𝟙_ D), c) : Dᴹᵒᵖ × C) ≅
      (mop (d ⊗ a), F.obj b ⊗ c) :=
    Iso.prod (λ_ (d ⊗ a)).mop (Iso.refl (F.obj b ⊗ c))
  have h₁ : (slideIso F Γ ((a ⊗ y) ⊗ b) d c).hom ≫
      (Γ.conj (Iso.refl (y ⊙ᵣ ((mop a, b) : Dᴹᵒᵖ × D)))
        (Iso.refl (((mop a, b) : Dᴹᵒᵖ × D) ⊙ₗ ((mop d, c) : Dᴹᵒᵖ × C)))).hom =
      (Γ.conj (m := y) (x := (mop (d ⊗ a), b)) p q).hom := by
    refine Γ.conj_comp (Iso.prod (Iso.refl (mop (d ⊗ a))) (ρ_ b).symm) _ _ _ _ _ _ ?_ ?_
    · change ((α_ d (a ⊗ y) b).inv ≫ (α_ d a y).inv ▷ b) ≫
          ((𝟙 (d ⊗ a) ▷ y) ⊗ₘ (ρ_ b).inv) ≫
            ((α_ ((d ⊗ a) ⊗ y) b (𝟙_ D)).inv ≫
              ((α_ d a y).hom ▷ b ≫ (α_ d (a ⊗ y) b).hom) ▷ 𝟙_ D) =
        (ρ_ (d ⊗ ((a ⊗ y) ⊗ b))).inv ≫ (d ◁ 𝟙 ((a ⊗ y) ⊗ b)) ▷ 𝟙_ D
      monoidal
    · refine Prod.ext ?_ ?_
      · apply Quiver.Hom.unmop_inj
        change (λ_ (d ⊗ a)).hom = 𝟙_ D ◁ 𝟙 (d ⊗ a) ≫
          (𝟙_ D ◁ 𝟙 (d ⊗ a) ≫ (α_ (𝟙_ D) d a).inv) ≫ (λ_ d).hom ▷ a ≫ 𝟙 _
        monoidal
      · change 𝟙 (F.obj b ⊗ c) = F.map (ρ_ b).inv ▷ c ≫
          (δ F b (𝟙_ D) ▷ c ≫ (α_ (F.obj b) (F.obj (𝟙_ D)) c).hom) ≫
            F.obj b ◁ (η F ▷ c ≫ (λ_ c).hom) ≫ 𝟙 _
        have h := congrArg (fun t => t ▷ c ≫ (ρ_ (F.obj b)).hom ▷ c)
          (Functor.OplaxMonoidal.right_unitality (F := F) b)
        simp only [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight] at h
        refine h.trans ?_
        monoidal
  have h₂ : (passIso F Γ y d a b c).hom ≫ (slideIso F Γ y (d ⊗ a) (F.obj b ⊗ c)).hom =
      (Γ.conj (m := y) (x := (mop (d ⊗ a), b)) p q).hom := by
    refine Γ.conj_comp (Iso.prod (λ_ (d ⊗ a)).symm.mop (λ_ b).symm) _ _ _ _ _ _ ?_ ?_
    · change ((α_ d (a ⊗ y) b).inv ≫ (α_ d a y).inv ▷ b) ≫
          (((λ_ (d ⊗ a)).inv ▷ y) ⊗ₘ (λ_ b).inv) ≫
            ((α_ ((𝟙_ D ⊗ (d ⊗ a)) ⊗ y) (𝟙_ D) b).inv ≫
              ((α_ (𝟙_ D) (d ⊗ a) y).hom ▷ 𝟙_ D ≫
                (α_ (𝟙_ D) ((d ⊗ a) ⊗ y) (𝟙_ D)).hom) ▷ b) =
        ((α_ d (a ⊗ y) b).inv ≫ (α_ d a y).inv ▷ b ≫ (λ_ ((d ⊗ a) ⊗ y)).inv ▷ b) ≫
          (𝟙_ D ◁ (ρ_ ((d ⊗ a) ⊗ y)).inv) ▷ b
      monoidal
    · refine Prod.ext ?_ ?_
      · apply Quiver.Hom.unmop_inj
        change (λ_ (d ⊗ a)).hom = 𝟙_ D ◁ (λ_ (d ⊗ a)).inv ≫
          (𝟙_ D ◁ 𝟙 _ ≫ (α_ (𝟙_ D) (𝟙_ D) (d ⊗ a)).inv) ≫
            (λ_ (𝟙_ D)).hom ▷ (d ⊗ a) ≫ (λ_ (d ⊗ a)).hom
        monoidal
      · change 𝟙 (F.obj b ⊗ c) = F.map (λ_ b).inv ▷ c ≫
          (δ F (𝟙_ D) b ▷ c ≫ (α_ (F.obj (𝟙_ D)) (F.obj b) c).hom) ≫
            F.obj (𝟙_ D) ◁ 𝟙 (F.obj b ⊗ c) ≫ η F ▷ (F.obj b ⊗ c) ≫ (λ_ (F.obj b ⊗ c)).hom
        have h := congrArg (fun t => t ▷ c ≫ (λ_ (F.obj b)).hom ▷ c)
          (Functor.OplaxMonoidal.left_unitality (F := F) b)
        simp only [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight] at h
        refine h.trans ?_
        monoidal
  rw [Γ.conj_refl] at h₁
  exact h₁.trans h₂.symm

/-- `F (d ⊗ ((a ⊗ y) ⊗ b)) ⊗ c ≅ F ((d ⊗ a) ⊗ y) ⊗ (F b ⊗ c)`. -/
def passComparison (y d a b : D) (c : C) :
    F.obj (d ⊗ ((a ⊗ y) ⊗ b)) ⊗ c ≅ F.obj ((d ⊗ a) ⊗ y) ⊗ (F.obj b ⊗ c) :=
  whiskerRightIso (F.mapIso ((α_ d (a ⊗ y) b).symm ≪≫ whiskerRightIso (α_ d a y).symm b) ≪≫
    (Functor.Monoidal.μIso F ((d ⊗ a) ⊗ y) b).symm) c ≪≫ α_ _ _ _

/-- Moving `b` and then `(d ⊗ a) ⊗ y` is moving the whole first variable. -/
theorem passIso_comp_gatherIso
    (Γ : letI := inductionLeftAction F; BalancedData (Dᴹᵒᵖ × D) D (Dᴹᵒᵖ × C) L)
    (y d a b : D) (c : C) :
    letI := inductionLeftAction F
    (passIso F Γ y d a b c).hom ≫ (gatherIso F Γ ((d ⊗ a) ⊗ y) (F.obj b ⊗ c)).hom =
      (gatherIso F Γ (d ⊗ ((a ⊗ y) ⊗ b)) c).hom ≫
        Γ.map₂ (𝟙 (𝟙_ D))
          (Prod.mkHom (𝟙 (mop (𝟙_ D))) (passComparison F y d a b c).hom) := by
  let := inductionLeftAction F
  let m := d ⊗ ((a ⊗ y) ⊗ b)
  let p : m ≅ (𝟙_ D ⊗ 𝟙_ D) ⊗ m := (λ_ m).symm ≪≫ whiskerRightIso (λ_ (𝟙_ D)).symm m
  let q : ((mop (𝟙_ D), m) : Dᴹᵒᵖ × D) ⊙ₗ ((mop (𝟙_ D), c) : Dᴹᵒᵖ × C) ≅
      (mop (𝟙_ D), F.obj ((d ⊗ a) ⊗ y) ⊗ (F.obj b ⊗ c)) :=
    Iso.prod (λ_ (𝟙_ D)).mop (passComparison F y d a b c)
  have h : (gatherIso F Γ m c).hom ≫
      Γ.map₂ (𝟙 (𝟙_ D)) (Prod.mkHom (𝟙 (mop (𝟙_ D))) (passComparison F y d a b c).hom) =
        (Γ.conj (m := 𝟙_ D) (x := (mop (𝟙_ D), m)) p q).hom :=
    Γ.conj_hom_comp_map₂ _ _ _ _ (Prod.ext (Category.comp_id _) (Category.id_comp _))
  refine Eq.trans ?_ h.symm
  refine Γ.conj_comp (Iso.prod (λ_ (𝟙_ D)).symm.mop
    ((α_ d (a ⊗ y) b).symm ≪≫ whiskerRightIso (α_ d a y).symm b)) _ _ _ _ _ _ ?_ ?_
  · change ((λ_ m).inv ≫ (λ_ (𝟙_ D)).inv ▷ m) ≫
        (((λ_ (𝟙_ D)).inv ▷ 𝟙_ D) ⊗ₘ ((α_ d (a ⊗ y) b).inv ≫ (α_ d a y).inv ▷ b)) ≫
          ((α_ ((𝟙_ D ⊗ 𝟙_ D) ⊗ 𝟙_ D) ((d ⊗ a) ⊗ y) b).inv ≫
            ((α_ (𝟙_ D) (𝟙_ D) (𝟙_ D)).hom ▷ ((d ⊗ a) ⊗ y) ≫
              (α_ (𝟙_ D) (𝟙_ D ⊗ 𝟙_ D) ((d ⊗ a) ⊗ y)).hom) ▷ b) =
      ((α_ d (a ⊗ y) b).inv ≫ (α_ d a y).inv ▷ b ≫ (λ_ ((d ⊗ a) ⊗ y)).inv ▷ b) ≫
        (𝟙_ D ◁ ((λ_ ((d ⊗ a) ⊗ y)).inv ≫ (λ_ (𝟙_ D)).inv ▷ ((d ⊗ a) ⊗ y))) ▷ b
    simp only [m]
    monoidal
  · refine Prod.ext ?_ ?_
    · apply Quiver.Hom.unmop_inj
      change (λ_ (𝟙_ D)).hom = 𝟙_ D ◁ (λ_ (𝟙_ D)).inv ≫
        (𝟙_ D ◁ 𝟙 _ ≫ (α_ (𝟙_ D) (𝟙_ D) (𝟙_ D)).inv) ≫
          (λ_ (𝟙_ D)).hom ▷ 𝟙_ D ≫ (λ_ (𝟙_ D)).hom
      monoidal
    · change (F.map ((α_ d (a ⊗ y) b).inv ≫ (α_ d a y).inv ▷ b) ≫
            δ F ((d ⊗ a) ⊗ y) b) ▷ c ≫ (α_ _ _ c).hom =
        F.map ((α_ d (a ⊗ y) b).inv ≫ (α_ d a y).inv ▷ b) ▷ c ≫
          (δ F ((d ⊗ a) ⊗ y) b ▷ c ≫ (α_ _ _ c).hom) ≫
            F.obj ((d ⊗ a) ⊗ y) ◁ 𝟙 (F.obj b ⊗ c) ≫ 𝟙 _
      simp

/-- `Γ (y, (d, c)) ≅ Γ (𝟙, (𝟙, (F d ⊗ F y) ⊗ c))`. -/
def chainIso
    (Γ : letI := inductionLeftAction F; BalancedData (Dᴹᵒᵖ × D) D (Dᴹᵒᵖ × C) L)
    (y d : D) (c : C) :
    letI := inductionLeftAction F
    (Γ.functor.obj y).obj (mop d, c) ≅
      (Γ.functor.obj (𝟙_ D)).obj (mop (𝟙_ D), (F.obj d ⊗ F.obj y) ⊗ c) :=
  letI := inductionLeftAction F
  (slideIso F Γ y d c).symm ≪≫ gatherIso F Γ (d ⊗ y) c ≪≫
    Γ.mapIso₂ (Iso.refl (𝟙_ D))
      (Iso.prod (Iso.refl (mop (𝟙_ D))) (whiskerRightIso (Functor.Monoidal.μIso F d y).symm c))

/-- The balancing of `inductionData` written out. -/
theorem comp_inductionData_balancing (y d a b : D) (c : C) :
    letI := inductionLeftAction F
    δ F d ((a ⊗ y) ⊗ b) ▷ c ≫ ((inductionData F).balancing y (mop a, b) (mop d, c)).hom =
      (passComparison F y d a b c).hom ≫ δ F (d ⊗ a) y ▷ (F.obj b ⊗ c) := by
  change δ F d ((a ⊗ y) ⊗ b) ▷ c ≫ (F.obj d ◁ (δ F (a ⊗ y) b ≫ δ F a y ▷ F.obj b)) ▷ c ≫
      ((((α_ (F.obj d) (F.obj a ⊗ F.obj y) (F.obj b)).inv ≫
          (α_ (F.obj d) (F.obj a) (F.obj y)).inv ▷ F.obj b) ▷ c ≫
            (α_ ((F.obj d ⊗ F.obj a) ⊗ F.obj y) (F.obj b) c).hom) ≫
        ((μ F d a ▷ F.obj y) ⊗ₘ 𝟙 (F.obj b ⊗ c))) =
    ((F.map ((α_ d (a ⊗ y) b).inv ≫ (α_ d a y).inv ▷ b) ≫ δ F ((d ⊗ a) ⊗ y) b) ▷ c ≫
      (α_ _ _ c).hom) ≫ δ F (d ⊗ a) y ▷ (F.obj b ⊗ c)
  rw [tensorHom_id, Category.assoc, Category.assoc, ← associator_naturality_left,
    ← associator_naturality_left]
  simp only [← comp_whiskerRight_assoc, Category.assoc]
  congr 2
  rw [whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc]
  have h₁ (u v w : D) : δ F u (v ⊗ w) ≫ F.obj u ◁ δ F v w ≫ (α_ _ _ _).inv =
      F.map (α_ u v w).inv ≫ δ F (u ⊗ v) w ≫ δ F u v ▷ F.obj w := by
    rw [← cancel_mono (α_ (F.obj u) (F.obj v) (F.obj w)).hom]
    simp
  rw [reassoc_of% (h₁ d (a ⊗ y) b)]
  simp only [← comp_whiskerRight]
  rw [reassoc_of% (h₁ d a y), ← comp_whiskerRight, Functor.Monoidal.δ_μ, id_whiskerRight,
    Category.comp_id, comp_whiskerRight, F.map_comp, Category.assoc, δ_natural_left_assoc]

/-- The chain isomorphisms carry the balancing of `Γ` to that of `inductionData`. -/
theorem balancing_comp_chainIso
    (Γ : letI := inductionLeftAction F; BalancedData (Dᴹᵒᵖ × D) D (Dᴹᵒᵖ × C) L)
    (y d a b : D) (c : C) :
    letI := inductionLeftAction F
    (Γ.balancing y (mop a, b) (mop d, c)).hom ≫
        (chainIso F Γ y (d ⊗ a) (F.obj b ⊗ c)).hom =
      (chainIso F Γ ((a ⊗ y) ⊗ b) d c).hom ≫
        Γ.map₂ (𝟙 (𝟙_ D)) (Prod.mkHom (𝟙 (mop (𝟙_ D)))
          ((inductionData F).balancing y (mop a, b) (mop d, c)).hom) := by
  let := inductionLeftAction F
  have h₁ := slideIso_comp_balancing F Γ y d a b c
  have h₂ := passIso_comp_gatherIso F Γ y d a b c
  simp only [chainIso, Iso.trans_hom, Iso.symm_hom, BalancedData.mapIso₂_hom, Iso.refl_hom,
    Category.assoc]
  have h₃ := reassoc_of% h₁
  refine (cancel_epi (slideIso F Γ ((a ⊗ y) ⊗ b) d c).hom).1 ((h₃ _).trans ?_)
  rw [Iso.hom_inv_id_assoc]
  refine Eq.trans ?_ (Iso.hom_inv_id_assoc _ _).symm
  rw [reassoc_of% h₂]
  congr 1
  rw [← BalancedData.map₂_comp, ← BalancedData.map₂_comp, Category.id_comp]
  congr 1
  exact Prod.ext rfl (comp_inductionData_balancing F y d a b c).symm

/-- The isomorphism `slideIso` is natural. -/
theorem slideIso_naturality
    (Γ : letI := inductionLeftAction F; BalancedData (Dᴹᵒᵖ × D) D (Dᴹᵒᵖ × C) L)
    {y y' d d' : D} {c c' : C} (f : y ⟶ y') (g : d ⟶ d') (h : c ⟶ c') :
    letI := inductionLeftAction F
    (slideIso F Γ y d c).hom ≫ Γ.map₂ f (Prod.mkHom g.mop h) =
      Γ.map₂ (g ⊗ₘ f) (Prod.mkHom (𝟙 (mop (𝟙_ D))) h) ≫ (slideIso F Γ y' d' c').hom := by
  let := inductionLeftAction F
  refine Γ.conj_naturality _ _ _ _ f (Prod.mkHom g.mop (𝟙 (𝟙_ D))) _ _ _ ?_ ?_
  · change (ρ_ (d ⊗ y)).inv ≫ (d ◁ f) ▷ 𝟙_ D ≫ ((g ▷ y') ⊗ₘ 𝟙 (𝟙_ D)) =
      (g ⊗ₘ f) ≫ (ρ_ (d' ⊗ y')).inv
    simp [tensorHom_def']
  · refine Prod.ext ?_ ?_
    · apply Quiver.Hom.unmop_inj
      change (λ_ d).hom ≫ g = (𝟙 (𝟙_ D) ⊗ₘ g) ≫ (λ_ d').hom
      simp
    · change (η F ▷ c ≫ (λ_ c).hom) ≫ h = (F.map (𝟙 (𝟙_ D)) ⊗ₘ h) ≫ η F ▷ c' ≫ (λ_ c').hom
      simp [whisker_exchange_assoc]

/-- The isomorphism `gatherIso` is natural. -/
theorem gatherIso_naturality
    (Γ : letI := inductionLeftAction F; BalancedData (Dᴹᵒᵖ × D) D (Dᴹᵒᵖ × C) L)
    {m m' : D} {c c' : C} (f : m ⟶ m') (h : c ⟶ c') :
    letI := inductionLeftAction F
    (gatherIso F Γ m c).hom ≫
        Γ.map₂ (𝟙 (𝟙_ D)) (Prod.mkHom (𝟙 (mop (𝟙_ D))) (F.map f ⊗ₘ h)) =
      Γ.map₂ f (Prod.mkHom (𝟙 (mop (𝟙_ D))) h) ≫ (gatherIso F Γ m' c').hom := by
  let := inductionLeftAction F
  refine Γ.conj_naturality _ _ _ _ _ (Prod.mkHom (𝟙 (mop (𝟙_ D))) f) _ _ _ ?_ ?_
  · change ((λ_ m).inv ≫ (λ_ (𝟙_ D)).inv ▷ m) ≫
        (𝟙_ D ◁ 𝟙 (𝟙_ D)) ▷ m ≫ ((𝟙 (𝟙_ D) ▷ 𝟙_ D) ⊗ₘ f) =
      f ≫ (λ_ m').inv ≫ (λ_ (𝟙_ D)).inv ▷ m'
    monoidal
  · refine Prod.ext ?_ ?_
    · apply Quiver.Hom.unmop_inj
      change (λ_ (𝟙_ D)).hom ≫ 𝟙 _ = (𝟙 (𝟙_ D) ⊗ₘ 𝟙 (𝟙_ D)) ≫ (λ_ (𝟙_ D)).hom
      simp
    · change 𝟙 _ ≫ (F.map f ⊗ₘ h) = (F.map f ⊗ₘ h) ≫ 𝟙 _
      simp

/-- The isomorphism `chainIso` is natural. -/
theorem chainIso_naturality
    (Γ : letI := inductionLeftAction F; BalancedData (Dᴹᵒᵖ × D) D (Dᴹᵒᵖ × C) L)
    {y y' d d' : D} {c c' : C} (f : y ⟶ y') (g : d ⟶ d') (h : c ⟶ c') :
    letI := inductionLeftAction F
    Γ.map₂ f (Prod.mkHom g.mop h) ≫ (chainIso F Γ y' d' c').hom =
      (chainIso F Γ y d c).hom ≫ Γ.map₂ (𝟙 (𝟙_ D))
        (Prod.mkHom (𝟙 (mop (𝟙_ D))) ((F.map g ⊗ₘ F.map f) ⊗ₘ h)) := by
  let := inductionLeftAction F
  have hs := slideIso_naturality F Γ f g h
  have hg := gatherIso_naturality F Γ (g ⊗ₘ f) h
  simp only [chainIso, Iso.trans_hom, Iso.symm_hom, BalancedData.mapIso₂_hom, Iso.refl_hom,
    Category.assoc]
  rw [← cancel_epi (slideIso F Γ y d c).hom, Iso.hom_inv_id_assoc, reassoc_of% hs,
    Iso.hom_inv_id_assoc, ← reassoc_of% hg]
  congr 1
  rw [← BalancedData.map₂_comp, ← BalancedData.map₂_comp]
  congr 1
  refine Prod.ext rfl ?_
  change (F.map (g ⊗ₘ f) ⊗ₘ h) ≫ δ F d' y' ▷ c' = δ F d y ▷ c ≫ ((F.map g ⊗ₘ F.map f) ⊗ₘ h)
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    δ_natural, Category.comp_id, Category.id_comp]

end InductionChain

/-- Every functor of two variables balanced over the two-sided action along `F` is
`inductionData F` followed by `z ↦ Γ (𝟙, (𝟙, z))`. -/
def inductionDataIso {L : Type u₁} [Category.{v₁} L]
    (Γ : letI := inductionLeftAction F; BalancedData (Dᴹᵒᵖ × D) D (Dᴹᵒᵖ × C) L) :
    letI := inductionLeftAction F
    Γ.Iso ((inductionData F).postcomp
      (Prod.sectR (mop (𝟙_ D)) C ⋙ Γ.functor.obj (𝟙_ D))) :=
  letI := inductionLeftAction F
  { iso := fun y n => InductionChain.chainIso F Γ y n.1.unmop n.2
    naturality_left := fun {y y'} f n => by
      have h := InductionChain.chainIso_naturality F Γ f (𝟙 n.1.unmop) (𝟙 n.2)
      rw [show Prod.mkHom (𝟙 n.1.unmop).mop (𝟙 n.2) = 𝟙 n from rfl, Γ.map₂_id_right,
        Γ.map₂_id_left] at h
      refine h.trans ?_
      congr 1
      change _ = (Γ.functor.obj (𝟙_ D)).map
        (Prod.mkHom (𝟙 (mop (𝟙_ D))) ((F.obj n.1.unmop ◁ F.map f) ▷ n.2))
      simp
    naturality_right := fun y {n n'} g => by
      have h := InductionChain.chainIso_naturality F Γ (𝟙 y) g.1.unmop g.2
      rw [show Prod.mkHom g.1.unmop.mop g.2 = g from rfl, Γ.map₂_id_left, Γ.map₂_id_left] at h
      refine h.trans ?_
      congr 1
      change _ = (Γ.functor.obj (𝟙_ D)).map
        (Prod.mkHom (𝟙 (mop (𝟙_ D))) ((F.map g.1.unmop ▷ F.obj y) ⊗ₘ g.2))
      simp
    comm := fun y x n => by
      have h := InductionChain.balancing_comp_chainIso F Γ y n.1.unmop x.1.unmop x.2 n.2
      rw [Γ.map₂_id_left] at h
      exact h }

end BraidedDualizability.TensBridge
