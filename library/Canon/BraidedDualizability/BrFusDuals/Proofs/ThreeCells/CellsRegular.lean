/-
Bimodule transformations between endofunctors of a regular bimodule category are von Neumann
regular.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.CellsCentre
import Canon.TensorCat.BimoduleFunctor

/-!
# Transformations between endofunctors of the regular bimodule category

An endofunctor `F` of a monoidal category linear over both regular actions gives the object
`F (𝟙)` with a half-braiding, `F 𝟙 ⊗ c ≅ F c ≅ c ⊗ F 𝟙`. A bimodule transformation is determined
by its component at the unit, which commutes with the half-braidings. Over the ind-completion of
a multifusion category in characteristic zero these components, and so the transformations, are
von Neumann regular when `F (𝟙)` and `G (𝟙)` are compact.

* `BraidedDualizability.ThreeCells.halfBraidingAtUnit`: the half-braiding.
* `BraidedDualizability.ThreeCells.app_eq_of_isBimoduleTransformation`: a bimodule
  transformation in terms of its component at the unit.
* `BraidedDualizability.ThreeCells.exists_regular_transformation`: regularity.
-/

namespace BraidedDualizability.ThreeCells

open CategoryTheory MonoidalCategory TensorCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {E : Type u} [Category.{v} E] [MonoidalCategory E]
variable (F G : E ⥤ E) [F.LeftLinear E] [F.RightLinear E] [G.LeftLinear E] [G.RightLinear E]

/-- The left lineator on the regular bimodule category. -/
def leftLineator (c m : E) : c ⊗ F.obj m ≅ F.obj (c ⊗ m) :=
  Functor.LeftLinear.μₗIso F c m

/-- The right lineator on the regular bimodule category. -/
def rightLineator (m d : E) : F.obj m ⊗ d ≅ F.obj (m ⊗ d) :=
  Functor.RightLinear.μᵣIso F m d

/-- The identification `c ⊗ F 𝟙 ≅ F c` by the left lineator. -/
def leftAtUnit (c : E) : c ⊗ F.obj (𝟙_ E) ≅ F.obj c :=
  leftLineator F c (𝟙_ E) ≪≫ F.mapIso (ρ_ c)

/-- The identification `F 𝟙 ⊗ c ≅ F c` by the right lineator. -/
def rightAtUnit (c : E) : F.obj (𝟙_ E) ⊗ c ≅ F.obj c :=
  rightLineator F (𝟙_ E) c ≪≫ F.mapIso (λ_ c)

omit [F.RightLinear E] in
/-- `leftAtUnit` is natural. -/
@[reassoc]
theorem leftAtUnit_naturality {c c' : E} (f : c ⟶ c') :
    f ▷ F.obj (𝟙_ E) ≫ (leftAtUnit F c').hom = (leftAtUnit F c).hom ≫ F.map f := by
  have h : f ▷ F.obj (𝟙_ E) ≫ (leftLineator F c' (𝟙_ E)).hom =
      (leftLineator F c (𝟙_ E)).hom ≫ F.map (f ▷ 𝟙_ E) :=
    μₗ_naturality_left F f (𝟙_ E)
  simp only [leftAtUnit, Iso.trans_hom, Functor.mapIso_hom]
  rw [reassoc_of% h, ← F.map_comp, rightUnitor_naturality, Category.assoc, ← F.map_comp]

omit [F.LeftLinear E] in
/-- `rightAtUnit` is natural. -/
@[reassoc]
theorem rightAtUnit_naturality {c c' : E} (f : c ⟶ c') :
    F.obj (𝟙_ E) ◁ f ≫ (rightAtUnit F c').hom = (rightAtUnit F c).hom ≫ F.map f := by
  have h : F.obj (𝟙_ E) ◁ f ≫ (rightLineator F (𝟙_ E) c').hom =
      (rightLineator F (𝟙_ E) c).hom ≫ F.map (𝟙_ E ◁ f) :=
    μᵣ_naturality_right F (𝟙_ E) f
  simp only [rightAtUnit, Iso.trans_hom, Functor.mapIso_hom]
  rw [reassoc_of% h, ← F.map_comp, leftUnitor_naturality, Category.assoc, ← F.map_comp]

omit [F.RightLinear E] in
/-- `leftAtUnit` at a product is an iterate of `leftAtUnit`. -/
theorem leftAtUnit_tensor (c d : E) :
    (leftAtUnit F (c ⊗ d)).hom = (α_ c d (F.obj (𝟙_ E))).hom ≫
      c ◁ (leftAtUnit F d).hom ≫ (leftLineator F c d).hom := by
  have h : (leftLineator F (c ⊗ d) (𝟙_ E)).hom ≫ F.map (α_ c d (𝟙_ E)).hom =
      (α_ c d (F.obj (𝟙_ E))).hom ≫ c ◁ (leftLineator F d (𝟙_ E)).hom ≫
        (leftLineator F c (d ⊗ 𝟙_ E)).hom :=
    μₗ_associativity F c d (𝟙_ E)
  have h' : c ◁ F.map (ρ_ d).hom ≫ (leftLineator F c d).hom =
      (leftLineator F c (d ⊗ 𝟙_ E)).hom ≫ F.map (c ◁ (ρ_ d).hom) :=
    μₗ_naturality_right F c (ρ_ d).hom
  simp only [leftAtUnit, Iso.trans_hom, Functor.mapIso_hom]
  rw [rightUnitor_tensor_hom, F.map_comp, reassoc_of% h, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, h']

omit [F.LeftLinear E] in
/-- `rightAtUnit` at a product is an iterate of `rightAtUnit`. -/
theorem rightAtUnit_tensor (c d : E) :
    (rightAtUnit F (c ⊗ d)).hom = (α_ (F.obj (𝟙_ E)) c d).inv ≫
      (rightAtUnit F c).hom ▷ d ≫ (rightLineator F c d).hom := by
  have h : (rightLineator F (𝟙_ E) (c ⊗ d)).hom ≫ F.map (α_ (𝟙_ E) c d).inv =
      (α_ (F.obj (𝟙_ E)) c d).inv ≫ (rightLineator F (𝟙_ E) c).hom ▷ d ≫
        (rightLineator F (𝟙_ E ⊗ c) d).hom :=
    μᵣ_associativity F (𝟙_ E) c d
  have h' : F.map (λ_ c).hom ▷ d ≫ (rightLineator F c d).hom =
      (rightLineator F (𝟙_ E ⊗ c) d).hom ≫ F.map ((λ_ c).hom ▷ d) :=
    μᵣ_naturality_left F (λ_ c).hom d
  simp only [rightAtUnit, Iso.trans_hom, Functor.mapIso_hom]
  rw [leftUnitor_tensor_hom, F.map_comp, reassoc_of% h, comp_whiskerRight, Category.assoc, h']

variable (hF : ∀ c m d : E, F.map (α_ c m d).hom ≫ (leftLineator F c (m ⊗ d)).inv ≫
  c ◁ (rightLineator F m d).inv = (rightLineator F (c ⊗ m) d).inv ≫
    (leftLineator F c m).inv ▷ d ≫ (α_ c (F.obj m) d).hom)

include hF in
/-- The left and the right identifications at the unit commute with each other. -/
theorem leftAtUnit_rightAtUnit (c d : E) :
    (leftAtUnit F c).hom ▷ d ≫ (rightLineator F c d).hom =
      (α_ c (F.obj (𝟙_ E)) d).hom ≫ c ◁ (rightAtUnit F d).hom ≫
        (leftLineator F c d).hom := by
  have h₁ : F.map (ρ_ c).hom ▷ d ≫ (rightLineator F c d).hom =
      (rightLineator F (c ⊗ 𝟙_ E) d).hom ≫ F.map ((ρ_ c).hom ▷ d) :=
    μᵣ_naturality_left F (ρ_ c).hom d
  have h₂ : c ◁ F.map (λ_ d).hom ≫ (leftLineator F c d).hom =
      (leftLineator F c (𝟙_ E ⊗ d)).hom ≫ F.map (c ◁ (λ_ d).hom) :=
    μₗ_naturality_right F c (λ_ d).hom
  have hm : (leftLineator F c (𝟙_ E)).hom ▷ d ≫ (rightLineator F (c ⊗ 𝟙_ E) d).hom ≫
      F.map (α_ c (𝟙_ E) d).hom = (α_ c (F.obj (𝟙_ E)) d).hom ≫
        c ◁ (rightLineator F (𝟙_ E) d).hom ≫ (leftLineator F c (𝟙_ E ⊗ d)).hom := by
    rw [← cancel_mono ((leftLineator F c (𝟙_ E ⊗ d)).inv ≫
      c ◁ (rightLineator F (𝟙_ E) d).inv)]
    simp only [Category.assoc, hF, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]
    simp
  simp only [leftAtUnit, rightAtUnit, Iso.trans_hom, Functor.mapIso_hom, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h₁, h₂, ← MonoidalCategory.triangle, F.map_comp, reassoc_of% hm]

/-- The half-braiding `F 𝟙 ⊗ c ≅ F c ≅ c ⊗ F 𝟙` of a bimodule endofunctor. -/
def halfBraidingAtUnit : HalfBraiding (F.obj (𝟙_ E)) where
  β c := rightAtUnit F c ≪≫ (leftAtUnit F c).symm
  monoidal c d := by
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [Iso.comp_inv_eq, rightAtUnit_tensor, leftAtUnit_tensor]
    simp only [Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
    rw [← leftAtUnit_rightAtUnit F hF c d, inv_hom_whiskerRight_assoc]
  naturality f := by
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [rightAtUnit_naturality_assoc, Category.assoc]
    congr 1
    rw [Iso.eq_inv_comp, ← leftAtUnit_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

variable {F G}

/-- A bimodule transformation is its component at the unit, moved by the left lineators. -/
theorem app_eq_of_isBimoduleTransformation {t : F ⟶ G} (ht : IsBimoduleTransformation E E t)
    (c : E) :
    t.app c = (leftAtUnit F c).inv ≫ c ◁ t.app (𝟙_ E) ≫ (leftAtUnit G c).hom := by
  have h : (leftLineator F c (𝟙_ E)).inv ≫ c ◁ t.app (𝟙_ E) =
      t.app (c ⊗ 𝟙_ E) ≫ (leftLineator G c (𝟙_ E)).inv := ht.1 c _
  simp only [leftAtUnit, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    Category.assoc]
  rw [reassoc_of% h, Iso.inv_hom_id_assoc, t.naturality_assoc, ← G.map_comp,
    Iso.inv_hom_id, G.map_id, Category.comp_id]

/-- A bimodule transformation is its component at the unit, moved by the right lineators. -/
theorem app_eq_of_isBimoduleTransformation_right {t : F ⟶ G}
    (ht : IsBimoduleTransformation E E t) (c : E) :
    t.app c = (rightAtUnit F c).inv ≫ t.app (𝟙_ E) ▷ c ≫ (rightAtUnit G c).hom := by
  have h : (rightLineator F (𝟙_ E) c).inv ≫ t.app (𝟙_ E) ▷ c =
      t.app (𝟙_ E ⊗ c) ≫ (rightLineator G (𝟙_ E) c).inv := ht.2 _ c
  simp only [rightAtUnit, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    Category.assoc]
  rw [reassoc_of% h, Iso.inv_hom_id_assoc, t.naturality_assoc, ← G.map_comp,
    Iso.inv_hom_id, G.map_id, Category.comp_id]

section Regular

variable {k : Type w} [Field k] [CharZero k] {E : Type u} [Category.{v} E] [Abelian E]
  [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
  [Canon.IsIndMultifusionCategory k E]
  {F G : E ⥤ E} [F.LeftLinear E] [F.RightLinear E] [G.LeftLinear E] [G.RightLinear E]

include k in
/-- In characteristic zero a bimodule transformation between endofunctors of the regular
bimodule category with compact values at the unit is von Neumann regular. -/
theorem exists_regular_transformation
    (hF : ∀ c m d : E, F.map (α_ c m d).hom ≫ (leftLineator F c (m ⊗ d)).inv ≫
      c ◁ (rightLineator F m d).inv = (rightLineator F (c ⊗ m) d).inv ≫
        (leftLineator F c m).inv ▷ d ≫ (α_ c (F.obj m) d).hom)
    (hG : ∀ c m d : E, G.map (α_ c m d).hom ≫ (leftLineator G c (m ⊗ d)).inv ≫
      c ◁ (rightLineator G m d).inv = (rightLineator G (c ⊗ m) d).inv ≫
        (leftLineator G c m).inv ▷ d ≫ (α_ c (G.obj m) d).hom)
    (hF₁ : IsFinitelyPresentable.{v} (F.obj (𝟙_ E)))
    (hG₁ : IsFinitelyPresentable.{v} (G.obj (𝟙_ E)))
    {t : F ⟶ G} (ht : IsBimoduleTransformation E E t) :
    ∃ s : G ⟶ F, IsBimoduleTransformation E E s ∧ t ≫ s ≫ t = t := by
  let φ : DrinfeldCenter.mk _ (halfBraidingAtUnit F hF) ⟶
      DrinfeldCenter.mk _ (halfBraidingAtUnit G hG) :=
    DrinfeldCenter.homMk (t.app (𝟙_ E)) fun U => by
      have e := (app_eq_of_isBimoduleTransformation_right ht U).symm.trans
        (app_eq_of_isBimoduleTransformation ht U)
      rw [Iso.inv_comp_eq] at e
      change t.app (𝟙_ E) ▷ U ≫ (rightAtUnit G U).hom ≫ (leftAtUnit G U).inv =
        ((rightAtUnit F U).hom ≫ (leftAtUnit F U).inv) ≫ U ◁ t.app (𝟙_ E)
      rw [reassoc_of% e]
      simp
  obtain ⟨ψ, hψ⟩ := exists_comp_comp_eq_of_compact (k := k) hF₁ hG₁ φ
  let a : G.obj (𝟙_ E) ⟶ F.obj (𝟙_ E) := (DrinfeldCenter.forget E).map ψ
  have ha : ∀ U, a ▷ U ≫ (rightAtUnit F U).hom ≫ (leftAtUnit F U).inv =
      ((rightAtUnit G U).hom ≫ (leftAtUnit G U).inv) ≫ U ◁ a :=
    fun U => DrinfeldCenter.halfBraiding_comm ψ U
  have hta : t.app (𝟙_ E) ≫ a ≫ t.app (𝟙_ E) = t.app (𝟙_ E) :=
    congrArg (DrinfeldCenter.forget E).map hψ
  let s : G ⟶ F :=
    { app := fun c => (leftAtUnit G c).inv ≫ c ◁ a ≫ (leftAtUnit F c).hom
      naturality := fun c c' f => by
        rw [Category.assoc, Category.assoc, ← leftAtUnit_naturality, whisker_exchange_assoc,
          ← Category.assoc (G.map f)]
        conv_rhs => rw [← Category.assoc]
        congr 1
        rw [Iso.comp_inv_eq, Category.assoc, leftAtUnit_naturality, Iso.inv_hom_id_assoc] }
  have hs : ∀ c, s.app c = (rightAtUnit G c).inv ≫ a ▷ c ≫ (rightAtUnit F c).hom := by
    intro c
    rw [Iso.eq_inv_comp]
    have e := ha c
    rw [← cancel_mono (leftAtUnit F c).inv]
    simp only [s, Category.assoc] at e ⊢
    rw [e]
    simp
  refine ⟨s, ⟨fun c m => ?_, fun m d => ?_⟩, ?_⟩
  · change (leftLineator G c m).inv ≫ c ◁ s.app m = s.app (c ⊗ m) ≫ (leftLineator F c m).inv
    simp only [s, Category.assoc]
    rw [← cancel_epi (leftAtUnit G (c ⊗ m)).hom, Iso.hom_inv_id_assoc, leftAtUnit_tensor,
      leftAtUnit_tensor]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id, Category.comp_id, whiskerLeft_hom_inv_assoc]
    rw [associator_naturality_right_assoc]
  · change (rightLineator G m d).inv ≫ s.app m ▷ d = s.app (m ⊗ d) ≫ (rightLineator F m d).inv
    rw [hs, hs, ← cancel_epi (rightAtUnit G (m ⊗ d)).hom]
    simp only [Category.assoc]
    rw [Iso.hom_inv_id_assoc, rightAtUnit_tensor, rightAtUnit_tensor]
    simp only [Category.assoc, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      Category.comp_id, hom_inv_whiskerRight_assoc]
    rw [associator_inv_naturality_left_assoc]
  · ext c
    simp only [NatTrans.comp_app, app_eq_of_isBimoduleTransformation ht c, s, Category.assoc,
      Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Category.assoc, hta]

end Regular

end BraidedDualizability.ThreeCells
