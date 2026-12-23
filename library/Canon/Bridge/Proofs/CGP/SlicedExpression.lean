import Canon.RibbonDiagram.Basic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationRibbon
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationTurn
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RenormalizedInvariant

/-!
# Expressions in elementary graphs as classes of sliced diagrams

A row of signed colours gives a line of ends, and an expression in elementary graphs gives a
morphism of the ribbon category of sliced diagrams whose coupons are coloured by morphisms: a
rebracketing gives an identity, a crossing of rows a crossing of bundles, a full twist a twist of
a bundle, a cup a minimum, a cap a maximum and a coupon a coupon.

## Main definitions and results

* `RibbonDiagramB.OtherBridge.line`: the line of ends of a row.
* `RibbonDiagramB.OtherBridge.lineIso`: the objects of a row and of its line are isomorphic.
* `RibbonDiagramB.OtherBridge.sliced`: the class of sliced diagrams of an expression.
* `RibbonDiagramB.OtherBridge.evaluation_map_sliced`: the two evaluations agree.
-/

universe v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace RibbonDiagramB.OtherBridge

open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory
open Canon.RenormalizedInvariant (couponColour)
open Functor.OplaxMonoidal (δ δ_natural δ_natural_assoc)

section Project

/-- The functor of a free monoidal category carries whiskering on the left to whiskering. -/
theorem project_map_whiskerLeft {D : Type*} [Category D] [MonoidalCategory D] {A : Type*}
    (f : A → D) (W : FreeMonoidalCategory A) {Y Z : FreeMonoidalCategory A} (a : Y ⟶ Z) :
    (FreeMonoidalCategory.project f).map (W ◁ a) =
      (FreeMonoidalCategory.project f).obj W ◁ (FreeMonoidalCategory.project f).map a := by
  induction a using Quotient.inductionOn
  rfl

/-- The functor of a free monoidal category carries whiskering on the right to whiskering. -/
theorem project_map_whiskerRight {D : Type*} [Category D] [MonoidalCategory D] {A : Type*}
    (f : A → D) {Y Z : FreeMonoidalCategory A} (a : Y ⟶ Z) (W : FreeMonoidalCategory A) :
    (FreeMonoidalCategory.project f).map (a ▷ W) =
      (FreeMonoidalCategory.project f).map a ▷ (FreeMonoidalCategory.project f).obj W := by
  induction a using Quotient.inductionOn
  rfl

open Functor.OplaxMonoidal

variable {D : Type*} [Category D] [MonoidalCategory D] {E : Type*} [Category E]
  [MonoidalCategory E] (F : D ⥤ E) [F.Monoidal] {A : Type*} (f : A → D) (g : A → E)
  (j : ∀ a, F.obj (f a) ≅ g a)

/-- A monoidal functor carries the product of a bracketed row to the product of its images. -/
def projectIso : ∀ X : FreeMonoidalCategory A,
    F.obj ((FreeMonoidalCategory.project f).obj X) ≅ (FreeMonoidalCategory.project g).obj X
  | .of a => j a
  | .unit => (Functor.Monoidal.εIso F).symm
  | .tensor X Y => (Functor.Monoidal.μIso F _ _).symm ≪≫ (projectIso X ⊗ᵢ projectIso Y)

/-- Comultiplications of a monoidal functor commute with associators. -/
theorem map_associator_comp_delta {a b c : D} {a' b' c' : E} (p : F.obj a ⟶ a')
    (q : F.obj b ⟶ b') (r : F.obj c ⟶ c') :
    F.map (α_ a b c).hom ≫ δ F a (b ⊗ c) ≫ (p ⊗ₘ δ F b c ≫ (q ⊗ₘ r)) =
      (δ F (a ⊗ b) c ≫ (δ F a b ≫ (p ⊗ₘ q) ⊗ₘ r)) ≫ (α_ a' b' c').hom := by
  rw [Category.assoc, ← Category.id_comp r, ← tensorHom_comp_tensorHom, Category.assoc,
    associator_naturality, Category.id_comp, ← Category.id_comp p, ← tensorHom_comp_tensorHom,
    tensorHom_id, id_tensorHom, Category.id_comp]
  simp [tensorHom_def]

omit [MonoidalCategory D] [MonoidalCategory E] [F.Monoidal] in
/-- A square with isomorphisms on two sides, read backwards. -/
theorem map_inv_comp_eq {x y : D} {x' y' : E} (a : x ≅ y) (b : x' ≅ y') (p : F.obj x ⟶ x')
    (q : F.obj y ⟶ y') (h : F.map a.hom ≫ q = p ≫ b.hom) : F.map a.inv ≫ p = q ≫ b.inv := by
  rw [Iso.eq_comp_inv, Category.assoc, ← h, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id,
    Category.id_comp]

/-- The unit comparison of a monoidal functor commutes with left unitors. -/
theorem map_leftUnitor_comp_delta {a : D} {a' : E} (p : F.obj a ⟶ a') :
    F.map (λ_ a).hom ≫ p = (δ F (𝟙_ D) a ≫ (η F ⊗ₘ p)) ≫ (λ_ a').hom := by
  rw [Functor.Monoidal.map_leftUnitor]
  simp [tensorHom_def]

/-- The unit comparison of a monoidal functor commutes with right unitors. -/
theorem map_rightUnitor_comp_delta {a : D} {a' : E} (p : F.obj a ⟶ a') :
    F.map (ρ_ a).hom ≫ p = (δ F a (𝟙_ D) ≫ (p ⊗ₘ η F)) ≫ (ρ_ a').hom := by
  rw [Functor.Monoidal.map_rightUnitor]
  simp [tensorHom_def']

/-- Comultiplications of a monoidal functor commute with whiskering on the left. -/
theorem map_whiskerLeft_comp_delta {c a b : D} {c' a' b' : E} (m : a ⟶ b) (m' : a' ⟶ b')
    (p : F.obj c ⟶ c') (q : F.obj a ⟶ a') (q' : F.obj b ⟶ b') (h : F.map m ≫ q' = q ≫ m') :
    F.map (c ◁ m) ≫ δ F c b ≫ (p ⊗ₘ q') = (δ F c a ≫ (p ⊗ₘ q)) ≫ c' ◁ m' := by
  rw [← δ_natural_right_assoc, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, h,
    ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]

/-- Comultiplications of a monoidal functor commute with whiskering on the right. -/
theorem map_whiskerRight_comp_delta {c a b : D} {c' a' b' : E} (m : a ⟶ b) (m' : a' ⟶ b')
    (p : F.obj c ⟶ c') (q : F.obj a ⟶ a') (q' : F.obj b ⟶ b') (h : F.map m ≫ q' = q ≫ m') :
    F.map (m ▷ c) ≫ δ F b c ≫ (q' ⊗ₘ p) = (δ F a c ≫ (q ⊗ₘ p)) ≫ m' ▷ c' := by
  rw [← δ_natural_left_assoc, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, h,
    ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]

/-- Comultiplications of a braided functor carry braidings to braidings. -/
theorem map_braiding_comp_delta [BraidedCategory D] [BraidedCategory E]
    (hβ : ∀ a b : D, Functor.LaxMonoidal.μ F a b ≫ F.map (β_ a b).hom =
      (β_ (F.obj a) (F.obj b)).hom ≫ Functor.LaxMonoidal.μ F b a)
    {a b : D} {a' b' : E} (p : F.obj a ⟶ a') (q : F.obj b ⟶ b') :
    F.map (β_ a b).hom ≫ δ F b a ≫ (q ⊗ₘ p) = (δ F a b ≫ (p ⊗ₘ q)) ≫ (β_ a' b').hom := by
  rw [← cancel_epi (Functor.LaxMonoidal.μ F a b), reassoc_of% (hβ a b)]
  simp [BraidedCategory.braiding_naturality]

/-- A monoidal functor carries rebracketings to rebracketings. -/
theorem map_project_comp_projectIso {X Y : FreeMonoidalCategory A} (s : X ⟶ Y) :
    F.map ((FreeMonoidalCategory.project f).map s) ≫ (projectIso F f g j Y).hom =
      (projectIso F f g j X).hom ≫ (FreeMonoidalCategory.project g).map s := by
  have hT : ∀ U W : FreeMonoidalCategory A, (projectIso F f g j (U.tensor W)).hom =
      δ F _ _ ≫ ((projectIso F f g j U).hom ⊗ₘ (projectIso F f g j W).hom) := fun _ _ => rfl
  have hU : (projectIso F f g j .unit).hom = η F := rfl
  induction s using FreeMonoidalCategory.Hom.inductionOn with
  | id X => simp
  | α_hom X Y Z =>
    show F.map (α_ _ _ _).hom ≫ (projectIso F f g j (X.tensor (Y.tensor Z))).hom =
      (projectIso F f g j ((X.tensor Y).tensor Z)).hom ≫ (α_ _ _ _).hom
    exact map_associator_comp_delta F _ _ _
  | α_inv X Y Z =>
    exact map_inv_comp_eq F (α_ _ _ _) (α_ _ _ _) _ _ (map_associator_comp_delta F _ _ _)
  | l_hom X => exact map_leftUnitor_comp_delta F _
  | l_inv X => exact map_inv_comp_eq F (λ_ _) (λ_ _) _ _ (map_leftUnitor_comp_delta F _)
  | ρ_hom X => exact map_rightUnitor_comp_delta F _
  | ρ_inv X => exact map_inv_comp_eq F (ρ_ _) (ρ_ _) _ _ (map_rightUnitor_comp_delta F _)
  | comp a b ha hb => simp [hb, reassoc_of% ha]
  | @whiskerLeft W Y Z a ha =>
    rw [project_map_whiskerLeft, project_map_whiskerLeft]
    exact map_whiskerLeft_comp_delta F _ _ _ _ _ ha
  | @whiskerRight Y Z a W ha =>
    rw [project_map_whiskerRight, project_map_whiskerRight]
    exact map_whiskerRight_comp_delta F _ _ _ _ _ ha

end Project

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A signed colour as a line with one end. -/
def point (a : C × Bool) : DiagramCategory C (CouponColour C) := ⟨[a]⟩

/-- The line of ends of a bracketed row of signed colours. -/
abbrev line (X : FreeMonoidalCategory (C × Bool)) : DiagramCategory C (CouponColour C) :=
  (FreeMonoidalCategory.project point).obj X

/-- An end stands for the object attached to its signed colour. -/
theorem endObject_eq : ∀ a : C × Bool, endObject (_root_.id : C → C) a = signedObj a
  | (_, true) => rfl
  | (_, false) => rfl

variable [BraidedCategory C] [RibbonCategory C]

/-- The evaluation functor on classes of sliced diagrams with morphisms as coupons. -/
abbrev evalFunctor : DiagramCategory C (CouponColour C) ⥤ C :=
  DiagramCategory.evaluation (respectsCouponMoves (_root_.id : C → C) couponColour)

/-- The object of the line of a row is isomorphic to the object of the row, by associators and
unitors. -/
abbrev lineIso (X : FreeMonoidalCategory (C × Bool)) : evalFunctor.obj (line X) ≅ obj X :=
  projectIso evalFunctor point signedObj
    (fun a => ρ_ (endObject (_root_.id : C → C) a) ≪≫ eqToIso (endObject_eq a)) X

/-- The class of sliced diagrams of an expression in elementary graphs. -/
def sliced : ∀ {X Y : FreeMonoidalCategory (C × Bool)}, RibbonDiagramB C X Y → (line X ⟶ line Y)
  | X, _, .id _ => 𝟙 (line X)
  | _, _, .comp f g => sliced f ≫ sliced g
  | _, _, .tensor f g => sliced f ⊗ₘ sliced g
  | _, _, .struct s => (FreeMonoidalCategory.project point).map s
  | _, _, .crossing X Y => (β_ (line X) (line Y)).hom
  | _, _, .crossingInv X Y => (β_ (line X) (line Y)).inv
  | X, _, .twist _ => (RibbonCategory.twist (line X)).hom
  | X, _, .twistInv _ => (RibbonCategory.twist (line X)).inv
  | _, _, .cup V => homMk (ofGenerator (.cup (V, true)))
  | _, _, .cap V => homMk (ofGenerator (.cap (V, false)))
  | X, Y, .coupon _ _ f =>
      homMk (X := line X) (Y := line Y)
        (ofGenerator (Generator.coupon (κ := C) (Coupon := CouponColour C)
          (s := (line X).ends) (t := (line Y).ends)
          (show CouponColour C (line X).ends (line Y).ends from
            (lineIso X).hom ≫ f ≫ (lineIso Y).inv)))

/-- The evaluation of a rebracketing is the rebracketing of the objects. -/
theorem evalFunctor_map_project {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    evalFunctor.map ((FreeMonoidalCategory.project point).map s) ≫ (lineIso Y).hom =
      (lineIso X).hom ≫ (FreeMonoidalCategory.project signedObj).map s :=
  map_project_comp_projectIso _ _ _ _ s

/-- The Reshetikhin–Turaev functor of an expression is the evaluation of its class of sliced
diagrams. -/
theorem evaluation_map_sliced (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : ∀ X : C, θ.hom.app X = (RibbonCategory.twist X).hom)
    {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y) :
    evalFunctor.map (sliced T) ≫ (lineIso Y).hom = (lineIso X).hom ≫ eval θ T := by
  have hR : IsRibbonFunctor (evalFunctor (C := C)) := isRibbonFunctor_evaluation _
  induction T with
  | id X =>
    rw [sliced, evalFunctor.map_id, eval]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | comp f g hf hg =>
    rw [sliced, eval, evalFunctor.map_comp, Category.assoc, hg, reassoc_of% hf]
  | @tensor A₁ A₂ B₁ B₂ f g hf hg =>
    show evalFunctor.map (sliced f ⊗ₘ sliced g) ≫ δ evalFunctor (line A₂) (line B₂) ≫
        ((lineIso A₂).hom ⊗ₘ (lineIso B₂).hom) =
      (δ evalFunctor (line A₁) (line B₁) ≫ ((lineIso A₁).hom ⊗ₘ (lineIso B₁).hom)) ≫
        (eval θ f ⊗ₘ eval θ g)
    rw [← δ_natural_assoc, Category.assoc, tensorHom_comp_tensorHom, hf, hg,
      tensorHom_comp_tensorHom]
  | @struct X Y s =>
    simp only [sliced, eval]
    exact evalFunctor_map_project s
  | crossing X Y =>
    exact map_braiding_comp_delta evalFunctor hR.map_braiding _ _
  | crossingInv X Y =>
    exact map_inv_comp_eq evalFunctor (β_ _ _) (β_ _ _) _ _
      (map_braiding_comp_delta evalFunctor hR.map_braiding _ _)
  | twist X =>
    show evalFunctor.map (RibbonCategory.twist (line X)).hom ≫ (lineIso X).hom =
      (lineIso X).hom ≫ θ.hom.app (obj X)
    rw [hθ, hR.map_twist, RibbonCategory.twist_naturality]
  | twistInv X =>
    show evalFunctor.map (RibbonCategory.twist (line X)).inv ≫ (lineIso X).hom =
      (lineIso X).hom ≫ θ.inv.app (obj X)
    have h₁ : θ.inv.app (obj X) = (RibbonCategory.twist (obj X)).inv := by
      rw [← Iso.app_inv]
      exact Iso.inv_eq_inv (θ.app (obj X)) (RibbonCategory.twist (obj X)) |>.mpr (hθ (obj X))
    rw [h₁]
    refine map_inv_comp_eq evalFunctor (RibbonCategory.twist _) (RibbonCategory.twist _) _ _ ?_
    rw [hR.map_twist, RibbonCategory.twist_naturality]
  | cup V =>
    refine (congrArg (· ≫ _) (eval_ofGenerator _ _ _)).trans ?_
    show (η_ V Vᘁ ≫ V ◁ (ρ_ Vᘁ).inv) ≫
        (tensorListAppendIso (endObject (_root_.id : C → C)) [(V, true)] [(V, false)]).hom ≫
          (((ρ_ V).hom ≫ 𝟙 V) ⊗ₘ ((ρ_ Vᘁ).hom ≫ 𝟙 Vᘁ)) =
      𝟙 (𝟙_ C) ≫ η_ V Vᘁ
    simp [tensorListAppendIso_cons, tensorListAppendIso_nil, endObject]
    monoidal
  | cap V =>
    refine (congrArg (· ≫ _) (eval_ofGenerator _ _ _)).trans ?_
    show (Vᘁ ◁ (ρ_ V).hom ≫ ε_ V Vᘁ) ≫ 𝟙 (𝟙_ C) =
      ((tensorListAppendIso (endObject (_root_.id : C → C)) [(V, false)] [(V, true)]).hom ≫
          (((ρ_ Vᘁ).hom ≫ 𝟙 Vᘁ) ⊗ₘ ((ρ_ V).hom ≫ 𝟙 V))) ≫ ε_ V Vᘁ
    simp [tensorListAppendIso_cons, tensorListAppendIso_nil, endObject]
    monoidal
  | coupon X Y f =>
    refine (congrArg (· ≫ _) (eval_ofGenerator _ _ _)).trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg ((lineIso X).hom ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (lineIso Y).inv_hom_id).trans
        (Category.comp_id f)))))

end RibbonDiagramB.OtherBridge
