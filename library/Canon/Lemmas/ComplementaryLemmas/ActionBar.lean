import Canon.Lemmas.CategoryTheory.Monoidal.TwoSidedBar
import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# The simplicial object of a group action

A group object `G` acting on an object `X` of a category with finite products gives the simplicial
object `⋯ G × G × X ⇛ G × X ⇉ X`, the two-sided bar construction `B(pt, G, X)`. In a category of
sheaves of sets it presents the quotient stack `X/G`.

* `ComplementaryLemmas.actionBar G X`: this simplicial object.
* `ComplementaryLemmas.IsEquivariantPair φ f`: a homomorphism `φ` of groups and a map `f` of the objects
  acted on which respects the actions; `ComplementaryLemmas.actionBarMap` is the map it induces.
* `ComplementaryLemmas.isPullback_actionBarMap`, `ComplementaryLemmas.isLimitActionBar`,
  `ComplementaryLemmas.isTerminalActionBar`: fibre products, products and the point may be formed before
  or after taking the simplicial object.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Limits

namespace ComplementaryLemmas

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A homomorphism `φ : G ⟶ G'` and a map `f : X ⟶ X'` of objects on which `G` and `G'` act that
respects the actions: `f (g • x) = φ g • f x`. -/
structure IsEquivariantPair {G G' X X' : C} [MonObj G] [MonObj G'] [ModObj G X] [ModObj G' X']
    (φ : G ⟶ G') (f : X ⟶ X') : Prop where
  /-- `φ` respects units and products. -/
  isMonHom : IsMonHom φ
  /-- `f` respects the actions. -/
  smul : γ[G, X] ≫ f = (φ ⊗ₘ f) ≫ γ[G', X']

variable {G G' G'' X X' X'' : C}

/-- The map `G^{⊗ q} ⊗ X ⟶ G'^{⊗ q} ⊗ X'` given by `φ` on each copy of `G` and by `f` on `X`. -/
def barTailMap (φ : G ⟶ G') (f : X ⟶ X') (q : ℕ) : barTail G X q ⟶ barTail G' X' q :=
  match q with
  | 0 => f
  | q + 1 => φ ⊗ₘ barTailMap φ f q

theorem barTailMap_id (q : ℕ) : barTailMap (𝟙 G) (𝟙 X) q = 𝟙 _ := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change 𝟙 G ⊗ₘ barTailMap (𝟙 G) (𝟙 X) q = _
    rw [ih, id_tensorHom_id]
    rfl

theorem barTailMap_comp (φ : G ⟶ G') (f : X ⟶ X') (ψ : G' ⟶ G'') (g : X' ⟶ X'') (q : ℕ) :
    barTailMap (φ ≫ ψ) (f ≫ g) q = barTailMap φ f q ≫ barTailMap ψ g q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change (φ ≫ ψ) ⊗ₘ barTailMap (φ ≫ ψ) (f ≫ g) q =
      (φ ⊗ₘ barTailMap φ f q) ≫ (ψ ⊗ₘ barTailMap ψ g q)
    rw [ih, tensorHom_comp_tensorHom]

variable [MonObj G] [MonObj G'] [MonObj G'']

/-- `barTailMap` respects the degeneracies. -/
theorem barTailDegeneracy_comp (φ : G ⟶ G') [IsMonHom φ] (f : X ⟶ X') (k : ℕ)
    (j : Fin (k + 1)) : barTailDegeneracy G X k j ≫ barTailMap φ f (k + 1) =
      barTailMap φ f k ≫ barTailDegeneracy G' X' k j := by
  have zero (k : ℕ) : ((λ_ (barTail G X k)).inv ≫ η ▷ barTail G X k) ≫ (φ ⊗ₘ barTailMap φ f k) =
      barTailMap φ f k ≫ (λ_ (barTail G' X' k)).inv ≫ η ▷ barTail G' X' k := by
    rw [leftUnitor_inv_naturality_assoc]
    simp only [Category.assoc, ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
      IsMonHom.one_hom, Category.id_comp, Category.comp_id]
  induction k with
  | zero =>
    cases j using Fin.cases with
    | zero => exact zero 0
    | succ j => exact j.elim0
  | succ k ih =>
    cases j using Fin.cases with
    | zero => exact zero (k + 1)
    | succ j =>
      rw [barTailDegeneracy_succ_succ, barTailDegeneracy_succ_succ]
      change G ◁ barTailDegeneracy G X k j ≫ (φ ⊗ₘ barTailMap φ f (k + 1)) =
        (φ ⊗ₘ barTailMap φ f k) ≫ G' ◁ barTailDegeneracy G' X' k j
      simp only [← id_tensorHom, tensorHom_comp_tensorHom, ih, Category.id_comp, Category.comp_id]

variable [ModObj G X] [ModObj G' X'] [ModObj G'' X'']

theorem IsEquivariantPair.id : IsEquivariantPair (𝟙 G) (𝟙 X) :=
  ⟨inferInstance, by simp⟩

theorem IsEquivariantPair.comp {φ : G ⟶ G'} {f : X ⟶ X'} {ψ : G' ⟶ G''} {g : X' ⟶ X''}
    (h : IsEquivariantPair φ f) (h' : IsEquivariantPair ψ g) :
    IsEquivariantPair (φ ≫ ψ) (f ≫ g) :=
  have := h.isMonHom
  have := h'.isMonHom
  ⟨inferInstance, by rw [reassoc_of% h.smul, h'.smul, tensorHom_comp_tensorHom_assoc]⟩

/-- `barTailMap` respects the faces. -/
theorem IsEquivariantPair.barTailFace_comp {φ : G ⟶ G'} {f : X ⟶ X'} (h : IsEquivariantPair φ f)
    (k : ℕ) (i : Fin (k + 1)) : barTailFace G X k i ≫ barTailMap φ f k =
      barTailMap φ f (k + 1) ≫ barTailFace G' X' k i := by
  induction k with
  | zero =>
    cases i using Fin.cases with
    | zero => exact h.smul
    | succ i => exact i.elim0
  | succ k ih =>
    have := h.isMonHom
    cases i using Fin.cases with
    | zero =>
      change ((α_ G G (barTail G X k)).inv ≫ μ ▷ barTail G X k) ≫ (φ ⊗ₘ barTailMap φ f k) =
        (φ ⊗ₘ φ ⊗ₘ barTailMap φ f k) ≫ (α_ G' G' (barTail G' X' k)).inv ≫ μ ▷ barTail G' X' k
      rw [Category.assoc, associator_inv_naturality_assoc]
      simp only [← tensorHom_id, tensorHom_comp_tensorHom, IsMonHom.mul_hom, Category.id_comp,
        Category.comp_id]
    | succ i =>
      rw [barTailFace_succ_succ, barTailFace_succ_succ]
      change G ◁ barTailFace G X k i ≫ (φ ⊗ₘ barTailMap φ f k) =
        (φ ⊗ₘ barTailMap φ f (k + 1)) ≫ G' ◁ barTailFace G' X' k i
      simp only [← id_tensorHom, tensorHom_comp_tensorHom, ih, Category.id_comp, Category.comp_id]

end Monoidal

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The point with the only right action of `G` on it. -/
abbrev pointRightModObj (G : C) [MonObj G] : RightModObj G (𝟙_ C) where
  smul := toUnit _
  smul_one := toUnit_unique _ _
  smul_mul := toUnit_unique _ _

attribute [local instance] pointRightModObj

/-- The simplicial object `⋯ G × G × X ⇛ G × X ⇉ X` of a group object `G` acting on `X`, the
two-sided bar construction `B(pt, G, X)`: its vertices are the points of `X`, an edge `(g, x)` joins
`g • x` and `x`, and the higher simplices are the chains of such edges. -/
noncomputable def actionBar (G X : C) [GrpObj G] [ModObj G X] : SimplicialObject C :=
  twoSidedBar (𝟙_ C) G X

/-- The edge `(g, x)` ends at `x`. -/
theorem actionBar_δ_zero (G X : C) [GrpObj G] [ModObj G X] :
    (actionBar G X).δ (n := 0) 0 = 𝟙_ C ◁ snd G X := by
  change (twoSidedBar (𝟙_ C) G X).δ (n := 0) 0 = _
  rw [twoSidedBar_δ]
  change (α_ (𝟙_ C) G X).inv ≫ toUnit _ ▷ X = _
  ext
  simp [leftUnitor_hom]

/-- The edge `(g, x)` starts at `g • x`. -/
theorem actionBar_δ_one (G X : C) [GrpObj G] [ModObj G X] :
    (actionBar G X).δ (n := 0) 1 = 𝟙_ C ◁ γ[G, X] := by
  change (twoSidedBar (𝟙_ C) G X).δ (n := 0) 1 = _
  rw [twoSidedBar_δ]
  rfl

section Map

variable {G G' G'' X X' X'' : C} [GrpObj G] [GrpObj G'] [GrpObj G''] [ModObj G X] [ModObj G' X']
  [ModObj G'' X'']

/-- The map of simplicial objects induced by a homomorphism of groups and a map of the objects acted
on that respects the actions. -/
noncomputable def actionBarMap {φ : G ⟶ G'} {f : X ⟶ X'} (h : IsEquivariantPair φ f) :
    actionBar G X ⟶ actionBar G' X' where
  app k := 𝟙_ C ◁ barTailMap φ f k.unop.len
  naturality k l θ := by
    have := h.isMonHom
    refine SimplicialObject.map_comp_eq_of_δ_σ (S := actionBar G X) (T := actionBar G' X')
      (fun q => 𝟙_ C ◁ barTailMap φ f q) (fun q i => ?_) (fun q j => ?_) θ.unop
    · change (twoSidedBar (𝟙_ C) G X).δ i ≫ _ = _ ≫ (twoSidedBar (𝟙_ C) G' X').δ i
      rw [twoSidedBar_δ, twoSidedBar_δ]
      cases i using Fin.cases with
      | zero =>
        change ((α_ (𝟙_ C) G (barTail G X q)).inv ≫ toUnit _ ▷ _) ≫ 𝟙_ C ◁ barTailMap φ f q =
          𝟙_ C ◁ (φ ⊗ₘ barTailMap φ f q) ≫ (α_ (𝟙_ C) G' (barTail G' X' q)).inv ≫ toUnit _ ▷ _
        ext
        simp [leftUnitor_hom]
      | succ i =>
        change 𝟙_ C ◁ barTailFace G X q i ≫ 𝟙_ C ◁ barTailMap φ f q =
          𝟙_ C ◁ barTailMap φ f (q + 1) ≫ 𝟙_ C ◁ barTailFace G' X' q i
        rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
          h.barTailFace_comp]
    · change (twoSidedBar (𝟙_ C) G X).σ j ≫ _ = _ ≫ (twoSidedBar (𝟙_ C) G' X').σ j
      rw [twoSidedBar_σ, twoSidedBar_σ]
      change 𝟙_ C ◁ barTailDegeneracy G X q j ≫ 𝟙_ C ◁ barTailMap φ f (q + 1) =
        𝟙_ C ◁ barTailMap φ f q ≫ 𝟙_ C ◁ barTailDegeneracy G' X' q j
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
        barTailDegeneracy_comp]

theorem actionBarMap_id : actionBarMap (IsEquivariantPair.id (G := G) (X := X)) = 𝟙 _ := by
  ext k : 2
  change 𝟙_ C ◁ barTailMap (𝟙 G) (𝟙 X) k.unop.len = 𝟙 (𝟙_ C ⊗ barTail G X k.unop.len)
  rw [barTailMap_id, MonoidalCategory.whiskerLeft_id]

theorem actionBarMap_comp {φ : G ⟶ G'} {f : X ⟶ X'} {ψ : G' ⟶ G''} {g : X' ⟶ X''}
    (h : IsEquivariantPair φ f) (h' : IsEquivariantPair ψ g) :
    actionBarMap h ≫ actionBarMap h' = actionBarMap (h.comp h') := by
  ext k : 2
  change 𝟙_ C ◁ barTailMap φ f k.unop.len ≫ 𝟙_ C ◁ barTailMap ψ g k.unop.len =
    𝟙_ C ◁ barTailMap (φ ≫ ψ) (f ≫ g) k.unop.len
  rw [barTailMap_comp, MonoidalCategory.whiskerLeft_comp]

theorem actionBarMap_congr {φ φ' : G ⟶ G'} {f f' : X ⟶ X'} (h : IsEquivariantPair φ f)
    (h' : IsEquivariantPair φ' f') (e : φ = φ') (e' : f = f') :
    actionBarMap h = actionBarMap h' := by
  subst e e'
  rfl

theorem isIso_actionBarMap {φ : G ⟶ G'} {f : X ⟶ X'} (h : IsEquivariantPair φ f) [IsIso φ]
    [IsIso f] : IsIso (actionBarMap h) := by
  have key (q : ℕ) : IsIso (barTailMap φ f q) := by
    induction q with
    | zero => exact inferInstanceAs (IsIso f)
    | succ q ih => exact inferInstanceAs (IsIso (φ ⊗ₘ barTailMap φ f q))
  have (k : SimplexCategoryᵒᵖ) : IsIso ((actionBarMap h).app k) :=
    inferInstanceAs (IsIso (𝟙_ C ◁ barTailMap φ f k.unop.len))
  exact NatIso.isIso_of_isIso_app _

end Map

/-- The product of two pullback squares is a pullback square. -/
theorem isPullback_tensorHom {P A B S P' A' B' S' : C} {a : P ⟶ A} {b : P ⟶ B}
    {f : A ⟶ S} {g : B ⟶ S} {a' : P' ⟶ A'} {b' : P' ⟶ B'} {f' : A' ⟶ S'} {g' : B' ⟶ S'}
    (h : IsPullback a b f g) (h' : IsPullback a' b' f' g') :
    IsPullback (a ⊗ₘ a') (b ⊗ₘ b') (f ⊗ₘ f') (g ⊗ₘ g') := by
  have w : (a ⊗ₘ a') ≫ (f ⊗ₘ f') = (b ⊗ₘ b') ≫ (g ⊗ₘ g') := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h.w, h'.w]
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ lift
    (h.lift (s.fst ≫ fst _ _) (s.snd ≫ fst _ _) (by simpa using s.condition =≫ fst _ _))
    (h'.lift (s.fst ≫ snd _ _) (s.snd ≫ snd _ _) (by simpa using s.condition =≫ snd _ _)))
    (fun s ↦ by ext : 1 <;> simp) (fun s ↦ by ext : 1 <;> simp) fun s m h₁ h₂ ↦ ?_⟩⟩
  ext : 1
  · refine h.hom_ext ?_ ?_ <;> simp [← h₁, ← h₂]
  · refine h'.hom_ext ?_ ?_ <;> simp [← h₁, ← h₂]

/-- The product of two terminal objects is terminal. -/
def isTerminalTensor {A B : C} (hA : IsTerminal A) (hB : IsTerminal B) : IsTerminal (A ⊗ B) :=
  IsTerminal.ofUniqueHom (fun W => lift (hA.from W) (hB.from W)) fun _ _ =>
    CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext _ _) (hB.hom_ext _ _)

variable {G₀ G₁ G₂ G₃ X₀ X₁ X₂ X₃ : C}

/-- If `G` and `X` are points, so is `G^{⊗ q} ⊗ X`. -/
def isTerminalBarTail (hG : IsTerminal G₀) (hX : IsTerminal X₀) (q : ℕ) :
    IsTerminal (barTail G₀ X₀ q) :=
  match q with
  | 0 => hX
  | q + 1 => isTerminalTensor hG (isTerminalBarTail hG hX q)

variable [GrpObj G₀] [GrpObj G₁] [GrpObj G₂] [GrpObj G₃]
  [ModObj G₀ X₀] [ModObj G₁ X₁] [ModObj G₂ X₂] [ModObj G₃ X₃]

/-- The simplicial object of a fibre product of actions is the fibre product of the simplicial
objects. -/
theorem isPullback_actionBarMap {φ₁ : G₀ ⟶ G₁} {φ₂ : G₀ ⟶ G₂} {ψ₁ : G₁ ⟶ G₃} {ψ₂ : G₂ ⟶ G₃}
    {f₁ : X₀ ⟶ X₁} {f₂ : X₀ ⟶ X₂} {g₁ : X₁ ⟶ X₃} {g₂ : X₂ ⟶ X₃}
    (h₁ : IsEquivariantPair φ₁ f₁) (h₂ : IsEquivariantPair φ₂ f₂) (k₁ : IsEquivariantPair ψ₁ g₁)
    (k₂ : IsEquivariantPair ψ₂ g₂) (hG : IsPullback φ₁ φ₂ ψ₁ ψ₂) (hX : IsPullback f₁ f₂ g₁ g₂) :
    IsPullback (actionBarMap h₁) (actionBarMap h₂) (actionBarMap k₁) (actionBarMap k₂) := by
  refine IsPullback.of_forall_isPullback_app fun k => ?_
  have key (q : ℕ) : IsPullback (barTailMap φ₁ f₁ q) (barTailMap φ₂ f₂ q) (barTailMap ψ₁ g₁ q)
      (barTailMap ψ₂ g₂ q) := by
    induction q with
    | zero => exact hX
    | succ q ih => exact isPullback_tensorHom hG ih
  have := isPullback_tensorHom (IsPullback.of_vert_isIso (fst := 𝟙 (𝟙_ C)) (snd := 𝟙 _)
    (f := 𝟙 _) (g := 𝟙 _) ⟨rfl⟩) (key k.unop.len)
  simp only [id_tensorHom] at this
  exact this

/-- The simplicial object of the action of a trivial group on a point is a point. -/
noncomputable def isTerminalActionBar (hG : IsTerminal G₀) (hX : IsTerminal X₀) :
    IsTerminal (actionBar G₀ X₀) :=
  evaluationJointlyReflectsLimits _ fun k =>
    isLimitChangeEmptyCone _ (isTerminalTensor isTerminalTensorUnit
      (isTerminalBarTail hG hX k.unop.len)) _ (Iso.refl _)

/-- The simplicial object of a product of actions is the product of the simplicial objects. -/
noncomputable def isLimitActionBar {φ₁ : G₀ ⟶ G₁} {φ₂ : G₀ ⟶ G₂} {f₁ : X₀ ⟶ X₁} {f₂ : X₀ ⟶ X₂}
    (h₁ : IsEquivariantPair φ₁ f₁) (h₂ : IsEquivariantPair φ₂ f₂)
    (hG : IsLimit (BinaryFan.mk φ₁ φ₂)) (hX : IsLimit (BinaryFan.mk f₁ f₂)) :
    IsLimit (BinaryFan.mk (actionBarMap h₁) (actionBarMap h₂)) :=
  letI : ModObj (𝟙_ C) (𝟙_ C) := ModObj.regular (𝟙_ C)
  have h (G X : C) [GrpObj G] [ModObj G X] : IsEquivariantPair (toUnit G) (toUnit X) :=
    ⟨inferInstance, toUnit_unique _ _⟩
  isProductOfIsTerminalIsPullback _ _ _ _
    (isTerminalActionBar isTerminalTensorUnit isTerminalTensorUnit)
    (isPullback_actionBarMap h₁ h₂ (h G₁ X₁) (h G₂ X₂) (.of_is_product' hG isTerminalTensorUnit)
      (.of_is_product' hX isTerminalTensorUnit)).isLimit

end ComplementaryLemmas
