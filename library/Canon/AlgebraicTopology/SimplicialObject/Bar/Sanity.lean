import Canon.AlgebraicTopology.SimplicialObject.Bar
import Mathlib.CategoryTheory.Monoidal.Opposite.Mon

universe v u

open CategoryTheory MonoidalCategory MonObj Opposite

namespace CategoryTheory.BarSanity

section Comonad

variable {D : Type u} [Category.{v} D] (G : Comonad D) (X : D)

/-- The augmentation equalises the two faces `G² X ⇉ G X`: `ε ∘ d₀ = ε ∘ d₁`. -/
theorem barFace_comp_augmentation :
    G.barFace X 1 0 ≫ G.barFace X 0 0 = G.barFace X 1 1 ≫ G.barFace X 0 0 :=
  (G.ε.naturality (G.ε.app X)).symm

/-- `d₀ s₀ = 𝟙` on `G X`: the outer counit undoes the comultiplication. -/
theorem barDegeneracy_comp_barFace_zero :
    G.barDegeneracy X 0 0 ≫ G.barFace X 1 0 = 𝟙 _ :=
  G.left_counit X

/-- `d₁ s₀ = 𝟙` on `G X`: the inner counit `G ε` undoes the comultiplication. -/
theorem barDegeneracy_comp_barFace_one :
    G.barDegeneracy X 0 0 ≫ G.barFace X 1 1 = 𝟙 _ :=
  G.right_counit X

open Simplicial in
/-- The augmentation of a bar resolution is the counit `G X ⟶ X`, in the coordinates given by
`iso 0` and `isoRight`. -/
theorem barResolution_augmentation (B : G.BarResolution X) :
    B.toAugmented.hom.app (op ⦋0⦌) ≫ B.isoRight.hom = (B.iso 0).hom ≫ G.ε.app X :=
  (Iso.eq_comp_inv _).1 (B.hom_eq.trans (Category.assoc _ _ _).symm)

end Comonad

section GroupBar

variable (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G]
  (X : Action TopCat.{u} G)

/-- The action `g · x` of `g ∈ G` on a point of the `G`-space `X`. -/
def act (g : G) (x : X.V) : X.V := TopCat.Hom.hom (X.ρ g) x

/-- In bar coordinates, `d₀(g₀|g₁|x) = g₀g₁|x`: homogeneous `(g₀, g₀g₁; g₀g₁x)` goes to
`(g₀g₁; g₀g₁x)`. -/
theorem groupBar_δ_zero (g₀ g₁ : G) (x : X.V) :
    ((Action.groupBar G X).left.δ (0 : Fin 2)).hom (![g₀, g₀ * g₁], act G X (g₀ * g₁) x) =
      (![g₀ * g₁], act G X (g₀ * g₁) x) :=
  Prod.ext (funext fun i => by fin_cases i; rfl) rfl

/-- In bar coordinates, `d₁(g₀|g₁|x) = g₀|g₁x`: homogeneous `(g₀, g₀g₁; g₀g₁x)` goes to
`(g₀; g₀(g₁x))`. -/
theorem groupBar_δ_one (g₀ g₁ : G) (x : X.V) :
    ((Action.groupBar G X).left.δ (1 : Fin 2)).hom (![g₀, g₀ * g₁], act G X (g₀ * g₁) x) =
      (![g₀], act G X g₀ (act G X g₁ x)) := by
  refine Prod.ext (funext fun i => by fin_cases i; rfl) ?_
  change TopCat.Hom.hom (X.ρ (g₀ * g₁)) x = _
  rw [map_mul]
  rfl

/-- The augmentation `E₀ = G × X → X` sends `g₀|x` (homogeneous `(g₀; g₀x)`) to `g₀x`. -/
theorem groupBar_augmentation (g₀ : G) (x : X.V) :
    ((Action.groupBar G X).hom.app (op (SimplexCategory.mk 0))).hom (![g₀], act G X g₀ x) =
      act G X g₀ x :=
  rfl

end GroupBar

section TwoSided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (Y G X : C) [MonObj G] [ModObj G X]

omit [ModObj G X] in
/-- `d₀ s₀ = 𝟙` on `B₀ = Y ⊗ X`: the right action is unital. -/
theorem twoSided_s₀_d₀ [RightModObj G Y] :
    Y ◁ barTailDegeneracy G X 0 0 ≫ (α_ Y G X).inv ≫ RightModObj.smul ▷ X = 𝟙 _ := by
  simp only [barTailDegeneracy, barTail, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight, RightModObj.smul_one]
  simp only [triangle_assoc_comp_right, whiskerLeft_inv_hom]

/-- `d₁ s₀ = 𝟙` on `B₀ = Y ⊗ X`: the left action is unital. -/
theorem twoSided_s₀_d₁ :
    Y ◁ barTailDegeneracy G X 0 0 ≫ Y ◁ barTailFace G X 0 0 = 𝟙 _ := by
  rw [← MonoidalCategory.whiskerLeft_comp]
  simp only [barTail, Nat.reduceAdd, barTailDegeneracy, barTailFace, Category.assoc,
    ModObj.one_smul_self, Iso.inv_hom_id, whiskerLeft_id]

/-- `d₀ d₀ = d₀ d₁` on `G ⊗ G ⊗ X → X`: multiplying then acting equals acting twice. -/
theorem twoSided_tail_face_face :
    barTailFace G X 1 0 ≫ barTailFace G X 0 0 = barTailFace G X 1 1 ≫ barTailFace G X 0 0 := by
  show ((α_ G G X).inv ≫ μ ▷ X) ≫ γ[G, X] = G ◁ γ[G, X] ≫ γ[G, X]
  rw [Category.assoc]
  exact (ModObj.mul_smul_self_flip (M := G) X).symm

/-- `d₀ d₀ = d₀ d₁` on `B₂ = Y ⊗ G ⊗ G ⊗ X`: letting two copies of `G` act on `Y` in turn equals
multiplying them, then acting. -/
theorem twoSided_d₀_d₀ [RightModObj G Y] :
    (α_ Y G (G ⊗ X)).inv ≫ RightModObj.smul ▷ (G ⊗ X) ≫ (α_ Y G X).inv ≫
        RightModObj.smul ▷ X =
      Y ◁ barTailFace G X 1 0 ≫ (α_ Y G X).inv ≫ RightModObj.smul ▷ X := by
  show (α_ Y G (G ⊗ X)).inv ≫ RightModObj.smul ▷ (G ⊗ X) ≫ (α_ Y G X).inv ≫
      RightModObj.smul ▷ X =
    Y ◁ ((α_ G G X).inv ≫ μ ▷ X) ≫ (α_ Y G X).inv ≫ RightModObj.smul ▷ X
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight, RightModObj.smul_mul, comp_whiskerRight, comp_whiskerRight,
    associator_inv_naturality_left_assoc, ← pentagon_inv_assoc]

omit [ModObj G X] in
/-- A monoid object is a right object over itself, by its multiplication. -/
theorem rightModObj_regular : ∃ inst : RightModObj G G, inst.smul = μ :=
  ⟨{ smul := μ, smul_one := MonObj.mul_one G, smul_mul := MonObj.mul_assoc_flip G }, rfl⟩

open MonoidalOpposite in
omit [ModObj G X] in
/-- The right `G`-objects of `C` are the left objects, in Mathlib's sense, over `G` in the
monoidal category `Cᴹᵒᵖ` with the reversed product: a map `f : Y ⊗ G ⟶ Y` is a right action
exactly when it is a left action of `mop G` on `mop Y`. -/
theorem rightModObj_iff_modObj_mop (f : Y ⊗ G ⟶ Y) :
    (∃ inst : RightModObj G Y, inst.smul = f) ↔
      ∃ inst : ModObj (mop G) (mop Y), inst.smul = f.mop := by
  constructor
  · rintro ⟨inst, rfl⟩
    refine ⟨{ smul := inst.smul.mop, one_smul := ?_, mul_smul := ?_ }, rfl⟩
    · exact congrArg Quiver.Hom.mop (RightModObj.smul_one Y)
    · exact congrArg Quiver.Hom.mop (RightModObj.smul_mul Y)
  · rintro ⟨inst, h⟩
    refine ⟨{ smul := f, smul_one := ?_, smul_mul := ?_ }, rfl⟩
    · have h1 := inst.one_smul
      rw [h] at h1
      exact congrArg Quiver.Hom.unmop h1
    · have h1 := inst.mul_smul
      rw [h] at h1
      exact congrArg Quiver.Hom.unmop h1

end TwoSided

section TwoSidedPoint

open TypeCat

variable (G : Type u) [Monoid G]

/-- A monoid `G` as a monoid object of `Type u`. -/
abbrev typeMonObj : MonObj G where
  one := ↾fun _ => 1
  mul := ↾fun p => p.1 * p.2
  one_mul := by ext ⟨_, x⟩; exact one_mul x
  mul_one := by ext ⟨x, _⟩; exact mul_one x
  mul_assoc := by ext ⟨⟨x, y⟩, z⟩; exact mul_assoc x y z

attribute [local instance] typeMonObj

/-- The trivial left action of `G` on the point `* = 𝟙_ (Type u)`. -/
abbrev pointModObj : ModObj G (𝟙_ (Type u)) where
  smul := ↾fun _ => PUnit.unit

/-- The trivial right action of `G` on the point `* = 𝟙_ (Type u)`. -/
abbrev pointRightModObj : RightModObj G (𝟙_ (Type u)) where
  smul := ↾fun _ => PUnit.unit

attribute [local instance] pointModObj pointRightModObj

/-- Faces of `B(*, G, *)`: the inner face multiplies, `(g, h) ↦ g h`. -/
theorem twoSided_point_face_inner (g h : G) :
    barTailFace G (𝟙_ (Type u)) 1 0 (g, (h, PUnit.unit)) = (g * h, PUnit.unit) :=
  rfl

/-- Faces of `B(*, G, *)`: the last face drops the last coordinate. -/
theorem twoSided_point_face_last (g h : G) :
    barTailFace G (𝟙_ (Type u)) 1 1 (g, (h, PUnit.unit)) = (g, PUnit.unit) :=
  rfl

/-- Faces of `B(*, G, *)`: the first face `d₀` drops the first coordinate. -/
theorem twoSided_point_face_first (g h : G) :
    (((α_ (𝟙_ (Type u)) G _).inv ≫ RightModObj.smul ▷ _ :
      (𝟙_ (Type u)) ⊗ barTail G (𝟙_ (Type u)) 2 ⟶ (𝟙_ (Type u)) ⊗ barTail G (𝟙_ (Type u)) 1))
      (PUnit.unit, (g, (h, PUnit.unit))) = (PUnit.unit, (h, PUnit.unit)) :=
  rfl

end TwoSidedPoint

section Graphs

/-- The one-loop graph on one vertex. -/
def loopGraph : GraphOn.{0} PUnit := fun _ => PUnit

/-- In the free category on the one-loop graph the loop is not the identity. -/
theorem free_loop_ne_id :
    (@Quiver.Hom.toPath _ loopGraph.quiver PUnit.unit PUnit.unit PUnit.unit :
      @Quiver.Path _ loopGraph.quiver PUnit.unit PUnit.unit) ≠
      @Quiver.Path.nil _ loopGraph.quiver PUnit.unit :=
  fun h => by cases h

/-- The counit `F̃ Ũ I → I` sends a one-edge path `f` to `f`. -/
theorem free_counit_edge {S : Type u} (I : CategoryOn.{u} S) {s t : S}
    (f : @Quiver.Hom I.Obj _ s t) :
    (GraphOn.freeAdjunction.counit.app I).map
      (@Quiver.Hom.toPath _ (CategoryOn.forget.obj I).quiver s t f) = f :=
  Category.id_comp f

/-- `[S](s, t)` is empty for `s ≠ t`. -/
theorem trivial_isEmpty {S : Type u} {s t : S} (h : s ≠ t) :
    IsEmpty (GraphOn.trivial S (s, t)) :=
  ⟨fun x => h x.down.down⟩

/-- `[S](s, s)` has at most one element. -/
theorem trivial_subsingleton {S : Type u} (s : S) : Subsingleton (GraphOn.trivial S (s, s)) :=
  ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ => rfl⟩

/-- `[S](s, s)` is inhabited, by the base loop. -/
theorem trivial_nonempty {S : Type u} (s : S) : Nonempty (GraphOn.trivial S (s, s)) :=
  ⟨⟨⟨rfl⟩⟩⟩

/-- Degenerate case: the trivial pointed graph `[S]` (pointed by the identity) has no non-base
edges, so `F([S])` has no generators. -/
theorem nonBase_trivial_isEmpty {S : Type u} (p : S × S) :
    IsEmpty (PointedGraphOn.nonBase (Under.mk (𝟙 (GraphOn.trivial S))) p) :=
  ⟨fun e => e.2 ⟨e.1.down.down, rfl⟩⟩

/-- Degenerate case: `F([S])` is discrete, every morphism `s ⟶ t` is the empty path at `s = t`. -/
theorem free_trivial_eq_nil {S : Type u} {s t : S}
    (f : @Quiver.Hom (PointedGraphOn.free.obj (Under.mk (𝟙 (GraphOn.trivial S)))).Obj _ s t) :
    ∃ h : s = t, f = h ▸
      @Quiver.Path.nil _ (PointedGraphOn.nonBase (Under.mk (𝟙 (GraphOn.trivial S)))).quiver s := by
  induction (f : @Quiver.Path _ (PointedGraphOn.nonBase _).quiver s t) using Quiver.Path.rec with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ e => exact (nonBase_trivial_isEmpty _).elim e

/-- The pointed free category adds no generators for identities: no non-base edge of `U(I)` is
an identity. -/
theorem nonBase_forget_ne_id {S : Type u} (I : CategoryOn.{u} S) (s : S)
    (e : PointedGraphOn.nonBase (PointedGraphOn.forget.obj I) (s, s)) :
    e.1 ≠ 𝟙 (show I.Obj from s) :=
  fun h => e.2 ⟨rfl, h.symm⟩

/-- The counit `F U I → I` sends a non-identity generator to itself. -/
theorem pointedFree_counit_edge {S : Type u} (I : CategoryOn.{u} S) {s t : S}
    (e : PointedGraphOn.nonBase (PointedGraphOn.forget.obj I) (s, t)) :
    (PointedGraphOn.freeAdjunction.counit.app I).map
      (@Quiver.Hom.toPath _ (PointedGraphOn.nonBase _).quiver s t e) = e.1 :=
  Category.id_comp _

end Graphs

namespace Prep

section RightRegular

attribute [local instance] typeMonObj

variable (G : Type u) [Monoid G]

/-- The right regular action `y · g = y g` of a monoid `G` on itself, in `Type u`. -/
abbrev rightRegular : RightModObj G G where
  smul := ↾fun p => p.1 * p.2
  smul_one := by ext ⟨x, _⟩; exact mul_one x
  smul_mul := by ext ⟨x, y, z⟩; exact (_root_.mul_assoc x y z).symm

end RightRegular

section Coreader

variable (E : Type u)

/-- The coreader comonad `E × –` on `Type u`: counit the projection, comultiplication
`(e, x) ↦ (e, (e, x))`; the comonad `LR` of `Over.forget E ⊣ Over.star E`. -/
def coreader : Comonad (Type u) where
  obj X := E × X
  map f := ↾fun p => (p.1, f p.2)
  map_id _ := rfl
  map_comp _ _ := rfl
  ε := { app _ := ↾fun p => p.2, naturality _ _ _ := rfl }
  δ := { app _ := ↾fun p => (p.1, p), naturality _ _ _ := rfl }
  coassoc _ := rfl
  left_counit _ := rfl
  right_counit _ := rfl

variable (X : Type u)

/-- The augmented simplicial set `E^{•+1} × X → X`. -/
def coreaderBar : SimplicialObject.Augmented (Type u) where
  left :=
    { obj n := (Fin (n.unop.len + 1) → E) × X
      map f := ↾fun p => (p.1 ∘ f.unop.toOrderHom, p.2)
      map_id _ := rfl
      map_comp _ _ := rfl }
  right := X
  hom :=
    { app _ := ↾fun p => p.2
      naturality _ _ _ := rfl }

/-- `(coreader E)ⁿ⁺¹ X → E^{n+1} × X`, flattening the nested pairs. -/
def flat : (n : ℕ) → (coreader E).barObj X (n + 1) → (Fin (n + 1) → E) × X
  | 0, b => (fun _ => b.1, b.2)
  | n + 1, b => (Fin.cons b.1 (flat n b.2).1, (flat n b.2).2)

/-- `E^{n+1} × X → (coreader E)ⁿ⁺¹ X`, nesting the pairs. -/
def unflat : (n : ℕ) → (Fin (n + 1) → E) × X → (coreader E).barObj X (n + 1)
  | 0, p => (p.1 0, p.2)
  | n + 1, p => (p.1 0, unflat n (Fin.tail p.1, p.2))

theorem flat_fst_zero (n : ℕ) (b : (coreader E).barObj X (n + 1)) :
    (flat E X n b).1 0 = b.1 := by
  cases n <;> rfl

theorem flat_unflat : ∀ (n : ℕ) (p : (Fin (n + 1) → E) × X), flat E X n (unflat E X n p) = p
  | 0, p => Prod.ext (funext fun i => by fin_cases i; rfl) rfl
  | n + 1, p => by
    change (Fin.cons (p.1 0) (flat E X n (unflat E X n (Fin.tail p.1, p.2))).1,
      (flat E X n (unflat E X n (Fin.tail p.1, p.2))).2) = p
    rw [flat_unflat n]
    exact Prod.ext (Fin.cons_self_tail p.1) rfl

theorem unflat_flat : ∀ (n : ℕ) (b : (coreader E).barObj X (n + 1)),
    unflat E X n (flat E X n b) = b
  | 0, _ => rfl
  | n + 1, b => by
    change (b.1, unflat E X n (Fin.tail (Fin.cons b.1 (flat E X n b.2).1 : Fin (n + 2) → E),
      (flat E X n b.2).2)) = b
    rw [Fin.tail_cons, unflat_flat n]
    rfl

open Simplicial in
/-- `Bₙ = E^{n+1} × X ≅ (coreader E)ⁿ⁺¹ X`. -/
def coreaderIso (n : ℕ) : (coreaderBar E X).left _⦋n⦌ ≅ (coreader E).barObj X (n + 1) :=
  Equiv.toIso
    ⟨unflat E X n, flat E X n, fun p => flat_unflat E X n p, fun b => unflat_flat E X n b⟩

theorem flat_face : ∀ (n : ℕ) (i : Fin (n + 2)) (b : (coreader E).barObj X (n + 2)),
    flat E X n ((coreader E).barFace X (n + 1) i b) =
      ((flat E X (n + 1) b).1 ∘ (SimplexCategory.δ i).toOrderHom, (flat E X (n + 1) b).2)
  | n, i, b => by
    induction i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases n with
      | zero =>
        obtain rfl : j = 0 := Fin.fin_one_eq_zero j
        exact Prod.ext (funext fun k => by fin_cases k; rfl) rfl
      | succ n =>
        change ((Fin.cons b.1 (flat E X n ((coreader E).barFace X (n + 1) j b.2)).1 :
            Fin (n + 2) → E),
          (flat E X n ((coreader E).barFace X (n + 1) j b.2)).2) = _
        rw [flat_face n j b.2]
        refine Prod.ext (funext fun k => ?_) rfl
        induction k using Fin.cases with
        | zero => rfl
        | succ k =>
          change (flat E X (n + 1) b.2).1 (j.succAbove k) =
            (Fin.cons b.1 (flat E X (n + 1) b.2).1 : Fin (n + 3) → E) (j.succ.succAbove k.succ)
          rw [Fin.succ_succAbove_succ]
          rfl

theorem coreader_barDegeneracy_zero (n : ℕ) (b : (coreader E).barObj X (n + 1)) :
    (coreader E).barDegeneracy X n 0 b = (b.1, b) := by
  cases n <;> rfl

theorem flat_degeneracy : ∀ (n : ℕ) (j : Fin (n + 1)) (b : (coreader E).barObj X (n + 1)),
    flat E X (n + 1) ((coreader E).barDegeneracy X n j b) =
      ((flat E X n b).1 ∘ (SimplexCategory.σ j).toOrderHom, (flat E X n b).2)
  | n, j, b => by
    induction j using Fin.cases with
    | zero =>
      rw [coreader_barDegeneracy_zero]
      refine Prod.ext (funext fun k => ?_) rfl
      induction k using Fin.cases with
      | zero =>
        change b.1 = (flat E X n b).1 ((0 : Fin (n + 1)).predAbove 0)
        rw [Fin.predAbove_right_zero, flat_fst_zero]
      | succ k =>
        change (flat E X n b).1 k = (flat E X n b).1 ((0 : Fin (n + 1)).predAbove k.succ)
        rw [Fin.predAbove_zero_succ]
    | succ j =>
      cases n with
      | zero => exact j.elim0
      | succ n =>
        change ((Fin.cons b.1 (flat E X (n + 1) ((coreader E).barDegeneracy X n j b.2)).1 :
            Fin (n + 3) → E),
          (flat E X (n + 1) ((coreader E).barDegeneracy X n j b.2)).2) = _
        rw [flat_degeneracy n j b.2]
        refine Prod.ext (funext fun k => ?_) rfl
        induction k using Fin.cases with
        | zero => rfl
        | succ k =>
          change (flat E X n b.2).1 (j.predAbove k) =
            (Fin.cons b.1 (flat E X n b.2).1 : Fin (n + 2) → E) (j.succ.predAbove k.succ)
          rw [Fin.succ_predAbove_succ]
          rfl

/-- The bar resolution of `X` for the coreader comonad `E × –` on `Type u`. -/
def coreaderBarResolution : (coreader E).BarResolution X where
  toAugmented := coreaderBar E X
  iso := coreaderIso E X
  isoRight := Iso.refl X
  δ_eq n i := by
    rw [← Iso.inv_comp_eq]
    ext b
    exact (flat_face E X n i b).symm
  σ_eq n j := by
    rw [← Iso.inv_comp_eq]
    ext b
    exact (flat_degeneracy E X n j b).symm
  hom_eq := by
    ext p
    rfl

end Coreader

end Prep

section Witnesses

attribute [local instance] typeMonObj pointModObj Prep.rightRegular

/-- A right object: `ℤ` (multiplicatively) acting on itself by right multiplication, a
faithful action of a non-trivial monoid (the case `Y = G` of `B(Y, G, X)`). -/
abbrev rightRegularInt : RightModObj (Multiplicative ℤ) (Multiplicative ℤ) :=
  Prep.rightRegular _

/-- Inhabitant of `Comonad.BarResolution`: the bar resolution `Bool^{•+1} × Bool → Bool` for the
coreader comonad `Bool × –` on types (the comonad `LR` of `Over.forget Bool ⊣ Over.star Bool`).
See more: Dugger, A primer on homotopy colimits, Example 3.15.
Catalogue: ht-con-bar-construction-monadic-bar-construction-bar-resolution. -/
def coreaderBarBool_prepWitness : (Prep.coreader Bool).BarResolution Bool :=
  Prep.coreaderBarResolution Bool Bool

/-- On `G ⊗ G ⊗ *` for `G = ℤ` the face `d₀ : G ⊗ G ⊗ * → G ⊗ *` multiplies the two copies:
`(1, 2) ↦ 1 + 2 = 3` (additive notation). With the faces numbered from the `X` end, `d₀` would
act on the point instead. -/
theorem barTailFace_int_zero :
    Multiplicative.toAdd (barTailFace (Multiplicative ℤ) (𝟙_ Type) 1 0
      (Multiplicative.ofAdd 1, Multiplicative.ofAdd 2, PUnit.unit)).1 = 3 := by
  decide

/-- On `G ⊗ *` for `G = ℤ` the degeneracy `s₁ : G ⊗ * → G ⊗ G ⊗ *` inserts the unit after the
first copy of `G`: `5 ↦ (5, 0)` (additive notation). -/
theorem barTailDegeneracy_int_one :
    Multiplicative.toAdd (barTailDegeneracy (Multiplicative ℤ) (𝟙_ Type) 1 1
      (Multiplicative.ofAdd 5, PUnit.unit)).1 = 5 := by
  decide

/-- Not every map `Y ⊗ G ⟶ Y` is an action: on `ℤ` (multiplicative) the projection
`(y, g) ↦ g` is no right action of `ℤ` on itself, as the unit would send every `y` to `0`. -/
theorem not_rightModObj_snd :
    ¬ ∃ inst : RightModObj (Multiplicative ℤ) (Multiplicative ℤ),
      inst.smul = TypeCat.ofHom fun p : Multiplicative ℤ × Multiplicative ℤ => p.2 := by
  rintro ⟨inst, h⟩
  have h1 := inst.smul_one
  rw [h] at h1
  have h2 := congrArg (fun f => f (Multiplicative.ofAdd (1 : ℤ), PUnit.unit)) h1
  revert h2
  decide

end Witnesses

/-- Bar resolution of `Bool × –`: the face `d₀ : G² X → G X` applies the counit to the OUTER copy
of `G`, `d₀ (a, b, x) = (b, x)`. Defect caught: faces counted from the inside (`d₀ = G ε`).
Catalogue: ht-con-bar-construction-monadic-bar-construction-bar-resolution. -/
theorem coreader_barFace_one_zero :
    ((Prep.coreader Bool).barFace Bool 1 0 (true, false, true)).1 = false := by
  decide

/-- The `G`-action on `E₀(G, *) = G × *` moves the `G`-coordinate (homogeneous coordinates,
diagonal action): for `G = ℤ` written multiplicatively, `2 · (3; *) = (5; *)`. Defect caught: `G`
acting on the `X`-factor alone, so that `E(G, X)` is not free.
Catalogue: ht-con-bar-construction-group-bar-construction-milnor-construction. -/
theorem groupBarLevel_act_int :
    Multiplicative.toAdd ((TopCat.Hom.hom ((Action.groupBarLevel (Multiplicative ℤ)
      (Action.trivial (Multiplicative ℤ) (TopCat.of PUnit.{1})) 0).ρ (Multiplicative.ofAdd 2))
      (![Multiplicative.ofAdd 3], PUnit.unit)).1 0) = 5 := by
  decide

/-- In the free category `F̃(G)` on the one-vertex one-loop graph, the loop `e` composed with
itself is not `e`: formal composites of edges are not identified with one another. Wrong reading
excluded: `F̃(G)` as a quotient of the paths (a thin category on `S`, or paths modulo
idempotence), in which `e ≫ e = e`.
Catalogue: ht-con-free-category-on-a-graph-and-the-bar-resolution-f-i. -/
theorem freeCat_loop_comp_ne :
    ∃ e : @Quiver.Hom (GraphOn.freeCat (fun _ => PUnit : GraphOn.{0} PUnit)).Obj _
      PUnit.unit PUnit.unit, e ≫ e ≠ e :=
  ⟨@Quiver.Hom.toPath _ (GraphOn.quiver (fun _ => PUnit : GraphOn.{0} PUnit)) _ _ PUnit.unit,
    fun h => absurd (congrArg (@Quiver.Path.length _
      (GraphOn.quiver (fun _ => PUnit : GraphOn.{0} PUnit)) _ _) h) (by decide)⟩

/-- The counit `F̃ Ũ I → I` sends the two-edge path `(f, g)` to the composite `f ≫ g` in `I`.
Wrong reading excluded: a counit (or adjunction bijection) that keeps only one edge of a path,
or composes its edges in the reverse order: on a category with `f ≫ g ≠ g` or `f ≫ g ≠ g ≫ f`
such a counit fails this statement.
Catalogue: ht-con-free-category-on-a-graph-and-the-bar-resolution-f-i. -/
theorem free_counit_comp {S : Type u} (I : CategoryOn.{u} S) {s t r : S}
    (f : @Quiver.Hom I.Obj _ s t) (g : @Quiver.Hom I.Obj _ t r) :
    (GraphOn.freeAdjunction.counit.app I).map
      (@Quiver.Path.cons _ (CategoryOn.forget.obj I).quiver s t r
        (@Quiver.Hom.toPath _ (CategoryOn.forget.obj I).quiver s t f) g) = f ≫ g :=
  congrArg (· ≫ g) (Category.id_comp f)

end CategoryTheory.BarSanity
