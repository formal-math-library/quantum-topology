import Canon.AlgebraicTopology.Quasicategory.Cosmos.VirtualEquipment

universe w v u

open CategoryTheory Limits SimplicialCategory HomotopicalAlgebra InfinityCosmos
  VirtualDoubleCategory

namespace VirtualEquipmentSanity

variable {C : Type u} [Category.{v} C]

/-- The terminal virtual double category on `C` (one horizontal arrow, one cell). -/
abbrev terminal (C : Type u) [Category.{v} C] : VirtualDoubleCategory.{0} C where
  Hor _ _ := PUnit
  Cell _ _ _ _ := PUnit
  comp _ _ := PUnit.unit
  id _ := PUnit.unit
  id_comp α := by cases α; rfl
  comp_id α := by cases α; rfl
  assoc := by intros; exact HEq.rfl

/-- The virtual double category on `C` with no horizontal arrows. -/
abbrev empty (C : Type u) [Category.{v} C] : VirtualDoubleCategory.{0} C where
  Hor _ _ := PEmpty
  Cell _ _ _ _ := PEmpty
  comp γ _ := γ.elim
  id F := F.elim
  id_comp α := α.elim
  comp_id α := α.elim
  assoc γ _ _ := γ.elim

/-- The terminal virtual double category on the point: the laws are satisfiable, so a definition
with contradictory or over-strong laws fails here. Catalogue: ht-def-virtual-double-category. -/
abbrev terminalPt : VirtualDoubleCategory.{0} (Discrete PUnit.{1}) :=
  terminal _

/-- The identity row on a concatenation is the concatenation of identity rows. -/
theorem idRow_append (D : VirtualDoubleCategory.{0} C) {a b : C} (P : HorPath D.Hor a b) :
    ∀ {c : C} (Q : HorPath D.Hor b c),
      (Row.id D.id P).append (Row.id D.id Q) = Row.id D.id (P.comp Q)
  | _, .nil => rfl
  | _, .cons Q F => by
    have ih := idRow_append D P Q
    show _ = Row.snoc (Row.id D.id (P.comp Q)) _
    exact congrArg (Row.snoc · _) ih

/-- Identity cells are right units for cells with a binary horizontal source (the right unit law
through `Row.id` on a path of length two). Catches a structure without the right unit law, or an
identity row built from the wrong cells. Catalogue: ht-def-virtual-double-category. -/
theorem comp_idRow_pair (D : VirtualDoubleCategory.{0} C) {a b c x y : C} {E₁ : D.Hor a b}
    {E₂ : D.Hor b c} {F : D.Hor x y} {f : a ⟶ x} {g : c ⟶ y}
    (α : D.Cell (.cons (.cons .nil E₁) E₂) f g F) :
    HEq (D.comp α ((((Row.nil (𝟙 a)).snoc (D.id E₁))).snoc (D.id E₂))) α :=
  D.comp_id α

/-- Nullary cells are cells and the left unit law applies to them. Catches sources restricted to
non-empty sequences. Catalogue: ht-def-virtual-double-category. -/
theorem id_comp_nullary (D : VirtualDoubleCategory.{0} C) {a c d : C} {F : D.Hor c d}
    {f : a ⟶ c} {g : a ⟶ d} (α : D.Cell .nil f g F) :
    HEq (D.comp (D.id F) ((Row.nil f).snoc α)) α :=
  D.id_comp α

/-- Identity cells are cartesian: the restriction of `E` along identities is `E` itself. Catches a
cartesian property with the wrong vertical boundary or a factorisation through the wrong side.
Catalogue: ht-def-virtual-equipment. -/
theorem isCartesian_id (D : VirtualDoubleCategory.{0} C) {a b : C} (E : D.Hor a b) :
    D.IsCartesian (D.id E) := by
  intro x y P f g α
  refine ⟨cast (by rw [Category.comp_id, Category.comp_id]) α,
    (D.id_comp _).trans (cast_heq _ _), fun β hβ => ?_⟩
  exact eq_of_heq ((D.id_comp β).symm.trans (hβ.trans (cast_heq _ _).symm))

/-- Factorisations through a cartesian cell are unique. Catches `∃` in place of `∃!`.
Catalogue: ht-def-virtual-equipment. -/
theorem isCartesian_cancel (D : VirtualDoubleCategory.{0} C) {a b a' b' : C} {E : D.Hor a b}
    {E' : D.Hor a' b'} {fa : a' ⟶ a} {fb : b' ⟶ b} {ρ : D.Cell (.cons .nil E') fa fb E}
    (hρ : D.IsCartesian ρ) {x y : C} {P : HorPath D.Hor x y} {f : x ⟶ a'} {g : y ⟶ b'}
    (β β' : D.Cell P f g E')
    (h : HEq (D.comp ρ ((Row.nil f).snoc β)) (D.comp ρ ((Row.nil f).snoc β'))) : β = β' :=
  (hρ (cast (congrArg (fun Q => D.Cell Q (f ≫ fa) (g ≫ fb) E) (Quiver.Path.nil_comp P))
    (D.comp ρ ((Row.nil f).snoc β)))).unique (cast_heq _ _).symm
      (h.symm.trans (cast_heq _ _).symm)

/-- The terminal virtual double category is a virtual equipment. Catches restriction or unit
clauses that are unsatisfiable. Catalogue: ht-def-virtual-equipment. -/
theorem terminal_isVirtualEquipment : (terminal C).IsVirtualEquipment where
  restriction _ _ _ := ⟨PUnit.unit, PUnit.unit, fun α => ⟨PUnit.unit, by cases α; rfl,
    fun _ _ => rfl⟩⟩
  unit _ := ⟨PUnit.unit, PUnit.unit, by
    intro _ _ _ _ _ _ _ _ _ α; exact ⟨PUnit.unit, by cases α; rfl, fun _ _ => rfl⟩⟩

/-- The terminal virtual double category on the point is a virtual equipment.
Catalogue: ht-def-virtual-equipment. -/
theorem terminalPt_isVirtualEquipment : terminalPt.IsVirtualEquipment :=
  terminal_isVirtualEquipment

/-- A virtual double category without horizontal arrows on a nonempty category is not a virtual
equipment (no units). Catches a definition without the unit clause.
Catalogue: ht-def-virtual-equipment. -/
theorem not_isVirtualEquipment_empty [Nonempty C] : ¬ (empty C).IsVirtualEquipment := fun h =>
  (h.unit (Classical.arbitrary C)).elim fun U _ => U.elim

/-- The identity cell exhibits `F` as the composite of the one-term sequence `F`. Catches a
universal property with the contexts `S`, `T` misplaced or an over-strong factorisation condition.
Catalogue: ht-def-composite-tensor-product-of-profunctors-in-a-virtual-equipme. -/
theorem isComposite_id (D : VirtualDoubleCategory.{0} C) {a b : C} (F : D.Hor a b) :
    D.IsComposite (D.id F) := by
  intro x y x' y' S T H f g α
  have hrow := (congrArg (fun r => Row.append r (Row.id D.id T))
    (idRow_append D S (.cons .nil F))).trans (idRow_append D _ T)
  refine ⟨α, (heq_of_eq (congrArg (D.comp α) hrow)).trans (D.comp_id α), fun β hβ => ?_⟩
  exact eq_of_heq
    ((D.comp_id β).symm.trans ((heq_of_eq (congrArg (D.comp β) hrow)).symm.trans hβ))

/-- Factorisations through a composite are unique. Catches `∃` in place of `∃!`.
Catalogue: ht-def-composite-tensor-product-of-profunctors-in-a-virtual-equipme. -/
theorem isComposite_cancel (D : VirtualDoubleCategory.{0} C) {a b x y x' y' : C}
    {Es : HorPath D.Hor a b} {E : D.Hor a b} {μ : D.GlobularCell Es E} (hμ : D.IsComposite μ)
    (S : HorPath D.Hor x a) (T : HorPath D.Hor b y) {H : D.Hor x' y'} {f : x ⟶ x'} {g : y ⟶ y'}
    (β β' : D.Cell ((S.comp (.cons .nil E)).comp T) f g H)
    (h : HEq (D.comp β (((Row.id D.id S).append ((Row.nil (𝟙 a)).snoc μ)).append
      (Row.id D.id T))) (D.comp β' (((Row.id D.id S).append ((Row.nil (𝟙 a)).snoc μ)).append
      (Row.id D.id T)))) : β = β' :=
  (hμ S T (cast (by rw [Category.id_comp, Category.id_comp]; exact (congrArg
      (fun Q => D.Cell ((S.comp Q).comp T) f g H) (Quiver.Path.nil_comp (V := HorQuiver D.Hor) Es)))
    (D.comp β (((Row.id D.id S).append ((Row.nil (𝟙 a)).snoc μ)).append (Row.id D.id T))) :
      D.Cell ((S.comp Es).comp T) f g H)).unique (cast_heq _ _).symm
      (h.symm.trans (cast_heq _ _).symm)

/-- On the point, the empty sequence has a composite (the unit). Catalogue:
ht-def-composite-tensor-product-of-profunctors-in-a-virtual-equipme. -/
def terminalPt_unitComposite :
    terminalPt.Composite (.nil : HorPath terminalPt.Hor ⟨PUnit.unit⟩ ⟨PUnit.unit⟩) :=
  ⟨PUnit.unit, PUnit.unit, by
    intro _ _ _ _ _ _ _ _ _ α; exact ⟨PUnit.unit, by cases α; rfl, fun _ _ => rfl⟩⟩

/-- In the terminal virtual double category every pair has a composite, so `E₁ ⊗ E₂` is defined.
Catalogue: ht-not-tensor-product-notation-for-profunctor-composition. -/
theorem terminal_hasComposite {a b c : C} (E₁ : (terminal C).Hor a b)
    (E₂ : (terminal C).Hor b c) : Nonempty ((terminal C).Composite (.cons (.cons .nil E₁) E₂)) :=
  ⟨⟨PUnit.unit, PUnit.unit, by
    intro _ _ _ _ _ _ _ _ _ α; exact ⟨PUnit.unit, by cases α; rfl, fun _ _ => rfl⟩⟩⟩

/-- `E₁ ⊗ E₂` carries a cocartesian cell `E₁ ⨰ E₂ ⇒ E₁ ⊗ E₂`. Catches `⊗` returning some horizontal
arrow `a ⇸ c` other than the chosen composite.
Catalogue: ht-not-tensor-product-notation-for-profunctor-composition. -/
theorem tensor_isComposite (D : VirtualDoubleCategory.{0} C) {a b c : C} (E₁ : D.Hor a b)
    (E₂ : D.Hor b c) (h : Nonempty (D.Composite (.cons (.cons .nil E₁) E₂))) :
    ∃ μ : D.GlobularCell (.cons (.cons .nil E₁) E₂) (D.tensor E₁ E₂ h), D.IsComposite μ :=
  ⟨h.some.cell, h.some.isComposite⟩

/-- The pasting equality (8.3.17): `(α₁ ∗ ⋯ ∗ αₙ) ∘ μ_E = μ_F ∘ (α₁, …, αₙ)`. Catches `hcomp`
returning an arbitrary cell with the right boundary.
Catalogue: ht-def-horizontal-composition-of-unary-cells. -/
theorem hcomp_spec (D : VirtualDoubleCategory.{0} C) {a b c d : C} {Es : HorPath D.Hor a b}
    {Fs : HorPath D.Hor c d} {f : a ⟶ c} {g : b ⟶ d} (cE : D.Composite Es) (cF : D.Composite Fs)
    (αs : Row D.Cell Es f g Fs) :
    HEq (D.comp (D.hcomp cE cF αs) (((Row.id D.id .nil).append
      ((Row.nil (𝟙 a)).snoc cE.cell)).append (Row.id D.id .nil))) (D.comp cF.cell αs) := by
  have h := Classical.choose_spec (cE.isComposite .nil .nil (cast (by
    rw [Category.comp_id, Category.comp_id]; exact (congrArg (fun P => D.Cell P f g cF.obj)
      (Quiver.Path.nil_comp (V := HorQuiver D.Hor) Es).symm)) (D.comp cF.cell αs)))
  exact h.1.trans (cast_heq _ _)

/-- `α₁ ∗ ⋯ ∗ αₙ` is the only cell satisfying the pasting equality. Catches `hcomp` returning
another solution than the universal one. Catalogue: ht-def-horizontal-composition-of-unary-cells. -/
theorem hcomp_unique (D : VirtualDoubleCategory.{0} C) {a b c d : C} {Es : HorPath D.Hor a b}
    {Fs : HorPath D.Hor c d} {f : a ⟶ c} {g : b ⟶ d} (cE : D.Composite Es) (cF : D.Composite Fs)
    (αs : Row D.Cell Es f g Fs) (θ : D.Cell (.cons .nil cE.obj) f g cF.obj)
    (h : HEq (D.comp θ (((Row.id D.id .nil).append ((Row.nil (𝟙 a)).snoc cE.cell)).append
      (Row.id D.id .nil))) (D.comp cF.cell αs)) : θ = D.hcomp cE cF αs := by
  have h' := Classical.choose_spec (cE.isComposite .nil .nil (cast (by
    rw [Category.comp_id, Category.comp_id]; exact (congrArg (fun P => D.Cell P f g cF.obj)
      (Quiver.Path.nil_comp (V := HorQuiver D.Hor) Es).symm)) (D.comp cF.cell αs)))
  exact h'.2 θ (h.trans (cast_heq _ _).symm)

/-- `D.comp` respects a heterogeneous equality of rows whose sources are equal. -/
theorem comp_heq_of_row_heq {C : Type u} [Category.{v} C] (D : VirtualDoubleCategory.{w} C)
    {a b c d c' d' : C} {S S' : HorPath D.Hor a b} (hS : S = S') {T : HorPath D.Hor c d}
    {k : a ⟶ c} {l : b ⟶ d} {f : c ⟶ c'} {g : d ⟶ d'} {G : D.Hor c' d'} (γ : D.Cell T f g G)
    {ρ : Row D.Cell S k l T} {ρ' : Row D.Cell S' k l T} (h : HEq ρ ρ') :
    HEq (D.comp γ ρ) (D.comp γ ρ') := by
  subst hS; cases eq_of_heq h; rfl

/-- The row `(id_S, μ, id_T)` for `S`, `T` empty is the one-cell row `μ`. -/
theorem nil_append_snoc_heq {C : Type u} [Category.{v} C] (D : VirtualDoubleCategory.{w} C)
    {a b : C} {Es : HorPath D.Hor a b} {E : D.Hor a b} (μ : D.GlobularCell Es E) :
    HEq (((Row.id D.id (.nil : HorPath D.Hor a a)).append ((Row.nil (𝟙 a)).snoc μ)).append
      (Row.id D.id (.nil : HorPath D.Hor b b))) ((Row.nil (𝟙 a)).snoc μ) := by
  show HEq ((Row.nil (𝟙 a)).append ((Row.nil (𝟙 a)).snoc μ)) _
  rw [Row.append.eq_2]
  exact eqRec_heq_iff.2 HEq.rfl

/-- The horizontal composite of the identity row on `Es`, against one chosen composite `E` of
`Es` on both sides, is the identity cell of `E` (the degenerate case `αᵢ = id`, decided by the
pasting equality). Catches `hcomp` returning another cell with the right boundary.
Catalogue: ht-def-horizontal-composition-of-unary-cells. -/
theorem hcomp_idRow {C : Type u} [Category.{v} C] (D : VirtualDoubleCategory.{w} C) {a b : C}
    {Es : HorPath D.Hor a b} (cE : D.Composite Es) :
    D.hcomp cE cE (Row.id D.id Es) = D.id cE.obj := by
  have h := Classical.choose_spec (cE.isComposite .nil .nil (cast (by
    rw [Category.comp_id, Category.comp_id]; exact (congrArg (fun P => D.Cell P (𝟙 a) (𝟙 b) cE.obj)
      (Quiver.Path.nil_comp (V := HorQuiver D.Hor) Es).symm)) (D.comp cE.cell (Row.id D.id Es))))
  refine (h.2 (D.id cE.obj) ?_).symm
  exact (comp_heq_of_row_heq D (congrArg _ (Quiver.Path.nil_comp (V := HorQuiver D.Hor) Es)) _
    (nil_append_snoc_heq D cE.cell)).trans (((D.id_comp cE.cell).trans
      (D.comp_id cE.cell).symm).trans (cast_heq _ _).symm)

section Horizontal

variable (D : VirtualDoubleCategory.{0} C) {U : ∀ a : C, D.Composite (.nil : HorPath D.Hor a a)}
  {M : ∀ {a b c : C} (E₁ : D.Hor a b) (E₂ : D.Hor b c), D.Composite (.cons (.cons .nil E₁) E₂)}

/-- The 1-cells are the horizontal arrows, the identity 1-cell is the chosen unit and `F ≫ G` is
the chosen composite `F ⊗ G`. Catches 1-cell composition taken from another composite or in the
other order. Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem oneCell_id_comp {a b c : D.HorizontalBicategoryData U M} (F : a ⟶ b) (G : b ⟶ c) :
    (a ⟶ b) = D.Hor a.as b.as ∧ 𝟙 a = (U a.as).obj ∧ F ≫ G = (M F G).obj :=
  ⟨rfl, rfl, rfl⟩

/-- The 2-cells `F ⟶ G` are the globular unary cells `F ⇒ G` (not `G ⇒ F`).
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem twoCell_eq {a b : D.HorizontalBicategoryData U M} (F G : a ⟶ b) :
    (F ⟶ G) = D.GlobularCell (.cons .nil F) G :=
  rfl

/-- The identity 2-cell is a left unit for vertical composition (uses the right unit law of `D`).
Catches composition of 2-cells in the wrong order or a missing unit law.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem id_comp_twoCell {a b : D.HorizontalBicategoryData U M} {F G : a ⟶ b} (α : F ⟶ G) :
    𝟙 F ≫ α = α :=
  eq_of_heq ((cast_heq _ _).trans (D.comp_id α))

/-- The identity 2-cell is a right unit for vertical composition (uses the left unit law of `D`).
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem comp_id_twoCell {a b : D.HorizontalBicategoryData U M} {F G : a ⟶ b} (α : F ⟶ G) :
    α ≫ 𝟙 G = α :=
  eq_of_heq ((cast_heq _ _).trans (D.id_comp α))

/-- Left whiskering of an identity 2-cell is the identity (Mathlib's `Bicategory.whiskerLeft_id`,
from `hcomp_idRow`). Catches whiskering by a row other than `(id_F, η)` or against the wrong
composites. Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem whiskerLeft_id {a b c : D.HorizontalBicategoryData U M} (F : a ⟶ b) (G : b ⟶ c) :
    HorizontalBicategoryData.whiskerLeft F (𝟙 G) = 𝟙 (F ≫ G) :=
  hcomp_idRow D (M F G)

/-- Right whiskering of an identity 2-cell is the identity (Mathlib's
`Bicategory.id_whiskerRight`). Catches whiskering by a row other than `(η, id_H)`.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem id_whiskerRight {a b c : D.HorizontalBicategoryData U M} (F : a ⟶ b) (H : b ⟶ c) :
    HorizontalBicategoryData.whiskerRight (𝟙 F) H = 𝟙 (F ≫ H) :=
  hcomp_idRow D (M F H)

end Horizontal

section Cosmos

variable {K : Type u} [Category.{v} K] [SimplicialCategory K] [CategoryWithFibrations K]
  [HasBinaryProducts K]

/-- The composite two-sided fibration of the empty sequence is the identity span (the `n = 0` case). Catches a base case admitting any span with equal legs.
Catalogue: ht-not-streamlined-notational-conventions-for-virtual-equipment-dia. -/
theorem isPullbackComposite_nil_iff {A : K} (q p : A ⟶ A) :
    IsPullbackComposite (.nil : HorPath (ModuleSpan (K := K)) A A) q p ↔ q = 𝟙 A ∧ p = 𝟙 A := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .nil A

/-- The right leg of a composite `E₁ ⨰ ⋯ ⨰ Eₙ ⨰ E` factors through the right leg of `E`.
Catches legs taken from the wrong factor of the pullback.
Catalogue: ht-not-streamlined-notational-conventions-for-virtual-equipment-dia. -/
theorem isPullbackComposite_cons {A B B' P : K} {Es : HorPath (ModuleSpan (K := K)) A B}
    {E : ModuleSpan B B'} {q : P ⟶ A} {p : P ⟶ B'}
    (h : IsPullbackComposite (Es.cons E) q p) : ∃ π : P ⟶ E.obj, p = π ≫ E.p := by
  cases h; exact ⟨_, rfl⟩

/-- A strong composite map lies over `A × B`. Catches a map not required to commute with the legs.
Catalogue: ht-def-strong-composite-of-a-compatible-sequence-of-modules. -/
theorem IsStrongComposite.over {A B P : K} {Es : HorPath (ModuleSpan (K := K)) A B}
    {q : P ⟶ A} {p : P ⟶ B} {E : ModuleSpan A B} {m : P ⟶ E.obj}
    (h : IsStrongComposite Es q p E m) : m ≫ E.q = q ∧ m ≫ E.p = p :=
  ⟨h.2.1, h.2.2.1⟩

/-- The strong composite's source is the composite two-sided fibration of `Es`. Catches a source
span not tied to `Es`. Catalogue: ht-def-strong-composite-of-a-compatible-sequence-of-modules. -/
theorem IsStrongComposite.isPullbackComposite {A B P : K}
    {Es : HorPath (ModuleSpan (K := K)) A B} {q : P ⟶ A} {p : P ⟶ B} {E : ModuleSpan A B}
    {m : P ⟶ E.obj} (h : IsStrongComposite Es q p E m) : IsPullbackComposite Es q p :=
  h.1

omit [CategoryWithFibrations K] [HasBinaryProducts K] in
/-- The left (contravariant) leg of `Hom_A` is the codomain evaluation `p₁`. Catches swapped legs.
Catalogue: ht-not-notation-hom-a-for-the-arrow-category-regarded-as-a-module. -/
theorem homModule_fst {A : K} (P : ArrowObject A) :
    P.homModule.map WalkingSpan.Hom.fst = P.ev 1 :=
  span_map_fst _ _

omit [CategoryWithFibrations K] [HasBinaryProducts K] in
/-- The right (covariant) leg of `Hom_A` is the domain evaluation `p₀`. Catches swapped legs.
Catalogue: ht-not-notation-hom-a-for-the-arrow-category-regarded-as-a-module. -/
theorem homModule_snd {A : K} (P : ArrowObject A) :
    P.homModule.map WalkingSpan.Hom.snd = P.ev 0 :=
  span_map_snd _ _

end Cosmos

section Degenerate

open MonoidalCategory CartesianMonoidalCategory Simplicial

/-- The one-object, one-morphism category (the degenerate parameter of `ModuleSpan`). -/
abbrev Pt : Type := Discrete PUnit.{1}

/-- The unique morphism of `Pt`. -/
def pHom (X Y : Pt) : X ⟶ Y := Discrete.eqToHom (Subsingleton.elim _ _)

/-- Every map of `Pt` is an isofibration. -/
instance : CategoryWithFibrations Pt := ⟨⊤⟩

instance {X Y : Pt} (f : X ⟶ Y) : Fibration f := ⟨trivial⟩

/-- The limit cone of a diagram in `Pt`. -/
def ptCone {J : Type} [SmallCategory J] (F : J ⥤ Pt) : LimitCone F where
  cone := ⟨⟨⟨⟩⟩, ⟨fun _ ↦ pHom _ _, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  isLimit := ⟨fun _ ↦ pHom _ _, fun _ _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ Subsingleton.elim _ _⟩

instance : HasBinaryProducts Pt := ⟨fun F ↦ ⟨⟨ptCone F⟩⟩⟩

/-- `Pt` as a simplicial category, every mapping space `Δ[0]`. -/
instance : SimplicialCategory Pt where
  Hom _ _ := 𝟙_ SSet.{0}
  id _ := 𝟙 _
  comp _ _ _ := toUnit _
  id_comp _ _ := toUnit_unique _ _
  comp_id _ _ := toUnit_unique _ _
  assoc _ _ _ _ := toUnit_unique _ _
  homEquiv := ⟨fun _ ↦ toUnit _, fun _ ↦ pHom _ _, fun _ ↦ Subsingleton.elim _ _,
    fun _ ↦ isTerminalTensorUnit.hom_ext _ _⟩
  homEquiv_id _ := isTerminalTensorUnit.hom_ext _ _
  homEquiv_comp _ _ := isTerminalTensorUnit.hom_ext _ _

/-- The mapping spaces of `Pt` are terminal. -/
def isTerminal_sHom (X Y : Pt) : IsTerminal (sHom X Y) := isTerminalTensorUnit

/-- A terminal simplicial set has at most one simplex in each degree. -/
theorem subsingleton_of_isTerminal {T : SSet.{0}} (hT : IsTerminal T) (n : ℕ) :
    Subsingleton (T _⦋n⦌) :=
  ⟨fun _ _ => SSet.yonedaEquiv.symm.injective (hT.hom_ext _ _)⟩

/-- A subcomplex of a terminal simplicial set is a Kan complex. -/
theorem kanComplex_of_le_terminal {T : SSet.{0}} (hT : IsTerminal T) (S : T.Subcomplex) :
    SSet.KanComplex (S : SSet.{0}) := by
  rw [SSet.KanComplex.iff]
  intro n i f _
  have hext : ∀ {Z : SSet.{0}} (g g' : Z ⟶ (S : SSet.{0})), g = g' :=
    fun g g' => (cancel_mono S.ι).1 (hT.hom_ext _ _)
  exact ⟨SSet.const ((f (i.succAbove 0) (Fin.succAbove_ne i 0)).app _
    (SSet.stdSimplex.const n 0 _)), fun _ _ => hext _ _⟩

/-- A map between terminal simplicial sets is an equivalence of the homotopy 2-category. -/
theorem isHoEquivalence_of_isTerminal {a b : SSet.{0}} (ha : IsTerminal a) (hb : IsTerminal b)
    (f : a ⟶ b) : IsHoEquivalence (C := SSet.{0}) f :=
  ⟨ha.from b, by rw [ha.hom_ext (f ≫ ha.from b) (𝟙 a)]; exact ⟨Iso.refl _⟩,
    by rw [hb.hom_ext (ha.from b ≫ f) (𝟙 b)]; exact ⟨Iso.refl _⟩⟩

/-- Every map of `Pt` is a trivial fibration. -/
theorem pt_isTrivialFibration {X Y : Pt} (m : X ⟶ Y) : IsTrivialFibration m :=
  ⟨inferInstance, fun _ => isHoEquivalence_of_isTerminal (isTerminal_sHom _ _)
    (isTerminal_sHom _ _) _⟩

theorem pt_isCartesianArrow {E B X : Pt} (p : E ⟶ B) (P : ArrowObject E) (ψ : X ⟶ P.obj) :
    IsCartesianArrow p P ψ :=
  ⟨inferInstance, fun _ _ _ _ _ _ _ m _ _ _ _ => pt_isTrivialFibration m⟩

theorem pt_isCocartesianArrow {E B X : Pt} (p : E ⟶ B) (P : ArrowObject E) (ψ : X ⟶ P.obj) :
    IsCocartesianArrow p P ψ :=
  ⟨inferInstance, fun _ _ _ _ _ _ _ m _ _ _ _ => pt_isTrivialFibration m⟩

theorem pt_isCartesianFibration {E B : Pt} (p : E ⟶ B) : IsCartesianFibration p :=
  ⟨inferInstance, fun R _ _ => ⟨pHom _ _, pt_isCartesianArrow p R.arrE _,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

theorem pt_isCocartesianFibration {E B : Pt} (p : E ⟶ B) : IsCocartesianFibration p :=
  ⟨inferInstance, fun L _ _ => ⟨pHom _ _, pt_isCocartesianArrow p L.arrE _,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- An arrow equal to an identity arrow is an isomorphism. -/
theorem isIso_of_arrow_eq_id {D : Type*} [Category D] {f : Arrow D} {Y : D}
    (h : f = Arrow.mk (𝟙 Y)) : IsIso f.hom := by
  subst h; exact inferInstanceAs (IsIso (𝟙 Y))

/-- Every 2-cell of `Pt` is invertible (the homotopy category of `Δ[0]` is trivial). -/
theorem pt_isIso_twoCell {A X : Pt} (P : ArrowObject A) (ψ : X ⟶ P.obj) :
    IsIso (P.twoCell ψ).hom := by
  have hs := subsingleton_of_isTerminal (isTerminal_sHom X A)
  have h := SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk
    (V := (SSet.truncation 2).obj (sHom X A))
    ⟨SSet.yonedaEquiv (P.counit ≫ eHomWhiskerRight SSet ψ A), rfl, rfl⟩
    (.id (SSet.yonedaEquiv ((isTerminal_sHom X A).from Δ[0]))) (@Subsingleton.elim _ (hs 1) _ _)
  exact isIso_of_arrow_eq_id (h.trans (congrArg Arrow.mk
    (SSet.Truncated.HomotopyCategory.homMk_id (V := (SSet.truncation 2).obj (sHom X A)) _)))

/-- Degenerate witness: the span `pt ← pt → pt` of the one-object simplicial category `Pt` (every
map an isofibration, every mapping space `Δ[0]`) is a module. -/
def ptModuleSpan : ModuleSpan (K := Pt) ⟨⟨⟩⟩ ⟨⟨⟩⟩ where
  obj := ⟨⟨⟩⟩
  q := pHom _ _
  p := pHom _ _
  isModule := ⟨⟨⟨⟨trivial⟩, pt_isCocartesianFibration _,
      fun _ PB _ _ _ _ _ => pt_isIso_twoCell PB _⟩,
    pt_isCartesianFibration _, fun _ PA _ _ _ _ _ => pt_isIso_twoCell PA _,
    fun _ _ _ _ _ => ⟨pt_isCartesianFibration _, pt_isCartesianFibration _,
      Subsingleton.elim _ _, fun _ PE _ _ _ _ _ => pt_isCartesianArrow _ PE _⟩⟩,
    fun _ _ => kanComplex_of_le_terminal (isTerminal_sHom _ _) _⟩

/-- Every cone in `Pt` is a simplicially enriched limit (all mapping spaces terminal). -/
theorem pt_isEnrichedLimit {J : Type} [Category.{0} J] {F : J ⥤ Pt} (c : Cone F) :
    IsEnrichedLimit c :=
  ⟨⟨⟨fun _ => pHom _ _, fun _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩⟩,
    fun x => ⟨⟨fun _ => (isTerminal_sHom x c.pt).from _,
      fun _ j => (isTerminal_sHom x (F.obj j)).hom_ext _ _,
      fun _ _ _ => (isTerminal_sHom x c.pt).hom_ext _ _⟩⟩⟩

/-- In `Pt` every fibred functor space `Fun_{A×B}(E, F)` is the whole mapping space. -/
theorem pt_twoSidedIsofibFunSpace_eq_top {A B : Pt} {c : BinaryFan A B} (hc : IsLimit c)
    (E F : Over c.pt) : twoSidedIsofibFunSpace hc E F = ⊤ := by
  ext n σ
  simp only [twoSidedIsofibFunSpace, SSet.Subcomplex.preimage_obj, Set.mem_preimage]
  refine iff_of_true ((SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
    ⟨SimplexCategory.isTerminalZero.from n.unop, ?_⟩) trivial
  exact @Subsingleton.elim _ (subsingleton_of_isTerminal (isTerminal_sHom _ _) n.unop.len) _ _

/-- Maps into a subcomplex of a terminal simplicial set are equal. -/
theorem hom_ext_of_le_terminal {T : SSet.{0}} (hT : IsTerminal T) {S : T.Subcomplex}
    {Z : SSet.{0}} (g g' : Z ⟶ (S : SSet.{0})) : g = g' :=
  (cancel_mono S.ι).1 (hT.hom_ext _ _)

/-- Degenerate case: in the one-object simplicial category `Pt`, the module `ptModuleSpan` is a
strong composite of the one-term sequence `(ptModuleSpan)`: its span is an (enriched) pullback
composite, the map lies over `A × B`, and every precomposition map of fibred functor spaces is an
equivalence (all of them are `Δ[0]`). Catches an equivalence clause that no span satisfies.
Catalogue: ht-def-strong-composite-of-a-compatible-sequence-of-modules. -/
theorem pt_isStrongComposite :
    IsStrongComposite (K := Pt) (P := ⟨⟨⟩⟩) (.cons .nil ptModuleSpan) (pHom _ _) (pHom _ _)
      ptModuleSpan (pHom _ _) := by
  refine ⟨?_, Subsingleton.elim _ _, Subsingleton.elim _ _, ?_⟩
  · have h := IsPullbackComposite.snoc (K := Pt) (Es := .nil) ptModuleSpan
      (π₁ := pHom ⟨⟨⟩⟩ ⟨⟨⟩⟩) (π₂ := pHom _ _) (Subsingleton.elim _ _) (.nil _)
      (pt_isEnrichedLimit _)
    convert h using 1 <;> exact Subsingleton.elim _ _
  · intro X Y F G L₁ L₂ Fs Gs H qF pF qG pG ℓ₁ ℓP ℓ₃ ℓ₁' ℓE ℓ₃' k _ _ _ _ _ _ _
    refine ⟨SSet.Subcomplex.lift (SSet.Subcomplex.ι _ ≫ eHomWhiskerRight SSet k H.obj)
      (le_top.trans (pt_twoSidedIsofibFunSpace_eq_top _ _ _).ge), SSet.Subcomplex.lift_ι _ _,
      ⟨SSet.Subcomplex.lift (SSet.Subcomplex.ι _ ≫ (isTerminal_sHom _ _).from _)
      (le_top.trans (pt_twoSidedIsofibFunSpace_eq_top _ _ _).ge), ?_, ?_⟩⟩
    · rw [hom_ext_of_le_terminal (isTerminal_sHom _ _) (_ ≫ _) (𝟙 _)]; exact ⟨Iso.refl _⟩
    · rw [hom_ext_of_le_terminal (isTerminal_sHom _ _) (_ ≫ _) (𝟙 _)]; exact ⟨Iso.refl _⟩

end Degenerate

section Rel

/-- Horizontal arrows of `Rel`, relations. -/
abbrev RelHor (a b : Type) : Type := a → b → Prop

/-- The composite relation of a compatible sequence of relations (equality when empty). -/
def pathRel {a : Type} : ∀ {b : Type}, HorPath RelHor a b → a → b → Prop
  | _, .nil => fun x y => x = y
  | _, @Quiver.Path.cons _ _ _ c _ P R => fun x z => ∃ y : (c : Type), pathRel P x y ∧ R y z

/-- The composite relation of a one-term sequence. -/
theorem pathRel_single {a b : Type} (R : RelHor a b) (x : a) (y : b) :
    pathRel (.cons .nil R : HorPath RelHor a b) x y ↔ R x y :=
  ⟨fun ⟨_, h, r⟩ => h ▸ r, fun r => ⟨x, rfl, r⟩⟩

/-- The composite relation of a concatenation. -/
theorem pathRel_comp {a b : Type} (P : HorPath RelHor a b) :
    ∀ {c : Type} (Q : HorPath RelHor b c) (x : a) (z : c),
      pathRel (P.comp Q) x z ↔ ∃ y : b, pathRel P x y ∧ pathRel Q y z
  | _, .nil, x, z => ⟨fun h => ⟨z, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩
  | _, @Quiver.Path.cons _ _ _ d _ Q R, x, z => by
    change (∃ w : (d : Type), pathRel (P.comp Q) x w ∧ R w z) ↔
      ∃ y : b, pathRel P x y ∧ ∃ w : (d : Type), pathRel Q y w ∧ R w z
    constructor
    · rintro ⟨w, h, r⟩
      obtain ⟨y, h₁, h₂⟩ := (pathRel_comp P Q x w).1 h
      exact ⟨y, h₁, w, h₂, r⟩
    · rintro ⟨y, h₁, w, h₂, r⟩
      exact ⟨w, (pathRel_comp P Q x w).2 ⟨y, h₁, h₂⟩, r⟩

/-- Cells of `Rel`. -/
abbrev RelCell {a b c d : Type} (P : HorPath RelHor a b) (f : a ⟶ c) (g : b ⟶ d)
    (F : RelHor c d) : Type :=
  PLift (∀ x y, pathRel P x y → F (f x) (g y))

/-- A row of cells of `Rel` carries composite relations to composite relations. -/
theorem rowPathRel_map : ∀ {a b c d : Type} {S : HorPath RelHor a b} {k : a ⟶ c} {l : b ⟶ d}
    {T : HorPath RelHor c d}, Row (Hor := RelHor) RelCell S k l T →
      ∀ x y, pathRel S x y → pathRel T (k x) (l y)
  | _, _, _, _, _, _, _, _, .nil _, x, y, h => by obtain rfl : x = y := h; rfl
  | _, _, _, _, _, _, _, _, @Row.snoc _ _ _ _ _ _ _ _ _ _ S P _ _ _ _ _ ρ α, x, y, h => by
    obtain ⟨m, h₁, h₂⟩ := (pathRel_comp S P x y).1 h
    exact ⟨_, rowPathRel_map ρ x m h₁, α.down m y h₂⟩

/-- Cells of `Rel` are thin. -/
theorem heq_of_type_eq {α β : Type} [Subsingleton β] (h : α = β) (a : α) (b : β) : HEq a b := by
  subst h; exact heq_of_eq (Subsingleton.elim _ _)

/-- The virtual double category `Rel` of types, functions and relations (nondegenerate: its
horizontal arrows are all relations and composition is relational composition). Catches laws
that only a thin or one-object structure satisfies. Catalogue: ht-def-virtual-double-category. -/
abbrev relVDC : VirtualDoubleCategory.{0} Type where
  Hor := RelHor
  Cell := RelCell
  comp γ ρ := ⟨fun x y h => γ.down _ _ (rowPathRel_map ρ x y h)⟩
  id F := ⟨fun x y h => (pathRel_single F x y).1 h⟩
  id_comp := fun {_ _ _ _ P F f g} _ => heq_of_type_eq
    (congrArg (fun Q => RelCell Q f g F) (Quiver.Path.nil_comp (V := HorQuiver RelHor) P)) _ _
  comp_id _ := heq_of_type_eq rfl _ _
  assoc := by intros; exact heq_of_type_eq rfl _ _

/-- Every compatible sequence of relations has its composite relation as a composite. -/
def relComposite {a b : Type} (Es : HorPath RelHor a b) : relVDC.Composite Es where
  obj := pathRel Es
  cell := ⟨fun _ _ h => h⟩
  isComposite := by
    intro x y x' y' S T H f g α
    refine ⟨⟨fun u v h => ?_⟩, heq_of_type_eq (congrArg (fun Q => relVDC.Cell ((S.comp Q).comp T)
      f g H) (Quiver.Path.nil_comp (V := HorQuiver RelHor) Es)) _ _, fun β _ => by cases β; rfl⟩
    obtain ⟨m, h₁, h₂⟩ := (pathRel_comp _ T u v).1 h
    obtain ⟨n, h₃, h₄⟩ := (pathRel_comp S _ u m).1 h₁
    refine α.down u v ((pathRel_comp _ T u v).2 ⟨m, (pathRel_comp S Es u m).2 ⟨n, h₃, ?_⟩, h₂⟩)
    exact (pathRel_single (pathRel Es) n m).1 h₄

/-- `Rel` is a virtual equipment (restrictions `E (fa x) (fb y)`, units `=`).
Catalogue: ht-def-virtual-equipment. -/
theorem relIsVirtualEquipment : relVDC.IsVirtualEquipment where
  restriction E fa fb := ⟨fun x y => E (fa x) (fb y),
    ⟨fun x y h => (pathRel_single (fun x y => E (fa x) (fb y)) x y).1 h⟩, by
      intro x y P f g α
      exact ⟨⟨fun u v h => α.down u v h⟩,
        heq_of_type_eq (congrArg (fun Q => RelCell Q (f ≫ fa) (g ≫ fb) E)
          (Quiver.Path.nil_comp (V := HorQuiver RelHor) P)) _ _, fun β _ => by cases β; rfl⟩⟩
  unit a := ⟨_, _, (relComposite (.nil : HorPath RelHor a a)).isComposite⟩

/-- In `Rel` a composite of `Es` is the composite relation (composites are unique). -/
theorem relComposite_obj_eq {a b : Type} {Es : HorPath RelHor a b} (c : relVDC.Composite Es) :
    c.obj = pathRel Es := by
  funext x y
  refine propext ⟨fun h => ?_, fun h => c.cell.down x y h⟩
  obtain ⟨β, -, -⟩ := c.isComposite .nil .nil (H := pathRel Es) (f := 𝟙 a) (g := 𝟙 b)
    ⟨fun u v h => by
      obtain ⟨_, rfl, h⟩ := (pathRel_comp .nil Es u v).1 h
      exact h⟩
  exact β.down x y ((pathRel_single c.obj x y).2 h)

/-- `<` on `ℕ`, a horizontal arrow `ℕ ⇸ ℕ` of `Rel`. -/
abbrev natLt : RelHor ℕ ℕ := fun m n => m < n

/-- The composite `(<) ⊗ (<)` of the two-term sequence of strict orders on `ℕ` in `Rel`.
Catalogue: ht-def-composite-tensor-product-of-profunctors-in-a-virtual-equipme. -/
def natLtComposite :
    relVDC.Composite (.cons (.cons .nil natLt) natLt : HorPath RelHor ℕ ℕ) :=
  relComposite _

/-- A tensor product computed: in `Rel`, `(<) ⊗ (<)` is the relation `m + 2 ≤ n` (whichever
composite `tensor` chooses, since composites in `Rel` are unique). Catches `⊗` returning a
horizontal arrow other than a composite of `E₁, E₂`.
Catalogue: ht-not-tensor-product-notation-for-profunctor-composition. -/
theorem rel_tensor_natLt :
    relVDC.tensor natLt natLt ⟨natLtComposite⟩ = fun m n : ℕ => m + 2 ≤ n := by
  show (Classical.choice _ : relVDC.Composite _).obj = _
  rw [relComposite_obj_eq]
  funext m n
  refine propext ⟨?_, fun h => ⟨m + 1, ⟨m, rfl, by omega⟩, by omega⟩⟩
  rintro ⟨k, ⟨j, hj, h₁⟩, h₂⟩
  change m = j at hj; change j < k at h₁; change k < n at h₂; omega

/-- The object `ℕ` of the horizontal bicategory data of `Rel` on its chosen composites (the
composite relations). Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
def relHorizontalNat :
    relVDC.HorizontalBicategoryData (fun _ => relComposite .nil) (fun _ _ => relComposite _) :=
  ⟨ℕ⟩

/-- A 2-cell `natLt ⟶ (≤)` of the horizontal bicategory data of `Rel` on `relHorizontalNat` (a
globular unary cell): the inclusion of `<` in `≤`. -/
def relHorizontalNat_twoCell :
    relVDC.GlobularCell (.cons .nil natLt : HorPath RelHor relHorizontalNat.as relHorizontalNat.as)
      (fun m n : ℕ => m ≤ n) :=
  ⟨fun x y h => Nat.le_of_lt ((pathRel_single natLt x y).1 h)⟩

/-- Direction and order of 1-cells, computed in `Rel` on the composite relations: a relation
`ℕ ⇸ Bool` is a 1-cell `⟨ℕ⟩ ⟶ ⟨Bool⟩`, and the composite of `R : ℕ ⇸ Bool` with `S : Bool ⇸ ℕ` is
the relational composite in path order (first `R`, then `S`): `m (R ≫ S) k ↔ ∃ b, R m b ∧ S b k`,
here `m = 0 ∧ k = 1`. Catches 1-cells or their composite taken in the other direction.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem rel_oneCell_comp_pathOrder :
    @CategoryStruct.comp (relVDC.HorizontalBicategoryData (fun _ => relComposite .nil)
        (fun _ _ => relComposite _)) _ ⟨ℕ⟩ ⟨Bool⟩ ⟨ℕ⟩
      (fun (n : ℕ) (b : Bool) => b = decide (n = 0)) (fun (b : Bool) (k : ℕ) => b = true ∧ k = 1) =
      fun (m k : ℕ) => m = 0 ∧ k = 1 := by
  funext m k
  refine propext ⟨?_, fun h => ⟨true, ⟨m, rfl, (decide_eq_true h.1).symm⟩, rfl, h.2⟩⟩
  rintro ⟨b, ⟨j, hj, hb⟩, hb', hk⟩
  change m = j at hj
  subst hj hb'
  exact ⟨of_decide_eq_true hb.symm, hk⟩

/-- At the edge of the printed domain (the nullary composite): in `Rel` on the composite
relations, the identity 1-cell of `⟨ℕ⟩` is equality, and composing it before the 1-cell `<` gives
`<` back (as relations, not only up to a 2-cell).
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
theorem rel_id_oneCell_comp_natLt :
    @CategoryStruct.comp (relVDC.HorizontalBicategoryData (fun _ => relComposite .nil)
        (fun _ _ => relComposite _)) _ ⟨ℕ⟩ ⟨ℕ⟩ ⟨ℕ⟩
      (@CategoryStruct.id (relVDC.HorizontalBicategoryData (fun _ => relComposite .nil)
        (fun _ _ => relComposite _)) _ ⟨ℕ⟩) (fun (m n : ℕ) => m < n) =
      fun (m n : ℕ) => m < n := by
  funext m n
  refine propext ⟨?_, fun h => ⟨m, ⟨m, rfl, rfl⟩, h⟩⟩
  rintro ⟨j, ⟨i, hi, hj⟩, h⟩
  change m = i at hi
  change i = j at hj
  subst hi hj
  exact h

end Rel

end VirtualEquipmentSanity

open CategoryTheory CategoryTheory.VirtualDoubleCategory

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Cosmos.VirtualEquipment

/-- Horizontal arrows of `Rel`: relations. -/
abbrev RelHor (a b : Type) : Type := a → b → Prop

/-- The composite relation of a compatible sequence of relations (equality when empty). -/
def pathRel {a : Type} : ∀ {b : Type}, HorPath RelHor a b → a → b → Prop
  | _, .nil => fun x y => x = y
  | _, @Quiver.Path.cons _ _ _ c _ P R => fun x z => ∃ y : (c : Type), pathRel P x y ∧ R y z

theorem pathRel_nil {a : Type} (x y : a) : pathRel (.nil : HorPath RelHor a a) x y ↔ x = y :=
  Iff.rfl

theorem pathRel_single {a b : Type} (R : RelHor a b) (x : a) (y : b) :
    pathRel (.cons .nil R : HorPath RelHor a b) x y ↔ R x y :=
  ⟨fun ⟨_, h, r⟩ => h ▸ r, fun r => ⟨x, rfl, r⟩⟩

/-- The composite relation of a concatenation is the composite of the composite relations. -/
theorem pathRel_comp {a b : Type} (P : HorPath RelHor a b) :
    ∀ {c : Type} (Q : HorPath RelHor b c) (x : a) (z : c),
      pathRel (P.comp Q) x z ↔ ∃ y : b, pathRel P x y ∧ pathRel Q y z
  | _, .nil, x, z => ⟨fun h => ⟨z, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩
  | _, @Quiver.Path.cons _ _ _ d _ Q R, x, z => by
    change (∃ w : (d : Type), pathRel (P.comp Q) x w ∧ R w z) ↔
      ∃ y : b, pathRel P x y ∧ ∃ w : (d : Type), pathRel Q y w ∧ R w z
    constructor
    · rintro ⟨w, h, r⟩
      obtain ⟨y, h₁, h₂⟩ := (pathRel_comp P Q x w).1 h
      exact ⟨y, h₁, w, h₂, r⟩
    · rintro ⟨y, h₁, w, h₂, r⟩
      exact ⟨w, (pathRel_comp P Q x w).2 ⟨y, h₁, h₂⟩, r⟩

/-- Cells of `Rel`: `P ⇒ F` over `f`, `g` holds when `pathRel P x y` implies `F (f x) (g y)`. -/
abbrev RelCell {a b c d : Type} (P : HorPath RelHor a b) (f : a ⟶ c) (g : b ⟶ d)
    (F : RelHor c d) : Type :=
  PLift (∀ x y, pathRel P x y → F (f x) (g y))

/-- A row of cells of `Rel` carries the composite relation of its sources into that of its
targets. -/
theorem Row.pathRel_map : ∀ {a b c d : Type} {S : HorPath RelHor a b} {k : a ⟶ c} {l : b ⟶ d}
    {T : HorPath RelHor c d}, Row (Hor := RelHor) RelCell S k l T →
      ∀ x y, pathRel S x y → pathRel T (k x) (l y)
  | _, _, _, _, _, _, _, _, .nil _, x, y, h => by obtain rfl : x = y := h; rfl
  | _, _, _, _, _, _, _, _, @Row.snoc _ _ _ _ _ _ _ _ _ _ S P _ _ _ _ _ ρ α, x, y, h => by
    obtain ⟨m, h₁, h₂⟩ := (pathRel_comp S P x y).1 h
    exact ⟨_, Row.pathRel_map ρ x m h₁, α.down m y h₂⟩

/-- Two cells of `Rel` with equal types are equal (cells are thin). -/
theorem heq_of_type_eq {α β : Type} [Subsingleton β] (h : α = β) (a : α) (b : β) : HEq a b := by
  subst h; exact heq_of_eq (Subsingleton.elim _ _)

/-- The virtual double category `Rel`: types, functions, relations; a cell `P ⇒ F` over `f`, `g`
is the implication `pathRel P x y → F (f x) (g y)`, composed by composing implications.
Catalogue: ht-def-virtual-double-category. -/
abbrev relVDC : VirtualDoubleCategory.{0} Type where
  Hor := RelHor
  Cell := RelCell
  comp γ ρ := ⟨fun x y h => γ.down _ _ (Row.pathRel_map ρ x y h)⟩
  id F := ⟨fun x y h => (pathRel_single F x y).1 h⟩
  id_comp := fun {_ _ _ _ P F f g} _ => heq_of_type_eq
    (congrArg (fun Q => RelCell Q f g F) (Quiver.Path.nil_comp (V := HorQuiver RelHor) P)) _ _
  comp_id _ := heq_of_type_eq rfl _ _
  assoc := by intros; exact heq_of_type_eq rfl _ _

/-- Every compatible sequence of relations has a composite in `Rel`: its composite relation, with
the identity implication as cocartesian cell. -/
def relComposite {a b : Type} (Es : HorPath RelHor a b) : relVDC.Composite Es where
  obj := pathRel Es
  cell := ⟨fun _ _ h => h⟩
  isComposite := by
    intro x y x' y' S T H f g α
    refine ⟨⟨fun u v h => ?_⟩, heq_of_type_eq (congrArg (fun Q => relVDC.Cell ((S.comp Q).comp T)
      f g H) (Quiver.Path.nil_comp (V := HorQuiver RelHor) Es)) _ _, fun β _ => by cases β; rfl⟩
    obtain ⟨m, h₁, h₂⟩ := (pathRel_comp _ T u v).1 h
    obtain ⟨n, h₃, h₄⟩ := (pathRel_comp S _ u m).1 h₁
    refine α.down u v ((pathRel_comp _ T u v).2 ⟨m, (pathRel_comp S Es u m).2 ⟨n, h₃, ?_⟩, h₂⟩)
    exact (pathRel_single (pathRel Es) n m).1 h₄

/-- `Rel` is a virtual equipment: the restriction of `E : a ⇸ b` along `fa`, `fb` is the relation
`E (fa x) (fb y)`, and the unit of `a` is equality.
Catalogue: ht-def-virtual-equipment. -/
theorem relIsVirtualEquipment : relVDC.IsVirtualEquipment where
  restriction E fa fb := ⟨fun x y => E (fa x) (fb y),
    ⟨fun x y h => (pathRel_single (fun x y => E (fa x) (fb y)) x y).1 h⟩, by
      intro x y P f g α
      exact ⟨⟨fun u v h => α.down u v h⟩,
        heq_of_type_eq (congrArg (fun Q => RelCell Q (f ≫ fa) (g ≫ fb) E)
          (Quiver.Path.nil_comp (V := HorQuiver RelHor) P)) _ _, fun β _ => by cases β; rfl⟩⟩
  unit a := ⟨_, _, (relComposite (.nil : HorPath RelHor a a)).isComposite⟩

/-- `<` on `ℕ`, as a horizontal arrow `ℕ ⇸ ℕ` of `Rel`. -/
abbrev natLt : RelHor ℕ ℕ := fun m n => m < n

/-- The composite `(<) ⊗ (<)` of the two-term sequence `ℕ ⇸ ℕ ⇸ ℕ` of strict orders in `Rel`: the
relation `∃ k, m < k ∧ k < n` with its cocartesian cell.
Catalogue: ht-def-composite-tensor-product-of-profunctors-in-a-virtual-equipme. -/
def natLtComposite :
    relVDC.Composite (.cons (.cons .nil natLt) natLt : HorPath RelHor ℕ ℕ) :=
  relComposite _

/-- The composite `(<) ⊗ (<)` is the relation `m + 2 ≤ n`. -/
theorem natLtComposite_obj (m n : ℕ) : natLtComposite.obj m n ↔ m + 2 ≤ n := by
  change (∃ k : ℕ, (∃ j : ℕ, m = j ∧ j < k) ∧ k < n) ↔ _
  constructor
  · rintro ⟨k, ⟨j, rfl, h₁⟩, h₂⟩; omega
  · intro h; exact ⟨m + 1, ⟨m, rfl, by omega⟩, by omega⟩

/-- The object `ℕ` of the horizontal bicategory of relations of `Rel`.
Catalogue: ht-con-horizontal-bicategories-contained-in-a-virtual-equipment. -/
def relHorizontalNat :
    relVDC.HorizontalBicategoryData (fun _ => relComposite .nil) (fun _ _ => relComposite _) :=
  ⟨ℕ⟩

/-- A 2-cell `natLt ⟶ ≤` of the horizontal bicategory of `Rel` (on the object
`relHorizontalNat`), a globular unary cell: the inclusion of `<` in `≤`. -/
def relHorizontalNat_twoCell :
    relVDC.GlobularCell (.cons .nil natLt : HorPath RelHor relHorizontalNat.as relHorizontalNat.as)
      (fun m n : ℕ => m ≤ n) :=
  ⟨fun x y h => Nat.le_of_lt ((pathRel_single natLt x y).1 h)⟩

section DiscreteModules

open MonoidalCategory Opposite Limits Simplicial SimplicialCategory HomotopicalAlgebra
  InfinityCosmos

abbrev cst (S : Type) : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj S

abbrev DSet : Type 1 := Type

instance : SimplicialCategory DSet where
  Hom X Y := cst (X ⟶ Y)
  id X := { app := fun _ => ↾fun _ => 𝟙 X }
  comp X Y Z := { app := fun _ => ↾fun p => p.1 ≫ p.2 }
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ := rfl
  homEquiv :=
    { toFun f := { app := fun _ => ↾fun _ => f }
      invFun g := g.app (op ⦋0⦌) PUnit.unit
      left_inv _ := rfl
      right_inv g := by
        ext n u
        exact (ConcreteCategory.congr_hom
          (g.naturality (SimplexCategory.isTerminalZero.from n.unop).op) PUnit.unit).symm }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := rfl

example (X Y : DSet) (f : X ⟶ Y) : (homEquiv' X Y f : X ⟶ Y) = f := rfl
example (X : DSet) {Y Z : DSet} (f : Y ⟶ Z) n (g : X ⟶ Y) :
    ((eHomWhiskerLeft SSet X f).app n (g : (sHom X Y).obj n) : X ⟶ Z) = g ≫ f := rfl
example {X Y : DSet} (f : X ⟶ Y) (Z : DSet) n (g : Y ⟶ Z) :
    ((eHomWhiskerRight SSet f Z).app n (g : (sHom Y Z).obj n) : X ⟶ Z) = f ≫ g := rfl

/-- Maps from a standard simplex to a constant simplicial set are constant. -/
theorem stdSimplex_const_app (n : SimplexCategory) {S : Type} (g : SSet.stdSimplex.obj n ⟶ cst S)
    (d : SimplexCategoryᵒᵖ) (σ : (SSet.stdSimplex.obj n).obj d) :
    g.app d σ = g.app (op n) (SSet.yonedaEquiv (𝟙 _)) := by
  have h : σ = (SSet.stdSimplex.obj n).map (SSet.stdSimplex.objEquiv σ).op
      (SSet.yonedaEquiv (𝟙 _)) := by
    rw [SSet.yonedaEquiv_naturality, Category.comp_id,
      SSet.yonedaEquiv_map, Equiv.symm_apply_apply]
  rw [h]
  exact ConcreteCategory.congr_hom (g.naturality (SSet.stdSimplex.objEquiv σ).op) _

/-- The value of a map `Δ[n] ⟶ cst S`. -/
noncomputable abbrev cstVal {n : SimplexCategory} {S : Type}
    (g : SSet.stdSimplex.obj n ⟶ cst S) : S :=
  g.app (op n) (SSet.yonedaEquiv (𝟙 _))

theorem cstVal_comp {m n : SimplexCategory} {S : Type}
    (f : SSet.stdSimplex.obj m ⟶ SSet.stdSimplex.obj n)
    (g : SSet.stdSimplex.obj n ⟶ cst S) : cstVal (f ≫ g) = cstVal g :=
  stdSimplex_const_app n g _ _

/-- Maps from the horn `Λ[2, i]` to a constant simplicial set are constant. -/
theorem horn_const_app {i : Fin 3} {S : Type} (g : (Λ[2, i] : SSet.{0}) ⟶ cst S) :
    ∃ s : S, ∀ d (u : (Λ[2, i] : SSet.{0}).obj d), g.app d u = s := by
  have hc := SSet.horn.IsCompatible.of_hom g
  rw [SSet.horn.isCompatible_iff] at hc
  have hv : ∀ (j k : Fin 3) (hj : j ≠ i) (hk : k ≠ i),
      cstVal (SSet.horn.ι i j hj ≫ g) = cstVal (SSet.horn.ι i k hk ≫ g) := by
    intro j k hj hk
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · have := congrArg cstVal (hc j k hj hk hjk)
      rwa [cstVal_comp, cstVal_comp] at this
    · rfl
    · have := congrArg cstVal (hc k j hk hj hjk)
      rwa [cstVal_comp, cstVal_comp, eq_comm] at this
  let j₀ := i.succAbove 0
  have hj₀ : j₀ ≠ i := Fin.succAbove_ne i 0
  refine ⟨cstVal (SSet.horn.ι i j₀ hj₀ ≫ g), fun d u => ?_⟩
  let K : (Λ[2, i] : SSet.{0}) ⟶ cst S :=
    { app := fun _ => ↾fun _ => cstVal (SSet.horn.ι i j₀ hj₀ ≫ g) }
  have hK : g = K := by
    refine SSet.horn.hom_ext' fun j hj => ?_
    ext d σ
    exact (stdSimplex_const_app _ (SSet.horn.ι i j hj ≫ g) d σ).trans (hv j j₀ hj hj₀)
  rw [hK]
  rfl

/-- A subcomplex of a constant simplicial set is a Kan complex. -/
theorem kanComplex_subcomplex {T : Type} (Z : (cst T).Subcomplex) :
    SSet.KanComplex (Z : SSet.{0}) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  have hj₀ : i.succAbove 0 ≠ i := Fin.succAbove_ne i 0
  have key : ∀ j (hj : j ≠ i), cstVal (f j hj ≫ Z.ι) = cstVal (f _ hj₀ ≫ Z.ι) := by
    intro j hj
    cases n with
    | zero =>
      have : j = i.succAbove 0 := by
        rw [Fin.ext_iff]; rw [ne_eq, Fin.ext_iff] at hj hj₀; omega
      subst this; rfl
    | succ n =>
      rw [SSet.horn.isCompatible_iff] at hf
      rcases lt_trichotomy j (i.succAbove 0) with h | h | h
      · have := congrArg (fun g => cstVal (g ≫ Z.ι)) (hf j _ hj hj₀ h)
        simp only [Category.assoc, cstVal_comp] at this
        exact this
      · subst h; rfl
      · have := congrArg (fun g => cstVal (g ≫ Z.ι)) (hf _ j hj₀ hj h)
        simp only [Category.assoc, cstVal_comp] at this
        exact this.symm
  let z := (f _ hj₀).app (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 _))
  let zd : ∀ d : SimplexCategoryᵒᵖ, (Z : SSet.{0}).obj d := fun d =>
    (Z : SSet.{0}).map (SimplexCategory.const d.unop ⦋n⦌ 0).op z
  refine ⟨{ app := fun d => ↾fun _ => zd d, naturality := ?_ }, fun j hj => ?_⟩
  · intros; rfl
  · ext d σ
    apply Subtype.ext
    exact ((stdSimplex_const_app _ (f j hj ≫ Z.ι) d σ).trans (key j hj)).symm

variable {U : SSet.{0}} {A : DSet}

/-- The functor `P.obj ⟶ A` named by a simplex `u` of `U` under the counit. -/
abbrev cu (P : Cotensor U A) {d : SimplexCategoryᵒᵖ} (u : U.obj d) : P.obj ⟶ A :=
  P.counit.app d u

theorem cotensor_ext (P : Cotensor U A) {t t' : P.obj}
    (h : ∀ d (u : U.obj d), cu P u t = cu P u t') : t = t' := by
  have := P.isIso_comparison (PUnit : DSet)
  have hb := (isIso_iff_bijective ((cotensorComparison SSet P.counit (PUnit : DSet)).app
    (op ⦋0⦌))).1 inferInstance
  have := hb.1 (a₁ := (↾fun _ => t : (PUnit : DSet) ⟶ P.obj)) (a₂ := ↾fun _ => t') (by
    apply Functor.functorHom_ext
    intro d f
    apply ConcreteCategory.hom_ext
    intro u
    change ((↾fun _ => t) ≫ cu P u : (PUnit : DSet) ⟶ A) = (↾fun _ => t') ≫ cu P u
    ext x
    exact h d u)
  exact ConcreteCategory.congr_hom this PUnit.unit

theorem cotensor_surj (P : Cotensor U A) (a : A) :
    ∃ t : P.obj, ∀ d (u : U.obj d), cu P u t = a := by
  have := P.isIso_comparison (PUnit : DSet)
  have hb := (isIso_iff_bijective ((cotensorComparison SSet P.counit (PUnit : DSet)).app
    (op ⦋0⦌))).1 inferInstance
  obtain ⟨φ, hφ⟩ := hb.2 ⟨fun d f => ↾fun _ => (↾fun _ => a : (PUnit : DSet) ⟶ A),
    fun _ _ => rfl⟩
  refine ⟨(show (PUnit : DSet) ⟶ P.obj from φ) PUnit.unit, fun d u => ?_⟩
  have h1 := congr_arg
    (fun ψ => Functor.HomObj.app ψ d (SimplexCategory.isTerminalZero.from d.unop).op) hφ
  exact ConcreteCategory.congr_hom (ConcreteCategory.congr_hom h1 u) PUnit.unit

/-- `U` is connected: maps from `U` to constant simplicial sets are constant. -/
def Conn (U : SSet.{0}) : Prop :=
  ∀ (S : Type) (g : U ⟶ cst S), ∃ s : S, ∀ d (u : U.obj d), g.app d u = s

theorem conn_stdSimplex (n : SimplexCategory) : Conn (SSet.stdSimplex.obj n) :=
  fun _ g => ⟨cstVal g, stdSimplex_const_app n g⟩

theorem conn_horn (i : Fin 3) : Conn (Λ[2, i] : SSet.{0}) :=
  fun _ g => horn_const_app g

theorem cotensor_bijective (P : Cotensor U A) (hU : Conn U) {d₀ : SimplexCategoryᵒᵖ}
    (u₀ : U.obj d₀) : Function.Bijective (cu P u₀) := by
  obtain ⟨s, hs⟩ := hU _ P.counit
  refine ⟨fun t t' h => cotensor_ext P fun d u => ?_, fun a => ?_⟩
  · have e1 : cu P u = cu P u₀ := (hs d u).trans (hs d₀ u₀).symm
    rw [e1]; exact h
  · obtain ⟨t, ht⟩ := cotensor_surj P a
    exact ⟨t, ht d₀ u₀⟩

theorem isIso_of_isRestriction {W : SSet.{0}} {i : U ⟶ W} {AW : Cotensor W A}
    {AU : Cotensor U A} {r : AW.obj ⟶ AU.obj} (h : IsRestriction i AW AU r) (hU : Conn U)
    (hW : Conn W) {d₀ : SimplexCategoryᵒᵖ} (u₀ : U.obj d₀) : IsIso r := by
  have e : ∀ x, cu AW (i.app d₀ u₀) x = cu AU u₀ (r x) := fun x =>
    ConcreteCategory.congr_hom (ConcreteCategory.congr_hom (NatTrans.congr_app h d₀) u₀) x
  have hW' := cotensor_bijective AW hW (i.app d₀ u₀)
  have hU' := cotensor_bijective AU hU u₀
  refine (isIso_iff_bijective (X := AW.obj) (Y := AU.obj) r).2 ⟨fun x y hxy => hW'.1 ?_,
    fun z => ?_⟩
  · rw [e, e, hxy]
  · obtain ⟨x, hx⟩ := hW'.2 (cu AU u₀ z)
    exact ⟨x, hU'.1 ((e x).symm.trans hx)⟩

theorem ev_eq (P : ArrowObject A) (i : Fin 2) :
    P.ev i = cu P (SSet.stdSimplex.obj₀Equiv.symm i) := rfl

/-- Every functor between discrete ∞-categories (sets) is an isofibration. -/
instance : CategoryWithFibrations DSet := ⟨⊤⟩

instance {X Y : DSet} (f : X ⟶ Y) : Fibration f := ⟨trivial⟩

theorem isTrivialFibration_of_isIso {Q₁ Q₂ : DSet} (m : Q₁ ⟶ Q₂) [IsIso m] :
    IsTrivialFibration m := by
  refine ⟨inferInstance, fun X => ⟨eHomWhiskerLeft SSet X (inv m), ?_, ?_⟩⟩
  · rw [← eHomWhiskerLeft_comp, IsIso.hom_inv_id, eHomWhiskerLeft_id]; exact ⟨Iso.refl _⟩
  · rw [← eHomWhiskerLeft_comp, IsIso.inv_hom_id, eHomWhiskerLeft_id]; exact ⟨Iso.refl _⟩

/-- The Leibniz map of a horn inclusion against any functor of sets, pulled back, is invertible,
once the restrictions along the horn are. -/
theorem isIso_leibniz {E₂ EΛ B₂ BΛ L P X Q₁ Q₂ : DSet} {r : E₂ ⟶ EΛ} {s : B₂ ⟶ BΛ}
    {q : EΛ ⟶ BΛ} {a : L ⟶ EΛ} {b : L ⟶ B₂} (hpb : IsPullback a b q s) {ℓ : E₂ ⟶ L}
    (hℓ : ℓ ≫ a = r) [IsIso r] [IsIso s] (e : EΛ ⟶ P) (ψ : X ⟶ P) {u₁ : Q₁ ⟶ X}
    {v₁ : Q₁ ⟶ E₂} {u₂ : Q₂ ⟶ X} {v₂ : Q₂ ⟶ L} {m : Q₁ ⟶ Q₂}
    (h₁ : IsPullback u₁ v₁ ψ (r ≫ e)) (h₂ : IsPullback u₂ v₂ ψ (a ≫ e)) (hm₁ : m ≫ u₂ = u₁)
    (hm₂ : m ≫ v₂ = v₁ ≫ ℓ) : IsIso m := by
  have := hpb.isIso_fst_of_isIso
  have hℓ' : ℓ = r ≫ inv a := by rw [← hℓ, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have : IsIso ℓ := by rw [hℓ']; infer_instance
  have h₁' : IsPullback u₁ (v₁ ≫ ℓ) ψ (a ≫ e) :=
    h₁.of_iso (Iso.refl _) (Iso.refl _) (asIso ℓ) (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp [← hℓ])
  have hm : m = (h₁'.isoIsPullback _ _ h₂).hom :=
    h₂.hom_ext (by simp [hm₁]) (by simp [hm₂])
  rw [hm]; infer_instance

/-- The vertex of `Λ[2, i]` used to test restrictions. -/
noncomputable abbrev hornSimplex (i : Fin 3) (j : Fin 3) (hj : j ≠ i) :
    (Λ[2, i] : SSet.{0}).obj (op ⦋1⦌) :=
  (SSet.horn.ι i j hj).app _ (SSet.yonedaEquiv (𝟙 _))

/-- Every arrow is cartesian for every functor of sets. -/
theorem isCartesianArrow {E B X : DSet} (p : E ⟶ B) (P : ArrowObject E) (ψ : X ⟶ P.obj) :
    IsCartesianArrow p P ψ := by
  refine ⟨inferInstance, fun D Q₁ Q₂ u₁ v₁ u₂ v₂ m h₁ h₂ hm₁ hm₂ => ?_⟩
  have := isIso_of_isRestriction D.hr (conn_horn 2) (conn_stdSimplex _)
    (hornSimplex 2 0 (by decide))
  have := isIso_of_isRestriction D.hs (conn_horn 2) (conn_stdSimplex _)
    (hornSimplex 2 0 (by decide))
  have := isIso_leibniz D.isPullback D.ℓ_a D.e ψ h₁ h₂ hm₁ hm₂
  exact isTrivialFibration_of_isIso m

/-- Every arrow is cocartesian for every functor of sets. -/
theorem isCocartesianArrow {E B X : DSet} (p : E ⟶ B) (P : ArrowObject E) (ψ : X ⟶ P.obj) :
    IsCocartesianArrow p P ψ := by
  refine ⟨inferInstance, fun D Q₁ Q₂ u₁ v₁ u₂ v₂ m h₁ h₂ hm₁ hm₂ => ?_⟩
  have := isIso_of_isRestriction D.hr (conn_horn 0) (conn_stdSimplex _)
    (hornSimplex 0 1 (by decide))
  have := isIso_of_isRestriction D.hs (conn_horn 0) (conn_stdSimplex _)
    (hornSimplex 0 1 (by decide))
  have := isIso_leibniz D.isPullback D.ℓ_a D.e ψ h₁ h₂ hm₁ hm₂
  exact isTrivialFibration_of_isIso m

theorem ev_eq_dom (P : ArrowObject A) (i : Fin 2) : P.ev i = P.dom := by
  obtain ⟨s, hs⟩ := conn_stdSimplex ⦋1⦌ _ P.counit
  exact (hs _ _).trans (hs _ _).symm

instance (P : ArrowObject A) (i : Fin 2) : IsIso (P.ev i) :=
  (isIso_iff_bijective (X := P.obj) (Y := A) _).2 (cotensor_bijective P (conn_stdSimplex _) _)

theorem comma_cod {A' B' D E : DSet} {P : ArrowObject A'} {f : B' ⟶ A'} {g : D ⟶ A'}
    {φ : E ⟶ P.obj} {q₁ : E ⟶ D} {q₀ : E ⟶ B'} (h : IsComma P f g φ q₁ q₀) :
    φ ≫ P.cod = q₁ ≫ g :=
  congrArg (fun t => (t.app (op ⦋0⦌) (𝟙 E : E ⟶ E)).1) (h E).w

theorem comma_dom {A' B' D E : DSet} {P : ArrowObject A'} {f : B' ⟶ A'} {g : D ⟶ A'}
    {φ : E ⟶ P.obj} {q₁ : E ⟶ D} {q₀ : E ⟶ B'} (h : IsComma P f g φ q₁ q₀) :
    φ ≫ P.dom = q₀ ≫ f :=
  congrArg (fun t => (t.app (op ⦋0⦌) (𝟙 E : E ⟶ E)).2) (h E).w

/-- Every functor of sets is a cartesian fibration. -/
theorem isCartesianFibration {E B : DSet} (p : E ⟶ B) : IsCartesianFibration p := by
  refine ⟨inferInstance, fun R X β => ⟨β ≫ R.q₁ ≫ inv R.arrE.cod, isCartesianArrow _ _ _, ?_, ?_⟩⟩
  · rw [← cancel_mono R.arrB.cod]
    have hc := comma_cod R.isRightRepresentation
    simp only [Category.assoc, ← R.cod_comm, IsIso.inv_hom_id_assoc]
    rw [hc]
  · simp

/-- Every functor of sets is a cocartesian fibration. -/
theorem isCocartesianFibration {E B : DSet} (p : E ⟶ B) : IsCocartesianFibration p := by
  refine ⟨inferInstance, fun L X β => ⟨β ≫ L.q₀ ≫ inv L.arrE.dom, isCocartesianArrow _ _ _, ?_,
    ?_⟩⟩
  · rw [← cancel_mono L.arrB.dom]
    have hc := comma_dom L.isLeftRepresentation
    simp only [Category.assoc, ← L.dom_comm, IsIso.inv_hom_id_assoc]
    rw [hc]
  · simp

/-- An arrow equal to an identity arrow is an isomorphism. -/
theorem isIso_of_arrow_eq_id {D : Type*} [Category D] {f : Arrow D} {Y : D}
    (h : f = Arrow.mk (𝟙 Y)) : IsIso f.hom := by
  subst h; exact inferInstanceAs (IsIso (𝟙 Y))

/-- Every 2-cell between functors of sets is invertible (it is an identity). -/
theorem isIso_twoCell {X : DSet} (P : ArrowObject A) (ψ : X ⟶ P.obj) :
    IsIso (P.twoCell ψ).hom := by
  let e : (sHom X A) _⦋1⦌ := SSet.yonedaEquiv (P.counit ≫ eHomWhiskerRight SSet ψ A)
  have h := SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk
    (V := (SSet.truncation 2).obj (sHom X A)) ⟨e, rfl, rfl⟩ (.id (e : (sHom X A) _⦋0⦌)) rfl
  exact isIso_of_arrow_eq_id (h.trans (congrArg Arrow.mk
    (SSet.Truncated.HomotopyCategory.homMk_id (V := (SSet.truncation 2).obj (sHom X A)) _)))

/-- Every span `A ←q– E –p→ B` of sets is a module from `A` to `B` between discrete ∞-categories:
both legs are (co)cartesian fibrations, all 2-cells are identities, and every functor space over
`A × B` is a Kan complex (a subcomplex of a constant simplicial set). -/
theorem isModule_span {A B E : DSet} {c : BinaryFan A B} (hc : IsLimit c) (q : E ⟶ A)
    (p : E ⟶ B) : IsModule hc q p := by
  refine ⟨⟨⟨(inferInstance : Fibration _), isCocartesianFibration q,
    fun _ PB _ _ _ _ _ => isIso_twoCell PB _⟩,
    isCartesianFibration p, fun _ PA _ _ _ _ _ => isIso_twoCell PA _,
    fun L χ _ _ h => ⟨isCartesianFibration _, isCartesianFibration _, ?_,
      fun _ PE _ _ _ _ _ => isCartesianArrow _ PE _⟩⟩, fun _ _ => kanComplex_subcomplex _⟩
  rw [Category.comp_id, Category.assoc, h]

/-- The total set `{(m, n) | m < n}` of the span of `<` on `ℕ`. -/
abbrev NatLtTotal : DSet := {x : ℕ × ℕ // x.1 < x.2}

/-- The module `ℕ ←π₁– {(m, n) | m < n} –π₂→ ℕ` of discrete ∞-categories (sets with discrete
mapping spaces, every function an isofibration): the two-sided discrete fibration of the relation
`<`, whose legs are not isomorphisms (cf. `natLt` in `Rel`).
Catalogue: ht-def-strong-composite-of-a-compatible-sequence-of-modules. -/
def natLtModuleSpan : ModuleSpan (K := DSet) (ℕ : DSet) (ℕ : DSet) where
  obj := NatLtTotal
  q := ↾fun x => x.1.1
  p := ↾fun x => x.1.2
  isModule := isModule_span _ _ _

end DiscreteModules

end HT.Witnesses.AlgebraicTopology.Quasicategory.Cosmos.VirtualEquipment
