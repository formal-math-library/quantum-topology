import Canon.AlgebraicTopology.Quasicategory.Algebra.Monoidal
import Canon.AlgebraicTopology.Quasicategory.Operad.MonoidalStructure
/-!
# Algebra objects

Right-lax and left-lax monoidal functors between monoidal infinity-categories over `N(Δᵒᵖ)`, and the
associative algebras as the right-lax functors out of the point. The file also has the category
`Δ+`, the monoidal infinity-category of endofunctors, reversed and opposite monoidal
infinity-categories, and the diagram of the cartesian structure.
-/

universe u

namespace CategoryTheory

/-- The objects of `Δ+`: `bare n = [n] = (0 → ⋯ → n)` and
`plusPt n = [n]+ = (0 → ⋯ → n → +)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.4.1.
Catalogue: ht-con-the-category. -/
inductive DeltaPlus : Type
  /-- The ordered set `0 → ⋯ → n`. -/
  | bare (n : ℕ)
  /-- The ordered set `0 → ⋯ → n → +`. -/
  | plusPt (n : ℕ)

namespace DeltaPlus

/-- The morphisms of `Δ+` as functors of posets (`[n]+ = WithTop (Fin (n + 1))`, `+ = ⊤`): all
`[n] → [m]`; `[n] → [m]+` whose image misses `+`; `[n]+ → [m]+` with `+` the preimage of `+`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.4.1.
Catalogue: ht-con-the-category. -/
abbrev Hom : DeltaPlus → DeltaPlus → Type
  | bare n, bare m => Fin (n + 1) →o Fin (m + 1)
  | bare n, plusPt m => {f : Fin (n + 1) →o WithTop (Fin (m + 1)) // ∀ i, f i ≠ ⊤}
  | plusPt n, plusPt m =>
      {f : WithTop (Fin (n + 1)) →o WithTop (Fin (m + 1)) // ∀ x, f x = ⊤ ↔ x = ⊤}
  | plusPt _, bare _ => PEmpty

/-- Composition of functors in `Δ+`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.4.1.
Catalogue: ht-con-the-category. -/
def comp : {a b c : DeltaPlus} → Hom a b → Hom b c → Hom a c
  | bare _, bare _, bare _, f, g => OrderHom.comp g f
  | bare _, bare _, plusPt _, f, g => Subtype.mk (OrderHom.comp g.1 f) fun i => g.2 (f i)
  | bare _, plusPt _, plusPt _, f, g =>
      Subtype.mk (OrderHom.comp g.1 f.1) fun i h => f.2 i ((g.2 _).1 h)
  | plusPt _, plusPt _, plusPt _, f, g =>
      Subtype.mk (OrderHom.comp g.1 f.1) fun x => (g.2 _).trans (f.2 x)
  | plusPt _, bare _, _, f, _ => PEmpty.elim f
  | bare _, plusPt _, bare _, _, g => PEmpty.elim g
  | plusPt _, plusPt _, bare _, _, g => PEmpty.elim g

/-- `Δ+`, a 1-full subcategory of ordinary categories (GR's `1-Cat^ordn`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.4.1.
Catalogue: ht-con-the-category. -/
instance : Category DeltaPlus where
  Hom := Hom
  id
    | bare _ => OrderHom.id
    | plusPt _ => Subtype.mk OrderHom.id fun _ => Iff.rfl
  comp := comp
  id_comp {a b} f := by cases a <;> cases b <;> first | rfl | exact PEmpty.elim f
  comp_id {a b} f := by cases a <;> cases b <;> first | rfl | exact PEmpty.elim f
  assoc {a b c d} f g h := by
    cases a <;> cases b <;> cases c <;> cases d <;>
      first | rfl | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h

end DeltaPlus

end CategoryTheory

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

variable {X X₀ X₁ Y₀ Y₁ : SSet.{u}}

/-- `N(revᵒᵖ) : N(Δᵒᵖ) ⟶ N(Δᵒᵖ)`, the nerve of GR's involution `rev` of `Δ`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.1.4, unnumbered.
Catalogue: ht-con-the-1-category-of-monoidal-1-categories-with-opposite-and-re. -/
def deltaOpRev : deltaOpNerve.{u} ⟶ deltaOpNerve.{u} :=
  uliftFunctor.map (nerveMap SimplexCategory.rev.op)

/-- `A^rev-mult`: `A⊗ ∘ revᵒᵖ`, unstraightened as the pullback of `q` along the involution
`N(revᵒᵖ)`, i.e. `q ≫ N(revᵒᵖ)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.1.4, unnumbered.
Catalogue: ht-con-the-1-category-of-monoidal-1-categories-with-opposite-and-re. -/
def monoidalRev (q : X ⟶ deltaOpNerve.{u}) : X ⟶ deltaOpNerve.{u} := q ≫ deltaOpRev

/-- `A^op`: `ᵒᵖ ∘ A⊗`, presented by its Cartesian fibration
`qᵒᵖ : Xᵒᵖ ⟶ N(Δᵒᵖ)ᵒᵖ`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.1.4, unnumbered.
Catalogue: ht-con-the-1-category-of-monoidal-1-categories-with-opposite-and-re. -/
def monoidalOpposite (q : X ⟶ deltaOpNerve.{u}) : X.op ⟶ deltaOpNerve.{u}.op := opFunctor.map q

/-- `Funct(C, C)` with `F ⊗ G = F ∘ G` (`μ = β ≫ comp`) and unit `id_C`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.1.5, example.
See more: Lurie, Higher Algebra, p. 451, prose (chapter introduction).
See more: Lurie, Higher Algebra, §4.1, unnumbered (opening paragraph).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.1.5–3.1.6.
Catalogue: ht-con-monoidal-category-of-endofunctors. -/
instance endMonObj (C : SSet.{u}) : MonObj ((ihom C).obj C) where
  one := MonoidalClosed.id C
  mul := (β_ _ _).hom ≫ MonoidalClosed.comp C C C
  one_mul := by
    have hR := ((Iso.inv_comp_eq _).1 (MonoidalClosed.comp_id C C)).trans (Category.comp_id _)
    rw [BraidedCategory.braiding_naturality_left_assoc, hR, braiding_rightUnitor]
  mul_one := by
    have hL := ((Iso.inv_comp_eq _).1 (MonoidalClosed.id_comp C C)).trans (Category.comp_id _)
    rw [BraidedCategory.braiding_naturality_right_assoc, hL, braiding_leftUnitor]
  mul_assoc := by
    have key : ∀ E : SSet.{u}, (β_ E E).hom ▷ E ≫ (β_ (E ⊗ E) E).hom ≫ (α_ E E E).inv =
        (α_ E E E).hom ≫ E ◁ (β_ E E).hom ≫ (β_ E (E ⊗ E)).hom := by
      intro E
      ext n ⟨⟨a, b⟩, c⟩ <;> rfl
    rw [comp_whiskerRight, Category.assoc, BraidedCategory.braiding_naturality_left_assoc,
      ← MonoidalClosed.assoc C C C C, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      BraidedCategory.braiding_naturality_right_assoc, reassoc_of% (key _)]

/-- An edge of `N(Δᵒᵖ)` *of the form (3.1)*: the opposite of `[1] → [n]`,
`0 ↦ i, 1 ↦ i + 1`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.2.5, unnumbered.
See more: Groth, A short course on ∞-categories, Definition 4.22.
See more: Groth, A short course on ∞-categories, §4.3, prose, p. 55.
Catalogue: ht-def-algebra-object. -/
def IsSegalDeltaOpEdge (e : deltaOpNerve.{u} _⦋1⦌) : Prop :=
  ∃ (n : ℕ) (i : Fin n), e = ULift.up (ComposableArrows.mk₁ (SimplexCategory.mkOfSucc i).op)

/-- A *right-lax monoidal functor*: a functor over `N(Δᵒᵖ)` carrying coCartesian edges over the
maps (3.1) to coCartesian edges (GR 3.2.2).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.2.5, unnumbered.
See more: Groth, A short course on ∞-categories, Definition 4.22.
See more: Groth, A short course on ∞-categories, §4.3, prose, p. 55.
Catalogue: ht-def-algebra-object. -/
def IsRightLaxMonoidalFunctor (q₀ : X₀ ⟶ deltaOpNerve.{u}) (q₁ : X₁ ⟶ deltaOpNerve.{u})
    (F : X₀ ⟶ X₁) : Prop :=
  F ≫ q₁ = q₀ ∧ PreservesCocartesianEdgesOver IsSegalDeltaOpEdge q₀ q₁ F

/-- An *associative algebra* in `A⊗`: a right-lax monoidal functor
`N(Δᵒᵖ) = ∗^{⊗,Δᵒᵖ} ⟶ X`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.2.5, unnumbered.
See more: Groth, A short course on ∞-categories, Definition 4.22.
See more: Groth, A short course on ∞-categories, §4.3, prose, p. 55.
Catalogue: ht-def-algebra-object. -/
def IsAssocAlgebraObject (q : X ⟶ deltaOpNerve.{u}) (A : deltaOpNerve.{u} ⟶ X) : Prop :=
  IsRightLaxMonoidalFunctor (𝟙 _) q A

/-- `AssocAlg(A)`: the full subcategory of `Fun_{N(Δᵒᵖ)}(N(Δᵒᵖ), X)` on the algebras.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.2.5, unnumbered.
See more: Groth, A short course on ∞-categories, Definition 4.22.
See more: Groth, A short course on ∞-categories, §4.3, prose, p. 55.
Catalogue: ht-def-algebra-object. -/
def assocAlg (q : X ⟶ deltaOpNerve.{u}) :
    (relativeFunctorSpace (𝟙 deltaOpNerve.{u}) q).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v => IsAssocAlgebraObject q (relativeFunctorSpace.toHom v)

/-- `oblv^Assoc`: evaluation at `[1] ∈ Δᵒᵖ` (its image lies in the fibre `A = X_[1]`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.2.5, unnumbered.
See more: Groth, A short course on ∞-categories, Definition 4.22.
See more: Groth, A short course on ∞-categories, §4.3, prose, p. 55.
Catalogue: ht-def-algebra-object. -/
def assocAlgOblv (q : X ⟶ deltaOpNerve.{u}) : (assocAlg q).toSSet ⟶ X :=
  (assocAlg q).ι ≫ pullback.fst _ _ ≫
    lift (const (ULift.up (ComposableArrows.mk₀ (op ⦋1⦌)))) (𝟙 _) ≫ (ihom.ev _).app X

/-- A *left-lax monoidal functor* `F` between Cartesian presentations `p₀, p₁` over
`N(Δᵒᵖ)ᵒᵖ`: `Fᵒᵖ` is right-lax between the opposite monoidal categories
`p₀ᵒᵖ, p₁ᵒᵖ`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.2.3, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.2.3.
Catalogue: ht-def-oplax-monoidal-functor. -/
def IsLeftLaxMonoidalFunctor (p₀ : Y₀ ⟶ deltaOpNerve.{u}.op)
    (p₁ : Y₁ ⟶ deltaOpNerve.{u}.op) (F : Y₀ ⟶ Y₁) : Prop :=
  IsRightLaxMonoidalFunctor (opFunctor.map p₀ ≫ opFunctorCompOpFunctorIso.hom.app _)
    (opFunctor.map p₁ ≫ opFunctorCompOpFunctorIso.hom.app _) (opFunctor.map F)

/-- GR's auxiliary diagram (3.4) `Fin∗ᵒᵖ → SSet`,
`(∗ ∈ I) ↦ Funct(I, C) ×_{Funct({∗}, C)} {t}`
(`t` a final vertex of `C`: `C.IsHomTerminal t`), contravariant by precomposition.
Not claimed: that `C` has finite products; that hypothesis is needed only for (3.5).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.3.3 (auxiliary; the
printed notion is the Cartesian symmetric monoidal structure on `C`).
See more: Groth, A short course on ∞-categories, Examples 4.15(iv).
See more: Lurie, Higher Algebra, Construction 2.4.1.4.
Catalogue: ht-con-cartesian-monoidal-category. -/
def cartesianDiagram (C : SSet.{u}) (t : C _⦋0⦌) (_ht : C.IsHomTerminal t) :
    FinPointedᵒᵖ ⥤ SSet.{u} where
  obj I :=
    { obj k := {x : Option (Fin (I.unop : ℕ)) → C.obj k //
        x none = C.map (SimplexCategory.isTerminalZero.from k.unop).op t}
      map {k k'} θ := ↾fun x => ⟨fun i => C.map θ (x.1 i), by
        dsimp only; rw [x.2, ← Functor.map_comp_apply]
        exact congrArg (fun f => C.map f t)
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))⟩
      map_id k := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (funext fun i =>
        C.map_id_apply _ (x.1 i))
      map_comp f g := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (funext fun i =>
        C.map_comp_apply f g (x.1 i)) }
  map α :=
    { app k := ↾fun x => ⟨fun i => x.1 (α.unop.hom.toFun i), by
        dsimp only; rw [show α.unop.hom.toFun none = none from α.unop.hom.map_point]; exact x.2⟩
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

end SSet
