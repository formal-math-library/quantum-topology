import Canon.AlgebraicTopology.Quasicategory.JoinSlice
import Canon.AlgebraicTopology.Quasicategory.Slice
import Canon.Lemmas.Quasicategory.SliceUnderApex
import Canon.Lemmas.Quasicategory.SliceUnderNerve
import Canon.Lemmas.SSet.ContractibleKan
import Canon.Lemmas.SSet.HomSpaceNerveWeak
import Canon.Lemmas.SSet.NerveZeroVertex
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.SingleObj

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion inl inr inl_comp_tensorHom
  inr_comp_tensorHom)

set_option quotPrecheck false in
/-- `X` trivially augmented, as a presheaf on `Δ₊` (as in the module). -/
local notation "⟪" X "⟫" => equivAugmentedSimplicialObject.inverse.obj
  ((SimplicialObject.trivAugmentation _).obj X)

set_option quotPrecheck false in
/-- `p : X ⟶ Y` on trivial augmentations (as in the module). -/
local notation "⟪" p "⟫ₘ" => equivAugmentedSimplicialObject.inverse.map
  ((SimplicialObject.trivAugmentation _).map p)

namespace SSet.JoinSliceSanity

/-- The empty simplicial set. -/
def emptySSet : SSet.{u} := (Functor.const _).obj PEmpty

/-- The map out of the empty simplicial set. -/
def fromEmpty (T : SSet.{u}) : emptySSet.{u} ⟶ T where
  app _ := ↾fun x ↦ PEmpty.elim x
  naturality _ _ _ := by ext x; exact PEmpty.elim x

/-- The empty simplicial set is a Kan complex: every horn has a face, so no horn maps to it. -/
instance kanComplex_emptySSet : KanComplex emptySSet.{u} :=
  KanComplex.iff.2 fun _ i f _ ↦
    PEmpty.elim ((f (i.succAbove 0) (Fin.succAbove_ne i 0)).app _ (stdSimplex.obj₀Equiv.symm 0))

/-- The vertex of the point `𝟙_ SSet`. -/
noncomputable def pt : (𝟙_ SSet.{u}) _⦋0⦌ := yonedaEquiv (toUnit Δ[0])

/-- A map from a simplicial set without vertices to one with a vertex is not a weak
equivalence. -/
lemma not_isWeakEquivalence_of_isEmpty {X Y : SSet.{u}} (f : X ⟶ Y) (hX : IsEmpty (X _⦋0⦌))
    (y : Y _⦋0⦌) : ¬ IsWeakEquivalence f := by
  intro h
  let g : X ⟶ emptySSet :=
    { app n := ↾fun x ↦ (hX.false (X.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)).elim
      naturality m _ _ := by
        ext x; exact (hX.false (X.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x)).elim }
  obtain ⟨k, -⟩ := (h emptySSet).1 g
  exact PEmpty.elim (k.app _ y)

/-- A simplicial set weakly equivalent to the point has a vertex. -/
lemma nonempty_of_isWeakEquivalence_toUnit {E : SSet.{u}} (h : IsWeakEquivalence (toUnit E)) :
    Nonempty (E _⦋0⦌) := by
  by_contra hE
  exact not_isWeakEquivalence_of_isEmpty _ (not_nonempty_iff.1 hE) pt h

/-- The unique map `b ⟶ [0]` of `Δ₊`. -/
def toZero (b : AugmentedSimplexCategory) : b ⟶ WithInitial.of ⦋0⦌ :=
  match b with
  | WithInitial.of y => (SimplexCategory.const y ⦋0⦌ 0 : y ⟶ ⦋0⦌)
  | WithInitial.star => WithInitial.starInitial.to _

/-- `[0]` is terminal in `Δ₊`. -/
instance subsingleton_toZero (b : AugmentedSimplexCategory) :
    Subsingleton (b ⟶ WithInitial.of ⦋0⦌) := by
  cases b
  · exact inferInstanceAs (Subsingleton (_ ⟶ ⦋0⦌))
  · exact inferInstanceAs (Subsingleton PUnit)

/-- The vertex of `Δ⁰`. -/
def pt0 : Δ[0] _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- `κ_x` at the vertex of `Δ⁰` is `x`. -/
lemma const_app_pt0 {C : SSet.{u}} (x : C _⦋0⦌) : (const x : Δ[0] ⟶ C).app (op ⦋0⦌) pt0 = x := by
  change C.map ((SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op) x = x
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, C.map_id]
  rfl

/-- `[0] ↪ [0] ⊗ [0] = [1]` on the right is `δ 0`. -/
lemma inr_zero : (inr (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) : ⦋0⦌ ⟶ ⦋1⦌) =
    SimplexCategory.δ 0 := SimplexCategory.Hom.ext_zero_left _ _ rfl

/-- `[0] ↪ [0] ⊗ [0] = [1]` on the left is `δ 1`. -/
lemma inl_zero : (inl (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) : ⦋0⦌ ⟶ ⦋1⦌) =
    SimplexCategory.δ 1 := SimplexCategory.Hom.ext_zero_left _ _ rfl

/-- An edge of `C`, as a simplex of `C` trivially augmented at `[0] ⊗ [0] = [1]`. -/
def asJoinEdge {C : SSet.{u}} (e : C _⦋1⦌) :
    ⟪C⟫.obj (op (WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋0⦌)) := e

/-- The cone `Δ⁰ ⋆ Δ⁰ = Δ¹ ⟶ C` on `κ_x` given by an edge `e` with target `x`. -/
noncomputable def ofEdgeOver {C : SSet.{u}} (x : C _⦋0⦌) (e : C _⦋1⦌) (he : C.δ 0 e = x) :
    (sliceOverVertex x) _⦋0⦌ :=
  let η : ⟪Δ[0]⟫ ⟶ (tensorLeft (WithInitial.of ⦋0⦌)).op ⋙ ⟪C⟫ :=
    { app b := ↾fun _ ↦ ⟪C⟫.map ((WithInitial.of ⦋0⦌) ◁ toZero b.unop).op (asJoinEdge e)
      naturality b b' g := by
        ext σ
        change ⟪C⟫.map ((WithInitial.of ⦋0⦌) ◁ toZero b'.unop).op (asJoinEdge e) =
          ⟪C⟫.map ((WithInitial.of ⦋0⦌) ◁ g.unop).op
          (⟪C⟫.map ((WithInitial.of ⦋0⦌) ◁ toZero b.unop).op (asJoinEdge e))
        have key : (WithInitial.of ⦋0⦌) ◁ toZero b'.unop =
            (WithInitial.of ⦋0⦌) ◁ g.unop ≫ (WithInitial.of ⦋0⦌) ◁ toZero b.unop := by
          rw [← MonoidalCategory.whiskerLeft_comp, Subsingleton.elim (g.unop ≫ _) _]
        rw [key, op_comp, Functor.map_comp_apply] }
  ⟨η, by
    rintro ⟨b⟩ σ
    cases b with
    | star => exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
    | of y =>
      change ⟪C⟫.map (inr (WithInitial.of ⦋0⦌) (WithInitial.of y)).op
        (⟪C⟫.map ((WithInitial.of ⦋0⦌) ◁ toZero (WithInitial.of y)).op (asJoinEdge e)) = _
      have key : inr (WithInitial.of ⦋0⦌) (WithInitial.of y) ≫
          (WithInitial.of ⦋0⦌) ◁ toZero (WithInitial.of y) =
            toZero (WithInitial.of y) ≫ inr (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) := by
        rw [← id_tensorHom, inr_comp_tensorHom]
      rw [← Functor.map_comp_apply, ← op_comp, key, op_comp, Functor.map_comp_apply]
      change C.map _ (C.map (inr (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) : ⦋0⦌ ⟶ ⦋1⦌).op e) =
        C.map _ x
      have he' : C.map (SimplexCategory.δ 0).op e = x := he
      rw [inr_zero]
      exact congrArg (fun w ↦ C.map (SimplexCategory.const y ⦋0⦌ 0).op w) he'⟩

/-- The cocone `Δ⁰ ⋆ Δ⁰ = Δ¹ ⟶ C` under `κ_x` given by an edge `e` with source `x`. -/
noncomputable def ofEdgeUnder {C : SSet.{u}} (x : C _⦋0⦌) (e : C _⦋1⦌) (he : C.δ 1 e = x) :
    (sliceUnderVertex x) _⦋0⦌ :=
  let η : ⟪Δ[0]⟫ ⟶ ((curriedTensor _).flip.obj (WithInitial.of ⦋0⦌)).op ⋙ ⟪C⟫ :=
    { app b := ↾fun _ ↦ ⟪C⟫.map (toZero b.unop ▷ (WithInitial.of ⦋0⦌)).op (asJoinEdge e)
      naturality b b' g := by
        ext σ
        change ⟪C⟫.map (toZero b'.unop ▷ (WithInitial.of ⦋0⦌)).op (asJoinEdge e) =
          ⟪C⟫.map (g.unop ▷ (WithInitial.of ⦋0⦌)).op
          (⟪C⟫.map (toZero b.unop ▷ (WithInitial.of ⦋0⦌)).op (asJoinEdge e))
        have key : toZero b'.unop ▷ (WithInitial.of ⦋0⦌) =
            g.unop ▷ (WithInitial.of ⦋0⦌) ≫ toZero b.unop ▷ (WithInitial.of ⦋0⦌) := by
          rw [← MonoidalCategory.comp_whiskerRight, Subsingleton.elim (g.unop ≫ _) _]
        rw [key, op_comp, Functor.map_comp_apply] }
  ⟨η, by
    rintro ⟨b⟩ σ
    cases b with
    | star => exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
    | of y =>
      change ⟪C⟫.map (inl (WithInitial.of y) (WithInitial.of ⦋0⦌)).op
        (⟪C⟫.map (toZero (WithInitial.of y) ▷ (WithInitial.of ⦋0⦌)).op (asJoinEdge e)) = _
      have key : inl (WithInitial.of y) (WithInitial.of ⦋0⦌) ≫
          toZero (WithInitial.of y) ▷ (WithInitial.of ⦋0⦌) =
            toZero (WithInitial.of y) ≫ inl (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) := by
        rw [← tensorHom_id, inl_comp_tensorHom]
      rw [← Functor.map_comp_apply, ← op_comp, key, op_comp, Functor.map_comp_apply]
      change C.map _ (C.map (inl (WithInitial.of ⦋0⦌) (WithInitial.of ⦋0⦌) : ⦋0⦌ ⟶ ⦋1⦌).op e) =
        C.map _ x
      have he' : C.map (SimplexCategory.δ 1).op e = x := he
      rw [inl_zero]
      exact congrArg (fun w ↦ C.map (SimplexCategory.const y ⦋0⦌ 0).op w) he'⟩

/-- A right fibration (lifting against `Λ[n, k] ⟶ Δ[n]`, `0 < k`) out of the empty simplicial
set: every horn has a face, so no horn maps to it. -/
lemma rightFibration_fromEmpty (T : SSet.{u}) (n : ℕ) (k : Fin (n + 2)) (_ : 0 < k) :
    HasLiftingProperty Λ[n + 1, k].ι (fromEmpty T) :=
  ⟨fun {t _} _ ↦ PEmpty.elim (t.app _ (horn.face k (k.succAbove 0) (Fin.succAbove_ne k 0)))⟩

instance subsingleton_terminal_type : Subsingleton (⊤_ (Type u)) :=
  Types.terminalIso.{u}.toEquiv.injective.subsingleton

/-- The point of `⊤_ Type`. -/
noncomputable def termPt : ⊤_ (Type u) := Types.terminalIso.{u}.inv PUnit.unit

/-- Maps of simplicial sets out of the underlying simplicial set of an augmented presheaf `P`
are the maps `P ⟶ C₊` to the trivial augmentation. -/
noncomputable def dropHomEquiv (P : AugmentedSimplexCategoryᵒᵖ ⥤ Type u) (C : SSet.{u}) :
    (SimplicialObject.Augmented.drop.obj (equivAugmentedSimplicialObject.functor.obj P) ⟶ C) ≃
      (P ⟶ ⟪C⟫) where
  toFun g :=
    { app x := match x with
        | op (.of k) => g.app (op k)
        | op .star => ↾fun _ ↦ termPt
      naturality := by
        rintro ⟨x | x⟩ ⟨y | y⟩ f
        · exact g.naturality f.unop.op
        · ext; exact Subsingleton.elim (α := ⊤_ (Type u)) _ _
        · exact (show PEmpty from f.unop).elim
        · ext; exact Subsingleton.elim (α := ⊤_ (Type u)) _ _ }
  invFun ψ :=
    { app k := ψ.app (op (.of k.unop))
      naturality _ _ f := ψ.naturality (inclusion.map f.unop).op }
  left_inv _ := rfl
  right_inv ψ := by
    ext ⟨x | x⟩ y
    · rfl
    · exact Subsingleton.elim (α := ⊤_ (Type u)) _ _

/-- A pair, as an element of the external product. -/
abbrev extPair {P Q : AugmentedSimplexCategoryᵒᵖ ⥤ Type u} {a b : AugmentedSimplexCategoryᵒᵖ}
    (s : P.obj a) (y : Q.obj b) : ((externalProductBifunctor _ _ (Type u)).obj (P, Q)).obj (a, b) :=
  show P.obj a × Q.obj b from (s, y)

/-- The identity simplex of `Δⁿ`, at `[n]` of its trivial augmentation. -/
def idPt (n : SimplexCategory) : ⟪stdSimplex.{u}.obj n⟫.obj (op (WithInitial.of n)) :=
  stdSimplex.objEquiv.symm (𝟙 n)

/-- A simplex of `Δⁿ` trivially augmented, at `a ∈ Δ₊`, as a map `a ⟶ [n]` of `Δ₊`. -/
def toHom (n : SimplexCategory) :
    (a : AugmentedSimplexCategoryᵒᵖ) → ⟪stdSimplex.{u}.obj n⟫.obj a → (a.unop ⟶ .of n) :=
  fun a s ↦ match a, s with
    | ⟨.of _⟩, s => (stdSimplex.objEquiv s : _ ⟶ n)
    | ⟨.star⟩, _ => WithInitial.starInitial.to _

lemma toHom_map (n : SimplexCategory) {a a' : AugmentedSimplexCategoryᵒᵖ} (f : a ⟶ a')
    (s : ⟪stdSimplex.{u}.obj n⟫.obj a) :
    toHom n a' (⟪stdSimplex.{u}.obj n⟫.map f s) = f.unop ≫ toHom n a s := by
  rcases a with ⟨a | a⟩ <;> rcases a' with ⟨a' | a'⟩
  · rfl
  · exact WithInitial.starInitial.hom_ext _ _
  · exact (show PEmpty from f.unop).elim
  · exact WithInitial.starInitial.hom_ext _ _

lemma map_toHom_idPt (n : SimplexCategory) (a : AugmentedSimplexCategoryᵒᵖ)
    (s : ⟪stdSimplex.{u}.obj n⟫.obj a) :
    ⟪stdSimplex.{u}.obj n⟫.map (toHom n a s).op (idPt n) = s := by
  rcases a with ⟨a | a⟩
  · change stdSimplex.objEquiv.symm (stdSimplex.objEquiv s ≫ 𝟙 n) = s
    rw [Category.comp_id]
    exact stdSimplex.objEquiv.symm_apply_apply s
  · exact Subsingleton.elim (α := ⊤_ (Type u)) _ _

lemma toHom_idPt (n : SimplexCategory) : toHom.{u} n (op (WithInitial.of n)) (idPt n) = 𝟙 _ := rfl

/-- Yoneda in the first variable of the external product: natural families
`(Δⁿ)₊(a) × L₊(b) → C₊(a ⊗ b)` are the natural families `L₊(b) → C₊([n] ⊗ b)`. -/
noncomputable def dayYonedaOver (n : SimplexCategory) (L C : SSet.{u}) :
    ((externalProductBifunctor _ _ (Type u)).obj (⟪stdSimplex.{u}.obj n⟫, ⟪L⟫) ⟶
        tensor AugmentedSimplexCategoryᵒᵖ ⋙ ⟪C⟫) ≃
      (⟪L⟫ ⟶ ((curriedTensor AugmentedSimplexCategory).obj (.of n)).op ⋙ ⟪C⟫) where
  toFun φ :=
    { app b := ↾fun y ↦ φ.app (op (WithInitial.of n), b) (extPair (idPt n) y)
      naturality b b' g := by
        ext y
        exact NatTrans.naturality_apply φ
          ((𝟙 (op (WithInitial.of n)), g) :
            (op (WithInitial.of n), b) ⟶ (op (WithInitial.of n), b')) (extPair (idPt n) y) }
  invFun η :=
    { app ab := ↾fun sy ↦ ⟪C⟫.map (toHom n ab.1 sy.1 ▷ ab.2.unop).op (η.app ab.2 sy.2)
      naturality ab ab' fg := by
        ext ⟨s, y⟩
        change ⟪C⟫.map (toHom n ab'.1 (⟪stdSimplex.{u}.obj n⟫.map fg.1 s) ▷ ab'.2.unop).op
            (η.app ab'.2 (⟪L⟫.map fg.2 y)) =
          ⟪C⟫.map (fg.1.unop ⊗ₘ fg.2.unop).op
            (⟪C⟫.map (toHom n ab.1 s ▷ ab.2.unop).op (η.app ab.2 y))
        rw [NatTrans.naturality_apply η, toHom_map]
        change ⟪C⟫.map _ (⟪C⟫.map ((WithInitial.of n) ◁ fg.2.unop).op _) = _
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
        congr 2
        rw [← id_tensorHom, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom,
          tensorHom_comp_tensorHom]
        simp only [Category.id_comp, Category.comp_id] }
  left_inv φ := by
    ext ab ⟨s, y⟩
    change ⟪C⟫.map (toHom n ab.1 s ▷ ab.2.unop).op
      (φ.app (op (WithInitial.of n), ab.2) (extPair (idPt n) y)) = _
    have h := NatTrans.naturality_apply φ
      (((toHom n ab.1 s).op, 𝟙 ab.2) : (op (WithInitial.of n), ab.2) ⟶ (ab.1, ab.2))
      (extPair (idPt n) y)
    refine h.symm.trans ?_
    change φ.app ab (⟪stdSimplex.{u}.obj n⟫.map (toHom n ab.1 s).op (idPt n),
      ⟪L⟫.map (𝟙 _) y) = _
    rw [map_toHom_idPt, Functor.map_id_apply]
    rfl
  right_inv η := by
    ext b y
    change ⟪C⟫.map (toHom n (op (WithInitial.of n)) (idPt n) ▷ b.unop).op (η.app b y) = η.app b y
    rw [toHom_idPt, id_whiskerRight, op_id, Functor.map_id_apply]

lemma dropHomEquiv_comp {P P' : AugmentedSimplexCategoryᵒᵖ ⥤ Type u} (α : P ⟶ P') {C : SSet.{u}}
    (g : SimplicialObject.Augmented.drop.obj (equivAugmentedSimplicialObject.functor.obj P') ⟶ C) :
    dropHomEquiv P C (SimplicialObject.Augmented.drop.map
      (equivAugmentedSimplicialObject.functor.map α) ≫ g) = α ≫ dropHomEquiv P' C g := by
  ext ⟨x | x⟩ y
  · rfl
  · exact Subsingleton.elim (α := ⊤_ (Type u)) _ _

/-- Maps `Δⁿ ⋆ L ⟶ C` are natural families `L₊(b) → C₊([n] ⊗ b)`: the drop/trivial-augmentation
adjunction, the left Kan extension along `⊗`, and Yoneda in `Δⁿ`. -/
noncomputable def sliceHomEquiv (n : SimplexCategory) (L C : SSet.{u}) :
    (join.obj (stdSimplex.obj n, L) ⟶ C) ≃
      (⟪L⟫ ⟶ ((curriedTensor AugmentedSimplexCategory).obj (.of n)).op ⋙ ⟪C⟫) :=
  (dropHomEquiv (Augmented.presheafJoin.obj (⟪stdSimplex.{u}.obj n⟫, ⟪L⟫)) C).trans
    ((Functor.homEquivOfIsLeftKanExtension _
      ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
        ((externalProductBifunctor _ _ (Type u)).obj (⟪stdSimplex.{u}.obj n⟫, ⟪L⟫))) ⟪C⟫).trans
      (dayYonedaOver n L C))

lemma sliceHomEquiv_apply (n : SimplexCategory) {L C : SSet.{u}}
    (g : join.obj (stdSimplex.obj n, L) ⟶ C) (b : AugmentedSimplexCategoryᵒᵖ) (y : ⟪L⟫.obj b) :
    (sliceHomEquiv n L C g).app b y =
      (dropHomEquiv _ C g).app (op (WithInitial.of n ⊗ b.unop))
        (Augmented.presheafJoinι ⟪stdSimplex.{u}.obj n⟫ ⟪L⟫ (op (.of n)) b (extPair (idPt n) y)) :=
  rfl

lemma joinInr_comp_app (n : SimplexCategory) {L C : SSet.{u}}
    (g : join.obj (stdSimplex.obj n, L) ⟶ C) (m : SimplexCategory) (y : L.obj (op m)) :
    ((joinInr L).app (stdSimplex.obj n) ≫ g).app (op m) y =
      ⟪C⟫.map (inr (.of n) (.of m)).op ((sliceHomEquiv n L C g).app (op (.of m)) y) := by
  let f : (op (WithInitial.of n), op (WithInitial.of m)) ⟶
      (op WithInitial.star, op (WithInitial.of m)) :=
    ((WithInitial.starInitial.to (WithInitial.of n)).op, 𝟙 (op (WithInitial.of m)))
  have h := NatTrans.naturality_apply ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
      ((externalProductBifunctor _ _ (Type u)).obj (⟪stdSimplex.{u}.obj n⟫, ⟪L⟫))) f
    (extPair (idPt n) y)
  have e : (inr (WithInitial.of n) (WithInitial.of m)).op =
      (tensor AugmentedSimplexCategoryᵒᵖ).map f :=
    congrArg Quiver.Hom.op (Category.id_comp _)
  have hp : (extPair termPt y : ((externalProductBifunctor _ _ (Type u)).obj
      (⟪stdSimplex.{u}.obj n⟫, ⟪L⟫)).obj (op WithInitial.star, op (WithInitial.of m))) =
      ((externalProductBifunctor _ _ (Type u)).obj (⟪stdSimplex.{u}.obj n⟫, ⟪L⟫)).map f
        (extPair (idPt n) y) :=
    Prod.ext (Subsingleton.elim (α := ⊤_ (Type u)) _ _)
      (by exact (Functor.map_id_apply ⟪L⟫ (op (WithInitial.of m)) y).symm)
  change (dropHomEquiv _ C g).app (op (WithInitial.of m))
      (Augmented.presheafJoinι ⟪stdSimplex.{u}.obj n⟫ ⟪L⟫ (op .star) (op (WithInitial.of m))
        (extPair termPt y)) =
    ⟪C⟫.map (inr (WithInitial.of n) (WithInitial.of m)).op ((dropHomEquiv _ C g).app _
      (Augmented.presheafJoinι ⟪stdSimplex.{u}.obj n⟫ ⟪L⟫ (op (WithInitial.of n))
        (op (WithInitial.of m)) (extPair (idPt n) y)))
  refine Eq.trans (congrArg (fun z ↦ (dropHomEquiv _ C g).app (op (WithInitial.of m)) z)
    ((congrArg (Augmented.presheafJoinι _ _ _ _) hp).trans h)) ?_
  rw [e]
  exact NatTrans.naturality_apply (dropHomEquiv _ C g) _ _

lemma sliceHomEquiv_cond_iff (n : SimplexCategory) {L C : SSet.{u}} (p : L ⟶ C)
    (g : join.obj (stdSimplex.obj n, L) ⟶ C) :
    (joinInr L).app (stdSimplex.obj n) ≫ g = p ↔ ∀ b σ,
      ⟪C⟫.map (inr (inclusion.obj n) b.unop).op ((sliceHomEquiv n L C g).app b σ) =
        (⟪p⟫ₘ).app b σ := by
  constructor
  · rintro h ⟨b | b⟩ σ
    · exact (joinInr_comp_app n g b σ).symm.trans (congrArg (fun q ↦ q.app (op b) σ) h)
    · exact Subsingleton.elim (α := ⊤_ (Type u)) _ _
  · intro h
    ext m y
    exact (joinInr_comp_app n g m.unop y).trans (h (op (.of m.unop)) y)

lemma sliceHomEquiv_naturality {m n : SimplexCategory} (θ : m ⟶ n) {L C : SSet.{u}}
    (g : join.obj (stdSimplex.obj n, L) ⟶ C) (b : AugmentedSimplexCategoryᵒᵖ) (y : ⟪L⟫.obj b) :
    (sliceHomEquiv m L C (join.map (SSet.stdSimplex.map θ, 𝟙 L) ≫ g)).app b y =
      ⟪C⟫.map (inclusion.map θ ▷ b.unop).op ((sliceHomEquiv n L C g).app b y) := by
  let φ := (externalProductBifunctor _ _ (Type u)).map
    ((⟪SSet.stdSimplex.map θ⟫ₘ, ⟪𝟙 L⟫ₘ) :
      (⟪stdSimplex.{u}.obj m⟫, ⟪L⟫) ⟶ (⟪stdSimplex.{u}.obj n⟫, ⟪L⟫))
  let f : (op (WithInitial.of n), b) ⟶ (op (WithInitial.of m), b) := ((inclusion.map θ).op, 𝟙 b)
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.naturality φ) (op (WithInitial.of m), b))
      (extPair (idPt m) y)
  have h2 := NatTrans.naturality_apply ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
      ((externalProductBifunctor _ _ (Type u)).obj (⟪stdSimplex.{u}.obj n⟫, ⟪L⟫))) f
    (extPair (idPt n) y)
  have hp : φ.app (op (WithInitial.of m), b) (extPair (idPt m) y) =
      ((externalProductBifunctor _ _ (Type u)).obj (⟪stdSimplex.{u}.obj n⟫, ⟪L⟫)).map f
        (extPair (idPt n) y) := by
    refine Prod.ext ?_ ?_
    · change stdSimplex.objEquiv.symm (𝟙 m ≫ θ) = stdSimplex.objEquiv.symm (θ ≫ 𝟙 n)
      rw [Category.id_comp, Category.comp_id]
    · change (⟪𝟙 L⟫ₘ).app b y = ⟪L⟫.map (𝟙 b) y
      have e : (⟪𝟙 L⟫ₘ) = 𝟙 _ := by
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      rw [e, Functor.map_id_apply]
      rfl
  change (dropHomEquiv _ C (SimplicialObject.Augmented.drop.map
      (equivAugmentedSimplicialObject.functor.map ((tensor AugmentedSimplexCategoryᵒᵖ).lan.map φ)) ≫
        g)).app (op (WithInitial.of m ⊗ b.unop))
      (Augmented.presheafJoinι ⟪stdSimplex.{u}.obj m⟫ ⟪L⟫ (op (.of m)) b (extPair (idPt m) y)) =
    ⟪C⟫.map (inclusion.map θ ▷ b.unop).op ((dropHomEquiv _ C g).app (op (WithInitial.of n ⊗ b.unop))
      (Augmented.presheafJoinι ⟪stdSimplex.{u}.obj n⟫ ⟪L⟫ (op (.of n)) b (extPair (idPt n) y)))
  refine Eq.trans (congrArg (fun k ↦ k.app (op (WithInitial.of m ⊗ b.unop))
    (Augmented.presheafJoinι ⟪stdSimplex.{u}.obj m⟫ ⟪L⟫ (op (.of m)) b (extPair (idPt m) y)))
      (dropHomEquiv_comp ((tensor AugmentedSimplexCategoryᵒᵖ).lan.map φ) g)) ?_
  refine Eq.trans (congrArg (fun z ↦ (dropHomEquiv _ C g).app (op (WithInitial.of m ⊗ b.unop)) z)
    (h1.symm.trans ((congrArg (Augmented.presheafJoinι _ _ _ _) hp).trans h2))) ?_
  exact NatTrans.naturality_apply (dropHomEquiv _ C g) _ _

/-- Yoneda in the second variable of the external product: natural families
`L₊(a) × (Δⁿ)₊(b) → C₊(a ⊗ b)` are the natural families `L₊(a) → C₊(a ⊗ [n])`. -/
noncomputable def dayYonedaUnder (n : SimplexCategory) (L C : SSet.{u}) :
    ((externalProductBifunctor _ _ (Type u)).obj (⟪L⟫, ⟪stdSimplex.{u}.obj n⟫) ⟶
        tensor AugmentedSimplexCategoryᵒᵖ ⋙ ⟪C⟫) ≃
      (⟪L⟫ ⟶ ((curriedTensor AugmentedSimplexCategory).flip.obj (.of n)).op ⋙ ⟪C⟫) where
  toFun φ :=
    { app b := ↾fun y ↦ φ.app (b, op (WithInitial.of n)) (extPair y (idPt n))
      naturality b b' g := by
        ext y
        exact NatTrans.naturality_apply φ
          ((g, 𝟙 (op (WithInitial.of n))) :
            (b, op (WithInitial.of n)) ⟶ (b', op (WithInitial.of n)))
          (extPair y (idPt n)) }
  invFun η :=
    { app ab := ↾fun ys ↦ ⟪C⟫.map (ab.1.unop ◁ toHom n ab.2 ys.2).op (η.app ab.1 ys.1)
      naturality ab ab' fg := by
        ext ⟨y, s⟩
        change ⟪C⟫.map (ab'.1.unop ◁ toHom n ab'.2 (⟪stdSimplex.{u}.obj n⟫.map fg.2 s)).op
            (η.app ab'.1 (⟪L⟫.map fg.1 y)) =
          ⟪C⟫.map (fg.1.unop ⊗ₘ fg.2.unop).op
            (⟪C⟫.map (ab.1.unop ◁ toHom n ab.2 s).op (η.app ab.1 y))
        rw [NatTrans.naturality_apply η, toHom_map]
        change ⟪C⟫.map _ (⟪C⟫.map (fg.1.unop ▷ (WithInitial.of n)).op _) = _
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
        congr 2
        rw [← id_tensorHom, ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
          tensorHom_comp_tensorHom]
        simp only [Category.id_comp, Category.comp_id] }
  left_inv φ := by
    ext ab ⟨y, s⟩
    change ⟪C⟫.map (ab.1.unop ◁ toHom n ab.2 s).op
      (φ.app (ab.1, op (WithInitial.of n)) (extPair y (idPt n))) = _
    have h := NatTrans.naturality_apply φ
      ((𝟙 ab.1, (toHom n ab.2 s).op) : (ab.1, op (WithInitial.of n)) ⟶ (ab.1, ab.2))
      (extPair y (idPt n))
    refine h.symm.trans ?_
    change φ.app ab (⟪L⟫.map (𝟙 _) y,
      ⟪stdSimplex.{u}.obj n⟫.map (toHom n ab.2 s).op (idPt n)) = _
    rw [map_toHom_idPt, Functor.map_id_apply]
    rfl
  right_inv η := by
    ext b y
    change ⟪C⟫.map (b.unop ◁ toHom n (op (WithInitial.of n)) (idPt n)).op (η.app b y) = η.app b y
    rw [toHom_idPt, MonoidalCategory.whiskerLeft_id, op_id, Functor.map_id_apply]

/-- Maps `L ⋆ Δⁿ ⟶ C` are natural families `L₊(a) → C₊(a ⊗ [n])`. -/
noncomputable def cosliceHomEquiv (n : SimplexCategory) (L C : SSet.{u}) :
    (join.obj (L, stdSimplex.obj n) ⟶ C) ≃
      (⟪L⟫ ⟶ ((curriedTensor AugmentedSimplexCategory).flip.obj (.of n)).op ⋙ ⟪C⟫) :=
  (dropHomEquiv (Augmented.presheafJoin.obj (⟪L⟫, ⟪stdSimplex.{u}.obj n⟫)) C).trans
    ((Functor.homEquivOfIsLeftKanExtension _
      ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
        ((externalProductBifunctor _ _ (Type u)).obj (⟪L⟫, ⟪stdSimplex.{u}.obj n⟫))) ⟪C⟫).trans
      (dayYonedaUnder n L C))

lemma joinInl_comp_app (n : SimplexCategory) {L C : SSet.{u}}
    (g : join.obj (L, stdSimplex.obj n) ⟶ C) (m : SimplexCategory) (y : L.obj (op m)) :
    ((joinInl L).app (stdSimplex.obj n) ≫ g).app (op m) y =
      ⟪C⟫.map (inl (.of m) (.of n)).op ((cosliceHomEquiv n L C g).app (op (.of m)) y) := by
  let f : (op (WithInitial.of m), op (WithInitial.of n)) ⟶
      (op (WithInitial.of m), op WithInitial.star) :=
    (𝟙 (op (WithInitial.of m)), (WithInitial.starInitial.to (WithInitial.of n)).op)
  have h := NatTrans.naturality_apply ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
      ((externalProductBifunctor _ _ (Type u)).obj (⟪L⟫, ⟪stdSimplex.{u}.obj n⟫))) f
    (extPair y (idPt n))
  have e : (inl (WithInitial.of m) (WithInitial.of n)).op =
      (tensor AugmentedSimplexCategoryᵒᵖ).map f :=
    congrArg Quiver.Hom.op (Category.id_comp _)
  have hp : (extPair y termPt : ((externalProductBifunctor _ _ (Type u)).obj
      (⟪L⟫, ⟪stdSimplex.{u}.obj n⟫)).obj (op (WithInitial.of m), op WithInitial.star)) =
      ((externalProductBifunctor _ _ (Type u)).obj (⟪L⟫, ⟪stdSimplex.{u}.obj n⟫)).map f
        (extPair y (idPt n)) :=
    Prod.ext (by exact (Functor.map_id_apply ⟪L⟫ (op (WithInitial.of m)) y).symm)
      (Subsingleton.elim (α := ⊤_ (Type u)) _ _)
  change (dropHomEquiv _ C g).app (op (WithInitial.of m))
      (Augmented.presheafJoinι ⟪L⟫ ⟪stdSimplex.{u}.obj n⟫ (op (WithInitial.of m)) (op .star)
        (extPair y termPt)) =
    ⟪C⟫.map (inl (WithInitial.of m) (WithInitial.of n)).op ((dropHomEquiv _ C g).app _
      (Augmented.presheafJoinι ⟪L⟫ ⟪stdSimplex.{u}.obj n⟫ (op (WithInitial.of m))
        (op (WithInitial.of n)) (extPair y (idPt n))))
  refine Eq.trans (congrArg (fun z ↦ (dropHomEquiv _ C g).app (op (WithInitial.of m)) z)
    ((congrArg (Augmented.presheafJoinι _ _ _ _) hp).trans h)) ?_
  rw [e]
  exact NatTrans.naturality_apply (dropHomEquiv _ C g) _ _

lemma cosliceHomEquiv_cond_iff (n : SimplexCategory) {L C : SSet.{u}} (p : L ⟶ C)
    (g : join.obj (L, stdSimplex.obj n) ⟶ C) :
    (joinInl L).app (stdSimplex.obj n) ≫ g = p ↔ ∀ b σ,
      ⟪C⟫.map (inl b.unop (inclusion.obj n)).op ((cosliceHomEquiv n L C g).app b σ) =
        (⟪p⟫ₘ).app b σ := by
  constructor
  · rintro h ⟨b | b⟩ σ
    · exact (joinInl_comp_app n g b σ).symm.trans (congrArg (fun q ↦ q.app (op b) σ) h)
    · exact Subsingleton.elim (α := ⊤_ (Type u)) _ _
  · intro h
    ext m y
    exact (joinInl_comp_app n g m.unop y).trans (h (op (.of m.unop)) y)

lemma cosliceHomEquiv_naturality {m n : SimplexCategory} (θ : m ⟶ n) {L C : SSet.{u}}
    (g : join.obj (L, stdSimplex.obj n) ⟶ C) (b : AugmentedSimplexCategoryᵒᵖ) (y : ⟪L⟫.obj b) :
    (cosliceHomEquiv m L C (join.map (𝟙 L, SSet.stdSimplex.map θ) ≫ g)).app b y =
      ⟪C⟫.map (b.unop ◁ inclusion.map θ).op ((cosliceHomEquiv n L C g).app b y) := by
  let φ := (externalProductBifunctor _ _ (Type u)).map
    ((⟪𝟙 L⟫ₘ, ⟪SSet.stdSimplex.map θ⟫ₘ) :
      (⟪L⟫, ⟪stdSimplex.{u}.obj m⟫) ⟶ (⟪L⟫, ⟪stdSimplex.{u}.obj n⟫))
  let f : (b, op (WithInitial.of n)) ⟶ (b, op (WithInitial.of m)) := (𝟙 b, (inclusion.map θ).op)
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.naturality φ) (b, op (WithInitial.of m)))
      (extPair y (idPt m))
  have h2 := NatTrans.naturality_apply ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.app
      ((externalProductBifunctor _ _ (Type u)).obj (⟪L⟫, ⟪stdSimplex.{u}.obj n⟫))) f
    (extPair y (idPt n))
  have hp : φ.app (b, op (WithInitial.of m)) (extPair y (idPt m)) =
      ((externalProductBifunctor _ _ (Type u)).obj (⟪L⟫, ⟪stdSimplex.{u}.obj n⟫)).map f
        (extPair y (idPt n)) := by
    refine Prod.ext ?_ ?_
    · change (⟪𝟙 L⟫ₘ).app b y = ⟪L⟫.map (𝟙 b) y
      have e : (⟪𝟙 L⟫ₘ) = 𝟙 _ := by
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      rw [e, Functor.map_id_apply]
      rfl
    · change stdSimplex.objEquiv.symm (𝟙 m ≫ θ) = stdSimplex.objEquiv.symm (θ ≫ 𝟙 n)
      rw [Category.id_comp, Category.comp_id]
  change (dropHomEquiv _ C (SimplicialObject.Augmented.drop.map
      (equivAugmentedSimplicialObject.functor.map ((tensor AugmentedSimplexCategoryᵒᵖ).lan.map φ)) ≫
        g)).app (op (b.unop ⊗ WithInitial.of m))
      (Augmented.presheafJoinι ⟪L⟫ ⟪stdSimplex.{u}.obj m⟫ b (op (.of m)) (extPair y (idPt m))) =
    ⟪C⟫.map (b.unop ◁ inclusion.map θ).op ((dropHomEquiv _ C g).app (op (b.unop ⊗ WithInitial.of n))
      (Augmented.presheafJoinι ⟪L⟫ ⟪stdSimplex.{u}.obj n⟫ b (op (.of n)) (extPair y (idPt n))))
  refine Eq.trans (congrArg (fun k ↦ k.app (op (b.unop ⊗ WithInitial.of m))
    (Augmented.presheafJoinι ⟪L⟫ ⟪stdSimplex.{u}.obj m⟫ b (op (.of m)) (extPair y (idPt m))))
      (dropHomEquiv_comp ((tensor AugmentedSimplexCategoryᵒᵖ).lan.map φ) g)) ?_
  refine Eq.trans (congrArg (fun z ↦ (dropHomEquiv _ C g).app (op (b.unop ⊗ WithInitial.of m)) z)
    (h1.symm.trans ((congrArg (Augmented.presheafJoinι _ _ _ _) hp).trans h2))) ?_
  exact NatTrans.naturality_apply (dropHomEquiv _ C g) _ _

/-- The level-wise bijection `(slice p)_n ≃ (sliceOver p)_n`. -/
noncomputable def sliceEquivSliceOver {L C : SSet.{u}} (p : L ⟶ C) (n : SimplexCategory) :
    (slice p).obj (op n) ≃ (sliceOver p).obj (op n) :=
  (sliceHomEquiv n L C).subtypeEquiv (sliceHomEquiv_cond_iff n p)

lemma sliceEquivSliceOver_naturality {L C : SSet.{u}} (p : L ⟶ C) {m n : SimplexCategory}
    (θ : m ⟶ n) (g : (slice p).obj (op n)) :
    sliceEquivSliceOver p m ((slice p).map θ.op g) =
      (sliceOver p).map θ.op (sliceEquivSliceOver p n g) := by
  refine Subtype.ext (NatTrans.ext (funext fun b ↦ ?_))
  ext y
  exact sliceHomEquiv_naturality θ g.1 b y

/-- Agreement (cones): the slice `C/p` of this module is Joyal's slice `SSet.slice p` of
`Canon.AlgebraicTopology.Quasicategory.Slice`; on `n`-simplices, a map `Δⁿ ⋆ L ⟶ C` under `L`
goes to its family of components `L₊(b) → C₊([n] ⊗ b)`.
-/
noncomputable def sliceOverIsoSlice {L C : SSet.{u}} (p : L ⟶ C) : sliceOver p ≅ slice p :=
  (NatIso.ofComponents (fun n ↦ (sliceEquivSliceOver p n.unop).toIso) (fun θ ↦ by
    ext g
    exact sliceEquivSliceOver_naturality p θ.unop g)).symm

/-- The level-wise bijection `(coslice p)_n ≃ (sliceUnder p)_n`. -/
noncomputable def cosliceEquivSliceUnder {L C : SSet.{u}} (p : L ⟶ C) (n : SimplexCategory) :
    (coslice p).obj (op n) ≃ (sliceUnder p).obj (op n) :=
  (cosliceHomEquiv n L C).subtypeEquiv (cosliceHomEquiv_cond_iff n p)

lemma cosliceEquivSliceUnder_naturality {L C : SSet.{u}} (p : L ⟶ C) {m n : SimplexCategory}
    (θ : m ⟶ n) (g : (coslice p).obj (op n)) :
    cosliceEquivSliceUnder p m ((coslice p).map θ.op g) =
      (sliceUnder p).map θ.op (cosliceEquivSliceUnder p n g) := by
  refine Subtype.ext (NatTrans.ext (funext fun b ↦ ?_))
  ext y
  exact cosliceHomEquiv_naturality θ g.1 b y

/-- Agreement (cocones): the slice `C_{p/}` of this module is Joyal's slice `SSet.coslice p` of
`Canon.AlgebraicTopology.Quasicategory.Slice`; on `n`-simplices, a map `L ⋆ Δⁿ ⟶ C` under `L`
goes to its family of components `L₊(b) → C₊(b ⊗ [n])`.
-/
noncomputable def sliceUnderIsoCoslice {L C : SSet.{u}} (p : L ⟶ C) : sliceUnder p ≅ coslice p :=
  (NatIso.ofComponents (fun n ↦ (cosliceEquivSliceUnder p n.unop).toIso) (fun θ ↦ by
    ext g
    exact cosliceEquivSliceUnder_naturality p θ.unop g)).symm

/-- The `n`-simplices of `C/∅` are those of `C` (component at the augmentation). -/
noncomputable def sliceOverEmptyEquiv (C : SSet.{u}) (n : SimplexCategory) :
    (sliceOver (fromEmpty C)).obj (op n) ≃ C.obj (op n) where
  toFun s := s.1.app (op WithInitial.star) termPt
  invFun c := ⟨{ app b := ↾fun σ ↦ (match b, σ with
                   | ⟨.star⟩, _ => c
                   | ⟨.of _⟩, σ => (show PEmpty from σ).elim)
                 naturality := by
                   rintro ⟨b | b⟩ ⟨b' | b'⟩ f <;> ext σ
                   · exact (show PEmpty from σ).elim
                   · exact (show PEmpty from σ).elim
                   · exact (show PEmpty from f.unop).elim
                   · obtain rfl : f = 𝟙 _ := rfl
                     simp only [CategoryTheory.Functor.map_id]
                     rfl }, by
    rintro ⟨b | b⟩ σ
    · exact (show PEmpty from σ).elim
    · exact Subsingleton.elim (α := ⊤_ (Type u)) _ _⟩
  left_inv s := by
    refine Subtype.ext (NatTrans.ext (funext fun b ↦ ?_))
    ext σ
    rcases b with ⟨b | b⟩
    · exact (show PEmpty from σ).elim
    · exact congrArg (s.1.app (op WithInitial.star)) (Subsingleton.elim (α := ⊤_ (Type u)) _ _)
  right_inv _ := rfl

/-- The `n`-simplices of `C_{∅/}` are those of `C`. -/
noncomputable def sliceUnderEmptyEquiv (C : SSet.{u}) (n : SimplexCategory) :
    (sliceUnder (fromEmpty C)).obj (op n) ≃ C.obj (op n) where
  toFun s := s.1.app (op WithInitial.star) termPt
  invFun c := ⟨{ app b := ↾fun σ ↦ (match b, σ with
                   | ⟨.star⟩, _ => c
                   | ⟨.of _⟩, σ => (show PEmpty from σ).elim)
                 naturality := by
                   rintro ⟨b | b⟩ ⟨b' | b'⟩ f <;> ext σ
                   · exact (show PEmpty from σ).elim
                   · exact (show PEmpty from σ).elim
                   · exact (show PEmpty from f.unop).elim
                   · obtain rfl : f = 𝟙 _ := rfl
                     simp only [CategoryTheory.Functor.map_id]
                     rfl }, by
    rintro ⟨b | b⟩ σ
    · exact (show PEmpty from σ).elim
    · exact Subsingleton.elim (α := ⊤_ (Type u)) _ _⟩
  left_inv s := by
    refine Subtype.ext (NatTrans.ext (funext fun b ↦ ?_))
    ext σ
    rcases b with ⟨b | b⟩
    · exact (show PEmpty from σ).elim
    · exact congrArg (s.1.app (op WithInitial.star)) (Subsingleton.elim (α := ⊤_ (Type u)) _ _)
  right_inv _ := rfl

/-- `C/∅ ≅ C`. -/
noncomputable def sliceOverEmptyIso (C : SSet.{u}) : sliceOver (fromEmpty C) ≅ C :=
  NatIso.ofComponents (fun n ↦ (sliceOverEmptyEquiv C n.unop).toIso) (fun _ ↦ rfl)

/-- `C_{∅/} ≅ C`. -/
noncomputable def sliceUnderEmptyIso (C : SSet.{u}) : sliceUnder (fromEmpty C) ≅ C :=
  NatIso.ofComponents (fun n ↦ (sliceUnderEmptyEquiv C n.unop).toIso) (fun _ ↦ rfl)

/-- A homotopy `f ≃ g` precomposed with `e` is a homotopy `e ≫ f ≃ e ≫ g`. -/
noncomputable def homotopyPrecomp {X' X Y : SSet.{u}} (e : X' ⟶ X) {f g : X ⟶ Y}
    (H : Homotopy f g) : Homotopy (e ≫ f) (e ≫ g) :=
  RelativeMorphism.Homotopy.precomp H (RelativeMorphism.botEquiv.symm e)
    (Subcomplex.isInitialBot.hom_ext _ _)

/-- Isomorphisms of simplicial sets are weak equivalences. -/
lemma isWeakEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    IsWeakEquivalence f := by
  intro K _
  refine ⟨fun g ↦ ⟨inv f ≫ g, ?_⟩, fun h h' hh ↦ ?_⟩
  · rw [IsIso.hom_inv_id_assoc]
    exact Relation.EqvGen.refl _
  · have key : ∀ a b : X ⟶ K, Relation.EqvGen (fun a b : X ⟶ K ↦ Nonempty (Homotopy a b)) a b →
        Relation.EqvGen (fun a b : Y ⟶ K ↦ Nonempty (Homotopy a b)) (inv f ≫ a) (inv f ≫ b) := by
      intro a b hab
      induction hab with
      | rel a b hab => exact .rel _ _ ⟨homotopyPrecomp (inv f) hab.some⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    simpa only [IsIso.inv_hom_id_assoc] using key _ _ hh

/-- Any two maps into `Δ⁰_{∅/}` agree (it is `Δ⁰`). -/
lemma hom_ext_sliceUnder_point {Y : SSet.{u}} (f g : Y ⟶ sliceUnder (fromEmpty Δ[0])) : f = g :=
  (cancel_mono (sliceUnderEmptyIso Δ[0]).hom).1 (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Any two maps into a mapping space of `Δ⁰_{∅/}` agree. -/
lemma hom_ext_homSpace_point {Y : SSet.{u}} (c d : (sliceUnder (fromEmpty Δ[0])) _⦋0⦌)
    (f g : Y ⟶ homSpace (sliceUnder (fromEmpty Δ[0])) c d) : f = g :=
  pullback.hom_ext (MonoidalClosed.uncurry_injective (hom_ext_sliceUnder_point _ _))
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

instance isIso_toUnit_homSpace_point (c d : (sliceUnder (fromEmpty Δ[0])) _⦋0⦌) :
    IsIso (toUnit (homSpace (sliceUnder (fromEmpty Δ[0])) c d)) :=
  ⟨⟨pullback.lift (curry (toUnit _ ≫ stdSimplex.isTerminalObj₀.from _ ≫
      (sliceUnderEmptyIso Δ[0]).inv)) (stdSimplex.isTerminalObj₀.from _)
      (CartesianMonoidalCategory.hom_ext _ _ (hom_ext_sliceUnder_point _ _)
        (hom_ext_sliceUnder_point _ _)),
    hom_ext_homSpace_point _ _ _ _, toUnit_unique _ _⟩⟩

/-- The discrete simplicial set with two vertices. -/
def twoPoints : SSet.{u} := (Functor.const _).obj (ULift.{u} Bool)

/-- A map to a discrete simplicial set takes the two ends of an edge to the same vertex. -/
lemma twoPoints_δ_eq {Z : SSet.{u}} (f : Z ⟶ twoPoints.{u}) (z : Z _⦋1⦌) :
    f.app _ (Z.δ 0 z) = f.app _ (Z.δ 1 z) :=
  (NatTrans.naturality_apply f (SimplexCategory.δ 0).op z).trans
    (NatTrans.naturality_apply f (SimplexCategory.δ 1).op z).symm

/-- A constant map takes every vertex to its value. -/
lemma const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  change Y.map ((SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op) y = y
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Y.map_id]
  rfl

/-- The projection of `homSpace X x y` to `X^{Δ¹}`. -/
noncomputable def homSpaceFst (X : SSet.{u}) (x y : X _⦋0⦌) :
    homSpace X x y ⟶ (ihom Δ[1]).obj X :=
  pullback.fst _ _

lemma homSpaceFst_condition (X : SSet.{u}) (x y : X _⦋0⦌) :
    homSpaceFst X x y ≫ lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app X) (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
        (ihom.ev Δ[1]).app X) =
      (pullback.snd _ _ : homSpace X x y ⟶ Δ[0]) ≫ lift (const (X := Δ[0]) x) (const y) :=
  pullback.condition

/-- A vertex of `homSpace X x y` is a map `Δ¹ ⟶ X` (a vertex of `X^{Δ¹}`) from `x` to `y`. -/
lemma homSpace_ev {X : SSet.{u}} {x y : X _⦋0⦌} (v : (homSpace X x y) _⦋0⦌) :
    ((ihom.ev Δ[1]).app X).app _ (show Δ[1] _⦋0⦌ × ((ihom Δ[1]).obj X) _⦋0⦌ from
        (stdSimplex.obj₀Equiv.symm 0, (homSpaceFst X x y).app _ v)) = x ∧
      ((ihom.ev Δ[1]).app X).app _ (show Δ[1] _⦋0⦌ × ((ihom Δ[1]).obj X) _⦋0⦌ from
        (stdSimplex.obj₀Equiv.symm 1, (homSpaceFst X x y).app _ v)) = y := by
  have h := congrArg (fun k ↦ k.app (op ⦋0⦌) v) (homSpaceFst_condition X x y)
  refine ⟨?_, ?_⟩
  · refine Eq.trans ?_ ((congrArg Prod.fst h).trans
      (const_app_zero (X := Δ[0]) x (stdSimplex.obj₀Equiv.symm 0)))
    rw [← const_app_zero (stdSimplex.obj₀Equiv.symm 0) ((homSpaceFst X x y).app _ v)]
    rfl
  · refine Eq.trans ?_ ((congrArg Prod.snd h).trans
      (const_app_zero (X := Δ[0]) y (stdSimplex.obj₀Equiv.symm 0)))
    rw [← const_app_zero (stdSimplex.obj₀Equiv.symm 1) ((homSpaceFst X x y).app _ v)]
    rfl

/-- The ends of a vertex of a mapping space are sent to the same vertex of a discrete
simplicial set. -/
lemma homSpace_twoPoints {X : SSet.{u}} {x y : X _⦋0⦌} (v : (homSpace X x y) _⦋0⦌)
    (q : X ⟶ twoPoints.{u}) : q.app _ x = q.app _ y := by
  obtain ⟨hx, hy⟩ := homSpace_ev v
  let w := (homSpaceFst X x y).app (op ⦋0⦌) v
  have e := twoPoints_δ_eq ((ihom.ev Δ[1]).app X ≫ q)
    (show Δ[1] _⦋1⦌ × ((ihom Δ[1]).obj X) _⦋1⦌ from
      (stdSimplex.objEquiv.symm (𝟙 _), ((ihom Δ[1]).obj X).σ 0 w))
  have h0 : Δ[1].δ 0 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 1 := by
    ext i; fin_cases i; rfl
  have h1 : Δ[1].δ 1 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 0 := by
    ext i; fin_cases i; rfl
  have e1 : (show Δ[1] _⦋0⦌ × ((ihom Δ[1]).obj X) _⦋0⦌ from
      (Δ[1].δ 1 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)), ((ihom Δ[1]).obj X).δ 1
        (((ihom Δ[1]).obj X).σ 0 w))) = (stdSimplex.obj₀Equiv.symm 0, w) :=
    Prod.ext h1 (δ_comp_σ_succ_apply (S := (ihom Δ[1]).obj X) 0 w)
  have e0 : (show Δ[1] _⦋0⦌ × ((ihom Δ[1]).obj X) _⦋0⦌ from
      (Δ[1].δ 0 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)), ((ihom Δ[1]).obj X).δ 0
        (((ihom Δ[1]).obj X).σ 0 w))) = (stdSimplex.obj₀Equiv.symm 1, w) :=
    Prod.ext h0 (δ_comp_σ_self_apply (S := (ihom Δ[1]).obj X) 0 w)
  refine (congrArg (q.app _) hx).symm.trans (Eq.trans ?_ (congrArg (q.app _) hy))
  refine Eq.trans ?_ (e.symm.trans ?_)
  · exact (congrArg (fun z ↦ q.app _ (((ihom.ev Δ[1]).app X).app _ z)) e1).symm
  · exact congrArg (fun z ↦ q.app _ (((ihom.ev Δ[1]).app X).app _ z)) e0

/-- A homotopy `f ≃ g` postcomposed with `k` is a homotopy `f ≫ k ≃ g ≫ k`. -/
noncomputable def homotopyPostcomp {X Y Y' : SSet.{u}} {f g : X ⟶ Y} (H : Homotopy f g)
    (k : Y ⟶ Y') : Homotopy (f ≫ k) (g ≫ k) :=
  RelativeMorphism.Homotopy.postcomp H (RelativeMorphism.botEquiv.symm k)
    (Subcomplex.isInitialBot.hom_ext _ _)

/-- A map with a retraction `b` (`a ≫ b = 𝟙`) and a homotopy `b ≫ a ≃ 𝟙` is a weak
equivalence. -/
lemma isWeakEquivalence_of_retraction {P Q : SSet.{u}} (a : P ⟶ Q) (b : Q ⟶ P)
    (hab : a ≫ b = 𝟙 P) (H : Homotopy (b ≫ a) (𝟙 Q)) : IsWeakEquivalence a := by
  intro K _
  refine ⟨fun g ↦ ⟨b ≫ g, ?_⟩, fun h h' hh ↦ ?_⟩
  · rw [← Category.assoc, hab, Category.id_comp]
    exact .refl _
  · have key : ∀ c d : P ⟶ K, Relation.EqvGen (fun c d : P ⟶ K ↦ Nonempty (Homotopy c d)) c d →
        Relation.EqvGen (fun c d : Q ⟶ K ↦ Nonempty (Homotopy c d)) (b ≫ c) (b ≫ d) := by
      intro c d hcd
      induction hcd with
      | rel c d hcd => exact .rel _ _ ⟨homotopyPrecomp b hcd.some⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    have e : ∀ k : Q ⟶ K, Relation.EqvGen (fun c d : Q ⟶ K ↦ Nonempty (Homotopy c d))
        (b ≫ a ≫ k) k := fun k ↦ .rel _ _ ⟨by
          simpa only [Category.assoc, Category.id_comp] using homotopyPostcomp H k⟩
    exact .trans _ _ _ (.symm _ _ (e h)) (.trans _ _ _ (key _ _ hh) (e h'))

/-- A map with the right lifting property against every `∂Δ[n] ⟶ Δ[n]` (a trivial fibration)
lifts against every monomorphism. -/
lemma hasLiftingProperty_of_trivialFibration {S T : SSet.{u}} (f : S ⟶ T)
    (hf : ∀ n, HasLiftingProperty (∂Δ[n]).ι f) {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    HasLiftingProperty i f := by
  have h : (MorphismProperty.monomorphisms SSet.{u}).rlp f := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact hf n
  exact h i (MorphismProperty.monomorphisms.infer_property i)

/-- A vertex-constant simplex of `∂Δ[1]`: every simplex of the boundary is constant. -/
lemma boundary_one_const {m : SimplexCategoryᵒᵖ} (t : Δ[1].obj m) (ht : t ∈ (∂Δ[1]).obj m)
    (i : Fin (m.unop.len + 1)) : stdSimplex.asOrderHom t i = stdSimplex.asOrderHom t 0 := by
  by_contra hne
  apply ht
  intro j
  by_cases hj : stdSimplex.asOrderHom t 0 = j
  · exact ⟨0, hj⟩
  · refine ⟨i, ?_⟩
    generalize stdSimplex.asOrderHom t i = a at *
    generalize stdSimplex.asOrderHom t 0 = b at *
    fin_cases a <;> fin_cases b <;> fin_cases j <;> simp_all

/-- The ends of a homotopy `f ≫ s ≃ 𝟙` on `S ⊗ ∂Δ[1]`: `f ≫ s` at `0`, the identity at `1`. -/
noncomputable def boundaryEnds {S T : SSet.{u}} (f : S ⟶ T) (s : T ⟶ S) :
    ((⊤ : S.Subcomplex).prod ∂Δ[1]).toSSet ⟶ S where
  app m := ↾fun x ↦ if stdSimplex.asOrderHom x.1.2 0 = 1 then x.1.1 else s.app m (f.app m x.1.1)
  naturality m m' θ := by
    ext x
    have e : stdSimplex.asOrderHom (Δ[1].map θ x.1.2) 0 = stdSimplex.asOrderHom x.1.2 0 :=
      boundary_one_const x.1.2 x.2.2 _
    change (if stdSimplex.asOrderHom (Δ[1].map θ x.1.2) 0 = 1 then S.map θ x.1.1
        else s.app m' (f.app m' (S.map θ x.1.1))) =
      S.map θ (if stdSimplex.asOrderHom x.1.2 0 = 1 then x.1.1 else s.app m (f.app m x.1.1))
    rw [e]
    split_ifs
    · rfl
    · rw [NatTrans.naturality_apply f, NatTrans.naturality_apply s]

/-- `ι₀ : S ⟶ S ⊗ Δ[1]` lands in `S ⊗ ∂Δ[1]`. -/
lemma range_ι₀_le (S : SSet.{u}) : Subcomplex.range (ι₀ : S ⟶ S ⊗ Δ[1]) ≤
    (⊤ : S.Subcomplex).prod ∂Δ[1] := by
  rintro m _ ⟨x, rfl⟩
  refine ⟨trivial, fun h ↦ ?_⟩
  obtain ⟨i, hi⟩ := h 1
  exact absurd hi (by decide : (0 : Fin 2) ≠ 1)

/-- `ι₁ : S ⟶ S ⊗ Δ[1]` lands in `S ⊗ ∂Δ[1]`. -/
lemma range_ι₁_le (S : SSet.{u}) : Subcomplex.range (ι₁ : S ⟶ S ⊗ Δ[1]) ≤
    (⊤ : S.Subcomplex).prod ∂Δ[1] := by
  rintro m _ ⟨x, rfl⟩
  refine ⟨trivial, fun h ↦ ?_⟩
  obtain ⟨i, hi⟩ := h 0
  exact absurd hi (by decide : (1 : Fin 2) ≠ 0)

/-- A trivial fibration `f : S ⟶ T` has a section `s` and a homotopy `H : f ≫ s ≃ 𝟙 S` over
`T` (`H ≫ f = fst ≫ f`). -/
lemma exists_section_homotopy {S T : SSet.{u}} (f : S ⟶ T)
    (hf : ∀ n, HasLiftingProperty (∂Δ[n]).ι f) :
    ∃ (s : T ⟶ S) (H : S ⊗ Δ[1] ⟶ S), s ≫ f = 𝟙 T ∧ ι₀ ≫ H = f ≫ s ∧ ι₁ ≫ H = 𝟙 S ∧
      H ≫ f = fst _ _ ≫ f := by
  have hsq : CommSq (Subcomplex.isInitialBot.to S) (⊥ : T.Subcomplex).ι f (𝟙 T) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  have := hasLiftingProperty_of_trivialFibration f hf (⊥ : T.Subcomplex).ι
  have hs : hsq.lift ≫ f = 𝟙 T := hsq.fac_right
  have hsq' : CommSq (boundaryEnds f hsq.lift) ((⊤ : S.Subcomplex).prod ∂Δ[1]).ι f
      (fst _ _ ≫ f) := ⟨by
    ext m x
    change f.app m (if _ then x.1.1 else hsq.lift.app m (f.app m x.1.1)) = f.app m x.1.1
    split_ifs
    · rfl
    · exact congrArg (fun k ↦ k.app m (f.app m x.1.1)) hs⟩
  have := hasLiftingProperty_of_trivialFibration f hf ((⊤ : S.Subcomplex).prod ∂Δ[1]).ι
  refine ⟨hsq.lift, hsq'.lift, hs, ?_, ?_, hsq'.fac_right⟩
  · rw [← Subcomplex.lift_ι ι₀ (range_ι₀_le S), Category.assoc, hsq'.fac_left]
    ext m x
    change (if (0 : Fin 2) = 1 then x else hsq.lift.app m (f.app m x)) = _
    rw [if_neg (by decide)]
    rfl
  · rw [← Subcomplex.lift_ι ι₁ (range_ι₁_le S), Category.assoc, hsq'.fac_left]
    ext m x
    change (if (1 : Fin 2) = 1 then x else hsq.lift.app m (f.app m x)) = _
    rw [if_pos rfl]
    rfl

/-- A homotopy from a map `X ⊗ Δ[1] ⟶ Y` with the given ends. -/
noncomputable def homotopyMk {X Y : SSet.{u}} {f g : X ⟶ Y} (h : X ⊗ Δ[1] ⟶ Y)
    (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) : Homotopy f g where
  h := h
  h₀ := h₀
  h₁ := h₁
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    exact hx.elim

lemma lift_fst_const_eq {A B : SSet.{u}} (v : Δ[1] _⦋0⦌) :
    lift (fst A B) (const v) = fst A B ≫ lift (𝟙 A) (const v) := by
  rw [comp_lift, Category.comp_id, comp_const]

end SSet.JoinSliceSanity

open SSet.JoinSliceSanity

namespace SSet

/-- Characterisation (cones): the leg `Δ¹ ⟶ C` of a cone `Δ⁰ ⋆ L ⟶ C` on `p` at a vertex `σ`
ends at `p σ` (the apex comes first).
Catalogue: ht-def-slice-category-at-an-object. -/
theorem sliceOver_leg_target {L C : SSet.{u}} (p : L ⟶ C) (v : (sliceOver p) _⦋0⦌)
    (σ : L _⦋0⦌) : C.δ 0 (v.1.app (op (WithInitial.of ⦋0⦌)) σ : C _⦋1⦌) = p.app _ σ := by
  rw [SimplicialObject.δ_def, ← inr_zero]
  exact v.2 (op (WithInitial.of ⦋0⦌)) σ

/-- Characterisation (cones): all legs of a cone on `p` start at one vertex, the apex.
Catalogue: ht-def-slice-category-at-an-object. -/
theorem sliceOver_leg_source {L C : SSet.{u}} (p : L ⟶ C) (v : (sliceOver p) _⦋0⦌)
    (σ τ : L _⦋0⦌) : C.δ 1 (v.1.app (op (WithInitial.of ⦋0⦌)) σ : C _⦋1⦌) =
      C.δ 1 (v.1.app (op (WithInitial.of ⦋0⦌)) τ : C _⦋1⦌) := by
  let g : op (WithInitial.of ⦋0⦌) ⟶ op (WithInitial.star : AugmentedSimplexCategory) :=
    (WithInitial.starInitial.to _).op
  have e : ((WithInitial.of ⦋0⦌) ◁ WithInitial.starInitial.to (WithInitial.of ⦋0⦌) :
      ⦋0⦌ ⟶ ⦋1⦌) = SimplexCategory.δ 1 := SimplexCategory.Hom.ext_zero_left _ _ rfl
  have hL : ⟪L⟫.map g σ = ⟪L⟫.map g τ :=
    Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
  simp only [SimplicialObject.δ_def]
  rw [← e]
  exact (NatTrans.naturality_apply v.1 g σ).symm.trans
    ((congrArg _ hL).trans (NatTrans.naturality_apply v.1 g τ))

/-- Characterisation (cocones): the leg `Δ¹ ⟶ C` of a cocone `L ⋆ Δ⁰ ⟶ C` under `p` at a vertex
`σ` starts at `p σ` (the apex comes last).
Catalogue: ht-def-slice-category-cocones. -/
theorem sliceUnder_leg_source {L C : SSet.{u}} (p : L ⟶ C) (v : (sliceUnder p) _⦋0⦌)
    (σ : L _⦋0⦌) : C.δ 1 (v.1.app (op (WithInitial.of ⦋0⦌)) σ : C _⦋1⦌) = p.app _ σ := by
  rw [SimplicialObject.δ_def, ← inl_zero]
  exact v.2 (op (WithInitial.of ⦋0⦌)) σ

/-- Characterisation (cocones): all legs of a cocone under `p` end at one vertex, the apex.
Catalogue: ht-def-slice-category-cocones. -/
theorem sliceUnder_leg_target {L C : SSet.{u}} (p : L ⟶ C) (v : (sliceUnder p) _⦋0⦌)
    (σ τ : L _⦋0⦌) : C.δ 0 (v.1.app (op (WithInitial.of ⦋0⦌)) σ : C _⦋1⦌) =
      C.δ 0 (v.1.app (op (WithInitial.of ⦋0⦌)) τ : C _⦋1⦌) := by
  let g : op (WithInitial.of ⦋0⦌) ⟶ op (WithInitial.star : AugmentedSimplexCategory) :=
    (WithInitial.starInitial.to _).op
  have e : (WithInitial.starInitial.to (WithInitial.of ⦋0⦌) ▷ (WithInitial.of ⦋0⦌) :
      ⦋0⦌ ⟶ ⦋1⦌) = SimplexCategory.δ 0 := SimplexCategory.Hom.ext_zero_left _ _ rfl
  have hL : ⟪L⟫.map g σ = ⟪L⟫.map g τ :=
    Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
  simp only [SimplicialObject.δ_def]
  rw [← e]
  exact (NatTrans.naturality_apply v.1 g σ).symm.trans
    ((congrArg _ hL).trans (NatTrans.naturality_apply v.1 g τ))

/-- The objects of `C/x` are exactly the morphisms of `C` with target `x` (an edge `e`
is the leg of a vertex of `C/x` iff `d₀ e = x`).
Catalogue: ht-def-slice-category-at-an-object. -/
theorem sliceOverVertex_vertex_iff {C : SSet.{u}} (x : C _⦋0⦌) (e : C _⦋1⦌) :
    (∃ v : (sliceOverVertex x) _⦋0⦌, (v.1.app (op (WithInitial.of ⦋0⦌)) pt0 : C _⦋1⦌) = e) ↔
      C.δ 0 e = x := by
  constructor
  · rintro ⟨v, rfl⟩
    exact (sliceOver_leg_target _ v pt0).trans (const_app_pt0 x)
  · intro he
    refine ⟨ofEdgeOver x e he, ?_⟩
    change ⟪C⟫.map ((WithInitial.of ⦋0⦌) ◁ toZero (WithInitial.of ⦋0⦌)).op e = e
    rw [Subsingleton.elim (toZero _) (𝟙 _), MonoidalCategory.whiskerLeft_id, op_id,
      ⟪C⟫.map_id]
    rfl

/-- Test (dual): the objects of `C_{x/}` are exactly the morphisms of `C` with source `x`.
Catalogue: ht-def-slice-category-at-an-object. -/
theorem sliceUnderVertex_vertex_iff {C : SSet.{u}} (x : C _⦋0⦌) (e : C _⦋1⦌) :
    (∃ v : (sliceUnderVertex x) _⦋0⦌, (v.1.app (op (WithInitial.of ⦋0⦌)) pt0 : C _⦋1⦌) = e) ↔
      C.δ 1 e = x := by
  constructor
  · rintro ⟨v, rfl⟩
    exact (sliceUnder_leg_source _ v pt0).trans (const_app_pt0 x)
  · intro he
    refine ⟨ofEdgeUnder x e he, ?_⟩
    change ⟪C⟫.map (toZero (WithInitial.of ⦋0⦌) ▷ (WithInitial.of ⦋0⦌)).op e = e
    rw [Subsingleton.elim (toZero _) (𝟙 _), MonoidalCategory.id_whiskerRight, op_id,
      ⟪C⟫.map_id]
    rfl

/-- Characterisation: a colimit cocone maps to every cocone (each mapping space out of it has a
vertex).
Catalogue: ht-def-colimit. -/
theorem IsColimitVertex.nonempty_homSpace {K C : SSet.{u}} {p : K ⟶ C}
    {c : (sliceUnder p) _⦋0⦌} (hc : IsColimitVertex c) (d : (sliceUnder p) _⦋0⦌) :
    Nonempty ((homSpace (sliceUnder p) c d) _⦋0⦌) :=
  nonempty_of_isWeakEquivalence_toUnit (hc d)

/-- Characterisation: two colimits of the same diagram map to each other.
Catalogue: ht-def-colimit. -/
theorem IsColimitVertex.nonempty_homSpace_of_isColimitVertex {K C : SSet.{u}} {p : K ⟶ C}
    {c c' : (sliceUnder p) _⦋0⦌} (hc : IsColimitVertex c) (hc' : IsColimitVertex c') :
    Nonempty ((homSpace (sliceUnder p) c c') _⦋0⦌) ∧
      Nonempty ((homSpace (sliceUnder p) c' c) _⦋0⦌) :=
  ⟨hc.nonempty_homSpace c', hc'.nonempty_homSpace c⟩

/-- Agreement: the slice `C/p` of this module is Joyal's slice `SSet.slice p`
(`Canon.AlgebraicTopology.Quasicategory.Slice`, maps `Δⁿ ⋆ L ⟶ C` restricting to `p`), as
simplicial sets.
Catalogue: ht-def-slice-category-at-an-object. -/
theorem nonempty_sliceOver_iso_slice {L C : SSet.{u}} (p : L ⟶ C) :
    Nonempty (sliceOver p ≅ slice p) :=
  ⟨sliceOverIsoSlice p⟩

/-- Agreement: the slice `C_{p/}` of this module is Joyal's slice `SSet.coslice p`
(`Canon.AlgebraicTopology.Quasicategory.Slice`, maps `L ⋆ Δⁿ ⟶ C` restricting to `p`), as
simplicial sets.
Catalogue: ht-def-slice-category-cocones. -/
theorem nonempty_sliceUnder_iso_coslice {L C : SSet.{u}} (p : L ⟶ C) :
    Nonempty (sliceUnder p ≅ coslice p) :=
  ⟨sliceUnderIsoCoslice p⟩

/-- Degenerate case `L = ∅`: the slice of `C` over the map from the empty simplicial set is `C`
(its `n`-simplices are those of `C`, naturally in `n`).
Catalogue: ht-def-slice-category-at-an-object. -/
theorem nonempty_sliceOver_fromEmpty_iso (C : SSet.{u}) :
    Nonempty (sliceOver (fromEmpty C) ≅ C) :=
  ⟨sliceOverEmptyIso C⟩

/-- Degenerate case `L = ∅`: the slice of `C` under the map from the empty simplicial set is `C`
(its `n`-simplices are those of `C`, naturally in `n`).
Catalogue: ht-def-slice-category-cocones. -/
theorem nonempty_sliceUnder_fromEmpty_iso (C : SSet.{u}) :
    Nonempty (sliceUnder (fromEmpty C) ≅ C) :=
  ⟨sliceUnderEmptyIso C⟩

/-- Instance: the empty diagram in `Δ⁰` has a colimit; every vertex of `Δ⁰_{∅/} = Δ⁰` is a
colimit vertex (all its mapping spaces are points).
Catalogue: ht-def-colimit. -/
theorem isColimitVertex_fromEmpty_point (c : (sliceUnder (fromEmpty Δ[0])) _⦋0⦌) :
    IsColimitVertex c :=
  fun _ ↦ isWeakEquivalence_of_isIso _

/-- Non-instance: in the discrete simplicial set with two vertices, the empty diagram has no
colimit; no vertex of `C_{∅/} = C` maps to the other vertex.
Catalogue: ht-def-colimit. -/
theorem not_isColimitVertex_fromEmpty_twoPoints
    (c : (sliceUnder (fromEmpty twoPoints.{u})) _⦋0⦌) : ¬ IsColimitVertex c := by
  intro hc
  let q := (sliceUnderEmptyIso twoPoints.{u}).hom
  let d := (sliceUnderEmptyIso twoPoints.{u}).inv.app (op ⦋0⦌) (ULift.up (!(q.app _ c).down))
  obtain ⟨v⟩ := hc.nonempty_homSpace d
  have h := homSpace_twoPoints v q
  have hd : q.app _ d = ULift.up (!(q.app _ c).down) :=
    congrArg (fun k ↦ k.app (op ⦋0⦌) (ULift.up (!(q.app _ c).down)))
      (sliceUnderEmptyIso twoPoints.{u}).inv_hom_id
  rw [hd] at h
  exact Bool.not_ne_self _ (congrArg ULift.down h).symm

end SSet

namespace SSet.JoinSliceSanity

/-- The `i`-th vertex of the image of a simplex under a map to `Δ[n]`. -/
lemma stdSimplex_app_apply {K : SSet.{u}} {n d : ℕ} (g : K ⟶ Δ[n]) (σ : K _⦋d⦌)
    (i : Fin (d + 1)) :
    g.app _ σ i = g.app _ (K.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op σ) 0 := by
  rw [NatTrans.naturality_apply]
  rfl

/-- Maps to `Δ[n]` agreeing on vertices are equal. -/
lemma hom_ext_stdSimplex {K : SSet.{u}} {n : ℕ} {g g' : K ⟶ Δ[n]}
    (h : ∀ x : K _⦋0⦌, g.app _ x = g'.app _ x) : g = g' := by
  ext ⟨m⟩ σ
  induction m using SimplexCategory.rec with
  | _ d =>
    refine stdSimplex.ext _ _ fun i ↦ (stdSimplex_app_apply g σ i).trans ?_
    rw [h]
    exact (stdSimplex_app_apply g' σ i).symm

/-- A vertex of `homSpace X x y` gives an edge of `X` from `x` to `y`. -/
lemma homSpace_edge {X : SSet.{u}} {x y : X _⦋0⦌} (v : (homSpace X x y) _⦋0⦌) :
    ∃ ε : X _⦋1⦌, X.δ 1 ε = x ∧ X.δ 0 ε = y := by
  obtain ⟨hx, hy⟩ := homSpace_ev v
  let w := (homSpaceFst X x y).app (op ⦋0⦌) v
  have h0 : Δ[1].δ 0 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 1 := by
    ext i; fin_cases i; rfl
  have h1 : Δ[1].δ 1 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 0 := by
    ext i; fin_cases i; rfl
  refine ⟨((ihom.ev Δ[1]).app X).app _ (show Δ[1] _⦋1⦌ × ((ihom Δ[1]).obj X) _⦋1⦌ from
    (stdSimplex.objEquiv.symm (𝟙 _), ((ihom Δ[1]).obj X).σ 0 w)), ?_, ?_⟩
  · refine (NatTrans.naturality_apply ((ihom.ev Δ[1]).app X) (SimplexCategory.δ 1).op _).symm.trans
      (Eq.trans ?_ hx)
    exact congrArg (((ihom.ev Δ[1]).app X).app _) (Prod.ext h1
      (δ_comp_σ_succ_apply (S := (ihom Δ[1]).obj X) 0 w))
  · refine (NatTrans.naturality_apply ((ihom.ev Δ[1]).app X) (SimplexCategory.δ 0).op _).symm.trans
      (Eq.trans ?_ hy)
    exact congrArg (((ihom.ev Δ[1]).app X).app _) (Prod.ext h0
      (δ_comp_σ_self_apply (S := (ihom Δ[1]).obj X) 0 w))

/-- Maps into a mapping space of a simplicial set embedded in `Δ[n]` are equal. -/
lemma homSpace_hom_ext {X Y : SSet.{u}} {n : ℕ} (m : X ⟶ Δ[n]) [Mono m] {x y : X _⦋0⦌}
    (f f' : Y ⟶ homSpace X x y) : f = f' := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  apply uncurry_injective
  rw [← cancel_mono m]
  apply hom_ext_stdSimplex
  rintro ⟨t, z⟩
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  rw [uncurry_eq, uncurry_eq]
  fin_cases j
  · change m.app _ (((ihom.ev Δ[1]).app X).app _ (stdSimplex.obj₀Equiv.symm 0,
      (homSpaceFst X x y).app _ (f.app _ z))) = m.app _ (((ihom.ev Δ[1]).app X).app _
        (stdSimplex.obj₀Equiv.symm 0, (homSpaceFst X x y).app _ (f'.app _ z)))
    rw [(homSpace_ev _).1, (homSpace_ev _).1]
  · change m.app _ (((ihom.ev Δ[1]).app X).app _ (stdSimplex.obj₀Equiv.symm 1,
      (homSpaceFst X x y).app _ (f.app _ z))) = m.app _ (((ihom.ev Δ[1]).app X).app _
        (stdSimplex.obj₀Equiv.symm 1, (homSpaceFst X x y).app _ (f'.app _ z)))
    rw [(homSpace_ev _).2, (homSpace_ev _).2]

/-- A map `Δ[1] ⊗ Y ⟶ X` from `x` to `y` gives a map into `homSpace X x y`. -/
noncomputable def homSpaceLift {X Y : SSet.{u}} {x y : X _⦋0⦌} (k : Δ[1] ⊗ Y ⟶ X)
    (h0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Y) ≫ k = const x)
    (h1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Y) ≫ k = const y) :
    Y ⟶ homSpace X x y :=
  pullback.lift (curry k) (stdSimplex.isTerminalObj₀.from Y) (by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, comp_const, ← Category.assoc,
        comp_lift, comp_const, Category.comp_id, ← Category.id_comp (curry k),
        ← lift_whiskerLeft, Category.assoc, ← uncurry_eq, uncurry_curry, h0]
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, comp_const, ← Category.assoc,
        comp_lift, comp_const, Category.comp_id, ← Category.id_comp (curry k),
        ← lift_whiskerLeft, Category.assoc, ← uncurry_eq, uncurry_curry, h1])

end SSet.JoinSliceSanity

namespace SSet

/-- In `Δ¹`, the edge `0 → 1` is an object of `Δ¹/1` (a cone on `κ₁`, apex first). A slice
built with the opposite join order (cocones) or `Δ¹/1` taken under `κ₁` would need `d₁` of the
edge to be `1`.
Catalogue: ht-def-slice-category-at-an-object. -/
theorem sliceOverVertex_stdSimplex_one_edge :
    ∃ v : (sliceOverVertex (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌)) _⦋0⦌,
      (v.1.app (op (WithInitial.of ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0 : Δ[0] _⦋0⦌) :
        Δ[1] _⦋1⦌) = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) :=
  (sliceOverVertex_vertex_iff _ _).2 (by ext i; fin_cases i; rfl)

/-- In `Δ¹`, the edge `0 → 1` is an object of `Δ¹_{0/}` (a cocone under `κ₀`, apex last).
A slice built with the opposite join order (cones) or `Δ¹_{0/}` taken over `κ₀` would need `d₀`
of the edge to be `0`.
Catalogue: ht-def-slice-category-cocones. -/
theorem sliceUnderVertex_stdSimplex_zero_edge :
    ∃ v : (sliceUnderVertex (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)) _⦋0⦌,
      (v.1.app (op (WithInitial.of ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0 : Δ[0] _⦋0⦌) :
        Δ[1] _⦋1⦌) = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) :=
  (sliceUnderVertex_vertex_iff _ _).2 (by ext i; fin_cases i; rfl)

/-- In `Δ¹`, the colimit of the empty diagram is the initial vertex `0`: the vertex of
`Δ¹_{∅/} = Δ¹` at `0` is a colimit, the one at `1` is not.
Catalogue: ht-def-colimit. -/
theorem isColimitVertex_sliceUnder_stdSimplex_one :
    ∀ p : ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1} : SSet.{u}) ⟶ Δ[1],
      ∃ c d : (sliceUnder p) _⦋0⦌,
        (c.1.app (op WithInitial.star) (Types.terminalIso.inv PUnit.unit) : Δ[1] _⦋0⦌) =
          stdSimplex.obj₀Equiv.symm 0 ∧
        (d.1.app (op WithInitial.star) (Types.terminalIso.inv PUnit.unit) : Δ[1] _⦋0⦌) =
          stdSimplex.obj₀Equiv.symm 1 ∧
        IsColimitVertex c ∧ ¬ IsColimitVertex d := by
  intro p
  obtain rfl : p = fromEmpty _ := by ext _ x; exact PEmpty.elim x
  let e := sliceUnderEmptyIso (Δ[1] : SSet.{u})
  have he : ∀ t, e.inv.app _ (e.hom.app (op ⦋0⦌) t) = t := fun t ↦
    congrArg (fun k ↦ k.app (op ⦋0⦌) t) e.hom_inv_id
  refine ⟨e.inv.app _ (stdSimplex.obj₀Equiv.symm 0), e.inv.app _ (stdSimplex.obj₀Equiv.symm 1),
    rfl, rfl, fun d ↦ ?_, fun hd ↦ ?_⟩
  · let g : Δ[1] ⟶ Δ[1] := yonedaEquiv.symm
      (stdSimplex.edge 1 0 (e.hom.app _ d 0) (Fin.zero_le _))
    have g0 : g.app _ (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 0 := by
      ext i; fin_cases i; rfl
    have g1 : g.app _ (stdSimplex.obj₀Equiv.symm 1) = e.hom.app _ d := by
      ext i; fin_cases i; rfl
    have : IsIso (toUnit (homSpace (sliceUnder (fromEmpty Δ[1])) (e.inv.app _
        (stdSimplex.obj₀Equiv.symm 0)) d)) :=
      ⟨⟨homSpaceLift (fst _ _ ≫ g ≫ e.inv)
        (by rw [lift_fst_assoc, ← Category.assoc, const_comp, const_comp, g0])
        (by
          rw [lift_fst_assoc, ← Category.assoc, const_comp, const_comp, g1]
          exact congrArg _ (he d)),
        homSpace_hom_ext e.hom _ _, toUnit_unique _ _⟩⟩
    exact @isWeakEquivalence_of_isIso _ _ _ this
  · obtain ⟨v⟩ := hd.nonempty_homSpace (e.inv.app _ (stdSimplex.obj₀Equiv.symm 0))
    obtain ⟨ε, h1, h0⟩ := homSpace_edge v
    have hm := stdSimplex.monotone_apply (e.hom.app _ ε) (Fin.zero_le 1)
    have c0 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 :=
      SimplexCategory.Hom.ext_zero_left _ _ rfl
    have c1 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 :=
      SimplexCategory.Hom.ext_zero_left _ _ rfl
    have a0 : e.hom.app _ ε 0 = 1 := by
      refine (stdSimplex_app_apply e.hom ε 0).trans ?_
      rw [c0]
      exact congrArg (fun z ↦ (e.hom.app (op ⦋0⦌) z : Δ[1] _⦋0⦌) 0) h1
    have a1 : e.hom.app _ ε 1 = 0 := by
      refine (stdSimplex_app_apply e.hom ε 1).trans ?_
      rw [c1]
      exact congrArg (fun z ↦ (e.hom.app (op ⦋0⦌) z : Δ[1] _⦋0⦌) 0) h0
    simp only at hm
    rw [a0, a1] at hm
    exact absurd hm (by decide)

end SSet

namespace SSet.JoinSliceSanity

/-- `Δ⁰` trivially augmented has at most one simplex over each object of `Δ₊`. -/
instance subsingleton_augmented_point (b : AugmentedSimplexCategoryᵒᵖ) :
    Subsingleton (⟪(Δ[0] : SSet.{u})⟫.obj b) := by
  rcases b with ⟨b | b⟩
  · exact (stdSimplex.objEquiv (n := ⦋0⦌) (m := op b)).injective.subsingleton
  · exact subsingleton_terminal_type

/-- A cone on a vertex (a vertex of the slice over `p : Δ⁰ ⟶ C`) is determined by its leg. -/
lemma sliceOver_ext_leg {C : SSet.{u}} (p : Δ[0] ⟶ C) (v w : (sliceOver p) _⦋0⦌)
    (h : (v.1.app (op (WithInitial.of ⦋0⦌)) pt0 : C _⦋1⦌) =
      w.1.app (op (WithInitial.of ⦋0⦌)) pt0) : v = w := by
  refine Subtype.ext (NatTrans.ext (funext fun b ↦ ?_))
  ext σ
  obtain rfl : σ = ⟪(Δ[0] : SSet.{u})⟫.map (toZero b.unop).op pt0 := Subsingleton.elim _ _
  exact (NatTrans.naturality_apply v.1 (toZero b.unop).op pt0).trans
    ((congrArg _ h).trans (NatTrans.naturality_apply w.1 (toZero b.unop).op pt0).symm)

/-- A cocone under a vertex (a vertex of the slice under `p : Δ⁰ ⟶ C`) is determined by its
leg. -/
lemma sliceUnder_ext_leg {C : SSet.{u}} (p : Δ[0] ⟶ C) (v w : (sliceUnder p) _⦋0⦌)
    (h : (v.1.app (op (WithInitial.of ⦋0⦌)) pt0 : C _⦋1⦌) =
      w.1.app (op (WithInitial.of ⦋0⦌)) pt0) : v = w := by
  refine Subtype.ext (NatTrans.ext (funext fun b ↦ ?_))
  ext σ
  obtain rfl : σ = ⟪(Δ[0] : SSet.{u})⟫.map (toZero b.unop).op pt0 := Subsingleton.elim _ _
  exact (NatTrans.naturality_apply v.1 (toZero b.unop).op pt0).trans
    ((congrArg _ h).trans (NatTrans.naturality_apply w.1 (toZero b.unop).op pt0).symm)

/-- The only edge of `Δ¹` ending at `0` is the degenerate one. -/
lemma stdSimplex_one_edge_eq_of_target_zero (e e' : (Δ[1] : SSet.{u}) _⦋1⦌)
    (h : Δ[1].δ 0 e = stdSimplex.obj₀Equiv.symm 0)
    (h' : Δ[1].δ 0 e' = stdSimplex.obj₀Equiv.symm 0) : e = e' := by
  have key : ∀ a : (Δ[1] : SSet.{u}) _⦋1⦌, Δ[1].δ 0 a = stdSimplex.obj₀Equiv.symm 0 →
      ∀ i, a i = 0 := by
    intro a ha i
    have h1 : a 1 = 0 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0) ha
    have hm := stdSimplex.monotone_apply a (Fin.zero_le 1)
    fin_cases i
    · exact le_antisymm (hm.trans h1.le) (Fin.zero_le _)
    · exact h1
  exact stdSimplex.ext _ _ fun i ↦ (key e h i).trans (key e' h' i).symm

/-- The only edge of `Δ¹` starting at `1` is the degenerate one. -/
lemma stdSimplex_one_edge_eq_of_source_one (e e' : (Δ[1] : SSet.{u}) _⦋1⦌)
    (h : Δ[1].δ 1 e = stdSimplex.obj₀Equiv.symm 1)
    (h' : Δ[1].δ 1 e' = stdSimplex.obj₀Equiv.symm 1) : e = e' := by
  have key : ∀ a : (Δ[1] : SSet.{u}) _⦋1⦌, Δ[1].δ 1 a = stdSimplex.obj₀Equiv.symm 1 →
      ∀ i, a i = 1 := by
    intro a ha i
    have h0 : a 0 = 1 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0) ha
    have hm := stdSimplex.monotone_apply a (Fin.zero_le 1)
    fin_cases i
    · exact h0
    · exact le_antisymm (Fin.le_last _) (h0.symm.le.trans hm)
  exact stdSimplex.ext _ _ fun i ↦ (key e h i).trans (key e' h' i).symm

end SSet.JoinSliceSanity

namespace SSet

/-- Sending an object of `C/x` to its leg is a bijection onto the morphisms of `C` with
target `x`.
Catalogue: ht-def-slice-category-at-an-object. -/
theorem nonempty_sliceOverVertex_vertex_equiv {C : SSet.{u}} (x : C _⦋0⦌) :
    Nonempty ((sliceOverVertex x) _⦋0⦌ ≃ {e : C _⦋1⦌ // C.δ 0 e = x}) :=
  ⟨Equiv.ofBijective (fun v ↦ ⟨v.1.app (op (WithInitial.of ⦋0⦌)) pt0,
      (sliceOver_leg_target _ v pt0).trans (const_app_pt0 x)⟩)
    ⟨fun v w h ↦ sliceOver_ext_leg _ v w (congrArg Subtype.val h), fun e ↦ by
      obtain ⟨v, hv⟩ := (sliceOverVertex_vertex_iff x e.1).2 e.2
      exact ⟨v, Subtype.ext hv⟩⟩⟩

/-- Test (dual): sending an object of `C_{x/}` to its leg is a bijection onto the morphisms of
`C` with source `x`.
Catalogue: ht-def-slice-category-at-an-object. -/
theorem nonempty_sliceUnderVertex_vertex_equiv {C : SSet.{u}} (x : C _⦋0⦌) :
    Nonempty ((sliceUnderVertex x) _⦋0⦌ ≃ {e : C _⦋1⦌ // C.δ 1 e = x}) :=
  ⟨Equiv.ofBijective (fun v ↦ ⟨v.1.app (op (WithInitial.of ⦋0⦌)) pt0,
      (sliceUnder_leg_source _ v pt0).trans (const_app_pt0 x)⟩)
    ⟨fun v w h ↦ sliceUnder_ext_leg _ v w (congrArg Subtype.val h), fun e ↦ by
      obtain ⟨v, hv⟩ := (sliceUnderVertex_vertex_iff x e.1).2 e.2
      exact ⟨v, Subtype.ext hv⟩⟩⟩

/-- Value: `Δ¹/0` has exactly one object, the identity of `0`: no other morphism of `[1]` ends at
`0`. (Morphisms out of `0` there are two, into `1` there are two, and `[1]` has three.)
Catalogue: ht-def-slice-category-at-an-object. -/
theorem sliceOverVertex_stdSimplex_zero_unique :
    Nonempty (Unique
      ((sliceOverVertex (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)) _⦋0⦌)) := by
  obtain ⟨v, -⟩ := (sliceOverVertex_vertex_iff
    (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) (stdSimplex.edge 1 0 0 le_rfl)).2
      (by ext i; fin_cases i; rfl)
  exact ⟨⟨⟨v⟩, fun w ↦ sliceOver_ext_leg _ w v (stdSimplex_one_edge_eq_of_target_zero _ _
    ((sliceOver_leg_target _ w pt0).trans (const_app_pt0 _))
    ((sliceOver_leg_target _ v pt0).trans (const_app_pt0 _)))⟩⟩

/-- Value: `Δ¹_{1/}` has exactly one object, the identity of `1`: no other morphism of `[1]`
starts at `1`.
Catalogue: ht-def-slice-category-at-an-object. -/
theorem sliceUnderVertex_stdSimplex_one_unique :
    Nonempty (Unique
      ((sliceUnderVertex (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌)) _⦋0⦌)) := by
  obtain ⟨v, -⟩ := (sliceUnderVertex_vertex_iff
    (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) (stdSimplex.edge 1 1 1 le_rfl)).2
      (by ext i; fin_cases i; rfl)
  exact ⟨⟨⟨v⟩, fun w ↦ sliceUnder_ext_leg _ w v (stdSimplex_one_edge_eq_of_source_one _ _
    ((sliceUnder_leg_source _ w pt0).trans (const_app_pt0 _))
    ((sliceUnder_leg_source _ v pt0).trans (const_app_pt0 _)))⟩⟩

end SSet

namespace SSet.JoinSliceSanity

/-- A simplex of `Δ[k]` trivially augmented is determined by its map to `[k]` in `Δ₊`. -/
lemma toHom_injective (k : SimplexCategory) (a : AugmentedSimplexCategoryᵒᵖ) :
    Function.Injective (toHom.{u} k a) := fun x x' h ↦ by
  rw [← map_toHom_idPt k a x, ← map_toHom_idPt k a x', h]

/-- A simplex of the slice of cocones on a diagram in a simplex `Δ[k]` is determined by its
apex component: on the other vertices it is given by the diagram. -/
lemma apexMap_app_injective {K : SSet.{u}} {k : ℕ} (p : K ⟶ Δ[k]) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((sliceUnder.apexMap p).app n) := by
  intro s t h
  have h' : s.1.app (op WithInitial.star) (Types.terminalIso.inv PUnit.unit) =
      t.1.app (op WithInitial.star) (Types.terminalIso.inv PUnit.unit) := h
  refine Subtype.ext (NatTrans.ext (funext fun b ↦ ?_))
  ext σ
  rcases b with ⟨b | b⟩
  · let y : AugmentedSimplexCategory := WithInitial.of b ⊗ inclusion.obj n.unop
    let y₀ : AugmentedSimplexCategory := WithInitial.star ⊗ inclusion.obj n.unop
    refine toHom_injective ⦋k⦌ (op y)
      (?_ : toHom ⦋k⦌ (op y) (s.1.app (op (WithInitial.of b)) σ) =
        toHom ⦋k⦌ (op y) (t.1.app (op (WithInitial.of b)) σ))
    refine AugmentedSimplexCategory.tensorObj_hom_ext _ _ ?_ ?_
    · exact (toHom_map ⦋k⦌ (inl (WithInitial.of b) (inclusion.obj n.unop)).op
          (s.1.app (op (WithInitial.of b)) σ)).symm.trans
        ((congrArg (toHom ⦋k⦌ (op (WithInitial.of b))) ((s.2 _ σ).trans (t.2 _ σ).symm)).trans
          (toHom_map ⦋k⦌ (inl (WithInitial.of b) (inclusion.obj n.unop)).op
            (t.1.app (op (WithInitial.of b)) σ)))
    · have key : ∀ r : (sliceUnder p).obj n,
          (WithInitial.starInitial.to (WithInitial.of b) ▷ inclusion.obj n.unop) ≫
            toHom ⦋k⦌ (op y) (r.1.app (op (WithInitial.of b)) σ) =
          toHom ⦋k⦌ (op y₀)
            (r.1.app (op WithInitial.star) (Types.terminalIso.inv PUnit.unit)) := fun r ↦
        (toHom_map ⦋k⦌ (WithInitial.starInitial.to (WithInitial.of b) ▷
          inclusion.obj n.unop).op (r.1.app (op (WithInitial.of b)) σ)).symm.trans
          (congrArg (toHom ⦋k⦌ (op y₀)) ((NatTrans.naturality_apply r.1
            (WithInitial.starInitial.to (WithInitial.of b)).op σ).symm.trans
            (congrArg (r.1.app (op WithInitial.star))
              (Subsingleton.elim (α := ⊤_ (Type u)) _ _))))
      simp only [AugmentedSimplexCategory.inr, Category.assoc]
      exact congrArg _ ((key s).trans ((congrArg _ h').trans (key t).symm))
  · exact (congrArg (s.1.app (op WithInitial.star))
      (Subsingleton.elim (α := ⊤_ (Type u)) _ _)).trans
      (h'.trans (congrArg (t.1.app (op WithInitial.star))
        (Subsingleton.elim (α := ⊤_ (Type u)) _ _)))

/-- Maps into the slice of cocones on a diagram in `Δ[k]` are determined by their values on
vertices. -/
lemma hom_ext_of_vertices {K : SSet.{u}} {k : ℕ} (p : K ⟶ Δ[k]) {A : SSet.{u}}
    (F G : A ⟶ sliceUnder p) (h : ∀ a : A _⦋0⦌, F.app _ a = G.app _ a) : F = G := by
  have hm : F ≫ sliceUnder.apexMap p = G ≫ sliceUnder.apexMap p :=
    hom_ext_stdSimplex fun a ↦ congrArg ((sliceUnder.apexMap p).app _) (h a)
  ext n a
  exact apexMap_app_injective p n (congrArg (fun φ ↦ φ.app n a) hm)

end SSet.JoinSliceSanity

namespace SSet

/-- Instance (a diagram that is not empty): on the one-point diagram at the vertex `1` of `Δ¹`
every cocone is a colimit vertex (there is exactly one, the edge `1 → 1`), and its apex is `1`.
The vertex `1` is not a colimit of the empty diagram in `Δ¹`
(`isColimitVertex_sliceUnder_stdSimplex_one`): the mapping spaces are those of the slice of
cocones, not those of `Δ¹`.
Catalogue: ht-def-colimit. -/
theorem isColimitVertex_sliceUnderVertex_stdSimplex_one
    (c : (sliceUnderVertex (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌)) _⦋0⦌) :
    (c.1.app (op WithInitial.star) (Types.terminalIso.inv PUnit.unit) : Δ[1] _⦋0⦌) =
        stdSimplex.obj₀Equiv.symm 1 ∧ IsColimitVertex c := by
  refine ⟨?_, fun d ↦ ?_⟩
  · have hle := stdSimplex_edge_le (Edge.mk (c.1.app (op (WithInitial.of ⦋0⦌)) pt0 : Δ[1] _⦋1⦌)
      (sliceUnder.δ_one_leg _ c pt0) (sliceUnder.δ_zero_leg _ c pt0))
    rw [const_app_pt0] at hle
    exact (Equiv.eq_symm_apply _).2 (le_antisymm (Fin.le_last _) hle)
  · obtain ⟨hu⟩ := sliceUnderVertex_stdSimplex_one_unique.{u}
    obtain rfl : c = d := (hu.uniq c).trans (hu.uniq d).symm
    have hT := isTerminalHomSpaceOfVertexSeparated
      (fun F G h ↦ hom_ext_of_vertices (const (stdSimplex.obj₀Equiv.symm 1)) F G h) (const c)
      (const_app_vertex c _) (const_app_vertex c _)
    exact @isWeakEquivalence_of_isIso _ _ _ ⟨⟨hT.from _, hT.hom_ext _ _, toUnit_unique _ _⟩⟩

/-- Agreement (join form): `C/x` is Joyal's slice `SSet.slice` of `C` over the map `Δ⁰ ⟶ C` at
`x`, whose `n`-simplices are the maps `Δⁿ ⋆ Δ⁰ ⟶ C` restricting to that map on `Δ⁰`.
Catalogue: ht-def-slice-category-at-an-object. -/
theorem nonempty_sliceOverVertex_iso_slice {C : SSet.{u}} (x : C _⦋0⦌) :
    Nonempty (sliceOverVertex x ≅ slice (const x : Δ[0] ⟶ C)) :=
  ⟨sliceOverIsoSlice _⟩

/-- Agreement (join form, dual): `C_{x/}` is Joyal's slice `SSet.coslice` of `C` under the map
`Δ⁰ ⟶ C` at `x`, whose `n`-simplices are the maps `Δ⁰ ⋆ Δⁿ ⟶ C` restricting to that map on `Δ⁰`.
Catalogue: ht-def-slice-category-at-an-object. -/
theorem nonempty_sliceUnderVertex_iso_coslice {C : SSet.{u}} (x : C _⦋0⦌) :
    Nonempty (sliceUnderVertex x ≅ coslice (const x : Δ[0] ⟶ C)) :=
  ⟨sliceUnderIsoCoslice _⟩

end SSet

namespace SSet.JoinSliceSanity

/-- A trivial fibration is a weak equivalence: it has a section that is a homotopy inverse. -/
lemma isWeakEquivalence_of_trivialFibration {S T : SSet.{u}} (f : S ⟶ T)
    (hf : trivialFibrations f) : IsWeakEquivalence f := by
  obtain ⟨s, H, hs, h0, h1, -⟩ := exists_section_homotopy f
    fun n ↦ hf _ (MorphismProperty.monomorphisms.infer_property _)
  intro L _
  refine ⟨fun g ↦ ⟨s ≫ g, .rel _ _ ⟨?_⟩⟩, fun h h' hh ↦ ?_⟩
  · simpa only [Category.assoc, Category.id_comp] using homotopyPostcomp (homotopyMk H h0 h1) g
  · have key := eqvGen_homotopy_precomp s hh
    simpa only [← Category.assoc, hs, Category.id_comp] using key

end SSet.JoinSliceSanity

namespace SSet

universe v

/-- Value (the classical notion given back): in the nerve of a category `D`, a cocone on the empty
diagram is a colimit vertex exactly when its apex is an initial object of `D`, an object with
exactly one morphism to every object.
Catalogue: ht-def-colimit. -/
theorem isColimitVertex_nerve_iff_isInitial {D : Type u} [Category.{v} D] {K : SSet.{max u v}}
    (hK : IsInitial K) (p : K ⟶ nerve D) (c : (sliceUnder p) _⦋0⦌) :
    IsColimitVertex c ↔ Nonempty (IsInitial (nerveEquiv (sliceUnder.apex c))) := by
  have := sliceUnder.isIso_apexMap hK p
  exact (isWeakEquivalence_toUnit_homSpace_iff_of_iso (asIso (sliceUnder.apexMap p)) c).symm.trans
    ((iff_of_eq (congrArg (fun z ↦ ∀ w, IsWeakEquivalence (toUnit (homSpace (nerve D) z w)))
      (Equiv.symm_apply_apply nerveEquiv (sliceUnder.apex c)).symm)).trans
      (isWeakEquivalence_toUnit_homSpace_nerve_iff_isInitial _))

/-- Non-instance (the mapping spaces are contractible, not merely inhabited): in the nerve of a
monoid `M` with two distinct elements (a category with one object `∗`) the empty diagram has a
cocone, every cocone maps to every cocone, and none is a colimit vertex: `Map(∗, ∗)` is the
discrete set `M`, which is not weakly contractible.
Catalogue: ht-def-colimit. -/
theorem not_isColimitVertex_nerve_singleObj {M : Type u} [Monoid M] [Nontrivial M] {K : SSet.{u}}
    (hK : IsInitial K) (p : K ⟶ nerve (SingleObj M)) :
    Nonempty ((sliceUnder p) _⦋0⦌) ∧ ∀ c : (sliceUnder p) _⦋0⦌,
      (∀ d : (sliceUnder p) _⦋0⦌, Nonempty ((homSpace (sliceUnder p) c d) _⦋0⦌)) ∧
        ¬ IsColimitVertex c := by
  refine ⟨(sliceUnder.exists_apex_eq hK p (nerveEquiv.symm (SingleObj.star M))).elim
    fun c _ ↦ ⟨c⟩, fun c ↦ ⟨fun d ↦ ?_, fun h ↦ ?_⟩⟩
  · obtain rfl : c = d :=
      (sliceUnder.apexMap_app_bijective hK p _).1 (nerveEquiv.injective (Subsingleton.elim _ _))
    exact nonempty_homSpace_of_edge (Edge.id c)
  · obtain ⟨hI⟩ := (isColimitVertex_nerve_iff_isInitial hK p c).1 h
    obtain ⟨a, b, hab⟩ := exists_pair_ne M
    exact hab (hI.hom_ext (show nerveEquiv (sliceUnder.apex c) ⟶ nerveEquiv (sliceUnder.apex c)
      from a) b)

/-- Property (uniqueness of the comparison map): the mapping space from a colimit vertex to any
cocone has exactly one connected component; there is a map from the colimit to the cocone, and any
two such maps are joined by a chain of edges of the mapping space.
Catalogue: ht-def-colimit. -/
theorem IsColimitVertex.nonempty_unique_π₀_homSpace {K C : SSet.{u}} {p : K ⟶ C}
    {c : (sliceUnder p) _⦋0⦌} (hc : IsColimitVertex c) (d : (sliceUnder p) _⦋0⦌) :
    Nonempty (Unique (π₀ (homSpace (sliceUnder p) c d))) := by
  obtain ⟨v⟩ := hc.nonempty_homSpace d
  refine ⟨⟨⟨π₀.mk v⟩, fun w ↦ ?_⟩⟩
  obtain ⟨w, rfl⟩ := π₀.mk_surjective w
  exact π₀_mk_eq_of_isWeakEquivalence_toUnit (hc d) w v

/-- Property (uniqueness of the colimit, classical case): in the nerve of a category, the apexes
of two colimit vertices of the empty diagram are isomorphic, by exactly one isomorphism.
Catalogue: ht-def-colimit. -/
theorem isColimitVertex_nerve_unique_iso {D : Type u} [Category.{v} D] {K : SSet.{max u v}}
    (hK : IsInitial K) (p : K ⟶ nerve D) {c c' : (sliceUnder p) _⦋0⦌} (hc : IsColimitVertex c)
    (hc' : IsColimitVertex c') :
    Nonempty (Unique (nerveEquiv (sliceUnder.apex c) ≅ nerveEquiv (sliceUnder.apex c'))) := by
  obtain ⟨h⟩ := (isColimitVertex_nerve_iff_isInitial hK p c).1 hc
  obtain ⟨h'⟩ := (isColimitVertex_nerve_iff_isInitial hK p c').1 hc'
  exact ⟨⟨⟨h.uniqueUpToIso h'⟩, fun e ↦ Iso.ext (h.hom_ext _ _)⟩⟩

/-- Agreement: an initial vertex of the slice of cocones in the sense of `SSet.IsHomInitial`
(every map `Map(c, d) ⟶ Δ⁰` is a trivial fibration, so `Map(c, d)` is a contractible Kan complex)
is a colimit vertex.
Catalogue: ht-def-colimit. -/
theorem isColimitVertex_of_isHomInitial {K C : SSet.{u}} {p : K ⟶ C} {c : (sliceUnder p) _⦋0⦌}
    (hc : IsHomInitial (sliceUnder p) c) : IsColimitVertex c :=
  fun d ↦ isWeakEquivalence_of_trivialFibration _ (hc d)

/-- Agreement (the notion of the source given back): a cocone `c` whose mapping spaces `Map(c, d)`
are Kan complexes is a colimit vertex exactly when it is an initial vertex of the slice of cocones
in the sense of `SSet.IsHomInitial`, that is, when every `Map(c, d)` is a contractible Kan complex:
a weakly contractible Kan complex is contractible. (The mapping spaces of an ∞-category are Kan
complexes; that is not proved here.)
Catalogue: ht-def-colimit. -/
theorem isColimitVertex_iff_isHomInitial_of_kanComplex {K C : SSet.{u}} {p : K ⟶ C}
    (c : (sliceUnder p) _⦋0⦌)
    (hc : ∀ d : (sliceUnder p) _⦋0⦌, KanComplex (homSpace (sliceUnder p) c d)) :
    IsColimitVertex c ↔ IsHomInitial (sliceUnder p) c :=
  ⟨fun h d ↦ have := hc d; trivialFibrations_toUnit_of_isWeakEquivalence (h d),
    isColimitVertex_of_isHomInitial⟩

/-- Agreement (classical case): in the nerve of a category, the colimit vertices of the empty
diagram are the initial vertices of the slice of cocones in the sense of `SSet.IsHomInitial`.
Catalogue: ht-def-colimit. -/
theorem isColimitVertex_nerve_iff_isHomInitial {D : Type u} [Category.{v} D] {K : SSet.{max u v}}
    (hK : IsInitial K) (p : K ⟶ nerve D) (c : (sliceUnder p) _⦋0⦌) :
    IsColimitVertex c ↔ IsHomInitial (sliceUnder p) c :=
  (isColimitVertex_nerve_iff_isInitial hK p c).trans
    (((sliceUnder.isHomInitial_iff_apex hK p c).trans
      ((iff_of_eq (congrArg (IsHomInitial (nerve D))
        (Equiv.symm_apply_apply nerveEquiv (sliceUnder.apex c)).symm)).trans
        (isHomInitial_nerve_iff_isInitial _))).symm)

end SSet

namespace SSet

universe w

/-- Value (the classical notion given back, for a diagram of any shape): under the nerve of a
functor `F : J ⥤ D` every vertex of the slice of cocones has the apex and the legs of a cocone
`s` under `F`, and it is a colimit vertex exactly when `s` is a colimit cocone of `F`.
Catalogue: ht-def-colimit. -/
theorem isColimitVertex_nerveMap_iff_isColimit {J D : Type (max u w)} [Category.{w} J]
    [Category.{w} D] (F : J ⥤ D) (c : (sliceUnder (nerveMap F)) _⦋0⦌) :
    ∃ s : Cocone F, sliceUnder.apex c = nerveEquiv.symm s.pt ∧
      (∀ j : J, (c.1.app (op (WithInitial.of ⦋0⦌)) (nerveEquiv.symm j) : (nerve D) _⦋1⦌) =
        ComposableArrows.mk₁ (s.ι.app j)) ∧
      (IsColimitVertex c ↔ Nonempty (IsColimit s)) :=
  sliceUnder.exists_cocone_nerveMap F c

namespace JoinSliceSanity

/-- The diagram with the two objects `{1}` and `{2}` in the poset of finite sets of natural
numbers. -/
def singletonPair : Discrete WalkingPair ⥤ Finset ℕ := pair {1} {2}

/-- The cocone on `{1}` and `{2}` at a common upper bound `U`. -/
def boundCocone (U : Finset ℕ) (h1 : ({1} : Finset ℕ) ⊆ U) (h2 : ({2} : Finset ℕ) ⊆ U) :
    Cocone singletonPair :=
  BinaryCofan.mk (homOfLE (show ({1} : Finset ℕ) ≤ U from h1))
    (homOfLE (show ({2} : Finset ℕ) ≤ U from h2))

/-- The set `{1, 2}` contains both singletons. -/
theorem singletons_subset_pair :
    ({1} : Finset ℕ) ⊆ {1, 2} ∧ ({2} : Finset ℕ) ⊆ {1, 2} := by decide

/-- The set `{1, 2, 3}` contains both singletons. -/
theorem singletons_subset_triple :
    ({1} : Finset ℕ) ⊆ {1, 2, 3} ∧ ({2} : Finset ℕ) ⊆ {1, 2, 3} := by decide

end JoinSliceSanity

open JoinSliceSanity in
/-- Instance with two vertices and a non-instance: in the nerve of the poset of finite sets of
natural numbers the diagram with the vertices `{1}` and `{2}` has a colimit vertex with apex their
union `{1, 2}`, and its cocone with apex the larger bound `{1, 2, 3}` is not a colimit vertex.
Catalogue: ht-def-colimit. -/
theorem isColimitVertex_pair_finset :
    (∃ c : (sliceUnder (nerveMap singletonPair)) _⦋0⦌,
      sliceUnder.apex c = nerveEquiv.symm ({1, 2} : Finset ℕ) ∧ IsColimitVertex c) ∧
    ∃ d : (sliceUnder (nerveMap singletonPair)) _⦋0⦌,
      sliceUnder.apex d = nerveEquiv.symm ({1, 2, 3} : Finset ℕ) ∧ ¬ IsColimitVertex d := by
  constructor
  · obtain ⟨c, hc, -, hiff⟩ := sliceUnder.exists_vertex_nerveMap singletonPair
      (boundCocone {1, 2} singletons_subset_pair.1 singletons_subset_pair.2)
    exact ⟨c, hc, hiff.2
      ⟨{ desc := fun t => homOfLE (show ({1, 2} : Finset ℕ) ≤ t.pt from
          Finset.insert_subset_iff.2
            ⟨Finset.singleton_subset_iff.1 (leOfHom (t.ι.app ⟨WalkingPair.left⟩)),
              leOfHom (t.ι.app ⟨WalkingPair.right⟩)⟩)
         fac := fun _ _ => rfl
         uniq := fun _ _ _ => rfl }⟩⟩
  · obtain ⟨d, hd, -, hiff⟩ := sliceUnder.exists_vertex_nerveMap singletonPair
      (boundCocone {1, 2, 3} singletons_subset_triple.1 singletons_subset_triple.2)
    refine ⟨d, hd, fun h => ?_⟩
    obtain ⟨hs⟩ := hiff.1 h
    have h32 : ({1, 2, 3} : Finset ℕ) ⊆ {1, 2} := leOfHom
      (hs.desc (boundCocone {1, 2} singletons_subset_pair.1 singletons_subset_pair.2))
    exact absurd h32 (by decide)

end SSet
