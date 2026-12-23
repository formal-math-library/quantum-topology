import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Algebra
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.Cells

/-!
# Transformations of diagrams of families from their members

A 1-cell between finite families of finitely cocomplete categories that keeps the indices is a
family of functors between their members, and transformations of the products of the families of two
diagrams by such 1-cells are transformations of the diagrams.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.ofMembers`: the 1-cell that functors between the members form.
* `ComparisonTheorems.TCPresentation.exists_functor_comp_eval_eq`: a coordinate of a 1-cell that depends
  on one variable is a functor of it.
* `ComparisonTheorems.TCPresentation.KeepsIndices`: the transformations that keep the indices.
* `ComparisonTheorems.TCPresentation.exists_totalFunctor_obj_eq`: transformations of products of families
  as transformations of diagrams.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃ w

open CategoryTheory Limits Simplicial SSet Canon Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

section RightExact

variable {k : Type w} [CommRing k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E]

/-- A composite of right exact linear functors is one. -/
theorem isRightExactLinear_comp {F : C ⥤ D} {G : D ⥤ E} (hF : IsRightExactLinear k F)
    (hG : IsRightExactLinear k G) : IsRightExactLinear k (F ⋙ G) := by
  obtain ⟨_, _, _⟩ := hF
  obtain ⟨_, _, _⟩ := hG
  exact ⟨inferInstance, inferInstance, comp_preservesFiniteColimits F G⟩

/-- The inverse of a linear equivalence is right exact and linear. -/
theorem isRightExactLinear_inv {F : C ⥤ D} [F.IsEquivalence] (hF : IsRightExactLinear k F) :
    IsRightExactLinear k F.inv := by
  obtain ⟨_, _, _⟩ := hF
  have : F.asEquivalence.functor.Additive := ‹F.Additive›
  have : F.asEquivalence.functor.Linear k := ‹F.Linear k›
  exact ⟨inferInstanceAs F.asEquivalence.inverse.Additive,
    inferInstanceAs (F.asEquivalence.inverse.Linear k), inferInstance⟩

end RightExact

section Members

open PrTensor (single single_comp_eval_self)

variable {k : Type w} [CommRing k] {X Y : RexOp.{w} k}

/-- The 1-cell between families of the same size that right exact linear functors between their
members form. -/
def ofMembers (h : Y.size = X.size) (F : ∀ j : Fin Y.size, X.cat (Fin.cast h j) ⥤ Y.cat j)
    (hF : ∀ j, IsRightExactLinear k (F j)) : X ⟶ Y :=
  ⟨(fun i => some (Fin.cast h.symm i),
    Functor.pi' fun j => Pi.eval (fun i => (X.cat i : Type (w + 1))) (Fin.cast h j) ⋙ F j),
    fun j => by
      refine ⟨Pi.eval (fun i : {i : Fin X.size // some (Fin.cast h.symm i) = some j} =>
        (X.cat i.1 : Type (w + 1))) ⟨Fin.cast h j, rfl⟩ ⋙ F j, fun i x => ?_, rfl⟩
      obtain rfl : i = ⟨Fin.cast h j, rfl⟩ := Subtype.ext
        (congrArg (Fin.cast h) (Option.some_injective _ i.2))
      rw [← Functor.assoc, single_comp_eval_self]
      exact ⟨(hF j).additive, (hF j).linear, (hF j).preservesFiniteColimits⟩⟩

/-- The identity is the substitution of the only variable. -/
theorem eval_comp_single_eq_id {I : Type} [DecidableEq I] {C : I → Type u₁}
    [∀ i, Category.{v₁} (C i)] (x : ∀ i, C i) (i : I) (h : ∀ j, j = i) :
    Pi.eval C i ⋙ single x i = 𝟭 (∀ i, C i) :=
  Functor.pi_ext _ _ fun j => by
    obtain rfl := h j
    rw [Functor.assoc, single_comp_eval_self]
    rfl

/-- A coordinate of a 1-cell that depends on one variable is a right exact linear functor of it. -/
theorem exists_functor_comp_eval_eq (f : X ⟶ Y) {i : Fin X.size} {j : Fin Y.size}
    (hi : f.index i = some j) (h : ∀ i' : Fin X.size, f.index i' = some j → i' = i) :
    ∃ F : X.cat i ⥤ Y.cat j, IsRightExactLinear k F ∧
      f.functor ⋙ Pi.eval (fun j => (Y.cat j : Type (w + 1))) j =
        Pi.eval (fun i => (X.cat i : Type (w + 1))) i ⋙ F := by
  obtain ⟨G, hG, e⟩ := f.2 j
  let x (i' : {i : Fin X.size // f.index i = some j}) : X.cat i'.1 :=
    (RexOp.nonempty_cat X i'.1).some
  obtain ⟨h₁, h₂, h₃⟩ := hG ⟨i, hi⟩ x
  exact ⟨single x ⟨i, hi⟩ ⋙ G, ⟨h₁, h₂, h₃⟩, e.trans
    (congrArg (Pi.comap (fun i => (X.cat i : Type (w + 1))) Subtype.val ⋙ · ⋙ G)
      (eval_comp_single_eq_id x ⟨i, hi⟩ fun i' => Subtype.ext (h i'.1 i'.2)).symm)⟩

end Members

variable {k : Type w} [CommRing k] {K : SSet.{w + 2}} {X Y Z : Diagrams K (RexOp.{w} k)}

/-- Two diagrams of families have the same maps of indices. -/
def SameIndices (X Y : Diagrams K (RexOp.{w} k)) : Prop :=
  ∀ ⦃s s' : K _⦋0⦌⦄ (e : Edge s s') (i : Fin (X.as.obj s).size) (j : Fin (Y.as.obj s).size),
    (i : ℕ) = j → ((X.as.map e).index i).map Fin.val = ((Y.as.map e).index j).map Fin.val

/-- A transformation of diagrams of families keeps the indices. -/
def KeepsIndices (σ : X ⟶ Y) : Prop :=
  ∀ (s : K _⦋0⦌) (i : Fin (X.as.obj s).size), ((σ.app s).index i).map Fin.val = some (i : ℕ)

/-- Transformations that keep the indices have the same maps of indices. -/
theorem KeepsIndices.index_eq {σ τ : X ⟶ Y} (hσ : KeepsIndices σ) (hτ : KeepsIndices τ)
    (s : K _⦋0⦌) : (σ.app s).index = (τ.app s).index :=
  funext fun i => Option.map_injective Fin.val_injective ((hσ s i).trans (hτ s i).symm)

/-- The identity keeps the indices. -/
theorem keepsIndices_id (X : Diagrams K (RexOp.{w} k)) : KeepsIndices (𝟙 X) :=
  fun _ _ => rfl

/-- A composite of transformations that keep the indices keeps them. -/
theorem KeepsIndices.comp {σ : X ⟶ Y} {τ : Y ⟶ Z} (hσ : KeepsIndices σ) (hτ : KeepsIndices τ) :
    KeepsIndices (σ ≫ τ) := fun s i => by
  obtain ⟨j, hj, hj'⟩ := Option.map_eq_some_iff.1 (hσ s i)
  have h : ((σ ≫ τ).app s).index i = (τ.app s).index j := by
    change ((σ.app s).index i).bind (τ.app s).index = _
    rw [hj]
    rfl
  rw [h, hτ, hj']

end ComparisonTheorems.TCPresentation

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k] {K : SSet.{w + 2}} {X Y Z : Diagrams K (RexOp.{w} k)}

/-- Isomorphisms are moved to the other side of an equation. -/
theorem comp_inv_eq_id_comp {C : Type*} [Category C] {x₀ x₁ x₂ y₀ y₁ : C} {a : x₂ ⟶ y₀}
    {c : x₀ ⟶ y₁} (i : x₀ ≅ x₁) (j : x₁ ≅ x₂) (l : y₁ ≅ y₀) (h : c ≫ l.hom = i.hom ≫ j.hom ≫ a) :
    a ≫ l.inv = 𝟙 _ ≫ j.inv ≫ 𝟙 _ ≫ i.inv ≫ 𝟙 _ ≫ c := by
  rw [Iso.comp_inv_eq]
  simp [h]

/-- A transformation of the products of families is one of the diagrams of families if its functors
are 1-cells that are compatible with the maps of indices. -/
theorem exists_totalFunctor_obj_eq (f : ∀ s, X.as.obj s ⟶ Y.as.obj s)
    (φ : CatTrans (totalDiagram X.as) (totalDiagram Y.as)) (hφ : ∀ s, φ.app s = (f s).functor)
    (h : ∀ {s s' : K _⦋0⦌} (e : Edge s s'),
      (X.as.map e).index ≫ (f s').index = (f s).index ≫ (Y.as.map e).index) :
    ∃ σ : X ⟶ Y, (∀ s, σ.app s = f s) ∧ totalFunctor.obj σ = φ := by
  obtain ⟨F, N, hN⟩ := φ
  obtain rfl : F = fun s => (f s).functor := funext hφ
  refine ⟨⟨f, fun e => RexOp.isoMk (N e).symm (h e), fun {x y z e e' g} t =>
    RexOp.hom₂_ext (NatTrans.ext (funext fun p => ?_))⟩, fun _ => rfl, rfl⟩
  exact comp_inv_eq_id_comp ((Y.as.map e').functor.mapIso ((N e).app p))
    ((N e').app ((X.as.map e).functor.obj p)) ((N g).app p) (hN t p)

/-- An equation with more identities. -/
theorem comp_eq_comp_ids {C : Type*} [Category C] {x y z : C} {a : x ⟶ y} {b : y ⟶ z} :
    a ≫ b = (((𝟙 x ≫ a) ≫ 𝟙 y) ≫ b) ≫ 𝟙 z := by
  simp

/-- The transformation of the products of families of a composite is the composite. -/
def totalFunctorComp (σ : X ⟶ Y) (τ : Y ⟶ Z) :
    totalFunctor.obj (σ ≫ τ) ≅ (totalFunctor.obj σ).comp (totalFunctor.obj τ) :=
  CatTrans.isoMk (fun _ => Iso.refl _) fun {x y} e p => by
    have h : ((totalFunctor.obj (σ ≫ τ)).naturality e).hom.app p =
        (((totalFunctor.obj σ).comp (totalFunctor.obj τ)).naturality e).hom.app p :=
      (comp_eq_comp_ids (a := ((totalFunctor.obj τ).naturality e).hom.app ((σ.app x).functor.obj p))
        (b := ((totalFunctor.obj τ).app y).map
          (((totalFunctor.obj σ).naturality e).hom.app p))).symm.trans
        (CatTrans.compNaturality_hom_app (totalFunctor.obj σ) (totalFunctor.obj τ) e p).symm
    exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
      ((Category.id_comp _).trans (h.symm.trans (Category.comp_id _).symm))

end ComparisonTheorems.TCPresentation
