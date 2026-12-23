/-
Equivalences over identities from equivalences of products.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.DiagramEdges

/-!
# Equivalences over identities from equivalences of products

A 1-cell between finite families of finitely cocomplete categories that keeps the indices is a
family of functors between their members.  If its functor between the products is an equivalence, so
are the functors between the members, and the 1-cell is an equivalence over an identity.

## Main results

* `ComparisonTheorems.TCPresentation.exists_inverse`: the inverse of the 1-cell.
* `ComparisonTheorems.TCPresentation.isUnitCell_const`: the constant chain on the 1-cell is an equivalence
  over an identity.
-/

universe w v u

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve
open PrTensor (single single_comp_eval_self single_comp_eval_of_ne single_comp_eq_of_const)

namespace ComparisonTheorems.TCPresentation

/-- If a functor between products is an equivalence and its coordinates are functors of one variable
each, these are equivalences. -/
theorem isEquivalence_of_comp_eval_eq {I J : Type} [DecidableEq I] [DecidableEq J]
    {C : I → Type u} [∀ i, Category.{v} (C i)] {D : J → Type u} [∀ j, Category.{v} (D j)]
    {P : (∀ i, C i) ⥤ (∀ j, D j)} [P.IsEquivalence] (x : ∀ i, C i) {π : J → I}
    (hπ : Function.Injective π) {F : ∀ j, C (π j) ⥤ D j}
    (h : ∀ j, P ⋙ Pi.eval D j = Pi.eval C (π j) ⋙ F j) (j : J) : (F j).IsEquivalence := by
  have h₁ : single x (π j) ⋙ P ⋙ Pi.eval D j = F j := by
    rw [h, ← Functor.assoc, single_comp_eval_self]
    rfl
  have h₂ : single x (π j) ⋙ P = F j ⋙ single (P.obj x) j := by
    refine (single_comp_eq_of_const P x (π j) j fun j' hj => ?_).trans
      (congrArg (· ⋙ single (P.obj x) j) h₁)
    rw [h, ← Functor.assoc, single_comp_eval_of_ne x (hπ.ne hj)]
    exact (const_comp_eq _ _).trans
      (congrArg (Functor.const _).obj (Functor.congr_obj (h j') x).symm)
  refine .mk' (single (P.obj x) j ⋙ P.inv ⋙ Pi.eval C (π j)) ?_ ?_
  · exact eqToIso (single_comp_eval_self x (π j)).symm ≪≫
      Functor.isoWhiskerLeft (single x (π j))
        (Functor.isoWhiskerRight P.asEquivalence.unitIso (Pi.eval C (π j))) ≪≫
      eqToIso (congrArg (· ⋙ P.inv ⋙ Pi.eval C (π j)) h₂)
  · exact eqToIso (congrArg (single (P.obj x) j ⋙ P.inv ⋙ ·) (h j).symm) ≪≫
      Functor.isoWhiskerLeft (single (P.obj x) j)
        (Functor.isoWhiskerRight P.asEquivalence.counitIso (Pi.eval D j)) ≪≫
      eqToIso (single_comp_eval_self (P.obj x) j)

variable {k : Type w} [Field k] {x y : RexOp.{w} k}

/-- A 1-cell between families of the same size that keeps the indices and is an equivalence of
products has an inverse up to isomorphism. -/
theorem exists_inverse {f : x ⟶ y} (hs : x.size = y.size) [f.functor.IsEquivalence]
    (hi : ∀ i, (f.index i).map Fin.val = some (i : ℕ)) :
    ∃ g : y ⟶ x, Nonempty (f ≫ g ≅ 𝟙 x) ∧ Nonempty (g ≫ f ≅ 𝟙 y) := by
  have hi (i) : f.index i = some (Fin.cast hs i) := Option.map_injective Fin.val_injective (hi i)
  choose F hF h using fun j : Fin y.size => exists_functor_comp_eval_eq f
    (i := Fin.cast hs.symm j) (hi _) fun i' h' => Fin.cast_injective hs
      (Option.some_injective _ ((hi i').symm.trans h'))
  have := isEquivalence_of_comp_eval_eq (fun i => (RexOp.nonempty_cat x i).some)
    (Fin.cast_injective hs.symm) h
  obtain rfl : f = ofMembers hs.symm F hF :=
    RexOp.hom_ext (funext hi) (Functor.pi_ext _ _ h)
  refine ⟨ofMembers hs (fun i => (F (Fin.cast hs i)).inv) fun i => isRightExactLinear_inv (hF _),
    ⟨RexOp.isoMk (NatIso.ofComponents (fun p => Pi.isoMk fun i =>
      (F (Fin.cast hs i)).asEquivalence.unitIso.symm.app (p i)) fun a => funext fun i =>
        (F (Fin.cast hs i)).asEquivalence.unitIso.inv.naturality (a i)) rfl⟩,
    ⟨RexOp.isoMk (NatIso.ofComponents (fun p => Pi.isoMk fun j =>
      (F j).asEquivalence.counitIso.app (p j)) fun a => funext fun j =>
        (F j).asEquivalence.counitIso.hom.naturality (a j)) rfl⟩⟩

/-- The constant chain on a 1-cell between families of the same size that keeps the indices and is
an equivalence of products is an equivalence over an identity. -/
theorem isUnitCell_const {l : SimplexCategory} {f : x ⟶ y} (hs : x.size = y.size)
    (hf : f.functor.IsEquivalence) (hi : ∀ i, (f.index i).map Fin.val = some (i : ℕ)) :
    IsUnitCell (Chains.const l f) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := exists_inverse hs hi
  refine ⟨isEquivalenceEdge_cellEdge (g := Chains.const l g)
    (NatIso.ofComponents (fun _ => η) fun _ => ?_) (NatIso.ofComponents (fun _ => ε) fun _ => ?_),
      mk₁_finPtd_eq rfl hs.symm fun i j hij => (hi i).trans (congrArg some hij)⟩
  · change (𝟙 f ▷ g ≫ f ◁ 𝟙 g) ≫ η.hom = η.hom ≫ 𝟙 (𝟙 x)
    simp
  · change (𝟙 g ▷ f ≫ g ◁ 𝟙 f) ≫ ε.hom = ε.hom ≫ 𝟙 (𝟙 y)
    simp

end ComparisonTheorems.TCPresentation
