/-
Symmetric monoidal bicategories with strict homomorphisms are monadic over 2-globular sets.
-/
import Canon.Lemmas.ComplementaryLemmas.StrictSymBicat.AlgebraOperations
import Canon.CategoryTheory.Monad.Monadic

/-!
# Symmetric monoidal bicategories are monadic over 2-globular sets

* `ComplementaryLemmas.StrictSymBicat.algebraIso`: an algebra of the monad is isomorphic to the algebra
  given by its symmetric monoidal bicategory.
* `ComplementaryLemmas.StrictSymBicat.isMonadic_adjunction`: the adjunction between symmetric monoidal
  bicategories with strict homomorphisms and 2-globular sets is monadic.
-/

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.StrictSymBicat

open CellTypes

variable (A : adjunction.toMonad.Algebra)

/-- The cells of an algebra, as cells of its symmetric monoidal bicategory. -/
noncomputable def selfOf : (gens A).Map (.ofBicat (ofAlgebra A).of) :=
  ⟨fun a => a, fun f => f, fun η => η⟩

theorem cell_ofAlgebra {a b : (ops A).Obj} {f g : (ops A).Hom a b} (x : SymCell (ops₁ A) f g) :
    (SymOps.ofBicat (ofAlgebra A).of).cell x = (ops A).cell x ∧
      (SymOps.ofBicat (ofAlgebra A).of).cellInv x = (ops A).cellInv x := by
  cases x <;> exact ⟨rfl, rfl⟩

theorem eval₂_selfOf {v w : (gens A).Word} {p q : (gens A).Path₁ v w} (x : (gens A).Path₂ p q) :
    (selfOf A).eval₂ x = (self A).eval₂ x := by
  induction x with
  | of η => rfl
  | id p => rfl
  | vcomp x y hx hy => exact congrArg₂ (ops A).vcomp hx hy
  | whiskerLeft f x hx => exact congrArg ((ops A).whiskerLeft ((self A).eval₁ f)) hx
  | whiskerRight x f hx => exact congrArg (fun x => (ops A).whiskerRight x ((self A).eval₁ f)) hx
  | tensor x y hx hy => exact congrArg₂ (ops A).tensor₂ hx hy
  | cell x => exact (cell_ofAlgebra A ((self A).evalCell x)).1
  | cellInv x => exact (cell_ofAlgebra A ((self A).evalCell x)).2

/-- The map from an algebra to the cells of its symmetric monoidal bicategory. -/
noncomputable def cellMap : A.A ⟶ forget.obj (ofAlgebra A) := (selfOf A).toGlobularMap

theorem bijective_cellMap (k : (GlobeCategory 2)ᵒᵖ) : Function.Bijective ((cellMap A).app k) := by
  obtain ⟨⟨k, hk⟩⟩ := k
  match k with
  | 0 => exact Function.bijective_id
  | 1 =>
    exact ⟨fun x y e => congrArg (fun c : Σ a b : A.A.obj globe₀, (gens A).Hom a b => c.2.2.1) e,
      fun f => ⟨f.2.2.1, (selfOf A).cell₁_edge f.2.2⟩⟩
  | 2 =>
    exact ⟨fun x y e => congrArg (fun c : Σ (a b : A.A.obj globe₀) (f g : (gens A).Hom a b),
      (gens A).Hom₂ f g => c.2.2.2.2.1) e,
        fun f => ⟨f.2.2.2.2.1, (selfOf A).cell₂_disc f.2.2.2.2⟩⟩

instance : IsIso (cellMap A) := by
  have (k : (GlobeCategory 2)ᵒᵖ) : IsIso ((cellMap A).app k) :=
    (isIso_iff_bijective _).2 (bijective_cellMap A k)
  exact NatIso.isIso_of_isIso_app _

/-- The value of a formal composite in an algebra is its value in the symmetric monoidal
bicategory of the algebra. -/
theorem action_comp_cellMap :
    toGlobularSetMap (Map.ofGlobularMap (cellMap A)).toStrict.toPseudofunctor =
      action A ≫ cellMap A := by
  have r := isExtension_toStrict (selfOf A)
  ext ⟨⟨k, hk⟩⟩ x
  match k with
  | 0 => exact (r.obj_eq x).symm.trans (act₀_eq A x).symm
  | 1 => exact (r.map_eq x.2.2).symm.trans (hom_ext (act₁_eq A x.2.2).symm)
  | 2 =>
    obtain ⟨a, b, f, g, ⟨p⟩⟩ := x
    exact (r.map₂_eq (free₂ p)).symm.trans (hom₂_ext
      ((congrArg Subtype.val (eval₂_selfOf A p)).trans (act₂_eq A p).symm))

/-- **An algebra is isomorphic to the one given by its symmetric monoidal bicategory.** -/
noncomputable def algebraIso : A ≅ (Monad.comparison adjunction).obj (ofAlgebra A) :=
  let i : A.A ≅ forget.obj (ofAlgebra A) := asIso (cellMap A)
  Monad.Algebra.isoMk i ((map_map_comp_map_counit (cellMap A)).trans (action_comp_cellMap A))

/-- Every algebra of the monad comes from a symmetric monoidal bicategory. -/
instance : (Monad.comparison adjunction).EssSurj :=
  ⟨fun A => ⟨ofAlgebra A, ⟨(algebraIso A).symm⟩⟩⟩

/-- **Symmetric monoidal bicategories with strict homomorphisms are monadic over 2-globular
sets.** -/
theorem isMonadic_adjunction : adjunction.IsMonadic where

end ComplementaryLemmas.StrictSymBicat
