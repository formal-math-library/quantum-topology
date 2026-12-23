import Canon.AlgebraicTopology.Quasicategory.Algebra.Associative
import Canon.Lemmas.ComplementaryLemmas.PlanarCoherence

/-!
# The category of operators of a monoidal category

For a monoidal category `C` the category of operators `C^⊗` has the finite sequences of objects as
objects; a morphism from `X₁, …, Xₘ` to `Y₁, …, Yₙ` is a map of finite pointed sets with ordered
fibres, together with a morphism from the tensor product of each fibre, in its order, to the
corresponding `Yⱼ`. It lies over the category `Assoc^⊗`.

See more: Lurie, *Higher algebra*, 4.1.1.
-/

universe v w

open CategoryTheory MonoidalCategory Simplicial

noncomputable section

namespace ComplementaryLemmas

open PlanarCoherence

variable (C : Type w) [Category.{v} C] [MonoidalCategory C]

/-- An object of the category of operators of a monoidal category: a finite sequence of objects. -/
structure PlanarOperators where
  /-- The length of the sequence. -/
  n : ℕ
  /-- The members of the sequence. -/
  obj : Fin n → C

namespace PlanarOperators

variable {C}

/-- A morphism `(X₁, …, Xₘ) ⟶ (Y₁, …, Yₙ)` of the category of operators. -/
structure Hom (X Y : PlanarOperators C) where
  /-- The map of finite pointed sets with ordered fibres. -/
  base : Ass.Hom X.n Y.n
  /-- The morphism from the tensor product of the fibre over `j`, in its order, to `Yⱼ`. -/
  comp (j : Fin Y.n) : listTensor X.obj (base.fibre j) ⟶ Y.obj j

theorem Hom.ext {X Y : PlanarOperators C} {f g : Hom X Y} (h : f.base = g.base)
    (h' : ∀ j, f.comp j = eqToHom (by rw [h]) ≫ g.comp j) : f = g := by
  obtain ⟨b, m⟩ := f
  obtain ⟨b', m'⟩ := g
  obtain rfl : b = b' := h
  congr 1
  funext j
  simpa using h' j

/-- Morphisms are composed by regrouping the factors. -/
instance : Category.{v} (PlanarOperators C) where
  Hom := Hom
  id X := ⟨𝟙 (show Assoc from X.n), fun j => (ρ_ (X.obj j)).hom⟩
  comp {X Y Z} f g := ⟨@CategoryStruct.comp Assoc _ X.n Y.n Z.n f.base g.base, fun k =>
    (PlanarCoherence.regroup X.obj f.base.fibre (g.base.fibre k)).hom ≫
      listTensorMap f.comp (g.base.fibre k) ≫ g.comp k⟩
  id_comp {X Y} f := by
    refine Hom.ext (Category.id_comp (obj := Assoc) f.base) fun k => ?_
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ f.comp k) (regroup_singleton_left X.obj (f.base.fibre k)))
  comp_id {X Y} f := by
    refine Hom.ext (Category.comp_id (obj := Assoc) f.base) fun k => ?_
    have h {A B : C} (φ : A ⟶ B) : (φ ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ B).hom = (ρ_ A).hom ≫ φ := by simp
    refine (congrArg ((PlanarCoherence.regroup X.obj f.base.fibre [k]).hom ≫ ·) (h (f.comp k))).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ f.comp k) (regroup_singleton_right X.obj f.base.fibre k))
  assoc {W X Y Z} f g h := by
    refine Hom.ext (Category.assoc (obj := Assoc) f.base g.base h.base) fun s => ?_
    have key {A A' B D E F F' G H : C} {a : A ⟶ B} {b : B ⟶ D} {i : A ⟶ A'} {r : A' ⟶ E}
        {r' : E ⟶ D} {n : E ⟶ F'} {r'' : F' ⟶ F} {c : D ⟶ F} {d : F ⟶ G} {t : G ⟶ H}
        (h : a ≫ b = i ≫ r ≫ r') (h' : n ≫ r'' = r' ≫ c) :
        a ≫ (b ≫ c ≫ d) ≫ t = i ≫ r ≫ n ≫ r'' ≫ d ≫ t := by
      simp only [Category.assoc]
      rw [reassoc_of% h, reassoc_of% h']
    have hc : listTensorMap (fun k => (PlanarCoherence.regroup W.obj f.base.fibre (g.base.fibre k)).hom ≫
        listTensorMap f.comp (g.base.fibre k) ≫ g.comp k) (h.base.fibre s) =
          listTensorMap (fun k => (PlanarCoherence.regroup W.obj f.base.fibre (g.base.fibre k)).hom) _ ≫
            listTensorMap (fun k => listTensorMap f.comp (g.base.fibre k)) _ ≫
              listTensorMap g.comp _ := by
      rw [listTensorMap_comp, listTensorMap_comp]
    exact (congrArg (fun m => _ ≫ m ≫ h.comp s) hc).trans
      (key (regroup_regroup W.obj f.base.fibre g.base.fibre (h.base.fibre s))
        (regroup_natural f.comp g.base.fibre (h.base.fibre s)))

variable (C) in
/-- The map of finite pointed sets with ordered fibres beneath a morphism. -/
def forget : PlanarOperators C ⥤ Assoc where
  obj X := X.n
  map f := Hom.base f

end PlanarOperators

end ComplementaryLemmas
