/-
Constant diagrams in a bicategory, and the constant maps to its Duskin nerve.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Cocones
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.NormalForms
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Reading
import Canon.Lemmas.InfinityCat.ColimitInterchange

/-!
# Constant diagrams

The constant diagrams of a given shape, with the constant transformations and modifications, are the
diagrams that the reading map gives for the constant maps to the Duskin nerve.

* `ComparisonTheorems.TCPresentation.Diagrams.constMap`: the constant transformation of a 1-cell.
* `ComparisonTheorems.TCPresentation.Diagrams.constHom`: the constant modification of a 2-cell.
* `ComparisonTheorems.TCPresentation.constRead`: the map from the Duskin nerve to the Duskin nerve of the
  bicategory of diagrams that reads constant maps.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve Opposite

namespace ComparisonTheorems.TCPresentation

namespace Diagrams

variable {B : Type v} [Bicategory.{w, w'} B] {x y z : B}

/-- The constant transformation of a 1-cell. -/
def constMap (K : SSet.{u}) (f : x ⟶ y) : const K x ⟶ const K y :=
  Trans.mk (fun _ => f) (fun _ => λ_ f ≪≫ (ρ_ f).symm) fun _ => by
    have h : (λ_ (𝟙 x)).hom ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv =
        (α_ _ _ _).hom ≫ 𝟙 x ◁ ((λ_ f).hom ≫ (ρ_ f).inv) ≫ (α_ _ _ _).inv ≫
          ((λ_ f).hom ≫ (ρ_ f).inv) ▷ 𝟙 y ≫ (α_ _ _ _).hom ≫ f ◁ (λ_ (𝟙 y)).hom := by
      bicategory
    exact h

/-- The constant modification of a 2-cell. -/
def constHom (K : SSet.{u}) {f g : x ⟶ y} (θ : f ⟶ g) : constMap K f ⟶ constMap K g :=
  Modification.mk (fun _ => θ) fun _ => by
    have h : 𝟙 x ◁ θ ≫ (λ_ g).hom ≫ (ρ_ g).inv = ((λ_ f).hom ≫ (ρ_ f).inv) ≫ θ ▷ 𝟙 y := by
      simp
    exact h

/-- The constant modification of an invertible 2-cell from a composite. -/
def constComp (K : SSet.{u}) {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (θ : f ≫ g ≅ h) :
    constMap K f ≫ constMap K g ≅ constMap K h :=
  isoMk (fun _ => θ) fun _ => by
    have H : 𝟙 x ◁ θ.hom ≫ (λ_ h).hom ≫ (ρ_ h).inv =
        ((α_ _ _ _).inv ≫ ((λ_ f).hom ≫ (ρ_ f).inv) ▷ g ≫ (α_ _ _ _).hom ≫
          f ◁ ((λ_ g).hom ≫ (ρ_ g).inv) ≫ (α_ _ _ _).inv) ≫ θ.hom ▷ 𝟙 z := by
      simp
    exact H

end Diagrams

open Diagrams CartesianMonoidalCategory

section

variable {K L : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B] (S : Diagram L B)

/-- The diagram at a vertex of a constant diagram of diagrams. -/
theorem curryObj_comap_snd (l : L _⦋0⦌) : Curry.obj (S.comap (snd K L)) l = const K (S.obj l) := by
  refine congrArg Diagrams.mk (Diagram.ext_heq (fun _ => rfl) (fun e => ?_) fun t => ?_)
  · exact (S.map_heq (e' := .id l) rfl).trans (heq_of_eq (S.map_id l))
  · refine (S.comp_heq (t' := .idComp (.id l)) rfl).trans ?_
    exact heq_of_eq_leftUnitor rfl rfl (heq_of_eq (S.map_id l)) (heq_of_eq (S.map_id l)) (h' := rfl)
      (S.comp_idComp (.id l)) (Category.id_comp _).symm

/-- A 2-cell made of two unitors. -/
theorem unitors_heq {a b : B} {i : a ⟶ a} {j : b ⟶ b} (hi : i = 𝟙 a) (hj : j = 𝟙 b) {f : a ⟶ b}
    {α : i ≫ f ≅ f} {β : f ≫ j ≅ f} (hα : α.hom = eqToHom (by rw [hi]) ≫ (λ_ f).hom)
    (hβ : β.hom = eqToHom (by rw [hj]) ≫ (ρ_ f).hom) : α ≪≫ β.symm ≍ λ_ f ≪≫ (ρ_ f).symm := by
  subst hi hj
  obtain rfl : α = λ_ f := Iso.ext (hα.trans (Category.id_comp _))
  obtain rfl : β = ρ_ f := Iso.ext (hβ.trans (Category.id_comp _))
  rfl

/-- The transformation on an edge of a constant diagram of diagrams. -/
theorem curryMap_comap_snd {l m : L _⦋0⦌} (a : Edge l m) :
    Curry.map (S.comap (snd K L)) a ≍ constMap K (S.map a) := by
  refine trans_heq (curryObj_comap_snd S l) (curryObj_comap_snd S m)
    (fun x => S.map_heq (e' := a) rfl) fun e => ?_
  refine HEq.trans (naturality_heq S (s' := .idComp a) (t' := .compId a) rfl rfl) ?_
  exact unitors_heq (S.map_id l) (S.map_id m) (S.comp_idComp a) (S.comp_compId a)

/-- The modification on a triangle of a constant diagram of diagrams. -/
theorem curryComp_comap_snd {l m n : L _⦋0⦌} {a : Edge l m} {b : Edge m n} {c : Edge l n}
    (t : Edge.CompStruct a b c) :
    Curry.comp (S.comap (snd K L)) t ≍ constComp K (S.comp t) :=
  Diagrams.iso_heq (curryObj_comap_snd S l) (curryObj_comap_snd S m) (curryObj_comap_snd S n)
    (curryMap_comap_snd S a) (curryMap_comap_snd S b) (curryMap_comap_snd S c)
    fun _ => S.comp_heq (t' := t) rfl

end

variable (K : SSet.{max v w w'}) (B : Type v) [Bicategory.{w, w'} B]

/-- The map to the Duskin nerve of the bicategory of diagrams that reads constant maps. -/
noncomputable def constRead : duskinNerve B ⟶ duskinNerve (Diagrams K B) :=
  InfinityCat.constFunctor K (duskinNerve B) ≫ read K B

variable {B}

/-- The diagram of diagrams that the constant maps on the values of a simplex are. -/
theorem constRead_app {n : ℕ} (S : Diagram (Δ[n] : SSet.{max v w w'}) B) :
    (constRead K B).app _ (S : (duskinNerve B) _⦋n⦌) = curry (S.comap (snd K Δ[n])) := by
  have h : S.toHom ≫ InfinityCat.constFunctor K (duskinNerve B) =
      prodEquiv (S.comap (snd K Δ[n])) := by
    refine (MonoidalClosed.curry_natural_left _ _).symm.trans (congrArg MonoidalClosed.curry ?_)
    rw [whiskerLeft_snd]
    exact (toHom_comap (snd K Δ[n]) S).symm
  have h' : S.toHom ≫ constRead K B = diagramsEquiv (curry (S.comap (snd K Δ[n]))) := by
    rw [constRead, ← Category.assoc, h, prodEquiv_comp_read]
  have h'' := congrArg (fun φ => φ.app _ (SSet.yonedaEquiv (𝟙 Δ[n]))) h'
  exact (congrArg ((constRead K B).app _) (toHom_app_id S)).symm.trans (h''.trans (toHom_app_id _))

/-- The constant maps on an object. -/
theorem constRead_cellVertex (x : B) :
    (constRead K B).app _ (cellVertex x) = cellVertex (const K x) :=
  (constRead_app K _).trans (vertex_ext (curryObj_comap_snd _ _))

/-- The constant maps on a 1-cell. -/
theorem constRead_cellEdge {x y : B} (f : x ⟶ y) :
    (constRead K B).app _ (cellEdge f) = cellEdge (constMap K f) := by
  refine (constRead_app K _).trans ?_
  refine ext_of_lt (fun i => ?_) (fun {i j} h h' => ?_) fun {i j l} _ _ h h' => by omega
  · refine (curryObj_comap_snd _ _).trans ?_
    fin_cases i <;> rfl
  · obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt h'
    exact curryMap_comap_snd _ _

/-- The constant maps on a 2-cell. -/
theorem constRead_cellTriangle {x y z : B} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (θ : f ≫ g ≅ h) :
    (constRead K B).app _ (cellTriangle θ) = cellTriangle (constComp K θ) := by
  refine (constRead_app K _).trans ?_
  refine ext_of_lt (fun i => ?_) (fun {i j} h h' => ?_) fun {i j l} h₁ h₂ h h' => ?_
  · refine (curryObj_comap_snd _ _).trans ?_
    fin_cases i <;> rfl
  · refine HEq.trans (curryMap_comap_snd _ _) ?_
    fin_cases i <;> fin_cases j <;> first | exact absurd h' (by decide) | rfl
  · obtain ⟨rfl, rfl, rfl⟩ := eq_zero_one_two_of_lt h h'
    exact curryComp_comap_snd _ _

end ComparisonTheorems.TCPresentation
