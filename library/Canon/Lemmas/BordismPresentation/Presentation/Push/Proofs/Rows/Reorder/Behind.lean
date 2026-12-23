/-
Tori put in and taken out behind some tori of a component.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.InsertedHandle
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.HandleTwists
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Loop

/-!
# A torus behind some tori

The torus put on a circle behind the paths of `k` tori is matched by the insertion at the place
`k` of the row, and the torus taken off by the removal there.

## Main definitions

* `Push.insertPath`, `Push.removePath`: the cells of paths.

## Main results

* `Push.componentPathIso_insert`, `Push.componentPathIso_remove`: they act on components as the
  handle inserted and removed at that place.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (Layer Layers)
open Canon.SymmetricMonoidalComputad (LayerReading Word Sentence)
open BordismPresentation.Generation
open BordismPresentation.MappingClass (tower torus surface insertAt removeAt)
open BordismPresentation.StandardSquare (insertHandle removeHandle)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) (h : D.RigidityLaw)

/-- A cell behind three layers. -/
abbrev behindThree {p p' : Layers RibbonLayer [letter.{u}] [letter.{u}]}
    (m : pathValue D p ⟶ pathValue D p') :=
  Layer.eval (letterValue D) (fun f => layerValue D f) (.cons letter (.of (.pair []))) ◁
    Layer.eval (letterValue D) (fun f => layerValue D f) (.of (.pants [letter])) ◁
      Layer.eval (letterValue D) (fun f => layerValue D f) (.of (.pants [])) ◁ m

/-- The torus put on a circle behind the paths of the first `k` tori. -/
def insertPath : (g k : ℕ) → (pathValue D (handlesPath.{w, v, u₁, u} D h g) ⟶
    pathValue D (handlesPath.{w, v, u₁, u} D h (g + 1)))
  | g, 0 => torusInsert.{w, v, u₁, u} D h g
  | 0, _ + 1 => torusInsert.{w, v, u₁, u} D h 0
  | g + 1, k + 1 => behindThree D (insertPath g k)
termination_by structural _ k => k

/-- The torus taken off a circle behind the paths of the first `k` tori. -/
def removePath : (g k : ℕ) → (pathValue D (handlesPath.{w, v, u₁, u} D h (g + 1)) ⟶
    pathValue D (handlesPath.{w, v, u₁, u} D h g))
  | g, 0 => torusRemove.{w, v, u₁, u} D h g
  | 0, _ + 1 => torusRemove.{w, v, u₁, u} D h 0
  | g + 1, k + 1 => behindThree D (removePath g k)
termination_by structural _ k => k

variable {D}

/-- A cell behind three layers, as a cell behind their path, between two paths. -/
theorem evalAppend_behindThree {p p' : Layers RibbonLayer [letter.{u}] [letter.{u}]}
    (m : pathValue D p ⟶ pathValue D p') :
    (Layers.evalAppend (letterValue D) (fun g => layerValue D g) pairPantsPath p).hom ≫
      pathValue D pairPantsPath ◁ m ≫
        (Layers.evalAppend (letterValue D) (fun g => layerValue D g) pairPantsPath p').inv =
      behindThree D m := by
  simp only [Layers.evalAppend, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp only [Layers.eval, Layers.append, behindThree, pathValue]
  bicategory

/-- A matched cell of rows behind a further torus is matched. -/
theorem matches_behindTorus {a b : ℕ} {x : tower D a ⟶ tower D b}
    {m : pathValue D (handlesPath.{w, v, u₁, u} D h a) ⟶
      pathValue D (handlesPath.{w, v, u₁, u} D h b)}
    (hm : ∃ η : layeredValue D (toLayered.{u} (handles a)) ⟶
        layeredValue D (toLayered.{u} (handles b)),
      HEq η x ∧ (ribbonReading D h).Matches η [] m) :
    ∃ η : layeredValue D (toLayered.{u} (handles (a + 1))) ⟶
        layeredValue D (toLayered.{u} (handles (b + 1))),
      HEq η (torus D ◁ x) ∧ (ribbonReading D h).Matches η [] (behindThree D m) := by
  obtain ⟨η, hη, hm⟩ := hm
  let T := toLayered.{u} (RibbonGen₁.m.comp RibbonGen₁.Δ)
  have heq : ∀ {A A' B B' : D.obj ⟶ D.obj} (ea : A = A') (eb : B = B') {η : A ⟶ B}
      {x : A' ⟶ B'}, HEq η x → HEq (torus D ◁ η) (torus D ◁ x) := by
    rintro A A' B B' rfl rfl η x hx
    rw [eq_of_heq hx]
  refine ⟨layeredValue D T ◁ η, heq (layeredValue_handles a) (layeredValue_handles b) hη, ?_⟩
  refine matches_congr h ((LayerReading.Matches.refl (R := ribbonReading D h) T []).hcomp hm)
    (id_whiskerRight_comp _ _) ?_
  exact (congrArg (fun z => _ ≫ z ≫ _) (id_whiskerRight_comp _ _)).trans
    (evalAppend_behindThree m)

/-- Equal cells between equal 1-cells commute with the identifications. -/
theorem comp_eqToHom_of_heq {A A' B B' : D.obj ⟶ D.obj} (ea : A = A') (eb : B = B') {η : A ⟶ B}
    {x : A' ⟶ B'} (hx : HEq η x) : η ≫ eqToHom eb = eqToHom ea ≫ x := by
  subst ea eb
  rw [eq_of_heq hx]
  simp

variable (hD : D.IsRibbon)
include hD

/-- The insertion at the start is matched by the torus put in front. -/
theorem exists_matches_torusInsert (g : ℕ) : ∃ η : layeredValue D (toLayered.{u} (handles g)) ⟶
      layeredValue D (toLayered.{u} (handles (g + 1))),
    HEq η ((λ_ (tower D g)).inv ≫ D.epsilonDagger ▷ tower D g) ∧
      (ribbonReading D h).Matches η [] (torusInsert.{w, v, u₁, u} D h g) := by
  let H := toLayered (handles.{u} g)
  have hz := (LayerReading.Matches.inv (R := ribbonReading.{w, v, u₁, u} D h)
    (f := .comp (.id circle) H) (g := H) (η := λ_ _) (l := [])
    (m := Iso.refl (pathValue D ((ribbonReading.{w, v, u₁, u} D h).layers H [])))
    (LayerReading.matches_idComp H [])).trans
      (matches_whiskerRight h H (matches_torusLoop h hD))
  have push : ∀ {A : D.obj ⟶ D.obj} (e : A = tower D g),
      HEq ((λ_ A).inv ≫ D.epsilonDagger ▷ A)
        ((λ_ (tower D g)).inv ≫ D.epsilonDagger ▷ tower D g) := by
    rintro A rfl
    rfl
  exact ⟨_, push (layeredValue_handles g), matches_congr h hz rfl (Category.id_comp _)⟩

/-- The removal at the start is matched by the torus taken off in front. -/
theorem exists_matches_torusRemove (g : ℕ) :
    ∃ η : layeredValue D (toLayered.{u} (handles (g + 1))) ⟶
      layeredValue D (toLayered.{u} (handles g)),
    HEq η (D.epsilon ▷ tower D g ≫ (λ_ (tower D g)).hom) ∧
      (ribbonReading D h).Matches η [] (torusRemove.{w, v, u₁, u} D h g) := by
  let H := toLayered (handles.{u} g)
  have hz := (matches_whiskerRight h H (matches_torusLoopClose h hD)).trans
    (LayerReading.matches_idComp (R := ribbonReading.{w, v, u₁, u} D h) H [])
  have pull : ∀ {A : D.obj ⟶ D.obj} (e : A = tower D g),
      HEq (D.epsilon ▷ A ≫ (λ_ A).hom) (D.epsilon ▷ tower D g ≫ (λ_ (tower D g)).hom) := by
    rintro A rfl
    rfl
  exact ⟨_, pull (layeredValue_handles g), matches_congr h hz rfl (Category.comp_id _)⟩

/-- The insertion at a place is matched by the torus put on behind the paths before it. -/
theorem exists_matches_insertPath : ∀ g k : ℕ,
    ∃ η : layeredValue D (toLayered.{u} (handles g)) ⟶
        layeredValue D (toLayered.{u} (handles (g + 1))),
      HEq η (insertAt D g k) ∧ (ribbonReading D h).Matches η [] (insertPath.{w, v, u₁, u} D h g k)
  | g, 0 => exists_matches_torusInsert h hD g
  | 0, _ + 1 => exists_matches_torusInsert h hD 0
  | g + 1, k + 1 => matches_behindTorus h (exists_matches_insertPath g k)
/-- The removal at a place is matched by the torus taken off behind the paths before it. -/
theorem exists_matches_removePath : ∀ g k : ℕ,
    ∃ η : layeredValue D (toLayered.{u} (handles (g + 1))) ⟶
        layeredValue D (toLayered.{u} (handles g)),
      HEq η (removeAt D g k) ∧ (ribbonReading D h).Matches η [] (removePath.{w, v, u₁, u} D h g k)
  | g, 0 => exists_matches_torusRemove h hD g
  | 0, _ + 1 => exists_matches_torusRemove h hD 0
  | g + 1, k + 1 => matches_behindTorus h (exists_matches_removePath g k)
/-- **A handle inserted at a place** puts a torus on behind the paths before it. -/
theorem componentPathIso_insert (g k : ℕ) :
    insertHandle D g k ≫ (componentPathIso.{w, v, u₁, u} D h (g + 1)).hom =
      (componentPathIso.{w, v, u₁, u} D h g).hom ≫
        layerValue D (.cup ([] : List PUnit.{u + 1})) ◁
          insertPath.{w, v, u₁, u} D h g k ▷ layerValue D (.cap []) := by
  obtain ⟨η, hη, hm⟩ := exists_matches_insertPath h hD g k
  exact componentPathIso_of_matches h (insertAt D g k) (comp_eqToHom_of_heq _ _ hη) hm
/-- **A handle removed at a place** takes a torus off behind the paths before it. -/
theorem componentPathIso_remove (g k : ℕ) :
    removeHandle D g k ≫ (componentPathIso.{w, v, u₁, u} D h g).hom =
      (componentPathIso.{w, v, u₁, u} D h (g + 1)).hom ≫
        layerValue D (.cup ([] : List PUnit.{u + 1})) ◁
          removePath.{w, v, u₁, u} D h g k ▷ layerValue D (.cap []) := by
  obtain ⟨η, hη, hm⟩ := exists_matches_removePath h hD g k
  exact componentPathIso_of_matches h (removeAt D g k)
    (comp_eqToHom_of_heq _ _ hη) hm

end BordismPresentation.Push
