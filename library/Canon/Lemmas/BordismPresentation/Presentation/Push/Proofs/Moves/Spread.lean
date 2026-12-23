/-
Matched cells are tracked once they scan to steps without letters in front.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.RibbonMoves
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Tracked

/-!
# Letters in front of matched cells

A letter in front of a cell is, by the naturality of the braiding and the syllepsis, the cell with
the letter behind it between exchanges.  So when the structural moves are tracked, a family of
cells of paths matching a cell between sentences in front of every list is tracked as soon as it
scans to steps without letters in front.

## Main results

* `Push.tracked_of_scansToSteps`: the criterion.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (SymmetricMonoidalBicategoryData)
open Canon.SymmetricMonoidalBicategoryData (Layers tensorHom₂)
open Canon.SymmetricMonoidalComputad (Word Sentence LayerReading Coherence)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}
  {S : StepClass.{w, v, u₁, u} D} (hS : IsScanStable S) {h : D.RigidityLaw}

/-- A cell is, along a cancelling pair behind it, the cell that it passes to between that pair. -/
theorem conjugate_eq {B : Type u₁} [Bicategory.{w, v} B] {a b c d : B} {F G : a ⟶ b} {p : b ⟶ d}
    {p' : d ⟶ b} {x : a ⟶ c} {A A' : c ⟶ d} (φ : F ⟶ G) (r : A ⟶ A') (s : 𝟙 b ≅ p ≫ p')
    (n : F ≫ p ≅ x ≫ A) (n' : G ≫ p ≅ x ≫ A') (e : φ ▷ p ≫ n'.hom = n.hom ≫ x ◁ r) :
    φ = ((ρ_ F).inv ≫ F ◁ s.hom ≫ (α_ F p p').inv ≫ n.hom ▷ p') ≫ (x ◁ r) ▷ p' ≫
      (n'.inv ▷ p' ≫ (α_ G p p').hom ≫ G ◁ s.inv ≫ (ρ_ G).hom) := by
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc n.hom, ← e, comp_whiskerRight_assoc,
    hom_inv_whiskerRight_assoc, ← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
  simp

include hS

/-- Behind a path a cell scans to steps in front of the lists in front of which it does. -/
theorem scansToSteps_prependPath (K : List PUnit.{u + 1}) :
    ∀ {L L' L'' : List PUnit.{u + 1}} (r : Layers RibbonLayer L L')
      {p q : Layers RibbonLayer L' L''} {m : pathValue D p ⟶ pathValue D q},
      ScansToSteps S (liftAllCell K m) →
      ScansToSteps S (liftAllCell K (p := r.append p) (q := r.append q)
        ((r.evalAppend _ _ p).hom ≫ pathValue D r ◁ m ≫ (r.evalAppend _ _ q).inv))
  | _, _, _, .nil _, p, q, m, hm => by
    convert hm using 2
    simp [Layers.evalAppend]
  | _, _, _, .cons f r, p, q, m, hm => by
    convert scansToSteps_cons hS K f (scansToSteps_prependPath K r hm) using 2
    simp only [Layers.evalAppend, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
      Iso.trans_inv, whiskerLeftIso_inv, Iso.symm_inv]
    bicategory

/-- Composites scan to steps in front of the lists in front of which their factors do. -/
theorem scansToSteps_comp (K : List PUnit.{u + 1}) {L L' : List PUnit.{u + 1}}
    {p q r : Layers RibbonLayer L L'} {m : pathValue D p ⟶ pathValue D q}
    {n : pathValue D q ⟶ pathValue D r} (hm : ScansToSteps S (liftAllCell K m))
    (hn : ScansToSteps S (liftAllCell K n)) : ScansToSteps S (liftAllCell K (m ≫ n)) := fun t => by
  rw [liftAllCell_comp, conjugateCell_comp]
  exact hS.comp (hm t) (hn t)

/-- A family of cells which matches a cell between sentences in front of every list and scans to
steps without letters in front is tracked, given the tracked structural moves. -/
theorem tracked_of_scansToSteps (hQ : HasStructuralMoves (Tracked.{w, v, u₁, u} S) h)
    {x y : Word PUnit.{u + 1}} {f g : Sentence GeneratorHom x y}
    {η : (interpretation D).evalHom f ⟶ (interpretation D).evalHom g}
    {m : ∀ l, pathValue D ((ribbonReading D h).layers f l) ⟶
      pathValue D ((ribbonReading D h).layers g l)}
    (hl : ∀ l, (ribbonReading D h).Matches η l (m l)) (hm : ∀ l, ScansToSteps S (m l))
    (l : List PUnit.{u + 1}) : Tracked S (m l) := by
  intro K
  induction K generalizing l with
  | nil => exact hm l
  | cons a K ih =>
    let z : Word PUnit.{u + 1} := .of a
    let b := Sentence.braiding (H := GeneratorHom) z y
    let b' := Sentence.braiding (H := GeneratorHom) y z
    let bx := Sentence.braiding (H := GeneratorHom) z x
    let F := fun k : Sentence GeneratorHom x y => Sentence.tensor (.id z) k
    let π₁ : generatorComputad.Paragraph (F f) (.comp (.comp bx (.tensor f (.id z))) b') :=
      .comp (.cohInv (Coherence.compId (G := generatorComputad) (F f)))
        (.comp (.whiskerLeft (F f) (.coh (Coherence.syllepsis (G := generatorComputad) z y)))
          (.comp (.coh (Coherence.compAssoc (G := generatorComputad) (F f) b b'))
            (.whiskerRight
              (.cohInv (Coherence.braidingNat (G := generatorComputad) (.id z) f)) b')))
    let π₂ : generatorComputad.Paragraph (.comp (.comp bx (.tensor g (.id z))) b') (F g) :=
      .comp (.whiskerRight (.coh (Coherence.braidingNat (G := generatorComputad) (.id z) g)) b')
        (.comp (.cohInv (Coherence.compAssoc (G := generatorComputad) (F g) b b'))
          (.comp (.whiskerLeft (F g) (.cohInv (Coherence.syllepsis (G := generatorComputad) z y)))
            (.coh (Coherence.compId (G := generatorComputad) (F g)))))
    obtain ⟨m₁, hm₁, hl₁⟩ : ∃ m₁, Tracked S m₁ ∧
        (ribbonReading D h).Matches ((interpretation D).eval₂ π₁) l m₁ :=
      hQ.isMatchedCell_comp (hQ.isMatchedCell_coh _).2
      (hQ.isMatchedCell_comp (hQ.isMatchedCell_whiskerLeft _ (hQ.isMatchedCell_coh _).1)
        (hQ.isMatchedCell_comp (hQ.isMatchedCell_coh _).1
          (hQ.isMatchedCell_whiskerRight _ (hQ.isMatchedCell_coh _).2))) l
    obtain ⟨m₂, hm₂, hl₂⟩ : ∃ m₂, Tracked S m₂ ∧
        (ribbonReading D h).Matches ((interpretation D).eval₂ π₂) l m₂ :=
      hQ.isMatchedCell_comp
      (hQ.isMatchedCell_whiskerRight _ (hQ.isMatchedCell_coh _).1)
      (hQ.isMatchedCell_comp (hQ.isMatchedCell_coh _).2
        (hQ.isMatchedCell_comp (hQ.isMatchedCell_whiskerLeft _ (hQ.isMatchedCell_coh _).2)
          (hQ.isMatchedCell_coh _).1)) l
    have hc := ((LayerReading.Matches.refl bx l).hcomp
      ((hl (z.flatten l)).tensor (LayerReading.Matches.refl (.id z) l))).hcomp
        (LayerReading.Matches.refl b' l)
    have e : tensorHom₂ (𝟙 ((interpretation D).evalHom (.id z))) η =
        (interpretation D).eval₂ π₁ ≫
          ((interpretation D).evalHom bx ◁
              tensorHom₂ η (𝟙 ((interpretation D).evalHom (.id z)))) ▷
            (interpretation D).evalHom b' ≫
          (interpretation D).eval₂ π₂ :=
      conjugate_eq (tensorHom₂ (𝟙 ((interpretation D).evalHom (.id z))) η)
        (tensorHom₂ η (𝟙 ((interpretation D).evalHom (.id z))))
        (SymmetricMonoidalBicategoryData.syllepsis _ _)
        (SymmetricMonoidalBicategoryData.braidingNat _ _)
        (SymmetricMonoidalBicategoryData.braidingNat _ _)
        (Canon.SymmetricMonoidalBicategory.isTransformation.braidingNat_natural (𝟙 _) η)
    have hd := hl₁.trans (hc.trans hl₂)
    have ht := (LayerReading.Matches.refl (R := ribbonReading D h) (.id z) _).tensor (hl l)
    simp only [id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id] at hd
    erw [← e] at hd
    have key := ht.move_eq hd
    have hlift : liftOneCell a (m l) =
        (Layers.evalAppend (letterValue D) (fun g => layerValue D g)
          ((ribbonReading D h).layers (.id z) _) (z.liftLayers _)).hom ≫
          (𝟙 _ ▷ _ ≫ _ ◁ z.liftCell (m l)) ≫
          (Layers.evalAppend (letterValue D) (fun g => layerValue D g)
            ((ribbonReading D h).layers (.id z) _) (z.liftLayers _)).inv := by
      simp [Layers.evalAppend, liftOneCell]
      rfl
    rw [liftAllCell, hlift]
    erw [key]
    refine scansToSteps_comp hS K (hm₁ K) (scansToSteps_comp hS K ?_ (hm₂ K))
    refine scansToSteps_append K ((ribbonReading D h).layers b' l) ?_
    refine scansToSteps_prependPath hS K ((ribbonReading D h).layers bx l) ?_
    refine (congrArg (fun k => ScansToSteps S (liftAllCell K k)) ?_).mp (scansToSteps_comp hS K
      (scansToSteps_append K (y.liftLayers ((ribbonReading D h).layers (.id z) l))
        (ih (z.flatten l)))
      (scansToSteps_prependPath hS K ((ribbonReading D h).layers g (z.flatten l))
        ((hQ.congruence.liftCell y (hQ.congruence.id ((ribbonReading D h).layers (.id z) l))) K)))
    simp

end BordismPresentation.Push
