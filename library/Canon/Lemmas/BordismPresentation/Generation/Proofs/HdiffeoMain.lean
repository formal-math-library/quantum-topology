/-
Every diffeomorphism between standard closed surfaces is realised once Humphries' twists are.
-/
import Canon.Lemmas.BordismPresentation.Generation.Assembly.Surfaces
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.Components
import Canon.Lemmas.BordismPresentation.Generation.Proofs.MappingClassMain
import Canon.Lemmas.BordismPresentation.Generation.Surface.StandardValues
import Canon.Lemmas.Surface.BordismModel

/-!
# Realisation of the diffeomorphisms between standard surfaces

For values of the generating 1-morphisms with the classes of the four elementary surfaces, the
value of the standard component with `h` handles is connected of genus `h`, so isomorphic ones
have equal numbers of handles.  If some Humphries system on each of them has realised twists,
every isomorphism between two standard values is realised.

## Main results

* `isOfType_closedComponentSentence`: the type of a standard component.
* `eq_of_collarDiffeo_closedComponentSentence`: isomorphic components have equal genus.
* `isRealised_closedStandard_of_humphries`: the reduction to the twists.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB
open BordismPresentation.Surfaces

noncomputable section

namespace BordismPresentation.Generation

section Components

variable (m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, RibbonGen₁.{0} a b →
  ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
    (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b))
  (hpants : classOf (m .pants) = BordismB.Hom.mk BordismB.pants)
  (hcopants : classOf (m .copants) = BordismB.Hom.mk BordismB.copants)
  (hcup : classOf (m .cup) = BordismB.Hom.mk BordismB.disc)
  (hcap : classOf (m .cap) = BordismB.Hom.mk BordismB.cap)

include hpants hcopants hcup hcap in
/-- The value of a standard component is connected. -/
theorem connectedSpace_closedComponentSentence_of_classOf (h : ℕ) :
    ConnectedSpace (valueBordism (fun _ : PUnit.{1} => circle) m
      (closedComponentSentence h)).carrier := by
  refine connectedSpace_of_card_connectedComponents_eq_one _
    ((Hom.compCount_mk _).symm.trans ?_)
  exact (congrArg Hom.compCount
    (classOf_closedComponentSentence m hpants hcopants hcup hcap h)).trans
      (compCount_closedSurface h)

include hpants hcopants hcup hcap in
/-- The genera of the components of the value of a standard component sum to its number of
handles. -/
theorem sum_genus_closedComponentSentence (h : ℕ) :
    ∑ c, genus (valueBordism (fun _ : PUnit.{1} => circle) m (closedComponentSentence h)) c = h :=
  ((Hom.genusSum_mk _).symm.trans (congrArg Hom.genusSum
    (classOf_closedComponentSentence m hpants hcopants hcup hcap h))).trans
      (genusSum_closedSurface h)

include hpants hcopants hcup hcap in
/-- The value of the standard component with `h` handles is a closed surface of genus `h`. -/
theorem isOfType_closedComponentSentence (h : ℕ) :
    Surface.IsOfType (valueBordism (fun _ : PUnit.{1} => circle) m
      (closedComponentSentence h)).carrier h 0 0 := by
  have := connectedSpace_closedComponentSentence_of_classOf m hpants hcopants hcup hcap h
  obtain ⟨x⟩ : Nonempty (valueBordism (fun _ : PUnit.{1} => circle) m
    (closedComponentSentence h)).carrier := inferInstance
  have hg : genus (valueBordism (fun _ : PUnit.{1} => circle) m (closedComponentSentence h))
      (ConnectedComponents.mk x) = h :=
    (Fintype.sum_eq_single _ fun c' hc' => (hc' (Subsingleton.elim _ _)).elim).symm.trans
      (sum_genus_closedComponentSentence m hpants hcopants hcup hcap h)
  have h₀ : Fintype.card (ConnectedComponents ((BordismBicat 1).evalWord
      (fun _ : PUnit.{1} => circle) (.unit : FreeMonoidalCategory PUnit.{1})).as.carrier) = 0 :=
    card_circles_unit
  have h₁ := isOfType_carrier_of_connectedSpace _ (ConnectedComponents.mk x)
  rwa [hg, h₀] at h₁

include hpants hcopants hcup hcap in
/-- Isomorphic standard components have equal numbers of handles. -/
theorem eq_of_collarDiffeo_closedComponentSentence {h h' : ℕ}
    (p : CollarDiffeo (valueBordism (fun _ : PUnit.{1} => circle) m (closedComponentSentence h))
      (valueBordism (fun _ : PUnit.{1} => circle) m (closedComponentSentence h'))) : h = h' := by
  refine (genusSum_closedSurface h).symm.trans (Eq.trans ?_ (genusSum_closedSurface h'))
  rw [← classOf_closedComponentSentence m hpants hcopants hcup hcap h,
    ← classOf_closedComponentSentence m hpants hcopants hcup hcap h']
  exact congrArg Hom.genusSum (Quotient.sound (CollarDiffeo.nonempty_iff_equiv.1 ⟨p⟩))

end Components

/-- **Diffeomorphisms of standard surfaces from Humphries' twists.**  For a model whose object is
the circle and whose generating 1-morphisms have the classes of the four elementary surfaces, if on
each standard component of positive genus some Humphries system has a realised isomorphism in the
class of each of its twists, every isomorphism between two standard values is realised. -/
theorem isRealised_closedStandard_of_humphries
    (φ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1))
    (hobj : φ.obj = fun _ => circle)
    (hpants : classOf (φ.hom .pants) ≍ Hom.mk pants)
    (hcopants : classOf (φ.hom .copants) ≍ Hom.mk copants)
    (hcup : classOf (φ.hom .cup) ≍ Hom.mk disc)
    (hcap : classOf (φ.hom .cap) ≍ Hom.mk cap)
    (hH : ∀ g : ℕ, 1 ≤ g →
      ∃ (c : ℕ → Set (valueBordism φ.obj φ.hom (closedComponentSentence g)).carrier)
        (τ : ℕ → Surface.Mod (valueBordism φ.obj φ.hom (closedComponentSentence g)).orientation
          (∅ : Set (valueBordism φ.obj φ.hom (closedComponentSentence g)).carrier)),
        Surface.IsHumphriesSystem g c ∧ ∀ i ∈ Surface.humphriesIndices g,
          Surface.IsDehnTwist (valueBordism φ.obj φ.hom (closedComponentSentence g)).orientation ∅
            (c i) (τ i) ∧
          ∃ q, (QuotientGroup.mk (toMember q) :
            Surface.Mod (valueBordism φ.obj φ.hom (closedComponentSentence g)).orientation
              (∅ : Set (valueBordism φ.obj φ.hom (closedComponentSentence g)).carrier)) = τ i ∧
            IsRealised φ.obj φ.hom φ.hom₂ (closedComponentSentence g) (closedComponentSentence g) q)
    (hs hs' : List ℕ) (p : CollarDiffeo (valueBordism φ.obj φ.hom (closedStandard hs))
      (valueBordism φ.obj φ.hom (closedStandard hs'))) :
    IsRealised φ.obj φ.hom φ.hom₂ (closedStandard hs) (closedStandard hs') p := by
  obtain ⟨obj, hom, hom₂, rel⟩ := φ
  subst hobj
  have : IsEmpty ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle)
      (FreeMonoidalCategory.unit : FreeMonoidalCategory PUnit.{1})).as.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)
  refine isRealised_closedStandard (connectedSpace_closedComponentSentence_of_classOf hom
    (eq_of_heq hpants) (eq_of_heq hcopants) (eq_of_heq hcup) (eq_of_heq hcap))
    (fun h h' q => ?_) hs hs' p
  obtain rfl := eq_of_collarDiffeo_closedComponentSentence hom (eq_of_heq hpants)
    (eq_of_heq hcopants) (eq_of_heq hcup) (eq_of_heq hcap) q
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · exact isRealised_of_humphries (c := fun _ => ∅) (τ := fun _ => 1)
      (isOfType_closedComponentSentence hom (eq_of_heq hpants) (eq_of_heq hcopants)
        (eq_of_heq hcup) (eq_of_heq hcap) 0)
      (fun hg => absurd hg (by omega)) (fun hg => absurd hg (by omega))
      (fun hg => absurd hg (by omega)) q
  · obtain ⟨c, τ, hc, hτ⟩ := hH h hh
    exact isRealised_of_humphries
      (isOfType_closedComponentSentence hom (eq_of_heq hpants) (eq_of_heq hcopants)
        (eq_of_heq hcup) (eq_of_heq hcap) h)
      (fun _ => hc) (fun _ i hi => (hτ i hi).1) (fun _ i hi => (hτ i hi).2) q

end BordismPresentation.Generation
