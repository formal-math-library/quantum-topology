/-
Realised twists about the curves of the handles give Humphries' generators.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.HumphriesChain
import Canon.Lemmas.BordismPresentation.Generation.Proofs.HdiffeoMain

/-!
# Systems of realised twists

If on each standard component of positive genus there are curves of the handles with realised
isomorphisms in the classes of their Dehn twists, the twists of a Humphries system are realised,
so every isomorphism between standard values is.

## Main results

* `exists_openPartialHomeomorph_complex`: a closed surface has charts in the plane.
* `exists_realised_humphriesSystem`: the system of one component.
* `isRealised_closedStandard_of_handleCurves`: the diffeomorphisms between standard values.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory BordismB
open BordismPresentation.Surfaces

noncomputable section

namespace BordismPresentation.Generation

/-- A bordism between one-manifolds without points has charts in the plane. -/
theorem exists_openPartialHomeomorph_complex {M N : ClosedOrientedManifold 1} [IsEmpty M.carrier]
    [IsEmpty N.carrier] (S : BordismB M N) (x : S.carrier) :
    ∃ e : OpenPartialHomeomorph S.carrier ℂ, x ∈ e.source :=
  ⟨(surfaceEquiv S).toHomeomorph.toOpenPartialHomeomorph.trans
    ((chartAt (EuclideanSpace ℝ (Fin 2)) (surfaceEquiv S x)).trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph), by simp⟩

variable (φ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1))

/-- Some realised isomorphism of the value of the standard component with `g` handles is in the
class of a Dehn twist about `c`. -/
def HasRealisedTwist (g : ℕ)
    (c : Set (valueBordism φ.obj φ.hom (closedComponentSentence g)).carrier) : Prop :=
  ∃ q, Surface.IsDehnTwist (valueBordism φ.obj φ.hom (closedComponentSentence g)).orientation ∅ c
      (QuotientGroup.mk (toMember q)) ∧
    IsRealised φ.obj φ.hom φ.hom₂ (closedComponentSentence g) (closedComponentSentence g) q

variable {φ}

/-- Curves of the handles with realised twists give a Humphries system with realised twists. -/
theorem exists_realised_humphriesSystem {g : ℕ}
    [ConnectedSpace (valueBordism φ.obj φ.hom (closedComponentSentence g)).carrier]
    {a b v : ℕ → Set (valueBordism φ.obj φ.hom (closedComponentSentence g)).carrier}
    (h : IsHandleCurves g a b v) (ha : ∀ i < g, i < 2 → HasRealisedTwist φ g (a i))
    (hb : ∀ i < g, HasRealisedTwist φ g (b i))
    (hv : ∀ i, i + 1 < g → HasRealisedTwist φ g (v i)) :
    ∃ (c : ℕ → Set (valueBordism φ.obj φ.hom (closedComponentSentence g)).carrier)
      (τ : ℕ → Surface.Mod (valueBordism φ.obj φ.hom (closedComponentSentence g)).orientation
        (∅ : Set (valueBordism φ.obj φ.hom (closedComponentSentence g)).carrier)),
      Surface.IsHumphriesSystem g c ∧ ∀ i ∈ Surface.humphriesIndices g,
        Surface.IsDehnTwist (valueBordism φ.obj φ.hom (closedComponentSentence g)).orientation ∅
          (c i) (τ i) ∧
        ∃ q, (QuotientGroup.mk (toMember q) :
          Surface.Mod (valueBordism φ.obj φ.hom (closedComponentSentence g)).orientation
            (∅ : Set (valueBordism φ.obj φ.hom (closedComponentSentence g)).carrier)) = τ i ∧
          IsRealised φ.obj φ.hom φ.hom₂ (closedComponentSentence g)
            (closedComponentSentence g) q := by
  have hR : ∀ n ∈ Surface.humphriesIndices g, HasRealisedTwist φ g (humphriesChain a b v n) := by
    intro n hn
    rcases IsHandleCurves.label_cases (a := a) (b := b) (v := v) hn with
      ⟨i, hi, hni, e⟩ | ⟨i, hi, -, e⟩ | ⟨i, hi, -, e⟩ <;> rw [e]
    exacts [ha i hi (by omega), hb i hi, hv i hi]
  have : Nonempty (CollarDiffeo (valueBordism φ.obj φ.hom (closedComponentSentence g))
      (valueBordism φ.obj φ.hom (closedComponentSentence g))) := ⟨CollarDiffeo.refl _⟩
  choose! q hq hq' using hR
  exact ⟨humphriesChain a b v, fun n => QuotientGroup.mk (toMember (q n)),
    h.isHumphriesSystem (exists_openPartialHomeomorph_complex _),
    fun n hn => ⟨hq n hn, q n, rfl, hq' n hn⟩⟩

/-- **Diffeomorphisms of standard surfaces from twists about the curves of the handles.** -/
theorem isRealised_closedStandard_of_handleCurves (hobj : φ.obj = fun _ => circle)
    (hpants : classOf (φ.hom .pants) ≍ Hom.mk pants)
    (hcopants : classOf (φ.hom .copants) ≍ Hom.mk copants)
    (hcup : classOf (φ.hom .cup) ≍ Hom.mk disc)
    (hcap : classOf (φ.hom .cap) ≍ Hom.mk cap)
    (hcurves : ∀ g : ℕ, 1 ≤ g →
      ∃ a b v : ℕ → Set (valueBordism φ.obj φ.hom (closedComponentSentence g)).carrier,
        IsHandleCurves g a b v ∧ (∀ i < g, i < 2 → HasRealisedTwist φ g (a i)) ∧
          (∀ i < g, HasRealisedTwist φ g (b i)) ∧
          ∀ i, i + 1 < g → HasRealisedTwist φ g (v i))
    (hs hs' : List ℕ) (p : CollarDiffeo (valueBordism φ.obj φ.hom (closedStandard hs))
      (valueBordism φ.obj φ.hom (closedStandard hs'))) :
    IsRealised φ.obj φ.hom φ.hom₂ (closedStandard hs) (closedStandard hs') p := by
  refine isRealised_closedStandard_of_humphries φ hobj hpants hcopants hcup hcap (fun g hg => ?_)
    hs hs' p
  obtain ⟨a, b, v, h, ha, hb, hv⟩ := hcurves g hg
  have : ConnectedSpace (valueBordism φ.obj φ.hom (closedComponentSentence g)).carrier := by
    obtain ⟨obj, hom, hom₂, rel⟩ := φ
    subst hobj
    exact connectedSpace_closedComponentSentence_of_classOf hom (eq_of_heq hpants)
      (eq_of_heq hcopants) (eq_of_heq hcup) (eq_of_heq hcap) g
  exact exists_realised_humphriesSystem h ha hb hv

end BordismPresentation.Generation
