/-
The handle which joins two neighbouring handles along the curve of their junction.
-/
import Canon.Lemmas.BordismPresentation.Generation.Proofs.BeltClass
import Canon.Lemmas.BordismPresentation.Generation.Proofs.JoinInsert
import Canon.Lemmas.BordismPresentation.Generation.Proofs.JunctionTwist
import Canon.Lemmas.BordismPresentation.Generation.Proofs.SmoothTwistCurves

/-!
# Joins at the curves of the junctions

A paragraph value into a closed value whose belt is a curve with a realised twist which it absorbs
has the same properties for every isotopic curve which carries a Dehn twist.  So joins at the
seam of the middle circle, opened by the left Frobeniusator, give joins at the curves of the
junctions of one standard model of the pants.

## Main results

* `BordismPresentation.Generation.exists_join_of_isotopic`: change of the curve.
* `BordismPresentation.Generation.exists_junctionJoins`: the joins at the junctions.
-/

universe u

open Set CategoryTheory Bicategory
open scoped Manifold ContDiff
open BordismB
open BordismB.TwoBordism (Class)

noncomputable section

namespace BordismPresentation.Generation

section Transfer

variable {G₀ : Type u} {ob : G₀ → (BordismBicat 1).carrier}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {gen : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    ((BordismBicat 1).evalWord ob a ⟶ (BordismBicat 1).evalWord ob b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence ob gen f ⟶ (BordismBicat 1).evalSentence ob gen g)}
  {x y : FreeMonoidalCategory G₀} [IsEmpty ((BordismBicat 1).evalWord ob x).as.carrier]
  [IsEmpty ((BordismBicat 1).evalWord ob y).as.carrier] {fM : BinarySentence G₁ x y}

/-- **A join moves along isotopies of its curve.** -/
theorem exists_join_of_isotopic {g : ℕ}
    (hS : Surface.IsOfType (valueBordism ob gen fM).carrier g 0 0) (hg : 1 ≤ g)
    {s s' : Set (valueBordism ob gen fM).carrier}
    (h : ∃ (fK : BinarySentence G₁ x y)
      (k : Class (valueBordism ob gen fK) (valueBordism ob gen fM))
      (q : CollarDiffeo (valueBordism ob gen fM) (valueBordism ob gen fM)),
      IsParagraphValue (BordismBicat 1) ob gen t fK fM k ∧ IsRealised ob gen t fM fM q ∧
      Surface.IsDehnTwist (valueBordism ob gen fM).orientation ∅ s
        (QuotientGroup.mk (toMember q)) ∧
      Class.vcomp k (Class.ofDiffeo q) = k ∧
      ∀ W : BordismB (toSurface (valueBordism ob gen fK)) (toSurface (valueBordism ob gen fM)),
        toClass (Hom.mk W) = k → ∃ c, Handle.HasBelt W c ∧
          Surface.IsotopicWithCompactSupport c (surfaceEquiv (valueBordism ob gen fM) '' s))
    (hiso : Surface.IsotopicWithCompactSupport s s')
    (he : ∃ τ, Surface.IsDehnTwist (valueBordism ob gen fM).orientation ∅ s' τ) :
    ∃ (fK : BinarySentence G₁ x y)
      (k : Class (valueBordism ob gen fK) (valueBordism ob gen fM))
      (q : CollarDiffeo (valueBordism ob gen fM) (valueBordism ob gen fM)),
      IsParagraphValue (BordismBicat 1) ob gen t fK fM k ∧ IsRealised ob gen t fM fM q ∧
      Surface.IsDehnTwist (valueBordism ob gen fM).orientation ∅ s'
        (QuotientGroup.mk (toMember q)) ∧
      Class.vcomp k (Class.ofDiffeo q) = k ∧
      ∀ W : BordismB (toSurface (valueBordism ob gen fK)) (toSurface (valueBordism ob gen fM)),
        toClass (Hom.mk W) = k → ∃ c, Handle.HasBelt W c ∧
          Surface.IsotopicWithCompactSupport c (surfaceEquiv (valueBordism ob gen fM) '' s') := by
  obtain ⟨fK, k, q, hk, hq, hqs, hkq, hbelt⟩ := h
  obtain ⟨τ, hτ⟩ := he
  refine ⟨fK, k, q, hk, hq, (eq_of_isDehnTwist_of_isotopic hS hg hqs hτ hiso).symm ▸ hτ, hkq,
    fun W hW => ?_⟩
  obtain ⟨c, hc, hcs⟩ := hbelt W hW
  exact ⟨c, hc, hcs.trans (hiso.image (surfaceEquiv _).toHomeomorph)⟩

end Transfer

open BordismPresentation.Model
open Manifold (halfLineMk)
open CategoryTheory.Bicategory.RibbonGen₁ (A one)

variable {I : BuildInput}

/-- **The joins at the junctions**, along the middle circle of an opened seam. -/
theorem exists_junctionJoins (hI : I.IsCircleInput) (hA : I.data.IsAnomalyFree) :
    ∃ ι : I.mul.carrier → ℂ,
      IsStandardPants (I.mul : BordismB (circle.sum circle) circle) ι ∧
      ∀ g (i j : Fin g), (i : ℕ) + 1 = j →
        ∀ f : (glue I.mul (BordismB.reverse I.mul)).carrier →
          (dataBordism I (closedComponentSentence.{0} g)).carrier,
        IsInteriorPiece (glue I.mul (BordismB.reverse I.mul))
          (dataBordism I (closedComponentSentence g)) f →
        (∀ p, f (glueL I.mul (BordismB.reverse I.mul) p) =
          componentHandle I g i (glueR (BordismB.reverse I.mul) I.mul p)) →
        (∀ q, f (glueR I.mul (BordismB.reverse I.mul) q) =
          componentHandle I g j (glueL (BordismB.reverse I.mul) I.mul q)) →
        ∃ (fK : BinarySentence RibbonGen₁.{0} .unit .unit)
          (k : Class (dataBordism I fK) (dataBordism I (closedComponentSentence g)))
          (q : CollarDiffeo (dataBordism I (closedComponentSentence g))
            (dataBordism I (closedComponentSentence g))),
          IsParagraphValue (BordismBicat 1) (fun _ => I.data.obj) (dataHom I.data)
            (dataHom₂ I.data)
            fK (closedComponentSentence g) k ∧
          IsRealised (fun _ => I.data.obj) (dataHom I.data) (dataHom₂ I.data)
            (closedComponentSentence g) (closedComponentSentence g) q ∧
          Surface.IsDehnTwist (dataBordism I (closedComponentSentence g)).orientation ∅
            (f '' junctionCurve I.mul ι) (QuotientGroup.mk (toMember q)) ∧
          Class.vcomp k (Class.ofDiffeo q) = k ∧
          ∀ W : BordismB (toSurface (dataBordism I fK)) (toSurface
            (dataBordism I (closedComponentSentence g))),
            toClass (Hom.mk W) = k → ∃ c, Handle.HasBelt W c ∧
              Surface.IsotopicWithCompactSupport c
                (surfaceEquiv (dataBordism I (closedComponentSentence g)) ''
                  (f '' junctionCurve I.mul ι)) := by
  obtain ⟨ι, hι, p, hp, hiso⟩ := exists_isotopic_middleSeam hI
    (t := collarWidth / 2) (half_pos collarWidth_mem.1)
  have : IsEmpty ((BordismBicat 1).evalWord (fun _ => I.data.obj)
      (FreeMonoidalCategory.unit : FreeMonoidalCategory PUnit.{1})).as.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)
  refine ⟨ι, hι, fun g i j hij f hf hl hr => ?_⟩
  obtain ⟨e, he, hsm, hor, hint, hm⟩ := exists_annulus_junctionCurve hι
  exact exists_join_of_isotopic (isOfType_closedComponentValue hI g)
    (Nat.succ_le_of_lt i.pos)
    (exists_joinInsert hI (isRealised_frobeniusatorLeft hA (ψ := p) hp) rfl i j hij f hl hr)
    (hf.isotopicWithCompactSupport_image hiso)
    (hm ▸ exists_isDehnTwist_image hf he hsm hor hint)

end BordismPresentation.Generation
