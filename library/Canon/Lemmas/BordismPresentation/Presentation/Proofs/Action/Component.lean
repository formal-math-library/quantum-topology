/-
A homomorphism of the mapping class group into the automorphisms of a sentence lifts the mapping
cylinders as soon as it does on Humphries' twists.
-/
import Canon.Lemmas.BordismPresentation.Generation.Proofs.MappingClassMain
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData

/-!
# Lifts of mapping cylinders

Let `φ₀` be a model in the bordism bicategory and `φ` a model in any bicategory which identifies
only what `φ₀` identifies, every automorphism of the value of a closed sentence `k` being the
value of a paragraph.  Then each such automorphism has one class under `φ₀`, and a homomorphism
from the mapping class group of a connected value of `k` whose values on the twists of a Humphries
system have the classes of their mapping cylinders has them everywhere.

## Main definitions

* `BordismPresentation.IsLift φ₀ φ u q`: the paragraphs with value `u` under `φ` have the class
  of the mapping cylinder of `q` under `φ₀`.

## Main results

* `IsLift.trans`, `IsLift.refl`, `IsLift.symm`, `isLift_of_paragraph`: the groupoid laws.
* `BordismPresentation.isLift_of_humphries`: the reduction to the twists.
-/

open CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation

open Generation
open TwoBordism (Class)

variable (φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1))
  {N : SymMonBicat.{w, v, u₁}} (φ : anomalyFreeModularPresentation.{0}.Model N)
  {k : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit .unit}

/-- Every paragraph with value `u` under `φ` has the class of the mapping cylinder of `q` under
`φ₀`. -/
def IsLift (u : Aut (φ.sentence k))
    (q : CollarDiffeo (valueBordism φ₀.obj φ₀.hom k) (valueBordism φ₀.obj φ₀.hom k)) : Prop :=
  ∀ p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ k k,
    φ.paragraph p = u.hom → φ₀.paragraph p = Class.ofDiffeo q

variable {φ₀ φ}

/-- One paragraph decides a lift. -/
theorem isLift_of_paragraph
    (hle : ∀ p p' : Paragraph anomalyFreeModularPresentation.{0}.gen₂ k k,
      φ.paragraph p = φ.paragraph p' → φ₀.paragraph p = φ₀.paragraph p')
    {u : Aut (φ.sentence k)}
    {q : CollarDiffeo (valueBordism φ₀.obj φ₀.hom k) (valueBordism φ₀.obj φ₀.hom k)}
    {p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ k k}
    (hu : φ.paragraph p = u.hom) (hq : φ₀.paragraph p = Class.ofDiffeo q) : IsLift φ₀ φ u q :=
  fun p' hp' => (hle p' p (hp'.trans hu.symm)).trans hq

/-- The identity lifts the cylinder. -/
theorem IsLift.refl
    (hle : ∀ p p' : Paragraph anomalyFreeModularPresentation.{0}.gen₂ k k,
      φ.paragraph p = φ.paragraph p' → φ₀.paragraph p = φ₀.paragraph p') :
    IsLift φ₀ φ (1 : Aut (φ.sentence k)) (CollarDiffeo.refl _) :=
  isLift_of_paragraph hle (p := Paragraph.idCell k)
    (ParagraphCalculus.evalParagraph_idCell _ _ _ _ _ _ k)
    ((ParagraphCalculus.evalParagraph_idCell _ _ _ _ _ _ k).trans (Class.ofDiffeo_refl _).symm)

variable
  (hle : ∀ p p' : Paragraph anomalyFreeModularPresentation.{0}.gen₂ k k,
    φ.paragraph p = φ.paragraph p' → φ₀.paragraph p = φ₀.paragraph p')
  (hsurj : Function.Surjective
    fun p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ k k => φ.paragraph p)

include hle hsurj

/-- A product lifts the composite, the right factor first. -/
theorem IsLift.trans {u u' : Aut (φ.sentence k)}
    {q q' : CollarDiffeo (valueBordism φ₀.obj φ₀.hom k) (valueBordism φ₀.obj φ₀.hom k)}
    (h : IsLift φ₀ φ u q) (h' : IsLift φ₀ φ u' q') : IsLift φ₀ φ (u' * u) (q.trans q') := by
  obtain ⟨p, hp⟩ := hsurj u.hom
  obtain ⟨p', hp'⟩ := hsurj u'.hom
  refine isLift_of_paragraph hle (p := p'.append p)
    ((N.evalParagraph_append φ.obj φ.hom φ.hom₂ p' p).trans (congrArg₂ (· ≫ ·) hp hp')) ?_
  exact ((BordismBicat 1).evalParagraph_append φ₀.obj φ₀.hom φ₀.hom₂ p' p).trans
    ((congrArg₂ Class.vcomp (h p hp) (h' p' hp')).trans (Class.vcomp_ofDiffeo q q'))

/-- The inverse lifts the inverse. -/
theorem IsLift.symm {u : Aut (φ.sentence k)}
    {q : CollarDiffeo (valueBordism φ₀.obj φ₀.hom k) (valueBordism φ₀.obj φ₀.hom k)}
    (h : IsLift φ₀ φ u q) : IsLift φ₀ φ u⁻¹ q.symm := by
  obtain ⟨p, hp⟩ := hsurj u⁻¹.hom
  obtain ⟨p', hp'⟩ := hsurj u.hom
  refine isLift_of_paragraph hle hp ?_
  have e : φ₀.paragraph (p'.append p) = φ₀.paragraph (Paragraph.idCell k) :=
    hle _ _ ((N.evalParagraph_append φ.obj φ.hom φ.hom₂ p' p).trans
      ((congrArg₂ (· ≫ ·) hp hp').trans
        (u.inv_hom_id.trans (ParagraphCalculus.evalParagraph_idCell _ _ _ _ _ _ k).symm)))
  have e' : Class.vcomp (φ₀.paragraph p) (Class.ofDiffeo q) = Class.id _ :=
    (congrArg (Class.vcomp _) (h p' hp').symm).trans
      (((BordismBicat 1).evalParagraph_append φ₀.obj φ₀.hom φ₀.hom₂ p' p).symm.trans
        (e.trans (ParagraphCalculus.evalParagraph_idCell _ _ _ _ _ _ k)))
  exact (Class.vcomp_id _).symm.trans <| (congrArg (Class.vcomp _)
    (Class.vcomp_ofDiffeo_symm q).symm).trans <| (Class.vcomp_assoc _ _ _).symm.trans <|
      (congrArg (Class.vcomp · (Class.ofDiffeo q.symm)) e').trans (Class.id_vcomp _)

/-- **The reduction to the twists.**  A homomorphism from the mapping class group which lifts the
mapping cylinder of some isomorphism in the class of each twist of a Humphries system lifts all
mapping cylinders. -/
theorem isLift_of_humphries [IsEmpty (φ₀.word .unit).as.carrier] {g : ℕ}
    (hS : Surface.IsOfType (valueBordism φ₀.obj φ₀.hom k).carrier g 0 0) (hg : 1 ≤ g)
    {c : ℕ → Set (valueBordism φ₀.obj φ₀.hom k).carrier}
    (hc : Surface.IsHumphriesSystem g c)
    (ρ : Surface.Mod (valueBordism φ₀.obj φ₀.hom k).orientation
      (∅ : Set (valueBordism φ₀.obj φ₀.hom k).carrier) →* Aut (φ.sentence k))
    (hρ : ∀ i ∈ Surface.humphriesIndices g, ∃ q,
      Surface.IsDehnTwist (valueBordism φ₀.obj φ₀.hom k).orientation ∅ (c i)
        (QuotientGroup.mk (toMember q)) ∧ IsLift φ₀ φ (ρ (QuotientGroup.mk (toMember q))) q)
    (q : CollarDiffeo (valueBordism φ₀.obj φ₀.hom k) (valueBordism φ₀.obj φ₀.hom k)) :
    IsLift φ₀ φ (ρ (QuotientGroup.mk (toMember q))) q := by
  classical
  choose r hr hl using hρ
  let τ : ℕ → Surface.Mod (valueBordism φ₀.obj φ₀.hom k).orientation
      (∅ : Set (valueBordism φ₀.obj φ₀.hom k).carrier) :=
    fun i => if h : i ∈ Surface.humphriesIndices g then QuotientGroup.mk (toMember (r i h)) else 1
  have htop := closure_twists_eq_top_of_isEmpty hS hg hc (τ := τ) fun i hi => by
    simpa [τ, hi] using hr i hi
  suffices h : ∀ x, ∃ q, (QuotientGroup.mk (toMember q) : Surface.Mod
      (valueBordism φ₀.obj φ₀.hom k).orientation
        (∅ : Set (valueBordism φ₀.obj φ₀.hom k).carrier)) = x ∧ IsLift φ₀ φ (ρ x) q by
    obtain ⟨q', hq', hl'⟩ := h (QuotientGroup.mk (toMember q))
    exact fun p hp => (hl' p hp).trans (ofDiffeo_eq_of_mk_eq hq')
  intro x
  refine Subgroup.closure_induction (p := fun x _ => ∃ q,
    (QuotientGroup.mk (toMember q) : Surface.Mod (valueBordism φ₀.obj φ₀.hom k).orientation
      (∅ : Set (valueBordism φ₀.obj φ₀.hom k).carrier)) = x ∧ IsLift φ₀ φ (ρ x) q)
    ?_ ?_ ?_ ?_ (by rw [htop]; trivial :
      x ∈ Subgroup.closure (τ '' (Surface.humphriesIndices g : Set ℕ)))
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨r i hi, by simp [τ, Finset.mem_coe.1 hi],
      by simpa [τ, Finset.mem_coe.1 hi] using hl i hi⟩
  · exact ⟨CollarDiffeo.refl _, by rw [toMember_refl, QuotientGroup.mk_one],
      by rw [map_one]; exact IsLift.refl hle⟩
  · rintro _ _ - - ⟨qa, rfl, ha⟩ ⟨qb, rfl, hb⟩
    exact ⟨qb.trans qa, by rw [toMember_trans, QuotientGroup.mk_mul],
      by rw [map_mul]; exact hb.trans hle hsurj ha⟩
  · rintro _ - ⟨qa, rfl, ha⟩
    exact ⟨qa.symm, mk_toMember_symm qa, by rw [map_inv]; exact ha.symm hle hsurj⟩

end BordismPresentation
