/-
Diffeomorphisms realised by paragraphs.
-/
import Canon.Bordism.BordismBicat
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus
import Canon.Lemmas.BordismPresentation.Generation.ParagraphValues

/-!
# Diffeomorphisms realised by paragraphs

For values of the generators of a computad in the oriented bordism bicategory, an isomorphism
between the values of two sentences is realised when the classes of its mapping cylinder and of
that of its inverse are values of paragraphs.  Realised isomorphisms contain the identities and
are closed under inverses and composites.

## Main definitions

* `BordismPresentation.Generation.valueBordism`: the value of a sentence, read as a bordism.
* `BordismPresentation.Generation.IsRealised`: the predicate.

## Main results

* `IsRealised.refl`, `IsRealised.symm`, `IsRealised.trans`: the groupoid laws.
* `IsRealised.of_class_eq`: it depends only on the class of the mapping cylinder.
-/

universe u

open CategoryTheory Bicategory BordismB

noncomputable section

namespace BordismPresentation.Generation

open TwoBordism (Class)

variable {G₀ : Type u} {o : G₀ → (BordismBicat 1).carrier}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    ((BordismBicat 1).evalWord o a ⟶ (BordismBicat 1).evalWord o b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence o m f ⟶ (BordismBicat 1).evalSentence o m g)}
  {a b : FreeMonoidalCategory G₀} {f g h : BinarySentence G₁ a b}

/-- Isomorphisms with one class of mapping cylinders have inverses with one class. -/
theorem ofDiffeo_symm_congr {n : ℕ} {M N : ClosedOrientedManifold n} {S T : BordismB M N}
    {p q : CollarDiffeo S T} (h : Class.ofDiffeo q = Class.ofDiffeo p) :
    Class.ofDiffeo q.symm = Class.ofDiffeo p.symm := by
  rw [← Class.id_vcomp (Class.ofDiffeo q.symm), ← Class.vcomp_ofDiffeo_symm' p,
    Class.vcomp_assoc, ← h, Class.vcomp_ofDiffeo_symm, Class.vcomp_id]

variable (o m) in
/-- The value of a sentence, read as a bordism. -/
abbrev valueBordism (f : BinarySentence G₁ a b) :
    BordismB ((BordismBicat 1).evalWord o a).as ((BordismBicat 1).evalWord o b).as :=
  (BordismBicat 1).evalSentence o m f

variable (o m t) in
/-- The isomorphism `p` between the values of the sentences `f` and `g` is realised: the classes of
its mapping cylinder and of that of its inverse are values of paragraphs. -/
def IsRealised (f g : BinarySentence G₁ a b)
    (p : CollarDiffeo (valueBordism o m f) (valueBordism o m g)) : Prop :=
  IsParagraphValue (BordismBicat 1) o m t f g (Class.ofDiffeo p) ∧
    IsParagraphValue (BordismBicat 1) o m t g f (Class.ofDiffeo p.symm)

namespace IsRealised

/-- The identity of a value is realised. -/
theorem refl (f : BinarySentence G₁ a b) : IsRealised o m t f f (CollarDiffeo.refl _) := by
  have h : IsParagraphValue (BordismBicat 1) o m t f f
      (Class.ofDiffeo (CollarDiffeo.refl _)) :=
    (congrArg (IsParagraphValue (BordismBicat 1) o m t f f)
      (Class.ofDiffeo_refl _).symm).mp (IsParagraphValue.id f)
  exact ⟨h, h⟩

/-- The inverse of a realised isomorphism is realised. -/
theorem symm {p} (hp : IsRealised o m t f g p) : IsRealised o m t g f p.symm :=
  ⟨hp.2, hp.1⟩

/-- A composite of realised isomorphisms is realised. -/
theorem trans {p q} (hp : IsRealised o m t f g p) (hq : IsRealised o m t g h q) :
    IsRealised o m t f h (p.trans q) :=
  ⟨(congrArg (IsParagraphValue (BordismBicat 1) o m t f h)
      (Class.vcomp_ofDiffeo p q)).mp (hp.1.comp hq.1),
    (congrArg (IsParagraphValue (BordismBicat 1) o m t h f)
      (Class.vcomp_ofDiffeo q.symm p.symm)).mp (hq.2.comp hp.2)⟩

/-- Being realised depends only on the class of the mapping cylinder. -/
theorem of_class_eq {p q} (hp : IsRealised o m t f g p)
    (h : Class.ofDiffeo q = Class.ofDiffeo p) : IsRealised o m t f g q := by
  exact ⟨h ▸ hp.1, ofDiffeo_symm_congr h ▸ hp.2⟩

end IsRealised

end BordismPresentation.Generation
