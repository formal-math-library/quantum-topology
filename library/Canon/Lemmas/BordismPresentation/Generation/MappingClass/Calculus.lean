/-
Operations on realised isomorphisms between values of sentences.
-/
import Canon.Bordism.BordismBicatCells
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.Realised

/-!
# Realised isomorphisms under the operations

Realised isomorphisms between values of sentences are closed under gluing and disjoint union, and
the value of a structure symbol which is the mapping cylinder of a map gives a realised isomorphism
with that map.

## Main results

* `IsRealised.glue`, `IsRealised.sum`: the two operations.
* `exists_collarDiffeo_of_isMappingCylinder`: a mapping cylinder is `Class.ofDiffeo`.
* `isRealised_of_symbol`, `exists_isRealised_of_symbol`: the symbols.
-/

universe u

open CategoryTheory Bicategory BordismB

noncomputable section

namespace BordismPresentation.Generation

open TwoBordism (Class)

/-- The class of the mapping cylinder of a map is `Class.ofDiffeo` of an isomorphism which is
that map. -/
theorem exists_collarDiffeo_of_isMappingCylinder {n : ℕ} {M N : ClosedOrientedManifold n}
    {S T : BordismB M N} {c : Class S T} {Θ : S.carrier → T.carrier}
    (h : c.IsMappingCylinder Θ) :
    ∃ p : CollarDiffeo S T, c = Class.ofDiffeo p ∧ ∀ x, p x = Θ x := by
  obtain ⟨Ψ, hΨ, hin, hout, hp, rfl⟩ := h
  exact ⟨⟨Ψ, hΨ, hin, hout⟩, rfl, hp⟩

/-- Gluing the inverses gives the inverse of the gluing. -/
theorem glueDiffeo_symm {n : ℕ} {M N P : ClosedOrientedManifold n} {S T : BordismB M N}
    {S' T' : BordismB N P} (p : CollarDiffeo S T) (q : CollarDiffeo S' T') :
    (glueDiffeo p q).symm = glueDiffeo p.symm q.symm := by
  refine CollarDiffeo.ext fun x => ?_
  rcases glue_cases T T' x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [glueDiffeo_glueL]
    conv_lhs => rw [← p.apply_symm_apply w, ← glueDiffeo_glueL p q (p.symm w)]
    exact CollarDiffeo.symm_apply_apply _ _
  · rw [glueDiffeo_glueR]
    conv_lhs => rw [← q.apply_symm_apply w, ← glueDiffeo_glueR p q (q.symm w)]
    exact CollarDiffeo.symm_apply_apply _ _

variable {G₀ : Type u} {o : G₀ → (BordismBicat 1).carrier}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    ((BordismBicat 1).evalWord o a ⟶ (BordismBicat 1).evalWord o b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence o m f ⟶ (BordismBicat 1).evalSentence o m g)}
  {a b c a' b' : FreeMonoidalCategory G₀}

/-- Realised isomorphisms glue. -/
theorem IsRealised.glue {f f' : BinarySentence G₁ a b} {g g' : BinarySentence G₁ b c}
    {p : CollarDiffeo (valueBordism o m f) (valueBordism o m f')}
    {q : CollarDiffeo (valueBordism o m g) (valueBordism o m g')}
    (hp : IsRealised o m t f f' p) (hq : IsRealised o m t g g' q) :
    IsRealised o m t (g.comp f) (g'.comp f') (glueDiffeo p q) := by
  have key : ∀ {f f' : BinarySentence G₁ a b} {g g' : BinarySentence G₁ b c}
      {p : CollarDiffeo (valueBordism o m f) (valueBordism o m f')}
      {q : CollarDiffeo (valueBordism o m g) (valueBordism o m g')},
      IsParagraphValue (BordismBicat 1) o m t f f' (Class.ofDiffeo p) →
      IsParagraphValue (BordismBicat 1) o m t g g' (Class.ofDiffeo q) →
      IsParagraphValue (BordismBicat 1) o m t (g.comp f) (g'.comp f')
        (Class.ofDiffeo (glueDiffeo p q)) := by
    intro f f' g g' p q h h'
    refine (congrArg (IsParagraphValue (BordismBicat 1) o m t (g.comp f) (g'.comp f')) ?_).mp
      ((h.whiskerRight g).comp (h'.whiskerLeft f'))
    exact (Oriented.CobBicat.whiskerRight_comp_whiskerLeft_eq _ _).trans
      (Class.hglue_ofDiffeo p q)
  exact ⟨key hp.1 hq.1, glueDiffeo_symm p q ▸ key hp.2 hq.2⟩

/-- Realised isomorphisms add up under disjoint union. -/
theorem IsRealised.sum {f f' : BinarySentence G₁ a b} {g g' : BinarySentence G₁ a' b'}
    {p : CollarDiffeo (valueBordism o m f) (valueBordism o m f')}
    {q : CollarDiffeo (valueBordism o m g) (valueBordism o m g')}
    (hp : IsRealised o m t f f' p) (hq : IsRealised o m t g g' q) :
    IsRealised o m t (f.tensor g) (f'.tensor g') (p.sum q) := by
  have key : ∀ {f f' : BinarySentence G₁ a b} {g g' : BinarySentence G₁ a' b'}
      {p : CollarDiffeo (valueBordism o m f) (valueBordism o m f')}
      {q : CollarDiffeo (valueBordism o m g) (valueBordism o m g')},
      IsParagraphValue (BordismBicat 1) o m t f f' (Class.ofDiffeo p) →
      IsParagraphValue (BordismBicat 1) o m t g g' (Class.ofDiffeo q) →
      IsParagraphValue (BordismBicat 1) o m t (f.tensor g) (f'.tensor g')
        (Class.ofDiffeo (p.sum q)) := by
    intro f f' g g' p q h h'
    exact (congrArg (IsParagraphValue (BordismBicat 1) o m t (f.tensor g) (f'.tensor g'))
      (Class.sum_ofDiffeo p q)).mp (h.tensor h')
  refine ⟨key hp.1 hq.1, ?_⟩
  have h : (p.sum q).symm = p.symm.sum q.symm :=
    CollarDiffeo.ext fun x => by rcases x with x | x <;> rfl
  exact h ▸ key hp.2 hq.2

/-- A structure symbol whose value is the mapping cylinder of `p` realises `p`. -/
theorem isRealised_of_symbol {f g : BinarySentence G₁ a b} (x : BinaryWord₂.Symbol G₁ f g)
    {p : CollarDiffeo (valueBordism o m f) (valueBordism o m g)}
    (h : ((BordismBicat 1).evalSymbol₂ o m x).hom = Class.ofDiffeo p) :
    IsRealised o m t f g p := by
  refine ⟨(congrArg (IsParagraphValue (BordismBicat 1) o m t f g) h).mp (.sym x), ?_⟩
  refine (congrArg (IsParagraphValue (BordismBicat 1) o m t g f) ?_).mp (.symInv x)
  have e : Class.vcomp ((BordismBicat 1).evalSymbol₂ o m x).inv (Class.ofDiffeo p) =
      Class.id _ :=
    h ▸ ((BordismBicat 1).evalSymbol₂ o m x).inv_hom_id
  exact (Class.vcomp_id _).symm.trans ((congrArg (Class.vcomp _)
    (Class.vcomp_ofDiffeo_symm p).symm).trans ((Class.vcomp_assoc _ _ _).symm.trans
      ((congrArg (fun c => Class.vcomp c (Class.ofDiffeo p.symm)) e).trans (Class.id_vcomp _))))

/-- A structure symbol whose value is the mapping cylinder of a map realises that map. -/
theorem exists_isRealised_of_symbol {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g)
    {Θ : (valueBordism o m f).carrier → (valueBordism o m g).carrier}
    (h : Class.IsMappingCylinder (S := valueBordism o m f) (T := valueBordism o m g)
      ((BordismBicat 1).evalSymbol₂ o m x).hom Θ) :
    ∃ p, IsRealised o m t f g p ∧ ∀ z, p z = Θ z :=
  let ⟨p, hp, hz⟩ := exists_collarDiffeo_of_isMappingCylinder h
  ⟨p, isRealised_of_symbol x hp, hz⟩

/-- A structure symbol whose inverse has as value the mapping cylinder of a map realises the
inverse of that map. -/
theorem exists_isRealised_of_symbol_inv {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g)
    {Θ : (valueBordism o m g).carrier → (valueBordism o m f).carrier}
    (h : Class.IsMappingCylinder (S := valueBordism o m g) (T := valueBordism o m f)
      ((BordismBicat 1).evalSymbol₂ o m x).inv Θ) :
    ∃ p, IsRealised o m t g f p ∧ ∀ z, p z = Θ z := by
  obtain ⟨p, hp, hz⟩ := exists_collarDiffeo_of_isMappingCylinder h
  refine ⟨p, ?_, hz⟩
  suffices hs : ((BordismBicat 1).evalSymbol₂ o m x).hom = Class.ofDiffeo p.symm by
    have := (isRealised_of_symbol (t := t) x hs).symm
    exact this.of_class_eq (congrArg Class.ofDiffeo (CollarDiffeo.ext fun _ => rfl))
  have e : Class.vcomp (Class.ofDiffeo p) ((BordismBicat 1).evalSymbol₂ o m x).hom =
      Class.id _ :=
    hp ▸ ((BordismBicat 1).evalSymbol₂ o m x).inv_hom_id
  exact (Class.id_vcomp _).symm.trans ((congrArg (fun c => Class.vcomp c _)
    (Class.vcomp_ofDiffeo_symm' p).symm).trans ((Class.vcomp_assoc _ _ _).trans
      ((congrArg (Class.vcomp (Class.ofDiffeo p.symm)) e).trans (Class.vcomp_id _))))

end BordismPresentation.Generation
