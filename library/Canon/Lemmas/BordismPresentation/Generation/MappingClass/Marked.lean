/-
Realised isomorphisms which carry marked pieces to marked pieces.
-/
import Canon.Lemmas.Bordism.CellLaws
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.Calculus

/-!
# Marked values

A mark on a bordism relates labels to points, for instance each point of a piece to its image.
Values of sentences with marks are isomorphic when a realised isomorphism carries the one mark onto
the other.  Over manifolds without points the structure symbols do this exactly, so composites of
symbols are known as maps.

## Main definitions

* `noMark`, `markComp`, `markTensor`: marks of composites and tensor products.
* `IsMarkedIso`: marked values are isomorphic.

## Main results

* `IsMarkedIso.assoc`, `leftUnit`, `rightUnit`, `tensorator`, `leftUnitNat`, `braidNat`: the
  structure symbols.
-/

universe u v

open CategoryTheory Bicategory BordismB
open BordismB.BordismBicat (monoidalCells)

noncomputable section

namespace BordismPresentation.Generation

open TwoBordism (Class)

section Pieces

variable {n : ℕ} {M N : ClosedOrientedManifold n}

/-- A bijection carries the image of a mark to the image of the carried mark. -/
theorem exists_mark_iff {X Y X' Y' : Type} {i : X → X'} {j : Y → Y'} {p : X → Y}
    {P : X' → Y'} (hp : Function.Bijective p) (hP : Function.Injective P)
    (h : ∀ w, P (i w) = j (p w)) {μ : X → Prop} {ν : Y → Prop}
    (hμ : ∀ w, μ w ↔ ν (p w)) (z : X') :
    (∃ w, μ w ∧ z = i w) ↔ ∃ w, ν w ∧ P z = j w := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨p w, (hμ w).1 hw, h w⟩
  · rintro ⟨w, hw, hz⟩
    obtain ⟨v, rfl⟩ := hp.2 w
    exact ⟨v, (hμ v).2 hw, hP (hz.trans (h v).symm)⟩

/-- A point outside no collar: the collars of a piece between manifolds without points are
empty. -/
theorem isPieceMap_apply {M₀ N₀ : ClosedOrientedManifold n} [IsEmpty M₀.carrier]
    [IsEmpty N₀.carrier] {S T : BordismB M N} {Θ : S.carrier → T.carrier} {X : BordismB M₀ N₀}
    {i : X.carrier → S.carrier} {i' : X.carrier → T.carrier} (h : IsPieceMap Θ X i i')
    (p : X.carrier) : Θ (i p) = i' p := by
  obtain ⟨_, _, h⟩ := h
  exact h p (fun ⟨q, _⟩ => isEmptyElim q.2) fun ⟨q, _⟩ => isEmptyElim q.2

end Pieces

variable {G₀ : Type u} {o : G₀ → (BordismBicat 1).carrier}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    ((BordismBicat 1).evalWord o a ⟶ (BordismBicat 1).evalWord o b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence o m f ⟶ (BordismBicat 1).evalSentence o m g)}
  {a b c d a' b' c' : FreeMonoidalCategory G₀} {A : Type v}

instance : IsEmpty ((BordismBicat 1).evalWord o .unit).as.carrier :=
  inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)

instance [IsEmpty ((BordismBicat 1).evalWord o a).as.carrier]
    [IsEmpty ((BordismBicat 1).evalWord o b).as.carrier] :
    IsEmpty ((BordismBicat 1).evalWord o (a.tensor b)).as.carrier :=
  inferInstanceAs (IsEmpty (((BordismBicat 1).evalWord o a).as.carrier ⊕
    ((BordismBicat 1).evalWord o b).as.carrier))

/-- The mark without points. -/
def noMark (f : BinarySentence G₁ a b) : A → (valueBordism o m f).carrier → Prop :=
  fun _ _ => False

/-- The mark of the value of a composite given by marks of the values of its two parts. -/
def markComp {f : BinarySentence G₁ a b} {f' : BinarySentence G₁ b c}
    (μ : A → (valueBordism o m f).carrier → Prop)
    (μ' : A → (valueBordism o m f').carrier → Prop) :
    A → (valueBordism o m (f'.comp f)).carrier → Prop := fun x z =>
  (∃ w, μ x w ∧ z = glueL (valueBordism o m f) (valueBordism o m f') w) ∨
    ∃ w, μ' x w ∧ z = glueR (valueBordism o m f) (valueBordism o m f') w

/-- The mark of the value of a tensor product given by marks of the values of its two factors. -/
def markTensor {f : BinarySentence G₁ a b} {f' : BinarySentence G₁ a' b'}
    (μ : A → (valueBordism o m f).carrier → Prop)
    (μ' : A → (valueBordism o m f').carrier → Prop) :
    A → (valueBordism o m (f.tensor f')).carrier → Prop := fun x z =>
  Sum.elim (μ x) (μ' x) z

variable (o m t) in
/-- Some realised isomorphism carries the mark `μ` of the value of `f` onto the mark `ν` of the
value of `g`. -/
def IsMarkedIso (f g : BinarySentence G₁ a b) (μ : A → (valueBordism o m f).carrier → Prop)
    (ν : A → (valueBordism o m g).carrier → Prop) : Prop :=
  ∃ p, IsRealised o m t f g p ∧ ∀ x z, μ x z ↔ ν x (p z)

namespace IsMarkedIso

variable {f g h : BinarySentence G₁ a b} {μ : A → (valueBordism o m f).carrier → Prop}
  {ν : A → (valueBordism o m g).carrier → Prop} {ξ : A → (valueBordism o m h).carrier → Prop}

/-- A marked value is isomorphic to itself. -/
theorem refl (f : BinarySentence G₁ a b) (μ : A → (valueBordism o m f).carrier → Prop) :
    IsMarkedIso o m t f f μ μ :=
  ⟨_, IsRealised.refl f, fun _ _ => Iff.rfl⟩

/-- Marked isomorphism is symmetric. -/
theorem symm (hp : IsMarkedIso o m t f g μ ν) : IsMarkedIso o m t g f ν μ :=
  let ⟨p, hp, h⟩ := hp
  ⟨p.symm, hp.symm, fun x z => by rw [h x (p.symm z), p.apply_symm_apply]⟩

/-- Marked isomorphism is transitive. -/
theorem trans (hp : IsMarkedIso o m t f g μ ν) (hq : IsMarkedIso o m t g h ν ξ) :
    IsMarkedIso o m t f h μ ξ :=
  let ⟨p, hp, h⟩ := hp
  let ⟨q, hq, h'⟩ := hq
  ⟨p.trans q, hp.trans hq, fun x z => (h x z).trans (h' x (p z))⟩

/-- Marks with the same points may be exchanged. -/
theorem congr {μ' : A → (valueBordism o m f).carrier → Prop}
    {ν' : A → (valueBordism o m g).carrier → Prop} (hp : IsMarkedIso o m t f g μ ν)
    (hμ : ∀ x z, μ' x z ↔ μ x z) (hν : ∀ x z, ν' x z ↔ ν x z) : IsMarkedIso o m t f g μ' ν' :=
  let ⟨p, hp, h⟩ := hp
  ⟨p, hp, fun x z => (hμ x z).trans ((h x z).trans (hν x (p z)).symm)⟩

/-- Marked isomorphisms glue. -/
theorem glue {f' g' : BinarySentence G₁ b c} {μ' : A → (valueBordism o m f').carrier → Prop}
    {ν' : A → (valueBordism o m g').carrier → Prop} (hp : IsMarkedIso o m t f g μ ν)
    (hq : IsMarkedIso o m t f' g' μ' ν') :
    IsMarkedIso o m t (f'.comp f) (g'.comp g) (markComp μ μ') (markComp ν ν') :=
  let ⟨p, hp, h⟩ := hp
  let ⟨q, hq, h'⟩ := hq
  ⟨glueDiffeo p q, hp.glue hq, fun x z => or_congr
    (exists_mark_iff p.toDiffeomorph.bijective (glueDiffeo p q).toDiffeomorph.injective
      (glueDiffeo_glueL p q) (h x) z)
    (exists_mark_iff q.toDiffeomorph.bijective (glueDiffeo p q).toDiffeomorph.injective
      (glueDiffeo_glueR p q) (h' x) z)⟩

/-- Marked isomorphisms add up. -/
theorem sum {f' g' : BinarySentence G₁ a' b'} {μ' : A → (valueBordism o m f').carrier → Prop}
    {ν' : A → (valueBordism o m g').carrier → Prop} (hp : IsMarkedIso o m t f g μ ν)
    (hq : IsMarkedIso o m t f' g' μ' ν') :
    IsMarkedIso o m t (f.tensor f') (g.tensor g') (markTensor μ μ') (markTensor ν ν') :=
  let ⟨p, hp, h⟩ := hp
  let ⟨q, hq, h'⟩ := hq
  ⟨p.sum q, hp.sum hq, fun x z => by
    rcases z with z | z
    · exact h x z
    · exact h' x z⟩

/-- Empty marks correspond under any realised isomorphism. -/
theorem of_noMark {p} (hp : IsRealised o m t f g p) :
    IsMarkedIso (A := A) o m t f g (noMark _) (noMark _) :=
  ⟨p, hp, fun _ _ => Iff.rfl⟩

end IsMarkedIso

namespace IsMarkedIso

/-- The associator keeps the three marks. -/
theorem assoc (f : BinarySentence G₁ a b) (g : BinarySentence G₁ b c) (h : BinarySentence G₁ c d)
    (μ : A → (valueBordism o m f).carrier → Prop) (ν : A → (valueBordism o m g).carrier → Prop)
    (ξ : A → (valueBordism o m h).carrier → Prop) :
    IsMarkedIso o m t (h.comp (g.comp f)) ((h.comp g).comp f) (markComp (markComp μ ν) ξ)
      (markComp μ (markComp ν ξ)) := by
  obtain ⟨Θ, hΘ, hl, hm, hr⟩ := (monoidalCells 1).associator
    ((BordismBicat 1).evalSentence o m f) ((BordismBicat 1).evalSentence o m g)
    ((BordismBicat 1).evalSentence o m h)
  obtain ⟨p, hp, hpΘ⟩ :=
    exists_isRealised_of_symbol_inv (t := t) (.assocComp h g f) hΘ
  refine ⟨p, hp, fun x z => ?_⟩
  constructor
  · rintro (⟨_, ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact .inl ⟨w, hw, (hpΘ _).trans (hl w)⟩
    · exact .inr ⟨_, .inl ⟨w, hw, rfl⟩, (hpΘ _).trans (hm w)⟩
    · exact .inr ⟨_, .inr ⟨w, hw, rfl⟩, (hpΘ _).trans (hr w)⟩
  · intro hz
    have hinj := p.toDiffeomorph.injective
    rcases hz with ⟨w, hw, hz⟩ | ⟨_, ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩, hz⟩
    · exact .inl ⟨_, .inl ⟨w, hw, rfl⟩, hinj (hz.trans ((hpΘ _).trans (hl w)).symm)⟩
    · exact .inl ⟨_, .inr ⟨w, hw, rfl⟩, hinj (hz.trans ((hpΘ _).trans (hm w)).symm)⟩
    · exact .inr ⟨w, hw, hinj (hz.trans ((hpΘ _).trans (hr w)).symm)⟩

/-- An identity applied first may be removed. -/
theorem leftUnit [IsEmpty ((BordismBicat 1).evalWord o a).as.carrier]
    (f : BinarySentence G₁ a b) (μ : A → (valueBordism o m f).carrier → Prop) :
    IsMarkedIso o m t (f.comp (BinarySentence.id a)) f (markComp (noMark _) μ) μ := by
  obtain ⟨Θ, hΘ, ⟨ε, -, hr⟩, -⟩ :=
    (monoidalCells 1).leftUnitor ((BordismBicat 1).evalSentence o m f)
  obtain ⟨p, hp, hpΘ⟩ := exists_isRealised_of_symbol (t := t) (.rightUnitComp f) hΘ
  refine ⟨p, hp, fun x z => ⟨?_, fun hz => ?_⟩⟩
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact hw.elim
    · exact ((hpΘ _).trans (hr w fun ⟨q, _⟩ => isEmptyElim q.2)).symm ▸ hw
  · exact .inr ⟨p z, hz, p.toDiffeomorph.injective
      ((hpΘ _).trans (hr _ fun ⟨q, _⟩ => isEmptyElim q.2)).symm⟩

/-- An identity applied afterwards may be removed. -/
theorem rightUnit [IsEmpty ((BordismBicat 1).evalWord o b).as.carrier]
    (f : BinarySentence G₁ a b) (μ : A → (valueBordism o m f).carrier → Prop) :
    IsMarkedIso o m t ((BinarySentence.id b).comp f) f (markComp μ (noMark _)) μ := by
  obtain ⟨Θ, hΘ, ⟨ε, -, hr⟩, -⟩ :=
    (monoidalCells 1).rightUnitor ((BordismBicat 1).evalSentence o m f)
  obtain ⟨p, hp, hpΘ⟩ := exists_isRealised_of_symbol (t := t) (.leftUnitComp f) hΘ
  refine ⟨p, hp, fun x z => ⟨?_, fun hz => ?_⟩⟩
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact ((hpΘ _).trans (hr w fun ⟨q, _⟩ => isEmptyElim q.2)).symm ▸ hw
    · exact hw.elim
  · exact .inl ⟨p z, hz, p.toDiffeomorph.injective
      ((hpΘ _).trans (hr _ fun ⟨q, _⟩ => isEmptyElim q.2)).symm⟩

/-- The tensorator keeps the four marks. -/
theorem tensorator (f : BinarySentence G₁ a b) (f' : BinarySentence G₁ b c)
    (g : BinarySentence G₁ a' b') (g' : BinarySentence G₁ b' c')
    (μ : A → (valueBordism o m f).carrier → Prop) (μ' : A → (valueBordism o m f').carrier → Prop)
    (ν : A → (valueBordism o m g).carrier → Prop) (ν' : A → (valueBordism o m g').carrier → Prop) :
    IsMarkedIso o m t ((f'.comp f).tensor (g'.comp g)) ((f'.tensor g').comp (f.tensor g))
      (markTensor (markComp μ μ') (markComp ν ν'))
      (markComp (markTensor μ ν) (markTensor μ' ν')) := by
  obtain ⟨Θ, hΘ, h₁, h₂, h₃, h₄⟩ := (monoidalCells 1).tensorComp
    ((BordismBicat 1).evalSentence o m f) ((BordismBicat 1).evalSentence o m f')
    ((BordismBicat 1).evalSentence o m g) ((BordismBicat 1).evalSentence o m g')
  obtain ⟨p, hp, hpΘ⟩ :=
    exists_isRealised_of_symbol_inv (t := t) (.tensorator f' g' f g) hΘ
  have hinj := p.toDiffeomorph.injective
  refine ⟨p, hp, fun x z => ⟨?_, ?_⟩⟩
  · rcases z with z | z
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact .inl ⟨.inl w, hw, (hpΘ _).trans (h₁ w)⟩
      · exact .inr ⟨.inl w, hw, (hpΘ _).trans (h₂ w)⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact .inl ⟨.inr w, hw, (hpΘ _).trans (h₃ w)⟩
      · exact .inr ⟨.inr w, hw, (hpΘ _).trans (h₄ w)⟩
  · rintro (⟨w | w, hw, hz⟩ | ⟨w | w, hw, hz⟩)
    · obtain rfl := hinj (hz.trans ((hpΘ _).trans (h₁ w)).symm)
      exact .inl ⟨w, hw, rfl⟩
    · obtain rfl := hinj (hz.trans ((hpΘ _).trans (h₃ w)).symm)
      exact .inl ⟨w, hw, rfl⟩
    · obtain rfl := hinj (hz.trans ((hpΘ _).trans (h₂ w)).symm)
      exact .inr ⟨w, hw, rfl⟩
    · obtain rfl := hinj (hz.trans ((hpΘ _).trans (h₄ w)).symm)
      exact .inr ⟨w, hw, rfl⟩

/-- The left unitor moves a bordism between empty manifolds out of the product with the unit. -/
theorem leftUnitNat [IsEmpty ((BordismBicat 1).evalWord o a).as.carrier]
    [IsEmpty ((BordismBicat 1).evalWord o b).as.carrier]
    (f : BinarySentence G₁ a b) (μ : A → (valueBordism o m f).carrier → Prop) :
    IsMarkedIso o m t
      ((BinarySentence.word (.sym (.leftUnitor b))).comp ((BinarySentence.id .unit).tensor f))
      (f.comp (.word (.sym (.leftUnitor a))))
      (markComp (markTensor (noMark _) μ) (noMark _)) (markComp (noMark _) μ) := by
  obtain ⟨⟨Θ, hΘ, _⟩, hf⟩ :=
    (monoidalCells 1).leftUnitorNat ((BordismBicat 1).evalSentence o m f)
  obtain ⟨p, hp, hpΘ⟩ := exists_isRealised_of_symbol_inv (t := t) (.leftUnitNat f) hΘ
  have h : ∀ w, p (glueL _ _ (Sum.inr w)) = glueR _ _ w := fun w =>
    (hpΘ _).trans (isPieceMap_apply hf w)
  refine ⟨p, hp, fun x z => ⟨?_, ?_⟩⟩
  · rintro (⟨w | w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact hw.elim
    · exact .inr ⟨w, hw, h w⟩
    · exact hw.elim
  · rintro (⟨w, hw, hz⟩ | ⟨w, hw, hz⟩)
    · exact hw.elim
    · exact .inl ⟨.inr w, hw, p.toDiffeomorph.injective (hz.trans (h w).symm)⟩

/-- The braiding exchanges two bordisms between empty manifolds. -/
theorem braidNat [IsEmpty ((BordismBicat 1).evalWord o a).as.carrier]
    [IsEmpty ((BordismBicat 1).evalWord o a').as.carrier]
    [IsEmpty ((BordismBicat 1).evalWord o b).as.carrier]
    [IsEmpty ((BordismBicat 1).evalWord o b').as.carrier]
    (f : BinarySentence G₁ a a') (g : BinarySentence G₁ b b')
    (μ : A → (valueBordism o m f).carrier → Prop) (ν : A → (valueBordism o m g).carrier → Prop) :
    IsMarkedIso o m t ((BinarySentence.word (.sym (.braid a' b'))).comp (f.tensor g))
      ((g.tensor f).comp (.word (.sym (.braid a b))))
      (markComp (markTensor μ ν) (noMark _)) (markComp (noMark _) (markTensor ν μ)) := by
  obtain ⟨⟨Θ, hΘ, _⟩, hf, hg⟩ := (monoidalCells 1).braidingNat
    ((BordismBicat 1).evalSentence o m f) ((BordismBicat 1).evalSentence o m g)
  obtain ⟨p, hp, hpΘ⟩ := exists_isRealised_of_symbol_inv (t := t) (.braidNat f g) hΘ
  have h : ∀ w, p (glueL _ _ (Sum.inl w)) = glueR _ _ (Sum.inr w) := fun w =>
    (hpΘ _).trans (isPieceMap_apply hf w)
  have h' : ∀ w, p (glueL _ _ (Sum.inr w)) = glueR _ _ (Sum.inl w) := fun w =>
    (hpΘ _).trans (isPieceMap_apply hg w)
  refine ⟨p, hp, fun x z => ⟨?_, ?_⟩⟩
  · rintro (⟨w | w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact .inr ⟨.inr w, hw, h w⟩
    · exact .inr ⟨.inl w, hw, h' w⟩
    · exact hw.elim
  · rintro (⟨w, hw, hz⟩ | ⟨w | w, hw, hz⟩)
    · exact hw.elim
    · exact .inl ⟨.inr w, hw, p.toDiffeomorph.injective (hz.trans (h' w).symm)⟩
    · exact .inl ⟨.inl w, hw, p.toDiffeomorph.injective (hz.trans (h w).symm)⟩

/-- The unit of the equivalence of the left unitor has no marks. -/
theorem leftUnitorUnit (a : FreeMonoidalCategory G₀) :
    IsMarkedIso (A := A) o m t (BinarySentence.id (G₁ := G₁) (FreeMonoidalCategory.unit.tensor a))
      ((BinarySentence.word (.symInv (.leftUnitor a))).comp (.word (.sym (.leftUnitor a))))
      (noMark _) (markComp (noMark _) (noMark _)) := by
  obtain ⟨Θ, hΘ, -⟩ :=
    ((monoidalCells 1).leftUnitorUnit ((BordismBicat 1).evalWord o a)).1
  obtain ⟨p, hp, -⟩ := exists_isRealised_of_symbol (t := t) (.unit (.leftUnitor a)) hΘ
  exact (of_noMark hp).congr (fun _ _ => Iff.rfl)
    fun _ _ => ⟨by rintro (⟨_, h, -⟩ | ⟨_, h, -⟩) <;> exact h, False.elim⟩

/-- The counit of the equivalence of the left unitor has no marks. -/
theorem leftUnitorCounit (a : FreeMonoidalCategory G₀) :
    IsMarkedIso (A := A) o m t
      ((BinarySentence.word (.sym (.leftUnitor a))).comp (.word (.symInv (.leftUnitor a))))
      (BinarySentence.id (G₁ := G₁) a) (markComp (noMark _) (noMark _)) (noMark _) := by
  obtain ⟨Θ, hΘ, -⟩ :=
    ((monoidalCells 1).leftUnitorUnit ((BordismBicat 1).evalWord o a)).2
  obtain ⟨p, hp, -⟩ := exists_isRealised_of_symbol (t := t) (.counit (.leftUnitor a)) hΘ
  exact (of_noMark hp).congr
    (fun _ _ => ⟨by rintro (⟨_, h, -⟩ | ⟨_, h, -⟩) <;> exact h, False.elim⟩) fun _ _ => Iff.rfl

/-- The unit of the equivalence of the braiding has no marks. -/
theorem braidUnit (a b : FreeMonoidalCategory G₀) :
    IsMarkedIso (A := A) o m t (BinarySentence.id (G₁ := G₁) (a.tensor b))
      ((BinarySentence.word (.symInv (.braid a b))).comp (.word (.sym (.braid a b))))
      (noMark _) (markComp (noMark _) (noMark _)) := by
  obtain ⟨Θ, hΘ, -⟩ := ((monoidalCells 1).braidingUnit ((BordismBicat 1).evalWord o a)
    ((BordismBicat 1).evalWord o b)).1
  obtain ⟨p, hp, -⟩ := exists_isRealised_of_symbol (t := t) (.unit (.braid a b)) hΘ
  exact (of_noMark hp).congr (fun _ _ => Iff.rfl)
    fun _ _ => ⟨by rintro (⟨_, h, -⟩ | ⟨_, h, -⟩) <;> exact h, False.elim⟩

end IsMarkedIso

end BordismPresentation.Generation
