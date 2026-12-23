/-
The finest admissible congruence on the paragraphs of a presentation, and its bicategory of
classes.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.Transfer

/-!
# The syntactic symmetric monoidal bicategory of a presentation

For a symmetric monoidal 2-computad `G`, the relation `G.freeRel` on paragraphs is the finest
admissible congruence: the intersection of all congruences whose classes form a symmetric
monoidal bicategory under the formal operations. For a presentation `P = (G, R)`, the relation
`P.freeRel` is the finest congruence containing `G.freeRel` and `R`. Both are admissible, and
`P.freeQuotient` is the symmetric monoidal bicategory of binary words, binary sentences and
classes of paragraphs under `P.freeRel`.
-/

universe u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

namespace SymmetricMonoidalComputad

variable (G : SymmetricMonoidalComputad.{u})

/-- The relation `~` on the paragraphs of `G`: the finest admissible congruence, that is, the
intersection of all of them. -/
def freeRel : ParRel G :=
  fun _ _ _ _ p q => ∀ r : ParRel G, IsAdmissible r → r p q

variable {G} in
/-- The intersection of the congruences with a property `S` is a congruence. -/
theorem IsCongruence.of_forall {S : ParRel G → Prop} (H : ∀ r, S r → IsCongruence r) :
    IsCongruence (fun _ _ _ _ p q => ∀ r, S r → r p q : ParRel G) :=
  ⟨fun _ _ _ _ => ⟨fun p r hr => (H r hr).1.refl p, fun h r hr => (H r hr).1.symm (h r hr),
      fun h h' r hr => (H r hr).1.trans (h r hr) (h' r hr)⟩,
    fun _ _ _ _ _ _ _ _ _ hp hq r hr => (H r hr).2.1 (hp r hr) (hq r hr),
    fun _ _ _ _ _ _ _ _ _ _ _ hp hq r hr => (H r hr).2.2.1 (hp r hr) (hq r hr),
    fun _ _ _ _ _ _ _ _ _ _ _ _ hp hq r hr => (H r hr).2.2.2 (hp r hr) (hq r hr)⟩

/-- The relation `~` is itself admissible. -/
theorem isAdmissible_freeRel : IsAdmissible G.freeRel :=
  IsAdmissible.of_forall (ρ := fun r : {r : ParRel G // IsAdmissible r} => r.1)
    (fun _ _ _ _ _ _ h r hr => h ⟨r, hr⟩) (fun r => r.2)
    (IsCongruence.of_forall fun _ hr => hr.fst.fst)

end SymmetricMonoidalComputad

namespace SymmetricMonoidalPresentation

open SymmetricMonoidalComputad

variable (P : SymmetricMonoidalPresentation.{u})

/-- The relation on the paragraphs of a presentation `P = (G, R)` whose classes are the
2-morphisms of `F(G)/R`: the finest congruence that contains the relation `~` of `F(G)` and the
generating relations `R`. -/
def freeRel : ParRel P.toSymmetricMonoidalComputad :=
  fun _ _ _ _ p q => ∀ r : ParRel P.toSymmetricMonoidalComputad,
    (IsCongruence r ∧
      (∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄
        (s t : Paragraph P.gen₂ f g), P.toSymmetricMonoidalComputad.freeRel s t → r s t) ∧
      ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄
        (s t : Paragraph P.gen₂ f g), P.rel s t → r s t) → r p q

/-- The relation of `F(G)/R` is admissible. -/
theorem isAdmissible_freeRel : IsAdmissible P.freeRel :=
  IsAdmissible.of_forall (ρ := fun _ : Unit => P.toSymmetricMonoidalComputad.freeRel)
    (fun _ _ _ _ _ _ h _ hr => hr.2.1 _ _ (h ()))
    (fun _ => P.toSymmetricMonoidalComputad.isAdmissible_freeRel)
    (IsCongruence.of_forall fun _ hr => hr.1)

/-- The generating relations hold in `F(G)/R`: related paragraphs have the same class. -/
theorem freeRel_of_rel {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    {s t : Paragraph P.gen₂ f g} (h : P.rel s t) : P.freeRel s t :=
  fun _ hr => hr.2.2 _ _ h

/-- The relation of `F(G)/R` is the finest admissible congruence containing `R`. -/
theorem freeRel_iff {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (p q : Paragraph P.gen₂ f g) :
    P.freeRel p q ↔ ∀ r : ParRel P.toSymmetricMonoidalComputad, IsAdmissible r →
      (∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄
        (s t : Paragraph P.gen₂ f g), P.rel s t → r s t) → r p q :=
  ⟨fun h r hr hR => h r ⟨hr.fst.fst, fun _ _ _ _ _ _ hst => hst r hr, hR⟩,
    fun h => h _ P.isAdmissible_freeRel fun _ _ _ _ _ _ => P.freeRel_of_rel⟩

/-- The symmetric monoidal bicategory `F(G)/R` of a presentation `P = (G, R)`, built from the
syntax: the binary words in `G₀`, the binary sentences in `G₁`, and the classes of paragraphs in
`G₂` under the finest admissible congruence that contains the generating relations `R`, with
the formal operations and the classes of the structure symbols as structure cells. -/
def freeQuotient : SymMonBicat.{u, u, u} :=
  quotient P.freeRel P.isAdmissible_freeRel

end SymmetricMonoidalPresentation

end CategoryTheory.Bicategory
