/-
The bicategory of classes of paragraphs of a 2-computad is free on it.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.Existence

/-!
# The syntactic symmetric monoidal bicategory of a 2-computad

For a symmetric monoidal 2-computad `G`, the symmetric monoidal bicategory `G.freeQuotient` has
the binary words as objects, the binary sentences as 1-morphisms and, as 2-morphisms, the
classes of paragraphs under `G.freeRel`, the finest admissible congruence. It is free on the
presentation with the generators of `G` and no relations: two paragraphs have the same value
under all values of the generators in symmetric monoidal bicategories exactly when `G.freeRel`
relates them.
-/

universe w v u₁ u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

namespace SymmetricMonoidalComputad

open SymmetricMonoidalPresentation

variable (G : SymmetricMonoidalComputad.{u})

/-- The symmetric monoidal bicategory `F(G)` of a 2-computad, built from the syntax: the binary
words, the binary sentences and the classes of paragraphs under the finest admissible
congruence, with the formal operations. -/
def freeQuotient : SymMonBicat.{u, u, u} :=
  quotient G.freeRel G.isAdmissible_freeRel

/-- The tautological model of the generators of `G` in `F(G)`. -/
def freeModel : Model ⟨G, fun _ _ => False⟩ G.freeQuotient :=
  tautModel ⟨G, fun _ _ => False⟩ G.isAdmissible_freeRel fun _ _ _ _ _ _ h => h.elim

/-- Two paragraphs have the same class in `F(G)` exactly when the finest admissible congruence
relates them. -/
theorem freeModel_paragraph_eq_iff {a b : FreeMonoidalCategory G.gen₀}
    {f g : BinarySentence G.gen₁ a b} (p q : Paragraph G.gen₂ f g) :
    G.freeModel.paragraph p = G.freeModel.paragraph q ↔ G.freeRel p q :=
  tautModel_paragraph_eq_iff ⟨G, fun _ _ => False⟩ _ _ p q

/-- Paragraphs related by the finest admissible congruence have the same value under all values
of the generators, in symmetric monoidal bicategories of any size. -/
theorem model_paragraph_eq_of_freeRel {N : SymMonBicat.{w, v, u₁}}
    (φ : Model ⟨G, fun _ _ => False⟩ N) {a b : FreeMonoidalCategory G.gen₀}
    {f g : BinarySentence G.gen₁ a b} {p q : Paragraph G.gen₂ f g} (h : G.freeRel p q) :
    φ.paragraph p = φ.paragraph q :=
  h φ.ker φ.isAdmissible_ker

/-- The finest admissible congruence relates two paragraphs exactly when they have the same
value under all values of the generators in symmetric monoidal bicategories. -/
theorem freeRel_iff_forall_model {a b : FreeMonoidalCategory G.gen₀}
    {f g : BinarySentence G.gen₁ a b} (p q : Paragraph G.gen₂ f g) :
    G.freeRel p q ↔ ∀ (N : SymMonBicat.{u, u, u}) (φ : Model ⟨G, fun _ _ => False⟩ N),
      φ.paragraph p = φ.paragraph q :=
  ⟨fun h _ φ => G.model_paragraph_eq_of_freeRel φ h,
    fun h => (G.freeModel_paragraph_eq_iff p q).1 (h G.freeQuotient G.freeModel)⟩

/-- The syntactic bicategory `F(G)` is free on the presentation with the generators of `G` and
no relations. -/
theorem isFree_freeQuotient :
    SymmetricMonoidalPresentation.IsFree ⟨G, fun _ _ => False⟩ G.freeQuotient :=
  isFree_quotient ⟨G, fun _ _ => False⟩ G.isAdmissible_freeRel (fun _ _ _ _ _ _ h => h.elim)
    fun p q h => (G.freeRel_iff_forall_model p q).1 h

end SymmetricMonoidalComputad

end CategoryTheory.Bicategory
