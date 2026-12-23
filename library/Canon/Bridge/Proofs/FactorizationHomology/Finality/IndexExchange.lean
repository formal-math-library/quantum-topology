import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplexMap

/-!
# Exchanging the index of a mapping simplex

Let two families of subcomplexes be indexed by two simplicial sets, with a relation between the
vertices of the two indices.  If the vertices related to every simplex of the first mapping
simplex form a weakly contractible part of the second index and the members related to each
vertex of the second index model its member, one family models a subcomplex containing both
exactly if the other does.

## Main definitions

* `SSet.mappingSimplex.relatedPart`

## Main results

* `SSet.mappingSimplex.isWeakEquivalence_toUnion_iff_of_related`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

noncomputable section

namespace SSet.mappingSimplex

open Canon

variable {T T' K : SSet.{u}} (F : T _⦋0⦌ → K.Subcomplex) (R : T _⦋0⦌ → T' _⦋0⦌ → Prop)

/-- The simplices of a mapping simplex over the vertices related to a vertex of another index. -/
def relatedPart (t' : T' _⦋0⦌) : (mappingSimplex F : SSet.{u}).Subcomplex :=
  (T.fullSubcomplex_o fun t ↦ R t t').preimage ((mappingSimplex F).ι ≫ fst T K)

/-- The family on the vertices related to a vertex of another index. -/
abbrev relatedFamily (t' : T' _⦋0⦌) :
    (T.fullSubcomplex_o fun t ↦ R t t' : SSet.{u}) _⦋0⦌ → K.Subcomplex :=
  fun t ↦ F t.1

/-- The simplices over related vertices as the mapping simplex of the related family. -/
def relatedPartIso (t' : T' _⦋0⦌) :
    (relatedPart F R t' : SSet.{u}) ≅ (mappingSimplex (relatedFamily F R t') : SSet.{u}) where
  hom :=
    { app := fun _ ↦ ↾fun z ↦ ⟨(⟨z.1.1.1, z.2⟩, z.1.1.2), z.1.2⟩
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ ↾fun z ↦ ⟨⟨(z.1.1.1, z.1.2), z.2⟩, z.1.1.2⟩
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- **Exchange of indices.** Two families model a subcomplex containing them together if the
related vertices are weakly contractible over each simplex of the first mapping simplex and model
the member at each vertex of the second index. -/
theorem isWeakEquivalence_toUnion_iff_of_related (F' : T' _⦋0⦌ → K.Subcomplex)
    (hF' : ∀ e : T' _⦋1⦌, F' (T'.δ 1 e) ≤ F' (T'.δ 0 e))
    (hR : ∀ (e : T' _⦋1⦌) t, R t (T'.δ 1 e) → R t (T'.δ 0 e))
    (hle : ∀ t t', R t t' → F t ≤ F' t')
    (L : K.Subcomplex) (hL : ∀ t, F t ≤ L) (hL' : ∀ t', F' t' ≤ L)
    (hcontr : ∀ {n : ℕ} (t : T _⦋n⦌),
      (∃ x : K _⦋n⦌, ((t, x) : (T ⊗ K).obj (op ⦋n⦌)) ∈ (mappingSimplex F).obj (op ⦋n⦌)) →
      IsWeakEquivalence (terminal.from (T'.fullSubcomplex_o fun t' ↦
        ∀ i, R (T.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op t) t' : SSet.{u})))
    (hfib : ∀ t', IsWeakEquivalence (toUnion (relatedFamily F R t') (F' t')
      fun t ↦ hle t.1 t' (by simpa using t.2 0))) :
    IsWeakEquivalence (toUnion F L hL) ↔ IsWeakEquivalence (toUnion F' L hL') := by
  let F'' := relatedPart F R
  let g : (mappingSimplex F : SSet.{u}) ⟶ K := (mappingSimplex F).ι ≫ snd T K
  have hleg : ∀ t', F'' t' ≤ (F' t').preimage g := fun t' m z hz ↦
    hle _ t' (hz 0) m (z.2 0)
  have hmono : ∀ e : T' _⦋1⦌, F'' (T'.δ 1 e) ≤ F'' (T'.δ 0 e) :=
    fun e m z hz i ↦ hR e _ (hz i)
  have hp : IsWeakEquivalence ((mappingSimplex F'').ι ≫ snd T' (mappingSimplex F : SSet.{u})) :=
    isWeakEquivalence_snd F'' fun {n} z ↦ hcontr z.1.1 ⟨z.1.2, z.2⟩
  have hm : IsWeakEquivalence (map hleg) := by
    refine isWeakEquivalence_map hleg hmono hF' fun t' ↦ ?_
    have e : fibreMap hleg t' = (relatedPartIso F R t').hom ≫
        toUnion (relatedFamily F R t') (F' t') fun t ↦ hle t.1 t' (by simpa using t.2 0) :=
      rfl
    rw [e]
    have : IsIso (relatedPartIso F R t').hom := (relatedPartIso F R t').isIso_hom
    exact (IsWeakEquivalence.of_isIso _).comp (hfib t')
  rw [← hp.comp_iff_right, ← hm.comp_iff_right,
    show map hleg ≫ toUnion F' L hL' =
      ((mappingSimplex F'').ι ≫ snd T' (mappingSimplex F : SSet.{u})) ≫ toUnion F L hL from rfl]

end SSet.mappingSimplex

end
