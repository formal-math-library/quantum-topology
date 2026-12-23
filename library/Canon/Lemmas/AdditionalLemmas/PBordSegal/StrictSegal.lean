import Canon.HigherCat.NFold
import Canon.Lemmas.AdditionalLemmas.PBordSegal.Glue
import Canon.Lemmas.HigherCat.DiscreteComplete

/-!
# Embedded bordisms form a strict n-uple category

In every direction and in every simplicial degree the families of embedded bordisms satisfy the
strict Segal condition. In particular the embedded bordisms without parameters, regarded as
discrete spaces, form an n-uple Segal space.

## Main definitions

* `AdditionalLemmas.PBordSegal.vertices r n d`: the bordisms embedded in `ℝ^r × ℝ^d` without parameters,
  as a `d`-uple simplicial space with discrete levels.

## Main results

* `AdditionalLemmas.PBordSegal.existsUnique_slice`: the strict Segal condition.
* `AdditionalLemmas.PBordSegal.isNUpleSegal_vertices`.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

namespace AdditionalLemmas.PBordSegal

variable {r n d : ℕ}

/-- The maps of the Segal condition in the direction that varies. -/
theorem isConcat_map {F : SimplexCategory ⥤ SimplexCategory} (hF : F = 𝟭 _) (p q : ℕ) :
    IsConcat (F.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p))).toOrderHom
      (F.map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0)).toOrderHom
      (F.map (SimplexCategory.subinterval (n := p + q) 0 p (by omega))).toOrderHom
      (F.map (SimplexCategory.subinterval (n := p + q) p q le_rfl)).toOrderHom := by
  subst hF
  exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The maps of the Segal condition in the directions that are fixed. -/
theorem isRepeat_map {F : SimplexCategory ⥤ SimplexCategory} {a : SimplexCategory}
    (hF : F = (Functor.const _).obj a) (p q : ℕ) :
    IsRepeat (F.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p))).toOrderHom
      (F.map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0)).toOrderHom
      (F.map (SimplexCategory.subinterval (n := p + q) 0 p (by omega))).toOrderHom
      (F.map (SimplexCategory.subinterval (n := p + q) p q le_rfl)).toOrderHom := by
  subst hF
  exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The simplicial space of the families of embedded bordisms whose number of intervals varies in
the direction `i` alone. -/
abbrev row (r n : ℕ) (i : Fin d) (k : Fin d → SimplexCategory) : SimplicialObject SSet.{0} :=
  NUpleSimplicialSpace.slice (PBordV r n d) i k

/-- **The strict Segal condition** for embedded bordisms in the direction `i`: two families whose
last and first objects agree are the two parts of exactly one family. -/
theorem existsUnique_slice (i : Fin d) (k : Fin d → SimplexCategory) (p q : ℕ)
    (L : SimplexCategoryᵒᵖ) (x : ((row r n i k) _⦋p⦌).obj L)
    (y : ((row r n i k) _⦋q⦌).obj L)
    (h : ((row r n i k).map
        (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)).op).app L x =
      ((row r n i k).map
        (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).op).app L y) :
    ∃! z : ((row r n i k) _⦋p + q⦌).obj L,
      ((row r n i k).map
          (SimplexCategory.subinterval (n := p + q) 0 p (by omega)).op).app L z = x ∧
        ((row r n i k).map
          (SimplexCategory.subinterval (n := p + q) p q le_rfl).op).app L z = y :=
  existsUnique_reindex (i := i) (isConcat_map (if_pos rfl) p q)
    (fun _ hj => isRepeat_map (if_neg hj) p q) x y h

/-- The bordisms embedded in `ℝ^r × ℝ^d`, without parameters, as a `d`-uple simplicial space with
discrete levels. -/
def vertices (r n d : ℕ) : NUpleSimplicialSpace.{0} d :=
  PBordV r n d ⋙ (evaluation _ _).obj (op ⦋0⦌) ⋙ discrete

/-- The embedded bordisms without parameters form a `d`-uple Segal space with discrete levels. -/
theorem isNUpleSegal_vertices (r n d : ℕ) : IsNUpleSegal (vertices r n d) := fun i k => by
  let X : SSet.{0} := row r n i k ⋙ (evaluation _ _).obj (op ⦋0⦌)
  have : X.IsStrictSegal :=
    isStrictSegal_of_existsUnique_glue fun p y z h => existsUnique_slice i k p 1 (op ⦋0⦌) y z h
  exact isSegalSpace_comp_discrete_of_isStrictSegal X

end AdditionalLemmas.PBordSegal
