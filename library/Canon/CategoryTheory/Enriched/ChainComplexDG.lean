import Canon.Lemmas.CategoryTheory.Enriched.CochainComplexDG
import Mathlib.Algebra.Homology.CochainComplexOpposite

/-!
# The differential graded category of chain complexes

The chain complexes in a preadditive category are the objects of a differential graded category
over `ℤ`.  It is transported from the one of cochain complexes along the reindexing `n ↦ -n`, so
that homology and degrees are indexed homologically.

## Main definitions

* `CategoryTheory.EnrichedDGCategory.chainComplexDG`: the differential graded category of the
  chain complexes of a preadditive category.
* `CategoryTheory.EnrichedDGCategory.chainMapCycles`: a chain map as a cycle of degree `0`.
-/

universe v u

namespace CategoryTheory.EnrichedDGCategory

open CochainComplex.HomComplex

variable (A : Type u) [Category.{v} A] [Preadditive A]

/-- The cochain complex with `M_{-n}` in degree `n`. -/
noncomputable abbrev reindexUp (M : ChainComplex A ℤ) : CochainComplex A ℤ :=
  (ChainComplex.cochainComplexEquivalence A).functor.obj M

/-- The differential graded category of chain complexes in a preadditive category `A`.  An element
of degree `p` of `Map (M, N)` is a family of morphisms `f : M_i ⟶ N_{i + p}`, its differential
is `d f = d ∘ f - (-1)^p (f ∘ d)`, and elements compose degreewise, without signs.

See more: lurie-ha p.88
Convention: A may be any preadditive category, the source's additive categories being among them. The Hom complexes are the reindexed complexes of cochains of Mathlib, with index i on a chain complex read as -i on a cochain complex. -/
noncomputable instance chainComplexDG : EnrichedDGCategory.{v} ℤ (ChainComplex A ℤ) where
  hom M N := cochainHom ℤ (reindexUp A M) (reindexUp A N)
  comp p q n h := cochainComp ℤ p q n h
  id M := (Cochain.ofHom (𝟙 (reindexUp A M)) : Cochain _ _ 0)
  leibniz {L M N} := (cochainComplexDG ℤ).leibniz (X := reindexUp A L) (Y := reindexUp A M)
    (Z := reindexUp A N)
  id_comp {M N} := (cochainComplexDG ℤ).id_comp (X := reindexUp A M) (Y := reindexUp A N)
  comp_id {M N} := (cochainComplexDG ℤ).comp_id (X := reindexUp A M) (Y := reindexUp A N)
  assoc {K L M N} := (cochainComplexDG ℤ).assoc (W := reindexUp A K) (X := reindexUp A L)
    (Y := reindexUp A M) (Z := reindexUp A N)

/-- A chain map read as a cycle of degree `0`: the functor from chain complexes to the category
of cycles of degree `0` of their differential graded category. -/
noncomputable def chainMapCycles :
    ChainComplex A ℤ ⥤ ZeroCycles ℤ (ChainComplex A ℤ) where
  obj M := ZeroCycles.mk M
  map φ := ⟨(Cochain.ofHom ((ChainComplex.cochainComplexEquivalence A).functor.map φ) :
      Cochain _ _ 0), LinearMap.mem_ker.2 (δ_ofHom _)⟩
  map_id M := Subtype.ext (congrArg Cochain.ofHom (Functor.map_id _ M))
  map_comp φ ψ := Subtype.ext
    ((congrArg Cochain.ofHom (Functor.map_comp _ φ ψ)).trans (Cochain.ofHom_comp _ _))

end CategoryTheory.EnrichedDGCategory
