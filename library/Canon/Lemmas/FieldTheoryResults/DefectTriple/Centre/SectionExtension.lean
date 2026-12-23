/-
Extension of families with coCartesian edges in one direction.
-/
import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestriction

/-!
# Extension of families from extension at every parameter

If marked maps extend stably from `K` to `L` over every vertex of a quasicategory `Z`, families
on `L` and any simplicial set over `Z` with coCartesian edges along `L` extend from those on `K`
and on a simplicial subset of the parameters.

## Main results

* `FieldTheoryResults.DefectTriple.hasMarkedExtensions_of_forall_vertex`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {X S L Z Q : SSet.{u}} {q : X ⟶ S} {K : L.Subcomplex} {g : L ⊗ Z ⟶ S}

/-- **Families extend when sections extend at every parameter.** -/
theorem hasMarkedExtensions_of_forall_vertex [Quasicategory S] [Quasicategory Z]
    (hq : IsCoCartesianFibration q)
    (h : ∀ z : Z _⦋0⦌, IsStablyExtendable q K (Set.univ : Set (L _⦋1⦌))
      (lift (𝟙 L) (SSet.const z) ≫ g)) (P : Q.Subcomplex) (c : Q ⟶ Z) :
    HasMarkedExtensions q (K.unionProd P) (markProd Set.univ (∅ : Set (Q _⦋1⦌)))
      (L ◁ c ≫ g) := by
  intro f hf hfM
  obtain ⟨a, ha, hac⟩ := exists_hom_coCartesianFamilies (g := g)
    (Subcomplex.unionProd.ι₁ K P ≫ f) (P.ι ≫ c)
    (by rw [Category.assoc, hf, Subcomplex.unionProd.ι₁_ι_assoc,
      MonoidalCategory.whiskerLeft_comp_assoc])
    fun e y => hfM _ (Or.inl ⟨Set.mem_univ _, y.1, rfl⟩)
  obtain ⟨b, hb, hbc⟩ := exists_hom_coCartesianFamilies (g := K.ι ▷ Z ≫ g)
    (Subcomplex.unionProd.ι₂ K P ≫ f) c
    (by rw [Category.assoc, hf, Subcomplex.unionProd.ι₂_ι_assoc, whisker_exchange_assoc])
    fun e y => hfM _ (Or.inl ⟨Set.mem_univ _, y, rfl⟩)
  have w : a ≫ coCartesianSectionsRestrict q g K.ι = P.ι ≫ b := by
    refine coCartesianFamilies_hom_ext ?_ ?_
    · rw [uncurry_comp_coCartesianSectionsRestrict, ha, Category.assoc,
        MonoidalClosed.uncurry_natural_left, hb]
      ext d ⟨l, y⟩
      rfl
    · exact ((Category.assoc _ _ _).trans ((congrArg (a ≫ ·)
          (coCartesianSectionsRestrict_proj q g K.ι)).trans hac)).trans
        ((congrArg (P.ι ≫ ·) hbc).symm.trans (Category.assoc _ _ _).symm)
  have sq : CommSq a P.ι (coCartesianSectionsRestrict q g K.ι) b := ⟨w⟩
  have := rlp_coCartesianSectionsRestrict hq h P.ι (MorphismProperty.monomorphisms.infer_property _)
  have hl : sq.lift ≫ coCartesianSectionsProj q g = c := by
    rw [← coCartesianSectionsRestrict_proj q g K.ι, ← Category.assoc, sq.fac_right]
    exact hbc
  refine ⟨MonoidalClosed.uncurry (sq.lift ≫ (coCartesianSections q g).ι ≫ fst _ _), ?_, ?_, ?_⟩
  · apply (Subcomplex.unionProd.isPushout K P).hom_ext
    · rw [Subcomplex.unionProd.ι₁_ι_assoc, ← MonoidalClosed.uncurry_natural_left, ← Category.assoc,
        sq.fac_left, ha]
    · rw [Subcomplex.unionProd.ι₂_ι_assoc, ← uncurry_comp_coCartesianSectionsRestrict,
        sq.fac_right, hb]
  · exact (uncurry_coCartesianFamilies_comp sq.lift).trans (congrArg (fun k => L ◁ k ≫ g) hl)
  · rintro ⟨e, y⟩ (⟨-, y', hy⟩ | h')
    · obtain rfl : y = Q.σ 0 y' := hy
      exact isCoCartesianEdge_uncurry_coCartesianFamilies sq.lift e y'
    · exact absurd h'.1 (Set.notMem_empty _)

end FieldTheoryResults.DefectTriple

end
