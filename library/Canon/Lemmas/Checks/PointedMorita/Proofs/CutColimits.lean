/-
The value of a factorization algebra on an open subset of the line as a colimit over its cuts.
-/
import Canon.FactorizationHomology.ConstructibleAlgebra
import Canon.Lemmas.Checks.FactorizationHomology.Proofs.InterClosedCovers
import Canon.Lemmas.Checks.PointedMorita.CutOpens

/-!
# Codescent along cuts

A finite set does not contain all points of an injective sequence.  So the complements of finitely
many points of the sequence in an open subset `U` of the line form a cover for which a factorization
algebra has codescent, and as these complements are closed under intersections, the value at `U` is
the colimit of the values at them.

## Main results

* `FactorizationHomology.exists_isColimitCocone_cutTop`
-/

open CategoryTheory SSet Simplicial MonoidalCategory Opposite TopologicalSpace InfinityCat

noncomputable section

namespace FactorizationHomology

variable (U : Opens ℝ) (x : ℕ → ℝ)

/-- The open subsets of `U` without cuts, in the sieve that they generate. -/
def cutSieve : CutSetᵒᵖ ⥤ OpenFam.Sieve (Set.range (cutOpen U x)) where
  obj K := ⟨cutOpen U x K.unop, _, ⟨K.unop, rfl⟩, le_rfl⟩
  map f := ⟨cutOpen_anti U x (leOfHom f.unop)⟩

/-- The open subsets of `U` without cuts are cofinal in the sieve that they generate. -/
theorem isCofinal_cutSieve : InfinityCat.IsCofinal (nerveMap (cutSieve U x)) :=
  Checks.isCofinal_nerveMap_of_isCofiltered.{0, 0} _ fun V =>
    { cone_objs := fun a b =>
        ⟨StructuredArrow.mk (Y := op (⟨a.right.unop.1 ∪ b.right.unop.1,
            a.right.unop.2.inl⟩ : CutSet)) (PLift.up fun y hy => ⟨(a.hom.down hy).1, by
              rintro ⟨i, hi, rfl⟩
              rcases Finset.mem_union.1 hi with hi | hi
              · exact (a.hom.down hy).2 ⟨i, hi, rfl⟩
              · exact (b.hom.down hy).2 ⟨i, hi, rfl⟩⟩),
          StructuredArrow.homMk (homOfLE Finset.subset_union_left).op (Subsingleton.elim _ _),
          StructuredArrow.homMk (homOfLE Finset.subset_union_right).op (Subsingleton.elim _ _),
          trivial⟩
      cone_maps := fun a _ _ _ => ⟨a, 𝟙 a, congrArg (𝟙 a ≫ ·) (StructuredArrow.ext _ _
        (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))⟩
      nonempty := by
        obtain ⟨_, ⟨K, rfl⟩, h⟩ := V.exists_le
        exact ⟨StructuredArrow.mk (Y := op K) (PLift.up h)⟩ }

variable {x} {m : ℕ} {s : ℝ → ℕ} {C : SymmetricMonoidalInfinityCategory.{0}}
  {A : nerve (OpenFam ℝ) ⟶ C.total}

/-- **The value at an open subset is the colimit of the values at its complements of cuts.** -/
theorem exists_isColimitCocone_cutTop (hA : IsConstructibleFactorizationAlgebra m s C A)
    (hx : Function.Injective x) :
    ∃ (h : nerve CutSetᵒᵖ ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{0}))
      (c : (underlying C.proj : SSet.{0}) _⦋0⦌),
      h ≫ (underlying C.proj).ι = nerveHomotopy (cutTop U x) ≫ A ∧
        c.1 = A.app (op ⦋0⦌) (ComposableArrows.mk₀ (OpenFam.single.obj U)) ∧
          IsColimitCocone h c := by
  have hin := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (underlying C.proj : SSet.{0}) := quasicategory_fibre C.proj _
  have hS : ∀ W ∈ Set.range (cutOpen U x), W ≤ U := by
    rintro _ ⟨K, rfl⟩
    exact cutOpen_le U x K
  obtain ⟨h, c, h₁, h₂, h₃⟩ := hA.2.2.2.1 U _ hS fun t ht => by
    obtain ⟨i, hi⟩ : ∃ i, x i ∉ t := by
      by_contra! h
      exact t.finite_toSet.not_infinite ((Set.infinite_range_of_injective hx).mono
        (Set.range_subset_iff.2 h))
    refine ⟨_, ⟨⟨{i}, Finset.singleton_nonempty i⟩, rfl⟩, fun y hy => ⟨ht hy, ?_⟩⟩
    rintro ⟨j, hj, rfl⟩
    exact hi (Finset.mem_singleton.1 hj ▸ hy)
  refine ⟨nerveMap (cutSieve U x) ▷ Δ[1] ≫ h, c, ?_, h₂,
    ((isCofinal_cutSieve U x).isColimitCocone_precomp_iff h₃.1).2 h₃⟩
  rw [Category.assoc, h₁, ← Category.assoc, whiskerRight_nerveMap_comp_nerveHomotopy]
  rfl

end FactorizationHomology
