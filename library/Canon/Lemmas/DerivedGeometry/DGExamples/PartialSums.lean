import Canon.Lemmas.DerivedGeometry.DGExamples.QuotientSum
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeCategory
import Canon.Lemmas.DerivedGeometry.SingularSupport.PerfectSupport

/-!
# Sums of more and more quotients of an algebra

For a sequence `f` of elements of a commutative algebra the sums of the quotients by the first `n`
of them.  They are a sequence, and each of them is a retract of the later ones.

* `DerivedGeometry.DGExamples.partialSums`: the sequence;
* `DerivedGeometry.DGExamples.partialSumCocone`: the projections to one of the sums.
-/

open CategoryTheory

noncomputable section

namespace DerivedGeometry.DGExamples

open SemifreeModule CommDGAlgCat

variable (k : Type) [CommRing k] {P : Type} [CommRing P] [Algebra k P] (f : ℕ → P)

/-- The sum of the quotients by the first `n` elements. -/
@[reducible] def partialSum (n : ℕ) : SemifreeModule (ofAlgebra k P).obj :=
  quotientSum k fun i : Fin n => f i

/-- The sums are coherent when the algebra is Noetherian. -/
theorem isCoherent_partialSum [IsNoetherianRing P] [Fact (IsSemifree (ofAlgebra k P))] (n : ℕ) :
    (partialSum k f n).toDGModule.IsCoherent :=
  have : Finite (partialSum k f n).basis := inferInstanceAs (Finite (Fin n × Bool))
  (isCoherent_and_mapSupport_subset_of_finite isCoherent_self_ofAlgebra _).1

/-- A generator of one of these sums as one of another, or zero. -/
def partialSumGen (m n : ℕ) (i : Fin m × Bool) : Fin n × Bool →₀ P :=
  if h : (i.1 : ℕ) < n then Finsupp.single (⟨i.1, h⟩, i.2) 1 else 0

/-- The map between two of these sums that keeps their common summands. -/
def partialSumMap (m n : ℕ) : (partialSum k f m).toDGModule ⟶ (partialSum k f n).toDGModule :=
  (partialSum k f m).lift (partialSumGen m n)
    (fun i => by
      rw [partialSumGen]
      split_ifs with h
      · exact (partialSum k f n).gen_mem (⟨i.1, h⟩, i.2)
      · exact zero_mem _)
    fun i => by
      obtain ⟨i, _ | _⟩ := i
      · refine Eq.trans ?_ (map_zero _).symm
        rw [partialSumGen]
        split_ifs with h
        · exact (partialSum k f n).d_gen (⟨i, h⟩, false)
        · exact map_zero _
      · refine Eq.trans ?_ (Finsupp.linearCombination_single P (f i)
          (v := partialSumGen m n) (i, false)).symm
        rw [partialSumGen, partialSumGen]
        split_ifs with h
        · refine ((partialSum k f n).d_gen (⟨i, h⟩, true)).trans ?_
          exact ((Finsupp.smul_single _ _ _).trans (congrArg _ (mul_one _))).symm
        · exact (map_zero _).trans (smul_zero (A := Fin n × Bool →₀ P) (f i)).symm

theorem partialSumMap_gen {m n : ℕ} (i : Fin m × Bool) :
    (partialSumMap k f m n).toLinearMap ((partialSum k f m).gen i).val = partialSumGen m n i :=
  (partialSum k f m).lift_gen _ _ _ i

theorem partialSumMap_self (n : ℕ) : partialSumMap k f n n = 𝟙 _ :=
  (partialSum k f n).hom_ext fun i => (partialSumMap_gen k f i).trans (dif_pos i.1.2)

theorem partialSumMap_comp {m n : ℕ} (h : m ≤ n) (l : ℕ) :
    partialSumMap k f m n ≫ partialSumMap k f n l = partialSumMap k f m l :=
  (partialSum k f m).hom_ext fun i => by
    refine (congrArg (partialSumMap k f n l).toLinearMap ((partialSumMap_gen k f i).trans
      (dif_pos (i.1.2.trans_le h)))).trans ?_
    exact (partialSumMap_gen k f (n := l) ((⟨i.1, i.1.2.trans_le h⟩, i.2) : Fin n × Bool)).trans
      (partialSumMap_gen k f i).symm

/-- The sums of more and more quotients. -/
def partialSums : ℕ ⥤ SemifreeModuleCat (ofAlgebra k P).obj where
  obj := partialSum k f
  map {m n} _ := ⟨partialSumMap k f m n⟩
  map_id n := InducedCategory.Hom.ext (partialSumMap_self k f n)
  map_comp {_ _ l} h _ := InducedCategory.Hom.ext (partialSumMap_comp k f (leOfHom h) l).symm

/-- The projections to one of the sums. -/
def partialSumCocone (m : ℕ) :
    partialSums k f ⟶ (Functor.const ℕ).obj ((partialSums k f).obj m) where
  app n := ⟨partialSumMap k f n m⟩
  naturality _ _ h := (InducedCategory.Hom.ext (partialSumMap_comp k f (leOfHom h) m)).trans
    (Category.comp_id (obj := SemifreeModuleCat (ofAlgebra k P).obj) _).symm

end DerivedGeometry.DGExamples
