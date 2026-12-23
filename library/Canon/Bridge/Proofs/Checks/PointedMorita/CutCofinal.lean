/-
Counting the members of finite sets of natural numbers is cofinal.
-/
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.Checks.PointedMorita.CutSets
import Canon.Lemmas.FoundationalLemmas.Cofinal.OppositeCommas
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.PreorderExhaustion

/-!
# The functor that counts cuts is cofinal

The finite sets of natural numbers with a monotone map to `[n]` are the graphs of monotone maps
from finite sets of natural numbers to `[n]`.  Ordered by inclusion they form a contractible nerve:
those below a number `k` can all be extended by the value `n` at `k`.

## Main results

* `FactorizationHomology.CutSet.isCofinal_count`
-/

open CategoryTheory Simplicial Opposite InfinityCat

namespace FactorizationHomology.CutSet

/-- The graphs of the monotone maps from nonempty finite sets of natural numbers to
`{0, …, n}`. -/
abbrev Graph (n : ℕ) : Type :=
  {T : Finset (ℕ × Fin (n + 1)) // T.Nonempty ∧ ∀ p ∈ T, ∀ q ∈ T, p.1 ≤ q.1 → p.2 ≤ q.2}

/-- The graphs of monotone maps to `{0, …, n}` form a contractible nerve. -/
theorem isContractible_nerve_graph (n : ℕ) : Canon.IsContractibleSSet (nerve (Graph n)) := by
  let S : ℕ → Set (Graph n) := fun k => {T | ∀ p ∈ T.1, p.1 ≤ k}
  have hS : Monotone S := fun k l h T hT p hp => (hT p hp).trans h
  let single (k : ℕ) (y : Fin (n + 1)) : Graph n :=
    ⟨{(k, y)}, Finset.singleton_nonempty _, by simp⟩
  refine Canon.isContractible_nerve_of_exhaustion hS
    (fun T => ⟨T.1.sup Prod.fst, fun p hp => Finset.le_sup (f := Prod.fst) hp⟩) (p₀ := single 0 0)
    (by simp [S, single]) fun k => ?_
  have hk (T : S k) : ∀ p ∈ insert (k + 1, Fin.last n) T.1.1, p.1 ≤ k + 1 := fun p hp => by
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact le_rfl
    · exact (T.2 p hp).trans k.le_succ
  let extend (T : S k) : S (k + 1) :=
    ⟨⟨insert (k + 1, Fin.last n) T.1.1, Finset.insert_nonempty _ _, fun p hp q hq h => by
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact Fin.le_last _
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact absurd (h.trans (T.2 q hq)) (by simp)
      · exact T.1.2.2 p hp q hq h⟩, hk T⟩
  have nat {F G : S k ⥤ S (k + 1)} (h : ∀ x, F.obj x ≤ G.obj x) : Canon.HasNatTrans F G :=
    ⟨{ app := fun x => homOfLE (h x), naturality := fun _ _ _ => Subsingleton.elim _ _ }⟩
  let F : S k ⥤ S (k + 1) :=
    Monotone.functor (f := extend) fun T U h => Finset.insert_subset_insert _ h
  let c (T : S (k + 1)) : S k ⥤ S (k + 1) := (Functor.const _).obj T
  have hsub (T : S k) : T.1.1 ⊆ (extend T).1.1 := Finset.subset_insert _ _
  have hmem (T : S k) : {(k + 1, Fin.last n)} ⊆ (extend T).1.1 :=
    Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
  let z : S k := ⟨single 0 0, by simp [S, single]⟩
  exact .trans _ F _ (.rel _ _ (nat hsub)) (.trans _
    (c ⟨single (k + 1) (Fin.last n), by simp [S, single]⟩) _ (.symm _ _ (.rel _ _ (nat hmem)))
      (.trans _ (c (extend z)) _ (.rel _ _ (nat fun _ => hmem z))
        (.symm _ _ (.rel _ _ (nat fun _ => hsub z)))))

/-- The graph of the map that belongs to an object of a comma category. -/
def graph (d : DeltaN.{0} 1) : CostructuredArrow count d ⥤ Graph (d.shape 0).len where
  obj X := ⟨Finset.univ.image fun i => ((X.left.enum i : ℕ), (X.hom 0).toOrderHom i),
    Finset.univ_nonempty.image _, by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
      exact (X.hom 0).toOrderHom.monotone (X.left.enum.le_iff_le.1 h)⟩
  map {X Y} f := homOfLE <| Finset.image_subset_iff.2 fun i _ =>
    Finset.mem_image.2 ⟨place (leOfHom f.left) i, Finset.mem_univ _,
      Prod.ext (enum_place (leOfHom f.left) i) (by rw [← CostructuredArrow.w f]; rfl)⟩

/-- The members of the graph are the members of the set with their values. -/
theorem mem_graph {d : DeltaN.{0} 1} {X : CostructuredArrow count d} {p} :
    p ∈ ((graph d).obj X).1 ↔ ∃ i, ((X.left.enum i : ℕ), (X.hom 0).toOrderHom i) = p := by
  simp [graph]

/-- Maps between objects of the comma category are inclusions of graphs, and each graph occurs. -/
instance isEquivalence_graph (d : DeltaN.{0} 1) : (graph d).IsEquivalence where
  faithful := ⟨fun _ => CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩
  full := ⟨fun {X Y} f => by
    have h (i) := mem_graph.1 (leOfHom f (mem_graph.2 ⟨i, rfl⟩))
    have hle : X.left ≤ Y.left := fun x hx => by
      obtain ⟨j, hj⟩ := h (X.left.enum.symm ⟨x, hx⟩)
      have hx' : (Y.left.enum j : ℕ) = x := (congrArg Prod.fst hj).trans
        (congrArg Subtype.val (X.left.enum.apply_symm_apply ⟨x, hx⟩))
      exact hx' ▸ (Y.left.enum j).2
    refine ⟨CostructuredArrow.homMk (homOfLE hle) (funext fun ⟨0, _⟩ => SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => ?_))), Subsingleton.elim _ _⟩
    obtain ⟨j, hj⟩ := h i
    obtain rfl : j = place hle i := Y.left.enum.injective
      (Subtype.ext ((congrArg Prod.fst hj).trans (enum_place hle i).symm))
    exact congrArg Prod.snd hj⟩
  essSurj := ⟨fun T => by
    let K : CutSet := ⟨T.1.image Prod.fst, T.2.1.image _⟩
    have hK (i) : ∃ y, ((K.enum i : ℕ), y) ∈ T.1 := by
      obtain ⟨p, hp, h⟩ := Finset.mem_image.1 (K.enum i).2
      exact ⟨p.2, h ▸ hp⟩
    choose φ hφ using hK
    let f : count.obj K ⟶ d := fun ⟨0, _⟩ => SimplexCategory.Hom.mk
      ⟨φ, fun i j h => T.2.2 _ (hφ i) _ (hφ j) (K.enum.monotone h)⟩
    refine ⟨CostructuredArrow.mk f, ⟨eqToIso (Subtype.ext (Finset.ext fun p => ?_))⟩⟩
    refine mem_graph.trans ⟨?_, fun hp => ?_⟩
    · rintro ⟨i, rfl⟩
      exact hφ i
    · let i := K.enum.symm ⟨p.1, Finset.mem_image_of_mem _ hp⟩
      have hi : (K.enum i : ℕ) = p.1 := congrArg Subtype.val (K.enum.apply_symm_apply _)
      exact ⟨i, Prod.ext hi ((T.2.2 _ (hφ i) p hp hi.le).antisymm (T.2.2 p hp _ (hφ i) hi.ge))⟩⟩

/-- **Counting cuts is cofinal.** -/
theorem isCofinal_count : InfinityCat.IsCofinal (nerveMap CutSet.count.op) := by
  refine FoundationalLemmas.Cofinal.isLeftCofinal_nerveMap_of_isWeakEquivalence _ fun y => ?_
  refine FoundationalLemmas.Cofinal.isWeakEquivalence_nerve_of_equivalence
    (costructuredArrowOpEquivalence count y.unop).symm
      (FoundationalLemmas.Cofinal.isWeakEquivalence_nerve_op ?_)
  exact FoundationalLemmas.Cofinal.isWeakEquivalence_nerve_of_equivalence
    (graph y.unop).asEquivalence
      ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (isContractible_nerve_graph _))

end FactorizationHomology.CutSet
