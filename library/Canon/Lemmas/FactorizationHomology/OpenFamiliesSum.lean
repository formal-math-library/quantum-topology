import Canon.FactorizationHomology.OpenFamilies
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.SumFamilies
import Mathlib.Order.CompleteLattice.Basic

/-!
# Algebras over the operad of opens with values in an ordered monoid

A function `v` from the opens of a space to an ordered commutative monoid `L` such that the sum
of the values at disjoint opens inside `V` is at most `v V` gives a map from the ∞-operad of
opens to the symmetric monoidal ∞-category of finite families of elements of `L`.  We translate
the conditions on such a map into inequalities.

## Main definitions and results

* `FactorizationHomology.IsSuperadditive v`: the condition on `v`.
* `FactorizationHomology.sumAlgebra v`: the map of nerves.
* `FactorizationHomology.isOperadMap_sumAlgebra`: it is a map of ∞-operads.
* `FactorizationHomology.isCoCartesianEdge_sumAlgebra_iff`,
  `FactorizationHomology.exists_colimitCocone_sumAlgebra_iff`,
  `FactorizationHomology.isInvertibleEdge_sumAlgebra_iff`: the translations.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory TopologicalSpace InfinityCat Opposite Limits

namespace InfinityCat

/-- In the nerve of a category the edge of a morphism is invertible exactly when the morphism
is an isomorphism. -/
theorem isInvertibleEdge_nerve_mk_iff {D : Type u} [Category.{0} D] {x y : D} (f : x ⟶ y) :
    IsInvertibleEdge (Edge.mk' (X := nerve D) (ComposableArrows.mk₁ f)) ↔ IsIso f := by
  refine Iff.trans (b := IsInvertibleEdge (nerve.edgeMk f))
    ⟨isInvertibleEdge_of_edge_eq rfl, isInvertibleEdge_of_edge_eq rfl⟩ ⟨?_, fun _ => ?_⟩
  · rintro ⟨g, l, ⟨cg⟩, ⟨cl⟩⟩
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective g
    obtain ⟨l, rfl⟩ := nerve.edgeMk_surjective l
    rw [← nerve.edgeMk_id] at cg cl
    have h1 := (nerve.nonempty_compStruct_iff f g (𝟙 x)).1 ⟨cg⟩
    have h2 := (nerve.nonempty_compStruct_iff l f (𝟙 y)).1 ⟨cl⟩
    have h3 : g = l := by
      calc g = (l ≫ f) ≫ g := by rw [h2, Category.id_comp]
        _ = l := by rw [Category.assoc, h1, Category.comp_id]
    exact ⟨g, h1, by rw [h3]; exact h2⟩
  · refine ⟨nerve.edgeMk (inv f), nerve.edgeMk (inv f), ?_, ?_⟩
    · rw [← nerve.edgeMk_id]
      exact (nerve.nonempty_compStruct_iff _ _ _).2 (IsIso.hom_inv_id f)
    · rw [← nerve.edgeMk_id]
      exact (nerve.nonempty_compStruct_iff _ _ _).2 (IsIso.inv_hom_id f)

end InfinityCat

namespace FactorizationHomology

variable {X : Type u} [TopologicalSpace X] {L : Type u} [AddCommMonoid L] [PartialOrder L]

/-- The sum of the values at pairwise disjoint opens contained in `V` is at most the value at
`V`. -/
def IsSuperadditive (v : Opens X → L) : Prop :=
  ∀ (k : ℕ) (U : Fin k → Opens X) (V : Opens X),
    (Pairwise fun a a' => Disjoint (U a : Set X) (U a')) → (∀ a, U a ≤ V) →
      ∑ a, v (U a) ≤ v V

namespace IsSuperadditive

variable {v : Opens X → L} (hv : IsSuperadditive v)

include hv

/-- The value at every open is nonnegative. -/
theorem nonneg (V : Opens X) : 0 ≤ v V :=
  (le_of_eq (Finset.sum_empty (f := fun a : Fin 0 => v ⊥)).symm).trans
    (hv 0 (fun a => a.elim0) V (fun a => a.elim0) fun a => a.elim0)

/-- A superadditive function is monotone. -/
theorem mono {U V : Opens X} (h : U ≤ V) : v U ≤ v V :=
  (le_of_eq (Fintype.sum_unique (fun _ : Fin 1 => v U)).symm).trans
    (hv 1 (fun _ => U) V (fun _ _ hne => absurd (Subsingleton.elim _ _) hne) fun _ => h)

variable [IsOrderedAddMonoid L]

/-- The sums over the fibres of a morphism of families of opens are at most the values at its
target. -/
theorem push_le {U V : OpenFam X} (f : U ⟶ V) (b : Fin V.card) :
    SumFam.push f.1 (fun a => v (U.mem a)) b ≤ v (V.mem b) := by
  classical
  refine le_trans ?_ (hv U.card (fun a => if f.1 a = some b then U.mem a else ⊥) (V.mem b) ?_ ?_)
  · refine Finset.sum_le_sum fun a _ => ?_
    split_ifs
    · exact le_rfl
    · exact hv.nonneg ⊥
  · intro a a' hne
    split_ifs with h h'
    · exact f.2.2 a a' b h h' hne
    all_goals simp
  · intro a
    split_ifs with h
    · exact f.2.1 a b h
    · exact bot_le

/-- The functor to families of elements of `L` that applies `v` to every member. -/
def sumFunctor : OpenFam X ⥤ SumFam L where
  obj U := ⟨U.card, fun a => v (U.mem a)⟩
  map f := ⟨f.1, hv.push_le f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end IsSuperadditive

variable [IsOrderedAddMonoid L] {v : Opens X → L} (hv : IsSuperadditive v)

/-- The map from the ∞-operad of opens to families of elements of `L` given by `v`. -/
def sumAlgebra : nerve (OpenFam X) ⟶ nerve (SumFam L) :=
  nerveMap hv.sumFunctor

include hv

/-- The map given by `v` is a map of ∞-operads: an inert coCartesian morphism of families of
opens keeps the members at the points it retains. -/
theorem isOperadMap_sumAlgebra :
    IsOperadMap (OpenFam.proj X) (SumFam.proj L) (sumAlgebra hv) := by
  refine ⟨rfl, fun e he => ?_⟩
  obtain ⟨U, V, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨hinert, hco⟩ := he
  have hi : FinPtd.IsInert ((OpenFam.index X).map f) := hinert
  refine ⟨?_, ?_⟩
  · exact hi
  · unfold sumAlgebra
    rw [nerveMap_app_mk₁]
    refine (SumFam.isCoCartesianEdge_iff _).2 fun b => ?_
    have hu : ∀ b : Fin V.card, ∃! a, f.1 a = some b := hi
    let Z : OpenFam X := ⟨V.card, fun b => U.mem (hu b).exists.choose⟩
    have hg : OpenFam.IsHom U Z f.1 := by
      refine ⟨fun a b h => le_of_eq ?_, fun a a' b h h' hne => absurd ((hu b).unique h h') hne⟩
      exact congrArg U.mem ((hu b).unique h (hu b).exists.choose_spec)
    obtain ⟨h, ⟨hh, -⟩, -⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff (OpenFam.index X) f).1 hco
      (z := Z) ⟨f.1, hg⟩ (𝟙 _) (Category.comp_id _)
    have hVb : V.mem b ≤ U.mem (hu b).exists.choose := h.2.1 b b (congrFun hh b)
    refine (hv.mono hVb).trans (le_of_eq ?_)
    refine Eq.symm ((Finset.sum_eq_single (hu b).exists.choose ?_ ?_).trans
      (if_pos (hu b).exists.choose_spec))
    · intro a _ ha
      exact if_neg fun h' => ha ((hu b).unique h' (hu b).exists.choose_spec)
    · exact fun h' => absurd (Finset.mem_univ _) h'

/-- Disjoint opens go to a coCartesian edge exactly when the value at their union is at most
the sum of their values. -/
theorem isCoCartesianEdge_sumAlgebra_iff (U : OpenFam X)
    (hU : Pairwise fun a a' => Disjoint (U.mem a : Set X) (U.mem a')) :
    IsCoCartesianEdge (SumFam.proj L)
        ((sumAlgebra hv).app _ (ComposableArrows.mk₁ (U.toUnion hU))) ↔
      v (⨆ a, U.mem a) ≤ ∑ a, v (U.mem a) := by
  unfold sumAlgebra
  rw [nerveMap_app_mk₁, SumFam.isCoCartesianEdge_iff]
  refine ⟨fun h => (h (0 : Fin 1)).trans (le_of_eq ?_), fun h b => h.trans (le_of_eq ?_)⟩
  · exact Finset.sum_congr rfl fun a _ => if_pos rfl
  · obtain rfl : b = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (Finset.sum_congr rfl fun a _ => if_pos rfl).symm

/-- An inclusion of opens goes to an invertible edge exactly when it keeps the value. -/
theorem isInvertibleEdge_sumAlgebra_iff {U W : Opens X} (h : U ≤ W) :
    IsInvertibleEdge (Edge.mk'
        ((sumAlgebra hv).app _ (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE h))))) ↔
      v W ≤ v U := by
  unfold sumAlgebra
  rw [nerveMap_app_mk₁, isInvertibleEdge_nerve_mk_iff]
  constructor
  · intro hi
    have h1 : (inv (hv.sumFunctor.map (OpenFam.single.map (homOfLE h)))).1 = some := by
      have h2 := congrArg Subtype.val
        (IsIso.hom_inv_id (hv.sumFunctor.map (OpenFam.single.map (homOfLE h))))
      exact h2
    have h3 := (inv (hv.sumFunctor.map (OpenFam.single.map (homOfLE h)))).2 (0 : Fin 1)
    rw [h1] at h3
    exact (le_of_eq (congrFun (SumFam.push_some fun _ : Fin 1 => v W) 0).symm).trans h3
  · intro h'
    exact ⟨⟨some, fun b => (le_of_eq (congrFun (SumFam.push_some _) b)).trans h'⟩,
      Subtype.ext rfl, Subtype.ext rfl⟩

omit hv in
/-- The one-member families of the values of `v` on the opens of a sieve, with the one-member
family of the value at an open `U` that contains them, as a cocone. -/
def sieveCocone (hv : IsSuperadditive v) {S : Set (Opens X)} {U : Opens X}
    (hS : ∀ W ∈ S, W ≤ U) : Cocone ({
      obj := fun W => ⟨fun _ => v W.open'⟩
      map := fun f => ⟨fun _ => hv.mono f.down⟩ } : OpenFam.Sieve S ⥤ JoinFam.Fibre L 1) where
  pt := ⟨fun _ => v U⟩
  ι :=
    { app := fun W => ⟨fun _ =>
        hv.mono (W.exists_le.elim fun W' h => h.2.trans (hS W' h.1))⟩
      naturality := fun _ _ _ => Subsingleton.elim _ _ }

/-- The cocone that the map given by `v` makes on the opens of a sieve is that of the values of
`v`, in the underlying ∞-category. -/
theorem nerveHomotopy_toTop_comp {S : Set (Opens X)} {U : Opens X} (hS : ∀ W ∈ S, W ≤ U) :
    nerveHomotopy (OpenFam.toTop hS) ≫ sumAlgebra hv =
      (nerveCocone (sieveCocone hv hS) ≫ (SumFam.fibreIso 1).hom) ≫
        (underlying (SumFam.proj L)).ι := by
  have h : transformationFunctor (OpenFam.toTop hS) ⋙ hv.sumFunctor =
      transformationFunctor (sieveCocone hv hS).ι ⋙ SumFam.fibreIncl 1 := by
    refine CategoryTheory.Functor.hext ?_ ?_
    · rintro ⟨i, W⟩
      fin_cases i <;> rfl
    · rintro ⟨i, W⟩ ⟨j, W'⟩ ⟨f, g⟩
      fin_cases i <;> fin_cases j
      · exact heq_of_eq (Subtype.ext rfl)
      · exact heq_of_eq (Subtype.ext rfl)
      · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
      · exact heq_of_eq (Subtype.ext rfl)
  exact (congrArg (fun G => prismMap (OpenFam.Sieve S) 1 ≫ nerveMap G) h)

/-- The cocone that the map given by `v` makes on a sieve of `U` is a colimit cocone exactly
when the value at `U` is the least upper bound of the values on the sieve. -/
theorem exists_colimitCocone_sumAlgebra_iff {S : Set (Opens X)} {U : Opens X}
    (hS : ∀ W ∈ S, W ≤ U) :
    (∃ (h : nerve (OpenFam.Sieve S) ⊗ Δ[1] ⟶ (underlying (SumFam.proj L) : SSet.{u}))
      (c : (underlying (SumFam.proj L) : SSet.{u}) _⦋0⦌),
      h ≫ (underlying (SumFam.proj L)).ι = nerveHomotopy (OpenFam.toTop hS) ≫ sumAlgebra hv ∧
        c.1 = (sumAlgebra hv).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (OpenFam.single.obj U)) ∧ IsColimitCocone h c) ↔
      ∀ y, (∀ W : OpenFam.Sieve S, v W.open' ≤ y) → v U ≤ y := by
  have key := nerveHomotopy_toTop_comp hv hS
  have hpt : ((SumFam.fibreIso (L := L) 1).hom.app (op ⦋0⦌)
        (nerveEquiv.symm (sieveCocone hv hS).pt)).1 =
      (sumAlgebra hv).app (op ⦋0⦌) (ComposableArrows.mk₀ (OpenFam.single.obj U)) :=
    ComposableArrows.ext₀ rfl
  have hlub : Nonempty (IsColimit (sieveCocone hv hS)) ↔
      ∀ y, (∀ W : OpenFam.Sieve S, v W.open' ≤ y) → v U ≤ y := by
    refine ⟨fun ⟨hc⟩ y hy => ?_, fun hy => ⟨?_⟩⟩
    · exact (hc.desc ⟨⟨fun _ => y⟩,
        { app := fun W => ⟨fun _ => hy W⟩
          naturality := fun _ _ _ => Subsingleton.elim _ _ }⟩).down 0
    · exact {
        desc := fun s => ⟨fun a => hy _ fun W => (s.ι.app W).down a⟩
        fac := fun _ _ => Subsingleton.elim _ _
        uniq := fun _ _ _ => Subsingleton.elim _ _ }
  constructor
  · rintro ⟨h, c, hh, hc, hcol⟩
    obtain rfl : h = nerveCocone (sieveCocone hv hS) ≫ (SumFam.fibreIso 1).hom :=
      (cancel_mono (underlying (SumFam.proj L)).ι).1 (hh.trans key)
    obtain rfl : c = (SumFam.fibreIso (L := L) 1).hom.app (op ⦋0⦌)
        (nerveEquiv.symm (sieveCocone hv hS).pt) := Subtype.ext (hc.trans hpt.symm)
    exact hlub.1 ((isColimitCocone_nerveCocone_iff _).1
      ((isColimitCocone_comp_iso_iff _ _ _).1 hcol))
  · intro hy
    exact ⟨_, _, key.symm, hpt,
      ((isColimitCocone_nerveCocone_iff _).2 (hlub.2 hy)).comp_iso (SumFam.fibreIso 1)⟩

end FactorizationHomology
