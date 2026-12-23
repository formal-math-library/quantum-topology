import Canon.AlgebraicTopology.SimplicialSpace.GeometricRealization.Sanity
import Mathlib.CategoryTheory.Functor.OfSequence

universe u

section

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

namespace CategoryTheory.SimplicialObject.FurtherChecks

/-- The composite `X_k × Δ^k ⟶ Sk_i|X| ⟶ Sk_j|X|` of a coend leg with the map of the
skeletal sequence (`i ≤ j`) is the coend leg into `Sk_j|X|`. -/
theorem coendι_comp_ofSequence_map (X : SimplicialObject TopCat.{u}) (k : SimplexCategory)
    {i j : ℕ} (hk : k.len ≤ i) (hij : i ≤ j) :
    coend.ι ((SimplexCategory.realizationBifunctor (SimplexCategory.Truncated.inclusion i)).obj
        ((truncation i).obj X)) (⟨k, hk⟩ : SimplexCategory.Truncated i) ≫
      (Functor.ofSequence fun n ↦ realizationSkeletonMap n X).map (homOfLE hij) =
    coend.ι ((SimplexCategory.realizationBifunctor (SimplexCategory.Truncated.inclusion j)).obj
        ((truncation j).obj X)) (⟨k, hk.trans hij⟩ : SimplexCategory.Truncated j) := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [show homOfLE (le_refl i) = 𝟙 i from rfl, Functor.map_id]
    exact Category.comp_id _
  | succ j hij ih =>
    rw [show homOfLE (hij.trans (Nat.le_succ j)) =
        homOfLE hij ≫ homOfLE (Nat.le_add_right j 1) from rfl, Functor.map_comp,
      Functor.ofSequence_map_homOfLE_succ]
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f ↦ f ≫ realizationSkeletonMap j X) ih).trans ?_)
    exact coend.ι_desc _ _ _

/-- The coend leg `X_k × Δ^k ⟶ |X|` is the coend leg into `Sk_n|X|` followed by
`realizationSkeletonι`. -/
theorem coendι_comp_realizationSkeletonι (X : SimplicialObject TopCat.{u}) (n : ℕ)
    (k : SimplexCategory.Truncated n) :
    coend.ι ((SimplexCategory.realizationBifunctor (SimplexCategory.Truncated.inclusion n)).obj
        ((truncation n).obj X)) k ≫ realizationSkeletonι n X =
    coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj X) k.obj := by
  simp only [realizationSkeletonι]
  erw [coend.ι_desc]
  rfl

/-- The geometric realization `|X|` of every simplicial space is the colimit of its skeletal
filtration: the sequence `Sk_0|X| ⟶ Sk_1|X| ⟶ ⋯` of the maps `realizationSkeletonMap n X`, with
legs `realizationSkeletonι n X : Sk_n|X| ⟶ |X|`. Ours: no hypothesis on `X` (Reedy cofibrancy,
levelwise Hausdorff) is needed for this clause; the closed-embedding clauses are not claimed here.
See more: Dugger, A primer on homotopy colimits, sketch of proof of Theorem 3.5, unnumbered.
Original citation: Riehl, Categorical Homotopy Theory, p. 189.
See more: Riehl, Verity, The theory and practice of Reedy categories, arXiv:1304.6871, §1; Bauer,
Characteristic classes in topology, geometry, and algebra, 3.2.2; Goerss, Schemmerhorn, Model
Categories and Simplicial Methods, arXiv:math/0609537, Definition 5.7.
Catalogue: ht-con-skeletal-filtration. -/
theorem isColimit_realizationSkeletonι (X : SimplicialObject TopCat.{u}) :
    Nonempty (IsColimit (Cocone.mk (geometricRealization.obj X)
      (NatTrans.ofSequence (F := Functor.ofSequence fun n ↦ realizationSkeletonMap n X)
        (G := (Functor.const ℕ).obj (geometricRealization.obj X))
        (fun n ↦ realizationSkeletonι n X)
        (fun n ↦ by
          rw [Functor.ofSequence_map_homOfLE_succ]
          exact (Sanity.realizationSkeletonMap_comp_ι n X).trans (Category.comp_id _).symm))))
      := by
  let F := (SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj X
  let Fn := fun n : ℕ ↦
    (SimplexCategory.realizationBifunctor (SimplexCategory.Truncated.inclusion n)).obj
      ((truncation n).obj X)
  let D := Functor.ofSequence fun n ↦ realizationSkeletonMap n X
  let leg : ∀ m : SimplexCategory, (F.obj (op m)).obj m ⟶ D.obj m.len :=
    fun m ↦ coend.ι (Fn m.len) (⟨m, le_refl _⟩ : SimplexCategory.Truncated m.len)
  have hleg : ∀ (s : Cocone D) (m : SimplexCategory) (N : ℕ) (h : m.len ≤ N),
      leg m ≫ s.ι.app m.len =
        coend.ι (Fn N) (⟨m, h⟩ : SimplexCategory.Truncated N) ≫ s.ι.app N := by
    intro s m N h
    rw [← s.w (homOfLE h), ← Category.assoc]
    exact congrArg (· ≫ s.ι.app N) (coendι_comp_ofSequence_map X m (le_refl _) h)
  refine ⟨{ desc := fun s ↦ coend.desc (fun m ↦ leg m ≫ s.ι.app m.len) ?_
            fac := ?_
            uniq := ?_ }⟩
  · intro a b g
    rw [hleg s a (max a.len b.len) (le_max_left _ _),
      hleg s b (max a.len b.len) (le_max_right _ _)]
    have := coend.condition (Fn (max a.len b.len))
      (SimplexCategory.Truncated.Hom.tr g (le_max_left a.len b.len) (le_max_right a.len b.len))
    exact (Category.assoc _ _ _).symm.trans
      ((this =≫ s.ι.app (max a.len b.len)).trans (Category.assoc _ _ _))
  · intro s n
    refine coend.hom_ext fun k ↦ ?_
    change coend.ι (Fn n) k ≫ realizationSkeletonι n X ≫ _ = _
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f ↦ f ≫ _) (coendι_comp_realizationSkeletonι X n k)).trans ?_)
    exact (coend.ι_desc _ _ _).trans (hleg s k.obj n k.property)
  · intro s h hh
    refine coend.hom_ext fun m ↦ ?_
    erw [coend.ι_desc]
    rw [← hh m.len]
    change _ = leg m ≫ realizationSkeletonι m.len X ≫ h
    exact (congrArg (· ≫ h)
      (coendι_comp_realizationSkeletonι X m.len ⟨m, le_refl _⟩).symm).trans
        (Category.assoc _ _ _)

end CategoryTheory.SimplicialObject.FurtherChecks

end
