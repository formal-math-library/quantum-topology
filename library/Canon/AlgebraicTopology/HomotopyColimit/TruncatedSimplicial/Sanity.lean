import Canon.AlgebraicTopology.HomotopyColimit.TruncatedSimplicial
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open scoped SimplexCategory.Truncated

namespace SimplexCategory

/-- In the cube `Subₙ` there is a map `S ⟶ T` exactly when `S ⊆ T`. -/
theorem SubsetCube.nonempty_hom_iff {n : ℕ} (S T : SubsetCube n) :
    Nonempty (S ⟶ T) ↔ S ⊆ T :=
  ⟨fun ⟨f⟩ ↦ leOfHom f, fun h ↦ ⟨homOfLE h⟩⟩

/-- The cube `Subₙ` has `2 ^ (n + 1)` objects: the empty subset is included. -/
theorem SubsetCube.fintypeCard (n : ℕ) : Fintype.card (SubsetCube n) = 2 ^ (n + 1) := by
  simp only [Fintype.card_finset, Fintype.card_fin]

namespace NonemptySubsets

/-- The whole set `[n]` is a terminal object of `iSubₙ` (the top of the cube is kept). -/
theorem nonempty_isTerminal_univ (n : ℕ) :
    Nonempty (IsTerminal (⟨Finset.univ, Finset.univ_nonempty⟩ : NonemptySubsets n)) :=
  ⟨IsTerminal.ofUniqueHom (fun S ↦ homOfLE (Finset.subset_univ S.1))
    fun _ _ ↦ Subsingleton.elim _ _⟩

/-- `iSub₂` has seven objects: the eight subsets of `[2]` minus the empty one. -/
theorem card_two : Fintype.card (NonemptySubsets 2) = 7 := by decide

/-- `Γ` sends a subset with `k + 1` elements to `⦋k⦌`. -/
theorem toTruncated_obj_len {n : ℕ} (S : NonemptySubsets n) :
    ((toTruncated n).obj S).obj.len + 1 = Finset.card S.1 :=
  (Nat.sub_add_cancel S.2.card_pos : S.dim + 1 = S.1.card)

/-- `Γ` sends every inclusion to an injective monotone map (a composite of face maps). -/
theorem toTruncated_map_injective {n : ℕ} {S T : NonemptySubsets n} (f : S ⟶ T) :
    Function.Injective ((toTruncated n).map f).hom.toOrderHom := by
  intro i j hij
  have h : T.orderIso.symm ⟨S.orderIso i, (leOfHom f : S.1 ⊆ T.1) (S.orderIso i).2⟩ =
      T.orderIso.symm ⟨S.orderIso j, (leOfHom f : S.1 ⊆ T.1) (S.orderIso j).2⟩ := hij
  exact S.orderIso.injective (by
    simpa only [EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq, SetLike.coe_eq_coe] using h)

/-- `Iₙ,ₖ` is a poset: between two objects there is at most one map. -/
theorem OverSimplex.subsingleton_hom {n k : ℕ} {hk : k ≤ n} (X Y : OverSimplex n k hk) :
    Subsingleton (X ⟶ Y) :=
  ⟨fun f g ↦ CostructuredArrow.hom_ext f g (Subsingleton.elim _ _)⟩

/-- `Iₙ,ₖ` has an object `([n], φ)` whose subset is all of `[n]` (here `φ` constant at `0`). -/
theorem OverSimplex.exists_left_eq_univ (n k : ℕ) (hk : k ≤ n) :
    ∃ X : OverSimplex n k hk, X.left.1 = Finset.univ :=
  ⟨CostructuredArrow.mk (Y := (⟨Finset.univ, Finset.univ_nonempty⟩ : NonemptySubsets n))
    (Truncated.Hom.tr (SimplexCategory.const _ ⦋k⦌ 0)
      (Nat.sub_le_iff_le_add.2 (by simpa only [Fintype.card_fin] using
        (Finset.univ : SubsetCube n).card_le_univ)) hk), rfl⟩

/-- Dugger's example: `Γ` sends `{1, 3} ⊆ {1, 2, 3} ⊆ [3]` to the map `⦋1⦌ ⟶ ⦋2⦌` with `1 ↦ 2`
(`3` sits at position `1` of `{1 < 3}` and at position `2` of `{1 < 2 < 3}`). -/
theorem toTruncated_map_example :
    ((toTruncated 3).map (homOfLE (show (⟨{1, 3}, by decide⟩ : NonemptySubsets 3) ≤
      ⟨{1, 2, 3}, by decide⟩ by decide))).hom.toOrderHom ⟨1, by decide⟩ =
      (⟨2, by decide⟩ : Fin (dim (⟨{1, 2, 3}, by decide⟩ : NonemptySubsets 3) + 1)) := by
  set S : NonemptySubsets 3 := ⟨{1, 3}, by decide⟩
  set T : NonemptySubsets 3 := ⟨{1, 2, 3}, by decide⟩
  change T.orderIso.symm ⟨S.orderIso ⟨1, _⟩, _⟩ = _
  rw [OrderIso.symm_apply_eq]
  apply Subtype.ext
  have h₁ : (⟨1, by decide⟩ : Fin (S.dim + 1)) =
      ⟨S.dim + 1 - 1, Nat.sub_lt (Nat.succ_pos _) (Nat.succ_pos 0)⟩ := Fin.ext (by decide)
  have h₂ : (⟨2, by decide⟩ : Fin (T.dim + 1)) =
      ⟨T.dim + 1 - 1, Nat.sub_lt (Nat.succ_pos _) (Nat.succ_pos 0)⟩ := Fin.ext (by decide)
  simp only [h₁, h₂, orderIso, Finset.coe_orderIsoOfFin_apply]
  rw [Finset.orderEmbOfFin_last (k := S.dim + 1)
      ((Nat.sub_add_cancel S.2.card_pos).symm.trans rfl) (Nat.succ_pos _),
    Finset.orderEmbOfFin_last (k := T.dim + 1)
      ((Nat.sub_add_cancel T.2.card_pos).symm.trans rfl) (Nat.succ_pos _)]
  decide

end NonemptySubsets

end SimplexCategory

namespace SSet.stdSimplex

/-- Every vertex `(j, a)` of `Δ[n] ⊗ Δ[k]` lies in `Lₙ,ₖ`: it is on the graph of the monotone map
which is `0` below `j` and `a` from `j` on. -/
theorem mem_graphUnion_zero {n k : ℕ} (x : (Δ[n] ⊗ Δ[k] : SSet.{u}).obj (op ⦋0⦌)) :
    x ∈ (graphUnion.{u} n k).obj (op ⦋0⦌) := by
  obtain ⟨v, w⟩ := x
  let α : ⦋n⦌ ⟶ ⦋k⦌ := SimplexCategory.mkHom
    ⟨fun i ↦ if i < v 0 then 0 else w 0, fun i j hij ↦ by
      dsimp only
      split_ifs with h₁ h₂ h₂
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (lt_of_le_of_lt hij h₂) h₁
      · exact le_rfl⟩
  rw [graphUnion, Subfunctor.iSup_obj]
  refine Set.mem_iUnion.2 ⟨α, v, Prod.ext rfl (stdSimplex.ext _ _ fun i ↦ ?_)⟩
  obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.2)
  change (if v 0 < v 0 then 0 else w 0) = w 0
  simp only [Nat.reduceAdd, Fin.isValue, lt_self_iff_false, ↓reduceIte]

/-- The edge from `(0, 0)` to `(0, 1)` of `Δ[1] ⊗ Δ[1]` is not in `L₁,₁`: its two vertices sit over
the same position `0` with different values, so it lies on no graph. -/
theorem not_mem_graphUnion_one_one :
    ((objMk (OrderHom.const _ 0), objMk OrderHom.id) : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj (op ⦋1⦌)) ∉
      (graphUnion.{u} 1 1).obj (op ⦋1⦌) := by
  rw [graphUnion, Subfunctor.iSup_obj]
  intro h
  obtain ⟨α, y, hy⟩ := Set.mem_iUnion.1 h
  have key : ∀ i : Fin 2, α.toOrderHom 0 = i := by
    intro i
    have h₁ : y i = 0 :=
      congrArg (fun z : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj (op ⦋1⦌) ↦ (z.1 : Δ[1] _⦋1⦌) i) hy
    have h₂ : α.toOrderHom (y i) = i :=
      congrArg (fun z : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj (op ⦋1⦌) ↦ (z.2 : Δ[1] _⦋1⦌) i) hy
    rwa [h₁] at h₂
  exact absurd ((key 0).symm.trans (key 1)) (by decide)

end SSet.stdSimplex
