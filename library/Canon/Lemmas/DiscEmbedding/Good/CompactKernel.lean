import Canon.Lemmas.DiscEmbedding.Grope.CompactRelations

/-!
# Membership in a normal closure lives on a compact set

If a loop is a product of conjugates of meridians in an open set, then it is one in every set
containing a certain compact piece of the open set, conjugating loops included.  So a dual disc
made thinly along a torus and a disc which this piece misses has such loops in the kernel of the
removal of its meridian.

## Main results

* `DiscEmbedding.exists_isCompact_lift`: a loop lives on a compact set.
* `DiscEmbedding.exists_isCompact_mem_normalClosure`: so does membership in a normal closure.
-/

open Set
open FundamentalGroup (fromPath)

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M]

/-- A loop of `S` is a loop of the smaller set with the compact range of the loop added. -/
theorem exists_isCompact_lift {T S : Set M} (h : T ⊆ S) (y : T)
    (z : FundamentalGroup S (inclusion h y)) :
    ∃ K, IsCompact K ∧ K ⊆ S ∧ ∀ (R : Set M) (hR : T ⊆ R) (hRS : R ⊆ S), K ⊆ R →
      ∃ b : FundamentalGroup R (inclusion hR y), inclusionHom hRS (inclusion hR y) b = z := by
  induction z using Quotient.inductionOn with | h p => ?_
  refine ⟨range fun t => ((p t : S) : M), isCompact_range (by fun_prop),
    range_subset_iff.2 fun t => (p t).2, fun R hR hRS hK => ?_⟩
  refine ⟨fromPath (Path.Homotopic.Quotient.mk
    { toFun := fun t => ⟨((p t : S) : M), hK ⟨t, rfl⟩⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }), ?_⟩
  exact congrArg fromPath (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl))

/-- A membership in the normal closure of loops of `T` in `S` holds in every set which contains
`T` and a certain compact subset of `S`. -/
theorem exists_isCompact_mem_normalClosure {T S : Set M} (h : T ⊆ S) (y : T)
    {F : Set (FundamentalGroup T y)} {a : FundamentalGroup T y}
    (ha : inclusionHom h y a ∈ Subgroup.normalClosure (inclusionHom h y '' F)) :
    ∃ K, IsCompact K ∧ K ⊆ S ∧ ∀ (R : Set M) (hR : T ⊆ R), K ⊆ R →
      inclusionHom hR y a ∈ Subgroup.normalClosure (inclusionHom hR y '' F) := by
  -- an element of the closure is one already on a compact piece
  have key : ∀ z ∈ Subgroup.normalClosure (inclusionHom h y '' F),
      ∃ K, IsCompact K ∧ K ⊆ S ∧ ∀ (R : Set M) (hR : T ⊆ R) (hRS : R ⊆ S), K ⊆ R →
        ∃ b ∈ Subgroup.normalClosure (inclusionHom hR y '' F),
          inclusionHom hRS (inclusion hR y) b = z := by
    intro z hz
    induction hz using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨c, ⟨f, hf, rfl⟩, hconj⟩ := Group.mem_conjugatesOfSet_iff.1 hx
      obtain ⟨g, rfl⟩ := isConj_iff.1 hconj
      obtain ⟨K, hK, hKS, hKR⟩ := exists_isCompact_lift h y g
      refine ⟨K, hK, hKS, fun R hR hRS hKR' => ?_⟩
      obtain ⟨b, hb⟩ := hKR R hR hRS hKR'
      refine ⟨b * inclusionHom hR y f * b⁻¹, Subgroup.normalClosure_normal.conj_mem _
        (Subgroup.subset_normalClosure (mem_image_of_mem _ hf)) b, ?_⟩
      rw [map_mul, map_mul, map_inv, hb, inclusionHom_comp]
    | one => exact ⟨∅, isCompact_empty, empty_subset _, fun R hR hRS _ => ⟨1, one_mem _, map_one _⟩⟩
    | mul x x' _ _ ihx ihx' =>
      obtain ⟨K, hK, hKS, hKR⟩ := ihx
      obtain ⟨K', hK', hKS', hKR'⟩ := ihx'
      refine ⟨K ∪ K', hK.union hK', union_subset hKS hKS', fun R hR hRS hsub => ?_⟩
      obtain ⟨b, hb, hbx⟩ := hKR R hR hRS (subset_union_left.trans hsub)
      obtain ⟨b', hb', hbx'⟩ := hKR' R hR hRS (subset_union_right.trans hsub)
      exact ⟨b * b', mul_mem hb hb', by rw [map_mul, hbx, hbx']⟩
    | inv x _ ih =>
      obtain ⟨K, hK, hKS, hKR⟩ := ih
      refine ⟨K, hK, hKS, fun R hR hRS hsub => ?_⟩
      obtain ⟨b, hb, hbx⟩ := hKR R hR hRS hsub
      exact ⟨b⁻¹, inv_mem hb, by rw [map_inv, hbx]⟩
  obtain ⟨K, hK, hKS, hKR⟩ := key _ ha
  obtain ⟨b, hb, hba⟩ := hKR (T ∪ K) subset_union_left (union_subset h hKS) subset_union_right
  set R₀ := T ∪ K
  obtain ⟨K', hK', hKS', hKR'⟩ := exists_isCompact_inclusionHom_eq (union_subset h hKS)
    (inclusion (subset_union_left : T ⊆ R₀) y)
    (a := inclusionHom (subset_union_left : T ⊆ R₀) y a) (b := b)
    (by rw [inclusionHom_comp, hba])
  refine ⟨K ∪ K', hK.union hK', union_subset hKS hKS', fun R hR hsub => ?_⟩
  have hR₀ : R₀ ⊆ R := union_subset hR (subset_union_left.trans hsub)
  have he := hKR' R hR₀ (subset_union_right.trans hsub)
  rw [inclusionHom_comp] at he
  rw [he]
  refine Subgroup.normalClosure_le_normal ?_ (N := (Subgroup.normalClosure
    (inclusionHom hR y '' F)).comap (inclusionHom hR₀ _)) hb
  rintro _ ⟨f, hf, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap, inclusionHom_comp]
  exact Subgroup.subset_normalClosure (mem_image_of_mem _ hf)

end DiscEmbedding
