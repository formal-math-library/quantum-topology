import Canon.Lemmas.AlgebraicTopology.MappingConeWeakHausdorff

/-!
# The k-topology induced by a family of maps

The compactly generated topology on a set `P` that maps `e j : P → Z j` induce. A map from a compact
Hausdorff space to `P` is continuous when its composites with all `e j` are. When the maps are
jointly injective and the spaces `Z j` weak Hausdorff, so is `P`.

## Main results

* `ComplementaryLemmas.kInduced`: the topology.
* `ComplementaryLemmas.continuous_kInduced_iff`: continuity of a map from a compact Hausdorff space.
* `ComplementaryLemmas.isClosed_range_kInduced`: the images of compact Hausdorff spaces are closed.
-/

open Topology TopologicalSpace

universe u v w

namespace ComplementaryLemmas

variable {P : Type u} {J : Type v} {Z : J → Type w} [∀ j, TopologicalSpace (Z j)] (e : ∀ j, P → Z j)

/-- The k-topology that a family of maps induces: the finest one such that a map from a compact
Hausdorff space is continuous when its composites with all maps of the family are. -/
@[instance_reducible]
def kInduced : TopologicalSpace P :=
  ⨆ (K : CompHaus.{u}) (f : {f : K → P // ∀ j, Continuous (e j ∘ f)}), coinduced f.1 inferInstance

/-- The maps of the family are continuous. -/
theorem continuous_kInduced (j : J) : Continuous[kInduced e, _] (e j) :=
  continuous_iSup_dom.2 fun _ => continuous_iSup_dom.2 fun f => continuous_coinduced_dom.2 (f.2 j)

/-- **A map from a compact Hausdorff space** is continuous when its composites with all maps of the
family are. -/
theorem continuous_kInduced_iff {K : CompHaus.{u}} {f : K → P} :
    Continuous[_, kInduced e] f ↔ ∀ j, Continuous (e j ∘ f) :=
  ⟨fun h j => letI := kInduced e; (continuous_kInduced e j).comp h,
    fun h => continuous_iff_coinduced_le.2
    (le_iSup₂_of_le (f := fun (K : CompHaus.{u}) (f : {f : K → P // ∀ j, Continuous (e j ∘ f)}) =>
      coinduced f.1 inferInstance) K ⟨f, h⟩ le_rfl)⟩

/-- The induced k-topology is compactly generated. -/
theorem compactlyGeneratedSpace_kInduced :
    @CompactlyGeneratedSpace P (kInduced e) :=
  @uCompactlyGeneratedSpace_of_continuous_maps P (kInduced e) fun _ hg =>
    continuous_iSup_dom.2 fun K => continuous_iSup_dom.2 fun f => continuous_coinduced_dom.2
      (hg K (@ContinuousMap.mk _ _ _ (kInduced e) f.1 ((continuous_kInduced_iff e).2 f.2)))

/-- **The images of compact Hausdorff spaces are closed** in the k-topology induced by a jointly
injective family of maps to weak Hausdorff spaces. -/
theorem isClosed_range_kInduced {Z : J → Type u} [∀ j, TopologicalSpace (Z j)]
    [∀ j, WeakHausdorffSpace.{u} (Z j)] {e : ∀ j, P → Z j}
    (he : ∀ x y, (∀ j, e j x = e j y) → x = y) {K : CompHaus.{u}} {f : K → P}
    (hf : Continuous[_, kInduced e] f) : IsClosed[kInduced e] (Set.range f) := by
  let := kInduced e
  have := compactlyGeneratedSpace_kInduced e
  refine UCompactlyGeneratedSpace.isClosed fun L g => ?_
  have hc : IsClosed {p : L × K | ∀ j, e j (g p.1) = e j (f p.2)} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => WeakHausdorffSpace.isClosed_eq'
      ⟨_, ((continuous_kInduced e j).comp g.continuous).comp continuous_fst⟩
      ⟨_, ((continuous_kInduced e j).comp hf).comp continuous_snd⟩
  convert isClosedMap_fst_of_compactSpace _ hc using 1
  ext l
  exact ⟨fun ⟨k, hk⟩ => ⟨(l, k), fun j => congrArg (e j) hk.symm, rfl⟩,
    fun ⟨⟨_, k⟩, h, hl⟩ => ⟨k, hl ▸ (he _ _ h).symm⟩⟩

end ComplementaryLemmas
