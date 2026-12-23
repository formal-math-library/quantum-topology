/-
Second-countable open pieces of manifolds that are injective on fundamental groups.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.FundamentalGroup.FreeLoopLocal
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Saturated open pieces of a manifold

A manifold that is not second countable still has, around each compact set, an open piece that is
second countable and in which a closed curve is null-homotopic as soon as it is so in the whole
manifold.

## Main results

* `TopManifold.exists_saturated_opens`: the enlargement of a second-countable open set;
* `TopManifold.injective_fundamentalGroup_map_iff_nullhomotopic`: injectivity on fundamental
  groups through closed curves.
-/

open Set Topology TopologicalSpace
open scoped Manifold unitInterval

namespace TopManifold

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map is injective on fundamental groups at every base point exactly when a closed curve is
null-homotopic as soon as its image is. -/
theorem injective_fundamentalGroup_map_iff_nullhomotopic (g : C(X, Y)) :
    (∀ x, Function.Injective (FundamentalGroup.map g x)) ↔
      ∀ f : C(Circle, X), (g.comp f).Nullhomotopic → f.Nullhomotopic := by
  have hloop : ∀ f : C(Circle, X), (FundamentalGroup.circleLoop f).map g.continuous =
      FundamentalGroup.circleLoop (g.comp f) := fun f => by
    ext t
    rfl
  constructor
  · intro h f hf
    refine (FundamentalGroup.circleLoop_homotopic_refl_iff f).1 (Path.Homotopic.Quotient.eq.1 ?_)
    refine (Canon.fundamentalGroup_map_injective_iff g _).1 (h (f 1))
      (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop f)) (Path.Homotopic.Quotient.eq.2 ?_)
    show ((FundamentalGroup.circleLoop f).map g.continuous).Homotopic _
    rw [hloop]
    exact (FundamentalGroup.circleLoop_homotopic_refl_iff (g.comp f)).2 hf
  · intro h x
    refine (Canon.fundamentalGroup_map_injective_iff g x).2 fun q => ?_
    induction q using Path.Homotopic.Quotient.ind with | mk p => ?_
    intro hq
    obtain ⟨f, hf⟩ := FundamentalGroup.exists_circleMap p
    have hgf : (g.comp f).Nullhomotopic :=
      ⟨g x, FundamentalGroup.homotopic_of_path_homotopic (Path.Homotopic.Quotient.eq.1 hq)
        (fun t => congrArg g (hf t)) fun t => rfl⟩
    exact ((FundamentalGroup.representsLoop_fromPath p f hf).eq_one_iff_nullhomotopic).2 (h f hgf)

/-- A countable union of second-countable open sets is second countable. -/
theorem secondCountable_iUnion_opens {ι : Type*} [Countable ι] (U : ι → Opens X)
    (hU : ∀ i, SecondCountableTopology (U i)) :
    SecondCountableTopology (⨆ i, U i : Opens X) := by
  let V : ι → Set (⨆ i, U i : Opens X) := fun i => Subtype.val ⁻¹' (U i : Set X)
  have hV : ∀ i, SecondCountableTopology (V i) := fun i => by
    have := hU i
    let f : V i → U i := fun z => ⟨z.1.1, z.2⟩
    have hf : IsEmbedding f := IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
      ((IsEmbedding.subtypeVal (p := (· ∈ (⨆ j, U j : Opens X)))).comp
        (IsEmbedding.subtypeVal (p := (· ∈ V i))))
    exact hf.isInducing.secondCountableTopology
  exact secondCountableTopology_of_countable_cover
    (fun i => (U i).isOpen.preimage continuous_subtype_val)
    (eq_univ_of_forall fun z => mem_iUnion.2 (Opens.mem_iSup.1 z.2))

variable {H : Type*} [TopologicalSpace H] [SecondCountableTopology H] [ChartedSpace H X]

include H in
/-- A compact subset of a manifold lies in an open set that is second countable. -/
theorem exists_secondCountable_opens_superset {K : Set X} (hK : IsCompact K) :
    ∃ U : Opens X, K ⊆ U ∧ SecondCountableTopology U := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : X => (chartAt H x).source)
    (fun x => (chartAt H x).open_source)
    (fun x _ => mem_iUnion.2 ⟨x, mem_chart_source H x⟩)
  refine ⟨⨆ x : t, ⟨(chartAt H (x : X)).source, (chartAt H (x : X)).open_source⟩,
    fun z hz => ?_, secondCountable_iUnion_opens _ fun x => ?_⟩
  · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (ht hz)
    exact Opens.mem_iSup.2 ⟨⟨x, hx⟩, hzx⟩
  · exact (chartAt H (x : X)).secondCountableTopology_source

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One step of the saturation: a second-countable open piece of a manifold lies in another one in
which each of its closed curves that is null-homotopic in the manifold is null-homotopic. -/
theorem exists_saturation_step (J : ModelWithCorners ℝ E H) (V : Opens X)
    [SecondCountableTopology V] :
    ∃ (W : Opens X) (h : V ≤ W), SecondCountableTopology W ∧ ∀ f : C(Circle, V),
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)).comp f).Nullhomotopic →
        ((⟨Set.inclusion h, continuous_inclusion h⟩ : C(V, W)).comp f).Nullhomotopic := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners J V
  have hV := ChartedSpace.semilocallySimplyConnected_of_modelWithCorners J V
  let A := {f : C(Circle, V) //
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)).comp f).Nullhomotopic}
  choose N hN hmemN hhom using fun f : A => FundamentalGroup.exists_isOpen_forall_homotopic hV f.1
  obtain ⟨T, hT, hcover⟩ := isOpen_iUnion_countable N hN
  choose c F using fun f : A => f.2
  let G : A → Set X := fun f => range fun q : I × Circle => (F f).some q
  choose U hU hUc using fun f : A =>
    exists_secondCountable_opens_superset (H := H) (show IsCompact (G f) from
      isCompact_range (F f).some.continuous)
  have : Countable T := hT.to_subtype
  let P : Option T → Opens X := fun o => o.elim V fun f => U f
  have hP : ∀ o, SecondCountableTopology (P o) := by
    rintro (_ | f)
    exacts [inferInstanceAs (SecondCountableTopology V), hUc f.1]
  refine ⟨⨆ o, P o, le_iSup P none, secondCountable_iUnion_opens P hP, fun g hg => ?_⟩
  obtain ⟨f, hf, hgf⟩ : ∃ f ∈ T, g ∈ N f := by
    have : g ∈ ⋃ f, N f := mem_iUnion.2 ⟨⟨g, hg⟩, hmemN _⟩
    rw [← hcover] at this
    simpa using this
  let incl : C(V, ↥(⨆ o, P o)) := ⟨Set.inclusion (le_iSup P none),
    continuous_inclusion (le_iSup P none)⟩
  suffices h : (incl.comp f.1).Nullhomotopic by
    obtain ⟨y, hy⟩ := h
    exact ⟨y, ((ContinuousMap.Homotopic.refl incl).comp (hhom f g hgf)).trans hy⟩
  let K := (F f).some
  have hmem : ∀ q, K q ∈ (⨆ o, P o : Opens X) := fun q =>
    (le_iSup P (some ⟨f, hf⟩) : P (some ⟨f, hf⟩) ≤ _) (hU f (mem_range_self q))
  refine ⟨⟨c f, ?_⟩, ⟨{
    toFun := fun q => ⟨K q, hmem q⟩
    continuous_toFun := K.continuous.subtype_mk _
    map_zero_left := fun z => Subtype.ext (K.apply_zero z)
    map_one_left := fun z => Subtype.ext (K.apply_one z) }⟩⟩
  simpa [K.apply_one] using hmem (1, 1)

/-- Around a second-countable open subset of a manifold there is a second-countable open subset in
which a closed curve is null-homotopic as soon as it is so in the manifold. -/
theorem exists_saturated_opens (J : ModelWithCorners ℝ E H) (V₀ : Opens X)
    (hV₀ : SecondCountableTopology V₀) :
    ∃ V : Opens X, V₀ ≤ V ∧ SecondCountableTopology V ∧ ∀ f : C(Circle, V),
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)).comp f).Nullhomotopic →
        f.Nullhomotopic := by
  let D := {V : Opens X // SecondCountableTopology V}
  have step : ∀ V : D, ∃ (W : D) (h : V.1 ≤ W.1), ∀ f : C(Circle, V.1),
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(V.1, X)).comp f).Nullhomotopic →
        ((⟨Set.inclusion h, continuous_inclusion h⟩ : C(V.1, W.1)).comp f).Nullhomotopic := by
    intro V
    have := V.2
    obtain ⟨W, h, hW, hf⟩ := exists_saturation_step J V.1
    exact ⟨⟨W, hW⟩, h, hf⟩
  choose next hle hnull using step
  let seq : ℕ → D := fun n => next^[n] ⟨V₀, hV₀⟩
  have hsucc : ∀ n, seq (n + 1) = next (seq n) := fun n => Function.iterate_succ_apply' next n _
  have hmono : Monotone fun n => (seq n).1 := monotone_nat_of_le_succ fun n => by
    rw [hsucc]
    exact hle _
  refine ⟨⨆ n, (seq n).1, le_iSup (fun n => (seq n).1) 0,
    secondCountable_iUnion_opens _ fun n => (seq n).2, fun f hf => ?_⟩
  obtain ⟨n, hn⟩ := (isCompact_range (continuous_subtype_val.comp f.continuous)
    ).elim_directed_cover (fun n => ((seq n).1 : Set X)) (fun n => (seq n).1.isOpen)
    (range_subset_iff.2 fun z => mem_iUnion.2 (Opens.mem_iSup.1 (f z).2))
    (Monotone.directed_le fun a b hab => hmono hab)
  let f' : C(Circle, (seq n).1) :=
    ⟨fun z => ⟨f z, hn (mem_range_self z)⟩, (by fun_prop)⟩
  have hnext : (next (seq n)).1 ≤ ⨆ k, (seq k).1 := by
    rw [← hsucc]
    exact le_iSup (fun k => (seq k).1) (n + 1)
  obtain ⟨y, hy⟩ := (hnull (seq n) f' hf).comp_right
    ⟨Set.inclusion hnext, continuous_inclusion hnext⟩
  exact ⟨y, hy⟩

end TopManifold
