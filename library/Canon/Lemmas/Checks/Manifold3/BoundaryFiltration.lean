/-
The filtration of the free module on homology spheres by boundary links is decreasing.
-/
import Canon.Lemmas.Checks.Manifold3.LinkBracket
import Canon.Lemmas.Checks.Manifold3.SeifertEmbedding
import Canon.Lemmas.Combinatorics.SubsetSums
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SeifertNullHomologous
import Canon.Lemmas.Knot.SeifertOpens

/-!
# The filtration by boundary links is decreasing

Surgery on one component of a boundary link leaves the disjoint surfaces of the other components
alone, so these components form a boundary link in the result.  Hence the alternating sum of a
boundary link is a difference of two alternating sums of boundary links with one component less,
and the submodules spanned by these sums decrease.

## Main results

* `Checks.BoundaryFiltration.isBoundaryLink_of_embedding`
* `Checks.BoundaryFiltration.antitone_boundaryFiltration`
-/

open Set
open scoped Manifold ContDiff

namespace Checks.BoundaryFiltration

open Manifold3

/-- The image of the first components of a boundary link, under a map which is smooth, injective
and orientation preserving off the last one, is a boundary link. -/
theorem isBoundaryLink_of_embedding {M N : BordismB.ClosedOrientedManifold 3} {d : ℕ}
    {L : Knot.Link (𝓡 3) M.carrier (d + 1)} (hL : L.IsBoundaryLink) {j : M.carrier → N.carrier}
    (hj : ∀ x ∈ (range (L (Fin.last d)))ᶜ,
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ j x ∧ M.orientation.PreservesAt N.orientation j x)
    (hinj : InjOn j (range (L (Fin.last d)))ᶜ) {L' : Knot.Link (𝓡 3) N.carrier d}
    (hL' : ∀ i t, L' i t = j (L i.castSucc t)) : L'.IsBoundaryLink := by
  obtain ⟨F, hF, hd⟩ := hL
  -- the complement of the last component and its embedding
  let V : TopologicalSpace.Opens M.carrier :=
    ⟨(range (L (Fin.last d)))ᶜ, (L.isCompact_range_component _).isClosed.isOpen_compl⟩
  let f : V → N.carrier := fun x => j x
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ f := fun x =>
    (hj x x.2).1.comp x (contMDiff_subtype_val x)
  have hbij : ∀ x, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) f x) := fun x =>
    SurgeryData.bijective_mfderiv_of_preservesAt
      (Manifold.Orientation.PreservesAt.comp (f := Subtype.val) (g := j) (x := x) (hj x x.2).2
        (M.orientation.restrictOpens_preserves V x) ((hj x x.2).1.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero))
  have hf : Topology.IsOpenEmbedding f := .of_continuous_injective_isOpenMap hs.continuous
    (fun x y h => Subtype.ext (hinj x.2 y.2 h))
    (Manifold.isOpenMap_of_bijective_mfderiv (hs.of_le (by simp)) hbij)
  have hFV : ∀ i : Fin d, F i.castSucc ⊆ V := fun i x hx hx' =>
    disjoint_left.1 (hd (Fin.castSucc_ne_last i)) hx
      ((hF (Fin.last d)).carrier_subset (mem_iUnion.2 ⟨0, hx'⟩))
  refine ⟨fun i => f '' (Subtype.val ⁻¹' F i.castSucc), fun i => ?_, fun i k hik =>
    (disjoint_image_iff hf.injective).2 (Disjoint.preimage _
      (hd ((Fin.castSucc_injective _).ne hik)))⟩
  have hKV : ∀ a t, L.component i.castSucc a t ∈ V := fun a t =>
    hFV i ((hF i.castSucc).carrier_subset (mem_iUnion.2 ⟨a, t, rfl⟩))
  refine SeifertEmbedding.isSeifertSurface_image hf hs hbij ?_
    ((hF i.castSucc).restrict V hKV (hFV i))
  ext x
  simp only [Knot.Link.carrier, mem_iUnion, mem_range, mem_image]
  constructor
  · rintro ⟨a, t, rfl⟩
    exact ⟨⟨_, hKV a t⟩, ⟨a, t, rfl⟩, (hL' i t).symm⟩
  · rintro ⟨_, ⟨a, t, rfl⟩, rfl⟩
    exact ⟨a, t, hL' i t⟩

/-- **The filtration by boundary links is decreasing.** -/
theorem antitone_boundaryFiltration (R : Type*) [CommRing R] : Antitone (boundaryFiltration R) := by
  classical
  refine antitone_nat_of_succ_le fun d => Submodule.span_le.2 ?_
  rintro x ⟨M, L, T, hM, hL, ⟨ε, hε⟩, W, hW, hS, rfl⟩
  have hs : IsAlgebraicallySplit L := ⟨hM, fun i k hik => by
    obtain ⟨F, hF, hd⟩ := hL
    exact (hF k).abelianization_knot_eq_one ((hd hik.symm).mono_right fun y hy =>
      (hF i).carrier_subset (mem_iUnion.2 ⟨0, hy⟩)) (componentLoop L hik) fun _ => rfl⟩
  obtain ⟨j, L₂, T₂, hj, hinj, hjT, hL₂, hT₂, hstage⟩ :=
    LinkBracket.exists_stage hs (hW {Fin.last d}) (hS _)
  let T₁ : Knot.Tube (L.sublink Fin.castSuccEmb) :=
    { toFun := fun i => T i.castSucc
      contMDiff' := fun i => T.contMDiff i.castSucc
      periodic' := fun i => T.periodic i.castSucc
      mfderiv_injective' := fun i => T.mfderiv_injective i.castSucc
      injective' := fun _ _ _ _ _ _ h =>
        ⟨Fin.castSucc_injective _ (T.injective h).1, (T.injective h).2⟩
      core' := fun i => T.core i.castSucc }
  have hb : (L.sublink Fin.castSuccEmb).IsBoundaryLink := by
    obtain ⟨F, hF, hd⟩ := hL
    exact ⟨fun i => F i.castSucc, fun i => hF i.castSucc,
      fun i k hik => hd ((Fin.castSucc_injective _).ne hik)⟩
  rw [Finset.sum_finset_fin_succ]
  refine Submodule.add_mem _ (Submodule.subset_span ⟨M, _, T₁, hM, hb,
    ⟨fun i => ε i.castSucc, fun i => hε i.castSucc⟩, fun s => W (s.map Fin.castSuccEmb),
    fun s => hW _, fun s => ?_, Finset.sum_congr rfl fun s _ => by rw [Finset.card_map]⟩)
    (neg_mem_iff.1 (Submodule.subset_span ⟨W {Fin.last d}, L₂, T₂, hL₂.1,
      isBoundaryLink_of_embedding hL hj hinj fun i t => ?_,
      ⟨fun i => ε i.castSucc, fun i => hT₂ i _ (hε i.castSucc)⟩,
      fun s => W (insert (Fin.last d) (s.map Fin.castSuccEmb)), fun s => hW _,
      fun s => hstage s _ (hS _), ?_⟩))
  · -- the surgeries on the sublinks without the last component
    exact (Clasper.isTubeSurgery_reindex_iff
      (κ := fun i : ((s.map Fin.castSuccEmb : Finset (Fin (d + 1))) : Type) => T i)
      (Equiv.ofBijective (fun i : ↥s => ⟨i.1.castSucc, Finset.mem_map_of_mem _ i.2⟩)
        ⟨fun a b h => Subtype.ext (Fin.castSucc_injective _ (congrArg Subtype.val h)),
          fun ⟨c, hc⟩ => by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hc
            exact ⟨⟨a, ha⟩, rfl⟩⟩)).2 (hS _)
  · rw [← T₂.core, hjT, Function.comp_apply, T.core]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map, pow_succ,
      mul_neg_one, neg_smul, neg_neg]

end Checks.BoundaryFiltration
