/-
A sutured manifold restricted to an open and closed part.
-/
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Sutured.Basic

/-!
# Open and closed parts of a sutured manifold

The collars of a sutured manifold are connected, so each lies in an open and closed part or
misses it.  So such a part is a sutured manifold, with the collars that lie in it and the traces
of the parts of the boundary.

## Main definitions

* `FarFloer.Sutured.restrictPart`: the part as a sutured manifold.

## Main results

* `FarFloer.Sutured.image_rPlus_restrictPart`, `FarFloer.Sutured.image_rMinus_restrictPart`:
  its halves are the traces of the halves.
* `FarFloer.Sutured.isIrreducible_of_isClopen`: a part of an irreducible space is irreducible.
-/

noncomputable section

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The boundary of an open subset is the trace of the boundary. -/
theorem boundary_opens (U : Opens M) :
    (𝓡∂ 3).boundary U = Subtype.val ⁻¹' (𝓡∂ 3).boundary M := rfl

/-- An open and closed part of an irreducible space is irreducible. -/
theorem isIrreducible_of_isClopen {X : Type*} [TopologicalSpace X] (hX : Manifold3.IsIrreducible X)
    {U : Set X} (hU : IsClopen U) : Manifold3.IsIrreducible U := by
  intro c hc
  obtain ⟨f, hf, hfo, hfS⟩ := hX _ (hU.isOpen.isOpenEmbedding_subtypeVal.comp hc)
  have hpre : PreconnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨y, -, hy⟩ := hfS.ge (mem_range_self (f := fun x => ((c (x, 0) : U) : X)) u)
  have hmem : ∀ x, f x ∈ U := fun x =>
    (isPreconnected_range hf.continuous).subset_isClopen hU
      ⟨f y, mem_range_self y, hy ▸ (c (u, 0)).2⟩ (mem_range_self x)
  refine ⟨fun x => ⟨f x, hmem x⟩, hf.codRestrict U hmem, ?_, ?_⟩
  · convert hfo.preimage (continuous_subtype_val (p := (· ∈ U))) using 1
    ext z
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, congrArg Subtype.val h⟩,
      fun ⟨x, hx, h⟩ => ⟨x, hx, Subtype.ext h⟩⟩
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨w, hw⟩ := hfS.le ⟨x, hx, rfl⟩
      exact ⟨w, Subtype.ext hw⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨x, hx, hxw⟩ := hfS.ge ⟨w, rfl⟩
      exact ⟨x, hx, Subtype.ext hxw⟩

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : Sutured.SuturedManifold o) (U : Opens M)

/-- The collars that lie in the part. -/
abbrev PartAnnuli : Type := {i : Fin γ.numAnnuli // range (γ.collar i) ⊆ U}

/-- The `k`th collar of the part, as a collar of the whole. -/
def partIndex (k : Fin (Nat.card (PartAnnuli γ U))) : Fin γ.numAnnuli :=
  ((Finite.equivFin (PartAnnuli γ U)).symm k).1

/-- The collars of the part lie in it. -/
theorem range_collar_partIndex_subset (k : Fin (Nat.card (PartAnnuli γ U))) :
    range (γ.collar (partIndex γ U k)) ⊆ U :=
  ((Finite.equivFin (PartAnnuli γ U)).symm k).2

/-- Different collars of the part are different collars of the whole. -/
theorem partIndex_injective : Injective (partIndex γ U) :=
  Subtype.val_injective.comp (Finite.equivFin (PartAnnuli γ U)).symm.injective

variable {U}

/-- A collar that meets an open and closed part is one of its collars. -/
theorem exists_partIndex_eq (hU : IsClosed (U : Set M)) {i : Fin γ.numAnnuli} {p : Circle × ℝ}
    (hp : γ.collar i p ∈ U) : ∃ k, partIndex γ U k = i := by
  have hi : range (γ.collar i) ⊆ U :=
    (isPreconnected_range (γ.collar i).contMDiff.continuous).subset_isClopen ⟨hU, U.2⟩
      ⟨_, mem_range_self p, hp⟩
  exact ⟨Finite.equivFin _ ⟨i, hi⟩, by simp [partIndex]⟩

variable (U)

/-- The `k`th collar of the part. -/
def partCollar (k : Fin (Nat.card (PartAnnuli γ U))) :
    C^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), Circle × ℝ; 𝓡∂ 3, U⟯ :=
  ⟨fun p => ⟨γ.collar (partIndex γ U k) p,
      range_collar_partIndex_subset γ U k (mem_range_self p)⟩,
    Manifold.contMDiff_opens_iff.2 (γ.collar (partIndex γ U k)).contMDiff⟩

/-- A curve in a collar of the part has the velocity it has in the whole. -/
theorem mfderiv_partCollar (k : Fin (Nat.card (PartAnnuli γ U))) {g : ℝ → Circle × ℝ} {s : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) g s) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun u => partCollar γ U k (g u)) s =
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun u => γ.collar (partIndex γ U k) (g u)) s := by
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun u => partCollar γ U k (g u)) s :=
    ((partCollar γ U k).contMDiff.mdifferentiableAt (by simp)).comp s hg
  have hval : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : U → M) (partCollar γ U k (g s)) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  rw [show (fun u => γ.collar (partIndex γ U k) (g u)) =
      Subtype.val ∘ fun u => partCollar γ U k (g u) from rfl,
    mfderiv_comp s hval hc, Manifold.mfderiv_opens_subtype_val]
  rfl

/-- The part `U` as a sutured manifold. -/
def restrictPart [CompactSpace U] (hU : IsClosed (U : Set M)) :
    Sutured.SuturedManifold (o.restrictOpens U) where
  numAnnuli := Nat.card (PartAnnuli γ U)
  collar k := partCollar γ U k
  collar_isEmbedding k := (γ.collar_isEmbedding _).codRestrict _ _
  collar_subset k := by
    rintro _ ⟨p, rfl⟩
    exact γ.collar_subset (partIndex γ U k) (mem_range_self p)
  collar_disjoint j k hjk := disjoint_left.2 <| by
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact disjoint_left.1 (γ.collar_disjoint (fun h => hjk (partIndex_injective γ U h)))
      (mem_range_self p) ⟨q, congrArg Subtype.val hq⟩
  tori := Subtype.val ⁻¹' γ.tori
  rPlus := Subtype.val ⁻¹' γ.rPlus
  rMinus := Subtype.val ⁻¹' γ.rMinus
  isClosed_tori := γ.isClosed_tori.preimage continuous_subtype_val
  isClosed_rPlus := γ.isClosed_rPlus.preimage continuous_subtype_val
  isClosed_rMinus := γ.isClosed_rMinus.preimage continuous_subtype_val
  disjoint_rPlus_rMinus := γ.disjoint_rPlus_rMinus.preimage _
  disjoint_tori := γ.disjoint_tori.preimage _
  disjoint_tori_collar k := disjoint_left.2 <| by
    rintro _ hx ⟨p, rfl⟩
    exact disjoint_left.1 (γ.disjoint_tori_collar _) hx (mem_range_self p)
  tori_torus x hx := by
    obtain ⟨e⟩ := γ.tori_torus x hx
    have hsub : connectedComponentIn γ.tori (x : M) ⊆ U :=
      isPreconnected_connectedComponentIn.subset_isClopen ⟨hU, U.2⟩
        ⟨_, mem_connectedComponentIn hx, x.2⟩
    have him : Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' γ.tori : Set U) x =
        connectedComponentIn γ.tori (x : M) := by
      refine Subset.antisymm
        ((isPreconnected_connectedComponentIn.image _
          continuous_subtype_val.continuousOn).subset_connectedComponentIn
          ⟨x, mem_connectedComponentIn hx, rfl⟩
          ((image_mono (connectedComponentIn_subset _ _)).trans
            (image_preimage_subset _ _))) fun y hy => ?_
      have hpre : IsPreconnected (Subtype.val ⁻¹' connectedComponentIn γ.tori (x : M) : Set U) := by
        rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image,
          image_preimage_eq_of_subset fun z hz => ⟨⟨z, hsub hz⟩, rfl⟩]
        exact isPreconnected_connectedComponentIn
      exact ⟨⟨y, hsub hy⟩, hpre.subset_connectedComponentIn
        (show (x : M) ∈ connectedComponentIn γ.tori (x : M) from mem_connectedComponentIn hx)
        (preimage_mono (connectedComponentIn_subset _ _)) hy, rfl⟩
    exact ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans ((Homeomorph.setCongr him).trans e)⟩
  boundary_eq := by
    ext ⟨x, hx⟩
    show x ∈ (𝓡∂ 3).boundary M ↔ _
    rw [γ.boundary_eq]
    simp only [mem_union, mem_iUnion, mem_image, mem_preimage]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨i, p, hp, rfl⟩
      obtain ⟨k, rfl⟩ := exists_partIndex_eq γ hU (show γ.collar i p ∈ U from hx)
      exact ⟨k, p, hp, rfl⟩
    · rintro ⟨k, p, hp, hpx⟩
      exact ⟨_, p, hp, congrArg Subtype.val hpx⟩
  mem_rPlus_iff k p := γ.mem_rPlus_iff _ p
  mem_rMinus_iff k p := γ.mem_rMinus_iff _ p
  positive k z t ν hν := by
    obtain ⟨b, hb, hbo⟩ := γ.positive (partIndex γ U k) z t ν hν
    refine ⟨b, fun i => (hb i).trans ?_, hbo⟩
    rw [mfderiv_partCollar γ U k (g := fun s => (z * Circle.exp s, t)) ?_,
      mfderiv_partCollar γ U k (g := fun s => (z, s)) ?_]
    · rfl
    · exact mdifferentiableAt_const.prodMk mdifferentiableAt_id
    · exact ((contMDiff_mul_left (n := ∞) |>.comp contMDiff_circleExp).mdifferentiableAt
        (by simp)).prodMk mdifferentiableAt_const

variable [CompactSpace U] (hU : IsClosed (U : Set M))

/-- The half `R₊` of the part is the trace of `R₊`. -/
theorem image_rPlus_restrictPart :
    Subtype.val '' (restrictPart γ U hU).rPlus = γ.rPlus ∩ U :=
  image_preimage_eq_inter_range.trans (by rw [Subtype.range_coe])

/-- The half `R₋` of the part is the trace of `R₋`. -/
theorem image_rMinus_restrictPart :
    Subtype.val '' (restrictPart γ U hU).rMinus = γ.rMinus ∩ U :=
  image_preimage_eq_inter_range.trans (by rw [Subtype.range_coe])

end FarFloer.Sutured

end
