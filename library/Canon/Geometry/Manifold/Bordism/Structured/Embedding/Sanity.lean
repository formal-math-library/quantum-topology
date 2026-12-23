import Canon.Geometry.Manifold.Bordism.Structured.Embedding
import Canon.Geometry.Manifold.Bordism.Structured.Basic.Sanity

/-!
# Tests for compact bordisms and cut-respecting embeddings

The plane cut along lines parallel to both axes is a compact bordism, the strip in the trash bin
is none. The inclusion of a half plane containing the crossing of the axes is an embedding of
compact bordisms without inverse, although its germ along the core is invertible. An embedding
respects labels, so none goes between the labelled plane and a plane in the trash bin. An
embedding is determined by its map of total spaces.
-/

namespace Manifold

namespace StructuredSite

namespace EmbeddingTest

open CategoryTheory Limits Opposite Set Topology Simplicial TopologicalSpace
open scoped Manifold ContDiff
open StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity FEmb CutTest BordismTest

noncomputable section

variable {S : StructuredSite} {d : ℕ} {U U' : S.StCart} {l l' : ℕ} {m m' : Multisimplex d}

/-- Example: the plane cut along lines parallel to both axes is a compact bordism. -/
def boxCompact (m : Multisimplex 2) (c : ∀ i, Fin ((m i).len + 1) →o ℝ) :
    CompactBordism manifolds pointCart 1 m :=
  ⟨boxBordism m c, isCompact_of_all_labelled _ fun _ => Option.some_ne_none _⟩

/-- The compact bordisms are the bordisms with compact grid; the strip in the trash bin is
none. -/
theorem exists_no_compactBordism :
    ∃ A : Bordism manifolds (d := 2) pointCart 1 (fun _ => ⦋1⦌),
      ∀ B : CompactBordism manifolds pointCart 1 (fun _ => ⦋1⦌), B.bordism ≠ A := by
  obtain ⟨A, -, hA⟩ := exists_trash_not_isCompact
  exact ⟨A, fun B h => hA (h ▸ B.isCompact)⟩

/-- An embedding pulls the labels back: none goes from a labelled bordism with a point to one
wholly in the trash bin. -/
theorem isEmpty_hom_of_trash {A B : CompactBordism S U l m} (x : A.bordism.family.Tot)
    (hA : A.bordism.partition x ≠ none) (hB : ∀ y, B.bordism.partition y = none) :
    IsEmpty (CompactBordism.Hom A B) :=
  ⟨fun φ => hA ((φ.partition_eq x).symm.trans (hB _))⟩

/-- An embedding is determined by its map of total spaces. -/
theorem hom_ext_total {A B : CompactBordism S U l m} {φ ψ : CompactBordism.Hom A B}
    (h : φ.map.total = ψ.map.total) : φ = ψ :=
  CompactBordism.Hom.ext (FEmb.hom_ext h (φ.base_eq.trans ψ.base_eq.symm))

/-- An embedding is an open embedding over the base, reaching the core of the target. -/
theorem hom_properties {A B : CompactBordism S U l m} (φ : A ⟶ B) :
    IsStructuredOpenEmbedding S.reduction φ.map.total ∧ φ.map.total ≫ prod.snd = prod.snd ∧
      B.bordism.core ⊆ range (S.reduction.map φ.map.total) :=
  ⟨CompactBordism.openEmbedding_total φ, φ.total_snd, φ.core_subset⟩

/-- The crossing of the axes in a half plane: a compact bordism embedded in the plane. -/
theorem exists_hom_not_isIso :
    ∃ (A B : CompactBordism manifolds (d := 2) pointCart 1 (fun _ => ⦋0⦌)) (φ : A ⟶ B),
      ¬ Function.Surjective (manifolds.reduction.map φ.map.total) ∧ ¬ IsIso φ ∧
        IsIso ((CompactBordism.toGerm manifolds pointCart 1 (fun _ => ⦋0⦌)).map φ) := by
  let c : ∀ _ : Fin 2, Fin ((⦋0⦌ : SimplexCategory).len + 1) →o ℝ :=
    fun _ => ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  let B := boxCompact (fun _ => ⦋0⦌) c
  let e : IsOpenEmbedding (manifolds.reduction.map halfIncl.total) :=
    halfIncl.isFiberwiseOpenEmbedding.openEmbedding_of_id.2.1
  have hrange : B.bordism.grid.hull ⊆ range (manifolds.reduction.map halfIncl.total) := fun x hx => by
    refine (mem_range_halfIncl x).2 ?_
    rcases (mem_iInter.1 hx 0).2 with h | h
    · exact lt_trans (show planeCoord 0 (planeOf x) < 0 from h) one_pos
    · exact (show planeCoord 0 (planeOf x) = 0 from h).trans_lt one_pos
  have hc : (B.bordism.grid.comap halfIncl).IsCompact := fun j j' hj => by
    have hK : IsCompact (B.bordism.grid.region j j') := by
      have := (B.isCompact j j' hj).isCompact_preimage (K := univ)
        (isCompact_univ_iff.2 (inferInstanceAs (CompactSpace point)))
      rw [preimage_univ] at this
      exact isCompact_iff_isCompact_univ.2 this
    have hK' : IsCompact ((B.bordism.grid.comap halfIncl).region j j') := by
      refine e.isInducing.isCompact_iff.2 ?_
      refine (congrArg IsCompact ?_).mpr hK
      apply Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        exact mem_iInter.2 fun i => mem_iInter.1 hz i
      · intro x hx
        obtain ⟨z, rfl⟩ := hrange (B.bordism.grid.region_mono
          (fun _ => Fin.zero_le _) (fun _ => Fin.le_last _) hx)
        exact ⟨z, mem_iInter.2 fun i => mem_iInter.1 hx i, rfl⟩
    have := isCompact_iff_compactSpace.1 hK'
    exact Continuous.isProperMap ((manifolds.reduction.map (FEmb.trivial manifolds (d := 2)
      (subObj planeMan leftHalf) rfl pointCart).proj).contMDiff.continuous.comp
      continuous_subtype_val)
  let A : CompactBordism manifolds pointCart 1 (fun _ : Fin 2 => ⦋0⦌) :=
    ⟨⟨subObj planeMan leftHalf, rfl, B.bordism.grid.comap halfIncl, fun _ => some 0,
      IsLocallyConstant.const _,
      fun j j' hj => Bordism.isProperMap_core_of_isCompact hc (IsLocallyConstant.const _) j j' hj⟩,
      hc⟩
  let φ : A ⟶ B :=
    { map := halfIncl
      base_eq := rfl
      grid_eq := rfl
      partition_eq := fun _ => rfl
      core_subset := fun x hx => hrange hx.1 }
  have hnot : ¬ Function.Surjective (manifolds.reduction.map φ.map.total) := fun hs => by
    obtain ⟨x, hx⟩ := planeOf_surjective (planePoint 2 0)
    have hx' := (mem_range_halfIncl x).1 (hs x)
    rw [hx, planeCoord_planePoint_zero] at hx'
    linarith
  refine ⟨A, B, φ, hnot, fun h => hnot fun x => ?_, inferInstance⟩
  have hcomp : inv φ ≫ φ = 𝟙 B := IsIso.inv_hom_id φ
  exact ⟨manifolds.reduction.map (inv φ).map.total x,
      (map_comp_apply _ _ _).symm.trans ((congrArg (fun f : B ⟶ B =>
        manifolds.reduction.map f.map.total x) hcomp).trans (map_id_apply x))⟩

/-- An embedding need not be onto: only the core of the target has to be reached. -/
theorem exists_hom_not_surjective :
    ∃ (A B : CompactBordism manifolds (d := 2) pointCart 1 (fun _ => ⦋0⦌)) (φ : A ⟶ B),
      ¬ Function.Surjective (manifolds.reduction.map φ.map.total) := by
  obtain ⟨A, B, φ, hφ, -⟩ := exists_hom_not_isIso
  exact ⟨A, B, φ, hφ⟩

/-- An embedding pulls every cut back: a point of the source lies left of, on or right of a cut
exactly when its image does. -/
theorem mem_cut_iff {A B : CompactBordism S U l m} (φ : A ⟶ B) (i : Fin d)
    (j : Fin ((m i).len + 1)) (x : A.bordism.family.Tot) :
    (x ∈ (A.bordism.grid.tuple i j).lt ↔
        S.reduction.map φ.map.total x ∈ (B.bordism.grid.tuple i j).lt) ∧
      (x ∈ (A.bordism.grid.tuple i j).eq ↔
        S.reduction.map φ.map.total x ∈ (B.bordism.grid.tuple i j).eq) ∧
      (x ∈ (A.bordism.grid.tuple i j).gt ↔
        S.reduction.map φ.map.total x ∈ (B.bordism.grid.tuple i j).gt) := by
  rw [← φ.grid_eq]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Non-example: with the same labels, the identity of the plane is no embedding between the
planes cut along the axes and along the parallel lines at height one. -/
theorem id_not_hom_boxCompact :
    let c : ℝ → ∀ _ : Fin 2, Fin ((⦋0⦌ : SimplexCategory).len + 1) →o ℝ :=
      fun a _ => ⟨fun _ => a, fun _ _ _ => le_rfl⟩
    ∀ φ : boxCompact (fun _ => ⦋0⦌) (c 0) ⟶ boxCompact (fun _ => ⦋0⦌) (c 1),
      φ.map.total ≠ 𝟙 _ := by
  intro c φ h
  obtain ⟨x, hx⟩ := planeOf_surjective (planePoint 0 0)
  have h0 : x ∈ ((boxCompact (fun _ => ⦋0⦌) (c 0)).bordism.grid.tuple 0 0).eq := by
    change planeCoord 0 (planeOf x) = 0
    rw [hx, planeCoord_planePoint_zero]
  have h1 : planeCoord 0 (planeOf (manifolds.reduction.map φ.map.total x)) = 1 :=
    (mem_cut_iff φ 0 0 x).2.1.1 h0
  have e := (congrArg (fun k => manifolds.reduction.map k x) h).trans (map_id_apply x)
  have h2 : planeCoord 0 (planeOf x) = 1 :=
    (congrArg (fun y => planeCoord 0 (planeOf y)) e).symm.trans h1
  rw [hx, planeCoord_planePoint_zero] at h2
  exact zero_ne_one h2

/-- The change functors act on the underlying bordisms as those of `Bord_d^uple`. -/
theorem transform_bordism (g : U' ⟶ U) (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m)
    (A : CompactBordism S U l m) :
    ((CompactBordism.transformFunctor g F f).obj A).bordism = A.bordism.transform g F f :=
  rfl

end

end EmbeddingTest

end StructuredSite

end Manifold
