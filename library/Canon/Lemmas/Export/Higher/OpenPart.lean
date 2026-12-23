import Canon.Lemmas.Manifold.StructuredProduct

/-!
# Submersions restrict to open parts

In a site of structured manifolds a submersion with `d`-dimensional fibres stays one on every open
part of its domain: near a point it is the projection of a product, and a point of an open set in a
product has a smaller product round it in that set.

## Main results

* `Export.isSubmersion_openEmbedding_comp`
-/

open CategoryTheory Limits Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Export

open Manifold Manifold.StructuredSite
open SmallSmoothManifoldCat.Sanity StructuredManifoldSite.Sanity

/-- A cartesian space of dimension `n` has dimension `n` as a manifold. -/
theorem dim_eq_of_isEuclidean {M : SmallSmoothManifoldCat} {n : ℕ} (h : IsEuclidean M n) :
    M.dim = n := by
  obtain ⟨Φ⟩ := h
  have e := (Φ.mfderivToContinuousLinearEquiv (by simp) (Φ.symm 0)).toLinearEquiv.finrank_eq
  exact (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := M.dim)).symm.trans
    (e.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)))

/-- Every point of an open set of a manifold lies in the range of an open embedding of a cartesian
space into that set. -/
theorem exists_euclidean_openEmbedding_subset (M : SmallSmoothManifoldCat) (O : Opens M) {x : M}
    (hx : x ∈ O) :
    ∃ (D : SmallSmoothManifoldCat) (a : D ⟶ M), IsEuclidean D M.dim ∧ IsSmoothOpenEmbedding a ∧
      x ∈ Set.range a ∧ Set.range a ⊆ O := by
  obtain ⟨p, rfl⟩ := mem_range_subIncl M O hx
  obtain ⟨D, a, hD, ha, y, rfl⟩ := exists_euclidean_openEmbedding (subObj M O) p
  refine ⟨D, a ≫ subIncl M O, hD, isOpenEmbedding_comp (subIncl_isOpenEmbedding M O) ha,
    ⟨y, rfl⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact (subDiffeo M O (a z)).2

variable {S : StructuredSite} {d : ℕ}

/-- Every point of an open set of the reduction of an object lies in the range of an open embedding
of a structured cartesian space whose reduction has values in that set. -/
theorem exists_cartesian_openEmbedding_subset (U : S.Obj) (O : Opens (S.reduction.obj U))
    {u : S.reduction.obj U} (hu : u ∈ O) :
    ∃ (V : S.Obj) (b : V ⟶ U), S.cartesian V ∧ IsStructuredOpenEmbedding S.reduction b ∧
      u ∈ Set.range (S.reduction.map b) ∧ Set.range (S.reduction.map b) ⊆ O := by
  obtain ⟨D, a, hD, ha, hua, haO⟩ := exists_euclidean_openEmbedding_subset _ O hu
  obtain ⟨V, b, hb⟩ := S.exists_isStronglyCartesian U a ha
  have := hb
  obtain rfl := IsHomLift.domain_eq S.reduction a b
  have e : S.reduction.map b = a := by
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
      IsHomLift.fac' S.reduction a b
  subst e
  exact ⟨V, b, (S.cartesian_iff V).2 ⟨_, hD⟩, ⟨hb, ha⟩, hua, haO⟩

/-- The product of an identity with an open embedding is an open embedding. -/
theorem openEmbedding_id_prod_map (A : S.Obj) {U V : S.Obj} {b : V ⟶ U}
    (hb : IsStructuredOpenEmbedding S.reduction b) :
    IsStructuredOpenEmbedding S.reduction (prod.map (𝟙 A) b) := by
  have h : IsPullback (prod.snd : A ⨯ V ⟶ V) (prod.map (𝟙 A) b) b (prod.snd : A ⨯ U ⟶ U) :=
    IsPullback.of_isLimit' ⟨(prod.map_snd (𝟙 A) b).symm⟩
      (PullbackCone.IsLimit.mk _ (fun s => prod.lift (s.snd ≫ prod.fst) s.fst)
        (fun s => prod.lift_snd _ _)
        (fun s => prod.hom_ext
          (by rw [Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst])
          (by rw [Category.assoc, prod.map_snd, prod.lift_snd_assoc, s.condition]))
        fun s m h1 h2 => prod.hom_ext
          (by rw [prod.lift_fst, ← h2, Category.assoc, prod.map_fst, Category.comp_id])
          (by rw [h1, prod.lift_snd]))
  exact openEmbedding_of_isPullback h hb

/-- A submersion with `d`-dimensional fibres stays one on every open part of its domain. -/
theorem isSubmersion_openEmbedding_comp {K X Y : S.Obj} {f : X ⟶ Y} (hf : S.IsSubmersion d f)
    {a : K ⟶ X} (ha : IsStructuredOpenEmbedding S.reduction a) : S.IsSubmersion d (a ≫ f) := by
  intro x
  obtain ⟨V, a', U, b, D, e, ha', ⟨v, hv⟩, hb, hD, hU, h⟩ := hf (S.reduction.map a x)
  let m : S.embedding.obj D ⨯ U ⟶ X := e.inv ≫ a'
  let z : S.reduction.obj (S.embedding.obj D ⨯ U) := S.reduction.map e.hom v
  have hz : S.reduction.map m z = S.reduction.map a x := by
    change S.reduction.map m (S.reduction.map e.hom v) = _
    rw [← map_comp_apply, Iso.hom_inv_id_assoc, hv]
  let H := prodHomeomorph S D U
  let W : Set (D × S.reduction.obj U) :=
    {p | H.symm p ∈ S.reduction.map m ⁻¹' Set.range (S.reduction.map a)}
  have hW : IsOpen W :=
    (ha.2.1.isOpen_range.preimage (S.reduction.map m).contMDiff.continuous).preimage
      H.symm.continuous
  have hzW : ((H z).1, (H z).2) ∈ W := by
    change S.reduction.map m (H.symm (H z)) ∈ Set.range (S.reduction.map a)
    rw [H.symm_apply_apply, hz]
    exact ⟨x, rfl⟩
  obtain ⟨O₁, O₂, hO₁, hO₂, h₁, h₂, hO⟩ := isOpen_prod_iff.1 hW _ _ hzW
  obtain ⟨D', i, hD', hi, ⟨δ, hδ⟩, hiO⟩ := exists_euclidean_openEmbedding_subset D ⟨O₁, hO₁⟩ h₁
  obtain ⟨U', j, hU', hj, ⟨u, hu⟩, hjO⟩ := exists_cartesian_openEmbedding_subset U ⟨O₂, hO₂⟩ h₂
  let w : S.embedding.obj D' ⨯ U' ⟶ S.embedding.obj D ⨯ U := prod.map (S.embedding.map i) j
  have hw : IsStructuredOpenEmbedding S.reduction w := by
    have : w = prod.map (S.embedding.map i) (𝟙 U') ≫ prod.map (𝟙 _) j := by
      apply prod.hom_ext <;> simp [w]
    rw [this]
    exact openEmbedding_comp (openEmbedding_prod_map_id (openEmbedding_embedding_map hi) U')
      (openEmbedding_id_prod_map _ hj)
  have hHw : ∀ q, H (S.reduction.map w q) =
      (i (prodHomeomorph S D' U' q).1, S.reduction.map j (prodHomeomorph S D' U' q).2) := by
    intro q
    refine Prod.ext ?_ ?_
    · rw [prodHomeomorph_fst, ← map_comp_apply, prod.map_fst, map_comp_apply, unit_map_apply,
        ← prodHomeomorph_fst]
    · rw [prodHomeomorph_snd, ← map_comp_apply, prod.map_snd, map_comp_apply, ← prodHomeomorph_snd]
  have hm : IsStructuredOpenEmbedding S.reduction m :=
    openEmbedding_comp (isStructuredOpenEmbedding_of_iso _ _) ha'
  obtain ⟨k, hk⟩ := openEmbedding_exists_lift ha (w ≫ m) fun q => by
    rw [map_comp_apply]
    have hq : H (S.reduction.map w q) ∈ W :=
      hO ((hHw q).symm ▸ ⟨hiO ⟨_, rfl⟩, hjO ⟨_, rfl⟩⟩)
    change S.reduction.map m (H.symm (H (S.reduction.map w q))) ∈
      Set.range (S.reduction.map a) at hq
    rwa [H.symm_apply_apply] at hq
  have hk' : IsStructuredOpenEmbedding S.reduction k :=
    openEmbedding_of_comp (hk.symm ▸ openEmbedding_comp hw hm) ha
  refine ⟨_, k, U', j ≫ b, D', Iso.refl _, hk', ?_, openEmbedding_comp hj hb,
    dim_eq_of_isEuclidean hD ▸ hD', hU', ?_⟩
  · refine ⟨(prodHomeomorph S D' U').symm (δ, u), ha.2.1.injective ?_⟩
    rw [← map_comp_apply, hk, map_comp_apply, ← hz]
    congr 1
    refine H.injective ?_
    rw [hHw, Homeomorph.apply_symm_apply]
    exact Prod.ext hδ hu
  · rw [← Category.assoc, hk, Category.assoc, Category.assoc, h]
    simp [w]

end Export

end
