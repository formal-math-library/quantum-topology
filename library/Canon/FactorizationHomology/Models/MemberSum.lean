import Canon.FactorizationHomology.Models.Member

/-!
# The sum of continuous families of embeddings

Continuous families of morphisms between the one-member families of the members of two
families with `m` members assemble into a continuous family of morphisms between the two
families that sends the member of index `i` into the member of index `i`.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace FactorizationHomology

namespace MfldOp.Fam

variable {n : ℕ}

/-- A manifold embeds in the pointed disjoint union of the family that has it as only
member. -/
theorem isEmbedding_inl_sigmaMk (N : Mfld.{u} n) :
    Topology.IsEmbedding fun p : N => (Sum.inl ⟨0, p⟩ : (singleObj N).pointed) :=
  Topology.IsEmbedding.inl.comp
    (Topology.IsEmbedding.sigmaMk (σ := fun _ : Fin 1 => (N : Type u)) (i := 0))

/-- A morphism of families sends the base point to the base point. -/
theorem map_inr_eq_inr {x y : MfldOp.Fam.{u} n} (f : x ⟶ y) (b : PUnit.{u + 1}) :
    Hom.map f (Sum.inr b) = Sum.inr PUnit.unit :=
  eq_inr_of_indexPt_eq_none y (f.2.1 (Sum.inr b))

/-- A morphism between one-member families whose index map is the identity sends the points
of the member of its source to points of the member of its target. -/
theorem exists_map_inl_eq_inl {M N : Mfld.{u} n} (f : singleObj M ⟶ singleObj N)
    (hf : ∀ j, Hom.index f j = some j) (p : M) :
    ∃ q : N, Hom.map f (Sum.inl ⟨0, p⟩) = Sum.inl ⟨0, q⟩ := by
  have h := f.2.1 (Sum.inl ⟨0, p⟩)
  have h0 : ((singleObj M).indexPt (Sum.inl ⟨0, p⟩)).bind f.1.1 = some 0 := hf 0
  rw [h0] at h
  rcases hq : f.1.2 (Sum.inl ⟨0, p⟩) with ⟨k, q⟩ | b
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    exact ⟨q, hq⟩
  · rw [hq] at h
    exact absurd h (by simp [indexPt])

/-- The continuous family of morphisms of the simplex that a continuous family of morphisms
gives is this family. -/
theorem simplexMap_toSSetObjEquiv_symm {x y : MfldOp.Fam.{u} n} {d : SimplexCategoryᵒᵖ}
    (F : C(stdSimplex ℝ (Fin (d.unop.len + 1)), x ⟶ y)) :
    simplexMap ((TopCat.toSSetObjEquiv (TopCat.of (x ⟶ y)) d).symm F) = F :=
  (TopCat.toSSetObjEquiv (TopCat.of (x ⟶ y)) d).apply_symm_apply F

/-- Continuous families, parametrised by a simplex, of morphisms between the one-member
families of the members of two families, all with the identity as index map, are induced by
one continuous family of morphisms between the two families: on the member of index `i` its
morphisms are those of the family of index `i`. -/
theorem exists_continuousMap_of_members {m : ℕ} {d : SimplexCategoryᵒᵖ}
    (X Y : Fin m → Mfld.{u} n) (w : ∀ i, (sHom (singleObj (X i)) (singleObj (Y i))).obj d)
    (hw : ∀ i t j, Hom.index (simplexMap (w i) t) j = some j) :
    ∃ F : C(stdSimplex ℝ (Fin (d.unop.len + 1)), ofFn X ⟶ ofFn Y),
      (∀ t i, Hom.index (F t) i = some i) ∧
      ∀ i t, memberIncl (ofFn X) i ≫ F t ≫ memberHom (ofFn Y) i = simplexMap (w i) t := by
  have hlc : ∀ i, LocallyCompactSpace (singleObj (X i)).pointed := fun i =>
    locallyCompactSpace_pointed (singleObj (X i))
  choose φ hφ using fun (i : Fin m) (t : stdSimplex ℝ (Fin (d.unop.len + 1))) (p : X i) =>
    exists_map_inl_eq_inl (simplexMap (w i) t) (hw i t) p
  -- the maps of the members are jointly continuous in the parameter and the point
  have hjoint : ∀ i, Continuous fun q : stdSimplex ℝ (Fin (d.unop.len + 1)) × X i =>
      φ i q.1 q.2 := by
    intro i
    refine (isEmbedding_inl_sigmaMk (Y i)).continuous_iff.2 ?_
    have h1 : Continuous fun q : stdSimplex ℝ (Fin (d.unop.len + 1)) × X i =>
        (simplexMap (w i) q.1).1.2 (Sum.inl ⟨0, q.2⟩) :=
      (ContinuousEval.continuous_eval (F := C((singleObj (X i)).pointed,
        (singleObj (Y i)).pointed))).comp
        ((((continuous_hom_map _ _).comp (simplexMap (w i)).continuous).comp
          continuous_fst).prodMk
          ((isEmbedding_inl_sigmaMk (X i)).continuous.comp continuous_snd))
    have h2 : ((fun p : Y i => (Sum.inl ⟨0, p⟩ : (singleObj (Y i)).pointed)) ∘
        fun q : stdSimplex ℝ (Fin (d.unop.len + 1)) × X i => φ i q.1 q.2) =
        fun q => (simplexMap (w i) q.1).1.2 (Sum.inl ⟨0, q.2⟩) :=
      funext fun q => (hφ i q.1 q.2).symm
    rw [h2]
    exact h1
  have hcontφ : ∀ i t, Continuous (φ i t) := fun i t =>
    (hjoint i).comp (continuous_const.prodMk continuous_id)
  -- each of them is an embedding, as the restriction of a morphism to a member
  have hembφ : ∀ i t, Topology.IsEmbedding (φ i t) := by
    intro i t
    refine (Topology.IsEmbedding.of_comp_iff (isEmbedding_inl_sigmaMk (Y i))).1 ?_
    have hmem : ∀ p : X i, (Sum.inl ⟨0, p⟩ : (singleObj (X i)).pointed) ∈
        (simplexMap (w i) t).1.2 ⁻¹' Set.range Sum.inl := fun p =>
      ⟨⟨0, φ i t p⟩, (hφ i t p).symm⟩
    have h2 : ((fun p : Y i => (Sum.inl ⟨0, p⟩ : (singleObj (Y i)).pointed)) ∘ φ i t) =
        Subtype.val ∘ (Set.range Sum.inl).restrictPreimage (simplexMap (w i) t).1.2 ∘
          Set.codRestrict (fun p : X i => (Sum.inl ⟨0, p⟩ : (singleObj (X i)).pointed)) _
            hmem :=
      funext fun p => (hφ i t p).symm
    rw [h2]
    exact Topology.IsEmbedding.subtypeVal.comp ((simplexMap (w i) t).2.2.comp
      ((isEmbedding_inl_sigmaMk (X i)).codRestrict _ hmem))
  -- the assembled family of morphisms
  let F : stdSimplex ℝ (Fin (d.unop.len + 1)) → (ofFn X ⟶ ofFn Y) := fun t =>
    homOfEmbedding (X := ofFn X) (Y := ofFn Y) id
      ⟨Sigma.map id fun i => φ i t, Continuous.sigma_map fun i => hcontφ i t⟩ (fun _ => rfl)
      ((Topology.isEmbedding_sigmaMap (σ := fun i : Fin m => (X i : Type u))
        (τ := fun i : Fin m => (Y i : Type u)) (f₁ := id) (f₂ := fun i => φ i t)
        Function.injective_id).2 fun i => hembφ i t)
  have hcont : Continuous F := by
    refine continuous_hom_of (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
      (IsLocallyConstant.const _)
    refine ProdSumDom.continuous_prod_sum ?_ ?_
    · refine continuous_inl.comp (ProdSumDom.continuous_prod_sigma fun i => ?_)
      exact (continuous_sigmaMk (σ := fun i : Fin m => (Y i : Type u)) (i := i)).comp
        (hjoint i)
    · exact continuous_inr.comp continuous_snd
  refine ⟨⟨F, hcont⟩, fun t i => rfl, fun i t => ?_⟩
  refine Subtype.ext (Prod.ext (funext fun k => ?_) (ContinuousMap.ext fun x => ?_))
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    have h1 : (memberIncl (ofFn X) i ≫ F t ≫ memberHom (ofFn Y) i).1.1 0 = some 0 := by
      change (if i = i then some 0 else none) = some 0
      rw [if_pos rfl]
    exact h1.trans (hw i t 0).symm
  · rcases x with ⟨k, p⟩ | b
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      have h1 : (memberIncl (ofFn X) i ≫ F t ≫ memberHom (ofFn Y) i).1.2 (Sum.inl ⟨0, p⟩) =
          memberPt (ofFn Y) i i (φ i t p) := rfl
      exact (h1.trans (memberPt_self (ofFn Y) i (φ i t p))).trans (hφ i t p).symm
    · have h1 : (memberIncl (ofFn X) i ≫ F t ≫ memberHom (ofFn Y) i).1.2 (Sum.inr b) =
          Sum.inr PUnit.unit := rfl
      exact h1.trans (map_inr_eq_inr (simplexMap (w i) t) b).symm

/-- Let `X` and `Y` be two families of `m` manifolds.  Simplices `w i` of the mapping objects
from the one-member family of `X i` to the one-member family of `Y i`, all of whose morphisms
have the identity as index map, are induced by a simplex of the mapping object from the family
`X` to the family `Y` all of whose morphisms have the identity as index map. -/
theorem exists_sHom_of_members {m : ℕ} {d : SimplexCategoryᵒᵖ} (X Y : Fin m → Mfld.{u} n)
    (w : ∀ i, (sHom (singleObj (X i)) (singleObj (Y i))).obj d)
    (hw : ∀ i t j, Hom.index (simplexMap (w i) t) j = some j) :
    ∃ W : (sHom (ofFn X) (ofFn Y)).obj d,
      (∀ t i, Hom.index (simplexMap W t) i = some i) ∧
      ∀ i, CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl (ofFn X) i) d)
          (CoherentNerve.sComp W (CoherentNerve.constSimplex (memberHom (ofFn Y) i) d)) = w i :=
  let ⟨F, hF₁, hF₂⟩ := exists_continuousMap_of_members X Y w hw
  ⟨(TopCat.toSSetObjEquiv (TopCat.of (ofFn X ⟶ ofFn Y)) d).symm F,
    fun t i => by rw [simplexMap_toSSetObjEquiv_symm]; exact hF₁ t i,
    fun i => simplexMap_injective (ContinuousMap.ext fun t => by
      rw [simplexMap_sComp, simplexMap_sComp, simplexMap_constSimplex, simplexMap_constSimplex,
        simplexMap_toSSetObjEquiv_symm]
      exact hF₂ i t)⟩

end MfldOp.Fam

end FactorizationHomology
