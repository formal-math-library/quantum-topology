import Canon.Lemmas.Cluster.QuantumDoubleRelabel
import Canon.Lemmas.QuantumTorus.FractionFieldRestrict

/-!
# The quantum torus algebra of a feed in that of its double

The generators `X k` of the double of a feed satisfy the relations of the generators of the feed.
So the skew field of the feed embeds in that of its double.  The quantum mutations of doubles
preserve the images and induce the quantum mutations of the quantum torus algebras.

## Main definitions and results

* `Cluster.IsQuantumDouble.xEmbedding f`: the embedding.
* `Cluster.IsQuantumDouble.exists_hom_mutationImage`: the quantum mutation is a morphism of `QTor*`,
  for all multipliers.
-/

noncomputable section

namespace Cluster.IsQuantumDouble

open Feed Feed.QuantumTorus LaurentPolynomial MulOpposite
open Skein Skein.QuantumTorus Skein.QuantumTorus.FractionField

section Embedding

variable {I : Type*} [Finite I]

/-- The exponents of the generators `X` among those of the double. -/
def xInclusion (I : Type*) : (I → ℤ) →+ (I ⊕ I → ℤ) where
  toFun c := Sum.elim 0 c
  map_zero' := by ext (j | j) <;> rfl
  map_add' c c' := by ext (j | j) <;> simp

omit [Finite I] in
/-- The exponents of the generator `X k` of the double. -/
theorem xInclusion_single [DecidableEq I] [DecidableEq (I ⊕ I)] (k : I) :
    xInclusion I (Pi.single k 1) = Pi.single (Sum.inr k) 1 := by
  ext (j | j) <;> simp [xInclusion, Pi.single_apply]

omit [Finite I] in
/-- The exponents of the double determine those of the generators `X`. -/
theorem xInclusion_injective : Function.Injective (xInclusion I) :=
  fun _ _ h => funext fun i => congrFun h (Sum.inr i)

/-- The exponents of the generators `X` carry the form of the feed. -/
theorem form_xInclusion (f : Feed I) (a b : I → ℤ) :
    (doubleFeed f).torusForm (xInclusion I a) (xInclusion I b) = f.torusForm a b := by
  classical
  have h : ((doubleFeed f).torusForm.comp (xInclusion I)).compl₂ (xInclusion I) = f.torusForm := by
    refine form_ext fun a b => ?_
    change (doubleFeed f).torusForm (xInclusion I _) (xInclusion I _) = _
    rw [xInclusion_single, xInclusion_single, IsQuantumDouble.torusForm_single,
      IsQuantumDouble.torusForm_single]
    exact scaledSkew_inr_inr f a b
  exact DFunLike.congr_fun (DFunLike.congr_fun h a) b

/-- The embedding of the skew field of a feed in that of its double. -/
def xEmbedding (f : Feed I) : f.SkewField →ₐ[ℚ[T;T⁻¹]] (doubleFeed f).SkewField :=
  mapLattice (xInclusion I) (form_xInclusion f) xInclusion_injective

/-- The embedding is injective. -/
theorem xEmbedding_injective (f : Feed I) : Function.Injective (xEmbedding f) :=
  mapLattice_injective _ _ _

/-- The embedding sends monomials to monomials. -/
theorem xEmbedding_e (f : Feed I) (a : I → ℤ) :
    xEmbedding f (toFractionField laurentRoot f.torusForm (e _ _ a)) =
      toFractionField laurentRoot (doubleFeed f).torusForm (e _ _ (xInclusion I a)) :=
  mapLattice_toFractionField_e _ _ _ _

/-- The embedding sends the generators to the generators. -/
theorem xEmbedding_X (f : Feed I) (k : I) : xEmbedding f (SkewField.X f k) = X f k := by
  classical
  exact (xEmbedding_e _ _).trans
    (congrArg (fun v => toFractionField _ _ (e _ _ v))
      (@xInclusion_single I _ (fun a b => Classical.propDecidable (a = b)) k))

/-- The embedding fixes `q ^ (1 / N)`. -/
theorem xEmbedding_qRoot (f : Feed I) :
    xEmbedding f (SkewField.qRoot f) = SkewField.qRoot (doubleFeed f) :=
  (xEmbedding f).commutes _

/-- The embedding commutes with the involutions. -/
theorem star_xEmbedding (f : Feed I) (x : f.SkewField) :
    SkewField.star (doubleFeed f) (xEmbedding f x) =
      op (xEmbedding f (SkewField.star f x).unop) := by
  have hT : SkewField.star (doubleFeed f)
      (xEmbedding f (algebraMap ℚ[T;T⁻¹] f.SkewField (T 1))) =
      op (xEmbedding f (algebraMap ℚ[T;T⁻¹] f.SkewField (T (-1)))) := by
    rw [AlgHom.commutes, AlgHom.commutes]
    exact @LaurentSkewField.antiHom_algebraMap_T (I ⊕ I) (Fintype.ofFinite _) laurentRoot
      (Matrix.of (scaledSkew (doubleFeed f))) _ _ _ 1
  exact @LaurentSkewField.antiHom_comm I (Fintype.ofFinite _) (Classical.decEq _)
    laurentRoot (Matrix.of (scaledSkew f)) _ _ _ (I ⊕ I) (Fintype.ofFinite _)
    (Classical.decEq _) laurentRoot (Matrix.of (scaledSkew (doubleFeed f))) _ _
    (scaledSkew_antisymm f) (xEmbedding f : f.SkewField →+* (doubleFeed f).SkewField)
    (fun k => (congrArg _ (xEmbedding_e f _)).trans
      ((antiHom_toFractionField_e _ _ _ _ _).trans (congrArg op (xEmbedding_e f _).symm))) hT x

end Embedding

section Mutation

open IsQuantumXVariety DivisionRing

/-- A homomorphism of division rings carries the right-hand sides of the quantum mutation formula
to those of the images. -/
theorem map_mutationImage {I : Type*} [Finite I] (f : Feed I) {D D' : Type*} [DivisionRing D]
    [DivisionRing D'] (ψ : D →+* D') (t : D) (x : I → D) (k j : I) :
    ψ (mutationImage f t x k j) = mutationImage f (ψ t) (fun i => ψ (x i)) k j := by
  unfold mutationImage mutationFactor
  split_ifs
  · rw [map_inv₀]
  · simp only [map_mul, map_list_prod, List.map_map]
    refine congrArg (ψ (x j) * List.prod ·) (List.map_congr_left fun a _ => ?_)
    simp only [Function.comp_apply, map_zpow₀, map_add, map_one, map_mul, map_pow]

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- The quantum mutation of the double has the values of the formula on the images of the
generators. -/
theorem relabelMutation_xEmbedding_X (f : Feed I) (g : Feed J) (k : I) (μ : I ≃ J)
    (hd : ∀ a, g.d (μ a) = f.d a) (hε : ∀ a b, g.ε (μ a) (μ b) = matrixMutation id f.ε k a b)
    (j : I) :
    relabelMutation f g k μ hd hε (xEmbedding g (SkewField.X g (μ j))) =
      xEmbedding f (mutationImage f (SkewField.qRoot f) (SkewField.X f) k j) := by
  rw [xEmbedding_X, relabelMutation_X]
  have h := map_mutationImage f (xEmbedding f : f.SkewField →+* (doubleFeed f).SkewField)
    (SkewField.qRoot f) (SkewField.X f) k j
  simp only [RingHom.coe_coe, xEmbedding_X, xEmbedding_qRoot] at h
  exact h.symm

/-- The quantum mutation of the double preserves the images of the quantum torus algebras. -/
theorem relabelMutation_xEmbedding_mem (f : Feed I) (g : Feed J) (k : I) (μ : I ≃ J)
    (hd : ∀ a, g.d (μ a) = f.d a) (hε : ∀ a b, g.ε (μ a) (μ b) = matrixMutation id f.ε k a b)
    (y : g.SkewField) :
    relabelMutation f g k μ hd hε (xEmbedding g y) ∈ (xEmbedding f).range := by
  refine map_mem_range_of_closure (xEmbedding f)
    ((relabelMutation f g k μ hd hε).toAlgHom.comp (xEmbedding g))
    (Set.range (Pi.basisFun ℤ J)) ?_ ?_ y
  · rw [← Submodule.span_int_eq_addSubgroupClosure, (Pi.basisFun ℤ J).span_eq]
    rfl
  · rintro _ ⟨j, rfl⟩
    obtain ⟨j, rfl⟩ := μ.surjective j
    classical
    rw [Pi.basisFun_apply]
    exact ⟨_, (relabelMutation_xEmbedding_X f g k μ hd hε j).symm⟩

/-- The factors of the quantum mutation formula are subtraction-free. -/
theorem mutationFactor_mem {D : Type*} [DivisionRing D] {s : Set D} {q x : D}
    (h1 : (1 : D) ∈ subtractionFreeClosure s) (hq : ∀ n : ℕ, q ^ n ∈ subtractionFreeClosure s)
    (hx : x ∈ subtractionFreeClosure s) (e : ℤ) :
    mutationFactor q x e ∈ subtractionFreeClosure s := by
  refine list_prod_mem_subtractionFreeClosure h1 fun y hy => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
  rcases lt_trichotomy e 0 with h | rfl | h
  · rw [Int.sign_eq_neg_one_of_neg h, neg_neg, zpow_one, zpow_one]
    exact add_mem_subtractionFreeClosure h1 (mul_mem_subtractionFreeClosure (hq _) hx)
  · simp at ha
  · rw [Int.sign_eq_one_of_pos h, zpow_neg_one, zpow_neg_one]
    exact inv_mem_subtractionFreeClosure (add_mem_subtractionFreeClosure h1
      (mul_mem_subtractionFreeClosure (hq _) (inv_mem_subtractionFreeClosure hx)))

omit [DecidableEq I] in
/-- The right-hand sides of the quantum mutation formula are subtraction-free. -/
theorem mutationImage_mem (f : Feed I) (k j : I) :
    mutationImage f (SkewField.qRoot f) (SkewField.X f) k j ∈ SkewField.subtractionFree f := by
  have hX : ∀ i, SkewField.X f i ∈ SkewField.subtractionFree f := fun i =>
    subset_subtractionFreeClosure (Or.inl ⟨i, rfl⟩)
  have hq : SkewField.qRoot f ∈ SkewField.subtractionFree f :=
    subset_subtractionFreeClosure (Or.inr rfl)
  have h0 : SkewField.qRoot f ≠ 0 := LaurentSkewField.algebraMap_T_ne_zero 1
  unfold mutationImage
  split_ifs
  · exact inv_mem_subtractionFreeClosure (hX k)
  · refine mul_mem_subtractionFreeClosure (hX j) (mutationFactor_mem
      (one_mem_subtractionFreeClosure hq h0) (fun n => ?_) (hX k) _)
    rw [← pow_mul, ← zpow_natCast]
    exact zpow_mem_subtractionFreeClosure hq h0 _

end Mutation

/-- **The quantum mutation is a morphism of `QTor*`**, for all multipliers.  It is induced by that
of the double. -/
theorem exists_hom_mutationImage {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (f : Feed I)
    (g : Feed J) (k : I) (μ : I ≃ J) (hd : ∀ a, g.d (μ a) = f.d a)
    (hε : ∀ a b, g.ε (μ a) (μ b) = matrixMutation id f.ε k a b) :
    ∃ φ : QuantumTorusCat.of g ⟶ QuantumTorusCat.of f,
      TorusHom.toRingHom φ (SkewField.qRoot g) = SkewField.qRoot f ∧
        (∀ j, TorusHom.toRingHom φ (SkewField.X g (μ j)) =
          IsQuantumXVariety.mutationImage f (SkewField.qRoot f) (SkewField.X f) k j) ∧
        ∀ y, xEmbedding f (TorusHom.toRingHom φ y) =
          relabelMutation f g k μ hd hε (xEmbedding g y) := by
  let φ : g.SkewField →ₐ[ℚ[T;T⁻¹]] f.SkewField := AlgHom.restrictAlong (xEmbedding g)
    (xEmbedding f) (xEmbedding_injective f) (relabelMutation f g k μ hd hε : _ →ₐ[ℚ[T;T⁻¹]] _)
    (relabelMutation_xEmbedding_mem f g k μ hd hε)
  have hφ : ∀ y, xEmbedding f (φ y) = relabelMutation f g k μ hd hε (xEmbedding g y) :=
    AlgHom.restrictAlong_spec _ _ _ _ _
  have hX : ∀ j, φ (SkewField.X g (μ j)) =
      IsQuantumXVariety.mutationImage f (SkewField.qRoot f) (SkewField.X f) k j := fun j =>
    xEmbedding_injective f ((hφ _).trans (relabelMutation_xEmbedding_X f g k μ hd hε j))
  have hq : φ (SkewField.qRoot g) = SkewField.qRoot f := φ.commutes _
  have hstar : ∀ y, SkewField.star f (φ y) = op (φ (SkewField.star g y).unop) := fun y => by
    refine unop_injective (xEmbedding_injective f (op_injective ?_))
    rw [← star_xEmbedding, hφ, star_relabelMutation, star_xEmbedding, unop_op, unop_op, hφ]
  refine ⟨⟨φ, hstar, ?_⟩, hq, hX, hφ⟩
  refine DivisionRing.mapsTo_subtractionFreeClosure (φ : g.SkewField →+* f.SkewField) ?_
  rintro _ (⟨j, rfl⟩ | rfl)
  · obtain ⟨j, rfl⟩ := μ.surjective j
    exact (hX j).symm ▸ mutationImage_mem f k j
  · exact hq.symm ▸ DivisionRing.subset_subtractionFreeClosure (Or.inr rfl)

end Cluster.IsQuantumDouble
