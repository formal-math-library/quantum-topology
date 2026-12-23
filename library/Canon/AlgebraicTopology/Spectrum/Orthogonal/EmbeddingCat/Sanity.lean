import Canon.AlgebraicTopology.Spectrum.Orthogonal.EmbeddingCat
import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeAction

/-!
# Tests for the category `O`

There is an object in every dimension, the morphisms from the zero space to the line form the
circle `S¹` with its topology, a space of larger dimension has only the base point as a morphism
to a smaller one, and a vector followed by an isometry is the rotated vector. Every object is
isomorphic to a standard Euclidean space, the endomorphisms of `V` are `O(V)₊` as a space, and a
vector of the line followed by the inclusion with an orthogonal vector is their sum.
-/

noncomputable section

open CategoryTheory Module
open scoped OnePoint

namespace OrthogonalEmbeddingCat.Sanity

/-- There is an object of every dimension, zero included. -/
theorem exists_object_of_dim (n : ℕ) :
    ∃ V : OrthogonalEmbeddingCat.{0}, finrank ℝ V.as.carrier = n :=
  ⟨⟨⟨EuclideanSpace ℝ (Fin n)⟩⟩, by simp⟩

/-- With no embedding `V → W`, the base point is the only morphism `V ⟶ W`. -/
theorem subsingleton_hom_of_finrank_lt (V W : OrthogonalEmbeddingCat.{0})
    (h : finrank ℝ W.as.carrier < finrank ℝ V.as.carrier) : Subsingleton (V ⟶ W) := by
  have : IsEmpty (OrthogonalComplementBundle V.as.carrier W.as.carrier) := ⟨fun p =>
    absurd (LinearMap.finrank_le_finrank_of_injective
      (⟨p.1.1.toLinearMap, p.2.1⟩ : V.as.carrier →ₗᵢ[ℝ] W.as.carrier).injective) (not_le.2 h)⟩
  exact inferInstanceAs (Subsingleton (Option (OrthogonalComplementBundle V.as.carrier W.as.carrier)))

/-- The morphisms from the zero space to the line form `S¹`, as a space. -/
theorem hom_zero_line_homeomorph :
    Nonempty (((OrthogonalEmbeddingCat.mk ⟨PUnit.{1}⟩ : OrthogonalEmbeddingCat.{0}) ⟶
      OrthogonalEmbeddingCat.mk ⟨ℝ⟩) ≃ₜ OnePoint ℝ) := by
  let e : OrthogonalComplementBundle PUnit.{1} ℝ ≃ₜ ℝ :=
    { toFun := fun p => p.1.2
      invFun := fun v => ⟨(0, v), fun x => by simp [Subsingleton.elim x 0], fun _ => by simp⟩
      left_inv := fun p => Subtype.ext (Prod.ext
        (ContinuousLinearMap.ext fun x => by
          rw [Subsingleton.elim x 0, map_zero, map_zero]) rfl)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _ }
  exact ⟨e.onePointCongr⟩

/-- A vector, seen as a morphism from the zero space, followed by an isometry is the rotated
vector. -/
theorem vector_comp_isometry {V W : OrthogonalEmbeddingCat.{0}}
    (e : V.as.carrier ≃ₗᵢ[ℝ] W.as.carrier) (v : V.as.carrier) :
    (show (OrthogonalEmbeddingCat.mk ⟨PUnit.{1}⟩ : OrthogonalEmbeddingCat.{0}) ⟶ V from
        OnePoint.some ⟨(0, v), fun x => by simp [Subsingleton.elim x 0], fun _ => by simp⟩) ≫
      (show V ⟶ W from OnePoint.some
        ⟨(e.toContinuousLinearEquiv.toContinuousLinearMap, 0), e.norm_map,
          fun _ => inner_zero_right _⟩) =
      OnePoint.some ⟨(0, e v), fun x => by simp [Subsingleton.elim x 0], fun _ => by simp⟩ :=
  congrArg OnePoint.some (Subtype.ext (Prod.ext
    (ContinuousLinearMap.ext fun _ => by simp) (add_zero _)))

/-- `(A, 0) ↦ A`: the endomorphisms of `V` are its isometries and the base point, as a space. -/
theorem end_homeomorph (V : OrthogonalEmbeddingCat.{0}) :
    Nonempty ((V ⟶ V) ≃ₜ
      OnePoint {φ : V.as.carrier →L[ℝ] V.as.carrier // ∀ v, ‖φ v‖ = ‖v‖}) := by
  let e : OrthogonalComplementBundle V.as.carrier V.as.carrier ≃ₜ
      {φ : V.as.carrier →L[ℝ] V.as.carrier // ∀ v, ‖φ v‖ = ‖v‖} :=
    { toFun := fun p => ⟨p.1.1, p.2.1⟩
      invFun := fun φ => ⟨(φ.1, 0), φ.2, fun _ => inner_zero_right _⟩
      left_inv := fun p => by
        obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective
          (f := p.1.1.toLinearMap)).1
            (⟨p.1.1.toLinearMap, p.2.1⟩ : V.as.carrier →ₗᵢ[ℝ] V.as.carrier).injective p.1.2
        refine Subtype.ext (Prod.ext rfl (Eq.symm ?_))
        have h := p.2.2 v
        change p.1.1 v = p.1.2 at hv
        rw [hv] at h
        exact inner_self_eq_zero.1 h
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _ }
  exact ⟨e.onePointCongr⟩

/-- The finite morphism of an isometric isomorphism. -/
def ofIsometry {V W : OrthogonalEmbeddingCat.{0}} (e : V.as.carrier ≃ₗᵢ[ℝ] W.as.carrier) :
    V ⟶ W :=
  OnePoint.some ⟨(e.toContinuousLinearEquiv.toContinuousLinearMap, 0), e.norm_map,
    fun _ => inner_zero_right _⟩

/-- Isometries compose as such. -/
theorem ofIsometry_comp {U V W : OrthogonalEmbeddingCat.{0}}
    (e : U.as.carrier ≃ₗᵢ[ℝ] V.as.carrier) (f : V.as.carrier ≃ₗᵢ[ℝ] W.as.carrier) :
    ofIsometry e ≫ ofIsometry f = ofIsometry (e.trans f) :=
  congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun _ => rfl)
    ((add_zero _).trans (map_zero _))))

/-- The identity isometry is the identity morphism. -/
theorem ofIsometry_refl (V : OrthogonalEmbeddingCat.{0}) :
    ofIsometry (LinearIsometryEquiv.refl ℝ V.as.carrier) = 𝟙 V :=
  congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun _ => rfl) rfl))

/-- Every object is isomorphic to a standard Euclidean space. -/
theorem exists_iso_euclidean (V : OrthogonalEmbeddingCat.{0}) :
    ∃ n, Nonempty (V ≅ OrthogonalEmbeddingCat.mk ⟨EuclideanSpace ℝ (Fin n)⟩) := by
  refine ⟨finrank ℝ V.as.carrier, ⟨?_⟩⟩
  let e : V.as.carrier ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V.as.carrier)) :=
    (stdOrthonormalBasis ℝ V.as.carrier).repr
  exact
    { hom := ofIsometry (W := OrthogonalEmbeddingCat.mk ⟨EuclideanSpace ℝ (Fin _)⟩) e
      inv := ofIsometry (V := OrthogonalEmbeddingCat.mk ⟨EuclideanSpace ℝ (Fin _)⟩) e.symm
      hom_inv_id := by rw [ofIsometry_comp, LinearIsometryEquiv.self_trans_symm, ofIsometry_refl]
      inv_hom_id := by rw [ofIsometry_comp, LinearIsometryEquiv.symm_trans_self, ofIsometry_refl] }

/-- The base point absorbs composition on either side. -/
theorem comp_infty {U V W : OrthogonalEmbeddingCat.{0}} (f : U ⟶ V) (g : V ⟶ W) :
    f ≫ (show V ⟶ W from OnePoint.infty) = (show U ⟶ W from OnePoint.infty) ∧
      (show U ⟶ V from OnePoint.infty) ≫ g = (show U ⟶ W from OnePoint.infty) := by
  constructor
  · induction f using OnePoint.rec <;> rfl
  · rfl

/-- The inclusion of the first coordinate axis, as a continuous linear map. -/
def axis : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)

/-- A vector `a` of the line, followed by the inclusion as first axis with the orthogonal vector
`b` on the second, is `(a, b)`. -/
theorem vector_comp_axis (a b : ℝ) :
    ∃ (hb : (∀ t, ‖axis t‖ = ‖t‖) ∧ ∀ t, inner ℝ (axis t) (EuclideanSpace.single 1 b) = 0),
      (show (OrthogonalEmbeddingCat.mk ⟨PUnit.{1}⟩ : OrthogonalEmbeddingCat.{0}) ⟶
          OrthogonalEmbeddingCat.mk ⟨ℝ⟩ from
        OnePoint.some ⟨(0, a), fun x => by simp [Subsingleton.elim x 0], fun _ => by simp⟩) ≫
      (show OrthogonalEmbeddingCat.mk ⟨ℝ⟩ ⟶
          OrthogonalEmbeddingCat.mk ⟨EuclideanSpace ℝ (Fin 2)⟩ from
        OnePoint.some ⟨(axis, EuclideanSpace.single 1 b), hb⟩) =
      OnePoint.some ⟨(0, WithLp.toLp 2 ![a, b]), fun x => by simp [Subsingleton.elim x 0],
        fun _ => by simp⟩ := by
  refine ⟨⟨fun t => by simp [axis, norm_smul],
    fun t => by simp [axis, inner_smul_left, EuclideanSpace.inner_single_left]⟩, ?_⟩
  refine congrArg OnePoint.some (Subtype.ext (Prod.ext
    (ContinuousLinearMap.ext fun x => by simp) ?_))
  change axis a + EuclideanSpace.single 1 b = WithLp.toLp 2 ![a, b]
  ext i
  fin_cases i <;> simp [axis]

/-- Composition is continuous on the product of the morphism spaces. -/
theorem continuous_category_comp (U V W : OrthogonalEmbeddingCat.{0}) :
    Continuous fun p : (U ⟶ V) × (V ⟶ W) => p.1 ≫ p.2 :=
  OrthogonalEmbeddingSpace.continuous_comp' U.as.carrier V.as.carrier W.as.carrier

end OrthogonalEmbeddingCat.Sanity

end
