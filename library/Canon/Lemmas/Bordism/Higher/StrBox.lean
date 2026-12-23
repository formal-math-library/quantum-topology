import Canon.Bordism.Higher.StrSimplex
import Canon.Lemmas.Bordism.Higher.StrSimplex
import Canon.Lemmas.Bordism.Higher.Box
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Dimensions of vertical tangent spaces, and structured boxes

The vertical tangent spaces of an `l`-simplex of the space of `n`-dimensional embedded bordisms
have dimension `n`, so that a tangential structure on it forces the fibres of the bundle over its
image to have dimension `n`.  At the points of a family of boxes they are the whole space, and a
constant linear map from them to one fibre of a bundle is continuous: this is what frames the
boxes, which serve as examples of structured bordisms.
-/

open Bundle

open scoped Topology

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The directions of the extended simplex `|Δ^l|_e` form a space of dimension `l`. -/
theorem finrank_simplexDirection_eq (l : ℕ) : Module.finrank ℝ (simplexDirection l) = l := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (∑ i : Fin (l + 1), (LinearMap.proj i : (Fin (l + 1) → ℝ) →ₗ[ℝ] ℝ))
  have hr : LinearMap.range
      (∑ i : Fin (l + 1), (LinearMap.proj i : (Fin (l + 1) → ℝ) →ₗ[ℝ] ℝ)) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    refine ⟨Pi.single 0 c, ?_⟩
    simp [LinearMap.sum_apply]
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  unfold simplexDirection
  omega

/-- The vertical tangent spaces of an `l`-simplex of the space of `n`-dimensional embedded
bordisms have dimension `n`: the family is a submanifold of dimension `n + l` that is submersed
onto the `l`-dimensional extended simplex. -/
theorem PBordSimplex.finrank_verticalSpace (σ : PBordSimplex r n d k l) {x : Total r d l}
    (hx : x ∈ σ.M) :
    Module.finrank ℝ (verticalSpace σ.M x) = n := by
  have hx' : x.toAmbient ∈ Total.toAmbient '' σ.M := ⟨x, hx, rfl⟩
  obtain ⟨⟨c, F, hc, hF⟩, hrange⟩ :=
    (isSubmersiveOnAt_iff_map_tangentSpace hx').1 (σ.submersion x hx)
  have hfin : Module.finrank ℝ (tangentSpace (Total.toAmbient '' σ.M) x.toAmbient) = n + l := by
    rw [tangentSpace_eq_ker hF hx']
    have h1 := hF.finrank_ker_add
    rw [finrank_ambient] at h1 hc
    omega
  have hker : Module.finrank ℝ (verticalSpace σ.M x) =
      Module.finrank ℝ ((LinearMap.ker (simplexProj r d l) ⊓
        tangentSpace (Total.toAmbient '' σ.M) x.toAmbient : Submodule ℝ (Ambient r d l))) := by
    have hinj : Function.Injective
        (LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)) :
          (Fin r → ℝ) × (Fin d → ℝ) →ₗ[ℝ] Ambient r d l) := by
      intro a b hab
      have h := Prod.ext_iff.1 hab
      exact Prod.ext h.1 (Prod.ext_iff.1 h.2).1
    have hrg : LinearMap.range
        (LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)) :
          (Fin r → ℝ) × (Fin d → ℝ) →ₗ[ℝ] Ambient r d l) = LinearMap.ker (simplexProj r d l) := by
      ext e
      constructor
      · rintro ⟨a, rfl⟩
        rfl
      · intro he
        have he' : e.2.2 = 0 := he
        exact ⟨(e.1, e.2.1), Prod.ext rfl (Prod.ext rfl he'.symm)⟩
    rw [← hrg, ← Submodule.map_comap_eq]
    exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker
    ((simplexProj r d l).domRestrict (tangentSpace (Total.toAmbient '' σ.M) x.toAmbient))
  have hr' : Module.finrank ℝ (LinearMap.range ((simplexProj r d l).domRestrict
      (tangentSpace (Total.toAmbient '' σ.M) x.toAmbient))) = l := by
    rw [LinearMap.range_domRestrict, hrange]
    exact finrank_simplexDirection_eq l
  have hk' : Module.finrank ℝ (LinearMap.ker ((simplexProj r d l).domRestrict
      (tangentSpace (Total.toAmbient '' σ.M) x.toAmbient))) =
      Module.finrank ℝ ((LinearMap.ker (simplexProj r d l) ⊓
        tangentSpace (Total.toAmbient '' σ.M) x.toAmbient : Submodule ℝ (Ambient r d l))) := by
    have hcomm : (LinearMap.ker (simplexProj r d l) ⊓
        tangentSpace (Total.toAmbient '' σ.M) x.toAmbient : Submodule ℝ (Ambient r d l)) =
        tangentSpace (Total.toAmbient '' σ.M) x.toAmbient ⊓ LinearMap.ker (simplexProj r d l) :=
      inf_comm _ _
    rw [LinearMap.ker_domRestrict, hcomm, ← Submodule.map_comap_subtype]
    exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
  rw [hker, ← hk']
  omega

/-- At each of its points, the vertical tangent space of the family of boxes times `ℝ^r` is the
whole of `ℝ^r × ℝ^d`. -/
theorem verticalSpace_box (I : ∀ i : Fin d, IntSimplex (k i) l)
    (x : Total r d l) (hx : x.2 ∈ boxFamily I) :
    verticalSpace (Prod.snd ⁻¹' boxFamily I : Set (Total r d l)) x = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hmem : x.toAmbient ∈ Total.toAmbient '' (Prod.snd ⁻¹' boxFamily I : Set (Total r d l)) :=
    ⟨x, hx, rfl⟩
  change _ ∈ tangentSpace _ _
  rw [tangentSpace_eq_ker (isLocalEquation_box I x hx) hmem, fderiv_simplexSum_sub]
  exact (Ambient.simplexSum_eq_zero_iff _).2 (by
    rw [mem_simplexDirection]
    simp)

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The fibre of the bundle over the image of a point of a structured simplex has the dimension
of the bordisms: it is isomorphic to the vertical tangent space at that point. -/
theorem StrSimplex.finrank_fibre (σ : StrSimplex F E r n d k l) (x : σ.M) :
    Module.finrank ℝ (E (σ.base x)) = n := by
  rw [← (σ.triv x).finrank_eq]
  exact σ.toPBordSimplex.finrank_verticalSpace x.2

omit [NormedSpace ℝ F] [VectorBundle ℝ F E] in
/-- A constant linear map from the vertical tangent spaces of the family of boxes to one fibre
of a fibre bundle, whose fibres are topological vector spaces, is continuous on the vertical
tangent bundle. -/
theorem continuous_box_triv [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
    {n l : ℕ} {k : Fin n → ℕ} (I : ∀ i : Fin n, IntSimplex (k i) l)
    (x : X) (e : ((Fin 0 → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] E x) :
    Continuous fun p : verticalBundle (PBordSimplex.box I).M =>
      TotalSpace.mk' F x
        (((LinearEquiv.ofTop _ (verticalSpace_box I p.1.1 p.2.1)).trans e) ⟨p.1.2, p.2.2⟩) := by
  have he : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  exact (FiberBundle.continuous_totalSpaceMk F E x).comp
    (he.comp (continuous_snd.comp continuous_subtype_val))

end HigherBord
