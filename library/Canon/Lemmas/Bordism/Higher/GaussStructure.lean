import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Canon.Lemmas.Bordism.Higher.TautologicalBundle

/-!
# The Gauss structure of a family of embedded bordisms

A family of `n`-dimensional bordisms embedded in `ℝ^r × ℝ^d` has a Gauss map to the Grassmannian
of `n`-planes of `ℝ^(r+d)`, which sends a point to the vertical tangent plane at that point, and
the identity of that plane is an isomorphism from the vertical tangent bundle of the family onto
the pullback of the tautological bundle of `Canon.Lemmas.Bordism.Higher.TautologicalBundle`.  So
every simplex of the space of embedded bordisms underlies a structured simplex for the
tautological bundle: for this bundle, the case of the orthogonal group, a structure asks nothing
of the bordisms.

The Gauss map is continuous because the vertical tangent spaces form a closed family of planes of
constant dimension and the Grassmannian is compact.

## Main definitions

* `HigherBord.euclid r d`: the identification of `ℝ^r × ℝ^d` with the Euclidean space `ℝ^(r+d)`.
* `HigherBord.PBordSimplex.gauss σ`: the Gauss map of a simplex of embedded bordisms; it is
  continuous (`HigherBord.PBordSimplex.continuous_gauss`).
* `HigherBord.PBordSimplex.gaussStr σ`: the Gauss structure of `σ`; it is the only structure for
  the tautological bundle whose isomorphisms are the identity of the vertical tangent planes
  (`HigherBord.StrSimplex.eq_gaussStr`).
-/

open Bundle Filter Module Topology

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The identification of `ℝ^r × ℝ^d` with the Euclidean space `ℝ^(r+d)`, whose coordinates are
indexed by the disjoint union of the two index sets. -/
noncomputable def euclid (r d : ℕ) :
    ((Fin r → ℝ) × (Fin d → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin d) :=
  (((WithLp.linearEquiv 2 ℝ (Fin r ⊕ Fin d → ℝ)).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin d) ℝ ℝ)).symm).toContinuousLinearEquiv

/-- The vertical tangent plane of a family `M ⊆ ℝ^r × ℝ^d × |Δ^l|_e` at a point: the vertical
tangent space, seen as a subspace of the Euclidean space `ℝ^(r+d)`. -/
noncomputable def verticalPlane (M : Set (Total r d l)) (x : Total r d l) :
    Submodule ℝ (EuclideanSpace ℝ (Fin r ⊕ Fin d)) :=
  (verticalSpace M x).map ((euclid r d).toLinearEquiv : _ →ₗ[ℝ] _)

/-- A vector of the Euclidean space lies in the vertical tangent plane exactly when the pair of
its components is a vertical tangent vector. -/
theorem mem_verticalPlane_iff {M : Set (Total r d l)} {x : Total r d l}
    {w : EuclideanSpace ℝ (Fin r ⊕ Fin d)} :
    w ∈ verticalPlane M x ↔ (euclid r d).symm w ∈ verticalSpace M x := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa using hv
  · intro h
    exact ⟨_, h, by simp⟩

/-- The vertical tangent planes of a simplex of the space of `n`-dimensional embedded bordisms
have dimension `n`. -/
theorem PBordSimplex.finrank_verticalPlane (σ : PBordSimplex r n d k l) {x : Total r d l}
    (hx : x ∈ σ.M) : finrank ℝ (verticalPlane σ.M x) = n := by
  unfold verticalPlane
  rw [LinearEquiv.finrank_map_eq]
  exact σ.finrank_verticalSpace hx

/-- The Gauss map of a simplex of the space of `n`-dimensional bordisms embedded in `ℝ^r × ℝ^d`:
it sends a point of the family to the vertical tangent plane at that point, a point of the
Grassmannian of `n`-planes of `ℝ^(r+d)`. -/
noncomputable def PBordSimplex.gauss (σ : PBordSimplex r n d k l) (x : σ.M) :
    RealGrassmannian n (EuclideanSpace ℝ (Fin r ⊕ Fin d)) :=
  RealGrassmannian.ofSubmodule (verticalPlane σ.M x) (σ.finrank_verticalPlane x.2)

/-- The plane of the value of the Gauss map at a point is the vertical tangent plane there. -/
theorem PBordSimplex.toSubmodule_gauss (σ : PBordSimplex r n d k l) (x : σ.M) :
    (σ.gauss x).toSubmodule = verticalPlane σ.M x :=
  RealGrassmannian.toSubmodule_ofSubmodule _ _

/-- The Gauss map of a simplex of the space of embedded bordisms is continuous: a limit of
vertical tangent planes at points tending to `x` is a plane of the same dimension that lies in
the vertical tangent plane at `x`, since the vertical tangent spaces form a closed family, and
the Grassmannian is compact. -/
theorem PBordSimplex.continuous_gauss (σ : PBordSimplex r n d k l) : Continuous σ.gauss := by
  have : CompactSpace (RealGrassmannian n (EuclideanSpace ℝ (Fin r ⊕ Fin d))) :=
    isCompact_iff_compactSpace.mp (StarProjection.isCompact_setOf_finrank_range_eq n)
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_iff_ultrafilter]
  intro 𝒰 h𝒰
  obtain ⟨Q, -, hQ⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map σ.gauss) (by simp)
  have hQ' : Tendsto σ.gauss 𝒰 (𝓝 Q) := hQ
  suffices h : Q = σ.gauss x₀ by
    rw [← h]
    exact hQ'
  refine RealGrassmannian.eq_of_toSubmodule_le ?_
  rintro _ ⟨w, rfl⟩
  rw [σ.toSubmodule_gauss, mem_verticalPlane_iff]
  have h1 : Tendsto (fun y : σ.M => (σ.gauss y).1 w) 𝒰 (𝓝 (Q.1 w)) :=
    ((ContinuousLinearMap.apply ℝ _ w).continuous.comp
      continuous_subtype_val).continuousAt.tendsto.comp hQ'
  have h2 : Tendsto (fun y : σ.M => (euclid r d).symm ((σ.gauss y).1 w)) 𝒰
      (𝓝 ((euclid r d).symm (Q.1 w))) :=
    ((euclid r d).symm.continuous.tendsto _).comp h1
  have h3 : ∀ y : σ.M, (euclid r d).symm ((σ.gauss y).1 w) ∈ verticalSpace σ.M y := by
    intro y
    have hm := RealGrassmannian.val_apply_mem (σ.gauss y) w
    rwa [σ.toSubmodule_gauss, mem_verticalPlane_iff] at hm
  exact σ.mem_verticalSpace_of_tendsto x₀.2 (f := (𝒰 : Filter σ.M))
    (y := fun y : σ.M => (y : Total r d l))
    ((continuous_subtype_val.tendsto x₀).mono_left h𝒰)
    (Eventually.of_forall fun y => y.2) (Eventually.of_forall h3) h2

/-- The linear isomorphism from the vertical tangent space at a point of a simplex of embedded
bordisms onto the fibre of the tautological bundle over the value of the Gauss map: a vertical
tangent vector goes to itself, seen in the Euclidean space `ℝ^(r+d)`. -/
noncomputable def PBordSimplex.gaussTriv (σ : PBordSimplex r n d k l) (x : σ.M) :
    verticalSpace σ.M x ≃ₗ[ℝ]
      RealGrassmannian.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin d)) (σ.gauss x) :=
  ((euclid r d).toLinearEquiv.submoduleMap (verticalSpace σ.M x)).trans
    (LinearEquiv.ofEq _ _ (σ.toSubmodule_gauss x).symm)

/-- The Gauss structure of a simplex of the space of `n`-dimensional bordisms embedded in
`ℝ^r × ℝ^d`: a structure for the tautological bundle over the Grassmannian of `n`-planes of
`ℝ^(r+d)`.  Its map to the base is the Gauss map, which sends a point to the vertical tangent
plane at that point, and its isomorphism at a point is the identity of that plane. -/
noncomputable def PBordSimplex.gaussStr (σ : PBordSimplex r n d k l) :
    StrSimplex (EuclideanSpace ℝ (Fin n))
      (RealGrassmannian.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin d))) r n d k l :=
  StrSimplex.ofContinuous σ σ.gauss σ.continuous_gauss σ.gaussTriv <| by
    rw [RealGrassmannian.Tautological.continuous_iff]
    have h1 : Continuous fun p : verticalBundle σ.M => (⟨p.1.1, p.2.1⟩ : σ.M) :=
      Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
    have h2 : Continuous fun p : verticalBundle σ.M => euclid r d p.1.2 :=
      (euclid r d).continuous.comp (continuous_snd.comp continuous_subtype_val)
    exact (σ.continuous_gauss.comp h1).prodMk h2

/-- The Gauss structure is the only structure for the tautological bundle whose isomorphisms are
the identity of the vertical tangent planes: if every isomorphism of a structured simplex for the
tautological bundle sends a vertical tangent vector to itself, then the plane over a point
contains the vertical tangent plane there, hence is equal to it, and the structured simplex is
the Gauss structure of its underlying simplex. -/
theorem StrSimplex.eq_gaussStr
    (τ : StrSimplex (EuclideanSpace ℝ (Fin n))
      (RealGrassmannian.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin d))) r n d k l)
    (h : ∀ (x : τ.M) (v : verticalSpace τ.M x), (τ.triv x v).val = euclid r d v) :
    τ = τ.toPBordSimplex.gaussStr := by
  refine StrSimplex.ext_total rfl fun q hq hq' => ?_
  refine RealGrassmannian.Tautological.ext _ ?_ (h _ _)
  change τ.base ⟨q.1, hq.1⟩ = τ.toPBordSimplex.gauss ⟨q.1, hq'.1⟩
  refine (RealGrassmannian.eq_of_toSubmodule_le ?_).symm
  rw [PBordSimplex.toSubmodule_gauss]
  rintro _ ⟨v, hv, rfl⟩
  have hmem := (τ.triv ⟨q.1, hq.1⟩ ⟨v, hv⟩).val_mem
  rwa [h] at hmem

end HigherBord
