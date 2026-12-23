import Canon.Geometry.Manifold.SubmanifoldTubularNeighborhood
import Canon.Geometry.Manifold.QuotientNormalBundle.Sanity
import Canon.Lemmas.Manifold.NormalBundlePoint
import Canon.Lemmas.Manifold.VectorBundleProjSubmersion
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen
import Canon.Lemmas.Manifold.PointTubularMaps
import Canon.Lemmas.Manifold.SphereRadialMap
import Canon.Lemmas.Manifold.NormalBundleSlice
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Tests for tubular neighbourhoods

* A manifold `M`, with or without boundary, is a submanifold of itself with zero normal bundle,
  and the projection of that bundle is its one tubular neighbourhood.
* If `V` has a tubular neighbourhood in `M`, the inclusion of `V` is a topological embedding, and
  the image of the tubular neighbourhood contains `V`. With or without boundary, the fibres over
  the boundary of `V` are exactly those that go into the boundary of `M`, and the image is a
  neighbourhood of the image of every point over the interior of `V`; so it is open when `V`
  has no boundary, as it must when `M` has none.
* The normal bundle of a point `c` is the tangent space `T_cM`, and the tubular neighbourhoods
  of `c` are the smooth embeddings `g : T_cM → M` with `g 0 = c`, smooth embeddings being
  topological embeddings that are smooth with differential onto at each point. So the
  translation by `a` is a tubular neighbourhood of the point `a` of a vector space and of no
  other point, and the inverse of the stereographic projection from `-v` is a tubular
  neighbourhood of the point `v` of a sphere.
* The unit sphere `Sᵏ` in `ℝᵏ⁺¹`, a compact submanifold of codimension one: its normal bundle
  is the product `Sᵏ × ℝ`, and `[x, w] ↦ exp ⟨x, w⟩ • x` is a tubular neighbourhood, with image
  the complement of the origin.
* A submanifold with boundary, of positive codimension: the slice `B × {c}` of a product
  `B × N`, where `B` may have a boundary. Its tangent spaces are the `T_bB`, so it crosses the
  boundary of `B × N`; the fibre of its normal bundle is `T_cN` and the total space is the
  manifold `B × T_cN`. Its tubular neighbourhoods are exactly the smooth embeddings
  `φ : B × T_cN → B × N` with `φ(b, 0) = (b, c)` that send `∂B × T_cN` into the boundary of
  `B × N`: the notion of the source, for a normal bundle whose total space is a manifold with
  boundary.
* The source's compact case: in the compact manifold `[0, 1] × Sⁿ`, an annulus for `n = 1`, the
  compact arc `[0, 1] × {v}` has the tubular neighbourhood `(t, [u, w]) ↦ (t, σ w)`, `σ` the
  inverse of the stereographic projection from `-v`; exactly its fibres over the end points `0`
  and `1` go into the boundary `{0, 1} × Sⁿ`, and its image, the complement of the arc
  `[0, 1] × {-v}`, is open.
* Failures: the cube on the line is a smooth topological embedding fixing `0` that is not an
  immersion; `z ↦ exp z - 1` on the plane is an immersion fixing `0` that is not injective; the
  inclusion of `[0, 1]` in the line sends boundary points to interior points.
-/

namespace Manifold.IsTubularNeighborhoodTests

open Bundle Set
open scoped Manifold ContDiff Topology

section Identity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- `M` as a submanifold of itself: the tangent subbundle is all of `TM`, so the fibres of the
normal bundle are zero. -/
theorem quotientNormalBundle_id_fst (x : M) :
    (quotientNormalBundle I I ⇑(ContMDiffMap.id : C^∞⟮I, M; I, M⟯)).1 x = ⊤ := by
  change LinearMap.range (mfderiv I I (id : M → M) x).toLinearMap = ⊤
  rw [mfderiv_id]
  exact LinearMap.range_id

/-- Every point of the normal bundle of `M` in itself lies on the zero section. -/
theorem eq_mk_zero_id
    (p : quotientNormalBundle.Space I ⇑(ContMDiffMap.id : C^∞⟮I, M; I, M⟯)
      (quotientNormalBundle I I ⇑(ContMDiffMap.id : C^∞⟮I, M; I, M⟯)).1) :
    p = quotientNormalBundle.mk I ⇑(ContMDiffMap.id : C^∞⟮I, M; I, M⟯)
      (quotientNormalBundle I I ⇑(ContMDiffMap.id : C^∞⟮I, M; I, M⟯)).1 p.1 0 := by
  obtain ⟨x, v⟩ := p
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine Sigma.ext rfl (heq_of_eq ?_)
  refine (Submodule.Quotient.eq _).2 ?_
  exact (SetLike.ext_iff.1 (quotientNormalBundle_id_fst I M x) (w - 0)).2 trivial

/-- `M` is a submanifold of itself, of codimension zero, and the projection of its normal bundle,
whose total space is `M`, is a tubular neighbourhood; `M` may have a boundary. -/
theorem isTubularNeighborhood_id :
    IsTubularNeighborhood I I (ContMDiffMap.id : C^∞⟮I, M; I, M⟯)
      (quotientNormalBundle I I ⇑(ContMDiffMap.id : C^∞⟮I, M; I, M⟯)).2 where
  isEmbedding := by
    let e : quotientNormalBundle.Space I ⇑(ContMDiffMap.id : C^∞⟮I, M; I, M⟯)
        (quotientNormalBundle I I ⇑(ContMDiffMap.id : C^∞⟮I, M; I, M⟯)).1 ≃ₜ M :=
      { toFun := (quotientNormalBundle I I ⇑(ContMDiffMap.id : C^∞⟮I, M; I, M⟯)).2
        invFun := fun x => quotientNormalBundle.mk I ⇑(ContMDiffMap.id : C^∞⟮I, M; I, M⟯)
          (quotientNormalBundle I I ⇑(ContMDiffMap.id : C^∞⟮I, M; I, M⟯)).1 x 0
        left_inv := fun p => (eq_mk_zero_id I M p).symm
        right_inv := fun x => rfl
        continuous_toFun :=
          (quotientNormalBundle I I ⇑(ContMDiffMap.id : C^∞⟮I, M; I, M⟯)).2.continuous
        continuous_invFun := by
          have h : Continuous (quotientNormalBundle.ofPullback I
              ⇑(ContMDiffMap.id : C^∞⟮I, M; I, M⟯)
              (quotientNormalBundle I I ⇑(ContMDiffMap.id : C^∞⟮I, M; I, M⟯)).1) :=
            continuous_coinduced_rng
          exact h.comp (contMDiff_zeroSection ℝ
            (⇑(ContMDiffMap.id : C^∞⟮I, M; I, M⟯) *ᵖ (TangentSpace I : M → Type _))
            (IB := I) (n := ∞)).continuous }
    exact e.isEmbedding
  contMDiff := contMDiff_proj
    (⇑(ContMDiffMap.id : C^∞⟮I, M; I, M⟯) *ᵖ (TangentSpace I : M → Type _))
  surjective_mfderiv := fun p => surjective_mfderiv_totalSpaceProj I E
    (⇑(ContMDiffMap.id : C^∞⟮I, M; I, M⟯) *ᵖ (TangentSpace I : M → Type _)) p
  map_zero := fun x => rfl
  map_boundary := fun p hp => hp

/-- The tubular neighbourhood of `M` in itself is unique. -/
theorem eq_of_isTubularNeighborhood_id
    (f : quotientNormalBundle.Space I ⇑(ContMDiffMap.id : C^∞⟮I, M; I, M⟯)
      (quotientNormalBundle I I ⇑(ContMDiffMap.id : C^∞⟮I, M; I, M⟯)).1 → M)
    (hf : IsTubularNeighborhood I I (ContMDiffMap.id : C^∞⟮I, M; I, M⟯) f) :
    f = (quotientNormalBundle I I ⇑(ContMDiffMap.id : C^∞⟮I, M; I, M⟯)).2 := by
  funext p
  rw [eq_mk_zero_id I M p, hf.map_zero]
  rfl

end Identity

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {V : Type*} [TopologicalSpace V] [ChartedSpace H V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold J ∞ M]

/-- If `V` has a tubular neighbourhood in `M`, then `i : V → M` is a topological embedding: the
zero section embeds `V` in the normal bundle. -/
theorem isEmbedding_of_isTubularNeighborhood (i : C^∞⟮I, V; J, M⟯)
    (f : quotientNormalBundle.Space J i (quotientNormalBundle I J i).1 → M)
    (hf : IsTubularNeighborhood I J i f) : Topology.IsEmbedding i := by
  have hq : Continuous (quotientNormalBundle.ofPullback J i (quotientNormalBundle I J i).1) :=
    continuous_coinduced_rng
  have hs : Continuous (fun x : V =>
      quotientNormalBundle.mk J i (quotientNormalBundle I J i).1 x 0) :=
    hq.comp (contMDiff_zeroSection ℝ (⇑i *ᵖ (TangentSpace J : M → Type _))
      (IB := I) (n := ∞)).continuous
  have hleft : Function.LeftInverse (quotientNormalBundle I J i).2
      (fun x : V => quotientNormalBundle.mk J i (quotientNormalBundle I J i).1 x 0) :=
    fun x => rfl
  have hemb := hf.isEmbedding.comp
    (hleft.isEmbedding (quotientNormalBundle I J i).2.continuous hs)
  have heq : f ∘ (fun x : V => quotientNormalBundle.mk J i (quotientNormalBundle I J i).1 x 0) =
      i := funext hf.map_zero
  rwa [heq] at hemb

/-- The image `U = f(ν(i))` of a tubular neighbourhood contains `V`. -/
theorem range_subset_range_of_isTubularNeighborhood (i : C^∞⟮I, V; J, M⟯)
    (f : quotientNormalBundle.Space J i (quotientNormalBundle I J i).1 → M)
    (hf : IsTubularNeighborhood I J i f) : range i ⊆ range f := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, hf.map_zero x⟩

/-- A tubular neighbourhood sends the fibres of `ν(i)` over the interior of `V` into the interior
of `M`: the fibres over the boundary of `V` are exactly those that go into the boundary of `M`. -/
theorem mem_boundary_iff_of_isTubularNeighborhood (i : C^∞⟮I, V; J, M⟯)
    (f : quotientNormalBundle.Space J i (quotientNormalBundle I J i).1 → M)
    (hf : IsTubularNeighborhood I J i f)
    (p : quotientNormalBundle.Space J i (quotientNormalBundle I J i).1) :
    f p ∈ J.boundary M ↔ (quotientNormalBundle I J i).2 p ∈ I.boundary V := by
  refine ⟨fun h => ?_, hf.map_boundary p⟩
  by_contra hp
  have hint : I.IsInteriorPoint ((quotientNormalBundle I J i).2 p) :=
    (I.isInteriorPoint_iff_not_isBoundaryPoint _).2 hp
  obtain ⟨x, v⟩ := p
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  have hz : (I.prod 𝓘(ℝ, F)).IsInteriorPoint
      (⟨x, w⟩ : TotalSpace F (⇑i *ᵖ (TangentSpace J : M → Type _))) :=
    isInteriorPoint_totalSpace hint
  have hmd := (hf.contMDiff ⟨x, w⟩).mdifferentiableAt (by simp)
  exact (J.isInteriorPoint_iff_not_isBoundaryPoint _).1
    (hmd.isInteriorPoint_of_surjective_mfderiv (hf.surjective_mfderiv ⟨x, w⟩) hz) h

/-- The image `U = f(ν(i))` of a tubular neighbourhood is a neighbourhood in `M` of the image of
every point of `ν(i)` over the interior of `V`; `V` and `M` may have boundaries, and are
modelled on complete spaces. -/
theorem range_mem_nhds_of_isTubularNeighborhood [CompleteSpace E] [CompleteSpace F]
    (i : C^∞⟮I, V; J, M⟯)
    (f : quotientNormalBundle.Space J i (quotientNormalBundle I J i).1 → M)
    (hf : IsTubularNeighborhood I J i f)
    (p : quotientNormalBundle.Space J i (quotientNormalBundle I J i).1)
    (hp : (quotientNormalBundle I J i).2 p ∈ I.interior V) : range f ∈ 𝓝 (f p) := by
  obtain ⟨x, v⟩ := p
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  have hz : (I.prod 𝓘(ℝ, F)).IsInteriorPoint
      (⟨x, w⟩ : TotalSpace F (⇑i *ᵖ (TangentSpace J : M → Type _))) :=
    isInteriorPoint_totalSpace hp
  have hmap := map_nhds_eq_of_surjective_mfderiv ((hf.contMDiff ⟨x, w⟩).of_le (by simp))
    (hf.surjective_mfderiv ⟨x, w⟩) hz
  have hmem : range f ∈ Filter.map
      (f ∘ quotientNormalBundle.ofPullback J i (quotientNormalBundle I J i).1)
      (𝓝 (⟨x, w⟩ : TotalSpace F (⇑i *ᵖ (TangentSpace J : M → Type _)))) :=
    Filter.mem_map.2 (Filter.univ_mem' fun z => mem_range_self _)
  rw [hmap] at hmem
  exact hmem

/-- The image `U = f(ν(i))` of a tubular neighbourhood is open in `M` when `V` has no boundary;
`M` may have one. -/
theorem isOpen_range_of_isTubularNeighborhood [CompleteSpace E] [CompleteSpace F]
    (i : C^∞⟮I, V; J, M⟯)
    (f : quotientNormalBundle.Space J i (quotientNormalBundle I J i).1 → M)
    (hf : IsTubularNeighborhood I J i f) (hV : I.boundary V = ∅) : IsOpen (range f) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, rfl⟩
  refine range_mem_nhds_of_isTubularNeighborhood i f hf p ?_
  rw [← I.compl_boundary, hV, compl_empty]
  exact mem_univ _

/-- A submanifold with a tubular neighbourhood in a manifold without boundary has no boundary:
the zero vectors over its boundary would go into the boundary of `M`. -/
theorem boundary_eq_empty_of_isTubularNeighborhood [BoundarylessManifold J M]
    (i : C^∞⟮I, V; J, M⟯)
    (f : quotientNormalBundle.Space J i (quotientNormalBundle I J i).1 → M)
    (hf : IsTubularNeighborhood I J i f) : I.boundary V = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have h := hf.map_boundary (quotientNormalBundle.mk J i (quotientNormalBundle I J i).1 x 0) hx
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  exact h

end General

section Point

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G) {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold J ∞ M] (c : M)

/-- A point `c` of `M` is the image of the one-point manifold `ℝ⁰`; the tangent subbundle is
zero and the normal bundle is the tangent space `T_cM`. For a map `g : T_cM → M`,
`NormalBundlePoint.lift` is `g` on the total space of the normal bundle: the class of `w` goes
to `g w`. -/
theorem lift_mk (g : F → M) (x : EuclideanSpace ℝ (Fin 0)) (w : F) :
    NormalBundlePoint.lift (𝓡 0) (EuclideanSpace ℝ (Fin 0)) J c g
      (quotientNormalBundle.mk J
        ⇑(ContMDiffMap.const c : C^∞⟮𝓡 0, EuclideanSpace ℝ (Fin 0); J, M⟯)
        (quotientNormalBundle (𝓡 0) J
          ⇑(ContMDiffMap.const c : C^∞⟮𝓡 0, EuclideanSpace ℝ (Fin 0); J, M⟯)).1 x w) = g w :=
  NormalBundlePoint.lift_mk (𝓡 0) (EuclideanSpace ℝ (Fin 0)) J c g x w

/-- Every map on the total space of the normal bundle of a point is of this form. -/
theorem eq_lift
    (f : quotientNormalBundle.Space J
      ⇑(ContMDiffMap.const c : C^∞⟮𝓡 0, EuclideanSpace ℝ (Fin 0); J, M⟯)
      (quotientNormalBundle (𝓡 0) J
        ⇑(ContMDiffMap.const c : C^∞⟮𝓡 0, EuclideanSpace ℝ (Fin 0); J, M⟯)).1 → M) :
    f = NormalBundlePoint.lift (𝓡 0) (EuclideanSpace ℝ (Fin 0)) J c (fun w : F =>
      f (quotientNormalBundle.mk J
        ⇑(ContMDiffMap.const c : C^∞⟮𝓡 0, EuclideanSpace ℝ (Fin 0); J, M⟯)
        (quotientNormalBundle (𝓡 0) J
          ⇑(ContMDiffMap.const c : C^∞⟮𝓡 0, EuclideanSpace ℝ (Fin 0); J, M⟯)).1 0 w)) := by
  funext p
  obtain ⟨x, v⟩ := p
  obtain rfl : x = 0 := Subsingleton.elim _ _
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact (NormalBundlePoint.lift_mk (𝓡 0) (EuclideanSpace ℝ (Fin 0)) J c (fun w : F =>
    f (quotientNormalBundle.mk J
      ⇑(ContMDiffMap.const c : C^∞⟮𝓡 0, EuclideanSpace ℝ (Fin 0); J, M⟯)
      (quotientNormalBundle (𝓡 0) J
        ⇑(ContMDiffMap.const c : C^∞⟮𝓡 0, EuclideanSpace ℝ (Fin 0); J, M⟯)).1 0 w)) 0 w).symm

/-- The tubular neighbourhoods of a point `c` of `M` are the smooth embeddings `g : T_cM → M`
with `g 0 = c` whose differential is onto at every point. -/
theorem isTubularNeighborhood_point_iff (g : F → M) :
    IsTubularNeighborhood (𝓡 0) J
        (ContMDiffMap.const c : C^∞⟮𝓡 0, EuclideanSpace ℝ (Fin 0); J, M⟯)
        (NormalBundlePoint.lift (𝓡 0) (EuclideanSpace ℝ (Fin 0)) J c g) ↔
      Topology.IsEmbedding g ∧ ContMDiff 𝓘(ℝ, F) J ∞ g ∧
        (∀ w, Function.Surjective (mfderiv 𝓘(ℝ, F) J g w)) ∧ g 0 = c := by
  constructor
  · intro h
    have hsm : ContMDiff 𝓘(ℝ, F) J ∞ g := by
      have h1 := h.contMDiff.comp
        (NormalBundlePoint.contMDiff_totalSpaceMk (𝓡 0) (EuclideanSpace ℝ (Fin 0)) J c 0)
      rwa [NormalBundlePoint.lift_comp_ofPullback_mk] at h1
    refine ⟨?_, hsm, fun w => ?_, ?_⟩
    · have h1 := h.isEmbedding.comp
        (NormalBundlePoint.spaceHomeomorph (𝓡 0) (EuclideanSpace ℝ (Fin 0)) J c).symm.isEmbedding
      exact h1
    · have h1 := h.surjective_mfderiv ⟨0, w⟩
      exact (NormalBundlePoint.surjective_mfderiv_lift_comp_iff (𝓡 0)
        (EuclideanSpace ℝ (Fin 0)) J c g ⟨0, w⟩ (hsm.mdifferentiableAt (by simp))).1 h1
    · exact (NormalBundlePoint.lift_mk (𝓡 0) (EuclideanSpace ℝ (Fin 0)) J c g 0 0).symm.trans
        (h.map_zero 0)
  · rintro ⟨hemb, hsm, hsurj, h0⟩
    refine ⟨NormalBundlePoint.isEmbedding_lift (𝓡 0) (EuclideanSpace ℝ (Fin 0)) J c g hemb,
      NormalBundlePoint.contMDiff_lift_comp (𝓡 0) (EuclideanSpace ℝ (Fin 0)) J c g hsm,
      fun z => ?_, fun x => ?_, fun p hp => ?_⟩
    · exact (NormalBundlePoint.surjective_mfderiv_lift_comp_iff (𝓡 0)
        (EuclideanSpace ℝ (Fin 0)) J c g z (hsm.mdifferentiableAt (by simp))).2 (hsurj _)
    · obtain rfl : x = 0 := Subsingleton.elim _ _
      exact (NormalBundlePoint.lift_mk (𝓡 0) (EuclideanSpace ℝ (Fin 0)) J c g 0 0).trans h0
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
      exact hp.elim

/-- Translation by `a` is a tubular neighbourhood of the point `c` of a normed space exactly
when `a = c`; the identity of `F` is a tubular neighbourhood of the origin. -/
theorem isTubularNeighborhood_translate_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a c : F) :
    IsTubularNeighborhood (𝓡 0) 𝓘(ℝ, F)
        (ContMDiffMap.const c : C^∞⟮𝓡 0, EuclideanSpace ℝ (Fin 0); 𝓘(ℝ, F), F⟯)
        (NormalBundlePoint.lift (𝓡 0) (EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ, F) c
          (fun w : F => w + a)) ↔ a = c := by
  rw [isTubularNeighborhood_point_iff]
  constructor
  · rintro ⟨-, -, -, h⟩
    simpa using h
  · rintro rfl
    refine ⟨(Homeomorph.addRight a).isEmbedding, contMDiff_id.add contMDiff_const, fun w => ?_,
      zero_add a⟩
    rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
    exact Function.surjective_id

/-- The cube `w ↦ w³` is a smooth topological embedding of the line in itself fixing the origin,
and it is not a tubular neighbourhood of the origin: its differential vanishes there. -/
theorem not_isTubularNeighborhood_cube :
    ¬ IsTubularNeighborhood (𝓡 0) 𝓘(ℝ, ℝ)
        (ContMDiffMap.const (0 : ℝ) : C^∞⟮𝓡 0, EuclideanSpace ℝ (Fin 0); 𝓘(ℝ, ℝ), ℝ⟯)
        (NormalBundlePoint.lift (𝓡 0) (EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ, ℝ) (0 : ℝ)
          (fun w : ℝ => w ^ 3)) := by
  rw [isTubularNeighborhood_point_iff]
  rintro ⟨-, -, h, -⟩
  obtain ⟨v, hv⟩ := h 0 1
  rw [mfderiv_eq_fderiv, PointTubularMaps.fderiv_cube_zero] at hv
  exact zero_ne_one (α := ℝ) hv

/-- The map `z ↦ exp z - 1` of the plane to itself is smooth, its differential is everywhere
onto and it fixes the origin, and it is not a tubular neighbourhood of the origin: it is not
injective. -/
theorem not_isTubularNeighborhood_exp_sub_one :
    ¬ IsTubularNeighborhood (𝓡 0) 𝓘(ℝ, ℂ)
        (ContMDiffMap.const (0 : ℂ) : C^∞⟮𝓡 0, EuclideanSpace ℝ (Fin 0); 𝓘(ℝ, ℂ), ℂ⟯)
        (NormalBundlePoint.lift (𝓡 0) (EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ, ℂ) (0 : ℂ)
          (fun z : ℂ => Complex.exp z - 1)) := by
  rw [isTubularNeighborhood_point_iff]
  rintro ⟨h, -, -, -⟩
  exact PointTubularMaps.not_injective_exp_sub_one h.injective

end Point

section Sphere

open Metric Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- A point `v` of the unit sphere, a compact submanifold of a compact manifold: the inverse of
the stereographic projection from the antipode `-v` is a tubular neighbourhood of `v`; its image
is the sphere without `-v`. -/
theorem isTubularNeighborhood_sphere_point (v : sphere (0 : E) 1) :
    IsTubularNeighborhood (𝓡 0) (𝓡 n)
      (ContMDiffMap.const v : C^∞⟮𝓡 0, EuclideanSpace ℝ (Fin 0); 𝓡 n, sphere (0 : E) 1⟯)
      (NormalBundlePoint.lift (𝓡 0) (EuclideanSpace ℝ (Fin 0)) (𝓡 n) v
        (stereographic' n (-v)).symm) := by
  rw [isTubularNeighborhood_point_iff]
  have htarget : (stereographic' n (-v)).symm.source = univ := by
    rw [OpenPartialHomeomorph.symm_source, stereographic'_target]
  refine ⟨((stereographic' n (-v)).symm.isOpenEmbedding htarget).isEmbedding, ?_, fun w => ?_,
    ?_⟩
  · have h := contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := v)
    have h2 : (chartAt (EuclideanSpace ℝ (Fin n)) v).target = univ :=
      stereographic'_target (n := n) (-v)
    rw [h2, contMDiffOn_univ] at h
    exact h
  · have hw : w ∈ (chartAt (EuclideanSpace ℝ (Fin n)) v).symm.source := by
      rw [OpenPartialHomeomorph.symm_source]
      exact (stereographic'_target (n := n) (-v)).symm ▸ mem_univ w
    exact (mdifferentiable_chart (I := 𝓡 n) v).symm.mfderiv_surjective hw
  · rw [← PointTubularMaps.stereographic'_neg_self v]
    exact (stereographic' n (-v)).left_inv (by simpa using ne_neg_of_mem_unit_sphere ℝ v)

end Sphere

section SphereInSpace

open Metric
open scoped InnerProductSpace EuclideanSpace

/-- The unit sphere `Sᵏ` in `ℝᵏ⁺¹`, a compact submanifold of codimension one: the map
`[x, w] ↦ exp ⟨x, w⟩ • x` on its normal bundle is a tubular neighbourhood, whose image is the
complement of the origin. -/
theorem exists_isTubularNeighborhood_sphere (k : ℕ) :
    ∃ f : quotientNormalBundle.Space 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        ⇑(SphereRadial.incl : C^∞⟮𝓡 k, sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1;
          𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))), EuclideanSpace ℝ (Fin (k + 1))⟯)
        (quotientNormalBundle (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
          ⇑(SphereRadial.incl : C^∞⟮𝓡 k, sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1;
            𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))), EuclideanSpace ℝ (Fin (k + 1))⟯)).1 →
        EuclideanSpace ℝ (Fin (k + 1)),
      IsTubularNeighborhood (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) SphereRadial.incl f ∧
      (∀ (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
        (w : EuclideanSpace ℝ (Fin (k + 1))),
        f (quotientNormalBundle.mk 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
          ⇑(SphereRadial.incl : C^∞⟮𝓡 k, sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1;
            𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))), EuclideanSpace ℝ (Fin (k + 1))⟯)
          (quotientNormalBundle (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
            ⇑(SphereRadial.incl : C^∞⟮𝓡 k, sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1;
              𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))), EuclideanSpace ℝ (Fin (k + 1))⟯)).1 x w) =
          Real.exp ⟪(x : EuclideanSpace ℝ (Fin (k + 1))), w⟫_ℝ •
            (x : EuclideanSpace ℝ (Fin (k + 1)))) ∧
      range f = {0}ᶜ := by
  obtain ⟨e, he⟩ := quotientNormalBundle.Sanity.exists_homeomorph_sphere k
  let h : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ → EuclideanSpace ℝ (Fin (k + 1)) :=
    fun q => Real.exp q.2 • (q.1 : EuclideanSpace ℝ (Fin (k + 1)))
  have hval : ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
      (w : EuclideanSpace ℝ (Fin (k + 1))),
      h (e (quotientNormalBundle.mk 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) Subtype.val
        (quotientNormalBundle (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) Subtype.val).1 x w)) =
        Real.exp ⟪(x : EuclideanSpace ℝ (Fin (k + 1))), w⟫_ℝ •
          (x : EuclideanSpace ℝ (Fin (k + 1))) := fun x w => congrArg h (he x w)
  have hcomp : (h ∘ e) ∘ quotientNormalBundle.ofPullback 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      Subtype.val
      (quotientNormalBundle (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) Subtype.val).1 =
      SphereRadial.expInner (E := EuclideanSpace ℝ (Fin (k + 1))) (n := k) :=
    funext fun z => hval z.1 z.2
  refine ⟨h ∘ e, ⟨SphereRadial.isEmbedding_exp_smul.comp e.isEmbedding, ?_, fun z => ?_,
    fun x => ?_, fun p hp => ?_⟩, hval, ?_⟩
  · exact hcomp ▸ SphereRadial.contMDiff_expInner
  · exact hcomp ▸ SphereRadial.surjective_mfderiv_expInner z
  · refine (hval x 0).trans ?_
    rw [inner_zero_right, Real.exp_zero, one_smul]
    rfl
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
    exact hp.elim
  · exact (e.surjective.range_comp h).trans SphereRadial.range_exp_smul

end SphereInSpace

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (B : Type*) [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold I ∞ B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G) {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N] (c : N)

/-- The slice `B × {c}` of a product `B × N` of smooth manifolds, with inclusion `i b = (b, c)`,
where `B` may have a boundary: a submanifold whose codimension is the dimension of `N`. Its
tangent vectors are the vectors `(u, 0)`, so the class of `(u, w)` in the normal bundle is given
by `w` and the total space of the normal bundle is the manifold `B × T_cN`. A map `f` on the
normal bundle, with `f(b, [u, w]) = φ(b, w)`, is a tubular neighbourhood of the slice exactly
when `φ` is a smooth embedding of `B × T_cN` in `B × N`, that is a topological embedding which
is smooth with differential onto at every point, such that `φ(b, 0) = (b, c)` and `φ` sends the
part `∂B × T_cN` over the boundary of the slice into the boundary of `B × N`. -/
theorem isTubularNeighborhood_slice_iff (i : C^∞⟮I, B; I.prod J, B × N⟯)
    (hi : ∀ b, i b = (b, c))
    (f : quotientNormalBundle.Space (I.prod J) ⇑i (quotientNormalBundle I (I.prod J) ⇑i).1 →
      B × N)
    (φ : B × F → B × N)
    (h : ∀ (b : B) (u : E) (w : F),
      f (quotientNormalBundle.mk (I.prod J) ⇑i (quotientNormalBundle I (I.prod J) ⇑i).1 b
        (u, w)) = φ (b, w)) :
    IsTubularNeighborhood I (I.prod J) i f ↔
      Topology.IsEmbedding φ ∧ ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod J) ∞ φ ∧
        (∀ p, Function.Surjective (mfderiv (I.prod 𝓘(ℝ, F)) (I.prod J) φ p)) ∧
        (∀ b, φ (b, 0) = (b, c)) ∧
        ∀ b ∈ I.boundary B, ∀ w, φ (b, w) ∈ (I.prod J).boundary (B × N) := by
  obtain rfl : i = NormalBundleSlice.incl I B J c := DFunLike.ext _ _ hi
  have hf : f = φ ∘ NormalBundleSlice.spaceHomeomorph I B J c := by
    funext p
    obtain ⟨b, v⟩ := p
    obtain ⟨⟨u, w⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact h b u w
  have hq : f ∘ quotientNormalBundle.ofPullback (I.prod J) ⇑(NormalBundleSlice.incl I B J c)
      (quotientNormalBundle I (I.prod J) ⇑(NormalBundleSlice.incl I B J c)).1 =
      φ ∘ NormalBundleSlice.coord I B J c := by
    rw [hf, Function.comp_assoc, NormalBundleSlice.spaceHomeomorph_comp_ofPullback]
  constructor
  · intro hT
    have hsm : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod J) ∞ φ := by
      have h1 := hT.contMDiff.comp (NormalBundleSlice.contMDiff_sliceMk I B J c)
      rw [hq] at h1
      exact h1
    refine ⟨?_, hsm, fun p => ?_, fun b => ?_, fun b hb w => ?_⟩
    · have h1 := hT.isEmbedding.comp
        (NormalBundleSlice.spaceHomeomorph I B J c).symm.isEmbedding
      rw [hf, Function.comp_assoc, Homeomorph.self_comp_symm] at h1
      exact h1
    · have h1 := hT.surjective_mfderiv (NormalBundleSlice.sliceMk I B J c p)
      rw [hq, mfderiv_comp _ (hsm.mdifferentiableAt (by simp))
        ((NormalBundleSlice.contMDiff_coord I B J c).mdifferentiableAt (by simp))] at h1
      exact Function.Surjective.of_comp h1
    · exact (h b 0 0).symm.trans (hT.map_zero b)
    · exact h b 0 w ▸ hT.map_boundary _ hb
  · rintro ⟨hemb, hsm, hsurj, h0, hbd⟩
    refine ⟨?_, ?_, fun z => ?_, fun b => ?_, fun p hp => ?_⟩
    · rw [hf]
      exact hemb.comp (NormalBundleSlice.spaceHomeomorph I B J c).isEmbedding
    · rw [hq]
      exact hsm.comp (NormalBundleSlice.contMDiff_coord I B J c)
    · rw [hq, mfderiv_comp z (hsm.mdifferentiableAt (by simp))
        ((NormalBundleSlice.contMDiff_coord I B J c).mdifferentiableAt (by simp))]
      exact (hsurj _).comp (NormalBundleSlice.surjective_mfderiv_coord I B J c z)
    · exact (h b 0 0).trans (h0 b)
    · obtain ⟨b, v⟩ := p
      obtain ⟨⟨u, w⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      exact (h b u w) ▸ hbd b hp w

end Slice

section Arc

open Metric Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- The inclusion `t ↦ (t, v)` of the arc `[0, 1] × {v}` in `[0, 1] × Sⁿ`, a smooth map. -/
def arcIncl (v : sphere (0 : E) 1) :
    C^∞⟮𝓡∂ 1, Icc (0 : ℝ) 1; (𝓡∂ 1).prod (𝓡 n), Icc (0 : ℝ) 1 × sphere (0 : E) 1⟯ :=
  ⟨fun t => (t, v), contMDiff_id.prodMk contMDiff_const⟩

/-- The source's case, with a boundary: in the compact manifold `[0, 1] × Sⁿ`, an annulus for
`n = 1`, the compact arc `[0, 1] × {v}` is a submanifold of codimension `n` whose two end points
are its points in the boundary `{0, 1} × Sⁿ`, which it crosses. The map `(t, [u, w]) ↦ (t, σ w)`
on its normal bundle, `σ` being the inverse of the stereographic projection from `-v`, is a
tubular neighbourhood of the arc. The fibres of the normal bundle that it sends into the boundary
are exactly those over the end points `0` and `1`, and its image is the complement of the arc
`[0, 1] × {-v}`, an open set. -/
theorem exists_isTubularNeighborhood_arc (v : sphere (0 : E) 1) :
    ∃ f : quotientNormalBundle.Space ((𝓡∂ 1).prod (𝓡 n)) ⇑(arcIncl (n := n) v)
        (quotientNormalBundle (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡 n)) ⇑(arcIncl (n := n) v)).1 →
        Icc (0 : ℝ) 1 × sphere (0 : E) 1,
      IsTubularNeighborhood (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡 n)) (arcIncl v) f ∧
      (∀ (t : Icc (0 : ℝ) 1) (u : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin n)),
        f (quotientNormalBundle.mk ((𝓡∂ 1).prod (𝓡 n)) ⇑(arcIncl (n := n) v)
          (quotientNormalBundle (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡 n)) ⇑(arcIncl (n := n) v)).1 t (u, w)) =
          (t, (stereographic' n (-v)).symm w)) ∧
      (∀ p, f p ∈ ((𝓡∂ 1).prod (𝓡 n)).boundary (Icc (0 : ℝ) 1 × sphere (0 : E) 1) ↔
        (quotientNormalBundle (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡 n)) ⇑(arcIncl (n := n) v)).2 p = ⊥ ∨
        (quotientNormalBundle (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡 n)) ⇑(arcIncl (n := n) v)).2 p = ⊤) ∧
      range f = univ ×ˢ {-v}ᶜ ∧ IsOpen (range f) := by
  obtain ⟨hemb, hsm, hsurj, h0⟩ :=
    (isTubularNeighborhood_point_iff (𝓡 n) v (stereographic' n (-v)).symm).1
      (isTubularNeighborhood_sphere_point v)
  have hrange : range (stereographic' n (-v)).symm = {-v}ᶜ := by
    rw [← image_univ, ← stereographic'_target (n := n) (-v),
      (stereographic' n (-v)).symm_image_target_eq_source, stereographic'_source]
  let f : quotientNormalBundle.Space ((𝓡∂ 1).prod (𝓡 n)) ⇑(arcIncl (n := n) v)
      (quotientNormalBundle (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡 n)) ⇑(arcIncl (n := n) v)).1 →
      Icc (0 : ℝ) 1 × sphere (0 : E) 1 :=
    Prod.map id (stereographic' n (-v)).symm ∘
      NormalBundleSlice.spaceHomeomorph (𝓡∂ 1) (Icc (0 : ℝ) 1) (𝓡 n) v
  have hval : ∀ (t : Icc (0 : ℝ) 1) (u : EuclideanSpace ℝ (Fin 1))
      (w : EuclideanSpace ℝ (Fin n)),
      f (quotientNormalBundle.mk ((𝓡∂ 1).prod (𝓡 n)) ⇑(arcIncl (n := n) v)
        (quotientNormalBundle (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡 n)) ⇑(arcIncl (n := n) v)).1 t (u, w)) =
        Prod.map id (stereographic' n (-v)).symm (t, w) := fun t u w => rfl
  have hT : IsTubularNeighborhood (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡 n)) (arcIncl v) f := by
    refine (isTubularNeighborhood_slice_iff (𝓡∂ 1) (Icc (0 : ℝ) 1) (𝓡 n) v (arcIncl v)
      (fun _ => rfl) f (Prod.map id (stereographic' n (-v)).symm) hval).2
      ⟨Topology.IsEmbedding.id.prodMap hemb, contMDiff_id.prodMap hsm, fun p => ?_,
        fun t => ?_, fun t ht w => ?_⟩
    · rw [mfderiv_prodMap mdifferentiableAt_id (hsm.mdifferentiableAt (by simp)), mfderiv_id]
      exact Function.surjective_id.prodMap (hsurj _)
    · exact Prod.ext rfl h0
    · rw [ModelWithCorners.boundary_of_boundaryless_right]
      exact ⟨ht, mem_univ _⟩
  have hr : range f = univ ×ˢ {-v}ᶜ := by
    change range (Prod.map id (stereographic' n (-v)).symm ∘
      NormalBundleSlice.spaceHomeomorph (𝓡∂ 1) (Icc (0 : ℝ) 1) (𝓡 n) v) = _
    rw [(NormalBundleSlice.spaceHomeomorph (𝓡∂ 1) (Icc (0 : ℝ) 1) (𝓡 n) v).surjective.range_comp,
      range_prodMap, range_id, hrange]
  refine ⟨f, hT, hval, fun p => ?_, hr, ?_⟩
  · rw [mem_boundary_iff_of_isTubularNeighborhood _ _ hT p, boundary_Icc]
    rfl
  · rw [hr]
    exact isOpen_univ.prod isOpen_compl_singleton

end Arc

section Interval

/-- The inclusion of the interval `[0, 1]` in the line, a smooth map. -/
def inclIcc : C^∞⟮𝓡∂ 1, Icc (0 : ℝ) 1; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z => (z : ℝ), contMDiff_subtypeVal_Icc⟩

/-- The interval `[0, 1]` in the line: its end points are boundary points and the line has no
boundary, so the inclusion has no tubular neighbourhood. -/
theorem not_isTubularNeighborhood_inclIcc
    (f : quotientNormalBundle.Space 𝓘(ℝ, ℝ) ⇑inclIcc
      (quotientNormalBundle (𝓡∂ 1) 𝓘(ℝ, ℝ) ⇑inclIcc).1 → ℝ) :
    ¬ IsTubularNeighborhood (𝓡∂ 1) 𝓘(ℝ, ℝ) inclIcc f := by
  intro h
  have hb : (⊥ : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by
    rw [boundary_Icc]
    exact mem_insert _ _
  have h2 := h.map_boundary (quotientNormalBundle.mk 𝓘(ℝ, ℝ) ⇑inclIcc
    (quotientNormalBundle (𝓡∂ 1) 𝓘(ℝ, ℝ) ⇑inclIcc).1 ⊥ 0) hb
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h2
  exact h2

end Interval

end Manifold.IsTubularNeighborhoodTests

