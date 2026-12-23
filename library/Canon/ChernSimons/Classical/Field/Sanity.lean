/-
Tests of fields on surfaces and three-manifolds.
-/
import Canon.Bordism.Monoidal
import Canon.ChernSimons.Classical.Field
import Canon.Lemmas.ChernSimons.FieldDecomposition
import Canon.Lemmas.ChernSimons.FieldGroupoid
import Canon.Lemmas.ChernSimons.FieldRestriction
import Canon.Lemmas.ChernSimons.FieldTorus
import Canon.Lemmas.ChernSimons.FieldTwist
import Canon.Lemmas.ChernSimons.FieldUnion
import Canon.Lemmas.ChernSimons.TrivialFields
import Canon.Lemmas.ChernSimons.TrivialisedThreeFields
import Canon.Manifold.Models.ClosedBallBoundary
import Canon.Manifold.OrientedBoundary.Sanity
import Canon.Manifold.Orientation.Sanity

/-!
# Tests of fields

* Every closed oriented surface and the three-ball carry fields of the trivial group; the field
  of a disjoint union is the disjoint union of the two fields.
* The boundary orientation is part of a field: the identity is no isomorphism with the reversed
  field, and the sphere with the other orientation is not the boundary of the ball.
* On closed three-manifolds too, maps, isomorphisms and cuts keep the orientation: over the identity
  or one gluing map there are none between a field and the field with the opposite orientation.
* Connections do not vanish on vertical vectors, and the group carries horizontal vectors to
  horizontal ones. Over the torus the fields of the units carry connections that are not isomorphic
  over the identity and translations that are isomorphisms.
* Isomorphisms compose and have inverses, a map of fields is one exactly when it is onto, and in a
  disjoint union the bundles of the parts fill the bundle of the union.
* For the units of `ℝ` the product fields form unions, one missing a part is none, closed
  three-dimensional fields exist, are not isomorphic to fields with boundary and can be cut along
  nonempty surfaces.
* A bundle map over an orientation-preserving diffeomorphism of three-manifolds that pulls the
  connection back is an isomorphism of fields in one way, with the induced map over the boundary,
  and maps of fields compose.  Every isomorphism of reversed fields is a reversal, of one
  isomorphism.
* On the cylinder over the torus every connection of the torus gives a field whose boundary field
  is that connection and its reversal.  Gauge transformations relate some of these fields, in one
  direction, and others are not isomorphic; two of them have a disjoint union.
* A three-manifold is its own cut along the empty surface, a cut of a closed manifold along a
  nonempty surface has no map to it, and the boundary of a cut manifold
  consists of the old boundary and the two copies, which do not meet; cutting loses no point, and
  the bundles over the copies are glued by the identity.  The bundle map over the old boundary is
  determined by the gluing.
* A bundle map determines the map that it covers, and the boundary bundle lies over the
  boundary.
-/

namespace ChernSimons.FieldSanity

noncomputable section

open Bundle MulOpposite Set
open scoped Manifold ContDiff

open ChernSimons.TrivialGroup

attribute [local instance] charts lieGroup

/-- An orientation-preserving injective map of surfaces as a map of fields. -/
abbrev trivialHom {M N : BordismB.ClosedOrientedManifold 2} (f : M.carrier → N.carrier)
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (hi : Function.Injective f)
    (ho : M.orientation.Preserves N.orientation f) :
    SurfaceField.Hom (surfaceField M) (surfaceField N) where
  base := f
  contMDiff_base := hf
  injective_base := hi
  preserves := ho
  map := f
  mem_connectionMaps := mem_connectionMaps hf
  proj_map _ := rfl

/-- The field on a disjoint union is the disjoint union of the fields on the parts. -/
theorem isUnion_sum (M N : BordismB.ClosedOrientedManifold 2) :
    SurfaceField.IsUnion
      (trivialHom (M := M) (N := M.sum N) Sum.inl ContMDiff.inl Sum.inl_injective
        (Manifold.Orientation.preserves_inl _ _))
      (trivialHom (M := N) (N := M.sum N) Sum.inr ContMDiff.inr Sum.inr_injective
        (Manifold.Orientation.preserves_inr _ _)) :=
  isCompl_range_inl_range_inr

/-- A nonempty field is not the disjoint union of two copies of itself by the identities. -/
theorem not_isUnion_self {G H E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G] {S : SurfaceField I G}
    [Nonempty S.surface.carrier] (h : SurfaceField.Hom S S) :
    ¬ SurfaceField.IsUnion h h := fun hu =>
  Set.disjoint_left.1 hu.disjoint ⟨Classical.arbitrary _, rfl⟩ ⟨Classical.arbitrary _, rfl⟩

/-- Two parts that do not meet need not make a union: two empty fields do not fill the sphere. -/
theorem not_isUnion_empty :
    ¬ SurfaceField.IsUnion
      (emptyHom emptySurfaceField (surfaceField
        ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Manifold.sphereOrientation 2⟩))
      (emptyHom emptySurfaceField (surfaceField
        ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Manifold.sphereOrientation 2⟩)) :=
  fun hu => by
    have hn : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    obtain ⟨v⟩ := hn
    rcases hu.codisjoint.top_le (mem_univ v) with ⟨x, -⟩ | ⟨x, -⟩ <;> exact x.elim

open ChernSimons.UnitsTorus ChernSimons.UnitsGauge in
attribute [local instance] PrincipalBundle.rightMulAction in
/-- Over the torus the units of `ℝ` have the fields of `dx` and of the product connection, no
isomorphism between which covers the identity, and the translation by half a period is an
isomorphism of the field of a translated potential with that of the potential. -/
theorem exists_fields_units :
    (¬ ∃ h : SurfaceField.Iso ((torusUnits ℝ).field dx) ((torusUnits ℝ).field (zero ℝ)),
        ⇑h.base = id) ∧
      ∀ (A : Manifold.FlatTorus 2 → Plane →L[ℝ] ℝ)
        (hA : ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] ℝ) ∞ A) (a : Manifold.FlatTorus 2),
        ∃ h : SurfaceField.Iso ((torusUnits ℝ).field (ofPotential (fun x => A (a + x))
            (contMDiff_comp_add a hA))) ((torusUnits ℝ).field (ofPotential A hA)),
          (⇑h.base = id ↔ a = 0) := by
  refine ⟨not_exists_iso_dx, fun A hA a => ?_⟩
  obtain ⟨h, hh⟩ := exists_iso_translate a hA
  refine ⟨h, fun e => ?_, fun e => funext fun x => ?_⟩
  · have := (hh 0).symm.trans (congrFun e 0)
    simpa using this
  · rw [hh x, e]
    exact zero_add x

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- The identity of a field on a surface. -/
abbrev idHom (S : SurfaceField I G) : SurfaceField.Hom S S where
  base := id
  contMDiff_base := contMDiff_id
  injective_base := Function.injective_id
  preserves := Manifold.Orientation.preserves_id_self _
  map := id
  mem_connectionMaps := ⟨contMDiff_id, fun _ _ => rfl, fun q => by
    rw [mfderiv_id]
    exact ContinuousLinearMap.comp_id _⟩
  proj_map _ := rfl

/-- The identity is an isomorphism of fields, so isomorphisms exist. -/
theorem nonempty_iso (S : SurfaceField I G) : Nonempty (SurfaceField.Iso S S) :=
  ⟨{ base := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞
     preserves := Manifold.Orientation.preserves_id_self _
     map := id
     mem_connectionMaps := (idHom S).mem_connectionMaps
     proj_map := fun _ => rfl }⟩

/-- Reversal is an involution of the orientation and leaves the connection alone. -/
theorem reverse_reverse (S : SurfaceField I G) :
    S.reverse.reverse.surface.orientation = S.surface.orientation ∧
      HEq S.reverse.connection S.connection :=
  ⟨Manifold.Orientation.neg_neg _, HEq.rfl⟩

/-- The reversed isomorphism has the same maps. -/
theorem iso_reverse_map {S' S : SurfaceField I G} (h : SurfaceField.Iso S' S) :
    h.reverse.map = h.map ∧ ⇑h.reverse.base = ⇑h.base :=
  ⟨rfl, rfl⟩

/-- No map from a nonempty field to its reversal covers the identity. -/
theorem base_ne_id (S : SurfaceField I G) [Nonempty S.surface.carrier]
    (h : SurfaceField.Hom S S.reverse) : h.base ≠ id := fun hid => by
  obtain ⟨x⟩ := ‹Nonempty S.surface.carrier›
  obtain ⟨A, hA, ho⟩ := h.preserves x
  obtain ⟨B, hB, ho'⟩ := Manifold.Orientation.preserves_id_self S.surface.orientation x
  rcases h with ⟨base, hb, hi, hp, m, hm, hpm⟩
  obtain rfl : base = id := hid
  obtain rfl : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  exact Module.Ray.ne_neg_self (S.surface.orientation.toFun x) (ho'.symm.trans ho)

/-- Isomorphisms of fields on surfaces form a groupoid: composites and inverses exist, with the
composed and inverse maps, and reversal respects composition. -/
theorem surfaceIso_groupoid {S'' S' S : SurfaceField I G} (h : SurfaceField.Iso S'' S')
    (k : SurfaceField.Iso S' S) :
    (∃ m : SurfaceField.Iso S'' S, ⇑m.base = k.base ∘ h.base ∧ m.map = k.map ∘ h.map ∧
      m.reverse.map = k.reverse.map ∘ h.reverse.map ∧
      ⇑m.reverse.base = k.reverse.base ∘ h.reverse.base) ∧
    ∃ i : SurfaceField.Iso S' S'', (∀ q, i.map (h.map q) = q) ∧ (∀ q, h.map (i.map q) = q) ∧
      ∀ q, i.reverse.map (h.reverse.map q) = q :=
  ⟨⟨h.trans k, rfl, rfl, rfl, rfl⟩,
    h.exists_inverse.imp fun _ hi => ⟨hi.2.1, hi.2.2, hi.2.1⟩⟩

/-- A map of fields on surfaces is an isomorphism exactly when its map of surfaces is onto, and
in a disjoint union the bundles of the parts fill that of the union. -/
theorem surfaceHom_iso_iff {S₁ S₂ S : SurfaceField I G} (h₁ : SurfaceField.Hom S₁ S)
    (h₂ : SurfaceField.Hom S₂ S) :
    ((∃ k : SurfaceField.Iso S₁ S, ⇑k.base = h₁.base ∧ k.map = h₁.map) ↔
      Function.Surjective h₁.base) ∧
    (SurfaceField.IsUnion h₁ h₂ → Function.Bijective (Sum.elim h₁.map h₂.map)) :=
  ⟨h₁.exists_iso_iff, fun h => h.bijective_map⟩

/-- Isomorphisms of fields on three-manifolds form a groupoid, with the composed and inverse
maps on the boundaries. -/
theorem threeManifoldIso_groupoid {W'' W' W : ThreeManifoldField I G}
    (h : ThreeManifoldField.Iso W'' W') (k : ThreeManifoldField.Iso W' W) :
    (∃ m : ThreeManifoldField.Iso W'' W, m.map = k.map ∘ h.map ∧
      m.boundary.map = k.boundary.map ∘ h.boundary.map) ∧
    ∃ i : ThreeManifoldField.Iso W' W'', (∀ q, i.map (h.map q) = q) ∧ ∀ q, h.map (i.map q) = q :=
  ⟨⟨h.trans k, rfl, rfl⟩, h.exists_inverse.imp fun _ hi => hi.2⟩

/-- The identity maps make every field isomorphic to itself, over the boundary too. -/
theorem threeManifoldIso_refl (W : ThreeManifoldField I G) :
    ∃ h : ThreeManifoldField.Iso W W, ⇑h.base = id ∧ h.map = id ∧
      ⇑h.boundary.base = id ∧ h.boundary.map = id :=
  ⟨ThreeManifoldField.Iso.refl W, rfl, rfl, rfl, rfl⟩

/-- A map of fields on three-manifolds is an isomorphism exactly when its map of manifolds is
onto, and two maps with complementary images make a disjoint union as soon as their maps of
boundary fields do. -/
theorem threeManifoldHom_iso_iff {W₁ W₂ W : ThreeManifoldField I G}
    (h₁ : ThreeManifoldField.Hom W₁ W) (h₂ : ThreeManifoldField.Hom W₂ W) :
    ((∃ k : ThreeManifoldField.Iso W₁ W, ⇑k.base = h₁.base ∧ k.map = h₁.map) ↔
      Function.Surjective h₁.base) ∧
    (IsCompl (range h₁.base) (range h₂.base) → SurfaceField.IsUnion h₁.boundary h₂.boundary →
      ThreeManifoldField.IsUnion h₁ h₂) :=
  ⟨h₁.exists_iso_iff,
    fun h hb => ⟨h, hb, ThreeManifoldField.bijective_map_of_isCompl h⟩⟩

/-- The bundle map of an isomorphism of fields commutes with the action of the group. -/
theorem iso_map_smul {W' W : ThreeManifoldField I G} (h : ThreeManifoldField.Iso W' W) (g : G)
    (p : W'.bundle.E) : h.map (op g • p) = op g • h.map p :=
  h.mem_connectionMaps.2.1 g p

/-- No isomorphism of a nonempty field with its reversal covers the identity. -/
theorem iso_base_ne_id (S : SurfaceField I G) [Nonempty S.surface.carrier]
    (h : SurfaceField.Iso S S.reverse) : ⇑h.base ≠ id :=
  base_ne_id S
    { base := h.base
      contMDiff_base := h.base.contMDiff
      injective_base := h.base.injective
      preserves := h.preserves
      map := h.map
      mem_connectionMaps := h.mem_connectionMaps
      proj_map := h.proj_map }

/-- A nonempty three-manifold's field is not the disjoint union of two copies of itself. -/
theorem not_isUnion_self_threeManifold {W : ThreeManifoldField I G} [Nonempty W.carrier]
    (h : ThreeManifoldField.Hom W W) : ¬ ThreeManifoldField.IsUnion h h := fun hu =>
  Set.disjoint_left.1 hu.1.disjoint ⟨Classical.arbitrary _, rfl⟩ ⟨Classical.arbitrary _, rfl⟩

/-- A field does not kill the vertical vectors: where the Lie algebra has a nonzero element its
connection is not zero. -/
theorem connection_ne_zero (S : SurfaceField I G) [Nonempty S.bundle.E]
    {ξ : GroupLieAlgebra I G} (hξ : ξ ≠ 0) : S.connection ≠ 0 := fun h => by
  refine hξ ((S.isConnection.vertical (Classical.arbitrary S.bundle.E) ξ).symm.trans ?_)
  rw [h]
  rfl

/-- The group carries horizontal vectors to horizontal ones. -/
theorem connection_smul_eq_zero (S : SurfaceField I G) (g : G) (q : S.bundle.E)
    (v : TangentSpace S.IQ q) (h : S.connection q v = 0) :
    S.connection (op g • q) (mfderiv S.IQ S.IQ (fun p : S.bundle.E => op g • p) q v) = 0 :=
  (S.isConnection.equivariant g q v).trans (by rw [h, map_zero])

/-- Nor does a field on a three-manifold, closed or not, kill the vertical vectors. -/
theorem threeManifold_connection_ne_zero (W : ThreeManifoldField I G) [Nonempty W.bundle.E]
    {ξ : GroupLieAlgebra I G} (hξ : ξ ≠ 0) : W.connection ≠ 0 := fun h => by
  refine hξ ((W.isConnection.vertical (Classical.arbitrary W.bundle.E) ξ).symm.trans ?_)
  rw [h]
  rfl

/-- The three-manifold of a field is compact: none is homeomorphic to space. -/
theorem isEmpty_homeomorph_space (W : ThreeManifoldField I G) :
    IsEmpty (W.carrier ≃ₜ EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun e => (not_compactSpace_iff.2 (NormedSpace.noncompactSpace ℝ _)) e.compactSpace⟩

/-- The three-manifold of a field is metrisable, being compact and Hausdorff. -/
theorem metrizableSpace_carrier (W : ThreeManifoldField I G) :
    TopologicalSpace.MetrizableSpace W.carrier := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) W.carrier
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable _

/-- Cutting loses no point: every point of the manifold comes from the cut manifold. -/
theorem cut_glue_surjective {W : ThreeManifoldField I G} {S : SurfaceField I G} (C : W.Cut S) :
    Function.Surjective C.glue :=
  C.isCutAlong.2.2.2.2.2.1.2.2.1

/-- The map `∂φ` induced over the boundary is determined by the map of manifolds: two maps of
fields over the same map of manifolds have the same map of boundary surfaces. -/
theorem hom_boundary_base_unique {W' W : ThreeManifoldField I G}
    (φ ψ : ThreeManifoldField.Hom W' W) (h : φ.base = ψ.base) :
    φ.boundary.base = ψ.boundary.base :=
  W.isBoundary.2.1.injective.comp_left
    (φ.incl_boundary.trans ((congrArg (· ∘ W'.incl) h).trans ψ.incl_boundary.symm))

/-- The induced diffeomorphism of the boundaries of an isomorphism of fields is determined by the
diffeomorphism of manifolds. -/
theorem iso_boundary_base_unique {W' W : ThreeManifoldField I G}
    (φ ψ : ThreeManifoldField.Iso W' W) (h : ⇑φ.base = ψ.base) :
    ⇑φ.boundary.base = ψ.boundary.base :=
  W.isBoundary.2.1.injective.comp_left
    (φ.incl_boundary.trans ((congrArg (· ∘ W'.incl) h).trans ψ.incl_boundary.symm))

/-- The bundle map over the boundary is the restriction of the map of bundles: two maps of fields
with the same map of bundles have the same one. -/
theorem hom_boundary_map_unique {W' W : ThreeManifoldField I G}
    (φ ψ : ThreeManifoldField.Hom W' W) (h : φ.map = ψ.map) :
    φ.boundary.map = ψ.boundary.map :=
  W.injective_restriction.comp_left
    (φ.restriction_boundary.trans
      ((congrArg (· ∘ W'.restriction) h).trans ψ.restriction_boundary.symm))

/-- The boundary points of the manifold are the images of the boundary field. -/
theorem range_incl (W : ThreeManifoldField I G) :
    range W.incl = (𝓡∂ 3).boundary W.carrier :=
  W.isBoundary.2.2.1

/-- The boundary field of a three-manifold lives on the manifold boundary: its surface is
homeomorphic to the set of boundary points, by the map of the boundary. -/
theorem exists_homeomorph_boundary (W : ThreeManifoldField I G) :
    ∃ e : W.boundary.surface.carrier ≃ₜ (𝓡∂ 3).boundary W.carrier,
      ∀ x, (e x : W.carrier) = W.incl x :=
  ⟨W.isBoundary.2.1.toHomeomorph.trans (Homeomorph.setCongr (range_incl W)), fun _ => rfl⟩

/-- The map of bundles of a map or isomorphism of fields on surfaces determines the map of
surfaces that it covers. -/
theorem surface_base_eq_of_map_eq {S' S : SurfaceField I G} :
    (∀ h k : SurfaceField.Hom S' S, h.map = k.map → h.base = k.base) ∧
      ∀ h k : SurfaceField.Iso S' S, h.map = k.map → ⇑h.base = k.base := by
  refine ⟨fun h k e => funext fun x => ?_, fun h k e => funext fun x => ?_⟩ <;>
    obtain ⟨q, rfl⟩ := S'.bundle.surjective_proj x <;> rw [← h.proj_map, ← k.proj_map, e]

/-- The map of bundles of a map or isomorphism of fields on three-manifolds determines the map of
manifolds that it covers. -/
theorem threeManifold_base_eq_of_map_eq {W' W : ThreeManifoldField I G} :
    (∀ h k : ThreeManifoldField.Hom W' W, h.map = k.map → h.base = k.base) ∧
      ∀ h k : ThreeManifoldField.Iso W' W, h.map = k.map → ⇑h.base = k.base := by
  refine ⟨fun h k e => funext fun x => ?_, fun h k e => funext fun x => ?_⟩ <;>
    obtain ⟨p, rfl⟩ := W'.bundle.surjective_proj x <;> rw [← h.proj_map, ← k.proj_map, e]

/-- The boundary bundle lies over the boundary points, and over each of them. -/
theorem range_proj_restriction (W : ThreeManifoldField I G) :
    range (W.bundle.proj ∘ W.restriction) = (𝓡∂ 3).boundary W.carrier := by
  rw [← range_incl W, show W.bundle.proj ∘ W.restriction = W.incl ∘ W.boundary.bundle.proj from
    funext W.proj_restriction]
  exact W.boundary.bundle.surjective_proj.range_comp W.incl

/-- Cutting loses no point of the bundle, and the bundles over the two copies of the surface are
glued by the identity of the bundle over the surface. -/
theorem cut_glueMap {W : ThreeManifoldField I G} {S : SurfaceField I G} (C : W.Cut S) :
    Function.Surjective (W.bundle.proj ∘ C.glueMap) ∧
      ∀ q, C.glueMap (C.cut.restriction (C.plus.map q)) =
        C.glueMap (C.cut.restriction (C.minus.map q)) := by
  refine ⟨fun x => ?_, fun q => (congrFun C.glueMap_plus q).trans (congrFun C.glueMap_minus q).symm⟩
  obtain ⟨p, rfl⟩ := cut_glue_surjective C x
  obtain ⟨q, rfl⟩ := C.cut.bundle.surjective_proj p
  exact ⟨q, C.proj_glueMap q⟩

/-- Over the old boundary the bundle map is determined by the gluing, which takes it to the bundle
map of the boundary field. -/
theorem cut_old_map_unique {W : ThreeManifoldField I G} {S : SurfaceField I G} (C : W.Cut S)
    (h : SurfaceField.Hom W.boundary C.cut.boundary) (hb : h.base = C.old.base)
    (hm : C.glueMap ∘ C.cut.restriction ∘ h.map = W.restriction) : h.map = C.old.map := by
  funext q
  obtain ⟨g, hg⟩ := C.cut.boundary.bundle.exists_smul_eq
    ((h.proj_map q).trans ((congrFun hb _).trans (C.old.proj_map q).symm))
  have h1 := (congrFun C.glueMap_old q).trans (congrFun hm q).symm
  simp only [Function.comp_apply, ← hg, C.cut.mem_connectionMaps.2.1, C.glueMap_mem.2.1] at h1
  rw [← hg, W.bundle.eq_one_of_smul_eq h1, op_one, one_smul]

/-- The boundary of a cut manifold is the union of the old boundary and the two copies. -/
theorem cut_boundary_cover {W : ThreeManifoldField I G} {S : SurfaceField I G} (C : W.Cut S)
    (z : C.cut.boundary.surface.carrier) :
    z ∈ range C.old.base ∪ (range C.plus.base ∪ range C.minus.base) := by
  have hinj : Function.Injective C.cut.incl := C.cut.isBoundary.2.1.injective
  obtain ⟨-, ⟨-, -, -, he⟩, -, -, -, -, ⟨hp, hm, hpre, hi⟩, hb⟩ := C.isCutAlong
  have hz : C.cut.incl z ∈ (𝓡∂ 3).boundary C.cut.carrier := range_incl C.cut ▸ ⟨z, rfl⟩
  rw [hb] at hz
  rcases hz with hz | ⟨y, hy⟩ | ⟨y, hy⟩
  · have hz' : C.glue (C.cut.incl z) ∈ range W.incl := (range_incl W).symm ▸ hz
    obtain ⟨x, hx⟩ := hz'
    have hold : C.glue (C.cut.incl (C.old.base x)) = W.incl x := congrFun C.glue_old x
    have hnot : ∀ p, C.glue p = W.incl x → p ∈ (C.glue ⁻¹' range C.embedding)ᶜ := by
      rintro p hp ⟨y, hy⟩
      have h1 : (𝓡∂ 3).IsInteriorPoint (W.incl x) := by rw [← hp, ← hy]; exact he ⟨y, rfl⟩
      have h2 : W.incl x ∈ (𝓡∂ 3).boundary W.carrier := range_incl W ▸ ⟨x, rfl⟩
      exact ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 h2) h1
    exact Or.inl ⟨x, hinj (hi (hnot _ hold) (hnot _ hx.symm) (hold.trans hx))⟩
  · exact Or.inr (Or.inl ⟨y, hinj hy⟩)
  · exact Or.inr (Or.inr ⟨y, hinj hy⟩)

/-- The old boundary does not meet the first copy. -/
theorem cut_old_ne_plus {W : ThreeManifoldField I G} {S : SurfaceField I G} (C : W.Cut S)
    (x : W.boundary.surface.carrier) (y : S.surface.carrier) :
    C.old.base x ≠ C.plus.base y := fun h => by
  obtain ⟨-, ⟨-, -, -, he⟩, -, -, -, -, ⟨hp, -⟩, -⟩ := C.isCutAlong
  have h1 : W.incl x = C.embedding y := by
    rw [← congrFun C.glue_old x, ← congrFun hp y]
    exact congrArg (fun z => C.glue (C.cut.incl z)) h
  have h2 : W.incl x ∈ (𝓡∂ 3).boundary W.carrier := range_incl W ▸ ⟨x, rfl⟩
  exact ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 h2)
    (h1 ▸ he ⟨y, rfl⟩)

/-- The boundary of a cut manifold is the disjoint union of the old boundary and of the two
copies, the second with the opposite orientation. -/
theorem cut_boundary_diffeomorph {W : ThreeManifoldField I G} {S : SurfaceField I G}
    (C : W.Cut S) :
    ∃ Φ : (W.boundary.surface.carrier ⊕ (S.surface.carrier ⊕ S.surface.carrier)) ≃ₘ⟮𝓡 2, 𝓡 2⟯
        C.cut.boundary.surface.carrier,
      ⇑Φ = Sum.elim C.old.base (Sum.elim C.plus.base C.minus.base) ∧
        (W.boundary.surface.orientation.sum (S.surface.orientation.sum
          (-S.surface.orientation))).Preserves C.cut.boundary.surface.orientation Φ :=
  C.exists_diffeomorph_boundary

/-- A map of fields on three-manifolds takes boundary to boundary: none goes from the cut of a
closed manifold along a nonempty surface to that manifold, though the gluing pulls the connection
back. -/
theorem isEmpty_hom_cut {W : ThreeManifoldField I G} {S : SurfaceField I G} (C : W.Cut S)
    [IsEmpty W.boundary.surface.carrier] [Nonempty S.surface.carrier] :
    IsEmpty (ThreeManifoldField.Hom C.cut W) ∧
      C.glueMap ∈ PrincipalBundle.connectionMaps W.connection C.cut.connection :=
  ⟨⟨fun h => isEmptyElim (h.boundary.base (C.plus.base (Classical.arbitrary _)))⟩, C.glueMap_mem⟩

/-- Reversal is a functor: it takes the identity to the identity and composites to composites. -/
theorem iso_reverse_functorial {S'' S' S : SurfaceField I G} (h : SurfaceField.Iso S'' S')
    (k : SurfaceField.Iso S' S) :
    (SurfaceField.Iso.refl S).reverse = SurfaceField.Iso.refl S.reverse ∧
      (h.trans k).reverse = h.reverse.trans k.reverse :=
  ⟨SurfaceField.Iso.ext' rfl rfl, SurfaceField.Iso.ext' rfl rfl⟩

/-- Every isomorphism between the reversed fields is the reversal of exactly one isomorphism. -/
theorem iso_reverse_bijective (S' S : SurfaceField I G) :
    Function.Bijective
      (SurfaceField.Iso.reverse : SurfaceField.Iso S' S → SurfaceField.Iso S'.reverse S.reverse) :=
  SurfaceField.Iso.reverse_bijective

/-- A bundle map over an orientation-preserving diffeomorphism that pulls the connection back is
an isomorphism of fields in exactly one way: it induces the map over the boundary. -/
theorem existsUnique_iso {W' W : ThreeManifoldField I G}
    (f : W'.carrier ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ W.carrier) (hf : W'.orientation.Preserves W.orientation f)
    (φ : W'.bundle.E → W.bundle.E)
    (hφ : φ ∈ PrincipalBundle.connectionMaps W.connection W'.connection)
    (hp : ∀ p, W.bundle.proj (φ p) = f (W'.bundle.proj p)) :
    ∃! k : ThreeManifoldField.Iso W' W, ⇑k.base = f ∧ k.map = φ :=
  ThreeManifoldField.existsUnique_iso_of_map f hf hφ hp

/-- Maps of fields compose, with the composed maps over the boundaries. -/
theorem hom_comp {W'' W' W : ThreeManifoldField I G} (h : ThreeManifoldField.Hom W'' W')
    (k : ThreeManifoldField.Hom W' W) :
    ∃ m : ThreeManifoldField.Hom W'' W, m.base = k.base ∘ h.base ∧ m.map = k.map ∘ h.map ∧
      m.boundary.base = k.boundary.base ∘ h.boundary.base ∧
      m.boundary.map = k.boundary.map ∘ h.boundary.map :=
  ⟨k.comp h, rfl, rfl, rfl, rfl⟩

/-- The same connection over the three-manifold with the opposite orientation. -/
@[reducible] def reversedField (W : ThreeManifoldField I G) : ThreeManifoldField I G :=
  { W with
    orientation := -W.orientation
    boundary := W.boundary.reverse
    isBoundary := W.isBoundary.neg }

/-- Maps of fields on three-manifolds, closed ones too, preserve the orientation: none from a
nonempty field to the field with the opposite orientation covers the identity. -/
theorem threeManifoldHom_base_ne_id (W : ThreeManifoldField I G) [Nonempty W.carrier]
    (h : ThreeManifoldField.Hom W (reversedField W)) : h.base ≠ id := fun hid =>
  Manifold.Orientation.not_preserves_and_reverses W.orientation W.orientation id
    ⟨Manifold.Orientation.preserves_id_self _, hid ▸ h.preserves⟩

/-- The identity of a nonempty three-manifold, closed or not, carries no isomorphism of a field with
the field with the opposite orientation. -/
theorem threeManifoldIso_base_ne_id (W : ThreeManifoldField I G) [Nonempty W.carrier]
    (h : ThreeManifoldField.Iso W (reversedField W)) : ⇑h.base ≠ id := fun hid =>
  Manifold.Orientation.not_preserves_and_reverses W.orientation W.orientation id
    ⟨Manifold.Orientation.preserves_id_self _, hid ▸ h.preserves⟩

/-- The cut field and the gluing map of a cut of a nonempty field are those of no cut of the field
with the opposite orientation. -/
theorem cut_glue_ne_reversed {W : ThreeManifoldField I G} [Nonempty W.carrier]
    {S S' : SurfaceField I G} (C : W.Cut S) (C' : (reversedField W).Cut S') :
    (⟨C'.cut, C'.glue⟩ : Σ V : ThreeManifoldField I G, V.carrier → W.carrier) ≠
      ⟨C.cut, C.glue⟩ := fun h => by
  obtain ⟨p, -⟩ := cut_glue_surjective C (Classical.arbitrary W.carrier)
  exact (C.preserves p).not_preservesAt_neg ((congrArg (fun q : Σ V : ThreeManifoldField I G,
    V.carrier → W.carrier => q.1.orientation.Preserves (-W.orientation) q.2) h).mp C'.preserves p)

/-- A field on a manifold without boundary points has the empty boundary field. -/
theorem isEmpty_boundary (W : ThreeManifoldField I G) (h : (𝓡∂ 3).boundary W.carrier = ∅) :
    IsEmpty W.boundary.surface.carrier :=
  ⟨fun x => Set.notMem_empty _ (h ▸ W.isBoundary.2.2.1 ▸ Set.mem_range_self x)⟩

/-- The boundary is oriented outward normal first: a nonempty boundary field with the opposite
orientation is not the boundary. -/
theorem not_isBoundary_neg (W : ThreeManifoldField I G) [Nonempty W.boundary.surface.carrier] :
    ¬ W.boundary.reverse.surface.orientation.IsBoundary W.incl W.orientation :=
  W.isBoundary.not_neg

/-- Every point of a disjoint union of fields on three-manifolds lies in one of the parts. -/
theorem isUnion_cover {W₁ W₂ W : ThreeManifoldField I G} {h₁ : ThreeManifoldField.Hom W₁ W}
    {h₂ : ThreeManifoldField.Hom W₂ W} (hu : ThreeManifoldField.IsUnion h₁ h₂) (x : W.carrier) :
    x ∈ range h₁.base ∨ x ∈ range h₂.base :=
  hu.1.codisjoint.top_le (mem_univ x)

end General

attribute [local instance] Manifold.connectedSpace_sphere

/-- The two-sphere. -/
abbrev sphere : BordismB.ClosedOrientedManifold 2 where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  orientation := Manifold.sphereOrientation 2

/-- The field of the trivial group on the three-ball: the example. -/
@[reducible] def ballField : ThreeManifoldField (𝓡 0) Unit where
  carrier := Manifold.ClosedBall 3
  orientation := Manifold.ClosedBall.orientation 3
  EP := EuclideanSpace ℝ (Fin 3)
  HP := EuclideanHalfSpace 3
  IP := 𝓡∂ 3
  bundle := bundle (Manifold.ClosedBall 3)
  isSmooth := isSmooth (Manifold.ClosedBall 3) (𝓡∂ 3)
  connection := 0
  isConnection := isConnection (Manifold.ClosedBall 3) (𝓡∂ 3)
  boundary := surfaceField sphere
  incl := Manifold.ClosedBall.sphereInclusion 2
  contMDiff_incl := Manifold.ClosedBall.contMDiff_sphereInclusion 2
  isBoundary := Manifold.ClosedBall.isBoundary_sphereInclusion 2
  restriction := Manifold.ClosedBall.sphereInclusion 2
  mem_connectionMaps := mem_connectionMaps (Manifold.ClosedBall.contMDiff_sphereInclusion 2)
  proj_restriction _ := rfl

/-- With the other orientation the sphere is not the boundary field of the ball. -/
theorem not_isBoundary_reverse :
    ¬ ballField.boundary.reverse.surface.orientation.IsBoundary ballField.incl
      ballField.orientation :=
  have : Nonempty ballField.boundary.surface.carrier :=
    inferInstanceAs (Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  ballField.isBoundary.not_neg

/-- The identity of the ball's field. -/
abbrev ballId : ThreeManifoldField.Hom ballField ballField where
  base := id
  contMDiff_base := contMDiff_id
  injective_base := Function.injective_id
  preserves := Manifold.Orientation.preserves_id_self _
  map := id
  mem_connectionMaps := mem_connectionMaps contMDiff_id
  proj_map _ := rfl
  boundary := idHom _
  incl_boundary := rfl
  restriction_boundary := rfl

/-- The ball is not two copies of itself. -/
theorem not_isUnion_ball : ¬ ThreeManifoldField.IsUnion ballId ballId := fun h =>
  Set.disjoint_left.1 h.1.disjoint ⟨Manifold.ClosedBall.sphereInclusion 2
    (Classical.arbitrary (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)), rfl⟩ ⟨_, rfl⟩

/-- The identity is an isomorphism of the ball's field. -/
theorem nonempty_iso_ball : Nonempty (ThreeManifoldField.Iso ballField ballField) :=
  ⟨{ base := Diffeomorph.refl (𝓡∂ 3) _ ∞
     preserves := Manifold.Orientation.preserves_id_self _
     map := id
     mem_connectionMaps := mem_connectionMaps contMDiff_id
     proj_map := fun _ => rfl
     boundary :=
      { base := Diffeomorph.refl (𝓡 2) _ ∞
        preserves := Manifold.Orientation.preserves_id_self _
        map := id
        mem_connectionMaps := mem_connectionMaps contMDiff_id
        proj_map := fun _ => rfl }
     incl_boundary := rfl
     restriction_boundary := rfl }⟩

/-- The ball cut along the empty surface is the ball. -/
theorem nonempty_cut : Nonempty (ballField.Cut emptySurfaceField) := by
  refine ⟨{
    embedding := fun x => isEmptyElim x
    embeddingMap := fun q => isEmptyElim q
    embeddingMap_mem := ⟨fun q => isEmptyElim q, fun _ q => isEmptyElim q,
      fun q => isEmptyElim q⟩
    proj_embeddingMap := fun q => isEmptyElim q
    cut := ballField
    glue := id
    preserves := Manifold.Orientation.preserves_id_self _
    glueMap := id
    glueMap_mem := mem_connectionMaps contMDiff_id
    proj_glueMap := fun _ => rfl
    old := idHom _
    plus := emptyHom emptySurfaceField _
    minus := emptyHom emptySurfaceField.reverse _
    isCutAlong := ⟨by simp, ⟨fun x => isEmptyElim x, Topology.IsEmbedding.of_subsingleton _,
        fun x => isEmptyElim x, fun p ⟨x, hx⟩ => isEmptyElim x⟩,
      ⟨fun x => isEmptyElim x, Topology.IsEmbedding.of_subsingleton _, fun x => isEmptyElim x⟩,
      ⟨fun x => isEmptyElim x, Topology.IsEmbedding.of_subsingleton _, fun x => isEmptyElim x⟩,
      by simp [Set.range_eq_empty],
      ⟨contMDiff_id, isProperMap_id, Function.surjective_id, fun x => by
        rw [mfderiv_id]; exact Function.bijective_id⟩,
      ⟨funext fun x => isEmptyElim x, funext fun x => isEmptyElim x,
        by simp [Set.range_eq_empty], Set.injOn_id _⟩,
      by simp [Set.range_eq_empty]⟩
    glue_old := rfl
    glueMap_old := rfl
    glueMap_plus := funext fun q => isEmptyElim q
    glueMap_minus := funext fun q => isEmptyElim q }⟩

open ChernSimons.UnitsProduct in
/-- Over the units of `ℝ`: a union of two product fields, and one part with an empty field that
is no union. -/
theorem exists_isUnion_units :
    SurfaceField.IsUnion (inlHom ℝ sphere sphere) (inrHom ℝ sphere sphere) ∧
      ¬ SurfaceField.IsUnion (inlHom ℝ sphere sphere)
        (UnitsProduct.emptyHom ℝ sphere sphere) :=
  have : Nonempty sphere.carrier :=
    inferInstanceAs (Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  ⟨isUnion_surfaceHom ℝ sphere sphere, not_isUnion_missing ℝ sphere sphere⟩

open ChernSimons.UnitsProduct in
attribute [local instance] PrincipalBundle.rightMulAction in
/-- Over the units of `ℝ` there is a field on a closed three-manifold with a cut along a nonempty
surface; the cut field has boundary and so has no map to it, let alone an isomorphism. -/
theorem exists_closed_cut_units :
    ∃ (W : ThreeManifoldField 𝓘(ℝ, ℝ) ℝˣ) (S : SurfaceField 𝓘(ℝ, ℝ) ℝˣ) (C : W.Cut S),
      IsEmpty W.boundary.surface.carrier ∧ Nonempty S.surface.carrier ∧
        IsEmpty (ThreeManifoldField.Hom C.cut W) ∧ IsEmpty (ThreeManifoldField.Iso C.cut W) :=
  have : Nonempty sphere.carrier :=
    inferInstanceAs (Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  ⟨UnitsProduct.circleField ℝ sphere, UnitsProduct.surfaceField ℝ sphere, circleCut ℝ sphere,
    inferInstanceAs (IsEmpty (BordismB.ClosedOrientedManifold.empty 2).carrier), this,
    haveI : IsEmpty (UnitsProduct.circleField ℝ sphere).boundary.surface.carrier :=
      inferInstanceAs (IsEmpty (BordismB.ClosedOrientedManifold.empty 2).carrier)
    (isEmpty_hom_cut (circleCut ℝ sphere)).1,
    isEmpty_iso_cylinderField_circleField ℝ sphere⟩

open ChernSimons.UnitsTorus ChernSimons.UnitsGauge in
attribute [local instance] PrincipalBundle.rightMulAction in
/-- A reversed translation is a translation between the reversed fields, and `dx` and zero stay
apart over the torus with the opposite orientation. -/
theorem exists_reverse_units :
    (∀ (A : Manifold.FlatTorus 2 → Plane →L[ℝ] ℝ)
      (hA : ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] ℝ) ∞ A) (a : Manifold.FlatTorus 2),
      ∃ h : SurfaceField.Iso ((torusUnits ℝ).field (ofPotential (fun x => A (a + x))
        (contMDiff_comp_add a hA))) ((torusUnits ℝ).field (ofPotential A hA)),
        ∀ x, h.reverse.base x = a + x) ∧
    ¬ ∃ h : SurfaceField.Iso ((torusUnits ℝ).field dx).reverse
      ((torusUnits ℝ).field (zero ℝ)).reverse, ⇑h.base = id := by
  refine ⟨fun A hA a => exists_iso_translate a hA, fun ⟨h, hh⟩ => ?_⟩
  obtain ⟨k, rfl⟩ := SurfaceField.Iso.reverse_bijective.2 h
  exact not_exists_iso_dx ⟨k, hh⟩

open ChernSimons.UnitsTorus ChernSimons.UnitsGauge ChernSimons.UnitsTwist in
attribute [local instance] PrincipalBundle.rightMulAction in
/-- Each connection over the torus gives a field on the cylinder over the torus: its boundary
field is the disjoint union of the connection and its reversal, and its connection is not
zero. -/
theorem exists_cylinder_units (A : (torusUnits ℝ).Connection) :
    ∃ (W : ThreeManifoldField 𝓘(ℝ, ℝ) ℝˣ)
      (top : SurfaceField.Hom ((torusUnits ℝ).field A) W.boundary)
      (bottom : SurfaceField.Hom ((torusUnits ℝ).field A).reverse W.boundary),
      SurfaceField.IsUnion top bottom ∧ W.connection ≠ 0 := by
  refine ⟨plainField ℝ A, topEnd A, bottomEnd A, isUnion_ends A, fun h => ?_⟩
  have hv := (plainField ℝ A).isConnection.vertical
    (((BordismB.cylinder torus).bendIn.outEnd (Sum.inl (Manifold.FlatTorus.proj 0)), 1) :
      (PrincipalBundle.productUnits Cylinder ℝ).E) (1 : ℝ)
  rw [h] at hv
  exact zero_ne_one (α := ℝ) hv

open ChernSimons.UnitsTorus ChernSimons.UnitsGauge ChernSimons.UnitsTwist in
attribute [local instance] PrincipalBundle.rightMulAction in
/-- On the cylinder over the torus the gauge transformation `exp ∘ wave` relates two connections:
it is an isomorphism from the one that it pulls back, and its inverse is none in that direction.
The connections pulled back from `dx` and from zero are related by no isomorphism over the
identity. -/
theorem exists_iso_units :
    (∃ k : ThreeManifoldField.Iso (UnitsTwist.cylinderField (zero ℝ) contMDiff_expWave)
        (plainField ℝ (zero ℝ)),
      ⇑k.base = id ∧ k.map = fun q => (q.1, expWave (side q.1) * q.2)) ∧
    (¬ ∃ k : ThreeManifoldField.Iso (UnitsTwist.cylinderField (zero ℝ) contMDiff_expWave)
        (plainField ℝ (zero ℝ)),
      ⇑k.base = id ∧ k.map = fun q => (q.1, (expWave (side q.1))⁻¹ * q.2)) ∧
    ¬ ∃ k : ThreeManifoldField.Iso (plainField ℝ dx) (plainField ℝ (zero ℝ)), ⇑k.base = id :=
  ⟨exists_iso_cylinder_gauge, not_exists_iso_cylinder_inv, not_exists_iso_cylinder_dx⟩

open ChernSimons.UnitsTorus ChernSimons.UnitsGauge ChernSimons.UnitsTwist in
attribute [local instance] PrincipalBundle.rightMulAction in
/-- Two fields on cylinders, with different connections and nonempty boundaries, have a disjoint
union; with a third part that they miss they make none, though they do not meet. -/
theorem exists_isUnion_threeManifold :
    (∃ (W₁ W₂ W : ThreeManifoldField 𝓘(ℝ, ℝ) ℝˣ) (h₁ : ThreeManifoldField.Hom W₁ W)
        (h₂ : ThreeManifoldField.Hom W₂ W),
      ThreeManifoldField.IsUnion h₁ h₂ ∧ Nonempty W₁.boundary.surface.carrier ∧
        Nonempty W₂.boundary.surface.carrier) ∧
    ∃ (W₁ W₂ W : ThreeManifoldField 𝓘(ℝ, ℝ) ℝˣ) (h₁ : ThreeManifoldField.Hom W₁ W)
        (h₂ : ThreeManifoldField.Hom W₂ W),
      Disjoint (range h₁.base) (range h₂.base) ∧ ¬ ThreeManifoldField.IsUnion h₁ h₂ := by
  have hj := (BordismB.cylinder torus).bendIn.contMDiff_outEnd
  have hb := (BordismB.cylinder torus).bendIn.isBoundary_outEnd_of_empty
  have h1 : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun _ : Cylinder => (1 : ℝˣ)) := contMDiff_const
  have hu := contMDiff_expWave.comp contMDiff_side
  have hΘ := (zero ℝ).2
  refine ⟨⟨_, _, _,
      inlHom (N := Manifold.FlatTorus 2) (IN := 𝓡 2) hΘ hj hj hb hb contMDiff_side contMDiff_side
        hu h1,
      inrHom (N := Manifold.FlatTorus 2) (IN := 𝓡 2) hΘ hj hj hb hb contMDiff_side contMDiff_side
        hu h1,
      UnitsTwist.isUnion_sum (N := Manifold.FlatTorus 2) (IN := 𝓡 2) hΘ hj hj hb hb contMDiff_side
        contMDiff_side hu h1,
      ⟨Sum.inl (Manifold.FlatTorus.proj 0)⟩, ⟨Sum.inl (Manifold.FlatTorus.proj 0)⟩⟩, ?_⟩
  refine ⟨_, _, _,
    (inlHom (N := Manifold.FlatTorus 2) (IN := 𝓡 2) hΘ (hj.sumMap hj) hj (hb.sumMap hb) hb
      (contMDiff_side.sumElim contMDiff_side) contMDiff_side (hu.sumElim h1) h1).comp
      (inlHom (N := Manifold.FlatTorus 2) (IN := 𝓡 2) hΘ hj hj hb hb contMDiff_side contMDiff_side
        hu h1),
    inrHom (N := Manifold.FlatTorus 2) (IN := 𝓡 2) hΘ (hj.sumMap hj) hj (hb.sumMap hb) hb
      (contMDiff_side.sumElim contMDiff_side) contMDiff_side (hu.sumElim h1) h1,
    Set.disjoint_left.2 ?_, fun h => ?_⟩
  · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Sum.inr_ne_inl hy
  · rcases h.1.codisjoint.top_le (mem_univ (Sum.inl (Sum.inr
        ((BordismB.cylinder torus).bendIn.outEnd (Sum.inl (Manifold.FlatTorus.proj 0))))))
      with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact Sum.inl_ne_inr (Sum.inl_injective hx)
    · exact Sum.inr_ne_inl hx

open ChernSimons.TrivialisedFields in
attribute [local instance] PrincipalBundle.rightMulAction in
/-- For the compact group `U(1)` the gauge transformation by the loop of the first angle is an
isomorphism on `[0, 1] × T²` from the connection of that loop to the product connection.  The
identity is none, and the same map is none in the other direction. -/
theorem exists_iso_circle :
    ∃ h : ThreeManifoldField.Iso (loopField (𝓡 1) (φ := (id : Circle → Circle)) contMDiff_id)
        (standardField (𝓡 1) (G := Circle)),
      (∃ q, (h.map q).2 ≠ q.2) ∧
      (¬ ∃ k : ThreeManifoldField.Iso (loopField (𝓡 1) (φ := (id : Circle → Circle)) contMDiff_id)
        (standardField (𝓡 1) (G := Circle)), k.map = id) ∧
      ¬ ∃ k : ThreeManifoldField.Iso (standardField (𝓡 1) (G := Circle))
        (loopField (𝓡 1) (φ := (id : Circle → Circle)) contMDiff_id), k.map = h.map :=
  exists_iso_torusCylinder_circle

end

end ChernSimons.FieldSanity
