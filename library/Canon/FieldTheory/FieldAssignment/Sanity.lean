/-
Tests for assignments of fields.
-/
import Canon.FieldTheory.FieldAssignment
import Canon.Lemmas.FiniteGauge.FlatConnection
import Canon.Lemmas.FiniteGauge.SimplyConnectedTransport
import Canon.Lemmas.LocalFields.Descent
import Canon.Lemmas.LocalFields.FiberSquare
import Canon.Lemmas.LocalFields.MapsSheaf
import Canon.Lemmas.LocalFields.OverPoint
import Canon.Lemmas.LocalFields.SheafElements
import Canon.Lemmas.LocalFields.SpacetimeClass
import Canon.Lemmas.LocalFields.SpacetimeExamples

/-!
# Tests for assignments of fields

* Locality, for every assignment of fields, every gluing and every object `U` of parameters: two
  fields on the pieces of a glued bordism that agree on the manifold between them are glued from a
  field; an isomorphism of fields on the glued bordism is determined by its two restrictions, and
  compatible isomorphisms of the pieces glue; the restrictions of a field on the glued bordism to
  the two ends are those of its pieces, so that the correspondence of the glued bordism is the
  composite of the correspondences of the pieces.
* Fields form a stack: families of fields over the members of a cover of `U` that fit together come
  from a family over `U`.
* The source's example, a gauge theory with a discrete gauge group: the fields are the flat
  connections, their isomorphisms the gauge transformations, and the restrictions are the
  pull-backs; a field has automorphisms other than the identity.
* The fields of a sigma model, the continuous maps to a target space, over the site of the smooth
  manifolds and on any class of spacetimes.
* What fails: a parameter with two values on every bordism, with nothing on the closed manifolds, is
  not an assignment of fields, since a glued bordism would have four fields.
-/

namespace BordismB.FieldAssignmentSanity

open CategoryTheory FiniteGauge FurtherNotions

open scoped Manifold

universe v' u' v u w

noncomputable section

section General

variable {m : ℕ} {𝒢 : SpacetimeClass.{w} m} {𝒮 : Type u} [Category.{v} 𝒮]
  {J : GrothendieckTopology 𝒮} (F : FieldAssignment.{v', u'} 𝒢 J) {Y₀ Y₁ Y₂ : 𝒢.Boundary}
  {X : 𝒢.Bordism Y₀ Y₁} {X' : 𝒢.Bordism Y₁ Y₂} {Z : 𝒢.Bordism Y₀ Y₂} {U : 𝒮}

/-- The fields on the bordism `X` with parameters in `U`. -/
abbrev Fields (X : 𝒢.Bordism Y₀ Y₁) (U : 𝒮) : Type u' :=
  (F.fields (𝒢.spacetime X)).p.Fiber U

/-- The restriction of a field on a bordism to the incoming boundary. -/
abbrev src (Φ : Fields F X U) : (F.boundaryFields Y₀).p.Fiber U :=
  (mapFiber (F.source X) U).obj Φ

/-- The restriction of a field on a bordism to the outgoing boundary. -/
abbrev tgt (Φ : Fields F X U) : (F.boundaryFields Y₁).p.Fiber U :=
  (mapFiber (F.target X) U).obj Φ

/-- The first piece of a field on a glued bordism. -/
abbrev left (g : 𝒢.Gluing X X' Z) (Φ : Fields F Z U) : Fields F X U :=
  (mapFiber (F.restrictLeft g) U).obj Φ

/-- The second piece of a field on a glued bordism. -/
abbrev right (g : 𝒢.Gluing X X' Z) (Φ : Fields F Z U) : Fields F X' U :=
  (mapFiber (F.restrictRight g) U).obj Φ

/-- The isomorphism between the restrictions of the two pieces to the manifold between them. -/
abbrev seam (g : 𝒢.Gluing X X' Z) (Φ : Fields F Z U) :
    tgt F (left F g Φ) ≅ src F (right F g Φ) :=
  squareIso (F.seam g) Φ

/-- Property. Fields glue: a field on `X` and a field on `X'` with isomorphic restrictions to
`Y₁` are, up to isomorphism, the two pieces of a field on the glued bordism, and the given
isomorphism `φ` is then the one between the restrictions of its two pieces. -/
theorem exists_field_restrict_seam (g : 𝒢.Gluing X X' Z) (Φ₁ : Fields F X U)
    (Φ₂ : Fields F X' U) (φ : tgt F Φ₁ ≅ src F Φ₂) :
    ∃ (Φ : Fields F Z U) (a : left F g Φ ≅ Φ₁) (b : right F g Φ ≅ Φ₂),
      (mapFiber (F.target X) U).map a.hom ≫ φ.hom =
        (seam F g Φ).hom ≫ (mapFiber (F.source X') U).map b.hom := by
  have := F.isEquivalence_toFiberProduct g
  have := F.isStack_fields (𝒢.spacetime Z)
  exact exists_fiber_iso (F.seam g) Φ₁ Φ₂ φ

/-- Property. An isomorphism of fields on a glued bordism is determined by its restrictions
to the two pieces. -/
theorem hom_ext_restrict (g : 𝒢.Gluing X X' Z) {Φ Ψ : Fields F Z U} (f f' : Φ ⟶ Ψ)
    (h₁ : (mapFiber (F.restrictLeft g) U).map f = (mapFiber (F.restrictLeft g) U).map f')
    (h₂ : (mapFiber (F.restrictRight g) U).map f = (mapFiber (F.restrictRight g) U).map f') :
    f = f' := by
  have := F.isEquivalence_toFiberProduct g
  exact Subtype.ext (hom_ext_of_faithful (F.seam g) (congrArg Subtype.val h₁)
    (congrArg Subtype.val h₂))

/-- Property. Isomorphisms of fields glue: isomorphisms between the pieces of two fields on a
glued bordism which agree on the manifold between them are the restrictions of exactly one
isomorphism of the fields. -/
theorem existsUnique_hom_restrict (g : 𝒢.Gluing X X' Z) {Φ Ψ : Fields F Z U}
    (a : left F g Φ ⟶ left F g Ψ) (b : right F g Φ ⟶ right F g Ψ)
    (w : (mapFiber (F.target X) U).map a ≫ (seam F g Ψ).hom =
      (seam F g Φ).hom ≫ (mapFiber (F.source X') U).map b) :
    ∃! f : Φ ⟶ Ψ, (mapFiber (F.restrictLeft g) U).map f = a ∧
      (mapFiber (F.restrictRight g) U).map f = b := by
  have := F.isEquivalence_toFiberProduct g
  obtain ⟨χ, h₁, h₂⟩ := exists_map_eq_of_full (F.seam g) a.1 b.1 (congrArg Subtype.val w)
  have hχ : (F.fields (𝒢.spacetime Z)).p.IsHomLift (𝟙 U) χ := by
    have : (F.fields (𝒢.spacetime X)).p.IsHomLift (𝟙 U) ((F.restrictLeft g).map χ) := h₁ ▸ a.2
    exact (F.restrictLeft g).isHomLift_map (𝟙 U) χ
  refine ⟨⟨χ, hχ⟩, ⟨Subtype.ext h₁, Subtype.ext h₂⟩, fun f hf => ?_⟩
  exact hom_ext_restrict F g _ _ (hf.1.trans (Subtype.ext h₁).symm)
    (hf.2.trans (Subtype.ext h₂).symm)

/-- Property. The restriction of a field on a glued bordism to the incoming boundary is the
restriction of its piece on `X`. -/
theorem nonempty_iso_src_left (g : 𝒢.Gluing X X' Z) (Φ : Fields F Z U) :
    Nonempty (src F (left F g Φ) ≅ src F Φ) :=
  (F.source_restriction g).map fun e => mapFiberIso e Φ

/-- Property. The restriction of a field on a glued bordism to the outgoing boundary is the
restriction of its piece on `X'`. -/
theorem nonempty_iso_tgt_right (g : 𝒢.Gluing X X' Z) (Φ : Fields F Z U) :
    Nonempty (tgt F (right F g Φ) ≅ tgt F Φ) :=
  (F.target_restriction g).map fun e => mapFiberIso e Φ

/-- Property. The correspondence of a glued bordism is the composite of the correspondences of its
pieces: two fields on the pieces with isomorphic restrictions to `Y₁` are, up to isomorphism, the
pieces of a field on the glued bordism whose restriction to the incoming boundary `Y₀` is that of
the field on `X`, and whose restriction to the outgoing boundary `Y₂` is that of the field on
`X'`. -/
theorem exists_field_restrict_ends (g : 𝒢.Gluing X X' Z) (Φ₁ : Fields F X U) (Φ₂ : Fields F X' U)
    (φ : tgt F Φ₁ ≅ src F Φ₂) :
    ∃ Φ : Fields F Z U, Nonempty (left F g Φ ≅ Φ₁) ∧ Nonempty (right F g Φ ≅ Φ₂) ∧
      Nonempty (src F Φ ≅ src F Φ₁) ∧ Nonempty (tgt F Φ ≅ tgt F Φ₂) := by
  obtain ⟨Φ, a, b, -⟩ := exists_field_restrict_seam F g Φ₁ Φ₂ φ
  obtain ⟨e⟩ := nonempty_iso_src_left F g Φ
  obtain ⟨e'⟩ := nonempty_iso_tgt_right F g Φ
  exact ⟨Φ, ⟨a⟩, ⟨b⟩, ⟨e.symm ≪≫ (mapFiber (F.source X) U).mapIso a⟩,
    ⟨e'.symm ≪≫ (mapFiber (F.target X') U).mapIso b⟩⟩

/-- Property. Families of fields glue: fields on `X` over the members of a covering sieve of `U`,
with compatible maps between them, are the restrictions of a field over `U`. -/
theorem exists_field_of_cover {R : Sieve U} (hR : R ∈ J U)
    (D : R.arrows.category ⥤ (F.fields (𝒢.spacetime X)).obj)
    (hD : D ⋙ (F.fields (𝒢.spacetime X)).p = R.arrows.diagram) :
    ∃ (Φ : Fields F X U) (φ : ∀ j, D.obj j ⟶ Φ.1),
      (∀ j, (F.fields (𝒢.spacetime X)).p.IsHomLift j.obj.hom (φ j)) ∧
        ∀ {i j : R.arrows.category} (u : i ⟶ j), D.map u ≫ φ j = φ i := by
  have := F.isStack_fields (𝒢.spacetime X)
  exact exists_glued_of_isStack hR D hD

/-- Fails. If all fields on `Y₁` are isomorphic and each of the two pieces has two fields that
are not isomorphic, then the fields on the glued bordism are not exhausted by two of them up
to isomorphism: the four pairs give four fields, no two of them isomorphic. -/
theorem not_exists_two_fields (g : 𝒢.Gluing X X' Z)
    (hY : ∀ a b : (F.boundaryFields Y₁).p.Fiber U, Nonempty (a ≅ b)) (Φ₀ Φ₁ : Fields F X U)
    (hΦ : IsEmpty (Φ₀ ≅ Φ₁)) (Φ₀' Φ₁' : Fields F X' U) (hΦ' : IsEmpty (Φ₀' ≅ Φ₁')) :
    ¬ ∃ Ψ₀ Ψ₁ : Fields F Z U, ∀ Φ : Fields F Z U, Nonempty (Φ ≅ Ψ₀) ∨ Nonempty (Φ ≅ Ψ₁) := by
  rintro ⟨Ψ₀, Ψ₁, hΨ⟩
  obtain ⟨A, a, a', -⟩ := exists_field_restrict_seam F g Φ₀ Φ₀' (hY _ _).some
  obtain ⟨B, b, b', -⟩ := exists_field_restrict_seam F g Φ₀ Φ₁' (hY _ _).some
  obtain ⟨C, c, c', -⟩ := exists_field_restrict_seam F g Φ₁ Φ₀' (hY _ _).some
  have hAB : IsEmpty (A ≅ B) :=
    ⟨fun e => hΦ'.false (a'.symm ≪≫ (mapFiber (F.restrictRight g) U).mapIso e ≪≫ b')⟩
  have hAC : IsEmpty (A ≅ C) :=
    ⟨fun e => hΦ.false (a.symm ≪≫ (mapFiber (F.restrictLeft g) U).mapIso e ≪≫ c)⟩
  have hBC : IsEmpty (B ≅ C) :=
    ⟨fun e => hΦ.false (b.symm ≪≫ (mapFiber (F.restrictLeft g) U).mapIso e ≪≫ c)⟩
  rcases hΨ A with ⟨⟨eA⟩⟩ | ⟨⟨eA⟩⟩ <;> rcases hΨ B with ⟨⟨eB⟩⟩ | ⟨⟨eB⟩⟩ <;>
    rcases hΨ C with ⟨⟨eC⟩⟩ | ⟨⟨eC⟩⟩
  · exact hAB.false (eA ≪≫ eB.symm)
  · exact hAB.false (eA ≪≫ eB.symm)
  · exact hAC.false (eA ≪≫ eC.symm)
  · exact hBC.false (eB ≪≫ eC.symm)
  · exact hBC.false (eB ≪≫ eC.symm)
  · exact hAC.false (eA ≪≫ eC.symm)
  · exact hAB.false (eA ≪≫ eB.symm)
  · exact hAB.false (eA ≪≫ eB.symm)

variable (𝒢 J) in
/-- Fails. A parameter with two values is not a local field: on a class of spacetimes with a
bordism from some closed manifold to itself there is no assignment of fields with all fields on a
closed manifold isomorphic and, on every bordism, two fields that are not isomorphic and exhaust
the fields up to isomorphism. -/
theorem not_exists_fieldAssignment_two_fields {Y : 𝒢.Boundary} (X : 𝒢.Bordism Y Y) (U : 𝒮) :
    ¬ ∃ F : FieldAssignment.{v', u'} 𝒢 J,
      (∀ (Y : 𝒢.Boundary) (a b : (F.boundaryFields Y).p.Fiber U), Nonempty (a ≅ b)) ∧
      ∀ {Y₀ Y₁ : 𝒢.Boundary} (X : 𝒢.Bordism Y₀ Y₁), ∃ Ψ₀ Ψ₁ : Fields F X U,
        IsEmpty (Ψ₀ ≅ Ψ₁) ∧ ∀ Φ : Fields F X U, Nonempty (Φ ≅ Ψ₀) ∨ Nonempty (Φ ≅ Ψ₁) := by
  rintro ⟨F, hY, hX⟩
  obtain ⟨Z, ⟨g⟩⟩ := 𝒢.exists_gluing X X
  obtain ⟨Φ₀, Φ₁, hΦ, -⟩ := hX X
  obtain ⟨Ψ₀, Ψ₁, -, hΨ⟩ := hX Z
  exact not_exists_two_fields F g (hY Y) Φ₀ Φ₁ hΦ Φ₀ Φ₁ hΦ ⟨Ψ₀, Ψ₁, hΨ⟩

end General

section Gauge

/-- The fields of the gauge theory with the discrete gauge group `Γ`, in dimension `m + 1`: on every
oriented manifold the groupoid of the flat connections, with the gauge transformations as their
isomorphisms and with the restrictions to the ends of a bordism and to the pieces of a glued
bordism.  Flat connections of a discrete group have no families other than those over one point, so
the site is the point and the stacks are groupoids. -/
def gaugeFields (Γ : Type u) [Group Γ] (m : ℕ) : FieldAssignment (SpacetimeClass.oriented m)
    (⊥ : GrothendieckTopology (Discrete PUnit.{1})) where
  boundaryFields Y := overPoint (FlatConnection Y.carrier Γ)
  fields X := overPoint (FlatConnection X.carrier Γ)
  isStack_boundaryFields _ := isStackInGroupoids_bot _
  isStack_fields _ := isStackInGroupoids_bot _
  source X := overPointMap (FlatConnection.comap Γ X.inEnd)
  target X := overPointMap (FlatConnection.comap Γ X.outEnd)
  restrictLeft g := overPointMap (FlatConnection.gluingSquare Γ g.2).fst
  restrictRight g := overPointMap (FlatConnection.gluingSquare Γ g.2).snd
  seam g := overPointSquare (FlatConnection.gluingSquare Γ g.2).iso
  isEquivalence_toFiberProduct g :=
    isEquivalence_overPointSquare _ (FlatConnection.isEquivalence_gluingSquare g.2)
  source_restriction g := ⟨overPointIso (G := FlatConnection _ Γ) (H := FlatConnection _ Γ)
    (eqToIso (FlatConnection.comap_left_comap_inEnd g.2))⟩
  target_restriction g := ⟨overPointIso (G := FlatConnection _ Γ) (H := FlatConnection _ Γ)
    (eqToIso (FlatConnection.comap_right_comap_outEnd g.2))⟩

variable {m : ℕ} (Γ : Type u) [Group Γ] {Y₀ Y₁ Y₂ : ClosedOrientedManifold m}
  {X : BordismB Y₀ Y₁} {X' : BordismB Y₁ Y₂} {Z : BordismB Y₀ Y₂}

/-- Example (the source's kind: in a gauge theory the gauge transformations are the morphisms
of fields).  For the gauge theory with the discrete gauge group `Γ`, a field on a bordism is
a flat connection, and its restrictions to the incoming and the outgoing boundary are the
pull-backs of its transport along the inclusions of the two ends. -/
theorem gaugeFields_source_target (X : BordismB Y₀ Y₁) (ρ : FlatConnection X.carrier Γ) :
    (((gaugeFields Γ m).source X).obj ρ : FlatConnection Y₀.carrier Γ).transport =
        ρ.transport.comap X.inEnd ∧
      (((gaugeFields Γ m).target X).obj ρ : FlatConnection Y₁.carrier Γ).transport =
        ρ.transport.comap X.outEnd :=
  ⟨rfl, rfl⟩

/-- Example. In the gauge theory, a morphism of fields is a gauge transformation: there is
one from `ρ` to `ρ'` exactly when there is a function `k` from the spacetime to the group with
`ρ' γ = (k x)⁻¹ * ρ γ * k y` for every path `γ` from `x` to `y`. -/
theorem gaugeFields_nonempty_hom_iff (X : Manifold.OrientedManifold.{0} (𝓡∂ (m + 1)))
    (ρ ρ' : ((gaugeFields Γ m).fields X).obj) :
    Nonempty (ρ ⟶ ρ') ↔ ∃ k : X.carrier → Γ, ∀ {x y : X.carrier} (γ : Path x y),
      (ρ' : FlatConnection X.carrier Γ).transport.toFun γ =
        (k x)⁻¹ * (ρ : FlatConnection X.carrier Γ).transport.toFun γ * k y := by
  constructor
  · rintro ⟨f⟩
    exact ⟨FlatConnection.Hom.toFun f, fun γ => by
      rw [← FlatConnection.Hom.gauge_eq f]
      rfl⟩
  · rintro ⟨k, hk⟩
    refine ⟨(⟨k, ?_⟩ : FlatConnection.Hom (ρ : FlatConnection X.carrier Γ) ρ')⟩
    cases hρ' : (ρ' : FlatConnection X.carrier Γ).transport
    cases hρ : (ρ : FlatConnection X.carrier Γ).transport
    simp only [PathTransport.gauge, PathTransport.mk.injEq]
    funext x y γ
    have := hk γ
    rw [hρ', hρ] at this
    exact this.symm

/-- Example. In the gauge theory a field on a glued bordism is a pair of fields on the two
pieces that agree on the seam: two flat connections on `X` and on `X'` with the same
restriction to `Y₁` are the two pieces of exactly one flat connection on the glued bordism. -/
theorem gaugeFields_existsUnique_restrict (g : (SpacetimeClass.oriented m).Gluing X X' Z)
    (ρ₁ : FlatConnection X.carrier Γ) (ρ₂ : FlatConnection X'.carrier Γ)
    (h₁₂ : ((gaugeFields Γ m).target X).obj ρ₁ = ((gaugeFields Γ m).source X').obj ρ₂) :
    ∃! ρ : FlatConnection Z.carrier Γ, ((gaugeFields Γ m).restrictLeft g).obj ρ = ρ₁ ∧
      ((gaugeFields Γ m).restrictRight g).obj ρ = ρ₂ := by
  have h₁₂' : ρ₁.transport.comap X.outEnd = ρ₂.transport.comap X'.inEnd :=
    congrArg FlatConnection.transport h₁₂
  obtain ⟨τ, ⟨hτ₁, hτ₂⟩, hτ⟩ := g.2.existsUnique_pathTransport ρ₁.transport ρ₂.transport h₁₂'
  refine ⟨⟨τ⟩, ⟨congrArg FlatConnection.mk hτ₁, congrArg FlatConnection.mk hτ₂⟩, ?_⟩
  rintro ⟨τ'⟩ ⟨h₁, h₂⟩
  exact congrArg FlatConnection.mk
    (hτ τ' ⟨congrArg FlatConnection.transport h₁, congrArg FlatConnection.transport h₂⟩)

/-- Example. Fields have automorphisms: in the gauge theory with a gauge group of more than
one element, the trivial flat connection on a non-empty spacetime has an automorphism other than
the identity, a constant gauge transformation. -/
theorem gaugeFields_exists_aut_ne_id [Nontrivial Γ]
    (X : Manifold.OrientedManifold.{0} (𝓡∂ (m + 1))) [Nonempty X.carrier] :
    ∃ (ρ : ((gaugeFields Γ m).fields X).obj) (k : ρ ⟶ ρ), k ≠ 𝟙 ρ := by
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  let ρ : FlatConnection X.carrier Γ := ⟨PathTransport.trivial X.carrier Γ⟩
  have hk : (PathTransport.trivial X.carrier Γ).gauge (fun _ => g) =
      PathTransport.trivial X.carrier Γ := by
    simp only [PathTransport.gauge, PathTransport.trivial, mul_one, inv_mul_cancel]
  refine ⟨ρ, (⟨fun _ => g, hk⟩ : FlatConnection.Hom ρ ρ), fun h => hg ?_⟩
  exact congrFun (congrArg FlatConnection.Hom.toFun h) (Classical.arbitrary X.carrier)

end Gauge

section SigmaModel

open Limits

/-- The fields of the sigma model with the target `T` on a class `𝒢` of spacetimes: the continuous
maps from a spacetime `X` to `T`.  With parameters in a smooth manifold `U` they are the continuous
maps from `U × X` to `T`, which form a sheaf, so the fields form a stack for the open covers of the
smooth manifolds. -/
def sigmaModel {m : ℕ} (𝒢 : SpacetimeClass.{w} m) (T : Type) [TopologicalSpace T] :
    FieldAssignment 𝒢 SmallSmoothManifoldCat.grothendieckTopology where
  boundaryFields Y := basedElements (mapsPresheaf (𝒢.manifold Y).carrier T)
  fields X := basedElements (mapsPresheaf (𝒢.carrier X) T)
  isStack_boundaryFields Y := isStackInGroupoids_elements isSheaf_mapsPresheaf
  isStack_fields X := isStackInGroupoids_elements isSheaf_mapsPresheaf
  source X := basedElementsMap (mapsComap T (SpacetimeClass.inEnd X))
  target X := basedElementsMap (mapsComap T (SpacetimeClass.outEnd X))
  restrictLeft g := basedElementsMap (mapsComap T (SpacetimeClass.leftMap g))
  restrictRight g := basedElementsMap (mapsComap T (SpacetimeClass.rightMap g))
  seam {Y₀ Y₁ Y₂ X X' Z} g := elementsSquare (by
    have h : (SpacetimeClass.leftMap g).comp (SpacetimeClass.outEnd X) =
        (SpacetimeClass.rightMap g).comp (SpacetimeClass.inEnd X') :=
      ContinuousMap.ext fun y => (SpacetimeClass.leftMap_eq_rightMap_iff g).2 ⟨y, rfl, rfl⟩
    rw [mapsComap_comp, mapsComap_comp, h])
  isEquivalence_toFiberProduct {Y₀ Y₁ Y₂ X X' Z} g := by
    refine isEquivalence_elementsSquare _ fun U a b hab => ?_
    obtain ⟨c, ⟨h₁, h₂⟩, hc⟩ := existsUnique_of_isClosedEmbedding
      (SpacetimeClass.isClosedEmbedding_leftMap g) (SpacetimeClass.isClosedEmbedding_rightMap g)
      (SpacetimeClass.range_leftMap_union g) (toMap a) (toMap b) fun u w₁ w₂ hw => by
        obtain ⟨y, rfl, rfl⟩ := (SpacetimeClass.leftMap_eq_rightMap_iff g).1 hw
        exact congrArg (fun φ => toMap φ (u, y)) hab
    refine ⟨c, ⟨ContinuousMap.ext fun p => h₁ p.1 p.2, ContinuousMap.ext fun p => h₂ p.1 p.2⟩,
      fun d hd => hc d ⟨fun u w => ?_, fun u w => ?_⟩⟩
    · exact congrArg (fun φ => toMap φ (u, w)) hd.1
    · exact congrArg (fun φ => toMap φ (u, w)) hd.2
  source_restriction g := ⟨eqToIso (congrArg (fun k => basedElementsMap (mapsComap T k))
    (SpacetimeClass.leftMap_comp_inEnd g))⟩
  target_restriction g := ⟨eqToIso (congrArg (fun k => basedElementsMap (mapsComap T k))
    (SpacetimeClass.rightMap_comp_outEnd g))⟩

variable {m : ℕ} {𝒢 : SpacetimeClass.{w} m} {T : Type} [TopologicalSpace T] {Y₀ Y₁ Y₂ : 𝒢.Boundary}
  {X : 𝒢.Bordism Y₀ Y₁} {X' : 𝒢.Bordism Y₁ Y₂} {Z : 𝒢.Bordism Y₀ Y₂}

/-- A field of the sigma model on a spacetime `X`, with parameters in one point, is a continuous map
from `X` to `T`. -/
def fieldMap {X : 𝒢.Spacetime} :
    ((sigmaModel 𝒢 T).fields X).p.Fiber (⊤_ SmallSmoothManifoldCat) ≃ C(𝒢.carrier X, T) where
  toFun Φ := (toMap (fiberEquiv _ Φ)).comp
    ((ContinuousMap.const _ terminalPoint).prodMk (ContinuousMap.id _))
  invFun f := (fiberEquiv _).symm (ofMap (f.comp ContinuousMap.snd))
  left_inv Φ := by
    refine (Equiv.symm_apply_eq _).2 (ContinuousMap.ext fun p => ?_)
    exact congrArg (fun u => toMap (fiberEquiv _ Φ) (u, p.2)) (eq_terminalPoint p.1).symm
  right_inv f := congrArg (fun φ => (toMap φ).comp
    ((ContinuousMap.const _ terminalPoint).prodMk (ContinuousMap.id _)))
    ((fiberEquiv _).apply_symm_apply (ofMap (f.comp ContinuousMap.snd)))

/-- Fields of the sigma model with a morphism between them are the same map. -/
theorem fieldMap_eq_of_hom {X : 𝒢.Spacetime}
    {Φ Ψ : ((sigmaModel 𝒢 T).fields X).p.Fiber (⊤_ SmallSmoothManifoldCat)} (f : Φ ⟶ Ψ) :
    fieldMap Φ = fieldMap Ψ :=
  congrArg fieldMap ((fiberEquiv _).injective (nonempty_hom_iff.1 ⟨f⟩))

/-- Example. In the sigma model two fields on a spacetime are isomorphic only when they are the same
map. -/
theorem sigmaModel_nonempty_iso_iff {X : 𝒢.Spacetime}
    (Φ Ψ : ((sigmaModel 𝒢 T).fields X).p.Fiber (⊤_ SmallSmoothManifoldCat)) :
    Nonempty (Φ ≅ Ψ) ↔ fieldMap Φ = fieldMap Ψ := by
  refine ⟨fun ⟨e⟩ => fieldMap_eq_of_hom e.hom, fun h => ?_⟩
  rw [fieldMap.injective h]
  exact ⟨Iso.refl _⟩

/-- Example. In the sigma model, two maps on the pieces of a glued bordism that agree on the
manifold between them are the two pieces of exactly one field on the glued bordism. -/
theorem sigmaModel_existsUnique_restrict (g : 𝒢.Gluing X X' Z)
    (f : C(𝒢.carrier (𝒢.spacetime X), T)) (f' : C(𝒢.carrier (𝒢.spacetime X'), T))
    (h : f.comp (SpacetimeClass.outEnd X) = f'.comp (SpacetimeClass.inEnd X')) :
    ∃! Φ : Fields (sigmaModel 𝒢 T) Z (⊤_ SmallSmoothManifoldCat),
      fieldMap (left (sigmaModel 𝒢 T) g Φ) = f ∧ fieldMap (right (sigmaModel 𝒢 T) g Φ) = f' := by
  obtain ⟨c, ⟨h₁, h₂⟩, hc⟩ := existsUnique_of_isClosedEmbedding (U := Unit)
    (SpacetimeClass.isClosedEmbedding_leftMap g) (SpacetimeClass.isClosedEmbedding_rightMap g)
    (SpacetimeClass.range_leftMap_union g) (f.comp .snd) (f'.comp .snd) fun _ w₁ w₂ hw => by
      obtain ⟨y, rfl, rfl⟩ := (SpacetimeClass.leftMap_eq_rightMap_iff g).1 hw
      exact DFunLike.congr_fun h y
  let c' := c.comp ((ContinuousMap.const _ ()).prodMk (ContinuousMap.id _))
  have hl (Φ : Fields (sigmaModel 𝒢 T) Z (⊤_ SmallSmoothManifoldCat)) :
      fieldMap (left (sigmaModel 𝒢 T) g Φ) = (fieldMap Φ).comp (SpacetimeClass.leftMap g) := rfl
  have hr (Φ : Fields (sigmaModel 𝒢 T) Z (⊤_ SmallSmoothManifoldCat)) :
      fieldMap (right (sigmaModel 𝒢 T) g Φ) = (fieldMap Φ).comp (SpacetimeClass.rightMap g) := rfl
  have hc' : fieldMap (fieldMap.symm c') = c' := fieldMap.apply_symm_apply c'
  refine ⟨fieldMap.symm c', ⟨?_, ?_⟩, fun Φ hΦ => fieldMap.injective ?_⟩
  · exact (hl _).trans (hc' ▸ ContinuousMap.ext fun w => h₁ () w)
  · exact (hr _).trans (hc' ▸ ContinuousMap.ext fun w => h₂ () w)
  · have e := hc ((fieldMap Φ).comp .snd) ⟨fun _ w => DFunLike.congr_fun ((hl Φ).symm.trans hΦ.1) w,
      fun _ w => DFunLike.congr_fun ((hr Φ).symm.trans hΦ.2) w⟩
    exact (ContinuousMap.ext fun z => DFunLike.congr_fun e ((), z)).trans hc'.symm

end SigmaModel

end

end BordismB.FieldAssignmentSanity
