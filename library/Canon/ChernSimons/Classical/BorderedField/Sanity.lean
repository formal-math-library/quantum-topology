/-
Tests of bordered fields.
-/
import Canon.ChernSimons.Classical.BorderedField
import Canon.ChernSimons.Classical.BorderedField.Witnesses.Discs
import Canon.Lemmas.Bordism.CylinderTorus
import Canon.Lemmas.Bordism.OutEndBoundary
import Canon.Lemmas.ChernSimons.BorderedMaps
import Canon.Lemmas.ChernSimons.BorderedProduct
import Canon.Lemmas.ChernSimons.FieldGroupoid
import Canon.Lemmas.ChernSimons.TrivialFields
import Canon.Lemmas.ChernSimons.TrivialisedFields
import Canon.Lemmas.Geometry.Manifold.LieGroup.UnitQuaternionLoop
import Canon.Lemmas.Manifold.CornerInverse
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Manifold.Models.ClosedBallBoundary
import Canon.Manifold.Orientation.Sanity
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.OrientedBoundary.Sanity

/-!
# Tests of bordered fields

* The disc with the inclusion of its circle as section is a bordered field; a closed surface is one
  with empty boundary, and a disc has none.
* The section is over the boundary only, and it is an injective immersion; an isomorphism carries
  sections to sections and reversal leaves the section alone.
* The circles have the boundary orientation; the connection takes every value in the Lie algebra,
  and a map of fields pulls it back.
* A cut has the old section on the old boundary and the chosen section on both copies, which are
  different and lie on the boundary; the first has the orientation of the curve, the second the
  opposite one.
* The torus cut along a circle is the cylinder.
* An isomorphism matches the sections point by point over a diffeomorphism of the circles; closed
  fields and their isomorphisms embed fully, compatibly with composition. An example is
  multiplication by `i` on the product field of the sphere.
* The disc and the empty surface have the disjoint union the disc, two empty parts do not; two
  discs are the disjoint union of one and the other.
* For the circle and for the unit quaternions `SU(2)` a gauge transformation `ψ` that winds along
  the cylinder is an isomorphism `(ψ^*η, ψ⁻¹ r) → (η, r)`, and there is none from `(ψ^*η, r)`:
  the field changes with the trivialisation.
* Maps of fields compose and isomorphisms have inverses. The maps that are onto are the
  isomorphisms, so two surfaces are not folded onto one.
* Orientation reversal is an involution compatible with composition, goes from `W'` to `W` again,
  and turns the cut along a circle into one along the circle run backwards; the torus with the
  opposite orientation is cut into the cylinder with the opposite orientation.
-/

namespace ChernSimons.BorderedFieldSanity

noncomputable section

open Bundle MulOpposite Set
open scoped Manifold ContDiff

open ChernSimons.TrivialGroup

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (W : BorderedField I G)

/-- The circles map onto the boundary. -/
theorem range_incl : range W.incl = W.IY.boundary W.carrier :=
  W.isBoundary.2.2.1

/-- Every point of the section lies over the boundary. -/
theorem proj_mem_boundary (x : W.circles.carrier) :
    W.bundle.proj (W.boundarySection x) ∈ W.IY.boundary W.carrier := by
  rw [W.proj_boundarySection, ← range_incl]
  exact ⟨x, rfl⟩

/-- The section is injective. -/
theorem injective_boundarySection : Function.Injective W.boundarySection := fun x y h =>
  W.isBoundary.2.1.injective (by rw [← W.proj_boundarySection, h, W.proj_boundarySection])

/-- The section has no corners: it is an immersion of the circles into the bundle. -/
theorem injective_mfderiv_boundarySection (x : W.circles.carrier) :
    Function.Injective (mfderiv (𝓡 1) W.IQ W.boundarySection x) := by
  have h : W.bundle.proj ∘ W.boundarySection = W.incl := funext W.proj_boundarySection
  have h1 := W.isBoundary.2.2.2.1 x
  rw [← h, mfderiv_comp x (W.isSmooth.contMDiff_proj.mdifferentiableAt (by simp))
    (W.contMDiff_boundarySection.mdifferentiableAt (by simp))] at h1
  exact Function.Injective.of_comp h1

/-- The boundary is one-dimensional: the surface has dimension two. -/
theorem finrank_eq_succ : 1 + 1 = Module.finrank ℝ W.EY := by
  obtain ⟨-, -, -, -, h, -⟩ := W.isBoundary
  simp [← h]

/-- The circles have the boundary orientation: the opposite one bounds the opposite surface. -/
theorem isBoundary_neg : (-W.circles.orientation).IsBoundary W.incl (-W.orientation) :=
  W.isBoundary.reverse

/-- The connection takes every value in the Lie algebra, at every point of the bundle: zero is
none, unless the group is discrete. -/
theorem surjective_connection (q : W.bundle.E) : Function.Surjective (W.connection q) := fun ξ =>
  ⟨_, W.isConnection.vertical q ξ⟩

/-- Reversing twice gives the orientation back. -/
theorem reverse_reverse : W.reverse.reverse.orientation = W.orientation :=
  Manifold.Orientation.neg_neg _

/-- The identity of a bordered field as a map. -/
abbrev idHom : W.Hom W where
  base := id
  contMDiff_base := contMDiff_id
  injective_base := Function.injective_id
  preserves := Manifold.Orientation.preserves_id_self _
  map := id
  mem_connectionMaps := ⟨contMDiff_id, fun _ _ => rfl, fun q => by
    rw [mfderiv_id]
    exact ContinuousLinearMap.comp_id _⟩
  proj_map _ := rfl
  map_boundarySection x := ⟨x, rfl, rfl⟩

/-- The identity is an isomorphism. -/
theorem nonempty_iso : Nonempty (W.Iso W) :=
  ⟨{ base := Diffeomorph.refl W.IY W.carrier ∞
     preserves := Manifold.Orientation.preserves_id_self _
     map := id
     mem_connectionMaps := (idHom W).mem_connectionMaps
     proj_map := fun _ => rfl
     image_boundarySection := image_id _ }⟩

/-- A nonempty field is not the disjoint union of two copies of itself. -/
theorem not_isUnion_self [Nonempty W.carrier] (h : W.Hom W) :
    ¬ BorderedField.IsUnion h h := fun hu =>
  Set.disjoint_left.1 hu.1.disjoint ⟨Classical.arbitrary _, rfl⟩ ⟨Classical.arbitrary _, rfl⟩

/-- Every point of a disjoint union comes from exactly one part. -/
theorem isUnion_cover {W₁ W₂ : BorderedField I G} {h₁ : W₁.Hom W} {h₂ : W₂.Hom W}
    (hu : BorderedField.IsUnion h₁ h₂) (z : W.carrier) :
    Xor (z ∈ range h₁.base) (z ∈ range h₂.base) := by
  rcases (hu.1.codisjoint.top_le (Set.mem_univ z) : z ∈ range h₁.base ∪ range h₂.base) with h | h
  · exact Or.inl ⟨h, fun h' => Set.disjoint_left.1 hu.1.disjoint h h'⟩
  · exact Or.inr ⟨h, fun h' => Set.disjoint_left.1 hu.1.disjoint h' h⟩

/-- Complementary surfaces suffice for a disjoint union: a point of the boundary of the whole
comes from the boundary of the part in which it lies, with its value of the section. -/
theorem isUnion_iff_isCompl {W₁ W₂ : BorderedField I G} (h₁ : W₁.Hom W) (h₂ : W₂.Hom W) :
    BorderedField.IsUnion h₁ h₂ ↔ IsCompl (range h₁.base) (range h₂.base) :=
  ⟨And.left, BorderedField.isUnion_of_isCompl h₁ h₂⟩

/-- An isomorphism takes each boundary point with its section to one with its section. -/
theorem iso_exists_eq {W' : BorderedField I G} (h : W'.Iso W) (x : W'.circles.carrier) :
    ∃ y, W.boundarySection y = h.map (W'.boundarySection x) ∧
      W.incl y = h.base (W'.incl x) := by
  obtain ⟨y, hy⟩ := h.image_boundarySection.le ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨y, hy, by rw [← W.proj_boundarySection, hy, h.proj_map, W'.proj_boundarySection]⟩

/-- A map of fields takes each boundary point with its section to one with its section: the map
of surfaces takes the point to exactly one point of the boundary, with the section there. -/
theorem hom_exists_eq {W' : BorderedField I G} (h : W'.Hom W) (x : W'.circles.carrier) :
    ∃! y, W.boundarySection y = h.map (W'.boundarySection x) ∧
      W.incl y = h.base (W'.incl x) := by
  obtain ⟨y, hi, hy⟩ := h.map_boundarySection x
  exact ⟨y, ⟨hy, hi⟩, fun z hz => W.isBoundary.2.1.injective (hz.2.trans hi.symm)⟩

/-- The maps of the source are the maps of fields that are onto: these are the isomorphisms, with
the same maps of surfaces and of bundles. -/
theorem exists_iso_iff {W' : BorderedField I G} (b : W'.carrier → W.carrier)
    (f : W'.bundle.E → W.bundle.E) :
    (∃ h : W'.Iso W, ⇑h.base = b ∧ h.map = f) ↔
      ∃ h : W'.Hom W, h.base = b ∧ h.map = f ∧ Function.Surjective b := by
  constructor
  · rintro ⟨h, rfl, rfl⟩
    exact ⟨{ base := h.base
             contMDiff_base := h.base.contMDiff
             injective_base := h.base.injective
             preserves := h.preserves
             map := h.map
             mem_connectionMaps := h.mem_connectionMaps
             proj_map := h.proj_map
             map_boundarySection := fun x =>
              let ⟨y, hy, hi⟩ := iso_exists_eq W h x
              ⟨y, hi, hy⟩ }, rfl, rfl, h.base.surjective⟩
  · rintro ⟨h, rfl, rfl, hs⟩
    obtain ⟨e, he⟩ := Manifold.exists_diffeomorph_eq_of_isClosedMap h.contMDiff_base
      ⟨h.injective_base, hs⟩ h.contMDiff_base.continuous.isClosedMap
      fun x => (h.preserves x).bijective_mfderiv
    refine ⟨{ base := e
              preserves := he ▸ h.preserves
              map := h.map
              mem_connectionMaps := h.mem_connectionMaps
              proj_map := he ▸ h.proj_map
              image_boundarySection := subset_antisymm ?_ ?_ }, he, rfl⟩
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      obtain ⟨y, -, hy⟩ := h.map_boundarySection x
      exact ⟨y, hy⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨z, hz⟩ := hs (W.incl y)
      obtain ⟨x, rfl⟩ := h.mem_range_incl (z := z) ⟨y, hz.symm⟩
      obtain ⟨y', hy', hi⟩ := h.map_boundarySection x
      obtain rfl : y' = y := W.injective_incl (hy'.trans hz)
      exact ⟨_, mem_range_self x, hi.symm⟩

/-- No map of a nonempty field to its reverse covers the identity. -/
theorem hom_base_ne_id [Nonempty W.carrier] (h : W.Hom W.reverse) : h.base ≠ id := fun hb =>
  Manifold.Orientation.neg_ne_self W.orientation (Manifold.Orientation.Preserves.eq_of_surjective
    (hb ▸ h.preserves) (Manifold.Orientation.preserves_id_self _) Function.surjective_id)

/-- Continuous functions separate the points of the surface. -/
theorem exists_continuous_ne {x y : W.carrier} (h : x ≠ y) :
    ∃ f : W.carrier → ℝ, Continuous f ∧ f x ≠ f y := by
  obtain ⟨f, hx, hy, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    isClosed_singleton (disjoint_singleton.2 h)
  exact ⟨f, f.continuous, by rw [hx rfl, hy rfl]; exact zero_ne_one⟩

/-- A bordered surface is compact: a continuous function on it attains its maximum. -/
theorem exists_maximum [Nonempty W.carrier] (f : W.carrier → ℝ) (hf : Continuous f) :
    ∃ x, ∀ y, f y ≤ f x := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  exact ⟨x, fun y => hx (Set.mem_univ y)⟩

/-- Over the identity of the surface an isomorphism keeps every fibre. -/
theorem iso_proj_eq (h : W.Iso W) (hb : ∀ x, h.base x = x) (q : W.bundle.E) :
    W.bundle.proj (h.map q) = W.bundle.proj q := by
  rw [h.proj_map, hb]

/-- No isomorphism of a nonempty field with its reverse covers the identity. -/
theorem iso_base_ne_id [Nonempty W.carrier] (h : W.Iso W.reverse) : ⇑h.base ≠ id := fun hb =>
  Manifold.Orientation.neg_ne_self W.orientation (Manifold.Orientation.Preserves.eq_of_surjective
    (hb ▸ h.preserves) (Manifold.Orientation.preserves_id_self _) Function.surjective_id)

/-- The connection of a map of fields is pulled back: the bundle map is equivariant. -/
theorem hom_map_smul {W' : BorderedField I G} (h : W'.Hom W) (g : G) (q : W'.bundle.E) :
    h.map (op g • q) = op g • h.map q :=
  h.mem_connectionMaps.2.1 g q

/-- A map of fields carries horizontal vectors to horizontal vectors. -/
theorem hom_horizontal {W' : BorderedField I G} (h : W'.Hom W) {q : W'.bundle.E}
    {v : TangentSpace W'.IQ q} (hv : W'.connection q v = 0) :
    W.connection (h.map q) (mfderiv W'.IQ W.IQ h.map q v) = 0 := by
  rw [← ContinuousLinearMap.comp_apply, h.mem_connectionMaps.2.2 q, hv]

/-- Cut along no curve, the boundary of the cut field has the section of the field. -/
theorem cut_empty_boundarySection (C : W.Cut) [IsEmpty C.curve.carrier]
    (z : C.cut.circles.carrier) :
    C.glueMap (C.cut.boundarySection z) ∈ range W.boundarySection :=
  (C.glueMap_boundarySection ⟨z, rfl⟩).resolve_right fun ⟨y, _⟩ => isEmptyElim y

/-- The chosen section is carried by both copies of the curve, which differ. -/
theorem cut_section_copies (C : W.Cut) (x : C.curve.carrier) :
    C.glueMap (C.cut.boundarySection (C.plus x)) = C.curveSection x ∧
      C.glueMap (C.cut.boundarySection (C.minus x)) = C.curveSection x ∧ C.plus x ≠ C.minus x := by
  obtain ⟨-, ⟨-, he, -, hint⟩, -, -, hd, -, ⟨hp, hm, -, -⟩, -⟩ := C.isCutAlong
  have key : ∀ z, C.glue (C.cut.incl z) = C.embedding x →
      C.glueMap (C.cut.boundarySection z) = C.curveSection x := by
    intro z hz
    have hproj : W.bundle.proj (C.glueMap (C.cut.boundarySection z)) = C.embedding x := by
      rw [C.proj_glueMap, C.cut.proj_boundarySection, hz]
    rcases C.glueMap_boundarySection ⟨z, rfl⟩ with ⟨y, hy⟩ | ⟨y, hy⟩
    · have hb : C.embedding x ∈ W.IY.boundary W.carrier := by
        rw [← hproj, ← hy]
        exact proj_mem_boundary W y
      exact absurd (hint ⟨x, rfl⟩)
        ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb)
    · have hyx : C.embedding y = C.embedding x := by rw [← hproj, ← hy, C.proj_curveSection]
      rw [← hy, he.injective hyx]
  exact ⟨key _ (congrFun hp x), key _ (congrFun hm x), fun h =>
    Set.disjoint_left.1 hd ⟨x, rfl⟩ ⟨x, congrArg C.cut.incl h.symm⟩⟩

/-- Along a nonempty curve the copy `S` does not have the orientation of `-S`, nor `-S` that
of `S`. -/
theorem cut_copies_opposite (C : W.Cut) [Nonempty C.curve.carrier] :
    ¬ C.curve.orientation.Reverses C.cut.circles.orientation C.plus ∧
      ¬ C.curve.orientation.Preserves C.cut.circles.orientation C.minus :=
  ⟨fun h => Manifold.Orientation.not_preserves_and_reverses _ _ _ ⟨C.preserves_plus, h⟩,
    fun h => Manifold.Orientation.not_preserves_and_reverses _ _ _ ⟨h, C.reverses_minus⟩⟩

/-- A reversed cut runs along its curve in the opposite direction. -/
theorem cut_reverse_curve (C : W.Cut) [Nonempty C.curve.carrier] :
    ¬ C.curve.orientation.Preserves C.reverse.curve.orientation id := fun h =>
  Manifold.Orientation.neg_ne_self C.curve.orientation
    (Manifold.Orientation.Preserves.eq_of_surjective h (Manifold.Orientation.Preserves.id _)
      Function.surjective_id)

/-- The surface loses nothing in cutting: the gluing map is onto. -/
theorem cut_surjective (C : W.Cut) : Function.Surjective C.glue :=
  C.isCutAlong.2.2.2.2.2.1.2.2.1

/-- An isomorphism of closed fields keeps its maps as one of bordered fields. -/
theorem iso_toBordered_data {S' S : SurfaceField I G} (h : S'.Iso S) :
    h.toBordered.map = h.map ∧ ⇑h.toBordered.base = ⇑h.base :=
  ⟨rfl, rfl⟩

/-- The boundary field of a three-manifold, as a bordered field, is still the boundary with the
outward normal first. -/
theorem toBordered_boundary (X : ThreeManifoldField I G) :
    X.boundary.toBordered.orientation.IsBoundary X.incl X.orientation :=
  X.isBoundary

/-- A field on a closed surface has no boundary circles. -/
theorem isEmpty_circles_toBordered (S : SurfaceField I G) :
    IsEmpty S.toBordered.circles.carrier ∧
      S.toBordered.orientation = S.surface.orientation ∧
      HEq S.toBordered.connection S.connection :=
  ⟨inferInstanceAs (IsEmpty (BordismB.ClosedOrientedManifold.empty 1).carrier), rfl, HEq.rfl⟩

/-- Reversing twice gives the field back. -/
theorem reverse_reverse_eq : W.reverse.reverse = W := by
  rcases W with ⟨_, _, _, _, _, _, ⟨_, _⟩, _⟩
  dsimp only [BorderedField.reverse]
  congr 2
  all_goals first
    | exact Manifold.Orientation.neg_neg _
    | simp [Manifold.Orientation.neg_neg]

/-- An isomorphism matches the sections point by point, over an orientation-preserving
diffeomorphism of the circles. -/
theorem iso_circles {W' : BorderedField I G} (h : W'.Iso W) :
    ∃ k : W'.circles.carrier ≃ₘ⟮𝓡 1, 𝓡 1⟯ W.circles.carrier,
      (∀ x, W.incl (k x) = h.base (W'.incl x)) ∧
      (∀ x, h.map (W'.boundarySection x) = W.boundarySection (k x)) ∧
      W'.circles.orientation.Preserves W.circles.orientation k := by
  obtain ⟨k, hk, hks, ho⟩ := h.exists_circleMap
  exact ⟨k, congrFun hk, congrFun hks, ho⟩

/-- A map over the diffeomorphism with equal values of the sections at corresponding boundary
points has equal images of the sections: this is all that an isomorphism asks. -/
theorem image_of_pointwise {W' : BorderedField I G} {f : W'.bundle.E → W.bundle.E}
    (k : W'.circles.carrier ≃ W.circles.carrier)
    (hf : ∀ x, f (W'.boundarySection x) = W.boundarySection (k x)) :
    f '' range W'.boundarySection = range W.boundarySection := by
  rw [← range_comp, show f ∘ W'.boundarySection = W.boundarySection ∘ k from funext hf,
    k.surjective.range_comp]

/-- Closed fields embed fully: isomorphisms of closed fields are those of bordered fields, and
composites go to composites. -/
theorem toBordered_bijective {S' S : SurfaceField I G} :
    Function.Bijective (SurfaceField.Iso.toBordered (S' := S') (S := S)) ∧
    ∀ {S'' : SurfaceField I G} (h : S''.Iso S') (k : S'.Iso S),
      ∃ m : S''.Iso S, m.toBordered.map = k.toBordered.map ∘ h.toBordered.map :=
  ⟨⟨fun a b e => by
      cases a
      cases b
      simp only [SurfaceField.Iso.toBordered, BorderedField.Iso.mk.injEq] at e
      simpa using e,
    fun h => ⟨⟨h.base, h.preserves, h.map, h.mem_connectionMaps, h.proj_map⟩, rfl⟩⟩,
    fun h k => ⟨h.trans k, rfl⟩⟩

/-- The empty field is a unit of disjoint union. -/
theorem isUnion_empty {W₂ : BorderedField I G} [IsEmpty W₂.carrier] (h : W₂.Hom W) :
    BorderedField.IsUnion (idHom W) h := by
  refine BorderedField.isUnion_of_isCompl _ _ ?_
  show IsCompl (range id) _
  rw [range_id, range_eq_empty]
  exact isCompl_top_bot

/-- The reverse of a map over the identity does not go from a surface to the oppositely oriented
one. -/
theorem hom_reverse_id [Nonempty W.carrier] (h : W.Hom W) (hb : h.base = id) :
    ¬ W.orientation.Preserves W.reverse.orientation h.reverse.base := fun hp =>
  Manifold.Orientation.neg_ne_self W.orientation (Manifold.Orientation.Preserves.eq_of_surjective
    (hb ▸ hp) (Manifold.Orientation.Preserves.id _) Function.surjective_id)

/-- Two maps between equal fields with equal maps of surfaces and of bundles are equal. -/
theorem hom_heq {A A' B B' : BorderedField I G} (eA : A = A') (eB : B = B') (f : A.Hom B)
    (g : A'.Hom B') (hb : HEq f.base g.base) (hm : HEq f.map g.map) : HEq f g := by
  subst eA eB
  cases f
  cases g
  cases hb
  cases hm
  rfl

/-- Two isomorphisms between equal fields with equal maps of surfaces and bundles are equal. -/
theorem iso_heq {A A' B B' : BorderedField I G} (eA : A = A') (eB : B = B') (f : A.Iso B)
    (g : A'.Iso B') (hb : HEq f.base g.base) (hm : HEq f.map g.map) : HEq f g := by
  subst eA eB
  cases f
  cases g
  cases hb
  cases hm
  rfl

/-- Reversing a map of fields twice gives it back. -/
theorem hom_reverse_reverse {W' : BorderedField I G} (h : W'.Hom W) :
    HEq h.reverse.reverse h :=
  hom_heq (reverse_reverse_eq W') (reverse_reverse_eq W) _ _ HEq.rfl HEq.rfl

/-- Reversing an isomorphism twice gives it back. -/
theorem iso_reverse_reverse {W' : BorderedField I G} (h : W'.Iso W) :
    HEq h.reverse.reverse h :=
  iso_heq (reverse_reverse_eq W') (reverse_reverse_eq W) _ _ HEq.rfl HEq.rfl

/-- The reverse of an identity is an identity, and a disjoint union stays one under reversal. -/
theorem hom_reverse_laws {W₁ W₂ : BorderedField I G} {h₁ : W₁.Hom W} {h₂ : W₂.Hom W}
    (hu : BorderedField.IsUnion h₁ h₂) :
    (idHom W).reverse = idHom W.reverse ∧ BorderedField.IsUnion h₁.reverse h₂.reverse :=
  ⟨rfl, hu⟩

/-- The reverse of a composite of isomorphisms is the composite of the reverses. -/
theorem iso_reverse_comp {W'' W' : BorderedField I G} (h : W''.Iso W') (k : W'.Iso W)
    (m : W''.Iso W) (hm : m.map = k.map ∘ h.map) :
    m.reverse.map = k.reverse.map ∘ h.reverse.map :=
  hm

/-- On the automorphisms of a field reversal is multiplicative, not anti-multiplicative. -/
theorem iso_reverse_endo_comp (h k m : W.Iso W) (hm : m.map = k.map ∘ h.map) :
    m.reverse.map = k.reverse.map ∘ h.reverse.map :=
  hm

/-- The boundary of a cut is `∂Y ⊔ S ⊔ -S`, with the orientations and the sections. -/
theorem cut_boundary (C : W.Cut) :
    ∃ (old : W.circles.carrier → C.cut.circles.carrier)
      (Φ : (W.circles.carrier ⊕ (C.curve.carrier ⊕ C.curve.carrier)) ≃ₘ⟮𝓡 1, 𝓡 1⟯
        C.cut.circles.carrier),
      ⇑Φ = Sum.elim old (Sum.elim C.plus C.minus) ∧
        (W.circles.orientation.sum (C.curve.orientation.sum (-C.curve.orientation))).Preserves
          C.cut.circles.orientation Φ ∧
        ∀ x, C.glueMap (C.cut.boundarySection (old x)) = W.boundarySection x := by
  obtain ⟨old, Φ, -, -, h, ho, hs, -, -⟩ := C.exists_boundary_decomposition
  exact ⟨old, Φ, h, ho, hs⟩

/-- A surface without boundary is not its own cut along a curve that is not empty. -/
theorem isEmpty_iso_cut [IsEmpty W.circles.carrier] (C : W.Cut) [Nonempty C.curve.carrier] :
    IsEmpty (C.cut.Iso W) :=
  ⟨fun h => isEmptyElim
    (iso_exists_eq W h (C.plus (Classical.arbitrary C.curve.carrier))).choose⟩

/-- An isomorphism carries horizontal vectors to horizontal vectors. -/
theorem iso_horizontal {W' : BorderedField I G} (h : W'.Iso W) {q : W'.bundle.E}
    {v : TangentSpace W'.IQ q} (hv : W'.connection q v = 0) :
    W.connection (h.map q) (mfderiv W'.IQ W.IQ h.map q v) = 0 := by
  rw [← ContinuousLinearMap.comp_apply, h.mem_connectionMaps.2.2 q, hv]

/-- The gluing map of bundles is equivariant. -/
theorem cut_glueMap_smul (C : W.Cut) (g : G) (q : C.cut.bundle.E) :
    C.glueMap (op g • q) = op g • C.glueMap q :=
  C.glueMap_mem.2.1 g q

/-- The connection of the cut field is the induced one: gluing carries horizontal vectors to
horizontal vectors. -/
theorem cut_horizontal (C : W.Cut) {q : C.cut.bundle.E} {v : TangentSpace C.cut.IQ q}
    (hv : C.cut.connection q v = 0) :
    W.connection (C.glueMap q) (mfderiv C.cut.IQ W.IQ C.glueMap q v) = 0 := by
  rw [← ContinuousLinearMap.comp_apply, C.glueMap_mem.2.2 q, hv]

/-- Maps of fields compose, and the reverse of the composite is that of the reverses. -/
theorem hom_comp {W'' W' : BorderedField I G} (h : W''.Hom W') (k : W'.Hom W) :
    ∃ m : W''.Hom W, m.base = k.base ∘ h.base ∧ m.map = k.map ∘ h.map ∧
      m.reverse.base = k.reverse.base ∘ h.reverse.base ∧
        m.reverse.map = k.reverse.map ∘ h.reverse.map :=
  ⟨{ base := k.base ∘ h.base
     contMDiff_base := k.contMDiff_base.comp h.contMDiff_base
     injective_base := k.injective_base.comp h.injective_base
     preserves := fun x => Manifold.Orientation.PreservesAt.comp (k.preserves (h.base x))
       (h.preserves x) (k.contMDiff_base.mdifferentiable (by simp) _)
       (h.contMDiff_base.mdifferentiable (by simp) _)
     map := k.map ∘ h.map
     mem_connectionMaps :=
       PrincipalBundle.comp_mem_connectionMaps k.mem_connectionMaps h.mem_connectionMaps
     proj_map := fun q => (k.proj_map _).trans (congrArg k.base (h.proj_map q))
     map_boundarySection := fun x => by
       obtain ⟨y, hy, hy'⟩ := h.map_boundarySection x
       obtain ⟨z, hz, hz'⟩ := k.map_boundarySection y
       refine ⟨z, ?_, ?_⟩
       · show W.incl z = k.base (h.base (W''.incl x))
         rw [hz, hy]
       · show W.boundarySection z = k.map (h.map (W''.boundarySection x))
         rw [hz', hy'] }, rfl, rfl, rfl, rfl⟩

/-- Isomorphisms compose. -/
theorem iso_comp {W'' W' : BorderedField I G} (h : W''.Iso W') (k : W'.Iso W) :
    ∃ m : W''.Iso W, ⇑m.base = k.base ∘ h.base ∧ m.map = k.map ∘ h.map :=
  ⟨{ base := h.base.trans k.base
     preserves := h.preserves.diffeomorph_trans k.preserves
     map := k.map ∘ h.map
     mem_connectionMaps :=
       PrincipalBundle.comp_mem_connectionMaps k.mem_connectionMaps h.mem_connectionMaps
     proj_map := fun q => (k.proj_map _).trans (congrArg k.base (h.proj_map q))
     image_boundarySection := by
       rw [image_comp, h.image_boundarySection, k.image_boundarySection] }, rfl, rfl⟩

/-- Every isomorphism has an inverse: `(η, r)` is recovered from `(ψ^*η, ψ⁻¹ r)`. -/
theorem iso_inverse {W' : BorderedField I G} (h : W'.Iso W) :
    ∃ k : W.Iso W', k.base = h.base.symm ∧ (∀ q, k.map (h.map q) = q) ∧
      ∀ q, h.map (k.map q) = q := by
  obtain ⟨χ, hχ, hχg, hχψ, hψχ⟩ := W.isSmooth.exists_inverse W'.isSmooth
    h.mem_connectionMaps.1 h.mem_connectionMaps.2.1 h.base h.proj_map
  refine ⟨{ base := h.base.symm
            preserves := h.preserves.diffeomorph_symm
            map := χ
            mem_connectionMaps := ⟨hχ, hχg, fun q => ?_⟩
            proj_map := fun q => ?_
            image_boundarySection := ?_ }, rfl, hχψ, hψχ⟩
  · rw [← h.mem_connectionMaps.2.2 (χ q)]
    exact PrincipalBundle.comp_mfderiv_inverse (h.mem_connectionMaps.1.mdifferentiable (by simp))
      (hχ.mdifferentiable (by simp)) hψχ W.connection q
  · exact h.base.injective ((h.proj_map (χ q)).symm.trans
      ((congrArg _ (hψχ q)).trans (h.base.apply_symm_apply _).symm))
  · rw [← h.image_boundarySection, image_image]
    simp only [hχψ, image_id']

/-- The copy of `S` in the reversed cut does not have the orientation of `S`: it is the copy of
`-S` that bounds on its side. -/
theorem cut_reverse_plus (C : W.Cut) [Nonempty C.curve.carrier] :
    ¬ C.curve.orientation.Preserves C.reverse.cut.circles.orientation C.reverse.plus := fun h =>
  Manifold.Orientation.not_preserves_and_reverses _ _ _ ⟨C.preserves_plus, h⟩

/-- Two cuts of equal fields with equal curves, cut fields and maps are equal. -/
theorem cut_heq {A A' : BorderedField I G} (eA : A = A') (f : A.Cut) (g : A'.Cut)
    (hc : f.curve = g.curve) (hf : f.cut = g.cut) (he : HEq f.embedding g.embedding)
    (hs : HEq f.curveSection g.curveSection) (hg : HEq f.glue g.glue)
    (hm : HEq f.glueMap g.glueMap) (hp : HEq f.plus g.plus) (hn : HEq f.minus g.minus) :
    HEq f g := by
  subst eA
  cases f
  cases g
  cases hc
  cases hf
  cases he
  cases hs
  cases hg
  cases hm
  cases hp
  cases hn
  rfl

/-- Reversing a cut twice gives it back. -/
theorem cut_reverse_reverse (C : W.Cut) : HEq C.reverse.reverse C :=
  cut_heq (reverse_reverse_eq W) _ _ (by
      obtain ⟨⟨_, _⟩⟩ := C
      simp [Manifold.Orientation.neg_neg])
    (reverse_reverse_eq C.cut) HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

end General

attribute [local instance] charts lieGroup Manifold.connectedSpace_sphere finrank_real_complex_fact'

/-- The circle. -/
abbrev circle : BordismB.ClosedOrientedManifold 1 where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  orientation := Manifold.sphereOrientation 1

/-- The disc with the inclusion of its circle as section: an example. -/
@[reducible] def discField : BorderedField (𝓡 0) Unit where
  EY := EuclideanSpace ℝ (Fin 2)
  HY := EuclideanHalfSpace 2
  IY := 𝓡∂ 2
  carrier := Manifold.ClosedBall 2
  finrank_eq := finrank_euclideanSpace_fin
  orientation := Manifold.ClosedBall.orientation 2
  circles := circle
  incl := Manifold.ClosedBall.sphereInclusion 1
  contMDiff_incl := Manifold.ClosedBall.contMDiff_sphereInclusion 1
  isBoundary := Manifold.ClosedBall.isBoundary_sphereInclusion 1
  EQ := EuclideanSpace ℝ (Fin 2)
  HQ := EuclideanHalfSpace 2
  IQ := 𝓡∂ 2
  bundle := bundle (Manifold.ClosedBall 2)
  isSmooth := isSmooth (Manifold.ClosedBall 2) (𝓡∂ 2)
  connection := 0
  isConnection := isConnection (Manifold.ClosedBall 2) (𝓡∂ 2)
  boundarySection := Manifold.ClosedBall.sphereInclusion 1
  contMDiff_boundarySection := Manifold.ClosedBall.contMDiff_sphereInclusion 1
  proj_boundarySection _ := rfl

/-- The disc has a boundary, so it is not the field of a closed surface. -/
theorem boundary_discField_nonempty : ((𝓡∂ 2).boundary discField.carrier).Nonempty := by
  obtain ⟨x⟩ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := inferInstance
  exact ⟨_, proj_mem_boundary discField x⟩

/-- With the other orientation of the circle the disc would be no bordered field. -/
theorem not_isBoundary_reverse :
    ¬ (-discField.circles.orientation).IsBoundary discField.incl discField.orientation :=
  have : Nonempty discField.circles.carrier :=
    inferInstanceAs (Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
  discField.isBoundary.not_neg

/-- The disc with the empty field is the disjoint union the disc, and two empty parts do not fill
it. -/
theorem exists_isUnion_disc :
    ∃ (W₂ : BorderedField (𝓡 0) Unit) (h₂ : W₂.Hom discField),
      BorderedField.IsUnion (idHom discField) h₂ ∧ ¬ BorderedField.IsUnion h₂ h₂ := by
  let e := emptySurfaceField.toBordered
  have : IsEmpty e.carrier := inferInstanceAs (IsEmpty emptySurfaceField.surface.carrier)
  let h₂ : e.Hom discField :=
    { base := fun x => isEmptyElim x
      contMDiff_base := fun x => isEmptyElim x
      injective_base := fun x => isEmptyElim x
      preserves := fun x => isEmptyElim x
      map := fun x => isEmptyElim (e.bundle.proj x)
      mem_connectionMaps := ⟨fun x => isEmptyElim (e.bundle.proj x),
        fun _ x => isEmptyElim (e.bundle.proj x), fun x => isEmptyElim (e.bundle.proj x)⟩
      proj_map := fun x => isEmptyElim (e.bundle.proj x)
      map_boundarySection := fun x => isEmptyElim (e.incl x) }
  refine ⟨e, h₂, isUnion_empty discField h₂, ?_⟩
  obtain ⟨x⟩ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := inferInstance
  intro hu
  rcases hu.1.codisjoint.top_le (mem_univ (discField.incl x)) with ⟨y, -⟩ | ⟨y, -⟩ <;>
    exact isEmptyElim y

/-- The disc is its own cut along the empty curve, with the same section. -/
theorem nonempty_cut : Nonempty discField.Cut := by
  refine ⟨{
    curve := BordismB.ClosedOrientedManifold.empty 1
    embedding := fun x => isEmptyElim x
    curveSection := fun x => isEmptyElim x
    contMDiff_curveSection := fun x => isEmptyElim x
    proj_curveSection := fun x => isEmptyElim x
    cut := discField
    glue := id
    preserves := Manifold.Orientation.preserves_id_self _
    glueMap := id
    glueMap_mem := mem_connectionMaps contMDiff_id
    proj_glueMap := fun _ => rfl
    plus := fun x => isEmptyElim x
    minus := fun x => isEmptyElim x
    preserves_plus := fun x => isEmptyElim x
    reverses_minus := fun x => isEmptyElim x
    isCutAlong := ⟨by simp, ⟨fun x => isEmptyElim x, Topology.IsEmbedding.of_subsingleton _,
        fun x => isEmptyElim x, fun p ⟨x, _⟩ => isEmptyElim x⟩,
      ⟨fun x => isEmptyElim x, Topology.IsEmbedding.of_subsingleton _, fun x => isEmptyElim x⟩,
      ⟨fun x => isEmptyElim x, Topology.IsEmbedding.of_subsingleton _, fun x => isEmptyElim x⟩,
      by simp [Set.range_eq_empty],
      ⟨contMDiff_id, isProperMap_id, Function.surjective_id, fun x => by
        rw [mfderiv_id]; exact Function.bijective_id⟩,
      ⟨funext fun x => isEmptyElim x, funext fun x => isEmptyElim x,
        by simp [Set.range_eq_empty], Set.injOn_id _⟩,
      by simp [Set.range_eq_empty]⟩
    glueMap_boundarySection := fun _ h => Or.inl h }⟩

open BordismB.CylinderTorus

/-- The torus with its trivial bundle: a bordered field without boundary. -/
@[reducible] def torusField : BorderedField (𝓡 0) Unit where
  EY := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  HY := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  IY := (𝓡 1).prod (𝓡 1)
  carrier := Circle × Circle
  finrank_eq := by simp
  orientation := Surface.circleOrientation.prod Surface.circleOrientation
  circles := BordismB.ClosedOrientedManifold.empty 1
  incl x := isEmptyElim x
  contMDiff_incl x := isEmptyElim x
  isBoundary := ⟨fun x => isEmptyElim x, Topology.IsEmbedding.of_subsingleton _,
    by rw [range_eq_empty, ModelWithCorners.Boundaryless.boundary_eq_empty],
    fun x => isEmptyElim x, by simp, fun x => isEmptyElim x⟩
  EQ := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  HQ := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  IQ := (𝓡 1).prod (𝓡 1)
  bundle := bundle (Circle × Circle)
  isSmooth := isSmooth (Circle × Circle) ((𝓡 1).prod (𝓡 1))
  connection := 0
  isConnection := isConnection (Circle × Circle) ((𝓡 1).prod (𝓡 1))
  boundarySection x := isEmptyElim x
  contMDiff_boundarySection x := isEmptyElim x
  proj_boundarySection x := isEmptyElim x

/-- The cylinder with the inclusion of its two circles as section. -/
@[reducible] def cylinderField : BorderedField (𝓡 0) Unit where
  EY := EuclideanSpace ℝ (Fin 2)
  HY := EuclideanHalfSpace 2
  IY := 𝓡∂ 2
  carrier := cylinderBend.carrier
  finrank_eq := finrank_euclideanSpace_fin
  orientation := cylinderBend.orientation
  circles := BordismB.circle.sum BordismB.circle.reverse
  incl := cylinderBend.outEnd
  contMDiff_incl := cylinderBend.contMDiff_outEnd
  isBoundary := BordismB.isBoundary_outEnd_of_empty cylinderBend
  EQ := EuclideanSpace ℝ (Fin 2)
  HQ := EuclideanHalfSpace 2
  IQ := 𝓡∂ 2
  bundle := bundle cylinderBend.carrier
  isSmooth := isSmooth cylinderBend.carrier (𝓡∂ 2)
  connection := 0
  isConnection := isConnection cylinderBend.carrier (𝓡∂ 2)
  boundarySection := cylinderBend.outEnd
  contMDiff_boundarySection := cylinderBend.contMDiff_outEnd
  proj_boundarySection _ := rfl

/-- The torus cut along a circle is the cylinder, with a section over the circle: an example. -/
theorem exists_cut_torus :
    ∃ C : torusField.Cut, C.cut = cylinderField ∧ Nonempty C.curve.carrier := by
  refine ⟨{
    curve := BordismB.circle
    embedding := embedding
    curveSection := embedding
    contMDiff_curveSection := contMDiff_const.prodMk contMDiff_id
    proj_curveSection := fun _ => rfl
    cut := cylinderField
    glue := glue
    preserves := preserves_glue
    glueMap := glue
    glueMap_mem := mem_connectionMaps contMDiff_glue
    proj_glueMap := fun _ => rfl
    plus := Sum.inl
    minus := Sum.inr
    preserves_plus := (Manifold.Orientation.preserves_inl_comp_iff _ _ _ id).2
      (Manifold.Orientation.preserves_id_self _)
    reverses_minus :=
      have h : (-BordismB.circle.orientation).Preserves
          (BordismB.circle.orientation.sum (-BordismB.circle.orientation)) Sum.inr :=
        (Manifold.Orientation.preserves_inr_comp_iff _ _ _ id).2
          (Manifold.Orientation.preserves_id_self _)
      Manifold.Orientation.neg_preserves_iff.1 h
    isCutAlong := isCutAlong_glue
    glueMap_boundarySection := ?_ }, rfl, ⟨(1 : Circle)⟩⟩
  rintro _ ⟨x | x, rfl⟩
  · exact Or.inr ⟨x, (congrFun isCutAlong_glue.2.2.2.2.2.2.1.1 x).symm⟩
  · exact Or.inr ⟨x, (congrFun isCutAlong_glue.2.2.2.2.2.2.1.2.1 x).symm⟩

/-- The torus with the opposite orientation is cut into the cylinder with the opposite
orientation: a reversed cut. -/
theorem exists_cut_reverse_torus :
    ∃ C : torusField.reverse.Cut, C.cut = cylinderField.reverse ∧ Nonempty C.curve.carrier := by
  obtain ⟨C, hC, hn⟩ := exists_cut_torus
  exact ⟨C.reverse, congrArg BorderedField.reverse hC, hn⟩

/-- Over a group of units, where connection and section carry data: the product field on the
torus is cut along a circle into that on the annulus, and the two are not isomorphic. -/
theorem exists_cut_units :
    ∃ (T A : BorderedField 𝓘(ℝ, ℝ) ℝˣ) (C : T.Cut),
      C.cut = A ∧ Nonempty C.curve.carrier ∧ IsEmpty (A.Iso T) :=
  ⟨UnitsProduct.torusField ℝ, UnitsProduct.annulusField ℝ, UnitsProduct.torusCut ℝ, rfl,
    ⟨(1 : Circle)⟩, UnitsProduct.isEmpty_iso_annulusField_torusField ℝ⟩

section Trivialised

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]

open TrivialisedFields (annulus ends gaugeIso)

/-- A loop in the group, read along the circle coordinate of the cylinder. -/
abbrev winding (φ : Circle → G) (q : cylinderBend.carrier) : G := φ (glue q).2

/-- The circle coordinate at the first end of the cylinder is that of the circle. -/
theorem glue_outEnd_inl (x : Circle) : glue (cylinderBend.outEnd (Sum.inl x)) = ((1 : Circle), x) :=
  congrFun isCutAlong_glue.2.2.2.2.2.2.1.1 x

omit [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G] in
/-- A loop read along the cylinder is smooth. -/
theorem contMDiff_winding {φ : Circle → G} (hφ : ContMDiff (𝓡 1) I ∞ φ) :
    ContMDiff (𝓡∂ 2) I ∞ (winding φ) :=
  hφ.comp (contMDiff_snd.comp contMDiff_glue)

/-- The field `(θ, 1)` on the cylinder: the product connection and the section one. -/
abbrev standard : BorderedField I G :=
  annulus I (fun _ => 1) contMDiff_const (fun _ => 1) contMDiff_const

/-- The field `(θ, φ)`: the product connection and the section `φ`. -/
abbrev turned (φ : Circle → G) (hφ : ContMDiff (𝓡 1) I ∞ φ) : BorderedField I G :=
  annulus I (fun _ => 1) contMDiff_const (fun x => winding φ (cylinderBend.outEnd x) * 1)
    (((contMDiff_winding I hφ).comp cylinderBend.contMDiff_outEnd).mul contMDiff_const)

/-- The field `(ψ^*θ, 1)`, for `ψ` the left multiplication by `φ` along the cylinder. -/
abbrev pulledBack (φ : Circle → G) (hφ : ContMDiff (𝓡 1) I ∞ φ) : BorderedField I G :=
  annulus I ((fun _ => 1) * winding φ) (contMDiff_const.mul (contMDiff_winding I hφ))
    (fun _ => 1) contMDiff_const

/-- **Change of trivialisation.** For a loop `φ` with velocity, `ψ (x, g) = (x, φ g)` is an
isomorphism from `(ψ^*θ, 1)` to `(θ, φ)`; there is none from `(ψ^*θ, 1)` to `(θ, 1)`, and none
from `(θ, φ)` to `(θ, 1)`, so the connection and the section both count. -/
theorem exists_iso_gauge (φ : Circle → G) (hφ : ContMDiff (𝓡 1) I ∞ φ) (h1 : φ 1 = 1)
    (hd : mfderiv (𝓡 1) I φ 1 ≠ 0) :
    (∃ (ψ : (pulledBack I φ hφ).Iso (turned I φ hφ)) (q : cylinderBend.carrier × G),
        (ψ.map q).2 ≠ q.2) ∧
      IsEmpty ((pulledBack I φ hφ).Iso (standard I (G := G))) ∧
        IsEmpty ((turned I φ hφ).Iso (standard I (G := G))) := by
  have hw := contMDiff_winding I hφ
  let one : cylinderBend.carrier → G := fun _ => 1
  have hone : ContMDiff (𝓡∂ 2) I ∞ one := contMDiff_const
  let c : ends.carrier → G := fun _ => 1
  have hc : ContMDiff (𝓡 1) I ∞ c := contMDiff_const
  have hhor : (annulus I one hone c hc).IsHorizontalSection :=
    TrivialisedFields.isHorizontalSection_annulus I hone hc (a := 1) fun _ => mul_one 1
  have key : ∀ f : ends.carrier → G, ContMDiff (𝓡 1) I ∞ f → f ∘ Sum.inl = φ →
      mfderiv (𝓡 1) I f (Sum.inl (1 : Circle)) ≠ 0 := by
    intro f hf e
    refine TrivialisedFields.mfderiv_inl_ne_zero I hf ?_
    rw [show (fun y => f (Sum.inl y)) = φ from e]
    exact hd
  have hg : ∀ x, winding φ (cylinderBend.outEnd (Sum.inl x)) = φ x := fun x =>
    congrArg φ (congrArg Prod.snd (glue_outEnd_inl x))
  refine ⟨⟨gaugeIso I hone hw hc, ?_⟩, ?_, ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 1 := by
      by_contra h
      push Not at h
      exact hd (by rw [show φ = fun _ => 1 from funext h, mfderiv_const])
    refine ⟨(cylinderBend.outEnd (Sum.inl x), 1), fun h => hx ?_⟩
    have h' : winding φ (cylinderBend.outEnd (Sum.inl x)) * 1 = (1 : G) := h
    rwa [mul_one, winding, glue_outEnd_inl] at h'
  · refine ⟨fun h => TrivialisedFields.not_isHorizontalSection_annulus I (hone.mul hw) hc
      (x := Sum.inl (1 : Circle)) ?_ (key _ (((hone.mul hw).comp
        cylinderBend.contMDiff_outEnd).mul hc) ?_) (h.isHorizontalSection hhor)⟩
    · exact (mul_one _).trans ((one_mul _).trans ((hg (1 : Circle)).trans h1))
    · funext x
      show (1 : G) * winding φ (cylinderBend.outEnd (Sum.inl x)) * 1 = φ x
      rw [hg, one_mul, mul_one]
  · refine ⟨fun h => TrivialisedFields.not_isHorizontalSection_annulus I hone
      ((hw.comp cylinderBend.contMDiff_outEnd).mul hc)
      (x := Sum.inl (1 : Circle)) ?_ (key _ ((hone.comp cylinderBend.contMDiff_outEnd).mul
        ((hw.comp cylinderBend.contMDiff_outEnd).mul hc)) ?_) (h.isHorizontalSection hhor)⟩
    · exact (one_mul _).trans ((mul_one _).trans ((hg (1 : Circle)).trans h1))
    · funext x
      show (1 : G) * (winding φ (cylinderBend.outEnd (Sum.inl x)) * 1) = φ x
      rw [hg, one_mul, mul_one]

/-- Two discs are the disjoint union of one and the other, neither covering both. -/
theorem isUnion_discs :
    BorderedField.IsUnion (TrivialisedFields.leftDisc I G) (TrivialisedFields.rightDisc I G) ∧
      (range (TrivialisedFields.leftDisc I G).base).Nonempty ∧
      (range (TrivialisedFields.rightDisc I G).base).Nonempty ∧
      range (TrivialisedFields.leftDisc I G).base ≠ univ := by
  obtain ⟨z⟩ : Nonempty (Manifold.ClosedBall 2) := inferInstance
  refine ⟨BorderedField.isUnion_of_isCompl _ _ Set.isCompl_range_inl_range_inr, ⟨_, z, rfl⟩, ⟨_, z, rfl⟩, fun h => ?_⟩
  obtain ⟨y, hy⟩ := h ▸ mem_univ (Sum.inr z : Manifold.ClosedBall 2 ⊕ Manifold.ClosedBall 2)
  exact Sum.inl_ne_inr hy

/-- The torus with the connection of `u` and a section `t` over a circle is cut into a cylinder
with the value of `t` on both copies. -/
theorem exists_cut_section (u : Circle × Circle → G)
    (hu : ContMDiff ((𝓡 1).prod (𝓡 1)) I ∞ u) (t : Circle → G) (ht : ContMDiff (𝓡 1) I ∞ t) :
    ∃ C : (TrivialisedFields.torus I u hu).Cut,
      Nonempty C.curve.carrier ∧
        range C.curveSection =
            (range fun x : Circle => (BordismB.CylinderTorus.embedding x, t x)) ∧
          IsEmpty (C.cut.Iso (TrivialisedFields.torus I u hu)) := by
  have : Nonempty (TrivialisedFields.torusCut I u hu t ht).curve.carrier :=
    inferInstanceAs (Nonempty Circle)
  exact ⟨TrivialisedFields.torusCut I u hu t ht, this, rfl, isEmpty_iso_cut _ _⟩

end Trivialised

/-- The gauge group `U(1)`: trivialisation and connection both count. -/
theorem exists_iso_gauge_circle :
    (∃ (ψ : (pulledBack (𝓡 1) id contMDiff_id).Iso (turned (𝓡 1) (id : Circle → Circle)
        contMDiff_id)) (q : cylinderBend.carrier × Circle), (ψ.map q).2 ≠ q.2) ∧
      IsEmpty ((pulledBack (𝓡 1) id contMDiff_id).Iso (standard (𝓡 1) (G := Circle))) ∧
        IsEmpty ((turned (𝓡 1) id contMDiff_id).Iso (standard (𝓡 1) (G := Circle))) :=
  exists_iso_gauge (𝓡 1) id contMDiff_id rfl fun h => by
    rw [mfderiv_id] at h
    have h2 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) = 0 :=
      congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) =>
        L (EuclideanSpace.single 0 1)) h
    simp at h2

section SUTwo

open UnitQuaternionLoop
open scoped Quaternion

attribute [local instance] Manifold.finrank_real_quaternion_fact
  Manifold.lieGroup_unitSphere_quaternion finrank_real_complex_fact'
  UnitQuaternionLoop.lieGroup_smooth UnitQuaternionLoop.isTopologicalGroup_unitQuat

/-- The inclusion of the complex numbers in the quaternions. -/
def complexInQuaternion : ℂ →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap (Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ).toLinearMap

/-- The circle as a subgroup of the unit quaternions. -/
def diagonalLoop (z : Circle) : UnitQuat :=
  ⟨complexInQuaternion z, by
    rw [mem_sphere_zero_iff_norm]
    have hq : ‖(Quaternion.coeComplex (z : ℂ))‖ * ‖(Quaternion.coeComplex (z : ℂ))‖ = 1 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      simp [← Complex.normSq_add_mul_I]
    exact (mul_self_eq_one_iff.1 hq).resolve_right fun h => by
      linarith [norm_nonneg (Quaternion.coeComplex (z : ℂ))]⟩

/-- The circle in the unit quaternions is a smooth loop. -/
theorem contMDiff_diagonalLoop : ContMDiff (𝓡 1) (𝓡 3) ∞ diagonalLoop :=
  (complexInQuaternion.contMDiff.comp (contMDiff_coe_sphere (E := ℂ))).codRestrict_sphere
    fun z => (diagonalLoop z).2

/-- The gauge group `SU(2)`: trivialisation and connection both count. -/
theorem exists_iso_gauge_suTwo :
    (∃ (ψ : (pulledBack (𝓡 3) diagonalLoop contMDiff_diagonalLoop).Iso
        (turned (𝓡 3) diagonalLoop contMDiff_diagonalLoop))
        (q : cylinderBend.carrier × UnitQuat), (ψ.map q).2 ≠ q.2) ∧
      IsEmpty ((pulledBack (𝓡 3) diagonalLoop contMDiff_diagonalLoop).Iso
        (standard (𝓡 3) (G := UnitQuat))) ∧
        IsEmpty ((turned (𝓡 3) diagonalLoop contMDiff_diagonalLoop).Iso
          (standard (𝓡 3) (G := UnitQuat))) := by
  have hs := contMDiff_diagonalLoop
  refine exists_iso_gauge (𝓡 3) diagonalLoop hs ?_ fun h => ?_
  · refine Subtype.ext ?_
    exact map_one (Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ)
  · have hi : Function.Injective complexInQuaternion := fun a b e => by
      refine Complex.ext ?_ ?_
      · exact congrArg (fun q : ℍ => q.re) e
      · exact congrArg (fun q : ℍ => q.imI) e
    have h4 : ∀ v : TangentSpace (𝓡 1) (1 : Circle),
        mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) 1 v = 0 := by
      intro v
      have h1 := mfderiv_comp_apply_of_eq (g := fun q : UnitQuat => (q : ℍ)) (f := diagonalLoop)
        (1 : Circle) ((contMDiff_coe_sphere (n := 3) (m := ∞)).mdifferentiableAt (by simp))
        (hs.mdifferentiableAt (by simp)) rfl v
      have hcc : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) 1 :=
        (contMDiff_coe_sphere (n := 1) (m := ∞)).mdifferentiableAt (by simp)
      have h2 : mfderiv (𝓡 1) 𝓘(ℝ, ℍ) (fun z : Circle => complexInQuaternion (z : ℂ)) 1 v =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ) complexInQuaternion ((1 : Circle) : ℂ)
            (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) 1 v) :=
        mfderiv_comp_apply (1 : Circle) complexInQuaternion.mdifferentiableAt hcc v
      rw [h] at h1
      rw [complexInQuaternion.mfderiv_eq] at h2
      exact hi ((h2.symm.trans (h1.trans (map_zero _))).trans (map_zero complexInQuaternion).symm)
    have hinj : Function.Injective
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (1 : Circle)) := by
      convert! injective_mvfderiv_subtypeVal_sphere (n := 1) (E := ℂ) (1 : Circle)
    let v : TangentSpace (𝓡 1) (1 : Circle) :=
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))
    have hv : v = 0 := hinj ((h4 v).trans (map_zero _).symm)
    have hv' : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) = 0 := hv
    simp at hv'

end SUTwo

/-- The reverse of multiplication by `i` on the product field of the torus multiplies by `i`. -/
theorem iso_reverse_turn :
    ((TrivialisedFields.torusTurn (𝓡 1) (Circle.exp (Real.pi / 2))).reverse.map
      (((1, 1) : Circle × Circle), (1 : Circle))).2 = Circle.exp (Real.pi / 2) :=
  mul_one _

section Sphere

open TrivialisedFields

attribute [local instance] PrincipalBundle.rightMulAction

/-- The product field of the circle group on the sphere. -/
abbrev sphereField : SurfaceField (𝓡 1) Circle where
  surface :=
    { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
      orientation := Manifold.sphereOrientation 2 }
  EQ := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)
  HQ := ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))
  IQ := (𝓡 2).prod (𝓡 1)
  bundle := product Circle _
  isSmooth := isSmooth_product (𝓡 1) Circle (𝓡 2)
  connection := form (𝓡 1) (𝓡 2) fun _ => 1
  isConnection := isConnection_form (𝓡 1) (𝓡 2) contMDiff_const

/-- Multiplication by a constant on the product field of the sphere. -/
abbrev sphereTurn (a : Circle) : sphereField.Iso sphereField where
  base := Diffeomorph.refl (𝓡 2) _ ∞
  preserves := Manifold.Orientation.Preserves.id _
  map q := (q.1, a * q.2)
  mem_connectionMaps := by
    show _ ∈ PrincipalBundle.connectionMaps _ (form (𝓡 1) (𝓡 2) fun _ => (1 : Circle))
    rw [← form_const (𝓡 1) (𝓡 2) a]
    exact mem_connectionMaps (𝓡 1) (𝓡 2) (𝓡 2) contMDiff_const
      (contMDiff_fst.prodMk (contMDiff_const.mul contMDiff_snd))
      (fun g q => Prod.ext rfl (mul_assoc a q.2 g).symm) fun q => one_mul (a * q.2)
  proj_map _ := rfl

/-- On the sphere, a closed surface, multiplication by `i` is an isomorphism of bordered fields
too, and it is not the identity. -/
theorem toBordered_sphereTurn (x : sphereField.toBordered.carrier) :
    (sphereTurn (Circle.exp (Real.pi / 2))).toBordered.map (x, (1 : Circle)) =
      (x, Circle.exp (Real.pi / 2)) :=
  Prod.ext rfl (mul_one _)

end Sphere

end

end ChernSimons.BorderedFieldSanity
