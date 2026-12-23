/-
Tests for the hyperbolic structure on the complement of the Whitehead link.
-/
import Canon.Hyperbolic.WhiteheadStructure
import Canon.Diagram.Alternating
import Canon.Lemmas.Hyperbolic.Whitehead.EdgeClass
import Canon.Lemmas.Hyperbolic.Whitehead.FaceMaps
import Canon.Lemmas.Hyperbolic.Whitehead.Structure
import Canon.LinkPoly.Conway.Sanity

/-!
# Tests for `Hyperbolic.IsWhiteheadStructure`

* The gluing of the faces: four pairs of glued points with rational coordinates, one for each
  pair of faces; the gluing is symmetric and glues no point to itself; the faces are glued in
  the four pairs of the pattern; the gluing maps are restrictions of isometries of hyperbolic
  3-space, Euclidean isometries in the Klein model, and the gluing of one face is a translation.
* The classes of the gluing: a point of the interior of the octahedron is identified with no
  other point, a point of the interior of a face with one, and the edges are glued in fours.
* The structure obtained from the octahedron, on any space: the orbit space of the group of the
  Whitehead link has it, with the volume `8 Λ(π/4) = 3.66…`, and so has every complete
  hyperbolic structure on a space that has one with this group; the interior of the octahedron
  embeds, glued points are related by elements of the group, and the octahedron may be moved by
  the group.
* What fails: hyperbolic 3-space itself, the octahedron in its standard place for a group that
  contains the translation `z ↦ z + 1`, and the octahedron turned by a quarter turn.
* The link: the code of the definition is the standard diagram of the Whitehead link of
  `Diagram.Example`, with five crossings and two components, its Conway polynomial is `z³`, and
  it is an alternating diagram.
* The structure on the complement of a Whitehead link: that the complement has a complete
  hyperbolic structure whose group is the group of the Whitehead link is a theorem of Thurston,
  which is not proved here; granted such a structure, every complete hyperbolic structure on the
  complement is the one obtained from the octahedron and has the volume `8 Λ(π/4)`.  The
  structure glues the faces by elements of its group, embeds the interior of the octahedron,
  allows the octahedron to be moved by the group and not to be turned by a quarter turn, and
  exists only on the complement of a Whitehead link.
-/

noncomputable section

namespace Hyperbolic

open Complex UpperHalfSpace

open IsBorromeanStructure (kleinCoord idealOctahedron idealOctahedronFace)

open IsWhiteheadStructure (Gluing IsOctahedronGluing linkCode)

open scoped Manifold

open scoped Real

/-! ### The gluing of the faces -/

/-- The gluing identifies the point `(-1/2 + i/2, 1)` of the face `(-1, 1, 1)`, the ideal
triangle with the vertices `-1`, `i`, `∞`, with the point `(1/2 - i/2, 1)` of the face
`(1, -1, 1)`, the ideal triangle with the vertices `1`, `-i`, `∞`: the Klein coordinates
`(-2, 2, 1) / 5` go to `(2, -2, 1) / 5`. -/
theorem whiteheadGluing_example_top :
    ∃ (ha : mk (-1 / 2 + 1 / 2 * I) 1 one_pos ∈ idealOctahedron)
      (hb : mk (1 / 2 - 1 / 2 * I) 1 one_pos ∈ idealOctahedron), Gluing ⟨_, ha⟩ ⟨_, hb⟩ :=
  ⟨_, _, Whitehead.gluing_facePoints.1⟩

/-- The gluing identifies the point `(-1/2 - i/2, 1)` of the face `(-1, -1, 1)`, the ideal
triangle with the vertices `-1`, `-i`, `∞`, with the point `(-1/3 + i/3, 2/3)` of the face
`(-1, 1, -1)`, the ideal triangle with the vertices `-1`, `i`, `0`: the Klein coordinates
`(-2, -2, 1) / 5` go to `(-2, 2, -1) / 5`. -/
theorem whiteheadGluing_example_down :
    ∃ (ha : mk (-1 / 2 - 1 / 2 * I) 1 one_pos ∈ idealOctahedron)
      (hb : mk (-1 / 3 + 1 / 3 * I) (2 / 3) (by norm_num) ∈ idealOctahedron),
      Gluing ⟨_, ha⟩ ⟨_, hb⟩ :=
  ⟨_, _, Whitehead.gluing_facePoints.2.1⟩

/-- The gluing identifies the point `(-1/3 - i/3, 2/3)` of the face `(-1, -1, -1)`, the ideal
triangle with the vertices `-1`, `-i`, `0`, with the point `(1/3 + i/3, 2/3)` of the face
`(1, 1, -1)`, the ideal triangle with the vertices `1`, `i`, `0`: the Klein coordinates
`(-2, -2, -1) / 5` go to `(2, 2, -1) / 5`. -/
theorem whiteheadGluing_example_bottom :
    ∃ (ha : mk (-1 / 3 - 1 / 3 * I) (2 / 3) (by norm_num) ∈ idealOctahedron)
      (hb : mk (1 / 3 + 1 / 3 * I) (2 / 3) (by norm_num) ∈ idealOctahedron),
      Gluing ⟨_, ha⟩ ⟨_, hb⟩ :=
  ⟨_, _, Whitehead.gluing_facePoints.2.2.1⟩

/-- The gluing identifies the point `(1/3 - i/3, 2/3)` of the face `(1, -1, -1)`, the ideal
triangle with the vertices `1`, `-i`, `0`, with the point `(1/2 + i/2, 1)` of the face
`(1, 1, 1)`, the ideal triangle with the vertices `1`, `i`, `∞`: the Klein coordinates
`(2, -2, -1) / 5` go to `(2, 2, 1) / 5`. -/
theorem whiteheadGluing_example_up :
    ∃ (ha : mk (1 / 3 - 1 / 3 * I) (2 / 3) (by norm_num) ∈ idealOctahedron)
      (hb : mk (1 / 2 + 1 / 2 * I) 1 one_pos ∈ idealOctahedron), Gluing ⟨_, ha⟩ ⟨_, hb⟩ :=
  ⟨_, _, Whitehead.gluing_facePoints.2.2.2⟩

/-- The gluing does not identify the point `(-1/2 + i/2, 1)` of the face `(-1, 1, 1)` with the
point `(-1/2 - i/2, 1)` of the neighbouring face `(-1, -1, 1)`, its mirror image in the plane
through the edge that the two faces share. -/
theorem not_whiteheadGluing_mirror
    (ha : mk (-1 / 2 + 1 / 2 * I) 1 one_pos ∈ idealOctahedron)
    (hb : mk (-1 / 2 - 1 / 2 * I) 1 one_pos ∈ idealOctahedron) : ¬ Gluing ⟨_, ha⟩ ⟨_, hb⟩ := by
  intro h
  obtain ⟨h1, h2, h3, -⟩ := Whitehead.kleinCoord_facePoints
  have e := Whitehead.gluing_unique Whitehead.facePoints_ne_zero.1 h Whitehead.gluing_facePoints.1
  have e' := congrFun (congrArg kleinCoord (congrArg Subtype.val e)) 0
  rw [h3, h2] at e'
  norm_num at e'

/-- **The gluing glues no point to itself.** -/
theorem not_whiteheadGluing_self (a : ↥idealOctahedron) : ¬ Gluing a a :=
  Whitehead.not_gluing_self a

/-- **The gluing is symmetric**: the rule for the face to which a face is glued is the inverse
of the rule for the face. -/
theorem whiteheadGluing_comm (a b : ↥idealOctahedron) : Gluing a b ↔ Gluing b a :=
  ⟨Whitehead.gluing_symm, Whitehead.gluing_symm⟩

/-- **The faces are glued in pairs.**  If the gluing identifies `a` with `b`, then for a vector
`ε` of three signs `a` lies on the face `ε` and `b` on the face `(ε₁ ε₂, -ε₁, -ε₀ ε₁)`. -/
theorem whiteheadGluing_mem_face {a b : ↥idealOctahedron} (h : Gluing a b) :
    ∃ ε : Fin 3 → ℤˣ, (a : UpperHalfSpace) ∈ idealOctahedronFace ε ∧
      (b : UpperHalfSpace) ∈ idealOctahedronFace ![ε 1 * ε 2, -ε 1, -(ε 0 * ε 1)] :=
  Whitehead.gluing_mem_face h

/-- **The pattern of the gluing.**  Every point of the face `(-1, 1, 1)` is glued to a point of
the face `(1, -1, 1)`, every point of the face `(-1, -1, 1)` to a point of the face
`(-1, 1, -1)`, every point of the face `(-1, -1, -1)` to a point of the face `(1, 1, -1)`, and
every point of the face `(1, -1, -1)` to a point of the face `(1, 1, 1)`: the four faces at the
ideal vertex `∞` are glued to the two faces at `∞` that contain the ideal vertex `1` and to the
two faces at `0` that contain the ideal vertex `i`. -/
theorem whiteheadGluing_pattern (a : ↥idealOctahedron) :
    ((a : UpperHalfSpace) ∈ idealOctahedronFace ![-1, 1, 1] → ∃ b : ↥idealOctahedron,
      Gluing a b ∧ (b : UpperHalfSpace) ∈ idealOctahedronFace ![1, -1, 1]) ∧
    ((a : UpperHalfSpace) ∈ idealOctahedronFace ![-1, -1, 1] → ∃ b : ↥idealOctahedron,
      Gluing a b ∧ (b : UpperHalfSpace) ∈ idealOctahedronFace ![-1, 1, -1]) ∧
    ((a : UpperHalfSpace) ∈ idealOctahedronFace ![-1, -1, -1] → ∃ b : ↥idealOctahedron,
      Gluing a b ∧ (b : UpperHalfSpace) ∈ idealOctahedronFace ![1, 1, -1]) ∧
    ((a : UpperHalfSpace) ∈ idealOctahedronFace ![1, -1, -1] → ∃ b : ↥idealOctahedron,
      Gluing a b ∧ (b : UpperHalfSpace) ∈ idealOctahedronFace ![1, 1, 1]) := by
  have key : ∀ ε ε' : Fin 3 → ℤˣ, Whitehead.pairFace ε = ε' →
      (a : UpperHalfSpace) ∈ idealOctahedronFace ε → ∃ b : ↥idealOctahedron,
        Gluing a b ∧ (b : UpperHalfSpace) ∈ idealOctahedronFace ε' := by
    rintro ε ε' rfl h
    exact ⟨⟨_, Whitehead.faceMap_mem_idealOctahedron ε a.2⟩, Whitehead.gluing_faceMap h,
      Whitehead.faceMap_mem_face h⟩
  exact ⟨key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide)⟩

/-- **The gluing of the face `(-1, 1, 1)` is a translation**: a point of this face, the ideal
triangle with the vertices `-1`, `i`, `∞` in the vertical plane over the line `Im z = Re z + 1`,
is glued to its image under the translation `z ↦ z + 1 - i`, a parabolic isometry of hyperbolic
3-space that fixes the ideal vertex `∞`. -/
theorem whiteheadGluing_translation {a : ↥idealOctahedron}
    (h : (a : UpperHalfSpace) ∈ idealOctahedronFace ![-1, 1, 1]) :
    ∃ hb : translation (1 - I) a ∈ idealOctahedron, Gluing a ⟨translation (1 - I) a, hb⟩ := by
  have e := Whitehead.translation_eq_faceMap h
  have hb : translation (1 - I) a ∈ idealOctahedron := by
    rw [e]
    exact Whitehead.faceMap_mem_idealOctahedron _ a.2
  refine ⟨hb, ?_⟩
  have e' : (⟨translation (1 - I) a, hb⟩ : ↥idealOctahedron) =
      ⟨Whitehead.faceMap ![-1, 1, 1] a, Whitehead.faceMap_mem_idealOctahedron _ a.2⟩ :=
    Subtype.ext e
  rw [e']
  exact Whitehead.gluing_faceMap h

/-- **The gluing maps are isometries of hyperbolic 3-space.**  For every face `ε` an isometry
of hyperbolic 3-space maps the octahedron into itself and each point of the face to a point to
which the point is glued. -/
theorem exists_isometry_whiteheadGluing (ε : Fin 3 → ℤˣ) :
    ∃ φ : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ a : ↥idealOctahedron,
      (a : UpperHalfSpace) ∈ idealOctahedronFace ε →
        ∃ hb : φ a ∈ idealOctahedron, Gluing a ⟨φ a, hb⟩ :=
  ⟨Whitehead.faceMap ε, fun a h =>
    ⟨Whitehead.faceMap_mem_idealOctahedron ε a.2, Whitehead.gluing_faceMap h⟩⟩

/-- **The gluing maps are Euclidean isometries between the faces.**  If `a` and `a'` are points
of one face none of whose Klein coordinates vanishes, glued to `b` and `b'`, then the Klein
coordinates of `b` and `b'` have the same Euclidean distance as those of `a` and `a'`, and `b`
and `b'` have the same hyperbolic distance as `a` and `a'`. -/
theorem whiteheadGluing_dist_eq {a a' b b' : ↥idealOctahedron} {ε : Fin 3 → ℤˣ}
    (ha : (a : UpperHalfSpace) ∈ idealOctahedronFace ε)
    (ha' : (a' : UpperHalfSpace) ∈ idealOctahedronFace ε) (hz : ∀ j, kleinCoord a j ≠ 0)
    (hz' : ∀ j, kleinCoord a' j ≠ 0) (h : Gluing a b) (h' : Gluing a' b') :
    ∑ j, (kleinCoord b j - kleinCoord b' j) ^ 2 = ∑ j, (kleinCoord a j - kleinCoord a' j) ^ 2 ∧
      dist (b : UpperHalfSpace) b' = dist (a : UpperHalfSpace) a' := by
  rw [Whitehead.eq_faceMap_of_gluing ha hz h, Whitehead.eq_faceMap_of_gluing ha' hz' h']
  exact ⟨Whitehead.sum_sq_kleinCoord_faceMap_sub ε a a', (Whitehead.faceMap ε).dist_eq a a'⟩

/-! ### The classes of the gluing -/

/-- **A point of the interior of the octahedron**, one with `|k₀| + |k₁| + |k₂| < 1`, **is
identified with no other point.** -/
theorem eqvGen_whiteheadGluing_iff_eq {a : ↥idealOctahedron} (ha : ∑ j, |kleinCoord a j| < 1)
    (b : ↥idealOctahedron) : Relation.EqvGen Gluing a b ↔ a = b :=
  Whitehead.eqvGen_gluing_iff_eq ha b

/-- **A point of the interior of a face is identified with one other point**: the class of the
point `(-1/2 + i/2, 1)` of the face `(-1, 1, 1)` consists of this point and of the point
`(1/2 - i/2, 1)` of the face `(1, -1, 1)`. -/
theorem eqvGen_whiteheadGluing_facePoint
    (ha : mk (-1 / 2 + 1 / 2 * I) 1 one_pos ∈ idealOctahedron) (c : ↥idealOctahedron) :
    Relation.EqvGen Gluing ⟨_, ha⟩ c ↔ (c : UpperHalfSpace) = mk (-1 / 2 + 1 / 2 * I) 1 one_pos ∨
      (c : UpperHalfSpace) = mk (1 / 2 - 1 / 2 * I) 1 one_pos := by
  rw [Whitehead.eqvGen_gluing_iff_of_ne_zero Whitehead.facePoints_ne_zero.1
    Whitehead.gluing_facePoints.1 c, Subtype.ext_iff, Subtype.ext_iff]

/-- **The edges are glued in fours.**  The class of the point `(1, 1)` of the edge from `1` to
`∞` consists of four points, one on each of the edges from `1` to `∞`, from `i` to `∞`, from
`-i` to `0` and from `1` to `0`; the dihedral angles of the octahedron are right angles, so the
four angles at such a class add up to a full turn.  The gluing alone does not relate the points
`(1, 1)` and `(1/2, 1/2)` of the class: the equivalence relation that it generates is needed. -/
theorem eqvGen_whiteheadGluing_edge (ha : mk 1 1 one_pos ∈ idealOctahedron)
    (hb : mk (1 / 2) (1 / 2) (by norm_num) ∈ idealOctahedron) (c : ↥idealOctahedron) :
    (Relation.EqvGen Gluing ⟨_, ha⟩ c ↔
      (c : UpperHalfSpace) = mk 1 1 one_pos ∨ (c : UpperHalfSpace) = mk I 1 one_pos ∨
        (c : UpperHalfSpace) = mk (-1 / 2 * I) (1 / 2) (by norm_num) ∨
        (c : UpperHalfSpace) = mk (1 / 2) (1 / 2) (by norm_num)) ∧
      ¬ Gluing ⟨_, ha⟩ ⟨_, hb⟩ := by
  refine ⟨Whitehead.eqvGen_gluing_edge ha c, fun h => ?_⟩
  obtain ⟨h1, -, -, h4⟩ := Whitehead.kleinCoord_edgePoints
  obtain ⟨ε, -, e0, -, -⟩ := (Whitehead.gluing_iff _ _).1 h
  change kleinCoord (mk (1 / 2) (1 / 2) _) 0 = ((ε 2 : ℤ) : ℝ) * kleinCoord (mk 1 1 one_pos) 1 at e0
  rw [h1, h4] at e0
  norm_num at e0

/-! ### The hyperbolic structure -/

/-- **The orbit space of the group of the Whitehead link has the hyperbolic structure obtained
from the regular ideal octahedron.**  The group is generated by the translation `z ↦ z + 1` and
the parabolic transformation `z ↦ z / ((-1 + i) z + 1)`; the octahedron, with the ideal vertices
`1`, `i`, `-1`, `-i`, `0`, `∞`, is placed by the similarity `z ↦ (1 + i) (z + 1) / 2`, which
takes the first four vertices to the corners of the unit square; the volume is that of the
regular ideal octahedron, `8 Λ(π/4) = 3.66…`. -/
theorem exists_isOctahedronGluing_volume :
    ∃ (X : Type) (_ : TopologicalSpace X) (S : CompleteStructure X)
      (g : UpperHalfSpace ≃ᵢ UpperHalfSpace),
      S.Γ = Subgroup.closure {translation 1, moebius (parabolicMatrix 0 (-1 + I))} ∧
      (∀ p, (g p).z = (1 + I) / 2 * p.z + (1 + I) / 2 ∧ (g p).t ^ 2 = p.t ^ 2 / 2) ∧
      IsOctahedronGluing S g ∧ S.volume = ENNReal.ofReal (8 * lobachevsky (π / 4)) ∧
      3.663 < 8 * lobachevsky (π / 4) ∧ 8 * lobachevsky (π / 4) < 3.666 :=
  ⟨_, _, Whitehead.model, Whitehead.place, rfl,
    fun p => ⟨Whitehead.place_apply_z p, Whitehead.place_apply_t_sq p⟩,
    Whitehead.isOctahedronGluing_model,
    Whitehead.volume_eq_eight_mul_lobachevsky_of_Γ_eq_group _ rfl,
    Whitehead.eight_mul_lobachevsky_pi_div_four_bounds⟩

/-- **The structure is unique.**  If a space has a complete hyperbolic structure whose group is
the group of the Whitehead link, then every complete hyperbolic structure on the space is
obtained from the regular ideal octahedron, suitably placed, and has the volume `8 Λ(π/4)`. -/
theorem exists_isOctahedronGluing_and_volume_eq {X : Type*} [TopologicalSpace X]
    (S₀ S : CompleteStructure X)
    (h₀ : S₀.Γ = Subgroup.closure {translation 1, moebius (parabolicMatrix 0 (-1 + I))}) :
    (∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, IsOctahedronGluing S g) ∧
      S.volume = ENNReal.ofReal (8 * lobachevsky (π / 4)) :=
  ⟨Whitehead.exists_isOctahedronGluing S₀ S h₀,
    Whitehead.volume_eq_eight_mul_lobachevsky S₀ S h₀⟩

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}

/-- The projection maps the interior of the placed octahedron one to one into the space: a point
with `|k₀| + |k₁| + |k₂| < 1` has the same image as no other point of the octahedron. -/
theorem eq_of_proj_eq_of_isOctahedronGluing (h : IsOctahedronGluing S g)
    {a b : ↥idealOctahedron} (ha : ∑ j, |kleinCoord a j| < 1)
    (hab : S.proj (g a) = S.proj (g b)) : a = b :=
  (Whitehead.eqvGen_gluing_iff_eq ha b).1 ((h.2 a b).1 hab)

/-- Two glued points have the same image, and an element of the group of the structure other
than the identity maps the place of the first to the place of the second. -/
theorem proj_eq_of_whiteheadGluing (h : IsOctahedronGluing S g) {a b : ↥idealOctahedron}
    (hab : Gluing a b) :
    S.proj (g a) = S.proj (g b) ∧ ∃ γ ∈ S.Γ, γ ≠ 1 ∧ γ (g a) = g b :=
  ⟨(h.2 a b).2 (Relation.EqvGen.rel _ _ hab), Whitehead.exists_mem_Γ_of_gluing h hab⟩

/-- The projection glues the face `(-1, 1, 1)` of the placed octahedron to the face `(1, -1, 1)`
by the translation `z ↦ z + 1 - i`. -/
theorem proj_translation_of_isOctahedronGluing (h : IsOctahedronGluing S g)
    {a : UpperHalfSpace} (ha : a ∈ idealOctahedronFace ![-1, 1, 1]) :
    S.proj (g (translation (1 - I) a)) = S.proj (g a) := by
  obtain ⟨hb, hab⟩ := whiteheadGluing_translation (a := ⟨a, ha.1⟩) ha
  exact ((h.2 ⟨a, ha.1⟩ ⟨_, hb⟩).2 (Relation.EqvGen.rel _ _ hab)).symm

/-- The placing of the octahedron is determined up to the group of the structure only: the
octahedron may be moved by an element of the group. -/
theorem isOctahedronGluing_mul_left (h : IsOctahedronGluing S g)
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) : IsOctahedronGluing S (γ * g) :=
  Whitehead.isOctahedronGluing_mul_left h hγ

/-- **Hyperbolic 3-space itself is not obtained from the octahedron**: the group of a structure
obtained from the octahedron is not trivial. -/
theorem Γ_ne_bot_of_isOctahedronGluing (h : IsOctahedronGluing S g) : S.Γ ≠ ⊥ := by
  intro hS
  obtain ⟨γ, hγ, hγ1, -⟩ := Whitehead.exists_mem_Γ_of_gluing h Whitehead.gluing_facePoints.1
  rw [hS, Subgroup.mem_bot] at hγ
  exact hγ1 hγ

/-- **The octahedron in its standard place does not give the structure of the group of the
Whitehead link**: if the group of a structure contains the translation `z ↦ z + 1`, two points
of the interior of the octahedron, `(-1/2, 2)` and `(1/2, 2)`, have the same image. -/
theorem not_isOctahedronGluing_one (hS : translation 1 ∈ S.Γ) : ¬ IsOctahedronGluing S 1 :=
  Whitehead.not_isOctahedronGluing_one hS

/-- **The pattern of the gluing matters**: the octahedron of a structure obtained from it,
turned by a quarter turn `z ↦ i z` about its axis from `0` to `∞`, which maps the octahedron
onto itself, does not give the structure. -/
theorem not_isOctahedronGluing_mul_quarterTurn (h : IsOctahedronGluing S g) :
    ¬ IsOctahedronGluing S (g * planar (rotation (Circle.exp (π / 2))).toIsometryEquiv) :=
  Whitehead.not_isOctahedronGluing_mul_quarterTurn h

/-! ### The Whitehead link -/

/-- The code of the definition is the standard diagram of the Whitehead link of
`Diagram.Example`; it has five crossings and two components, and for a direction of its
components its Conway polynomial is `z³`, as for the Whitehead link: the code is not a diagram
of a split link, whose Conway polynomial is `0`, or of the Hopf link, with `±z`. -/
theorem linkCode_eq_whitehead :
    linkCode = Diagram.Example.whitehead ∧ linkCode.numCrossings = 5 ∧
      linkCode.numComponentsB = 2 ∧ ∃ o, LinkPoly.conway linkCode o = Polynomial.X ^ 3 :=
  ⟨rfl, rfl, by decide, LinkPoly.ConwaySanity.whiteheadOrientation,
    LinkPoly.ConwaySanity.conway_whitehead_knot819.1⟩

/-- The code is an alternating diagram, as the standard diagram of the Whitehead link with five
crossings is: along each component the strand passes over and under in turn.  It would not be
if a strand passed over where the code lets it pass under. -/
theorem linkCode_isAlternating : linkCode.IsAlternating := by decide

/-! ### The structure on the complement of a Whitehead link -/

section Complement

variable {W : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
  {T : CompleteStructure ↥W.complement} {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}

/-- Only the complement of a Whitehead link has the structure. -/
theorem IsWhiteheadStructure.exists_isDiagramOfSphere (h : IsWhiteheadStructure W T g) :
    ∃ o, Diagram.Example.whitehead.IsDiagramOfSphere o W :=
  h.1

/-- **Granted Thurston's theorem, the structure exists and is unique.**  If the complement of
a Whitehead link has a complete hyperbolic structure whose group is the group of the Whitehead
link, generated by `z ↦ z + 1` and `z ↦ z / ((-1 + i) z + 1)`, then every complete hyperbolic
structure on the complement is the structure obtained from the regular ideal octahedron,
suitably placed, and its volume is `8 Λ(π/4)`. -/
theorem exists_isWhiteheadStructure_and_volume_eq {o : linkCode.Orientation}
    (hW : linkCode.IsDiagramOfSphere o W) (S₀ S : CompleteStructure ↥W.complement)
    (h₀ : S₀.Γ = Subgroup.closure {translation 1, moebius (parabolicMatrix 0 (-1 + I))}) :
    (∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, IsWhiteheadStructure W S g) ∧
      S.volume = ENNReal.ofReal (8 * lobachevsky (π / 4)) := by
  obtain ⟨⟨g, hg⟩, hv⟩ := exists_isOctahedronGluing_and_volume_eq S₀ S h₀
  exact ⟨⟨g, ⟨o, hW⟩, hg⟩, hv⟩

/-- The structure glues the faces of the placed octahedron by elements of its group: two glued
points have the same image in the complement, and an element of the group other than the
identity maps the place of the first to the place of the second. -/
theorem IsWhiteheadStructure.proj_eq_of_gluing (h : IsWhiteheadStructure W T g)
    {a b : ↥idealOctahedron} (hab : Gluing a b) :
    T.proj (g a) = T.proj (g b) ∧ ∃ γ ∈ T.Γ, γ ≠ 1 ∧ γ (g a) = g b :=
  proj_eq_of_whiteheadGluing h.2 hab

/-- The interior of the placed octahedron is mapped one to one into the complement. -/
theorem IsWhiteheadStructure.eq_of_proj_eq (h : IsWhiteheadStructure W T g)
    {a b : ↥idealOctahedron} (ha : ∑ j, |kleinCoord a j| < 1)
    (hab : T.proj (g a) = T.proj (g b)) : a = b :=
  eq_of_proj_eq_of_isOctahedronGluing h.2 ha hab

/-- The octahedron may be moved by an element of the group of the structure, and its quarter
turn about the axis from `0` to `∞`, which maps the octahedron onto itself but does not respect
the pattern of the gluing, does not give the structure. -/
theorem IsWhiteheadStructure.mul_left_and_not_mul_quarterTurn (h : IsWhiteheadStructure W T g)
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ T.Γ) :
    IsWhiteheadStructure W T (γ * g) ∧
      ¬ IsWhiteheadStructure W T
        (g * planar (rotation (Circle.exp (π / 2))).toIsometryEquiv) :=
  ⟨⟨h.1, isOctahedronGluing_mul_left h.2 hγ⟩,
    fun h' => not_isOctahedronGluing_mul_quarterTurn h.2 h'.2⟩

end Complement

end Hyperbolic

end
