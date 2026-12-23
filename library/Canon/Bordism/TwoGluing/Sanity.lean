/-
Tests for the recognition of gluings of bordisms between bordisms.
-/
import Canon.Bordism.TwoGluing
import Canon.Bordism.TwoCylinder
import Canon.Bordism.TwoMappingCylinder
import Canon.Bordism.Glue
import Canon.Bordism.Witnesses.HalfLineSeam
import Canon.Bordism.Witnesses.SwapCylinder
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.FaceCollar
import Canon.Lemmas.Bordism.CylinderStacking
import Canon.Lemmas.Bordism.Oriented.TwoGluingUnique
import Canon.Lemmas.Bordism.GluingUnique
import Canon.Lemmas.Bordism.SeamCollars
import Canon.Lemmas.Bordism.SeamTopology
import Canon.Lemmas.Bordism.SeamUnoriented
import Canon.Lemmas.Bordism.TwoCylinderGluing
import Canon.Lemmas.Bordism.TwoCylinderHUnit
import Canon.Lemmas.Bordism.TwoGluingSegments
import Canon.Lemmas.Bordism.TwoHGlue
import Canon.Lemmas.Bordism.TwoHGlueAssoc
import Canon.Lemmas.Bordism.TwoInterchange
import Canon.Lemmas.Bordism.TwoVGlue
import Canon.Lemmas.Bordism.TwoVGlueAssoc
import Canon.Lemmas.Checks.BordismCategory.SeamGluing
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.SeamDiffeomorph

/-!
# Tests for `Canon.Bordism.TwoGluing`

The two-sided collar: its values on the two sides of the face.

Gluings along a face: for bordisms they are the gluings of `BordismB.IsGluing` without the
conditions on the collars of the ends, so any two composable bordisms have one; the two pieces
cover the glued manifold and meet exactly along the face, where the two inclusions agree; the
order of the two pieces does not matter; a manifold is not glued from two copies of itself by the
identity maps; the orientation of a piece cannot be reversed; the two inclusions are smooth at
the face too, the glued space carries the quotient topology and is Hausdorff, and the face is
embedded in it (Proposition 3.1); two half lines glued at their end points give the open half
line, and they give nothing when the collar of one of them is replaced by `(t, z) ↦ t ^ 2`; the
two maps along the face are injective near the face, their images fill a neighbourhood of the
seam, and a map which forgets the collar coordinate glues nothing; near the face the two maps are
collars defined on the whole of `[0, ∞) × F`; a gluing stays a gluing when the
face is read through a diffeomorphism and the second piece is replaced by a diffeomorphic copy;
it also stays a gluing when both pieces are replaced by diffeomorphic copies whose collars agree
with the old ones near the face; two pieces with collars of a common compact face have a gluing, if
their orientations match there (Proposition 3.1); two manifolds glued without orientations are a
gluing for every orientation of the glued manifold, with exactly one orientation of each piece;
two gluings of the same pieces along the same face, with an
injective collar in the first piece, are related by an orientation-preserving diffeomorphism
which matches the inclusions of the pieces; and for two bordisms glued along their common end
the collars need not be specified (Theorem 3.3): a gluing through the collars of the bordisms
and a gluing through any other two collars of that end are related by an orientation-preserving
diffeomorphism which matches the inclusions on the common end and outside the collars.

Vertical gluings: the cylinder over a bordism is a vertical gluing of two copies of itself, so
the class of a cylinder is a vertical composite of itself with itself; a bordism with a nonempty
source is not a vertical gluing of two copies of itself by the identity maps; the source face of
a vertical gluing is the source face of the first piece, it does not meet the second piece, and
the target face is the target face of the second piece; the sides contain the sides of the two
pieces, and on a non-empty side the two maps of the segment that place them start at `0`, end
at `1`, meet end to end and are injective; the mapping cylinder of a composite of two
diffeomorphisms is a vertical gluing of their mapping cylinders, so the classes of mapping
cylinders compose as the diffeomorphisms do, with the class of a cylinder as a left and right
unit; over two copies of a closed manifold, the mapping cylinder of the exchange composed with
itself gives the identity; two vertical gluings of the same two bordisms are related by an
orientation-preserving diffeomorphism which matches the two pieces and, near the boundary, the
collars of the source and of the target, and they are equivalent when the bordisms have no
sides, and whenever their sides are placed in the same way; a vertical gluing stays one when
the pieces are replaced by equivalent bordisms, so between bordisms of closed manifolds the
vertical composite of two classes is unique.  The placement of the sides does not matter: two
vertical gluings of the same two bordisms are equivalent whenever the underlying bordisms are
vertical gluings for two pairs of maps which identify two stacked segments with one, the same
or not; every bordism is a vertical gluing of itself and the cylinder over its target, and of
the cylinder over its source and itself, so the class of a cylinder is a unit for the vertical
composition of classes, and every such gluing of a bordism with a cylinder gives it back.
Nothing need be asked of the two maps of the segment: in every vertical gluing the underlying
bordisms are a vertical gluing for them, so any two vertical gluings of the same two bordisms
are equivalent, the vertical composite of two classes is unique, and the only vertical
composite of a class with the class of a cylinder, on either side, is the class itself.
Any two bordisms which share a face have a vertical gluing, so two classes which share a face
have exactly one vertical composite.  Three stacked bordisms have vertical gluings bracketed to
the left and to the right with the same total bordism, so the vertical composition of classes
is associative, and the bordisms between two closed manifolds, with the classes of bordisms
between them, form a category (Proposition 3.12).

Horizontal gluings: the cylinder over a gluing of two bordisms is a horizontal gluing of the
cylinders over the two bordisms, so its class is a horizontal composite of their classes; the
source of a horizontal gluing is equivalent to every gluing of the two sources; its source face
is made of the source faces of the two pieces, and its target face of their target faces; its
two sides are the side of the first piece and the side of the second piece; a bordism with a
point off its side is not a horizontal gluing of two copies of itself by the identity maps; the
mapping cylinder of a diffeomorphism between two gluings which restricts to diffeomorphisms of
the pieces is a horizontal gluing of the mapping cylinders of the restrictions; two horizontal
gluings of the same two bordisms over the same gluings of their sources and of their targets
are related by an orientation-preserving diffeomorphism which matches the two pieces and, near
the boundary, the four collars, so they are equivalent, and a horizontal gluing stays one when
the pieces are replaced by equivalent bordisms, so the horizontal composite of two classes over
given gluings is unique.  Any two
bordisms which share a side have a horizontal gluing over any gluings of their sources and of
their targets, so two classes which share a side have exactly one horizontal composite.

The interchange law: the two glued rows of a square of bordisms have a vertical gluing which is
also a horizontal gluing of the two glued columns, so the vertical composite of two horizontal
composites of classes is the horizontal composite of the two vertical composites.

Horizontal composition is associative: a horizontal composite of a horizontal composite of two
classes with a third class is a horizontal composite of the first class with a horizontal
composite of the other two, over the gluings of three bordisms bracketed to the right.

The unit laws of horizontal composition: every bordism from `S` to `T` is a horizontal gluing
of itself and the cylinder over the cylinder over the outgoing end, and of the cylinder over the
cylinder over the incoming end and itself, over presentations of `S` and `T` as gluings of
themselves and a cylinder; so every class is a horizontal composite of itself and the class of
the cylinder over a cylinder, on either side.
-/

namespace BordismB.TwoGluingSanity

open scoped Manifold ContDiff Topology
open Set Function

/-! ### The two-sided collar -/

/-- On the side `s ≤ 0` the two-sided collar is the collar of the first piece, read
backwards. -/
theorem seamBicollar_of_nonpos {F A B X : Type} (c₁ : EuclideanHalfSpace 1 × F → A)
    (c₂ : EuclideanHalfSpace 1 × F → B) (j₁ : A → X) (j₂ : B → X) {s : ℝ} (hs : s ≤ 0) (y : F) :
    seamBicollar c₁ c₂ j₁ j₂ (s, y) = j₁ (c₁ (Manifold.halfLineMk (-s), y)) :=
  if_pos hs

/-- On the side `0 < s` the two-sided collar is the collar of the second piece. -/
theorem seamBicollar_of_pos {F A B X : Type} (c₁ : EuclideanHalfSpace 1 × F → A)
    (c₂ : EuclideanHalfSpace 1 × F → B) (j₁ : A → X) (j₂ : B → X) {s : ℝ} (hs : 0 < s) (y : F) :
    seamBicollar c₁ c₂ j₁ j₂ (s, y) = j₂ (c₂ (Manifold.halfLineMk s, y)) :=
  if_neg (not_le.2 hs)

/-! ### Gluings along a face -/

/-- For bordisms, a gluing in the sense of `BordismB.IsGluing` is a gluing along the common end,
through the collars of that end, such that the collars of the two other ends are those of the
two pieces. -/
theorem isGluing_iff_isSeamGluing {m : ℕ} {M N P : ClosedOrientedManifold m} (W₁ : BordismB M N)
    (W₂ : BordismB N P) (X : BordismB M P) (j₁ : W₁.carrier → X.carrier)
    (j₂ : W₂.carrier → X.carrier) :
    IsGluing W₁ W₂ X j₁ j₂ ↔
      IsSeamGluing (𝓡∂ (m + 1)) (𝓡 m) W₁.outCollar W₂.inCollar W₁.orientation W₂.orientation
          X.orientation j₁ j₂ ∧
        (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
          j₁ (W₁.inCollar p) = X.inCollar p) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
          j₂ (W₂.outCollar p) = X.outCollar p :=
  ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      isFaceCollar_outCollar _, isFaceCollar_inCollar _⟩, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2⟩,
    fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1, h.1.2.2.2.2.2.1, h.2.1,
      h.2.2⟩⟩

/-- Any two composable bordisms are glued along their common end to a bordism. -/
theorem exists_isSeamGluing_of_composable {m : ℕ} {M N P : ClosedOrientedManifold m}
    (W₁ : BordismB M N) (W₂ : BordismB N P) :
    ∃ (X : BordismB M P) (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier),
      IsSeamGluing (𝓡∂ (m + 1)) (𝓡 m) W₁.outCollar W₂.inCollar W₁.orientation W₂.orientation
        X.orientation j₁ j₂ := by
  obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing W₁ W₂
  exact ⟨X, j₁, j₂, ((isGluing_iff_isSeamGluing W₁ W₂ X j₁ j₂).1 h).1⟩

/-- The two pieces cover a gluing. -/
theorem exists_eq_of_isSeamGluing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
    [TopologicalSpace H'] {F : Type} [TopologicalSpace F] [ChartedSpace H' F] {A : Type}
    [TopologicalSpace A] [ChartedSpace H A] {B : Type} [TopologicalSpace B] [ChartedSpace H B]
    {X : Type} [TopologicalSpace X] [ChartedSpace H X] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ F] [IsManifold I ∞ A] [T2Space A]
    [IsManifold I ∞ B] [T2Space B] [IsManifold I ∞ X]
    {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
    {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B}
    {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X}
    (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) (x : X) : (∃ a, j₁ a = x) ∨ ∃ b, j₂ b = x :=
  (Set.mem_union x (range j₁) (range j₂)).1 (h.2.2.1.1.symm ▸ mem_univ x)

/-- On the face, the inclusions of the two pieces of a gluing agree. -/
theorem apply_face_of_isSeamGluing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
    [TopologicalSpace H'] {F : Type} [TopologicalSpace F] [ChartedSpace H' F] {A : Type}
    [TopologicalSpace A] [ChartedSpace H A] {B : Type} [TopologicalSpace B] [ChartedSpace H B]
    {X : Type} [TopologicalSpace X] [ChartedSpace H X] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ F] [IsManifold I ∞ A] [T2Space A]
    [IsManifold I ∞ B] [T2Space B] [IsManifold I ∞ X]
    {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
    {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B}
    {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X}
    (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) (y : F) :
    j₁ (c₁ (Manifold.halfLineMk 0, y)) = j₂ (c₂ (Manifold.halfLineMk 0, y)) :=
  (h.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩

/-- The two pieces of a gluing meet exactly along the face. -/
theorem range_inter_range_of_isSeamGluing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
    {A : Type} [TopologicalSpace A] [ChartedSpace H A] {B : Type} [TopologicalSpace B]
    [ChartedSpace H B] {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ F]
    [IsManifold I ∞ A] [T2Space A]
    [IsManifold I ∞ B] [T2Space B] [IsManifold I ∞ X] {c₁ : EuclideanHalfSpace 1 × F → A}
    {c₂ : EuclideanHalfSpace 1 × F → B} {oA : Manifold.Orientation I A}
    {oB : Manifold.Orientation I B} {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X}
    (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) :
    range j₁ ∩ range j₂ = range fun y : F => j₁ (c₁ (Manifold.halfLineMk 0, y)) := by
  ext x
  constructor
  · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    obtain ⟨y, rfl, -⟩ := (h.2.2.1.2 a b).1 hb.symm
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨_, rfl⟩, ⟨_, (apply_face_of_isSeamGluing h y).symm⟩⟩

/-- The order of the two pieces of a gluing does not matter. -/
theorem isSeamGluing_swap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
    [TopologicalSpace H'] {F : Type} [TopologicalSpace F] [ChartedSpace H' F] {A : Type}
    [TopologicalSpace A] [ChartedSpace H A] {B : Type} [TopologicalSpace B] [ChartedSpace H B]
    {X : Type} [TopologicalSpace X] [ChartedSpace H X] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ F] [IsManifold I ∞ A] [T2Space A]
    [IsManifold I ∞ B] [T2Space B] [IsManifold I ∞ X]
    {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
    {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B}
    {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X}
    (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) : IsSeamGluing I J c₂ c₁ oB oA oX j₂ j₁ := by
  refine ⟨⟨h.1.2, h.1.1⟩, ⟨h.2.1.2, h.2.1.1⟩, ⟨?_, fun b a => ?_⟩, h.2.2.2.2.1, h.2.2.2.1,
    fun y => ?_, h.2.2.2.2.2.2.2, h.2.2.2.2.2.2.1⟩
  · rw [union_comm]
    exact h.2.2.1.1
  · rw [eq_comm, h.2.2.1.2 a b]
    exact ⟨fun ⟨y, ha, hb⟩ => ⟨y, hb, ha⟩, fun ⟨y, hb, ha⟩ => ⟨y, ha, hb⟩⟩
  · -- the two-sided collar of the swapped gluing is that of the gluing, reflected
    let ν : (ℝ × F) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod J, 𝓘(ℝ, ℝ).prod J⟯ (ℝ × F) :=
      { toFun := fun p => (-p.1, p.2)
        invFun := fun p => (-p.1, p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp
        contMDiff_toFun := (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
        contMDiff_invFun := (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd }
    have hfun : seamBicollar c₂ c₁ j₂ j₁ = seamBicollar c₁ c₂ j₁ j₂ ∘ ν := by
      funext p
      show seamBicollar c₂ c₁ j₂ j₁ p = seamBicollar c₁ c₂ j₁ j₂ (-p.1, p.2)
      rcases lt_trichotomy p.1 0 with hp | hp | hp
      · rw [seamBicollar, if_pos hp.le, seamBicollar, if_neg (by simpa using hp)]
      · rw [seamBicollar, if_pos hp.le, seamBicollar, if_pos (by simp [hp]), hp]
        simp only [neg_zero]
        exact (apply_face_of_isSeamGluing h p.2).symm
      · rw [seamBicollar, if_neg (not_le.2 hp), seamBicollar, if_pos (by simpa using hp.le),
          neg_neg]
    rw [hfun, Diffeomorph.isLocalDiffeomorphAt_comp_diffeomorph_iff]
    have hν : ν (0, y) = (0, y) := Prod.ext neg_zero rfl
    rw [hν]
    exact h.2.2.2.2.2.1 y

/-- A manifold is not glued from two copies of itself by the identity maps, unless each of its
points lies on the face: the two pieces of a gluing overlap only in the face. -/
theorem not_isSeamGluing_id_id {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
    [TopologicalSpace H'] {F : Type} [TopologicalSpace F] [ChartedSpace H' F] {A : Type}
    [TopologicalSpace A] [ChartedSpace H A] (I : ModelWithCorners ℝ E H)
    (J : ModelWithCorners ℝ E' H') [IsManifold J ∞ F] [IsManifold I ∞ A] [T2Space A]
    (c₁ c₂ : EuclideanHalfSpace 1 × F → A)
    (o₁ o₂ o : Manifold.Orientation I A) (a : A)
    (ha : ∀ y : F, a ≠ c₁ (Manifold.halfLineMk 0, y)) :
    ¬ IsSeamGluing I J c₁ c₂ o₁ o₂ o id id := by
  intro h
  obtain ⟨y, hy, -⟩ := (h.2.2.1.2 a a).1 rfl
  exact ha y hy

/-- The orientation of the first piece of a gluing cannot be reversed, when the piece has a
point off the face. -/
theorem not_isSeamGluing_neg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
    [TopologicalSpace H'] {F : Type} [TopologicalSpace F] [ChartedSpace H' F] {A : Type}
    [TopologicalSpace A] [ChartedSpace H A] {B : Type} [TopologicalSpace B] [ChartedSpace H B]
    {X : Type} [TopologicalSpace X] [ChartedSpace H X] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ F] [IsManifold I ∞ A] [T2Space A]
    [IsManifold I ∞ B] [T2Space B] [IsManifold I ∞ X]
    {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
    {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B}
    {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X}
    (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) (a : A) (ha : a ∉ c₁ '' {p | p.1.1 0 = 0}) :
    ¬ IsSeamGluing I J c₁ c₂ (-oA) oB oX j₁ j₂ := fun h' =>
  (h.2.2.2.1 a ha).2.not_neg (h'.2.2.2.1 a ha).2.of_neg_left

/-- The two maps along the face of a gluing are injective near the face: every point `(0, y)` of
`{0} × F` has a neighbourhood in `[0, ∞) × F` on which `c₁` and `c₂` are both injective. -/
theorem exists_injOn_collars_of_isSeamGluing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
    {A : Type} [TopologicalSpace A] [ChartedSpace H A] {B : Type} [TopologicalSpace B]
    [ChartedSpace H B] {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ F]
    [IsManifold I ∞ A] [T2Space A]
    [IsManifold I ∞ B] [T2Space B] [IsManifold I ∞ X] {c₁ : EuclideanHalfSpace 1 × F → A}
    {c₂ : EuclideanHalfSpace 1 × F → B} {oA : Manifold.Orientation I A}
    {oB : Manifold.Orientation I B} {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X}
    (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) (y : F) :
    ∃ V ∈ 𝓝 ((Manifold.halfLineMk 0, y) : EuclideanHalfSpace 1 × F), InjOn c₁ V ∧ InjOn c₂ V :=
  h.exists_injOn_collars y

/-- The images of the two maps along the face fill a neighbourhood of the seam: the union of the
image of `c₁` in the first piece and of the image of `c₂` in the second piece is a neighbourhood
in the glued manifold of every point of the face. -/
theorem collars_mem_nhds_of_isSeamGluing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
    {A : Type} [TopologicalSpace A] [ChartedSpace H A] {B : Type} [TopologicalSpace B]
    [ChartedSpace H B] {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ F]
    [IsManifold I ∞ A] [T2Space A]
    [IsManifold I ∞ B] [T2Space B] [IsManifold I ∞ X] {c₁ : EuclideanHalfSpace 1 × F → A}
    {c₂ : EuclideanHalfSpace 1 × F → B} {oA : Manifold.Orientation I A}
    {oB : Manifold.Orientation I B} {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X}
    (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) (y : F) :
    j₁ '' range c₁ ∪ j₂ '' range c₂ ∈ 𝓝 (j₁ (c₁ (Manifold.halfLineMk 0, y))) :=
  h.collars_mem_nhds y

/-- The source's collar: each of the two maps along the face of a gluing carries an open
neighbourhood of `{0} × F` injectively, by a local diffeomorphism, onto an open neighbourhood of
the face, so it is a diffeomorphism between the two neighbourhoods. -/
theorem exists_isOpen_collars_of_isSeamGluing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
    {A : Type} [TopologicalSpace A] [ChartedSpace H A] {B : Type} [TopologicalSpace B]
    [ChartedSpace H B] {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ F]
    [IsManifold I ∞ A] [T2Space A]
    [IsManifold I ∞ B] [T2Space B] [IsManifold I ∞ X] {c₁ : EuclideanHalfSpace 1 × F → A}
    {c₂ : EuclideanHalfSpace 1 × F → B} {oA : Manifold.Orientation I A}
    {oB : Manifold.Orientation I B} {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X}
    (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) :
    (∃ U : Set (EuclideanHalfSpace 1 × F), IsOpen U ∧ IsOpen (c₁ '' U) ∧
        (∀ y : F, (Manifold.halfLineMk 0, y) ∈ U) ∧ InjOn c₁ U ∧
        IsLocalDiffeomorphOn ((𝓡∂ 1).prod J) I ∞ c₁ U) ∧
      ∃ U : Set (EuclideanHalfSpace 1 × F), IsOpen U ∧ IsOpen (c₂ '' U) ∧
        (∀ y : F, (Manifold.halfLineMk 0, y) ∈ U) ∧ InjOn c₂ U ∧
        IsLocalDiffeomorphOn ((𝓡∂ 1).prod J) I ∞ c₂ U :=
  ⟨h.2.2.2.2.2.2.1.exists_injOn_isOpen_image, h.2.2.2.2.2.2.2.exists_injOn_isOpen_image⟩

/-- The collars of Proposition 3.1, defined on the whole of `[0, ∞) × F`: near the face, the map
`c₁` of a gluing agrees with a diffeomorphism of `[0, ∞) × F` onto an open neighbourhood of the
face. -/
theorem exists_collar_of_isSeamGluing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type} [TopologicalSpace H'] {F : Type} [TopologicalSpace F]
    [SigmaCompactSpace F] [ChartedSpace H' F] {A : Type} [TopologicalSpace A] [ChartedSpace H A]
    {B : Type} [TopologicalSpace B] [ChartedSpace H B] {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [IsManifold J ∞ F] [IsManifold I ∞ A] [T2Space A] [IsManifold I ∞ B] [T2Space B]
    [IsManifold I ∞ X] {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
    {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B}
    {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X}
    (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) :
    ∃ C : EuclideanHalfSpace 1 × F → A, Injective C ∧ IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ C ∧
      ∃ V : Set (EuclideanHalfSpace 1 × F), IsOpen V ∧
        (∀ y : F, (Manifold.halfLineMk 0, y) ∈ V) ∧ EqOn C c₁ V :=
  have : T2Space F := h.2.2.2.2.2.2.1.1.isEmbedding.t2Space
  (Checks.isFaceCollar_iff_exists_collar.1 h.2.2.2.2.2.2.1).2

/-- Over a compact face a collar is uniform: it is injective on the whole of `V × F` for a
neighbourhood `V` of `0` in the half line, so after a rescaling of the half line it is a collar
defined on the whole of `[0, ∞) × F`. -/
theorem exists_uniform_collar_of_isSeamGluing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] {F : Type} [TopologicalSpace F] [CompactSpace F]
    [ChartedSpace H' F] {A : Type} [TopologicalSpace A] [ChartedSpace H A] {B : Type}
    [TopologicalSpace B] [ChartedSpace H B] {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ F]
    [IsManifold I ∞ A] [T2Space A]
    [IsManifold I ∞ B] [T2Space B] [IsManifold I ∞ X] {c₁ : EuclideanHalfSpace 1 × F → A}
    {c₂ : EuclideanHalfSpace 1 × F → B} {oA : Manifold.Orientation I A}
    {oB : Manifold.Orientation I B} {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X}
    (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) :
    ∃ V : Set (EuclideanHalfSpace 1), IsOpen V ∧ Manifold.halfLineMk 0 ∈ V ∧
      InjOn c₁ (V ×ˢ univ) := by
  obtain ⟨U, hUo, hU, hi, -⟩ := h.2.2.2.2.2.2.1.2
  obtain ⟨V, W, hVo, -, hV, hW, hVW⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    hUo (fun p hp => by
      obtain ⟨t, y⟩ := p
      cases (hp.1 : t = Manifold.halfLineMk 0)
      exact hU y)
  exact ⟨V, hVo, hV rfl, hi.mono ((prod_mono subset_rfl hW).trans hVW)⟩

/-- A map which forgets the collar coordinate is not the collar of a gluing: if `c₁ (t, y)` does
not depend on `t` for some point `y` of the face, then nothing is glued along the face through
`c₁`, whatever the second map, the glued manifold and the inclusions are. -/
theorem not_isSeamGluing_of_collar_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
    {A : Type} [TopologicalSpace A] [ChartedSpace H A] {B : Type} [TopologicalSpace B]
    [ChartedSpace H B] {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') [IsManifold J ∞ F]
    [IsManifold I ∞ A] [T2Space A]
    [IsManifold I ∞ B] [T2Space B] [IsManifold I ∞ X] (c₁ : EuclideanHalfSpace 1 × F → A)
    (c₂ : EuclideanHalfSpace 1 × F → B) (oA : Manifold.Orientation I A)
    (oB : Manifold.Orientation I B) (oX : Manifold.Orientation I X) (j₁ : A → X) (j₂ : B → X)
    (y : F) (hc : ∀ t : EuclideanHalfSpace 1, c₁ (t, y) = c₁ (Manifold.halfLineMk 0, y)) :
    ¬ IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂ := fun h =>
  h.not_forall_collar_eq y hc

/-- The smooth structure of a gluing is compatible with those of the two pieces (Proposition
3.1): both inclusions are smooth at every point, those of the face included. -/
theorem contMDiff_of_isSeamGluing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
    {A : Type} [TopologicalSpace A] [ChartedSpace H A] {B : Type} [TopologicalSpace B]
    [ChartedSpace H B] {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ F]
    [IsManifold I ∞ A] [IsManifold I ∞ B] [IsManifold I ∞ X] [T2Space A] [T2Space B]
    {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
    {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B}
    {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X}
    (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) :
    ContMDiff I I ∞ j₁ ∧ ContMDiff I I ∞ j₂ :=
  ⟨h.contMDiff_left, h.contMDiff_right⟩

/-- The glued manifold is the pushout of the two pieces along the face as a topological space: a
set is open exactly when its preimages in the pieces are. -/
theorem isOpen_iff_of_isSeamGluing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
    {A : Type} [TopologicalSpace A] [ChartedSpace H A] {B : Type} [TopologicalSpace B]
    [ChartedSpace H B] {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ F]
    [IsManifold I ∞ A] [IsManifold I ∞ B] [IsManifold I ∞ X] [T2Space A] [T2Space B]
    {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
    {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B}
    {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X}
    (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) (s : Set X) :
    IsOpen s ↔ IsOpen (j₁ ⁻¹' s) ∧ IsOpen (j₂ ⁻¹' s) :=
  h.isOpen_iff

/-- A gluing of Hausdorff manifolds along a face is Hausdorff. -/
theorem t2Space_of_isSeamGluing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
    {A : Type} [TopologicalSpace A] [ChartedSpace H A] {B : Type} [TopologicalSpace B]
    [ChartedSpace H B] {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ F]
    [IsManifold I ∞ A] [IsManifold I ∞ B] [IsManifold I ∞ X] [T2Space A] [T2Space B]
    {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
    {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B}
    {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X}
    (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) :
    T2Space X :=
  h.t2Space

/-- Distinct points of the face stay distinct in a gluing. -/
theorem injective_seam_of_isSeamGluing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
    {A : Type} [TopologicalSpace A] [ChartedSpace H A] {B : Type} [TopologicalSpace B]
    [ChartedSpace H B] {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ F]
    [IsManifold I ∞ A] [IsManifold I ∞ B] [IsManifold I ∞ X] [T2Space A] [T2Space B]
    {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
    {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B}
    {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X}
    (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) :
    Injective fun y : F => j₁ (c₁ (Manifold.halfLineMk 0, y)) :=
  h.2.1.1.comp h.2.2.2.2.2.2.1.injective_face

/-- Two half lines glued at their end points: the open half line, with the inclusions
`u ↦ exp (-u)` and `u ↦ exp u`, is their gluing. -/
theorem isSeamGluing_halfLines :
    IsSeamGluing (𝓡∂ 1) (𝓡 0) HalfLineSeam.collar HalfLineSeam.collar (-halfLine) halfLine
      (halfLine.restrictOpens HalfLineSeam.openHalfLine) HalfLineSeam.left HalfLineSeam.right :=
  HalfLineSeam.isSeamGluing

/-- The map `(t, z) ↦ t ^ 2` is not a collar, and nothing is glued through it: the inclusions
`u ↦ exp (-√u)` and `u ↦ exp u` present no gluing, although the two-sided map they give is the
diffeomorphism `s ↦ exp s`. -/
theorem not_isSeamGluing_halfLines_square :
    ¬ IsSeamGluing (𝓡∂ 1) (𝓡 0) HalfLineSeam.squareCollar HalfLineSeam.collar (-halfLine)
      halfLine (halfLine.restrictOpens HalfLineSeam.openHalfLine) HalfLineSeam.rootLeft
      HalfLineSeam.right :=
  fun h => HalfLineSeam.not_contMDiff_rootLeft h.contMDiff_left

/-- A gluing along a face stays a gluing when the face is read through a diffeomorphism `e` and
the second piece is replaced by a diffeomorphic copy, with its collar read through `e`. -/
theorem isSeamGluing_comp_diffeomorph {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] {F F' : Type} [TopologicalSpace F] [ChartedSpace H' F]
    [TopologicalSpace F'] [ChartedSpace H' F'] {A B B' X : Type} [TopologicalSpace A]
    [ChartedSpace H A] [TopologicalSpace B] [ChartedSpace H B] [TopologicalSpace B']
    [ChartedSpace H B'] [TopologicalSpace X] [ChartedSpace H X] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ F] [IsManifold J ∞ F'] [IsManifold I ∞ A]
    [T2Space A] [IsManifold I ∞ B] [T2Space B] [IsManifold I ∞ B'] [T2Space B']
    [IsManifold I ∞ X] {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
    {c₂' : EuclideanHalfSpace 1 × F' → B'} {oA : Manifold.Orientation I A}
    {oB : Manifold.Orientation I B} {oB' : Manifold.Orientation I B'}
    {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X}
    (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) (e : F' ≃ₘ^∞⟮J, J⟯ F) (Φ : B' ≃ₘ^∞⟮I, I⟯ B)
    (hΦ : oB'.Preserves oB Φ)
    (hc : ∀ p : EuclideanHalfSpace 1 × F', Φ (c₂' p) = c₂ (p.1, e p.2)) :
    IsSeamGluing I J (fun p => c₁ (p.1, e p.2)) c₂' oA oB' oX j₁ (j₂ ∘ Φ) := by
  obtain ⟨⟨hc1, hc2⟩, ⟨hi1, hi2⟩, ⟨hcov, hmeet⟩, hl1, hl2, hbi, hcol₁, hcol₂⟩ := h
  refine ⟨⟨hc1, hc2.comp Φ.continuous⟩, ⟨hi1, hi2.comp Φ.injective⟩, ⟨?_, fun a b => ?_⟩,
    fun a ha => ?_, fun b hb => ?_, fun y => ?_, hcol₁.comp_prodMap e,
    (hcol₂.comp_prodMap e).of_comp_eq Φ one_pos fun p _ => hc p⟩
  · rw [Surjective.range_comp (f := (Φ : B' → B)) Φ.surjective]
    exact hcov
  · rw [Function.comp_apply, hmeet]
    constructor
    · rintro ⟨y, rfl, hb⟩
      have h1 : Φ b = Φ (c₂' (Manifold.halfLineMk 0, e.symm y)) := by
        rw [hb, hc, e.apply_symm_apply]
      exact ⟨e.symm y, congrArg (fun z => c₁ (Manifold.halfLineMk 0, z))
        (e.apply_symm_apply y).symm, Φ.injective h1⟩
    · rintro ⟨y, rfl, rfl⟩
      exact ⟨e y, rfl, hc _⟩
  · refine hl1 a fun ⟨p, hp, hpa⟩ => ha ⟨(p.1, e.symm p.2), hp, ?_⟩
    show c₁ (p.1, e (e.symm p.2)) = a
    rw [e.apply_symm_apply]
    exact hpa
  · have hb' : Φ b ∉ c₂ '' {p | p.1.1 0 = 0} := fun ⟨p, hp, hpb⟩ => by
      have h1 : Φ (c₂' (p.1, e.symm p.2)) = Φ b := by
        rw [hc, e.apply_symm_apply]
        exact hpb
      exact hb ⟨(p.1, e.symm p.2), hp, Φ.injective h1⟩
    obtain ⟨hd, ho⟩ := hl2 (Φ b) hb'
    exact ⟨Φ.isLocalDiffeomorphAt_comp_diffeomorph_iff.2 hd,
      Manifold.Orientation.PreservesAt.comp (f := Φ) (g := j₂) (x := b) ho (hΦ b)
        (hd.mdifferentiableAt (by simp)) (Φ.mdifferentiable (by simp) b)⟩
  · have hfun : seamBicollar (fun p => c₁ (p.1, e p.2)) c₂' j₁ (j₂ ∘ Φ) =
        seamBicollar c₁ c₂ j₁ j₂ ∘ ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr e) := by
      funext p
      simp only [seamBicollar, Function.comp_apply, hc]
      rfl
    rw [hfun]
    exact (Diffeomorph.isLocalDiffeomorphAt_comp_diffeomorph_iff _).2 (hbi (e y))

/-- A gluing stays a gluing when the two pieces are replaced by diffeomorphic copies whose
collars of the face agree with the old ones near the face. -/
theorem isSeamGluing_comp_of_collar_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
    {A A' B B' X : Type} [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace A']
    [ChartedSpace H A'] [TopologicalSpace B] [ChartedSpace H B] [TopologicalSpace B']
    [ChartedSpace H B'] [TopologicalSpace X] [ChartedSpace H X] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ F] [IsManifold I ∞ A] [T2Space A]
    [IsManifold I ∞ A'] [T2Space A'] [IsManifold I ∞ B] [T2Space B]
    [IsManifold I ∞ B'] [T2Space B'] [IsManifold I ∞ X] {c₁ : EuclideanHalfSpace 1 × F → A}
    {c₂ : EuclideanHalfSpace 1 × F → B} {c₁' : EuclideanHalfSpace 1 × F → A'}
    {c₂' : EuclideanHalfSpace 1 × F → B'} {oA : Manifold.Orientation I A}
    {oA' : Manifold.Orientation I A'} {oB : Manifold.Orientation I B}
    {oB' : Manifold.Orientation I B'} {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X}
    (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) (φ : A' ≃ₘ^∞⟮I, I⟯ A) (φ' : B' ≃ₘ^∞⟮I, I⟯ B)
    (hφ : oA'.Preserves oA φ) (hφ' : oB'.Preserves oB φ') {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ p : EuclideanHalfSpace 1 × F, p.1.1 0 < ε → φ (c₁' p) = c₁ p)
    (hc' : ∀ p : EuclideanHalfSpace 1 × F, p.1.1 0 < ε → φ' (c₂' p) = c₂ p) :
    IsSeamGluing I J c₁' c₂' oA' oB' oX (j₁ ∘ φ) (j₂ ∘ φ') :=
  h.comp_of_collar_eq φ φ' hφ hφ' hε hc hc'

/-- Gluings exist (Proposition 3.1): two oriented manifolds with a common compact face, which has a
collar in each of them, are glued along it to an oriented manifold, if the two collars induce
opposite orientations of the face. -/
theorem exists_isSeamGluing_of_collars {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type} [TopologicalSpace H'] {F : Type}
    [TopologicalSpace F] [CompactSpace F] [ChartedSpace H' F] {A : Type} [TopologicalSpace A]
    [ChartedSpace H A] {B : Type} [TopologicalSpace B] [ChartedSpace H B]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ F]
    [IsManifold I ∞ A] [T2Space A] [IsManifold I ∞ B] [T2Space B]
    {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
    (h₁ : IsFaceCollar I J c₁) (h₂ : IsFaceCollar I J c₂) (oA : Manifold.Orientation I A)
    (oB : Manifold.Orientation I B) (oF : Manifold.Orientation J F)
    (ho₁ : ∀ y, (halfLine.prod oF).PreservesAt (-oA) c₁ (Manifold.halfLineMk 0, y))
    (ho₂ : ∀ y, (halfLine.prod oF).PreservesAt oB c₂ (Manifold.halfLineMk 0, y)) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace H X) (_ : IsManifold I ∞ X)
      (oX : Manifold.Orientation I X) (j₁ : A → X) (j₂ : B → X),
      IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂ :=
  Checks.exists_isSeamGluing h₁ h₂ oA oB oF ho₁ ho₂

/-- Without orientations: if `j₁` and `j₂` present a manifold `X` as two manifolds glued along a
face through collars, as in Proposition 3.1, then for every orientation of `X` exactly one
orientation of each piece makes them a gluing of oriented manifolds. -/
theorem existsUnique_orientation_of_gluing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H'] {F : Type} [TopologicalSpace F]
    [ChartedSpace H' F] {A : Type} [TopologicalSpace A] [ChartedSpace H A] {B : Type}
    [TopologicalSpace B] [ChartedSpace H B] {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ F]
    [IsManifold I ∞ A] [T2Space A] [IsManifold I ∞ B] [T2Space B] [IsManifold I ∞ X]
    {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B} {j₁ : A → X}
    {j₂ : B → X} (hj : Continuous j₁ ∧ Continuous j₂) (hi : Injective j₁ ∧ Injective j₂)
    (hcov : range j₁ ∪ range j₂ = univ)
    (hmeet : ∀ a b, j₁ a = j₂ b ↔ ∃ y : F,
      a = c₁ (Manifold.halfLineMk 0, y) ∧ b = c₂ (Manifold.halfLineMk 0, y))
    (h₁ : ∀ a, a ∉ c₁ '' {p | p.1.1 0 = 0} → IsLocalDiffeomorphAt I I ∞ j₁ a)
    (h₂ : ∀ b, b ∉ c₂ '' {p | p.1.1 0 = 0} → IsLocalDiffeomorphAt I I ∞ j₂ b)
    (hβ : ∀ y : F, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ (seamBicollar c₁ c₂ j₁ j₂) (0, y))
    (hc₁ : IsFaceCollar I J c₁) (hc₂ : IsFaceCollar I J c₂) (oX : Manifold.Orientation I X) :
    ∃! o : Manifold.Orientation I A × Manifold.Orientation I B,
      IsSeamGluing I J c₁ c₂ o.1 o.2 oX j₁ j₂ :=
  existsUnique_isSeamGluing hj.1 hj.2 hi.1 hi.2 hcov hmeet h₁ h₂ hβ hc₁ hc₂ oX

/-- A gluing along a face is unique: two oriented manifolds glued from the same two pieces along
the same face, whose collar in the first piece is injective, are related by an
orientation-preserving diffeomorphism which matches the inclusions of the two pieces. -/
theorem exists_diffeomorph_of_isSeamGluing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H'] {F : Type} [TopologicalSpace F]
    [ChartedSpace H' F] {A B X X' : Type} [TopologicalSpace A] [ChartedSpace H A]
    [TopologicalSpace B] [ChartedSpace H B] [TopologicalSpace X] [ChartedSpace H X]
    [TopologicalSpace X'] [ChartedSpace H X'] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ F] [IsManifold I ∞ A] [T2Space A]
    [IsManifold I ∞ B] [T2Space B] [IsManifold I ∞ X]
    [IsManifold I ∞ X'] {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
    {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B}
    {oX : Manifold.Orientation I X} {oX' : Manifold.Orientation I X'} {j₁ : A → X} {j₂ : B → X}
    {j₁' : A → X'} {j₂' : B → X'} (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂)
    (h' : IsSeamGluing I J c₁ c₂ oA oB oX' j₁' j₂') (hc₁ : Injective c₁) :
    ∃ Φ : X ≃ₘ^∞⟮I, I⟯ X',
      oX.Preserves oX' Φ ∧ (∀ a, Φ (j₁ a) = j₁' a) ∧ ∀ b, Φ (j₂ b) = j₂' b :=
  h.exists_diffeomorph h' hc₁

/-! ### Vertical gluings -/

/-- The cylinder over a bordism `S` is a vertical gluing of two copies of itself, along `S`: two
cylinders `[0, 1] × S`, one above the other, make a cylinder. -/
theorem exists_isVerticalGluing_cylinder {m : ℕ} {M N : ClosedOrientedManifold m}
    (S : BordismB M N) :
    ∃ j₁ j₂ : (TwoBordism.cylinder S).carrier → (TwoBordism.cylinder S).carrier,
      TwoBordism.IsVerticalGluing (TwoBordism.cylinder S) (TwoBordism.cylinder S)
        (TwoBordism.cylinder S) j₁ j₂ := by
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨k₁, k₂, h⟩ := hβ.exists_isStacking
  exact ⟨stackMap k₁ S.carrier, stackMap k₂ S.carrier,
    ⟨⟨continuous_stackMap h.contDiff_left.continuous _,
        continuous_stackMap h.contDiff_right.continuous _⟩,
      ⟨h.injective_stackMap_left hβ, h.injective_stackMap_right hβ⟩,
      ⟨h.range_stackMap_union hβ, h.stackMap_eq_stackMap_iff hβ⟩,
      fun _ ha => ⟨h.isLocalDiffeomorphAt_stackMap_left hβ
          (fst_lt_one_of_notMem_image_cylinderOutCollar ha),
        h.preservesAt_stackMap_left hβ S.orientation
          (fst_lt_one_of_notMem_image_cylinderOutCollar ha)⟩,
      fun _ hb => ⟨h.isLocalDiffeomorphAt_stackMap_right hβ
          (fst_pos_of_notMem_image_cylinderInCollar hb),
        h.preservesAt_stackMap_right hβ S.orientation
          (fst_pos_of_notMem_image_cylinderInCollar hb)⟩,
      h.isLocalDiffeomorphAt_stackMap_bicollar hβ,
      TwoBordism.isFaceCollar_targetCollar _, TwoBordism.isFaceCollar_sourceCollar _⟩,
    ⟨1 / 14, by norm_num, fun p hp => h.stackMap_left_cylinderInCollar hβ p hp⟩,
    ⟨1 / 14, by norm_num, fun p hp => h.stackMap_right_cylinderOutCollar hβ p hp⟩,
    fun u => Set.projIcc 0 1 zero_le_one (k₁ u), fun u => Set.projIcc 0 1 zero_le_one (k₂ u), 1,
    one_pos, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ => ⟨rfl, rfl⟩⟩

/-- The class of the cylinder over a bordism is a vertical composite of itself with itself:
the identity 2-morphism composed with itself is the identity. -/
theorem isVComp_mk_cylinder {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N) :
    TwoBordism.Class.IsVComp (TwoBordism.Class.mk (TwoBordism.cylinder S))
      (TwoBordism.Class.mk (TwoBordism.cylinder S))
      (TwoBordism.Class.mk (TwoBordism.cylinder S)) := by
  obtain ⟨j₁, j₂, h⟩ := exists_isVerticalGluing_cylinder S
  exact ⟨_, _, _, j₁, j₂, rfl, rfl, rfl, h⟩

/-- The source face of a vertical gluing is the source face of its first piece. -/
theorem sourceCollar_zero_of_isVerticalGluing {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T U : BordismB M N} {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {X : TwoBordism S U}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂) (p : S.carrier) :
    j₁ (W₁.sourceCollar (Manifold.halfLineMk 0, p)) =
      X.sourceCollar (Manifold.halfLineMk 0, p) := by
  obtain ⟨ε, hε, hcol⟩ := h.2.1
  refine hcol (Manifold.halfLineMk 0, p) ?_
  show Manifold.halfLineCoord (Manifold.halfLineMk 0) < ε
  rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
  exact hε

/-- The target face of a vertical gluing is the target face of its second piece. -/
theorem targetCollar_zero_of_isVerticalGluing {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T U : BordismB M N} {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {X : TwoBordism S U}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂) (p : U.carrier) :
    j₂ (W₂.targetCollar (Manifold.halfLineMk 0, p)) =
      X.targetCollar (Manifold.halfLineMk 0, p) := by
  obtain ⟨ε, hε, hcol⟩ := h.2.2.1
  refine hcol (Manifold.halfLineMk 0, p) ?_
  show Manifold.halfLineCoord (Manifold.halfLineMk 0) < ε
  rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
  exact hε

/-- The source face of a vertical gluing does not meet the second piece. -/
theorem sourceCollar_zero_notMem_range_of_isVerticalGluing {m : ℕ}
    {M N : ClosedOrientedManifold m} {S T U : BordismB M N} {W₁ : TwoBordism S T}
    {W₂ : TwoBordism T U} {X : TwoBordism S U} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂)
    (p : S.carrier) : X.sourceCollar (Manifold.halfLineMk 0, p) ∉ range j₂ := by
  rintro ⟨b, hb⟩
  rw [← sourceCollar_zero_of_isVerticalGluing h p] at hb
  obtain ⟨y, hy, -⟩ := (h.1.2.2.1.2 _ b).1 hb.symm
  exact Set.disjoint_left.1 W₁.disjoint_range_sourceCollar_targetCollar ⟨_, rfl⟩ ⟨_, hy.symm⟩

/-- The sides of a vertical gluing contain the sides of its two pieces. -/
theorem inCollar_zero_mem_range_of_isVerticalGluing {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T U : BordismB M N} {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {X : TwoBordism S U}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂) (q : (BordismB.cylinder M).carrier) :
    j₁ (W₁.inCollar (Manifold.halfLineMk 0, q)) ∈ range X.inCollar ∧
      j₂ (W₂.inCollar (Manifold.halfLineMk 0, q)) ∈ range X.inCollar := by
  obtain ⟨κ₁, κ₂, ε, hε, hM, -⟩ := h.2.2.2
  have ht : (Manifold.halfLineMk 0).1 0 < ε := by
    show Manifold.halfLineCoord (Manifold.halfLineMk 0) < ε
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    exact hε
  have hq := hM (Manifold.halfLineMk 0) (cylinderDiffeomorph M q).1 (cylinderDiffeomorph M q).2 ht
  rw [Prod.mk.eta, Diffeomorph.symm_apply_apply] at hq
  exact ⟨⟨_, hq.1.symm⟩, ⟨_, hq.2.symm⟩⟩

/-- A bordism with a nonempty source is not a vertical gluing of two copies of itself by the
identity maps. -/
theorem not_isVerticalGluing_id_id {m : ℕ} {M N : ClosedOrientedManifold m} {S : BordismB M N}
    (W : TwoBordism S S) [Nonempty S.carrier] : ¬ TwoBordism.IsVerticalGluing W W W id id := by
  intro h
  obtain ⟨p⟩ := ‹Nonempty S.carrier›
  exact sourceCollar_zero_notMem_range_of_isVerticalGluing h p ⟨_, rfl⟩

/-- The mapping cylinder of a composite `ψ ∘ φ` is a vertical gluing of the mapping cylinder of
`φ` and the mapping cylinder of `ψ`. -/
theorem exists_isVerticalGluing_mappingCylinder {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T U : BordismB M N} (φ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (hφ : S.orientation.Preserves T.orientation φ)
    (hφin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      φ (S.inCollar p) = T.inCollar p)
    (hφout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      φ (S.outCollar p) = T.outCollar p)
    (ψ : T.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ U.carrier)
    (hψ : T.orientation.Preserves U.orientation ψ)
    (hψin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (T.inCollar p) = U.inCollar p)
    (hψout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (T.outCollar p) = U.outCollar p)
    (hφψ : S.orientation.Preserves U.orientation (φ.trans ψ))
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      (φ.trans ψ) (S.inCollar p) = U.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      (φ.trans ψ) (S.outCollar p) = U.outCollar p) :
    ∃ (j₁ : (TwoBordism.mappingCylinder φ hφ hφin hφout).carrier →
        (TwoBordism.mappingCylinder (φ.trans ψ) hφψ hin hout).carrier)
      (j₂ : (TwoBordism.mappingCylinder ψ hψ hψin hψout).carrier →
        (TwoBordism.mappingCylinder (φ.trans ψ) hφψ hin hout).carrier),
      TwoBordism.IsVerticalGluing (TwoBordism.mappingCylinder φ hφ hφin hφout)
        (TwoBordism.mappingCylinder ψ hψ hψin hψout)
        (TwoBordism.mappingCylinder (φ.trans ψ) hφψ hin hout) j₁ j₂ := by
  obtain ⟨j₁, j₂, hseam, hsrc, ⟨δ, hδ, htgt⟩, κ₁, κ₂, ε, hε, hinS, houtS⟩ :=
    exists_isVerticalGluing_cylinder S
  obtain ⟨ε₁, hε₁, h₁⟩ := hφin
  obtain ⟨ε₂, hε₂, h₂⟩ := hφout
  let Φ : (TwoBordism.cylinder T).carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
      (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ (TwoBordism.cylinder S).carrier :=
    (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr φ.symm
  have hΦ : (TwoBordism.cylinder T).orientation.Preserves (TwoBordism.cylinder S).orientation Φ :=
    Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.preserves_diffeomorph_refl _)
      hφ.diffeomorph_symm mdifferentiable_id (φ.symm.mdifferentiable (by simp))
  have hsymm₁ : ∀ (t : EuclideanHalfSpace 1) (x : M.carrier), t.1 0 < ε₁ →
      φ.symm (T.inCollar (t, x)) = S.inCollar (t, x) := fun t x ht => by
    rw [← h₁ (t, x) ht, φ.symm_apply_apply]
  have hsymm₂ : ∀ (t : EuclideanHalfSpace 1) (y : N.carrier), t.1 0 < ε₂ →
      φ.symm (T.outCollar (t, y)) = S.outCollar (t, y) := fun t y ht => by
    rw [← h₂ (t, y) ht, φ.symm_apply_apply]
  refine ⟨j₁, j₂ ∘ Φ, isSeamGluing_comp_diffeomorph hseam φ.symm Φ hΦ (fun _ => rfl), hsrc,
    ⟨δ, hδ, fun p hp => htgt (p.1, φ.symm (ψ.symm p.2)) hp⟩, κ₁, κ₂, min ε (min ε₁ ε₂),
    lt_min hε (lt_min hε₁ hε₂), fun t u x ht => ⟨?_, ?_⟩, fun t u y ht => ⟨?_, ?_⟩⟩
  · exact (hinS t u x (lt_of_lt_of_le ht (min_le_left _ _))).1
  · have h3 := hsymm₁ t x (lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _)))
    refine Eq.trans ?_ (hinS t u x (lt_of_lt_of_le ht (min_le_left _ _))).2
    exact congrArg (fun z => j₂ (u, z)) h3
  · exact (houtS t u y (lt_of_lt_of_le ht (min_le_left _ _))).1
  · have h3 := hsymm₂ t y (lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _)))
    refine Eq.trans ?_ (houtS t u y (lt_of_lt_of_le ht (min_le_left _ _))).2
    exact congrArg (fun z => j₂ (u, z)) h3

/-- The class of the mapping cylinder of a composite `ψ ∘ φ` is a vertical composite of the
classes of the mapping cylinders of `φ` and of `ψ`. -/
theorem isVComp_mk_mappingCylinder {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T U : BordismB M N} (φ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (hφ : S.orientation.Preserves T.orientation φ)
    (hφin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      φ (S.inCollar p) = T.inCollar p)
    (hφout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      φ (S.outCollar p) = T.outCollar p)
    (ψ : T.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ U.carrier)
    (hψ : T.orientation.Preserves U.orientation ψ)
    (hψin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (T.inCollar p) = U.inCollar p)
    (hψout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (T.outCollar p) = U.outCollar p)
    (hφψ : S.orientation.Preserves U.orientation (φ.trans ψ))
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      (φ.trans ψ) (S.inCollar p) = U.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      (φ.trans ψ) (S.outCollar p) = U.outCollar p) :
    TwoBordism.Class.IsVComp
      (TwoBordism.Class.mk (TwoBordism.mappingCylinder φ hφ hφin hφout))
      (TwoBordism.Class.mk (TwoBordism.mappingCylinder ψ hψ hψin hψout))
      (TwoBordism.Class.mk (TwoBordism.mappingCylinder (φ.trans ψ) hφψ hin hout)) := by
  obtain ⟨j₁, j₂, h⟩ :=
    exists_isVerticalGluing_mappingCylinder φ hφ hφin hφout ψ hψ hψin hψout hφψ hin hout
  exact ⟨_, _, _, j₁, j₂, rfl, rfl, rfl, h⟩

/-- The class of the cylinder over `S` is a left unit for the class of the mapping cylinder of
a diffeomorphism from `S`. -/
theorem isVComp_id_mk_mappingCylinder {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T : BordismB M N} (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (hψ : S.orientation.Preserves T.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (S.inCollar p) = T.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (S.outCollar p) = T.outCollar p) :
    TwoBordism.Class.IsVComp (TwoBordism.Class.id S)
      (TwoBordism.Class.mk (TwoBordism.mappingCylinder ψ hψ hin hout))
      (TwoBordism.Class.mk (TwoBordism.mappingCylinder ψ hψ hin hout)) := by
  obtain ⟨j₁, j₂, h⟩ := exists_isVerticalGluing_mappingCylinder (S := S) (T := S) (U := T)
    (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩
    ⟨1, one_pos, fun _ _ => rfl⟩ ψ hψ hin hout hψ hin hout
  refine ⟨_, _, _, j₁, j₂, TwoBordism.Class.mk_eq_mk_iff.2 ?_, rfl,
    TwoBordism.Class.mk_eq_mk_iff.2 ?_, h⟩
  · exact ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, 1, one_pos,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · exact ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, 1, one_pos,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The class of the cylinder over `T` is a right unit for the class of the mapping cylinder of
a diffeomorphism to `T`. -/
theorem isVComp_mk_mappingCylinder_id {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T : BordismB M N} (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (hψ : S.orientation.Preserves T.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (S.inCollar p) = T.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (S.outCollar p) = T.outCollar p) :
    TwoBordism.Class.IsVComp (TwoBordism.Class.mk (TwoBordism.mappingCylinder ψ hψ hin hout))
      (TwoBordism.Class.id T)
      (TwoBordism.Class.mk (TwoBordism.mappingCylinder ψ hψ hin hout)) := by
  obtain ⟨j₁, j₂, h⟩ := exists_isVerticalGluing_mappingCylinder (S := S) (T := T) (U := T)
    ψ hψ hin hout (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
    ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩ hψ hin hout
  refine ⟨_, _, _, j₁, j₂, rfl, TwoBordism.Class.mk_eq_mk_iff.2 ?_,
    TwoBordism.Class.mk_eq_mk_iff.2 ?_, h⟩
  · exact ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, 1, one_pos,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · exact ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, 1, one_pos,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Over two copies of a closed oriented manifold `S`, the class of the mapping cylinder of the
exchange of the two copies, composed vertically with itself, gives the identity: the exchange
is an involution. -/
theorem isVComp_mk_swapCylinder {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N)
    [IsEmpty M.carrier] [IsEmpty N.carrier] :
    TwoBordism.Class.IsVComp (TwoBordism.Class.mk (TwoBordism.swapCylinder S))
      (TwoBordism.Class.mk (TwoBordism.swapCylinder S)) (TwoBordism.Class.id (S.sum S)) := by
  have hσ : (S.sum S).orientation.Preserves (S.sum S).orientation
      (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier) :=
    Manifold.Orientation.preserves_sumSwap _ _
  have hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (M.sum M).carrier, p.1.1 0 < ε →
      ((Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier).trans
        (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier)) ((S.sum S).inCollar p) =
          (S.sum S).inCollar p :=
    ⟨1, one_pos, fun p _ => by rcases p.2 with x | x <;> exact isEmptyElim x⟩
  have hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (N.sum N).carrier, p.1.1 0 < ε →
      ((Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier).trans
        (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier)) ((S.sum S).outCollar p) =
          (S.sum S).outCollar p :=
    ⟨1, one_pos, fun p _ => by rcases p.2 with y | y <;> exact isEmptyElim y⟩
  obtain ⟨j₁, j₂, h⟩ := exists_isVerticalGluing_mappingCylinder (S := S.sum S) (T := S.sum S)
    (U := S.sum S) (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier) hσ
    ⟨1, one_pos, fun p _ => by rcases p.2 with x | x <;> exact isEmptyElim x⟩
    ⟨1, one_pos, fun p _ => by rcases p.2 with y | y <;> exact isEmptyElim y⟩
    (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier) hσ
    ⟨1, one_pos, fun p _ => by rcases p.2 with x | x <;> exact isEmptyElim x⟩
    ⟨1, one_pos, fun p _ => by rcases p.2 with y | y <;> exact isEmptyElim y⟩
    (hσ.diffeomorph_trans hσ) hin hout
  refine ⟨_, _, _, j₁, j₂, rfl, rfl, TwoBordism.Class.mk_eq_mk_iff.2 ?_, h⟩
  exact ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, 1, one_pos,
    fun _ _ => rfl, fun p _ => by rcases p with ⟨t, q | q⟩ <;> rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-! ### Horizontal gluings -/

/-- The cylinder over a gluing of two bordisms `S` and `S'` is a horizontal gluing of the
cylinders over `S` and over `S'`, along the cylinder over the common end. -/
theorem isHorizontalGluing_cylinder {m : ℕ} {M N P : ClosedOrientedManifold m}
    {S : BordismB M N} {S' : BordismB N P} {A : BordismB M P} {a₁ : S.carrier → A.carrier}
    {a₂ : S'.carrier → A.carrier} (h : IsGluing S S' A a₁ a₂) :
    TwoBordism.IsHorizontalGluing (TwoBordism.cylinder S) (TwoBordism.cylinder S')
      (TwoBordism.cylinder A) a₁ a₂ a₁ a₂ (Prod.map id a₁) (Prod.map id a₂) :=
  ⟨h, h,
    ⟨⟨continuous_id.prodMap h.continuous_left, continuous_id.prodMap h.continuous_right⟩,
      ⟨injective_id.prodMap h.injective_left, injective_id.prodMap h.injective_right⟩,
      ⟨h.range_prodMap_union, h.prodMap_eq_prodMap_iff⟩,
      fun q hq => ⟨h.isLocalDiffeomorphAt_prodMap_left q hq, h.preservesAt_prodMap_left q hq⟩,
      fun q hq => ⟨h.isLocalDiffeomorphAt_prodMap_right q hq, h.preservesAt_prodMap_right q hq⟩,
      h.isLocalDiffeomorphAt_cylinder_bicollar,
      TwoBordism.isFaceCollar_outCollar _, TwoBordism.isFaceCollar_inCollar _⟩,
    h.exists_cylinder_inCollar, h.exists_cylinder_outCollar,
    ⟨1, one_pos, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩,
    ⟨1, one_pos, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩⟩

/-- The class of the cylinder over a gluing of two bordisms is a horizontal composite of the
classes of the cylinders over the two bordisms: the horizontal composite of two identity
2-morphisms is the identity of the composite. -/
theorem isHComp_mk_cylinder {m : ℕ} {M N P : ClosedOrientedManifold m} {S : BordismB M N}
    {S' : BordismB N P} {A : BordismB M P} {a₁ : S.carrier → A.carrier}
    {a₂ : S'.carrier → A.carrier} (h : IsGluing S S' A a₁ a₂) :
    TwoBordism.Class.IsHComp a₁ a₂ a₁ a₂ (TwoBordism.Class.mk (TwoBordism.cylinder S))
      (TwoBordism.Class.mk (TwoBordism.cylinder S'))
      (TwoBordism.Class.mk (TwoBordism.cylinder A)) :=
  ⟨_, _, _, _, _, rfl, rfl, rfl, isHorizontalGluing_cylinder h⟩

/-- The source of a horizontal gluing is equivalent to every gluing of the sources of the two
pieces, and its target to every gluing of their targets. -/
theorem equiv_of_isHorizontalGluing {m : ℕ} {M N P : ClosedOrientedManifold m}
    {S T : BordismB M N} {S' T' : BordismB N P} {A B A' B' : BordismB M P}
    {W : TwoBordism S T} {W' : TwoBordism S' T'} {X : TwoBordism A B}
    {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
    {b₂ : T'.carrier → B.carrier} {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}
    (h : TwoBordism.IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j')
    {a₁' : S.carrier → A'.carrier} {a₂' : S'.carrier → A'.carrier}
    {b₁' : T.carrier → B'.carrier} {b₂' : T'.carrier → B'.carrier}
    (hA : IsGluing S S' A' a₁' a₂') (hB : IsGluing T T' B' b₁' b₂') :
    A.Equiv A' ∧ B.Equiv B' :=
  ⟨h.1.equiv hA, h.2.1.equiv hB⟩

/-- The source face of a horizontal gluing is made of the source faces of its two pieces,
through the inclusions of the two sources in the glued source. -/
theorem sourceCollar_zero_of_isHorizontalGluing {m : ℕ} {M N P : ClosedOrientedManifold m}
    {S T : BordismB M N} {S' T' : BordismB N P} {A B : BordismB M P}
    {W : TwoBordism S T} {W' : TwoBordism S' T'} {X : TwoBordism A B}
    {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
    {b₂ : T'.carrier → B.carrier} {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}
    (h : TwoBordism.IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j') :
    (∀ p : S.carrier, j (W.sourceCollar (Manifold.halfLineMk 0, p)) =
        X.sourceCollar (Manifold.halfLineMk 0, a₁ p)) ∧
      ∀ p : S'.carrier, j' (W'.sourceCollar (Manifold.halfLineMk 0, p)) =
        X.sourceCollar (Manifold.halfLineMk 0, a₂ p) := by
  obtain ⟨ε, hε, hcol⟩ := h.2.2.2.2.2.1
  refine hcol (Manifold.halfLineMk 0) ?_
  show Manifold.halfLineCoord (Manifold.halfLineMk 0) < ε
  rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
  exact hε

/-- The target face of a horizontal gluing is made of the target faces of its two pieces,
through the inclusions of the two targets in the glued target. -/
theorem targetCollar_zero_of_isHorizontalGluing {m : ℕ} {M N P : ClosedOrientedManifold m}
    {S T : BordismB M N} {S' T' : BordismB N P} {A B : BordismB M P}
    {W : TwoBordism S T} {W' : TwoBordism S' T'} {X : TwoBordism A B}
    {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
    {b₂ : T'.carrier → B.carrier} {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}
    (h : TwoBordism.IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j') :
    (∀ p : T.carrier, j (W.targetCollar (Manifold.halfLineMk 0, p)) =
        X.targetCollar (Manifold.halfLineMk 0, b₁ p)) ∧
      ∀ p : T'.carrier, j' (W'.targetCollar (Manifold.halfLineMk 0, p)) =
        X.targetCollar (Manifold.halfLineMk 0, b₂ p) := by
  obtain ⟨ε, hε, hcol⟩ := h.2.2.2.2.2.2
  refine hcol (Manifold.halfLineMk 0) ?_
  show Manifold.halfLineCoord (Manifold.halfLineMk 0) < ε
  rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
  exact hε

/-- The side over `M` of a horizontal gluing is the side of its first piece, and the side over
`P` is the side of its second piece. -/
theorem sideCollar_zero_of_isHorizontalGluing {m : ℕ} {M N P : ClosedOrientedManifold m}
    {S T : BordismB M N} {S' T' : BordismB N P} {A B : BordismB M P}
    {W : TwoBordism S T} {W' : TwoBordism S' T'} {X : TwoBordism A B}
    {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
    {b₂ : T'.carrier → B.carrier} {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}
    (h : TwoBordism.IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j') :
    (∀ q : (BordismB.cylinder M).carrier, j (W.inCollar (Manifold.halfLineMk 0, q)) =
        X.inCollar (Manifold.halfLineMk 0, q)) ∧
      ∀ q : (BordismB.cylinder P).carrier, j' (W'.outCollar (Manifold.halfLineMk 0, q)) =
        X.outCollar (Manifold.halfLineMk 0, q) := by
  obtain ⟨ε, hε, hin⟩ := h.2.2.2.1
  obtain ⟨δ, hδ, hout⟩ := h.2.2.2.2.1
  have ht : ∀ {η : ℝ}, 0 < η → (Manifold.halfLineMk 0).1 0 < η := fun {η} hη => by
    show Manifold.halfLineCoord (Manifold.halfLineMk 0) < η
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    exact hη
  exact ⟨fun q => hin (Manifold.halfLineMk 0, q) (ht hε),
    fun q => hout (Manifold.halfLineMk 0, q) (ht hδ)⟩

/-- A bordism with a point off the collar of its side is not a horizontal gluing of two copies
of itself by the identity maps. -/
theorem not_isHorizontalGluing_id_id {m : ℕ} {M : ClosedOrientedManifold m} {S T : BordismB M M}
    (W : TwoBordism S T) (a₁ a₂ : S.carrier → S.carrier) (b₁ b₂ : T.carrier → T.carrier)
    (w : W.carrier) (hw : w ∉ range W.outCollar) :
    ¬ TwoBordism.IsHorizontalGluing W W W a₁ a₂ b₁ b₂ id id := by
  intro h
  obtain ⟨y, hy, -⟩ := (h.2.2.1.2.2.1.2 w w).1 rfl
  exact hw ⟨_, hy.symm⟩

/-- The mapping cylinder of a diffeomorphism `Ψ` from a gluing `A` of `S` and `S'` to a gluing
`B` of `T` and `T'`, which is `ψ` on `S` and `ψ'` on `S'`, is a horizontal gluing of the mapping
cylinders of `ψ` and of `ψ'`. -/
theorem isHorizontalGluing_mappingCylinder {m : ℕ} {M N P : ClosedOrientedManifold m}
    {S T : BordismB M N} {S' T' : BordismB N P} {A B : BordismB M P}
    {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
    {b₂ : T'.carrier → B.carrier} (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂)
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (hψ : S.orientation.Preserves T.orientation ψ)
    (hψin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (S.inCollar p) = T.inCollar p)
    (hψout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (S.outCollar p) = T.outCollar p)
    (ψ' : S'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T'.carrier)
    (hψ' : S'.orientation.Preserves T'.orientation ψ')
    (hψin' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ' (S'.inCollar p) = T'.inCollar p)
    (hψout' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      ψ' (S'.outCollar p) = T'.outCollar p)
    (Ψ : A.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ B.carrier)
    (hΨ : A.orientation.Preserves B.orientation Ψ)
    (hΨin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      Ψ (A.inCollar p) = B.inCollar p)
    (hΨout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      Ψ (A.outCollar p) = B.outCollar p)
    (h₁ : ∀ p : S.carrier, Ψ (a₁ p) = b₁ (ψ p)) (h₂ : ∀ p : S'.carrier, Ψ (a₂ p) = b₂ (ψ' p)) :
    TwoBordism.IsHorizontalGluing (TwoBordism.mappingCylinder ψ hψ hψin hψout)
      (TwoBordism.mappingCylinder ψ' hψ' hψin' hψout') (TwoBordism.mappingCylinder Ψ hΨ hΨin hΨout)
      a₁ a₂ b₁ b₂ (Prod.map id a₁) (Prod.map id a₂) := by
  have h := hA
  have e₁ : ∀ p : T.carrier, Ψ.symm (b₁ p) = a₁ (ψ.symm p) := fun p => by
    rw [← ψ.apply_symm_apply p, ← h₁, Ψ.symm_apply_apply, ψ.apply_symm_apply]
  have e₂ : ∀ p : T'.carrier, Ψ.symm (b₂ p) = a₂ (ψ'.symm p) := fun p => by
    rw [← ψ'.apply_symm_apply p, ← h₂, Ψ.symm_apply_apply, ψ'.apply_symm_apply]
  exact ⟨hA, hB,
    ⟨⟨continuous_id.prodMap h.continuous_left, continuous_id.prodMap h.continuous_right⟩,
      ⟨injective_id.prodMap h.injective_left, injective_id.prodMap h.injective_right⟩,
      ⟨h.range_prodMap_union, h.prodMap_eq_prodMap_iff⟩,
      fun q hq => ⟨h.isLocalDiffeomorphAt_prodMap_left q hq, h.preservesAt_prodMap_left q hq⟩,
      fun q hq => ⟨h.isLocalDiffeomorphAt_prodMap_right q hq, h.preservesAt_prodMap_right q hq⟩,
      h.isLocalDiffeomorphAt_cylinder_bicollar,
      TwoBordism.isFaceCollar_outCollar _, TwoBordism.isFaceCollar_inCollar _⟩,
    h.exists_cylinder_inCollar, h.exists_cylinder_outCollar,
    ⟨1, one_pos, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩,
    ⟨1, one_pos, fun t _ => ⟨fun p => congrArg (fun z => cylinderOutCollar A.carrier (t, z))
      (e₁ p).symm, fun p => congrArg (fun z => cylinderOutCollar A.carrier (t, z)) (e₂ p).symm⟩⟩⟩

/-- The class of the mapping cylinder of a diffeomorphism `Ψ` from a gluing of `S` and `S'` to
a gluing of `T` and `T'`, which is `ψ` on `S` and `ψ'` on `S'`, is a horizontal composite of the
classes of the mapping cylinders of `ψ` and of `ψ'`. -/
theorem isHComp_mk_mappingCylinder {m : ℕ} {M N P : ClosedOrientedManifold m}
    {S T : BordismB M N} {S' T' : BordismB N P} {A B : BordismB M P}
    {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
    {b₂ : T'.carrier → B.carrier} (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂)
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (hψ : S.orientation.Preserves T.orientation ψ)
    (hψin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (S.inCollar p) = T.inCollar p)
    (hψout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (S.outCollar p) = T.outCollar p)
    (ψ' : S'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T'.carrier)
    (hψ' : S'.orientation.Preserves T'.orientation ψ')
    (hψin' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ' (S'.inCollar p) = T'.inCollar p)
    (hψout' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      ψ' (S'.outCollar p) = T'.outCollar p)
    (Ψ : A.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ B.carrier)
    (hΨ : A.orientation.Preserves B.orientation Ψ)
    (hΨin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      Ψ (A.inCollar p) = B.inCollar p)
    (hΨout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      Ψ (A.outCollar p) = B.outCollar p)
    (h₁ : ∀ p : S.carrier, Ψ (a₁ p) = b₁ (ψ p)) (h₂ : ∀ p : S'.carrier, Ψ (a₂ p) = b₂ (ψ' p)) :
    TwoBordism.Class.IsHComp a₁ a₂ b₁ b₂
      (TwoBordism.Class.mk (TwoBordism.mappingCylinder ψ hψ hψin hψout))
      (TwoBordism.Class.mk (TwoBordism.mappingCylinder ψ' hψ' hψin' hψout'))
      (TwoBordism.Class.mk (TwoBordism.mappingCylinder Ψ hΨ hΨin hΨout)) :=
  ⟨_, _, _, _, _, rfl, rfl, rfl,
    isHorizontalGluing_mappingCylinder hA hB ψ hψ hψin hψout ψ' hψ' hψin' hψout' Ψ hΨ hΨin hΨout
      h₁ h₂⟩

/-- A vertical gluing is unique: two vertical gluings of the same two bordisms are related by an
orientation-preserving diffeomorphism which matches the inclusions of the two pieces and, near
the boundary, the collars of the source and of the target. -/
theorem exists_diffeomorph_of_isVerticalGluing {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T U : BordismB M N} {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {X X' : TwoBordism S U}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    {j₁' : W₁.carrier → X'.carrier} {j₂' : W₂.carrier → X'.carrier}
    (h : TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂)
    (h' : TwoBordism.IsVerticalGluing W₁ W₂ X' j₁' j₂') :
    ∃ ψ : X.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ X'.carrier,
      X.orientation.Preserves X'.orientation ψ ∧ (∀ a, ψ (j₁ a) = j₁' a) ∧
        (∀ b, ψ (j₂ b) = j₂' b) ∧ ∃ ε : ℝ, 0 < ε ∧
          (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
            ψ (X.sourceCollar p) = X'.sourceCollar p) ∧
          ∀ p : EuclideanHalfSpace 1 × U.carrier, p.1.1 0 < ε →
            ψ (X.targetCollar p) = X'.targetCollar p := by
  obtain ⟨hs, ⟨ε₁, hε₁, hsrc⟩, ⟨ε₂, hε₂, htgt⟩, -⟩ := h
  obtain ⟨hs', ⟨ε₁', hε₁', hsrc'⟩, ⟨ε₂', hε₂', htgt'⟩, -⟩ := h'
  obtain ⟨ψ, hψ, h₁, h₂⟩ := exists_diffeomorph_of_isSeamGluing hs hs' W₁.injective_targetCollar
  refine ⟨ψ, hψ, h₁, h₂, min (min ε₁ ε₁') (min ε₂ ε₂'),
    lt_min (lt_min hε₁ hε₁') (lt_min hε₂ hε₂'), fun p hp => ?_, fun p hp => ?_⟩
  · rw [← hsrc p (hp.trans_le ((min_le_left _ _).trans (min_le_left _ _))), h₁,
      hsrc' p (hp.trans_le ((min_le_left _ _).trans (min_le_right _ _)))]
  · rw [← htgt p (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))), h₂,
      htgt' p (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))]

/-- Between bordisms of closed manifolds, where a bordism between bordisms has no sides, a
vertical gluing is unique up to equivalence: two vertical gluings of the same two bordisms are
equivalent. -/
theorem equiv_of_isVerticalGluing_of_isEmpty {m : ℕ} {M N : ClosedOrientedManifold m}
    [IsEmpty M.carrier] [IsEmpty N.carrier] {S T U : BordismB M N} {W₁ : TwoBordism S T}
    {W₂ : TwoBordism T U} {X X' : TwoBordism S U} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} {j₁' : W₁.carrier → X'.carrier}
    {j₂' : W₂.carrier → X'.carrier} (h : TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂)
    (h' : TwoBordism.IsVerticalGluing W₁ W₂ X' j₁' j₂') : X.Equiv X' := by
  obtain ⟨ψ, hψ, -, -, ε, hε, hsrc, htgt⟩ := exists_diffeomorph_of_isVerticalGluing h h'
  exact ⟨ψ, hψ, ε, hε, hsrc, htgt,
    fun p _ => isEmptyElim (cylinderDiffeomorph M p.2).2,
    fun p _ => isEmptyElim (cylinderDiffeomorph N p.2).2⟩

/-- A vertical gluing stays one when its two pieces are replaced by equivalent bordisms. -/
theorem exists_isVerticalGluing_of_equiv {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T U : BordismB M N} {W₁ V₁ : TwoBordism S T} {W₂ V₂ : TwoBordism T U}
    {X : TwoBordism S U} {k₁ : V₁.carrier → X.carrier} {k₂ : V₂.carrier → X.carrier}
    (h : TwoBordism.IsVerticalGluing V₁ V₂ X k₁ k₂) (hW₁ : W₁.Equiv V₁) (hW₂ : W₂.Equiv V₂) :
    ∃ (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier),
      TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂ := by
  obtain ⟨ψ₁, hψ₁, ε₁, hε₁, hsrc₁, htgt₁, hin₁, hout₁⟩ := hW₁
  obtain ⟨ψ₂, hψ₂, ε₂, hε₂, hsrc₂, htgt₂, hin₂, hout₂⟩ := hW₂
  obtain ⟨hs, ⟨δ₁, hδ₁, ksrc⟩, ⟨δ₂, hδ₂, ktgt⟩, κ₁, κ₂, δ, hδ, kM, kN⟩ := h
  refine ⟨k₁ ∘ ψ₁, k₂ ∘ ψ₂, ?_, ⟨min ε₁ δ₁, lt_min hε₁ hδ₁, fun p hp => ?_⟩,
    ⟨min ε₂ δ₂, lt_min hε₂ hδ₂, fun p hp => ?_⟩, κ₁, κ₂, min (min ε₁ ε₂) δ,
    lt_min (lt_min hε₁ hε₂) hδ, fun t u x ht => ⟨?_, ?_⟩, fun t u y ht => ⟨?_, ?_⟩⟩
  · exact isSeamGluing_comp_of_collar_eq hs ψ₁ ψ₂ hψ₁ hψ₂ (lt_min hε₁ hε₂)
      (fun p hp => htgt₁ p (hp.trans_le (min_le_left _ _)))
      (fun p hp => hsrc₂ p (hp.trans_le (min_le_right _ _)))
  · rw [Function.comp_apply, hsrc₁ p (hp.trans_le (min_le_left _ _)),
      ksrc p (hp.trans_le (min_le_right _ _))]
  · rw [Function.comp_apply, htgt₂ p (hp.trans_le (min_le_left _ _)),
      ktgt p (hp.trans_le (min_le_right _ _))]
  · rw [Function.comp_apply,
      hin₁ (t, _) (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _)))]
    exact (kM t u x (ht.trans_le (min_le_right _ _))).1
  · rw [Function.comp_apply,
      hin₂ (t, _) (ht.trans_le ((min_le_left _ _).trans (min_le_right _ _)))]
    exact (kM t u x (ht.trans_le (min_le_right _ _))).2
  · rw [Function.comp_apply,
      hout₁ (t, _) (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _)))]
    exact (kN t u y (ht.trans_le (min_le_right _ _))).1
  · rw [Function.comp_apply,
      hout₂ (t, _) (ht.trans_le ((min_le_left _ _).trans (min_le_right _ _)))]
    exact (kN t u y (ht.trans_le (min_le_right _ _))).2

/-- Between bordisms of closed manifolds, vertical composition of classes is single-valued: two
vertical composites of the same two classes are equal. -/
theorem isVComp_unique_of_isEmpty {m : ℕ} {M N : ClosedOrientedManifold m} [IsEmpty M.carrier]
    [IsEmpty N.carrier] {S T U : BordismB M N} {f : TwoBordism.Class S T}
    {g : TwoBordism.Class T U} {c c' : TwoBordism.Class S U}
    (h : TwoBordism.Class.IsVComp f g c) (h' : TwoBordism.Class.IsVComp f g c') : c = c' := by
  obtain ⟨W₁, W₂, X, j₁, j₂, rfl, rfl, rfl, hX⟩ := h
  obtain ⟨V₁, V₂, X', k₁, k₂, hV₁, hV₂, rfl, hX'⟩ := h'
  obtain ⟨l₁, l₂, hl⟩ := exists_isVerticalGluing_of_equiv hX'
    (TwoBordism.Class.mk_eq_mk_iff.1 hV₁.symm) (TwoBordism.Class.mk_eq_mk_iff.1 hV₂.symm)
  exact TwoBordism.Class.mk_eq_mk_iff.2 (equiv_of_isVerticalGluing_of_isEmpty hX hl)

/-- Two vertical gluings of the same two bordisms whose sides are placed in the same way, by
maps `κ₁`, `κ₂` whose images cover the segment, are equivalent: the placement of the sides is
the only freedom in a vertical gluing. -/
theorem equiv_of_isVerticalGluing_of_kappa {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T U : BordismB M N} {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {X X' : TwoBordism S U}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    {j₁' : W₁.carrier → X'.carrier} {j₂' : W₂.carrier → X'.carrier}
    (h : TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂)
    (h' : TwoBordism.IsVerticalGluing W₁ W₂ X' j₁' j₂')
    {κ₁ κ₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1} (hκ : range κ₁ ∪ range κ₂ = univ) {ε : ℝ}
    (hε : 0 < ε)
    (hM : ∀ (t : EuclideanHalfSpace 1) (u : Set.Icc (0 : ℝ) 1) (x : M.carrier), t.1 0 < ε →
      (j₁ (W₁.inCollar (t, (cylinderDiffeomorph M).symm (u, x))) =
          X.inCollar (t, (cylinderDiffeomorph M).symm (κ₁ u, x)) ∧
        j₂ (W₂.inCollar (t, (cylinderDiffeomorph M).symm (u, x))) =
          X.inCollar (t, (cylinderDiffeomorph M).symm (κ₂ u, x))) ∧
      j₁' (W₁.inCollar (t, (cylinderDiffeomorph M).symm (u, x))) =
          X'.inCollar (t, (cylinderDiffeomorph M).symm (κ₁ u, x)) ∧
        j₂' (W₂.inCollar (t, (cylinderDiffeomorph M).symm (u, x))) =
          X'.inCollar (t, (cylinderDiffeomorph M).symm (κ₂ u, x)))
    (hN : ∀ (t : EuclideanHalfSpace 1) (u : Set.Icc (0 : ℝ) 1) (y : N.carrier), t.1 0 < ε →
      (j₁ (W₁.outCollar (t, (cylinderDiffeomorph N).symm (u, y))) =
          X.outCollar (t, (cylinderDiffeomorph N).symm (κ₁ u, y)) ∧
        j₂ (W₂.outCollar (t, (cylinderDiffeomorph N).symm (u, y))) =
          X.outCollar (t, (cylinderDiffeomorph N).symm (κ₂ u, y))) ∧
      j₁' (W₁.outCollar (t, (cylinderDiffeomorph N).symm (u, y))) =
          X'.outCollar (t, (cylinderDiffeomorph N).symm (κ₁ u, y)) ∧
        j₂' (W₂.outCollar (t, (cylinderDiffeomorph N).symm (u, y))) =
          X'.outCollar (t, (cylinderDiffeomorph N).symm (κ₂ u, y))) :
    X.Equiv X' := by
  obtain ⟨ψ, hψ, h₁, h₂, δ, hδ, hsrc, htgt⟩ := exists_diffeomorph_of_isVerticalGluing h h'
  have hcov : ∀ v : Set.Icc (0 : ℝ) 1, (∃ u, κ₁ u = v) ∨ ∃ u, κ₂ u = v := fun v =>
    (mem_union v _ _).1 (hκ ▸ mem_univ v)
  refine ⟨ψ, hψ, min δ ε, lt_min hδ hε, fun p hp => hsrc p (hp.trans_le (min_le_left _ _)),
    fun p hp => htgt p (hp.trans_le (min_le_left _ _)), ?_, ?_⟩
  · rintro ⟨t, q⟩ hp
    have ht : t.1 0 < ε := hp.trans_le (min_le_right _ _)
    have key : ∀ (v : Set.Icc (0 : ℝ) 1) (x : M.carrier),
        ψ (X.inCollar (t, (cylinderDiffeomorph M).symm (v, x)))
          = X'.inCollar (t, (cylinderDiffeomorph M).symm (v, x)) := by
      intro v x
      rcases hcov v with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · rw [← (hM t u x ht).1.1, h₁, (hM t u x ht).2.1]
      · rw [← (hM t u x ht).1.2, h₂, (hM t u x ht).2.2]
    have hq := key (cylinderDiffeomorph M q).1 (cylinderDiffeomorph M q).2
    rwa [Prod.mk.eta, (cylinderDiffeomorph M).symm_apply_apply] at hq
  · rintro ⟨t, q⟩ hp
    have ht : t.1 0 < ε := hp.trans_le (min_le_right _ _)
    have key : ∀ (v : Set.Icc (0 : ℝ) 1) (y : N.carrier),
        ψ (X.outCollar (t, (cylinderDiffeomorph N).symm (v, y)))
          = X'.outCollar (t, (cylinderDiffeomorph N).symm (v, y)) := by
      intro v y
      rcases hcov v with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · rw [← (hN t u y ht).1.1, h₁, (hN t u y ht).2.1]
      · rw [← (hN t u y ht).1.2, h₂, (hN t u y ht).2.2]
    have hq := key (cylinderDiffeomorph N q).1 (cylinderDiffeomorph N q).2
    rwa [Prod.mk.eta, (cylinderDiffeomorph N).symm_apply_apply] at hq

/-- Two horizontal gluings of the same two bordisms, over the same gluings of their sources and of
their targets, are related by an orientation-preserving diffeomorphism which matches the two
pieces and, near the boundary, the collars of the source, of the target and of the two sides. -/
theorem exists_diffeomorph_of_isHorizontalGluing {m : ℕ}
    {M N P : ClosedOrientedManifold m} {S T : BordismB M N} {S' T' : BordismB N P}
    {A B : BordismB M P} {W : TwoBordism S T} {W' : TwoBordism S' T'} {X X' : TwoBordism A B}
    {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
    {b₂ : T'.carrier → B.carrier} {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}
    {k : W.carrier → X'.carrier} {k' : W'.carrier → X'.carrier}
    (h : TwoBordism.IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j')
    (h' : TwoBordism.IsHorizontalGluing W W' X' a₁ a₂ b₁ b₂ k k') :
    ∃ ψ : X.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ X'.carrier,
      X.orientation.Preserves X'.orientation ψ ∧ (∀ w, ψ (j w) = k w) ∧
        (∀ w, ψ (j' w) = k' w) ∧ ∃ ε : ℝ, 0 < ε ∧
          (∀ p : EuclideanHalfSpace 1 × A.carrier, p.1.1 0 < ε →
            ψ (X.sourceCollar p) = X'.sourceCollar p) ∧
          (∀ p : EuclideanHalfSpace 1 × B.carrier, p.1.1 0 < ε →
            ψ (X.targetCollar p) = X'.targetCollar p) ∧
          (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε →
            ψ (X.inCollar p) = X'.inCollar p) ∧
          ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder P).carrier, p.1.1 0 < ε →
            ψ (X.outCollar p) = X'.outCollar p := by
  obtain ⟨hA, hB, hs, ⟨ε₁, hε₁, hin⟩, ⟨ε₂, hε₂, hout⟩, ⟨ε₃, hε₃, hsrc⟩, ⟨ε₄, hε₄, htgt⟩⟩ := h
  obtain ⟨-, -, hs', ⟨δ₁, hδ₁, hin'⟩, ⟨δ₂, hδ₂, hout'⟩, ⟨δ₃, hδ₃, hsrc'⟩, ⟨δ₄, hδ₄, htgt'⟩⟩ := h'
  obtain ⟨ψ, hψ, h₁, h₂⟩ := exists_diffeomorph_of_isSeamGluing hs hs' W.injective_outCollar
  obtain ⟨ε, hε, hle⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ ∧ ε ≤ δ₁ ∧ ε ≤ δ₂ ∧
      ε ≤ δ₃ ∧ ε ≤ δ₄ :=
    ⟨min (min (min ε₁ ε₂) (min ε₃ ε₄)) (min (min δ₁ δ₂) (min δ₃ δ₄)),
      lt_min (lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄))
        (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈⟩ := hle
  refine ⟨ψ, hψ, h₁, h₂, ε, hε, ?_, ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rintro ⟨t, q⟩ hp
    rcases hA.exists_eq q with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [← (hsrc t (hp.trans_le l₃)).1 w, h₁, (hsrc' t (hp.trans_le l₇)).1 w]
    · rw [← (hsrc t (hp.trans_le l₃)).2 w, h₂, (hsrc' t (hp.trans_le l₇)).2 w]
  · rintro ⟨t, q⟩ hp
    rcases hB.exists_eq q with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [← (htgt t (hp.trans_le l₄)).1 w, h₁, (htgt' t (hp.trans_le l₈)).1 w]
    · rw [← (htgt t (hp.trans_le l₄)).2 w, h₂, (htgt' t (hp.trans_le l₈)).2 w]
  · rw [← hin p (hp.trans_le l₁), h₁, hin' p (hp.trans_le l₅)]
  · rw [← hout p (hp.trans_le l₂), h₂, hout' p (hp.trans_le l₆)]

/-- A horizontal gluing is unique up to equivalence: two horizontal gluings of the same two
bordisms, over the same gluings of their sources and of their targets, are equivalent. -/
theorem equiv_of_isHorizontalGluing_of_isHorizontalGluing {m : ℕ}
    {M N P : ClosedOrientedManifold m} {S T : BordismB M N} {S' T' : BordismB N P}
    {A B : BordismB M P} {W : TwoBordism S T} {W' : TwoBordism S' T'} {X X' : TwoBordism A B}
    {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
    {b₂ : T'.carrier → B.carrier} {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}
    {k : W.carrier → X'.carrier} {k' : W'.carrier → X'.carrier}
    (h : TwoBordism.IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j')
    (h' : TwoBordism.IsHorizontalGluing W W' X' a₁ a₂ b₁ b₂ k k') : X.Equiv X' := by
  obtain ⟨ψ, hψ, -, -, hcol⟩ := exists_diffeomorph_of_isHorizontalGluing h h'
  exact ⟨ψ, hψ, hcol⟩

/-- A horizontal gluing stays one when its two pieces are replaced by equivalent bordisms. -/
theorem exists_isHorizontalGluing_of_equiv {m : ℕ} {M N P : ClosedOrientedManifold m}
    {S T : BordismB M N} {S' T' : BordismB N P} {A B : BordismB M P} {W V : TwoBordism S T}
    {W' V' : TwoBordism S' T'} {X : TwoBordism A B} {a₁ : S.carrier → A.carrier}
    {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier}
    {k : V.carrier → X.carrier} {k' : V'.carrier → X.carrier}
    (h : TwoBordism.IsHorizontalGluing V V' X a₁ a₂ b₁ b₂ k k') (hW : W.Equiv V)
    (hW' : W'.Equiv V') :
    ∃ (j : W.carrier → X.carrier) (j' : W'.carrier → X.carrier),
      TwoBordism.IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j' := by
  obtain ⟨ψ, hψ, ε, hε, hsrc, htgt, hin, hout⟩ := hW
  obtain ⟨ψ', hψ', ε', hε', hsrc', htgt', hin', hout'⟩ := hW'
  obtain ⟨hA, hB, hs, ⟨ε₁, hε₁, kin⟩, ⟨ε₂, hε₂, kout⟩, ⟨ε₃, hε₃, ksrc⟩, ⟨ε₄, hε₄, ktgt⟩⟩ := h
  refine ⟨k ∘ ψ, k' ∘ ψ', hA, hB, ?_, ⟨min ε ε₁, lt_min hε hε₁, fun p hp => ?_⟩,
    ⟨min ε' ε₂, lt_min hε' hε₂, fun p hp => ?_⟩,
    ⟨min (min ε ε') ε₃, lt_min (lt_min hε hε') hε₃, fun t ht => ⟨fun p => ?_, fun p => ?_⟩⟩,
    ⟨min (min ε ε') ε₄, lt_min (lt_min hε hε') hε₄, fun t ht => ⟨fun p => ?_, fun p => ?_⟩⟩⟩
  · exact isSeamGluing_comp_of_collar_eq hs ψ ψ' hψ hψ' (lt_min hε hε')
      (fun p hp => hout p (hp.trans_le (min_le_left _ _)))
      (fun p hp => hin' p (hp.trans_le (min_le_right _ _)))
  · rw [Function.comp_apply, hin p (hp.trans_le (min_le_left _ _)),
      kin p (hp.trans_le (min_le_right _ _))]
  · rw [Function.comp_apply, hout' p (hp.trans_le (min_le_left _ _)),
      kout p (hp.trans_le (min_le_right _ _))]
  · rw [Function.comp_apply,
      hsrc (t, p) (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
      (ksrc t (ht.trans_le (min_le_right _ _))).1 p]
  · rw [Function.comp_apply,
      hsrc' (t, p) (ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))),
      (ksrc t (ht.trans_le (min_le_right _ _))).2 p]
  · rw [Function.comp_apply,
      htgt (t, p) (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
      (ktgt t (ht.trans_le (min_le_right _ _))).1 p]
  · rw [Function.comp_apply,
      htgt' (t, p) (ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))),
      (ktgt t (ht.trans_le (min_le_right _ _))).2 p]

/-- Horizontal composition of classes is single-valued: over given gluings of the sources and
of the targets, two horizontal composites of the same two classes are equal. -/
theorem isHComp_unique {m : ℕ} {M N P : ClosedOrientedManifold m} {S T : BordismB M N}
    {S' T' : BordismB N P} {A B : BordismB M P} {a₁ : S.carrier → A.carrier}
    {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier}
    {f : TwoBordism.Class S T} {g : TwoBordism.Class S' T'} {c c' : TwoBordism.Class A B}
    (h : TwoBordism.Class.IsHComp a₁ a₂ b₁ b₂ f g c)
    (h' : TwoBordism.Class.IsHComp a₁ a₂ b₁ b₂ f g c') : c = c' := by
  obtain ⟨W, W', X, j, j', rfl, rfl, rfl, hX⟩ := h
  obtain ⟨V, V', X', k, k', hV, hV', rfl, hX'⟩ := h'
  obtain ⟨l, l', hl⟩ := exists_isHorizontalGluing_of_equiv hX'
    (TwoBordism.Class.mk_eq_mk_iff.1 hV.symm) (TwoBordism.Class.mk_eq_mk_iff.1 hV'.symm)
  exact TwoBordism.Class.mk_eq_mk_iff.2 (equiv_of_isHorizontalGluing_of_isHorizontalGluing hX hl)

/-- In a vertical gluing with a non-empty side, maps `κ₁`, `κ₂` that place the side collars of
the two pieces in the side collar of the composite put two segments end to end in one: `κ₁`
starts at `0`, it ends where `κ₂` starts, `κ₂` ends at `1`, and both are injective. -/
theorem kappa_of_isVerticalGluing {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T U : BordismB M N} {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {X : TwoBordism S U}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂) (x : M.carrier)
    {κ₁ κ₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1} {ε : ℝ} (hε : 0 < ε)
    (hκ : ∀ (t : EuclideanHalfSpace 1) (u : Set.Icc (0 : ℝ) 1) (x : M.carrier), t.1 0 < ε →
      j₁ (W₁.inCollar (t, (cylinderDiffeomorph M).symm (u, x))) =
          X.inCollar (t, (cylinderDiffeomorph M).symm (κ₁ u, x)) ∧
        j₂ (W₂.inCollar (t, (cylinderDiffeomorph M).symm (u, x))) =
          X.inCollar (t, (cylinderDiffeomorph M).symm (κ₂ u, x))) :
    κ₁ 0 = 0 ∧ κ₁ 1 = κ₂ 0 ∧ κ₂ 1 = 1 ∧ Injective κ₁ ∧ Injective κ₂ := by
  obtain ⟨hseam, ⟨ε₁, hε₁, hsrc⟩, ⟨ε₂, hε₂, htgt⟩, -⟩ := h
  have hinj₁ : Injective j₁ := hseam.2.1.1
  have hinj₂ : Injective j₂ := hseam.2.1.2
  have hglue := hseam.2.2.1.2
  have ht0 : ∀ δ : ℝ, 0 < δ → (Manifold.halfLineMk 0 : EuclideanHalfSpace 1).1 0 < δ := by
    intro δ hδ
    show Manifold.halfLineCoord (Manifold.halfLineMk 0) < δ
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    exact hδ
  -- the two ends of the segment, read in the cylinder
  have hin : ∀ y : M.carrier, (cylinderDiffeomorph M).symm (0, y)
      = (BordismB.cylinder M).inCollar (Manifold.halfLineMk 0, y) := by
    intro y
    exact (congrArg (cylinderDiffeomorph M).symm (cylinderDiffeomorph_inCollar_zero y)).symm.trans
      ((cylinderDiffeomorph M).symm_apply_apply _)
  have hout : ∀ y : M.carrier, (cylinderDiffeomorph M).symm (1, y)
      = (BordismB.cylinder M).outCollar (Manifold.halfLineMk 0, y) := by
    intro y
    exact (congrArg (cylinderDiffeomorph M).symm (cylinderDiffeomorph_outCollar_zero y)).symm.trans
      ((cylinderDiffeomorph M).symm_apply_apply _)
  -- a value of `κ` is read off from a point of the side collar of the composite
  have hread : ∀ {a b : Set.Icc (0 : ℝ) 1},
      X.inCollar (Manifold.halfLineMk 0, (cylinderDiffeomorph M).symm (a, x))
        = X.inCollar (Manifold.halfLineMk 0, (cylinderDiffeomorph M).symm (b, x)) → a = b := by
    intro a b hab
    have h1 := (Prod.ext_iff.1 (X.injective_inCollar hab)).2
    exact (Prod.ext_iff.1 ((cylinderDiffeomorph M).symm.injective h1)).1
  obtain ⟨δ₁, hδ₁, hW₁s⟩ := W₁.exists_sourceCollar_inCollar
  obtain ⟨δ₂, hδ₂, hW₁t⟩ := W₁.exists_targetCollar_inCollar
  obtain ⟨δ₃, hδ₃, hW₂s⟩ := W₂.exists_sourceCollar_inCollar
  obtain ⟨δ₄, hδ₄, hW₂t⟩ := W₂.exists_targetCollar_inCollar
  obtain ⟨δ₅, hδ₅, hXs⟩ := X.exists_sourceCollar_inCollar
  obtain ⟨δ₆, hδ₆, hXt⟩ := X.exists_targetCollar_inCollar
  refine ⟨hread ?_, hread ?_, hread ?_, ?_, ?_⟩
  · -- the bottom corner
    rw [← (hκ _ 0 x (ht0 ε hε)).1, hin,
      ← hW₁s _ _ x (ht0 δ₁ hδ₁) (ht0 δ₁ hδ₁), hsrc _ (ht0 ε₁ hε₁),
      hXs _ _ x (ht0 δ₅ hδ₅) (ht0 δ₅ hδ₅)]
  · -- the seam
    rw [← (hκ _ 1 x (ht0 ε hε)).1, ← (hκ _ 0 x (ht0 ε hε)).2, hout, hin,
      ← hW₁t _ _ x (ht0 δ₂ hδ₂) (ht0 δ₂ hδ₂), ← hW₂s _ _ x (ht0 δ₃ hδ₃) (ht0 δ₃ hδ₃)]
    exact (hglue _ _).2 ⟨_, rfl, rfl⟩
  · -- the top corner
    rw [← (hκ _ 1 x (ht0 ε hε)).2, hout,
      ← hW₂t _ _ x (ht0 δ₄ hδ₄) (ht0 δ₄ hδ₄), htgt _ (ht0 ε₂ hε₂),
      hXt _ _ x (ht0 δ₆ hδ₆) (ht0 δ₆ hδ₆)]
  · intro a b hab
    have h1 := (hκ (Manifold.halfLineMk 0) a x (ht0 ε hε)).1
    rw [hab, ← (hκ (Manifold.halfLineMk 0) b x (ht0 ε hε)).1] at h1
    have h2 := (Prod.ext_iff.1 (W₁.injective_inCollar (hinj₁ h1))).2
    exact (Prod.ext_iff.1 ((cylinderDiffeomorph M).symm.injective h2)).1
  · intro a b hab
    have h1 := (hκ (Manifold.halfLineMk 0) a x (ht0 ε hε)).2
    rw [hab, ← (hκ (Manifold.halfLineMk 0) b x (ht0 ε hε)).2] at h1
    have h2 := (Prod.ext_iff.1 (W₂.injective_inCollar (hinj₂ h1))).2
    exact (Prod.ext_iff.1 ((cylinderDiffeomorph M).symm.injective h2)).1

/-! ### Vertical gluings do not depend on the placement of the sides -/

/-- A vertical gluing does not depend on the maps of the segment which place the sides of the
two pieces: two vertical gluings of the same two oriented bordisms are equivalent, whenever the
underlying bordisms are vertical gluings for two pairs `κ₁`, `κ₂` and `κ₁'`, `κ₂'` of maps which
identify two stacked segments with one. -/
theorem equiv_of_isVerticalGluing_of_isVGluing {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T U : BordismB M N} {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {X X' : TwoBordism S U}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    {j₁' : W₁.carrier → X'.carrier} {j₂' : W₂.carrier → X'.carrier}
    (h : TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂)
    (h' : TwoBordism.IsVerticalGluing W₁ W₂ X' j₁' j₂')
    {κ₁ κ₂ κ₁' κ₂' : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1}
    (hκ : Unoriented.BordismB.TwoBordism.IsVGluing κ₁ κ₂ W₁.forget W₂.forget X.forget j₁ j₂)
    (hκ' : Unoriented.BordismB.TwoBordism.IsVGluing κ₁' κ₂' W₁.forget W₂.forget X'.forget
      j₁' j₂') : X.Equiv X' :=
  h.equiv_of_isVGluing_forget h' hκ hκ'

/-- The cylinder is a unit for vertical gluing, on the right: every oriented bordism `W` from
`S` to `T` is a vertical gluing of `W` and the cylinder over `T`, by maps for which the
underlying bordisms are a vertical gluing for a pair `κ₁`, `κ₂` of maps of the segment. -/
theorem exists_isVerticalGluing_cylinder_right {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T : BordismB M N} (W : TwoBordism S T) :
    ∃ (j₁ : W.carrier → W.carrier) (j₂ : (TwoBordism.cylinder T).carrier → W.carrier)
      (κ₁ κ₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1),
      TwoBordism.IsVerticalGluing W (TwoBordism.cylinder T) W j₁ j₂ ∧
        Unoriented.BordismB.TwoBordism.IsVGluing κ₁ κ₂ W.forget (TwoBordism.cylinder T).forget
          W.forget j₁ j₂ :=
  W.exists_isVerticalGluing_isVGluing_cylinder_right

/-- The cylinder is a unit for vertical gluing, on the left: every oriented bordism `W` from
`S` to `T` is a vertical gluing of the cylinder over `S` and `W`, by maps for which the
underlying bordisms are a vertical gluing for a pair `κ₁`, `κ₂` of maps of the segment. -/
theorem exists_isVerticalGluing_cylinder_left {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T : BordismB M N} (W : TwoBordism S T) :
    ∃ (j₁ : (TwoBordism.cylinder S).carrier → W.carrier) (j₂ : W.carrier → W.carrier)
      (κ₁ κ₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1),
      TwoBordism.IsVerticalGluing (TwoBordism.cylinder S) W W j₁ j₂ ∧
        Unoriented.BordismB.TwoBordism.IsVGluing κ₁ κ₂ (TwoBordism.cylinder S).forget W.forget
          W.forget j₁ j₂ :=
  W.exists_isVerticalGluing_isVGluing_cylinder_left

/-- The class of a cylinder is a unit for the vertical composition of classes, on both sides:
every class `a` of bordisms from `S` to `T` is a vertical composite of `a` and the identity of
`T`, and of the identity of `S` and `a`. -/
theorem isVComp_id {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}
    (a : TwoBordism.Class S T) :
    TwoBordism.Class.IsVComp a (TwoBordism.Class.id T) a ∧
      TwoBordism.Class.IsVComp (TwoBordism.Class.id S) a a := by
  obtain ⟨W, rfl⟩ := a.exists_rep
  obtain ⟨j₁, j₂, h⟩ := W.exists_isVerticalGluing_cylinder_right
  obtain ⟨i₁, i₂, h'⟩ := W.exists_isVerticalGluing_cylinder_left
  exact ⟨⟨W, TwoBordism.cylinder T, W, j₁, j₂, rfl, rfl, rfl, h⟩,
    ⟨TwoBordism.cylinder S, W, W, i₁, i₂, rfl, rfl, rfl, h'⟩⟩

/-- Every vertical gluing of an oriented bordism `W` with the cylinder over its target gives
back `W`, up to equivalence, for any pair `κ₁`, `κ₂` of maps which identify two stacked
segments with one: the identity law does not depend on the placement of the sides. -/
theorem equiv_of_isVerticalGluing_cylinder_right {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T : BordismB M N} {W X : TwoBordism S T} {j₁ : W.carrier → X.carrier}
    {j₂ : (TwoBordism.cylinder T).carrier → X.carrier}
    (h : TwoBordism.IsVerticalGluing W (TwoBordism.cylinder T) X j₁ j₂)
    {κ₁ κ₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1}
    (hκ : Unoriented.BordismB.TwoBordism.IsVGluing κ₁ κ₂ W.forget (TwoBordism.cylinder T).forget
      X.forget j₁ j₂) : X.Equiv W :=
  h.equiv_of_cylinder_right hκ

/-- Every vertical gluing of the cylinder over the source of an oriented bordism `W` with `W`
gives back `W`, up to equivalence, for any pair `κ₁`, `κ₂` of maps which identify two stacked
segments with one. -/
theorem equiv_of_isVerticalGluing_cylinder_left {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T : BordismB M N} {W X : TwoBordism S T}
    {j₁ : (TwoBordism.cylinder S).carrier → X.carrier} {j₂ : W.carrier → X.carrier}
    (h : TwoBordism.IsVerticalGluing (TwoBordism.cylinder S) W X j₁ j₂)
    {κ₁ κ₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1}
    (hκ : Unoriented.BordismB.TwoBordism.IsVGluing κ₁ κ₂ (TwoBordism.cylinder S).forget W.forget
      X.forget j₁ j₂) : X.Equiv W :=
  h.equiv_of_cylinder_left hκ

/-! ### Vertical gluings are unique -/

/-- Nothing need be asked of the maps of the segment which place the sides of the two pieces of
a vertical gluing: whatever they are, they identify two stacked segments with one, and the
underlying bordisms are a vertical gluing in the sense of
`Unoriented.BordismB.TwoBordism.IsVGluing`. -/
theorem exists_isVGluing_forget_of_isVerticalGluing {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T U : BordismB M N} {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {X : TwoBordism S U}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂) :
    ∃ κ₁ κ₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
      Unoriented.BordismB.TwoBordism.IsVGluing κ₁ κ₂ W₁.forget W₂.forget X.forget j₁ j₂ :=
  h.exists_isVGluing_forget

/-- A vertical gluing is unique up to equivalence: any two vertical gluings of the same two
bordisms are equivalent, whatever the maps of the segment which place the sides of the two
pieces in each of them. -/
theorem equiv_of_isVerticalGluing_of_isVerticalGluing {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T U : BordismB M N} {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {X X' : TwoBordism S U}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    {j₁' : W₁.carrier → X'.carrier} {j₂' : W₂.carrier → X'.carrier}
    (h : TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂)
    (h' : TwoBordism.IsVerticalGluing W₁ W₂ X' j₁' j₂') : X.Equiv X' :=
  h.equiv h'

/-- Vertical composition of classes is single-valued: two vertical composites of the same two
classes are equal. -/
theorem isVComp_unique {m : ℕ} {M N : ClosedOrientedManifold m} {S T U : BordismB M N}
    {f : TwoBordism.Class S T} {g : TwoBordism.Class T U} {c c' : TwoBordism.Class S U}
    (h : TwoBordism.Class.IsVComp f g c) (h' : TwoBordism.Class.IsVComp f g c') : c = c' := by
  obtain ⟨W₁, W₂, X, j₁, j₂, rfl, rfl, rfl, hX⟩ := h
  obtain ⟨V₁, V₂, X', k₁, k₂, hV₁, hV₂, rfl, hX'⟩ := h'
  obtain ⟨l₁, l₂, hl⟩ := exists_isVerticalGluing_of_equiv hX'
    (TwoBordism.Class.mk_eq_mk_iff.1 hV₁.symm) (TwoBordism.Class.mk_eq_mk_iff.1 hV₂.symm)
  exact TwoBordism.Class.mk_eq_mk_iff.2 (equiv_of_isVerticalGluing_of_isVerticalGluing hX hl)

/-- The only vertical composite of a class `a` with the class of the cylinder over its target
is `a`, and so is the only vertical composite of the class of the cylinder over its source with
`a`. -/
theorem isVComp_id_iff {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}
    (a c : TwoBordism.Class S T) :
    (TwoBordism.Class.IsVComp a (TwoBordism.Class.id T) c ↔ c = a) ∧
      (TwoBordism.Class.IsVComp (TwoBordism.Class.id S) a c ↔ c = a) :=
  ⟨⟨fun h => isVComp_unique h (isVComp_id a).1, fun h => h ▸ (isVComp_id a).1⟩,
    ⟨fun h => isVComp_unique h (isVComp_id a).2, fun h => h ▸ (isVComp_id a).2⟩⟩

/-! ### Gluings do not depend on the collars -/

/-- The map `c` is another collar of the end of which `c₀` is a collar: an injective local
diffeomorphism `[0, ∞) × N → W` with the same points as `c₀` at half-line coordinate `0`. -/
def IsCollarOfEnd {m : ℕ} {N : ClosedOrientedManifold m} {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
    (c₀ c : EuclideanHalfSpace 1 × N.carrier → W) : Prop :=
  IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c ∧ Injective c ∧
    ∀ y, c (Manifold.halfLineMk 0, y) = c₀ (Manifold.halfLineMk 0, y)

/-- Theorem 3.3 of the first source, for collars which are not specified.  Let `X` be glued from
two bordisms along their common end through their own collars, and `X'` through any other
collars `c₁`, `c₂` of that end.  Then `X` and `X'` are related by an orientation-preserving
diffeomorphism which matches the inclusions of the two pieces on the common end and outside
the collars. -/
theorem exists_diffeomorph_of_isSeamGluing_of_collars {m : ℕ} {M N P : ClosedOrientedManifold m}
    {W₁ : BordismB M N} {W₂ : BordismB N P} {X X' : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} {j₁' : W₁.carrier → X'.carrier} {j₂' : W₂.carrier → X'.carrier}
    {c₁ : EuclideanHalfSpace 1 × N.carrier → W₁.carrier}
    {c₂ : EuclideanHalfSpace 1 × N.carrier → W₂.carrier} (hc₁ : IsCollarOfEnd W₁.outCollar c₁)
    (hc₂ : IsCollarOfEnd W₂.inCollar c₂)
    (h : IsSeamGluing (𝓡∂ (m + 1)) (𝓡 m) W₁.outCollar W₂.inCollar W₁.orientation W₂.orientation
      X.orientation j₁ j₂)
    (h' : IsSeamGluing (𝓡∂ (m + 1)) (𝓡 m) c₁ c₂ W₁.orientation W₂.orientation X'.orientation
      j₁' j₂') :
    ∃ Φ : X.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X'.carrier,
      X.orientation.Preserves X'.orientation Φ ∧
      (∀ y, Φ (j₁ (W₁.outCollar (Manifold.halfLineMk 0, y))) =
        j₁' (c₁ (Manifold.halfLineMk 0, y))) ∧
      (∀ a, a ∉ range W₁.outCollar → Φ (j₁ a) = j₁' a) ∧
        ∀ b, b ∉ range W₂.inCollar → Φ (j₂ b) = j₂' b := by
  obtain ⟨hc₁, hc₁i, hc₁0⟩ := hc₁
  obtain ⟨hc₂, hc₂i, hc₂0⟩ := hc₂
  obtain ⟨Φ₁, ε₁, hε₁, hΦ₁, hΦ₁fix, hΦ₁or⟩ := Manifold.exists_diffeomorph_comp_collar_eq
    (c := c₁) (c' := W₁.outCollar) hc₁ hc₁i W₁.isLocalDiffeomorph_outCollar
    W₁.injective_outCollar hc₁0
  obtain ⟨Φ₂, ε₂, hε₂, hΦ₂, hΦ₂fix, hΦ₂or⟩ := Manifold.exists_diffeomorph_comp_collar_eq
    (c := c₂) (c' := W₂.inCollar) hc₂ hc₂i W₂.isLocalDiffeomorph_inCollar
    W₂.injective_inCollar hc₂0
  have hg : IsSeamGluing (𝓡∂ (m + 1)) (𝓡 m) c₁ c₂ W₁.orientation W₂.orientation X.orientation
      (j₁ ∘ Φ₁) (j₂ ∘ Φ₂) :=
    isSeamGluing_comp_of_collar_eq h Φ₁ Φ₂
      (hΦ₁or _ _ (Manifold.Orientation.neg_preserves_iff.2 W₁.reverses_outCollar))
      (hΦ₂or _ _ W₂.preserves_inCollar) (lt_min hε₁ hε₂)
      (fun p hp => hΦ₁ p (hp.trans_le (min_le_left _ _)))
      (fun p hp => hΦ₂ p (hp.trans_le (min_le_right _ _)))
  obtain ⟨Φ, hΦ, h₁, h₂⟩ := exists_diffeomorph_of_isSeamGluing hg h' hc₁i
  refine ⟨Φ, hΦ, fun y => ?_, fun a ha => ?_, fun b hb => ?_⟩
  · have h0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) < ε₁ := by
      rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
      exact hε₁
    rw [← h₁, Function.comp_apply, hΦ₁ (Manifold.halfLineMk 0, y) h0]
  · rw [← h₁, Function.comp_apply, hΦ₁fix a ha]
  · rw [← h₂, Function.comp_apply, hΦ₂fix b hb]

/-! ### Vertical composites exist -/

/-- Any two bordisms between bordisms which share a face, the target of the first and the source
of the second, have a vertical gluing. -/
theorem exists_isVerticalGluing {m : ℕ} {M N : ClosedOrientedManifold m} {S T U : BordismB M N}
    (W₁ : TwoBordism S T) (W₂ : TwoBordism T U) :
    ∃ (X : TwoBordism S U) (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier),
      TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂ :=
  TwoBordism.exists_isVerticalGluing W₁ W₂

/-- Vertical composition is an operation on classes: two classes which share a face have
exactly one vertical composite. -/
theorem existsUnique_isVComp {m : ℕ} {M N : ClosedOrientedManifold m} {S T U : BordismB M N}
    (a : TwoBordism.Class S T) (b : TwoBordism.Class T U) :
    ∃! c : TwoBordism.Class S U, TwoBordism.Class.IsVComp a b c := by
  obtain ⟨c, hc⟩ := TwoBordism.Class.exists_isVComp a b
  exact ⟨c, hc, fun c' hc' => isVComp_unique hc' hc⟩

/-! ### Vertical composition is associative -/

/-- Three stacked bordisms between bordisms have vertical gluings bracketed both ways with the
same total: there are a vertical gluing `X₁₂` of the first two, a vertical gluing `X₂₃` of the
last two, and one bordism `Z` which is a vertical gluing of `X₁₂` and the third and also a
vertical gluing of the first and `X₂₃`, the inclusions of the three pieces in `Z` being the
same for both. -/
theorem exists_isVerticalGluing_assoc {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T U V : BordismB M N} (W₁ : TwoBordism S T) (W₂ : TwoBordism T U) (W₃ : TwoBordism U V) :
    ∃ (X₁₂ : TwoBordism S U) (X₂₃ : TwoBordism T V) (Z : TwoBordism S V)
      (i₁ : W₁.carrier → X₁₂.carrier) (i₂ : W₂.carrier → X₁₂.carrier)
      (l₂ : W₂.carrier → X₂₃.carrier) (l₃ : W₃.carrier → X₂₃.carrier)
      (k₁₂ : X₁₂.carrier → Z.carrier) (k₃ : W₃.carrier → Z.carrier)
      (d : X₂₃.carrier → Z.carrier),
      TwoBordism.IsVerticalGluing W₁ W₂ X₁₂ i₁ i₂ ∧ TwoBordism.IsVerticalGluing W₂ W₃ X₂₃ l₂ l₃ ∧
        TwoBordism.IsVerticalGluing X₁₂ W₃ Z k₁₂ k₃ ∧
        TwoBordism.IsVerticalGluing W₁ X₂₃ Z (k₁₂ ∘ i₁) d ∧
        (∀ w, d (l₂ w) = k₁₂ (i₂ w)) ∧ ∀ w, d (l₃ w) = k₃ w :=
  TwoBordism.exists_isVerticalGluing_assoc W₁ W₂ W₃

/-- Vertical composition of classes is associative: if `fg` is the vertical composite of `f` and
`g`, and `gh` that of `g` and `h`, then the vertical composites of `fg` and `h` are the vertical
composites of `f` and `gh`. -/
theorem isVComp_assoc {m : ℕ} {M N : ClosedOrientedManifold m} {S T U V : BordismB M N}
    {f : TwoBordism.Class S T} {g : TwoBordism.Class T U} {h : TwoBordism.Class U V}
    {fg : TwoBordism.Class S U} {gh : TwoBordism.Class T V} {x : TwoBordism.Class S V}
    (hfg : TwoBordism.Class.IsVComp f g fg) (hgh : TwoBordism.Class.IsVComp g h gh) :
    TwoBordism.Class.IsVComp fg h x ↔ TwoBordism.Class.IsVComp f gh x := by
  obtain ⟨W₁, rfl⟩ := f.exists_rep
  obtain ⟨W₂, rfl⟩ := g.exists_rep
  obtain ⟨W₃, rfl⟩ := h.exists_rep
  obtain ⟨X₁₂, X₂₃, Z, i₁, i₂, l₂, l₃, k₁₂, k₃, d, h₁₂, h₂₃, hZ, hZ', -, -⟩ :=
    TwoBordism.exists_isVerticalGluing_assoc W₁ W₂ W₃
  have e₁ : TwoBordism.Class.mk X₁₂ = fg :=
    isVComp_unique ⟨W₁, W₂, X₁₂, i₁, i₂, rfl, rfl, rfl, h₁₂⟩ hfg
  have e₂ : TwoBordism.Class.mk X₂₃ = gh :=
    isVComp_unique ⟨W₂, W₃, X₂₃, l₂, l₃, rfl, rfl, rfl, h₂₃⟩ hgh
  have left : TwoBordism.Class.IsVComp fg (TwoBordism.Class.mk W₃) (TwoBordism.Class.mk Z) :=
    ⟨X₁₂, W₃, Z, k₁₂, k₃, e₁, rfl, rfl, hZ⟩
  have right : TwoBordism.Class.IsVComp (TwoBordism.Class.mk W₁) gh (TwoBordism.Class.mk Z) :=
    ⟨W₁, X₂₃, Z, _, d, rfl, e₂, rfl, hZ'⟩
  exact ⟨fun hx => isVComp_unique left hx ▸ right, fun hx => isVComp_unique right hx ▸ left⟩

/-- Proposition 3.12: for closed manifolds `M` and `N`, the bordisms from `M` to `N` are the
objects of a category whose morphisms are the classes of bordisms between them, whose identities
are the classes of the cylinders, and whose composition is the vertical composition. -/
theorem exists_category_isVComp {m : ℕ} (M N : ClosedOrientedManifold m) :
    ∃ (C : CategoryTheory.Category.{1} (BordismB M N))
      (e : ∀ S T : BordismB M N, C.Hom S T ≃ TwoBordism.Class S T),
      (∀ S : BordismB M N, e S S (C.id S) = TwoBordism.Class.id S) ∧
        ∀ (S T U : BordismB M N) (a : C.Hom S T) (b : C.Hom T U),
          TwoBordism.Class.IsVComp (e S T a) (e T U b) (e S U (C.comp a b)) := by
  have spec : ∀ {S T U : BordismB M N} (a : TwoBordism.Class S T) (b : TwoBordism.Class T U),
      TwoBordism.Class.IsVComp a b (TwoBordism.Class.exists_isVComp a b).choose := fun a b =>
    (TwoBordism.Class.exists_isVComp a b).choose_spec
  exact ⟨{ Hom := fun S T => TwoBordism.Class S T
           id := fun S => TwoBordism.Class.id S
           comp := fun a b => (TwoBordism.Class.exists_isVComp a b).choose
           id_comp := fun a => isVComp_unique (spec _ a) (isVComp_id a).2
           comp_id := fun a => isVComp_unique (spec a _) (isVComp_id a).1
           assoc := fun a b c =>
             isVComp_unique ((isVComp_assoc (spec a b) (spec b c)).1 (spec _ c)) (spec a _) },
    fun S T => _root_.Equiv.refl _, fun S => rfl, fun S T U a b => spec a b⟩

/-- Proposition 3.12 with the composition written out: the bordisms from `M` to `N` are the
objects of a category whose morphisms are the classes of bordisms between them, whose identities
are the classes of the cylinders, and in which the composite of two classes is the class of a
vertical gluing of a bordism of the first class and a bordism of the second. -/
theorem exists_category_isVerticalGluing {m : ℕ} (M N : ClosedOrientedManifold m) :
    ∃ (C : CategoryTheory.Category.{1} (BordismB M N))
      (e : ∀ S T : BordismB M N, C.Hom S T ≃ TwoBordism.Class S T),
      (∀ S : BordismB M N, e S S (C.id S) = TwoBordism.Class.id S) ∧
        ∀ (S T U : BordismB M N) (a : C.Hom S T) (b : C.Hom T U),
          ∃ (W₁ : TwoBordism S T) (W₂ : TwoBordism T U) (X : TwoBordism S U)
            (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier),
            TwoBordism.Class.mk W₁ = e S T a ∧ TwoBordism.Class.mk W₂ = e T U b ∧
              TwoBordism.Class.mk X = e S U (C.comp a b) ∧
              TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂ :=
  exists_category_isVComp M N

/-! ### Horizontal composites exist -/

/-- Any two bordisms between bordisms which share a side have a horizontal gluing, over any
gluing `A` of their sources and any gluing `B` of their targets. -/
theorem exists_isHorizontalGluing {m : ℕ} {M N P : ClosedOrientedManifold m}
    {S T : BordismB M N} {S' T' : BordismB N P} {A B : BordismB M P}
    {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
    {b₂ : T'.carrier → B.carrier} (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂)
    (W : TwoBordism S T) (W' : TwoBordism S' T') :
    ∃ (X : TwoBordism A B) (j : W.carrier → X.carrier) (j' : W'.carrier → X.carrier),
      TwoBordism.IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j' :=
  TwoBordism.exists_isHorizontalGluing hA hB W W'

/-- Horizontal composition is an operation on classes: over a gluing `A` of the sources and a
gluing `B` of the targets, two classes which share a side have exactly one horizontal
composite. -/
theorem existsUnique_isHComp {m : ℕ} {M N P : ClosedOrientedManifold m} {S T : BordismB M N}
    {S' T' : BordismB N P} {A B : BordismB M P} {a₁ : S.carrier → A.carrier}
    {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier}
    (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂) (a : TwoBordism.Class S T)
    (b : TwoBordism.Class S' T') :
    ∃! c : TwoBordism.Class A B, TwoBordism.Class.IsHComp a₁ a₂ b₁ b₂ a b c := by
  obtain ⟨c, hc⟩ := TwoBordism.Class.exists_isHComp hA hB a b
  exact ⟨c, hc, fun c' hc' => isHComp_unique hc' hc⟩

/-! ### The interchange law -/

/-- The two glued rows of a square of bordisms between bordisms can be glued by columns: if `X₁`
is a horizontal gluing of `W₁` and `W₁'`, and `X₂` a horizontal gluing of `W₂` and `W₂'`, then
there are vertical gluings `Y` of `W₁`, `W₂` and `Y'` of `W₁'`, `W₂'`, and one bordism `Z`
which is a vertical gluing of `X₁` and `X₂` and also a horizontal gluing of `Y` and `Y'`. -/
theorem exists_interchange_of_isHorizontalGluing {m : ℕ} {M N P : ClosedOrientedManifold m}
    {S T U : BordismB M N} {S' T' U' : BordismB N P} {A B C : BordismB M P}
    {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
    {b₂ : T'.carrier → B.carrier} {c₁ : U.carrier → C.carrier} {c₂ : U'.carrier → C.carrier}
    {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {W₁' : TwoBordism S' T'}
    {W₂' : TwoBordism T' U'} {X₁ : TwoBordism A B} {X₂ : TwoBordism B C}
    {h₁ : W₁.carrier → X₁.carrier} {h₁' : W₁'.carrier → X₁.carrier}
    {h₂ : W₂.carrier → X₂.carrier} {h₂' : W₂'.carrier → X₂.carrier}
    (hX₁ : TwoBordism.IsHorizontalGluing W₁ W₁' X₁ a₁ a₂ b₁ b₂ h₁ h₁')
    (hX₂ : TwoBordism.IsHorizontalGluing W₂ W₂' X₂ b₁ b₂ c₁ c₂ h₂ h₂') :
    ∃ (Y : TwoBordism S U) (Y' : TwoBordism S' U') (Z : TwoBordism A C)
      (v₁ : W₁.carrier → Y.carrier) (v₂ : W₂.carrier → Y.carrier)
      (v₁' : W₁'.carrier → Y'.carrier) (v₂' : W₂'.carrier → Y'.carrier)
      (z₁ : X₁.carrier → Z.carrier) (z₂ : X₂.carrier → Z.carrier)
      (e : Y.carrier → Z.carrier) (e' : Y'.carrier → Z.carrier),
      TwoBordism.IsVerticalGluing W₁ W₂ Y v₁ v₂ ∧
        TwoBordism.IsVerticalGluing W₁' W₂' Y' v₁' v₂' ∧
        TwoBordism.IsVerticalGluing X₁ X₂ Z z₁ z₂ ∧
        TwoBordism.IsHorizontalGluing Y Y' Z a₁ a₂ c₁ c₂ e e' :=
  hX₁.exists_interchange hX₂

/-- The interchange law: if `x₁` is the horizontal composite of `f` and `f'`, `x₂` that of `g`
and `g'`, `y` the vertical composite of `f` and `g`, and `y'` that of `f'` and `g'`, then the
vertical composites of `x₁` and `x₂` are the horizontal composites of `y` and `y'`. -/
theorem isHComp_interchange {m : ℕ} {M N P : ClosedOrientedManifold m} {S T U : BordismB M N}
    {S' T' U' : BordismB N P} {A B C : BordismB M P} {a₁ : S.carrier → A.carrier}
    {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier}
    {c₁ : U.carrier → C.carrier} {c₂ : U'.carrier → C.carrier} {f : TwoBordism.Class S T}
    {g : TwoBordism.Class T U} {f' : TwoBordism.Class S' T'} {g' : TwoBordism.Class T' U'}
    {x₁ : TwoBordism.Class A B} {x₂ : TwoBordism.Class B C} {y : TwoBordism.Class S U}
    {y' : TwoBordism.Class S' U'} {z : TwoBordism.Class A C}
    (hx₁ : TwoBordism.Class.IsHComp a₁ a₂ b₁ b₂ f f' x₁)
    (hx₂ : TwoBordism.Class.IsHComp b₁ b₂ c₁ c₂ g g' x₂)
    (hy : TwoBordism.Class.IsVComp f g y) (hy' : TwoBordism.Class.IsVComp f' g' y') :
    TwoBordism.Class.IsVComp x₁ x₂ z ↔ TwoBordism.Class.IsHComp a₁ a₂ c₁ c₂ y y' z := by
  obtain ⟨W₁, W₁', X₁, h₁, h₁', rfl, rfl, rfl, hX₁⟩ := hx₁
  obtain ⟨W₂, W₂', X₂, h₂, h₂', rfl, rfl, rfl, hX₂⟩ := hx₂
  obtain ⟨Y, Y', Z, v₁, v₂, v₁', v₂', z₁, z₂, e, e', hY, hY', hZ, hH⟩ :=
    hX₁.exists_interchange hX₂
  have e₁ : TwoBordism.Class.mk Y = y :=
    isVComp_unique ⟨W₁, W₂, Y, v₁, v₂, rfl, rfl, rfl, hY⟩ hy
  have e₂ : TwoBordism.Class.mk Y' = y' :=
    isVComp_unique ⟨W₁', W₂', Y', v₁', v₂', rfl, rfl, rfl, hY'⟩ hy'
  have left : TwoBordism.Class.IsVComp (TwoBordism.Class.mk X₁) (TwoBordism.Class.mk X₂)
      (TwoBordism.Class.mk Z) := ⟨X₁, X₂, Z, z₁, z₂, rfl, rfl, rfl, hZ⟩
  have right : TwoBordism.Class.IsHComp a₁ a₂ c₁ c₂ y y' (TwoBordism.Class.mk Z) :=
    ⟨Y, Y', Z, e, e', e₁, e₂, rfl, hH⟩
  exact ⟨fun hz => isVComp_unique left hz ▸ right, fun hz => isHComp_unique right hz ▸ left⟩

/-! ### Horizontal composition is associative -/

/-- Horizontal gluing is associative: if `X₁₂` is a horizontal gluing of `W₁` and `W₂`, `X₂₃` a
horizontal gluing of `W₂` and `W₃`, and `Z` a horizontal gluing of `X₁₂` and `W₃`, then `Z` is
also a horizontal gluing of `W₁` and `X₂₃`, over the gluings of three bordisms bracketed to the
right; the second piece is included by a map which is the old inclusion on `W₂` and on `W₃`. -/
theorem exists_isHorizontalGluing_assoc {m : ℕ} {M N P Q : ClosedOrientedManifold m}
    {S₁ T₁ : BordismB M N} {S₂ T₂ : BordismB N P} {S₃ T₃ : BordismB P Q}
    {A₁₂ B₁₂ : BordismB M P} {A₂₃ B₂₃ : BordismB N Q} {A B : BordismB M Q}
    {a₁ : S₁.carrier → A₁₂.carrier} {a₂ : S₂.carrier → A₁₂.carrier}
    {b₁ : T₁.carrier → B₁₂.carrier} {b₂ : T₂.carrier → B₁₂.carrier}
    {a₂' : S₂.carrier → A₂₃.carrier} {a₃' : S₃.carrier → A₂₃.carrier}
    {b₂' : T₂.carrier → B₂₃.carrier} {b₃' : T₃.carrier → B₂₃.carrier}
    {α : A₁₂.carrier → A.carrier} {α₃ : S₃.carrier → A.carrier}
    {β : B₁₂.carrier → B.carrier} {β₃ : T₃.carrier → B.carrier}
    {W₁ : TwoBordism S₁ T₁} {W₂ : TwoBordism S₂ T₂} {W₃ : TwoBordism S₃ T₃}
    {X₁₂ : TwoBordism A₁₂ B₁₂} {X₂₃ : TwoBordism A₂₃ B₂₃} {Z : TwoBordism A B}
    {i₁ : W₁.carrier → X₁₂.carrier} {i₂ : W₂.carrier → X₁₂.carrier}
    {l₂ : W₂.carrier → X₂₃.carrier} {l₃ : W₃.carrier → X₂₃.carrier}
    {k : X₁₂.carrier → Z.carrier} {k₃ : W₃.carrier → Z.carrier}
    (hA : IsGluing S₂ S₃ A₂₃ a₂' a₃') (hB : IsGluing T₂ T₃ B₂₃ b₂' b₃')
    (h₁₂ : TwoBordism.IsHorizontalGluing W₁ W₂ X₁₂ a₁ a₂ b₁ b₂ i₁ i₂)
    (h₂₃ : TwoBordism.IsHorizontalGluing W₂ W₃ X₂₃ a₂' a₃' b₂' b₃' l₂ l₃)
    (h : TwoBordism.IsHorizontalGluing X₁₂ W₃ Z α α₃ β β₃ k k₃) :
    ∃ d : X₂₃.carrier → Z.carrier, d ∘ l₂ = k ∘ i₂ ∧ d ∘ l₃ = k₃ ∧
      TwoBordism.IsHorizontalGluing W₁ X₂₃ Z (α ∘ a₁) (hA.desc (α ∘ a₂) α₃) (β ∘ b₁)
        (hB.desc (β ∘ b₂) β₃) (k ∘ i₁) d := by
  obtain ⟨d, hd₂, hd₃, hd⟩ := h₁₂.exists_assoc h₂₃ h
  exact ⟨d, funext hd₂, funext hd₃, hd⟩

/-- Horizontal composition of classes is associative, for the presentations of the composite
bordisms as gluings of three bordisms: if `fg` is the horizontal composite of `f` and `g`, and
`gk` that of `g` and `k`, then every horizontal composite of `fg` and `k` is a horizontal
composite of `f` and `gk`, over the gluings of three bordisms bracketed to the right, in which
the second piece is included by the map which is the old inclusion on the middle bordism and on
the last one. -/
theorem isHComp_assoc {m : ℕ} {M N P Q : ClosedOrientedManifold m} {S₁ T₁ : BordismB M N}
    {S₂ T₂ : BordismB N P} {S₃ T₃ : BordismB P Q} {A₁₂ B₁₂ : BordismB M P}
    {A₂₃ B₂₃ : BordismB N Q} {A B : BordismB M Q} {a₁ : S₁.carrier → A₁₂.carrier}
    {a₂ : S₂.carrier → A₁₂.carrier} {b₁ : T₁.carrier → B₁₂.carrier}
    {b₂ : T₂.carrier → B₁₂.carrier} {a₂' : S₂.carrier → A₂₃.carrier}
    {a₃' : S₃.carrier → A₂₃.carrier} {b₂' : T₂.carrier → B₂₃.carrier}
    {b₃' : T₃.carrier → B₂₃.carrier} {α₁₂ : A₁₂.carrier → A.carrier}
    {α₃ : S₃.carrier → A.carrier} {β₁₂ : B₁₂.carrier → B.carrier} {β₃ : T₃.carrier → B.carrier}
    {f : TwoBordism.Class S₁ T₁} {g : TwoBordism.Class S₂ T₂} {k : TwoBordism.Class S₃ T₃}
    {fg : TwoBordism.Class A₁₂ B₁₂} {gk : TwoBordism.Class A₂₃ B₂₃} {z : TwoBordism.Class A B}
    (hA : IsGluing S₂ S₃ A₂₃ a₂' a₃') (hB : IsGluing T₂ T₃ B₂₃ b₂' b₃')
    (hfg : TwoBordism.Class.IsHComp a₁ a₂ b₁ b₂ f g fg)
    (hgk : TwoBordism.Class.IsHComp a₂' a₃' b₂' b₃' g k gk)
    (hz : TwoBordism.Class.IsHComp α₁₂ α₃ β₁₂ β₃ fg k z) :
    TwoBordism.Class.IsHComp (α₁₂ ∘ a₁) (hA.desc (α₁₂ ∘ a₂) α₃) (β₁₂ ∘ b₁)
      (hB.desc (β₁₂ ∘ b₂) β₃) f gk z := by
  obtain ⟨W₁, W₂, X₁₂, i₁, i₂, rfl, rfl, rfl, h₁₂⟩ := hfg
  obtain ⟨V₂, W₃, X₂₃, l₂, l₃, hV₂, rfl, rfl, h₂₃⟩ := hgk
  obtain ⟨V₁₂, V₃, Z, k₁₂, k₃, hV₁₂, hV₃, rfl, hZ⟩ := hz
  obtain ⟨l₂', l₃', h₂₃'⟩ := exists_isHorizontalGluing_of_equiv h₂₃
    (TwoBordism.Class.mk_eq_mk_iff.1 hV₂.symm) (TwoBordism.Equiv.refl W₃)
  obtain ⟨k₁₂', k₃', hZ'⟩ := exists_isHorizontalGluing_of_equiv hZ
    (TwoBordism.Class.mk_eq_mk_iff.1 hV₁₂.symm) (TwoBordism.Class.mk_eq_mk_iff.1 hV₃.symm)
  obtain ⟨d, -, -, hd⟩ := h₁₂.exists_assoc h₂₃' hZ'
  exact ⟨W₁, X₂₃, Z, _, d, rfl, rfl, rfl, hd⟩

/-! ### The unit laws of horizontal composition -/

/-- The cylinder over a cylinder is a unit for horizontal gluing, on the right: every oriented
bordism `W` from `S` to `T`, both from `M` to `N`, is a horizontal gluing of `W` and the
cylinder over the cylinder over `N`, over presentations of `S` and of `T` as gluings of
themselves and the cylinder over `N`. -/
theorem exists_isHorizontalGluing_cylinder_right {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T : BordismB M N} (W : TwoBordism S T) :
    ∃ (a₁ : S.carrier → S.carrier) (a₂ : (cylinder N).carrier → S.carrier)
      (b₁ : T.carrier → T.carrier) (b₂ : (cylinder N).carrier → T.carrier)
      (j : W.carrier → W.carrier) (j' : (TwoBordism.cylinder (cylinder N)).carrier → W.carrier),
      TwoBordism.IsHorizontalGluing W (TwoBordism.cylinder (cylinder N)) W a₁ a₂ b₁ b₂ j j' := by
  obtain ⟨δ, hδ, h⟩ := W.exists_isHorizontalGluing_cylinder_right
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := Manifold.exists_diffeomorph_shift_eq_id (a := 1) one_pos
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  exact ⟨_, _, _, _, _, _, h δ hδ le_rfl Φ hmono hΦ0 (1 + 2) hΦR β hβ⟩

/-- The cylinder over a cylinder is a unit for horizontal gluing, on the left: every oriented
bordism `W` from `S` to `T`, both from `M` to `N`, is a horizontal gluing of the cylinder over
the cylinder over `M` and `W`, over presentations of `S` and of `T` as gluings of the cylinder
over `M` and themselves. -/
theorem exists_isHorizontalGluing_cylinder_left {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T : BordismB M N} (W : TwoBordism S T) :
    ∃ (a₁ : (cylinder M).carrier → S.carrier) (a₂ : S.carrier → S.carrier)
      (b₁ : (cylinder M).carrier → T.carrier) (b₂ : T.carrier → T.carrier)
      (j : (TwoBordism.cylinder (cylinder M)).carrier → W.carrier) (j' : W.carrier → W.carrier),
      TwoBordism.IsHorizontalGluing (TwoBordism.cylinder (cylinder M)) W W a₁ a₂ b₁ b₂ j j' := by
  obtain ⟨δ, hδ, h⟩ := W.exists_isHorizontalGluing_cylinder_left
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := Manifold.exists_diffeomorph_shift_eq_id (a := 1) one_pos
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  exact ⟨_, _, _, _, _, _, h δ hδ le_rfl Φ hmono hΦ0 (1 + 2) hΦR β hβ⟩

/-- The class of the cylinder over a cylinder is a unit for the horizontal composition of
classes, on both sides: every class `a` of bordisms from `S` to `T`, both from `M` to `N`, is a
horizontal composite of `a` and the identity of the cylinder over `N`, and of the identity of
the cylinder over `M` and `a`, over presentations of `S` and of `T` as gluings of themselves
and a cylinder. -/
theorem exists_isHComp_id {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}
    (a : TwoBordism.Class S T) :
    (∃ (a₁ : S.carrier → S.carrier) (a₂ : (cylinder N).carrier → S.carrier)
        (b₁ : T.carrier → T.carrier) (b₂ : (cylinder N).carrier → T.carrier),
        TwoBordism.Class.IsHComp a₁ a₂ b₁ b₂ a (TwoBordism.Class.id (cylinder N)) a) ∧
      ∃ (a₁ : (cylinder M).carrier → S.carrier) (a₂ : S.carrier → S.carrier)
        (b₁ : (cylinder M).carrier → T.carrier) (b₂ : T.carrier → T.carrier),
        TwoBordism.Class.IsHComp a₁ a₂ b₁ b₂ (TwoBordism.Class.id (cylinder M)) a a := by
  obtain ⟨W, rfl⟩ := a.exists_rep
  obtain ⟨a₁, a₂, b₁, b₂, j, j', h⟩ := exists_isHorizontalGluing_cylinder_right W
  obtain ⟨c₁, c₂, d₁, d₂, i, i', h'⟩ := exists_isHorizontalGluing_cylinder_left W
  exact ⟨⟨a₁, a₂, b₁, b₂, W, TwoBordism.cylinder (cylinder N), W, j, j', rfl, rfl, rfl, h⟩,
    ⟨c₁, c₂, d₁, d₂, TwoBordism.cylinder (cylinder M), W, W, i, i', rfl, rfl, rfl, h'⟩⟩

end BordismB.TwoGluingSanity
