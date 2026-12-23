import Canon.Geometry.Manifold.Bordism.FullyExtended
import Canon.Geometry.Manifold.Bordism.FramedOne
import Canon.Geometry.Manifold.Bordism.PlanarDiagram.Framed
import Canon.AlgebraicTopology.TQFT.Extended.Duals

/-!
# Points, arcs and curves of the 2-framed bordism 2-category

The objects and 1-morphisms of `Bord^fr_2` with orthonormal framings of the inflated tangent
space (Freed–Teleman §2.1), drawn as finite sets of framed points and as finite families of
parametrised intervals and circles, together with their composition by gluing, the duality data
`e`, `c` of the two standard points, and the adjoints of a 1-morphism by the prescription of
§A.2.5 of the same source.

## Main definitions

* `Bordism.OrthoFramedPoints`, with `negPoint` and `framedZeroSphere`.
* `Bordism.OrthoFramedArcs` and `Bordism.OrthoFramedCurves`, with gluing.
* `Bordism.OrthoFramedArcs.evaluation`, `coevaluation`.
* `Bordism.OrthoFramedArcs.rightAdjoint`, `leftAdjoint`, and their values `evaluationRightAdjoint`
  and `evaluationLeftAdjoint` at `e`.
* `Bordism.ConstancyData`: the constancy data of a 2-morphism.
-/

open Matrix unitInterval Real

noncomputable section

namespace Bordism

/-- The reflection `diag (1, -1)` that negates the last coordinate of `ℝ²`. -/
def reflectLast : orthogonalGroup (Fin 2) ℝ :=
  ⟨diagonal ![1, -1], (mem_orthogonalGroup_iff _ _).2 (by
    rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; fin_cases i <;> norm_num)⟩

/-- The matrix of the counterclockwise rotation of `ℝ²` through the angle `θ`. -/
def rotationMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![cos θ, -sin θ; sin θ, cos θ]

/-- The path of rotations that makes `n` counterclockwise full turns. -/
def rotationPath (n : ℤ) : C(I, orthogonalGroup (Fin 2) ℝ) where
  toFun s := ⟨rotationMatrix (2 * π * n * s), (mem_orthogonalGroup_iff _ _).2 (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [rotationMatrix, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, of_apply,
        cons_val', cons_val_fin_one, cons_val_zero, cons_val_one, transpose_apply,
        Fin.sum_univ_two, mul_neg, neg_mul, neg_neg, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true, one_apply_eq, one_apply_ne] <;>
      first | ring1 | (ring_nf; simp only [sin_sq_add_cos_sq, cos_sq_add_sin_sq]))⟩
  continuous_toFun := Continuous.subtype_mk (continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp only [rotationMatrix, Fin.zero_eta, Fin.isValue, Fin.mk_one, of_apply, cons_val',
        cons_val_zero, cons_val_one, cons_val_fin_one] <;> fun_prop) _

/-- An object of `Bord^fr_2`: a finite set of points, each with an orthonormal frame of the
inflated tangent space `ℝ²`, the trivial summands in order of increasing codimension.

See more: freed-teleman-gapped-boundary-3d p.22
Convention: row `j` of a frame holds the coordinates of the vector `f_j`; framings are orthonormal, as in the pictures of the source; the index type `m` of the summands is arbitrary, `Fin 2` giving the 2-framed points. -/
structure OrthoFramedPoints (m : Type) [Fintype m] [DecidableEq m] where
  /-- The set of points. -/
  carrier : Type
  [fintype : Fintype carrier]
  /-- The frame at each point. -/
  frame : carrier → orthogonalGroup m ℝ

attribute [instance] OrthoFramedPoints.fintype

namespace OrthoFramedPoints

variable {m : Type} [Fintype m] [DecidableEq m]

/-- An isomorphism of framed finite sets of points: a bijection that keeps the frames.

See more: standard textbooks -/
structure Iso (P Q : OrthoFramedPoints m) where
  /-- The bijection of the points. -/
  equiv : P.carrier ≃ Q.carrier
  frame_equiv : ∀ p, Q.frame (equiv p) = P.frame p

/-- The disjoint union of two framed sets of points. -/
def sum (P Q : OrthoFramedPoints m) : OrthoFramedPoints m :=
  ⟨P.carrier ⊕ Q.carrier, Sum.elim P.frame Q.frame⟩

/-- The dual of a 2-framed set of points: the frames pulled back along the reflection of the last
summand. -/
def dual (P : OrthoFramedPoints (Fin 2)) : OrthoFramedPoints (Fin 2) :=
  ⟨P.carrier, fun p => P.frame p * reflectLast⟩

/-- The `+` point: one point with the standard frame. -/
def posPoint : OrthoFramedPoints (Fin 2) := ⟨Unit, fun _ => 1⟩

/-- The `-` point of `Bord^fr_2`: the dual of the `+` point, one point framed by the standard frame
with the last summand reversed.

See more: freed-teleman-gapped-boundary-3d p.22 -/
def negPoint : OrthoFramedPoints (Fin 2) := posPoint.dual

/-- The 2-framed 0-sphere `S⁰ = (+) ⊔ (-)`.

See more: freed-teleman-gapped-boundary-3d p.23
See more: freed-teleman-gapped-boundary-3d p.22
See more: freed-teleman-gapped-boundary-3d p.12 -/
def framedZeroSphere : OrthoFramedPoints (Fin 2) := posPoint.sum negPoint

end OrthoFramedPoints

open OrthoFramedPoints

/-- The two kinds of end points of a 1-morphism of the 2-framed bordism 2-category: an end is
incoming or outgoing boundary.

See more: freed-teleman-gapped-boundary-3d p.12 ; freed-teleman-gapped-boundary-3d p.13 -/
inductive ArcEnd
  | incoming
  | outgoing
  deriving DecidableEq

/-- Reversing the arrow of time exchanges incoming and outgoing ends. -/
def ArcEnd.swap : ArcEnd → ArcEnd
  | .incoming => .outgoing
  | .outgoing => .incoming

/-- A 1-morphism of the framed bordism category that has no closed component: finitely many
intervals, parametrised by `[0, 1]`, with an orthonormal framing of the inflated tangent space along
each, and for each of its two ends (`false` is the end at `0`) whether it is incoming or outgoing.

See more: freed-teleman-gapped-boundary-3d p.12, freed-teleman-gapped-boundary-3d p.13
Convention: frame row `j` = `f_j` in the inflated tangent, trivial summands first, forward tangent last; `m = Fin 2` is 2-framed; orthonormal paths, only continuous, untied to arrows of time (incoming ends); circles: `OrthoFramedCurves`; p.13's coloured ends, `IsColoredFramed`: with the boundary pictures. -/
structure OrthoFramedArcs (m : Type) [Fintype m] [DecidableEq m] where
  /-- The set of intervals. -/
  ι : Type
  [fintype : Fintype ι]
  /-- The framing along each interval. -/
  frame : ι → C(I, orthogonalGroup m ℝ)
  /-- The kind of each end of each interval. -/
  kind : ι → Bool → ArcEnd

attribute [instance] OrthoFramedArcs.fintype

namespace OrthoFramedArcs

variable {m : Type} [Fintype m] [DecidableEq m]

/-- The frame of an end as a point: the coordinates are taken with the last summand along the
arrow of time, inward at an incoming and outward at an outgoing end. -/
def endFrame (A : OrthoFramedArcs (Fin 2)) (i : A.ι) (b : Bool) : orthogonalGroup (Fin 2) ℝ :=
  if (A.kind i b = .incoming ↔ b = false) then A.frame i (if b then 1 else 0)
  else A.frame i (if b then 1 else 0) * reflectLast

/-- The source: the incoming ends. -/
def sourcePoints (A : OrthoFramedArcs (Fin 2)) : OrthoFramedPoints (Fin 2) :=
  ⟨{x : A.ι × Bool // A.kind x.1 x.2 = .incoming}, fun x => A.endFrame x.1.1 x.1.2⟩

/-- The target: the outgoing ends. -/
def targetPoints (A : OrthoFramedArcs (Fin 2)) : OrthoFramedPoints (Fin 2) :=
  ⟨{x : A.ι × Bool // A.kind x.1 x.2 = .outgoing}, fun x => A.endFrame x.1.1 x.1.2⟩

/-- An isomorphism of 2-framed families of intervals: a bijection of the intervals, each mapped
with or against its parameter, that keeps the kinds of the ends and carries the framing to one
homotopic to the other framing relative to the ends.

See more: standard textbooks
Convention: reversing the parameter negates the unit tangent, the last basis vector, so multiplies frames by `reflectLast = diag (1, -1)` on the right. -/
structure Iso (A B : OrthoFramedArcs (Fin 2)) where
  /-- The bijection of the intervals. -/
  equiv : A.ι ≃ B.ι
  /-- Whether the parameter of an interval is reversed. -/
  reverse : A.ι → Bool
  kind_equiv : ∀ i b, B.kind (equiv i) (reverse i ^^ b) = A.kind i b
  frame_homotopic : ∀ i, ContinuousMap.HomotopicRel
    (if reverse i then (A.frame i).comp ⟨σ, continuous_symm⟩ * ContinuousMap.const I reflectLast
      else A.frame i) (B.frame (equiv i)) {0, 1}

/-- The evaluation `e : (+) ⊔ (-) → ∅`: one interval with constant standard framing, both ends
incoming, `+` at `0`.

See more: freed-teleman-gapped-boundary-3d p.22 -/
def evaluation : OrthoFramedArcs (Fin 2) := ⟨Unit, fun _ => rotationPath 0, fun _ _ => .incoming⟩

/-- The coevaluation `c : ∅ → (-) ⊔ (+)`: one interval with constant standard framing, both ends
outgoing, `-` at `0`.

See more: freed-teleman-gapped-boundary-3d p.22 -/
def coevaluation : OrthoFramedArcs (Fin 2) := ⟨Unit, fun _ => rotationPath 0, fun _ _ => .outgoing⟩

/-- The number of full turns of the framing along the interval `i` in the right adjoint of `A`:
a counterclockwise half turn enters from each end that is incoming in `A`, a clockwise one from
each end that is outgoing, seen in the direction of increasing parameter. -/
def adjointTurns (A : OrthoFramedArcs (Fin 2)) (i : A.ι) : ℤ :=
  (if A.kind i false = .incoming then 1 else 0) + (if A.kind i true = .incoming then 1 else 0) - 1

/-- The transport of `A` to its adjoint: the intervals are kept, the arrows of time at the ends
are reversed, and the framing is reflected in the tangent line after turning
`k * A.adjointTurns i` times along the interval `i`. -/
def adjointArcs (A : OrthoFramedArcs (Fin 2)) (k : ℤ) : OrthoFramedArcs (Fin 2) :=
  ⟨A.ι, fun i => A.frame i * rotationPath (k * A.adjointTurns i) * ContinuousMap.const I reflectLast,
    fun i b => (A.kind i b).swap⟩

/-- The right adjoint `A^R` of a 1-morphism without circles, by the prescription of Freed–Teleman
§A.2.5: the same intervals with the arrows of time at the ends reversed; at an end the framing is
transported by the reflection of the tangent line, and moving inwards from each end it turns
clockwise through a half turn, in the plane oriented by the trivial summand and the new arrow of
time, to the reflection of the trivial summand.

See more: freed-teleman-gapped-boundary-3d p.35, freed-teleman-gapped-boundary-3d p.34
Convention: the framing is given up to homotopy relative to the ends, by the representative that turns at constant speed; the unit and counit are 2-morphisms and are not part of this 1-morphism. -/
def rightAdjoint (A : OrthoFramedArcs (Fin 2)) : OrthoFramedArcs (Fin 2) := A.adjointArcs 1

/-- The left adjoint `A^L` of a 1-morphism without circles, by the prescription of Freed–Teleman
§A.2.5: as `A.rightAdjoint`, but turning counterclockwise.

See more: freed-teleman-gapped-boundary-3d p.35, freed-teleman-gapped-boundary-3d p.34
Convention: the framing is given up to homotopy relative to the ends, by the representative that turns at constant speed; the unit and counit are 2-morphisms and are not part of this 1-morphism. -/
def leftAdjoint (A : OrthoFramedArcs (Fin 2)) : OrthoFramedArcs (Fin 2) := A.adjointArcs (-1)

/-- The right adjoint `e^R : ∅ → (+) ⊔ (-)` of the evaluation, produced from `e` by the general
construction `rightAdjoint`: the interval of `e` with both ends outgoing, `+` at `0` and `-` at `1`
as in the source of `e`, its framing reflected and turned once.

See more: freed-teleman-gapped-boundary-3d p.22
See more: freed-teleman-gapped-boundary-3d p.23
See more: freed-teleman-gapped-boundary-3d p.36
Convention: the bordism alone; its unit and counit are 2-morphisms. -/
def evaluationRightAdjoint : OrthoFramedArcs (Fin 2) := evaluation.rightAdjoint

/-- The left adjoint `e^L : ∅ → (+) ⊔ (-)` of the evaluation, produced from `e` by the general
construction `leftAdjoint`: the interval of `e^R` with the framing turned once in the other sense.

See more: freed-teleman-gapped-boundary-3d p.22
See more: freed-teleman-gapped-boundary-3d p.23
See more: freed-teleman-gapped-boundary-3d p.36
Convention: the bordism alone; its unit and counit are 2-morphisms. -/
def evaluationLeftAdjoint : OrthoFramedArcs (Fin 2) := evaluation.leftAdjoint

/-- The disjoint union of two families of intervals. -/
def sum (A B : OrthoFramedArcs m) : OrthoFramedArcs m :=
  ⟨A.ι ⊕ B.ι, Sum.elim A.frame B.frame, Sum.elim A.kind B.kind⟩

/-- Reversing the double-headed arrow: the framings are reflected in the last summand. -/
def reverseDoubleArrow (A : OrthoFramedArcs (Fin 2)) : OrthoFramedArcs (Fin 2) :=
  ⟨A.ι, fun i => ⟨fun s => A.frame i s * reflectLast, Continuous.subtype_mk
    (f := fun s => (A.frame i s : Matrix (Fin 2) (Fin 2) ℝ) * reflectLast)
    ((continuous_subtype_val.comp (A.frame i).continuous).mul continuous_const)
    fun s => (A.frame i s * reflectLast).2⟩, A.kind⟩

end OrthoFramedArcs

/-- Constancy data: a free involution of the corners, and for each of its orbits a segment in the
edges joining the two corners along which the arrows of time are constant, distinct segments
being disjoint; the segments together are the embedding of `[0, 1] × P`, `P` the orbit space.

See more: freed-teleman-gapped-boundary-3d p.11
Convention: stated for any space with chosen corner and edge sets and any labelling by arrows; for a compact surface with corners an injective continuous map of `[0, 1] × P` is an embedding. -/
structure ConstancyData {Y : Type*} [TopologicalSpace Y] (corners edges : Set Y) {A : Type*}
    (arrows : Y → A) where
  /-- The free involution of the corners. -/
  swap : corners → corners
  swap_swap : ∀ c, swap (swap c) = c
  swap_ne : ∀ c, swap c ≠ c
  /-- The segment from a corner to its partner. -/
  path : corners → C(I, Y)
  path_zero : ∀ c, path c 0 = c
  path_swap : ∀ c t, path (swap c) t = path c (σ t)
  path_mem : ∀ c t, path c t ∈ edges ∪ corners
  path_injective : ∀ c c' t t', path c t = path c' t' →
    (c' = c ∧ t' = t) ∨ (c' = swap c ∧ t' = σ t)
  arrows_path : ∀ c t, arrows (path c t) = arrows c

/-- A 2-frame inflated to a 3-frame by prepending the new trivial summand. -/
def inflateFrame (F : orthogonalGroup (Fin 2) ℝ) : orthogonalGroup (Fin 1 ⊕ Fin 2) ℝ :=
  ⟨fromBlocks 1 0 0 F, (mem_orthogonalGroup_iff _ _).2 (by
    rw [fromBlocks_transpose, fromBlocks_multiply, (mem_orthogonalGroup_iff _ _).1 F.2]
    simp only [transpose_one, mul_one, transpose_zero, Matrix.mul_zero, add_zero,
      Matrix.zero_mul, Matrix.mul_one, zero_add, fromBlocks_one])⟩

/-- The inflation of framed points to one dimension more. -/
def OrthoFramedPoints.inflate {m : Type} [Fintype m] [DecidableEq m] (P : OrthoFramedPoints m) :
    OrthoFramedPoints (Fin 1 ⊕ m) :=
  ⟨P.carrier, fun p => ⟨fromBlocks 1 0 0 (P.frame p), (mem_orthogonalGroup_iff _ _).2 (by
    rw [fromBlocks_transpose, fromBlocks_multiply, (mem_orthogonalGroup_iff _ _).1 (P.frame p).2]
    simp only [transpose_one, mul_one, transpose_zero, Matrix.mul_zero, add_zero,
      Matrix.zero_mul, Matrix.mul_one, zero_add, fromBlocks_one])⟩⟩

/-- The inflation of 2-framed intervals to 3-framed ones. -/
def OrthoFramedArcs.inflate (A : OrthoFramedArcs (Fin 2)) : OrthoFramedArcs (Fin 1 ⊕ Fin 2) :=
  ⟨A.ι, fun i => ⟨fun s => inflateFrame (A.frame i s), Continuous.subtype_mk
    (f := fun s => (inflateFrame (A.frame i s) : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ))
    (continuous_const.matrix_fromBlocks continuous_const continuous_const
      (continuous_subtype_val.comp (A.frame i).continuous))
      fun s => (inflateFrame (A.frame i s)).2⟩,
    A.kind⟩

/-- A 1-morphism of the framed bordism category: a compact 1-manifold with boundary, framed in the
inflated tangent space and with its boundary split into incoming and outgoing ends, given as a
finite family of intervals and a finite family of circles, each circle parametrised by `[0, 1]`
with its two ends one point.

See more: freed-teleman-gapped-boundary-3d p.22
Convention: the frames are read as for `OrthoFramedArcs`; the framing of a circle is a loop in the orthogonal group; a 2-framed bordism is the case `m = Fin 2`. -/
structure OrthoFramedCurves (m : Type) [Fintype m] [DecidableEq m] where
  /-- The intervals. -/
  arcs : OrthoFramedArcs m
  /-- The set of circles. -/
  loops : Type
  [fintypeLoops : Fintype loops]
  /-- The framing along each circle. -/
  loopFrame : loops → C(I, orthogonalGroup m ℝ)
  loopFrame_closed : ∀ j, loopFrame j 0 = loopFrame j 1

attribute [instance] OrthoFramedCurves.fintypeLoops

/-- A family of intervals as a 1-morphism without circles.

See more: freed-teleman-gapped-boundary-3d p.12 -/
def OrthoFramedArcs.toCurves {m : Type} [Fintype m] [DecidableEq m] (A : OrthoFramedArcs m) :
    OrthoFramedCurves m :=
  ⟨A, Empty, fun j => j.elim, fun j => j.elim⟩

namespace OrthoFramedCurves

variable {m : Type} [Fintype m] [DecidableEq m]

/-- The numbers that name points of a component: those of `[0, 1]` for an interval, all for a
circle. -/
def IsParameter (C : OrthoFramedCurves m) : C.arcs.ι ⊕ C.loops → ℝ → Prop
  | .inl _, x => x ∈ I
  | .inr _, _ => True

/-- Two parameters name one point of a component: they are equal, or differ by an integer on a
circle. -/
def SamePoint (C : OrthoFramedCurves m) : C.arcs.ι ⊕ C.loops → ℝ → ℝ → Prop
  | .inl _, x, y => x = y
  | .inr _, x, y => Int.fract x = Int.fract y

/-- The frame at a parameter of a component. -/
def frameAt (C : OrthoFramedCurves m) : C.arcs.ι ⊕ C.loops → ℝ → orthogonalGroup m ℝ
  | .inl i, x => C.arcs.frame i (Set.projIcc 0 1 zero_le_one x)
  | .inr j, x => C.loopFrame j ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

/-- The path `p` maps the component `i` of `A` into the component `k` of `C`, one to one and with its
frames; they are reflected if `p` runs against the parameter of `C`. -/
def IsPiece (A C : OrthoFramedCurves (Fin 2)) (i : A.arcs.ι ⊕ A.loops)
    (k : C.arcs.ι ⊕ C.loops) (p : C(I, ℝ)) : Prop :=
  (∀ t, C.IsParameter k (p t)) ∧ (∀ s t : I, C.SamePoint k (p s) (p t) ↔ A.SamePoint i s t) ∧
    ∀ t : I, C.frameAt k (p t) =
      if p 0 < p 1 then A.frameAt i t else A.frameAt i t * reflectLast

/-- `C` is a composite `B ∘ A` of 1-morphisms glued along the identification `φ` of the outgoing
ends of `A` with the incoming ends of `B`: the components of `A` and `B` are mapped into those of `C`,
with any parameters and in any direction, keep their framings and cover `C`; they meet exactly at
identified ends, and their other ends are the ends of `C`.

See more: freed-teleman-gapped-boundary-3d p.22
Convention: a piece run against the parameter of `C` has its frames multiplied by `reflectLast` on the right, its unit tangent being negated. -/
def IsGluing (A B : OrthoFramedCurves (Fin 2)) (φ : A.arcs.targetPoints.Iso B.arcs.sourcePoints)
    (C : OrthoFramedCurves (Fin 2)) : Prop :=
  ∃ (a : A.arcs.ι ⊕ A.loops → C.arcs.ι ⊕ C.loops) (p : A.arcs.ι ⊕ A.loops → C(I, ℝ))
    (b : B.arcs.ι ⊕ B.loops → C.arcs.ι ⊕ C.loops) (q : B.arcs.ι ⊕ B.loops → C(I, ℝ)),
    (∀ i, IsPiece A C i (a i) (p i)) ∧ (∀ i, IsPiece B C i (b i) (q i)) ∧
    (∀ k x, C.IsParameter k x → (∃ i t, a i = k ∧ C.SamePoint k (p i t) x) ∨
      ∃ i t, b i = k ∧ C.SamePoint k (q i t) x) ∧
    (∀ i i' s t, a i = a i' → C.SamePoint (a i) (p i s) (p i' t) → i = i') ∧
    (∀ i i' s t, b i = b i' → C.SamePoint (b i) (q i s) (q i' t) → i = i') ∧
    (∀ i i' s t, a i = b i' ∧ C.SamePoint (a i) (p i s) (q i' t) ↔
      ∃ x : A.arcs.targetPoints.carrier, i = .inl x.1.1 ∧ s = (if x.1.2 then 1 else 0) ∧
        i' = .inl (φ.equiv x).1.1 ∧ t = (if (φ.equiv x).1.2 then 1 else 0)) ∧
    (∀ i e, A.arcs.kind i e ≠ .outgoing → ∃ k e', a (.inl i) = .inl k ∧
      p (.inl i) (if e then 1 else 0) = (if e' then 1 else 0) ∧
      C.arcs.kind k e' = A.arcs.kind i e) ∧
    (∀ i e, B.arcs.kind i e ≠ .incoming → ∃ k e', b (.inl i) = .inl k ∧
      q (.inl i) (if e then 1 else 0) = (if e' then 1 else 0) ∧
      C.arcs.kind k e' = B.arcs.kind i e) ∧
    ∀ k (e' : Bool), (∃ i e, A.arcs.kind i e ≠ .outgoing ∧ a (.inl i) = .inl k ∧
      p (.inl i) (if e then 1 else 0) = (if e' then 1 else 0)) ∨
      ∃ i e, B.arcs.kind i e ≠ .incoming ∧ b (.inl i) = .inl k ∧
        q (.inl i) (if e then 1 else 0) = (if e' then 1 else 0)

/-- The inflation of a 2-framed 1-morphism to a 3-framed one. -/
def inflate (C : OrthoFramedCurves (Fin 2)) : OrthoFramedCurves (Fin 1 ⊕ Fin 2) :=
  ⟨C.arcs.inflate, C.loops, fun j => ⟨fun s => inflateFrame (C.loopFrame j s), Continuous.subtype_mk
    (f := fun s => (inflateFrame (C.loopFrame j s) : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ))
    (continuous_const.matrix_fromBlocks continuous_const continuous_const
      (continuous_subtype_val.comp (C.loopFrame j).continuous))
      fun s => (inflateFrame (C.loopFrame j s)).2⟩,
    fun j => congrArg inflateFrame (C.loopFrame_closed j)⟩

end OrthoFramedCurves

/-- `C` is the composite `B ∘ A` of two families of intervals glued along `φ`. Intervals can close up,
so the composite is a 1-morphism with intervals and circles.

See more: freed-teleman-gapped-boundary-3d p.12
Convention: the composite is an `OrthoFramedCurves`, as circles can form; a piece run against the parameter has its frames multiplied by `reflectLast` on the right. -/
def OrthoFramedArcs.IsGluing (A B : OrthoFramedArcs (Fin 2))
    (φ : A.targetPoints.Iso B.sourcePoints) (C : OrthoFramedCurves (Fin 2)) : Prop :=
  OrthoFramedCurves.IsGluing A.toCurves B.toCurves φ C

end Bordism
