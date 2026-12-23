/-
Trivialisations of normal bundles, and framed tangles of dimension zero.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.FiniteSet
import Canon.Lemmas.FurtherTheorems.NormalTangle.MapCoord
import Mathlib.Topology.Path

/-!
# Framings by trivialisations of the normal bundle

Baez and Dolan frame an `n`-tangle in `n + k` dimensions by a trivialisation of its normal bundle,
up to homotopy.  This file defines these framings for subsets of a Euclidean space, and the framed
tangles of dimension `0`: finite sets of points in a cube with a basis of the space at each.

They differ from the framings of `HigherTangle.Framing`, which are nullhomotopies of the Gauss map.
A point of `ℝ^k` has one of those up to homotopy, but for `k > 0` its normal bundle has two
trivialisations, which make it a positive or a negative point.

## Main definitions

* `FurtherTheorems.NormalFraming k M`: the trivialisations of the normal bundle of `M`.
* `FurtherTheorems.NormalFraming.IsHomotopic`: their homotopies.
* `FurtherTheorems.FramedPoints k`: the framed `0`-tangles in the `k + 1`-dimensional cube.
* `FurtherTheorems.FramedPoints.IsIsotopic`: their isotopies.
* `FurtherTheorems.FramedPoints.beside`: two framed `0`-tangles side by side.
* `FurtherTheorems.FramedPoints.mirror`: the mirror image of a framed `0`-tangle.
-/

open Set

namespace FurtherTheorems

section NormalFraming

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ} {M : Set E}

variable (k M) in
/-- A trivialisation of the normal bundle of a subset `M` of a Euclidean space: `M` is a smooth
submanifold of codimension `k`, and there is a basis of the normal space at every point of `M`, the
orthogonal complement of the tangent space, that depends continuously on the point. This is the same
as a trivialisation in the sense of the sources, a homeomorphism of `M × ℝ^k` with the normal bundle
that is linear on the fibres: `FurtherTheorems.NormalFraming.existsUnique_homeomorph`,
`FurtherTheorems.NormalFraming.existsUnique_of_homeomorph`.

See more: dsps-dualizable-tensor-categories p.22
See more: baez-dolan-higher-dimensional-algebra-tqft p.23
Convention: M is an embedded submanifold, as tangles are; Douglas, Schommer-Pries and Snyder also frame immersions. This is one trivialisation, as theirs, by the images of the standard basis in the orthogonal normal spaces; Baez and Dolan's framing is its class up to homotopies, `NormalFraming.IsHomotopic`. -/
@[ext]
structure NormalFraming where
  isSubmanifold (x) (hx : x ∈ M) : ∃ F : E → Fin k → ℝ, HigherBord.IsLocalEquation M x F
  /-- The basis of the normal space at a point. -/
  frame : M → Fin k → E
  continuous_frame : Continuous frame
  linearIndependent_frame (x : M) : LinearIndependent ℝ (frame x)
  span_frame (x : M) : Submodule.span ℝ (range (frame x)) = (HigherBord.tangentSpace M (x : E))ᗮ

/-- Two trivialisations of a normal bundle are homotopic when a continuous family of
trivialisations joins them.

See more: baez-dolan-higher-dimensional-algebra-tqft p.23 -/
def NormalFraming.IsHomotopic (F G : NormalFraming k M) : Prop :=
  ∃ H : unitInterval → NormalFraming k M,
    Continuous (fun p : unitInterval × M => (H p.1).frame p.2) ∧ H 0 = F ∧ H 1 = G

/-- The trivialisation of the normal bundle of a finite set of points of `ℝ^k` by a basis at each
point. -/
def NormalFraming.ofFinite {M : Set (EuclideanSpace ℝ (Fin k))} (hM : M.Finite)
    (f : M → Fin k → EuclideanSpace ℝ (Fin k)) (hf : ∀ x, LinearIndependent ℝ (f x)) :
    NormalFraming k M where
  isSubmanifold x hx :=
    ⟨_, HigherBord.isLocalEquation_of_finite hM hx (EuclideanSpace.equiv _ ℝ)⟩
  frame := f
  continuous_frame := by
    have := hM.to_subtype
    exact continuous_of_discreteTopology
  linearIndependent_frame := hf
  span_frame x := by
    rw [HigherBord.tangentSpace_of_finite hM x.2, Submodule.bot_orthogonal_eq_top]
    exact (hf x).span_eq_top_of_card_eq_finrank' (by simp)

end NormalFraming

/-- A framed `0`-tangle in `k + 1` dimensions: finitely many points in the interior of the cube
`[0, 1]^(k + 1)` with a trivialisation of their normal bundle, that is, with a basis of `ℝ^(k + 1)`
at each.  Up to homotopy the bases are orientations: by
`FurtherTheorems.FramedPoints.isIsotopic_iff_exists_equiv` two of these tangles are isotopic if and
only if their points correspond, with equal orientations and on the line also in their order.
Points of the closed cube and homotopy classes of trivialisations give the same isotopy classes, by
`FurtherTheorems.FramedPoints.exists_path_of_Icc` and
`FurtherTheorems.FramedPoints.isIsotopic_iff_exists_Icc`.

See more: baez-dolan-higher-dimensional-algebra-tqft p.23
See more: baez-dolan-higher-dimensional-algebra-tqft p.25
Convention: k counts from 0, so the dimension is positive; the source's dimension 0, where it orients the point instead, is left out. The framing is one trivialisation, where the source takes its homotopy class, and the points lie off the boundary of the cube; up to isotopy neither makes a difference. -/
structure FramedPoints (k : ℕ) where
  /-- The set of the points. -/
  carrier : Set (EuclideanSpace ℝ (Fin (k + 1)))
  finite_carrier : carrier.Finite
  mem_Ioo x (hx : x ∈ carrier) i : x i ∈ Ioo (0 : ℝ) 1
  /-- The bases at the points. -/
  framing : NormalFraming (k + 1) carrier

namespace FramedPoints

variable {k : ℕ}

/-- An isotopy of framed `0`-tangles: the points of `S` move inside the cube, without meeting each
other, to those of `T`, and carry their bases along. There is one exactly if the points of `S` and
`T` correspond with equal orientations of their bases, and on the line in the same order
(`FurtherTheorems.FramedPoints.isIsotopic_iff_exists_equiv`).

See more: baez-dolan-higher-dimensional-algebra-tqft p.25 -/
structure Isotopy (S T : FramedPoints k) where
  /-- The point of `T` to which a point of `S` moves. -/
  equiv : S.carrier ≃ T.carrier
  /-- The path of a point. -/
  path (x : S.carrier) : Path (x : EuclideanSpace ℝ (Fin (k + 1))) (equiv x)
  /-- The path of the basis at a point. -/
  framePath (x : S.carrier) : Path (S.framing.frame x) (T.framing.frame (equiv x))
  injective_path t : Function.Injective fun x => path x t
  path_mem_Ioo x t i : path x t i ∈ Ioo (0 : ℝ) 1
  linearIndependent_framePath x t : LinearIndependent ℝ (framePath x t)

/-- Two framed `0`-tangles are isotopic. This holds if and only if their points correspond, with
equal orientations of the bases and on the line in the same order
(`FurtherTheorems.FramedPoints.isIsotopic_iff_exists_equiv`): on the line the isotopy classes are the
words in two signs, in higher dimensions only the numbers of positive and of negative points count.
The paths of the points may as well run in the closed cube
(`FurtherTheorems.FramedPoints.isIsotopic_iff_exists_Icc`).

See more: baez-dolan-higher-dimensional-algebra-tqft p.25 -/
def IsIsotopic (S T : FramedPoints k) : Prop :=
  Nonempty (Isotopy S T)

variable {ι : Type*} [Finite ι]

/-- The framed `0`-tangle of a finite family of points of the cube with bases.  The points must be
distinct. -/
noncomputable def ofFamily (p : ι → EuclideanSpace ℝ (Fin (k + 1)))
    (f : ι → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) (hp : ∀ a i, p a i ∈ Ioo (0 : ℝ) 1)
    (hf : ∀ a, LinearIndependent ℝ (f a)) : FramedPoints k where
  carrier := range p
  finite_carrier := finite_range p
  mem_Ioo := forall_mem_range.2 hp
  framing := .ofFinite (finite_range p) (fun x => f x.2.choose) fun _ => hf _

variable (k) in
/-- The framed `0`-tangle without points. -/
noncomputable def empty : FramedPoints k :=
  ofFamily (ι := Empty) nofun nofun nofun nofun

variable (k) in
/-- The positive point: the centre of the cube with the standard basis. -/
noncomputable def point : FramedPoints k :=
  ofFamily (ι := Unit) (fun _ => WithLp.toLp 2 fun _ => 1 / 2)
    (fun _ => EuclideanSpace.basisFun (Fin (k + 1)) ℝ) (fun _ _ => by norm_num)
    fun _ => (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).orthonormal.linearIndependent

instance (S : FramedPoints k) : Finite S.carrier :=
  S.finite_carrier.to_subtype

theorem beside_mem_Ioo (S : FramedPoints k) (i : Fin (k + 1)) (T : FramedPoints k) :
    ∀ (a : S.carrier ⊕ T.carrier) (j : Fin (k + 1)),
      Sum.elim (fun x : S.carrier => mapCoord i (· / 2) (x : EuclideanSpace ℝ (Fin (k + 1))))
        (fun y : T.carrier => mapCoord i (fun t => (t + 1) / 2) y) a j ∈ Ioo (0 : ℝ) 1
  | .inl x => mapCoord_mem_Ioo (fun t ht => ⟨half_pos ht.1, by linarith [ht.2]⟩) (S.mem_Ioo x x.2)
  | .inr x => mapCoord_mem_Ioo (φ := fun t => (t + 1) / 2)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (T.mem_Ioo x x.2)

/-- Two framed `0`-tangles side by side in the direction `i`: the cube of the first is pressed into
the half where the coordinate `i` is less than `1 / 2`, and that of the second into the other half.
The bases stay as they are. -/
noncomputable def beside (S : FramedPoints k) (i : Fin (k + 1)) (T : FramedPoints k) :
    FramedPoints k :=
  ofFamily
    (Sum.elim (fun x : S.carrier => mapCoord i (· / 2) x)
      fun y : T.carrier => mapCoord i (fun t => (t + 1) / 2) y)
    (Sum.elim S.framing.frame T.framing.frame) (S.beside_mem_Ioo i T)
    (Sum.rec S.framing.linearIndependent_frame T.framing.linearIndependent_frame)

theorem mirror_mem_Ioo (S : FramedPoints k) (i : Fin (k + 1)) (x : S.carrier) :
    ∀ j, mapCoord i (1 - ·) (x : EuclideanSpace ℝ (Fin (k + 1))) j ∈ Ioo (0 : ℝ) 1 :=
  mapCoord_mem_Ioo (fun _ h => ⟨by linarith [h.2], by linarith [h.1]⟩) (S.mem_Ioo x x.2)

/-- The mirror image of a framed `0`-tangle in the direction `i`: the cube and the bases are
reflected. -/
noncomputable def mirror (S : FramedPoints k) (i : Fin (k + 1)) : FramedPoints k :=
  ofFamily (fun x : S.carrier => mapCoord i (1 - ·) x)
    (fun x j => coordReflection i (S.framing.frame x j)) (S.mirror_mem_Ioo i)
    fun x => (S.framing.linearIndependent_frame x).map' _
      (LinearMap.ker_eq_bot.2 (coordReflection i).injective)

end FramedPoints

end FurtherTheorems
