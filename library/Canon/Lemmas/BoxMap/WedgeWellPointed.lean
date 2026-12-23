/-
Wedges of spheres are well-pointed; their cohomology relative to the base point.
-/
import Canon.Lemmas.BoxMap.WedgeSuspension
import Canon.Lemmas.RelativeCohomology.Discrete
import Canon.Lemmas.Topology.WellPointed

/-!
# Wedges of spheres: well-pointedness and cohomology

The wedge `BoxMap.Wedge X k` of spheres of dimension `k` over an arbitrary index type `X` is
well-pointed: in dimension `0` it is discrete, and the wedge of dimension `k + 1` is
homeomorphic to the reduced suspension of the wedge of dimension `k`, by a homeomorphism that
keeps the base points.  As the wedge of dimension `k` is, up to homotopy, the `k`-fold reduced
suspension of the discrete space `X` with one more point, its cohomology relative to the base
point is the module of functions on `X` in degree `k` and vanishes in the other degrees.

## Main definitions

* `BoxMap.Wedge.equivComplBase X`: the points of the wedge of dimension `0` other than the base
  point are the elements of `X`.

## Main results

* `PointedTopCat.IsWellPointed.of_homeomorph`: well-pointedness is carried along a
  homeomorphism that keeps the base points.
* `BoxMap.Wedge.isWellPointed_pointed`: the wedge of spheres is well-pointed.
* `BoxMap.Wedge.subsingleton_relativeCohomology_of_ne`,
  `BoxMap.Wedge.nonempty_relativeCohomology_linearEquiv`: the cohomology of a wedge of spheres
  relative to its base point.
-/

universe u v w

open unitInterval

namespace PointedTopCat

/-- A pointed space homeomorphic to a well-pointed space, by a homeomorphism that keeps the base
points, is well-pointed. -/
theorem IsWellPointed.of_homeomorph {X Y : PointedTopCat.{u}} (hX : X.IsWellPointed)
    (e : X.right ≃ₜ Y.right) (he : e X.pt = Y.pt) : Y.IsWellPointed := by
  obtain ⟨hcl, V, h, hVo, hV, h0, hpt, hVV, h1⟩ := hX
  have he' : e.symm Y.pt = X.pt := by rw [← he, e.symm_apply_apply]
  refine ⟨?_, e '' V, ⟨fun z => e (h (z.1, e.symm z.2)), by fun_prop⟩, e.isOpen_image.2 hVo,
    ⟨X.pt, hV, he⟩, fun y => ?_, fun t => ?_, ?_, ?_⟩
  · rw [← he, ← Set.image_singleton]
    exact e.isClosed_image.2 hcl
  · change e (h (0, e.symm y)) = y
    rw [h0, e.apply_symm_apply]
  · change e (h (t, e.symm Y.pt)) = Y.pt
    rw [he', hpt, he]
  · rintro t _ ⟨x, hx, rfl⟩
    change e (h (t, e.symm (e x))) ∈ e '' V
    rw [e.symm_apply_apply]
    exact ⟨_, hVV t x hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    change e (h (1, e.symm (e x))) = Y.pt
    rw [e.symm_apply_apply, h1 x hx, he]

end PointedTopCat

namespace BoxMap

namespace Wedge

open AlgebraicTopology

variable {X : Type u} {k : ℕ}

/-- The wedge of spheres is well-pointed (`PointedTopCat.IsWellPointed`, the condition on the
base point under which the suspension isomorphism holds). -/
theorem isWellPointed_pointed (X : Type u) (k : ℕ) : (pointed X k).IsWellPointed := by
  induction k with
  | zero =>
    have : DiscreteTopology (pointed X 0).right := discreteTopology_zero X
    exact PointedTopCat.isWellPointed_of_discreteTopology _
  | succ k ih =>
    exact ih.suspension.of_homeomorph (Y := pointed X (k + 1)) (suspensionHomeomorph X k)
      suspensionHomeomorph_pt

/-- The points of the wedge of dimension `0` other than the base point are the elements of
`X`. -/
def equivComplBase (X : Type u) : X ≃ ↥({(base : Wedge X 0)}ᶜ : Set (Wedge X 0)) where
  toFun x := ⟨mk x fun j => j.elim0, mk_zero_ne_base x _⟩
  invFun z := (equivOption z.1).get (by
    obtain ⟨z, hz⟩ := z
    induction z using Wedge.ind with
    | hbase => exact absurd rfl hz
    | hmk x p => rfl)
  left_inv x := rfl
  right_inv z := by
    obtain ⟨z, hz⟩ := z
    induction z using Wedge.ind with
    | hbase => exact absurd rfl hz
    | hmk x p => exact Subtype.ext (congrArg (mk x) (funext fun j => j.elim0))

variable (R : Type w) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]

/-- **The cohomology of a wedge of spheres outside their dimension.**  The cohomology of the
wedge of spheres of dimension `k`, relative to its base point, vanishes in every degree other
than `k`. -/
theorem subsingleton_relativeCohomology_of_ne (X : Type u) {k m : ℕ} (h : m ≠ k) :
    Subsingleton (relativeCohomology R (Wedge X k) M {(base : Wedge X k)} m) := by
  obtain ⟨e⟩ := relativeCohomology.nonempty_linearEquiv_of_basedHomotopyEquiv (R := R) (A := M)
    (nonempty_basedHomotopyEquiv_iteratedSuspension X k) m
  have : DiscreteTopology (pointed X 0).right := discreteTopology_zero X
  have hsub : Subsingleton (relativeCohomology R
      ((PointedTopCat.iteratedSuspension k).obj (pointed X 0)).right M
      {((PointedTopCat.iteratedSuspension k).obj (pointed X 0)).pt} m) := by
    rcases Nat.lt_or_gt_of_ne h with hlt | hgt
    · exact relativeCohomology.subsingleton_iteratedSuspension_of_lt R M (pointed X 0)
        (isWellPointed_pointed X 0) hlt
    · obtain ⟨e'⟩ := relativeCohomology.nonempty_linearEquiv_iteratedSuspension_of_eq R M
        (pointed X 0) (isWellPointed_pointed X 0) (k := k) (n := m - k) (m := m) (by omega)
      have := relativeCohomology.subsingleton_of_discreteTopology R M
        ({(pointed X 0).pt} : Set (pointed X 0).right) (show m - k ≠ 0 by omega)
      exact e'.toEquiv.subsingleton
  exact e.toEquiv.subsingleton

/-- **The cohomology of a wedge of spheres in their dimension.**  The cohomology of the wedge
of the spheres of dimension `k` over `X`, relative to its base point, is in degree `k` the
module of functions on `X` with values in the coefficient module. -/
theorem nonempty_relativeCohomology_linearEquiv (X : Type u) (k : ℕ) :
    Nonempty (relativeCohomology R (Wedge X k) M {(base : Wedge X k)} k ≃ₗ[R] (X → M)) := by
  obtain ⟨e⟩ := relativeCohomology.nonempty_linearEquiv_of_basedHomotopyEquiv (R := R) (A := M)
    (nonempty_basedHomotopyEquiv_iteratedSuspension X k) k
  have : DiscreteTopology (pointed X 0).right := discreteTopology_zero X
  obtain ⟨e'⟩ := relativeCohomology.nonempty_linearEquiv_iteratedSuspension_of_eq R M
    (pointed X 0) (isWellPointed_pointed X 0) (k := k) (n := 0) (m := k) (Nat.zero_add k).symm
  obtain ⟨e''⟩ := relativeCohomology.nonempty_linearEquiv_zero_of_discreteTopology R M
    ({(pointed X 0).pt} : Set (pointed X 0).right)
  exact ⟨(e.trans e').trans (e''.trans (LinearEquiv.funCongrLeft R M (equivComplBase X)))⟩

end Wedge

end BoxMap
