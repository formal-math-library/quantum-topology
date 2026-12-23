/-
Disjoint unions, gluings and standard models of extended surfaces with parametrised boundary.
-/
import Canon.Bordism.ParametrizedSurface
import Canon.Bordism.Lagrangian
import Canon.Lemmas.Manifold.Orientation.SumHomeomorph
import Canon.Surface.PlanarModel
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Operations on extended surfaces with parametrised boundary

Disjoint unions and gluings are given as data which exhibit a surface as the result, so that any
surface homeomorphic to the result may be used.  Two circles are glued along their parametrisations
by a reflection of the standard circle which fixes the points over and under the centre.

## Main definitions

* `BordismB.ParametrizedSurface.Union S T U`: `U` is the disjoint union of `S` and `T`;
  `Union.morphism` is the disjoint union of two morphisms.
* `BordismB.ParametrizedSurface.Gluing S a b T`: `T` is `S` with the circles `a`, `b` glued.
* `BordismB.ParametrizedSurface.StandardSphere S n`: `S` is the standard sphere with `n` holes.
* `BordismB.ParametrizedSurface.IsTwistAlong T c h`: `h` is a Dehn twist about `c`.
-/

open AlgebraicTopology
open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace BordismB.ParametrizedSurface

/-- Data exhibiting the extended surface `U` as the **disjoint union** of `S` and `T`: an
orientation-preserving homeomorphism of capped surfaces, a bijection of the circles under which
the discs correspond, and the Lagrangian subspace is the direct sum.

See more: standard textbooks
Convention: a relation carrying data, so that any model of the disjoint union may be used. -/
structure Union (S T U : ParametrizedSurface) where
  /-- The identification of the capped surfaces. -/
  homeo : U.surface.carrier ≃ₜ (S.surface.sum T.surface).carrier
  /-- The identification preserves orientation. -/
  preserves : U.surface.orientation.HomeomorphPreserves (S.surface.sum T.surface).orientation homeo
  /-- The identification of the circles. -/
  indexEquiv : U.index ≃ S.index ⊕ T.index
  /-- The discs of `S` are those of their circles in `U`. -/
  disc_inl : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1,
    homeo (U.disc (indexEquiv.symm (.inl i)) z) = Sum.inl (S.disc i z)
  /-- The discs of `T` are those of their circles in `U`. -/
  disc_inr : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1,
    homeo (U.disc (indexEquiv.symm (.inr i)) z) = Sum.inr (T.disc i z)
  /-- The Lagrangian subspace is the direct sum. -/
  lagrangian_eq : U.lagrangian = (sumLagrangian S.lagrangian T.lagrangian).map
    (singularCohomologyB.map ℝ ℝ 1
      (homeo : C(U.surface.carrier, (S.surface.sum T.surface).carrier)))

namespace Union

variable {S T U S' T' U' : ParametrizedSurface}

/-- Two homeomorphisms of the parts, read on the disjoint unions. -/
def homeoMap (P : Union S T U) (P' : Union S' T' U')
    (h : S.surface.carrier ≃ₜ S'.surface.carrier) (k : T.surface.carrier ≃ₜ T'.surface.carrier) :
    U.surface.carrier ≃ₜ U'.surface.carrier :=
  (P.homeo.trans (h.sumCongr k)).trans P'.homeo.symm

/-- It respects orientations and discs when the parts do. -/
theorem isDiscHomeo_homeoMap (P : Union S T U) (P' : Union S' T' U') {σ : S.index ≃ S'.index}
    {τ : T.index ≃ T'.index} {h : S.surface.carrier ≃ₜ S'.surface.carrier}
    {k : T.surface.carrier ≃ₜ T'.surface.carrier} (hh : IsDiscHomeo σ h) (hk : IsDiscHomeo τ k) :
    IsDiscHomeo (P.indexEquiv.trans ((_root_.Equiv.sumCongr σ τ).trans P'.indexEquiv.symm))
      (homeoMap P P' h k) := by
  refine ⟨(P.preserves.trans_of_isInteriorPoint (hh.1.sumCongr hk.1) fun _ _ =>
      BoundarylessManifold.isInteriorPoint).trans_of_isInteriorPoint
    (P'.preserves.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint)
    fun _ _ => BoundarylessManifold.isInteriorPoint, fun i z hz => ?_⟩
  obtain ⟨j, rfl⟩ := P.indexEquiv.symm.surjective i
  refine P'.homeo.injective ((P'.homeo.apply_symm_apply _).trans ?_)
  simp only [_root_.Equiv.trans_apply, _root_.Equiv.apply_symm_apply]
  rcases j with j | j
  · exact ((congrArg (h.sumCongr k) (P.disc_inl j z hz)).trans
      (congrArg Sum.inl (hh.2 j z hz))).trans (P'.disc_inl _ z hz).symm
  · exact ((congrArg (h.sumCongr k) (P.disc_inr j z hz)).trans
      (congrArg Sum.inr (hk.2 j z hz))).trans (P'.disc_inr _ z hz).symm

/-- The **disjoint union of two morphisms** `(f₁, n₁)` and `(f₂, n₂)` is `(f₁ ⊔ f₂, n₁ + n₂)`:
the circles and the isotopy classes are taken side by side and the integers are added.

See more: andersen-ueno-rt-from-cft p.5
Convention: as `Union` is data exhibiting a surface as a disjoint union, the morphism is read through the two given ones; parametrised circles stand for marked points with directions. -/
def morphism (P : Union S T U) (P' : Union S' T' U') (f : Morphism S S') (g : Morphism T T') :
    Morphism U U' where
  perm := P.indexEquiv.trans ((_root_.Equiv.sumCongr f.perm g.perm).trans P'.indexEquiv.symm)
  isotopyClass := Quot.liftOn₂ f.isotopyClass g.isotopyClass
    (fun h k => Quot.mk _ ⟨homeoMap P P' h.1 k.1, isDiscHomeo_homeoMap P P' h.2 k.2⟩)
    (fun h k k' ⟨H, h0, h1, ht⟩ => Quot.sound
      ⟨(P'.homeo.symm : C((S'.surface.sum T'.surface).carrier, U'.surface.carrier)).comp
        ((⟨fun p => Sum.map (fun q : unitInterval × S.surface.carrier => h.1 q.2) H (Homeomorph.prodSumDistrib p),
            ((h.1.continuous.comp continuous_snd).sumMap H.continuous).comp
              Homeomorph.prodSumDistrib.continuous⟩ :
          C(unitInterval × (S.surface.carrier ⊕ T.surface.carrier),
            S'.surface.carrier ⊕ T'.surface.carrier)).comp
        ((ContinuousMap.id unitInterval).prodMap
          (P.homeo : C(U.surface.carrier, (S.surface.sum T.surface).carrier)))),
        fun x => congrArg P'.homeo.symm (by
          change Sum.map _ _ (Homeomorph.prodSumDistrib (0, P.homeo x)) = Sum.map h.1 k.1 (P.homeo x)
          cases P.homeo x with
          | inl y => rfl
          | inr y => exact congrArg Sum.inr (h0 y)),
        fun x => congrArg P'.homeo.symm (by
          change Sum.map _ _ (Homeomorph.prodSumDistrib (1, P.homeo x)) = Sum.map h.1 k'.1 (P.homeo x)
          cases P.homeo x with
          | inl y => rfl
          | inr y => exact congrArg Sum.inr (h1 y)),
        fun t => by
          obtain ⟨m, hm⟩ := ht t
          refine ⟨⟨homeoMap P P' h.1 m.1, isDiscHomeo_homeoMap P P' h.2 m.2⟩,
            fun x => congrArg P'.homeo.symm ?_⟩
          change Sum.map _ _ (Homeomorph.prodSumDistrib (t, P.homeo x)) = Sum.map h.1 m.1 (P.homeo x)
          cases P.homeo x with
          | inl y => rfl
          | inr y => exact congrArg Sum.inr (hm y)⟩)
    (fun h h' k ⟨H, h0, h1, ht⟩ => Quot.sound
      ⟨(P'.homeo.symm : C((S'.surface.sum T'.surface).carrier, U'.surface.carrier)).comp
        ((⟨fun p => Sum.map H (fun q : unitInterval × T.surface.carrier => k.1 q.2) (Homeomorph.prodSumDistrib p),
            (H.continuous.sumMap (k.1.continuous.comp continuous_snd)).comp
              Homeomorph.prodSumDistrib.continuous⟩ :
          C(unitInterval × (S.surface.carrier ⊕ T.surface.carrier),
            S'.surface.carrier ⊕ T'.surface.carrier)).comp
        ((ContinuousMap.id unitInterval).prodMap
          (P.homeo : C(U.surface.carrier, (S.surface.sum T.surface).carrier)))),
        fun x => congrArg P'.homeo.symm (by
          change Sum.map _ _ (Homeomorph.prodSumDistrib (0, P.homeo x)) = Sum.map h.1 k.1 (P.homeo x)
          cases P.homeo x with
          | inl y => exact congrArg Sum.inl (h0 y)
          | inr y => rfl),
        fun x => congrArg P'.homeo.symm (by
          change Sum.map _ _ (Homeomorph.prodSumDistrib (1, P.homeo x)) = Sum.map h'.1 k.1 (P.homeo x)
          cases P.homeo x with
          | inl y => exact congrArg Sum.inl (h1 y)
          | inr y => rfl),
        fun t => by
          obtain ⟨m, hm⟩ := ht t
          refine ⟨⟨homeoMap P P' m.1 k.1, isDiscHomeo_homeoMap P P' m.2 k.2⟩,
            fun x => congrArg P'.homeo.symm ?_⟩
          change Sum.map _ _ (Homeomorph.prodSumDistrib (t, P.homeo x)) = Sum.map m.1 k.1 (P.homeo x)
          cases P.homeo x with
          | inl y => exact congrArg Sum.inl (hm y)
          | inr y => rfl⟩)
  weight := f.weight + g.weight

end Union

/-- The pairs of points of `Σ̄` which lie in the caps of the circles `a` and `b`. -/
def CapRel (S : ParametrizedSurface) (a b : S.index) (x y : S.surface.carrier) : Prop :=
  x ∈ S.disc a '' closedBall 0 1 ∪ S.disc b '' closedBall 0 1 ∧
    y ∈ S.disc a '' closedBall 0 1 ∪ S.disc b '' closedBall 0 1

/-- The capped surface with the two caps of the circles `a` and `b` collapsed to one point. -/
abbrev Pinched (S : ParametrizedSurface) (a b : S.index) : Type :=
  Quot (S.CapRel a b)

/-- The map onto the pinched surface. -/
def pinch (S : ParametrizedSurface) (a b : S.index) : C(S.surface.carrier, S.Pinched a b) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

/-- The point of circle `a` at `w` is glued to the point of circle `b` at `-conj w`. -/
def Seam (S : ParametrizedSurface) (a b : S.index) (x y : S.surface.carrier) : Prop :=
  ∃ w ∈ sphere (0 : ℂ) 1, x = S.disc a w ∧ y = S.disc b (-starRingEnd ℂ w)

/-- Data exhibiting the extended surface `T` as obtained from `S` by **gluing** its circles `a`
and `b` along their parametrisations.  The map `toFun` carries `Σ` onto `Σ'`, identifies exactly
the points of the two circles which correspond, preserves orientation inside and respects the
other circles.  Following it into the capped surface `Σ̄` with the two caps collapsed to a point
gives `collapse`, and the Lagrangian subspace of `T` is the preimage under `collapse` in homology
of the image of that of `S`.

See more: standard textbooks
Convention: parameter `z` of one circle is glued to `-conj z` of the other, which is the reflection `r` fixing `±i`; as the Lagrangian is kept in cohomology, preimage and image become image and preimage. -/
structure Gluing (S : ParametrizedSurface) (a b : S.index) (T : ParametrizedSurface) where
  /-- Two different circles are glued. -/
  ne : a ≠ b
  /-- Each circle of the glued surface is one of `S`. -/
  keep : T.index → S.index
  /-- Different circles stay different. -/
  injective_keep : Function.Injective keep
  /-- The circles which stay are all but the two glued ones. -/
  range_keep : range keep = {a, b}ᶜ
  /-- The gluing map. -/
  toFun : S.surface.carrier → T.surface.carrier
  /-- It is continuous on the surface. -/
  continuousOn_toFun : ContinuousOn toFun S.body
  /-- It takes the surface onto the glued surface. -/
  image_body : toFun '' S.body = T.body
  /-- It identifies exactly the glued points. -/
  toFun_eq_iff : ∀ x ∈ S.body, ∀ y ∈ S.body,
    toFun x = toFun y ↔ x = y ∨ S.Seam a b x y ∨ S.Seam a b y x
  /-- It respects the other circles and their parametrisations. -/
  toFun_disc : ∀ j, ∀ w ∈ sphere (0 : ℂ) 1, toFun (S.disc (keep j) w) = T.disc j w
  /-- It preserves orientation inside the surface. -/
  preserves : ∀ (φ : ℂ → S.surface.carrier) (z : ℂ), φ z ∈ S.openBody → ContinuousAt φ z →
    Surface.PreservesOrientationAt S.surface.orientation φ z →
      Surface.PreservesOrientationAt T.surface.orientation (toFun ∘ φ) z
  /-- The glued capped surface maps to the pinched surface. -/
  collapse : C(T.surface.carrier, S.Pinched a b)
  /-- On the surface the collapse undoes the gluing. -/
  collapse_toFun : ∀ x ∈ S.body, collapse (toFun x) = S.pinch a b x
  /-- On the caps the collapse is the identity in the disc coordinates. -/
  collapse_disc : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1,
    collapse (T.disc j z) = S.pinch a b (S.disc (keep j) z)
  /-- The Lagrangian subspace is the induced one. -/
  lagrangian_eq : T.lagrangian =
    (S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 (S.pinch a b))).map
      (singularCohomologyB.map ℝ ℝ 1 collapse)

/-- Data exhibiting `S` as the **standard sphere with `n` holes**: its capped surface is the
Riemann sphere with its orientation, and the circles, in order, cap the discs of radius `1/2`
about `0, 2, …, 2(n-1)` by `w ↦ centre + w/2`.

See more: standard textbooks
Convention: the centres lie on the real axis at distance `2`; there is then only one Lagrangian subspace, zero, as the sphere has no first homology. -/
structure StandardSphere (S : ParametrizedSurface) (n : ℕ) where
  /-- The circles in their order. -/
  order : Fin n ≃ S.index
  /-- The identification with the Riemann sphere. -/
  model : OnePoint ℂ ≃ₜ S.surface.carrier
  /-- The identification preserves orientation. -/
  preserves : ∀ z : ℂ,
    Surface.PreservesOrientationAt S.surface.orientation (fun w : ℂ => model (w : OnePoint ℂ)) z
  /-- The discs are the standard ones. -/
  disc_eq : ∀ k, ∀ w ∈ closedBall (0 : ℂ) 1,
    S.disc (order k) w = model ((2 * (k : ℕ) + w / 2 : ℂ) : OnePoint ℂ)

namespace StandardSphere

variable {S : ParametrizedSurface} {n : ℕ}

/-- The lower half of the standard sphere, closed, with the point at infinity. -/
def lower (P : StandardSphere S n) : Set S.surface.carrier :=
  P.model '' insert OnePoint.infty ((fun z : ℂ => (z : OnePoint ℂ)) '' {z | z.im ≤ 0})

/-- The upper half of the standard sphere, closed, with the point at infinity. -/
def upper (P : StandardSphere S n) : Set S.surface.carrier :=
  P.model '' insert OnePoint.infty ((fun z : ℂ => (z : OnePoint ℂ)) '' {z | 0 ≤ z.im})

end StandardSphere

/-- The homeomorphism `h` is a *Dehn twist* about the curve `c` in the interior of `Σ`: for an
orientation-preserving parametrisation of an annulus about `c` by `1 ≤ |z| ≤ 2` it turns the
circle of radius `r` by the angle `2π(2 - r)` anticlockwise, and it is the identity outside. -/
def IsTwistAlong (T : ParametrizedSurface) (c : Set T.surface.carrier)
    (h : T.surface.carrier ≃ₜ T.surface.carrier) : Prop :=
  ∃ φ : ℂ → T.surface.carrier, ContinuousOn φ (closedBall 0 2 \ ball 0 1) ∧
    InjOn φ (closedBall 0 2 \ ball 0 1) ∧
    (∀ z ∈ ball (0 : ℂ) 2 \ closedBall 0 1,
      Surface.PreservesOrientationAt T.surface.orientation φ z) ∧
    MapsTo φ (closedBall 0 2 \ ball 0 1) T.openBody ∧ φ '' sphere 0 (3 / 2) = c ∧
    (∀ z ∈ closedBall (0 : ℂ) 2 \ ball 0 1,
      h (φ z) = φ (Surface.Planar.turn 0 (2 * Real.pi) 1 2 z)) ∧
    ∀ x ∉ φ '' (closedBall 0 2 \ ball 0 1), h x = x

end BordismB.ParametrizedSurface
