/-
Extended surfaces with parametrised boundary circles, and their morphisms.
-/
import Canon.Bordism.Extended
import Canon.Manifold.OrientedHomeomorphic
import Canon.Surface.PieceChart
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Bordism.IntersectionFormEnds

/-!
# Extended surfaces with parametrised boundary

A compact oriented surface `Σ` with parametrised boundary circles is stored through the closed
surface `Σ̄` obtained by capping each circle with a disc: `Σ̄` carries one parametrised closed disc
for each circle, and `Σ` is what is left when the open discs are removed.  The surface is extended
by a Lagrangian subspace of the first homology of `Σ̄`, given in cohomology by Poincaré duality.
A morphism is an isotopy class of homeomorphisms with an integer; under composition the integers
and Wall's triple index of three Lagrangian subspaces are added.

## Main definitions

* `BordismB.ParametrizedSurface`: the extended surfaces.
* `BordismB.ParametrizedSurface.Morphism`: their morphisms, with `Morphism.id` and
  `Morphism.comp`.
-/

open AlgebraicTopology
open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace BordismB

/-- An **extended surface with parametrised boundary**.  The surface `Σ` is given by its capped
surface `Σ̄`, a closed oriented surface, and by one closed disc in it for each boundary circle:
an injective continuous map of the closed unit disc which preserves orientation inside, the
images being pairwise disjoint.  Then `Σ` is `Σ̄` without the open discs and the circle of index
`i` is parametrised by `w ↦ disc i (conj w)`, which is positive for the orientation of `Σ`
(outward normal first).  A Lagrangian subspace of the first real homology of `Σ̄` is fixed.

See more: standard textbooks
Convention: the extended surfaces of Turaev and of Bakalov–Kirillov, with the caps kept as data (up to homeomorphism they are no extra structure); the Lagrangian is given by its Poincaré dual in `H¹(Σ̄; ℝ)`; labels are not part of the surface but are given apart, as a function on the circles. -/
structure ParametrizedSurface extends ExtendedSurface where
  /-- The boundary circles. -/
  index : Type
  /-- There are finitely many circles. -/
  [finite_index : Finite index]
  /-- The parametrised disc capping each circle. -/
  disc : index → ℂ → surface.carrier
  /-- The discs are continuous on the closed unit disc. -/
  continuousOn_disc : ∀ i, ContinuousOn (disc i) (closedBall 0 1)
  /-- The discs are injective on the closed unit disc. -/
  injOn_disc : ∀ i, InjOn (disc i) (closedBall 0 1)
  /-- The discs are disjoint. -/
  disjoint_disc : Pairwise fun i j =>
    Disjoint (disc i '' closedBall 0 1) (disc j '' closedBall 0 1)
  /-- The discs preserve orientation. -/
  preserves_disc : ∀ i, ∀ z ∈ ball (0 : ℂ) 1,
    Surface.PreservesOrientationAt surface.orientation (disc i) z

namespace ParametrizedSurface

instance (S : ParametrizedSurface) : Finite S.index := S.finite_index

variable (S T U : ParametrizedSurface)

/-- The surface `Σ` inside `Σ̄`: the complement of the open discs. -/
def body : Set S.surface.carrier :=
  (⋃ i, S.disc i '' ball 0 1)ᶜ

/-- The interior of `Σ`: the complement of the closed discs. -/
def openBody : Set S.surface.carrier :=
  (⋃ i, S.disc i '' closedBall 0 1)ᶜ

/-- The intersection form of `Σ̄`, on cohomology. -/
def form : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
  S.isLagrangian.choose

/-- The intersection form is the cup product pairing of `Σ̄`, which is unique. -/
theorem form_eq {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    (hβ : S.surface.IsCupPairing (p := 1) (q := 1) ℝ β) : S.form = β :=
  ClosedOrientedManifold.IsCupPairing.eq (k := 1) S.isLagrangian.choose_spec.1 hβ

variable {S T U}

/-- The homeomorphism `h` of the capped surfaces comes from one of `Σ` onto `Σ'` which preserves
orientation and the parametrisations, circle `i` going to circle `σ i`: it preserves orientation
and carries each disc to the disc of the image circle, parameter by parameter. -/
def IsDiscHomeo (σ : S.index ≃ T.index) (h : S.surface.carrier ≃ₜ T.surface.carrier) : Prop :=
  S.surface.orientation.HomeomorphPreserves T.surface.orientation h ∧
    ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, h (S.disc i z) = T.disc (σ i) z

/-- A composite of such homeomorphisms is one. -/
theorem IsDiscHomeo.trans {σ : S.index ≃ T.index} {τ : T.index ≃ U.index}
    {h : S.surface.carrier ≃ₜ T.surface.carrier} {k : T.surface.carrier ≃ₜ U.surface.carrier}
    (hh : IsDiscHomeo σ h) (hk : IsDiscHomeo τ k) : IsDiscHomeo (σ.trans τ) (h.trans k) :=
  ⟨hh.1.trans_of_isInteriorPoint hk.1 fun _ _ => BoundarylessManifold.isInteriorPoint,
    fun i z hz => by rw [Homeomorph.trans_apply, hh.2 i z hz, hk.2 _ z hz, _root_.Equiv.trans_apply]⟩

/-- The identity is such a homeomorphism. -/
theorem isDiscHomeo_refl : IsDiscHomeo (_root_.Equiv.refl S.index) (Homeomorph.refl S.surface.carrier) :=
  ⟨Manifold.Orientation.homeomorphPreserves_id _, fun _ _ _ => rfl⟩

/-- The homeomorphisms inducing the bijection `σ` of the circles. -/
abbrev DiscHomeo (σ : S.index ≃ T.index) : Type :=
  {h : S.surface.carrier ≃ₜ T.surface.carrier // IsDiscHomeo σ h}

/-- Two homeomorphisms are *isotopic*: a continuous path of such homeomorphisms joins them. -/
def Isotopic {σ : S.index ≃ T.index} (f g : DiscHomeo σ) : Prop :=
  ∃ H : C(unitInterval × S.surface.carrier, T.surface.carrier),
    (∀ x, H (0, x) = f.1 x) ∧ (∀ x, H (1, x) = g.1 x) ∧
      ∀ t, ∃ k : DiscHomeo σ, ∀ x, H (t, x) = k.1 x

/-- Isotopic homeomorphisms are homotopic. -/
theorem Isotopic.homotopic {σ : S.index ≃ T.index} {f g : DiscHomeo σ} (hfg : Isotopic f g) :
    (f.1 : C(S.surface.carrier, T.surface.carrier)).Homotopic g.1 := by
  obtain ⟨H, h0, h1, -⟩ := hfg
  exact ⟨{ toContinuousMap := H, map_zero_left := h0, map_one_left := h1 }⟩

/-- A **morphism of extended surfaces** `(f, n)`: an isotopy class `f` of orientation-preserving
homeomorphisms which respect the boundary parametrisations, together with the bijection of the
circles that it induces, and an integer `n`.  The Lagrangian subspaces play no role in it.

See more: standard textbooks
Convention: homeomorphisms of `Σ` are recorded as their extensions over the caps which are the identity in the disc coordinates; isotopies fix the boundary. -/
@[ext]
structure Morphism (S T : ParametrizedSurface) where
  /-- The bijection of the circles. -/
  perm : S.index ≃ T.index
  /-- The isotopy class. -/
  isotopyClass : Quot (Isotopic (σ := perm))
  /-- The integer. -/
  weight : ℤ

namespace Morphism

/-- The morphism has the homeomorphism `h` in its class. -/
def IsRepresentedBy (f : Morphism S T) (h : S.surface.carrier ≃ₜ T.surface.carrier) : Prop :=
  ∃ hh : IsDiscHomeo f.perm h, Quot.mk _ ⟨h, hh⟩ = f.isotopyClass

/-- The image of a subspace under a morphism, in terms of cohomology: the classes whose pull-back
lies in the subspace. -/
def push (f : Morphism S T) (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)) :
    Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1) :=
  Quot.liftOn f.isotopyClass
    (fun h => L.comap (singularCohomologyB.map ℝ ℝ 1
      (h.1 : C(S.surface.carrier, T.surface.carrier))))
    fun _ _ hfg => by rw [singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 hfg.homotopic]

/-- The identity morphism `(id, 0)`. -/
protected def id (S : ParametrizedSurface) : Morphism S S where
  perm := _root_.Equiv.refl _
  isotopyClass := Quot.mk _ ⟨Homeomorph.refl _, isDiscHomeo_refl⟩
  weight := 0

/-- The composite of the classes. -/
def compClass (g : Morphism T U) (f : Morphism S T) :
    Quot (Isotopic (σ := f.perm.trans g.perm)) :=
  Quot.liftOn₂ g.isotopyClass f.isotopyClass
    (fun k h => Quot.mk _ ⟨h.1.trans k.1, h.2.trans k.2⟩)
    (fun k h h' ⟨H, h0, h1, ht⟩ => Quot.sound
      ⟨(k.1 : C(T.surface.carrier, U.surface.carrier)).comp H, fun x => by simp [h0],
        fun x => by simp [h1], fun t => by
          obtain ⟨m, hm⟩ := ht t
          exact ⟨⟨m.1.trans k.1, m.2.trans k.2⟩, fun x => by simp [hm]⟩⟩)
    (fun k k' h ⟨H, h0, h1, ht⟩ => Quot.sound
      ⟨H.comp ((ContinuousMap.id unitInterval).prodMap
          (h.1 : C(S.surface.carrier, T.surface.carrier))),
        fun x => by simp [h0], fun x => by simp [h1], fun t => by
          obtain ⟨m, hm⟩ := ht t
          exact ⟨⟨h.1.trans m.1, h.2.trans m.2⟩, fun x => by simp [hm]⟩⟩)

/-- The **composite** of morphisms of extended surfaces: the classes are composed, and to the
sum of the integers is added Wall's triple index `σ = -μ`, on the last surface, of the image of the
first Lagrangian subspace, the image of the second and the third one.  The correction is that of
the gluing of mapping cylinders.

See more: andersen-ueno-rt-from-cft p.5
See more: standard textbooks
Convention: composes surface morphisms `(f, n)` as the sources do, not bordisms; parametrised circles stand for marked points with directions; `g.comp f` is `g ∘ f`; Wall's index is written `-μ` for `μ` = `maslovIndexB`; sources adding `μ` itself differ by negating all the integers. -/
def comp (g : Morphism T U) (f : Morphism S T) : Morphism S U where
  perm := f.perm.trans g.perm
  isotopyClass := compClass g f
  weight := g.weight + f.weight -
    U.form.maslovIndexB (g.push (f.push S.lagrangian)) (g.push T.lagrangian) U.lagrangian

end Morphism

end ParametrizedSurface

end BordismB
