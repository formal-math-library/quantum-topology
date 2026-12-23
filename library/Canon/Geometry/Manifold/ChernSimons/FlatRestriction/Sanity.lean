import Canon.Geometry.Manifold.ChernSimons.FlatRestriction
import Canon.Skein.CharacterVariety.Representation
import Canon.Lemmas.Topology.GroupoidTransport
import Canon.Lemmas.FundamentalGroup.Sphere
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for the restriction map between moduli of flat connections

The pull-back along a continuous map `f : S → M`, of which the restriction map is the case of
the inclusion of the boundary:

* The formula: the class of a transport goes to the class of the transport carried along the
  images of the paths; two transports have the same pull-back exactly when the pulled back
  transports differ by a gauge transformation, that is, are naturally isomorphic functors.
* Functoriality: the identity pulls a class back to itself, the pull-back along a composite is
  the composite of the pull-backs, and homotopic maps give the same pull-back.
* The connected case with a base point: the classes are the homomorphisms from the fundamental
  group to `G` up to conjugation, and the pull-back is composition with the homomorphism of
  fundamental groups.
* The solid torus and its boundary torus, as spaces: the pull-back along the inclusion of the
  boundary is not surjective, a flat connection on the boundary with non-trivial transport
  around the meridian does not extend, and it is not constant.
* The closed ball and its boundary sphere: both moduli spaces are points.
* A point of the circle: the pull-back is constant although the circle has more than one class.
* Two disjoint circles: two classes can agree on one circle and differ on the other, so no base
  point sees the whole class.
* Gauge transformations vary from point to point: a transport `c y * (c x)⁻¹` has the class of
  the trivial transport.

The restriction map of a manifold with boundary:

* The formula, and the formula at a base point of the boundary: the holonomy class of the
  restriction is the holonomy class on `M` composed with the homomorphism `π₁(∂M) → π₁(M)`; for
  `M` and `∂M` path-connected this describes the whole map.
* A manifold without boundary: the moduli space of the empty boundary is a point.
* The collar `N × [x, y]` of a manifold `N` without boundary, with boundary `N × {x, y}`: a flat
  connection is the pull-back of its restriction to the lower end, so the restriction map is
  injective; the restriction is the same on the two ends, so the restriction map is not
  surjective when `N` has a flat connection that is not trivial.
* The thickened torus `T² × [x, y]`, a compact 3-manifold whose boundary is two copies of the
  torus: the restriction map is injective, is not surjective and is not constant.
-/

namespace ChernSimons

namespace FlatRestrictionSanity

open CategoryTheory FlatModuli GroupoidTransport

universe u v

variable {M : Type u} [TopologicalSpace M] {S : Type u} [TopologicalSpace S]
  {G : Type v} [Group G]

/-! ### The formula -/

/-- Value: the class of a transport `ρ` goes to the class of the transport that carries a path
of `S` by `ρ` along its image. -/
theorem pullback_mk (f : C(S, M)) (ρ : FundamentalGroupoid M ⥤ SingleObj G) :
    pullback f (mk ρ) = mk (FundamentalGroupoid.map f ⋙ ρ) :=
  rfl

/-- Two transports have the same pull-back exactly when the pulled back transports differ by a
gauge transformation `c` of `S`: along a class `γ` of paths from `x` to `y`, one is the other
multiplied by `c y` on the left and by `(c x)⁻¹` on the right. -/
theorem pullback_mk_eq_iff (f : C(S, M)) (ρ σ : FundamentalGroupoid M ⥤ SingleObj G) :
    pullback f (mk ρ) = pullback f (mk σ) ↔
      ∃ c : S → G, ∀ (x y : FundamentalGroupoid S) (γ : x ⟶ y),
        (σ.map ((FundamentalGroupoid.map f).map γ) : G) =
          c y.as * (ρ.map ((FundamentalGroupoid.map f).map γ) : G) * (c x.as)⁻¹ :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Two transports have the same pull-back exactly when the pulled back transports are
naturally isomorphic functors: gauge transformations are the natural isomorphisms. -/
theorem pullback_mk_eq_iff_nonempty_iso (f : C(S, M))
    (ρ σ : FundamentalGroupoid M ⥤ SingleObj G) :
    pullback f (mk ρ) = pullback f (mk σ) ↔
      Nonempty (FundamentalGroupoid.map f ⋙ ρ ≅ FundamentalGroupoid.map f ⋙ σ) := by
  rw [pullback_mk_eq_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨NatIso.ofComponents
      (fun x => ⟨(c x.as : G), ((c x.as)⁻¹ : G), inv_mul_cancel (c x.as), mul_inv_cancel (c x.as)⟩)
      fun {x y} γ => ?_⟩
    show c y.as * (ρ.map ((FundamentalGroupoid.map f).map γ) : G) =
      (σ.map ((FundamentalGroupoid.map f).map γ) : G) * c x.as
    rw [hc x y γ, inv_mul_cancel_right]
  · rintro ⟨e⟩
    refine ⟨fun s => (e.hom.app ⟨s⟩ : G), fun x y γ => ?_⟩
    have h : (e.hom.app y : G) * (ρ.map ((FundamentalGroupoid.map f).map γ) : G) =
        (σ.map ((FundamentalGroupoid.map f).map γ) : G) * (e.hom.app x : G) :=
      e.hom.naturality γ
    exact eq_mul_inv_of_mul_eq h.symm

/-! ### Functoriality -/

/-- The identity map pulls every class back to itself. -/
theorem pullback_id (c : FlatModuli M G) : pullback (ContinuousMap.id M) c = c := by
  induction c using Quotient.inductionOn with
  | _ ρ =>
    show mk (FundamentalGroupoid.map (ContinuousMap.id M) ⋙ ρ) = mk ρ
    rw [FundamentalGroupoid.map_id, Functor.id_comp]

/-- The pull-back along a composite is the composite of the pull-backs. -/
theorem pullback_comp {T : Type u} [TopologicalSpace T] (g : C(T, S)) (f : C(S, M))
    (c : FlatModuli M G) : pullback (f.comp g) c = pullback g (pullback f c) := by
  induction c using Quotient.inductionOn with
  | _ ρ =>
    show mk (FundamentalGroupoid.map (f.comp g) ⋙ ρ) =
      mk (FundamentalGroupoid.map g ⋙ FundamentalGroupoid.map f ⋙ ρ)
    rw [FundamentalGroupoid.map_comp, Functor.assoc]

/-- Homotopic maps give the same pull-back: the transport along the track of the homotopy is a
gauge transformation between the two pulled back transports. -/
theorem pullback_eq_of_homotopic {f g : C(S, M)} (h : f.Homotopic g) :
    pullback (G := G) f = pullback g := by
  obtain ⟨H⟩ := h
  funext c
  induction c using Quotient.inductionOn with
  | _ ρ =>
    refine Quotient.sound ⟨fun s => (ρ.map ((FundamentalGroupoidFunctor.homotopicMapsNatIso H).app
      ⟨s⟩) : G), fun x y γ => ?_⟩
    have nat := (FundamentalGroupoidFunctor.homotopicMapsNatIso H).naturality γ
    have h2 := congrArg (fun a => (ρ.map a : G)) nat
    simp only [map_comp_eq_mul] at h2
    exact eq_mul_inv_of_mul_eq h2.symm

/-! ### The connected case with a base point -/

/-- The class of the holonomy homomorphism at a base point `x`: the class of a transport goes to
the class, up to conjugation, of its values on the classes of loops at `x`. -/
noncomputable def basedClass (x : M) :
    FlatModuli M G → Skein.HomConjQuotient (FundamentalGroup M x) G :=
  Quotient.map (fun ρ => endHom ρ (⟨x⟩ : FundamentalGroupoid M)) fun _ _ ⟨c, hc⟩ =>
    ⟨c x, fun a => hc ⟨x⟩ ⟨x⟩ a⟩

/-- Composition with the homomorphism `π₁(S, s) → π₁(M, f s)` induced by `f`, on homomorphisms up
to conjugation. -/
noncomputable def compMap (f : C(S, M)) (s : S) :
    Skein.HomConjQuotient (FundamentalGroup M (f s)) G →
      Skein.HomConjQuotient (FundamentalGroup S s) G :=
  Quotient.map (fun ρ => ρ.comp (FundamentalGroup.map f s)) fun _ _ ⟨g, h⟩ =>
    ⟨g, fun γ => h (FundamentalGroup.map f s γ)⟩

/-- On a path-connected space the class of the holonomy homomorphism at a base point determines
the class of the transport, and every homomorphism from the fundamental group occurs: the moduli
space is `Hom(π₁(M, x), G)` up to conjugation. -/
theorem basedClass_bijective [PathConnectedSpace M] (x : M) :
    Function.Bijective (basedClass (G := G) x) := by
  constructor
  · intro c d
    induction c using Quotient.inductionOn with
    | _ ρ =>
      induction d using Quotient.inductionOn with
      | _ σ =>
        intro h
        obtain ⟨g, hg⟩ := Quotient.exact h
        obtain ⟨k, hk⟩ := exists_gauge_of_conj (⟨x⟩ : FundamentalGroupoid M)
          (FundamentalGroupoid.nonempty_hom x) ρ σ g hg
        exact Quotient.sound ⟨fun m => k ⟨m⟩, fun y z γ => hk y z γ⟩
  · intro φ
    induction φ using Quotient.inductionOn with
    | _ φ =>
      obtain ⟨ρ, hρ⟩ := exists_endHom_eq (⟨x⟩ : FundamentalGroupoid M)
        (FundamentalGroupoid.nonempty_hom x) φ
      exact ⟨mk ρ, congrArg (Quotient.mk _) hρ⟩

/-- The connected case with a base point: for path-connected `M` and `S` and a base point `s` of
`S`, the moduli spaces are the homomorphisms from the fundamental groups to `G` up to
conjugation, and the pull-back is composition with the homomorphism `π₁(S, s) → π₁(M, f s)`
induced by `f`. -/
theorem pullback_based [PathConnectedSpace M] [PathConnectedSpace S] (f : C(S, M)) (s : S) :
    Function.Bijective (basedClass (G := G) (f s)) ∧ Function.Bijective (basedClass (G := G) s) ∧
      ∀ c : FlatModuli M G,
        basedClass s (pullback f c) = compMap f s (basedClass (f s) c) := by
  refine ⟨basedClass_bijective _, basedClass_bijective _, fun c => ?_⟩
  induction c using Quotient.inductionOn with
  | _ ρ => rfl

/-- Without connectedness the formula still holds at every base point: the holonomy class of the
pull-back at `s` is the holonomy class at `f s` composed with the induced homomorphism. -/
theorem basedClass_pullback (f : C(S, M)) (s : S) (c : FlatModuli M G) :
    basedClass s (pullback f c) = compMap f s (basedClass (f s) c) := by
  induction c using Quotient.inductionOn with
  | _ ρ => rfl

/-! ### The trivial class -/

/-- The pull-back of the trivial transport is the trivial transport. -/
theorem pullback_mk_trivial (f : C(S, M)) :
    pullback f (mk (trivial (FundamentalGroupoid M) G)) =
      mk (trivial (FundamentalGroupoid S) G) :=
  rfl

/-- Gauge transformations vary from point to point: for every function `c : M → G`, the
transport that carries a path from `x` to `y` by `c y * (c x)⁻¹` has the same pull-back as the
trivial transport, although it is not the trivial transport when `c` is not constant along
paths. -/
theorem pullback_mk_coboundary (f : C(S, M)) (c : M → G) :
    pullback f (mk (coboundary fun x : FundamentalGroupoid M => c x.as)) =
      pullback f (mk (trivial (FundamentalGroupoid M) G)) := by
  refine (pullback_mk_eq_iff f _ _).2 ⟨fun s => (c (f s))⁻¹, fun x y γ => ?_⟩
  rw [trivial_map, coboundary_map]
  show (1 : G) = (c (f y.as))⁻¹ * (c (f y.as) * (c (f x.as))⁻¹) * (c (f x.as))⁻¹⁻¹
  group

/-- A constant map pulls every class back to the class of the trivial transport. -/
theorem pullback_const (x : M) (c : FlatModuli M G) :
    pullback (ContinuousMap.const S x) c = mk (trivial (FundamentalGroupoid S) G) := by
  induction c using Quotient.inductionOn with
  | _ ρ =>
    refine Quotient.sound ⟨fun _ => 1, fun y z γ => ?_⟩
    rw [trivial_map]
    show (1 : G) = 1 * (ρ.map ((FundamentalGroupoid.map (ContinuousMap.const S x)).map γ) : G) * 1⁻¹
    rw [FundamentalGroupoid.map_map_const, mul_one, inv_one, mul_one]

/-- A transport whose pull-back has the trivial class takes the value `1` on every class of
loops of `S`. -/
theorem map_loop_eq_one_of_pullback_eq (f : C(S, M)) (ρ : FundamentalGroupoid M ⥤ SingleObj G)
    (h : pullback f (mk ρ) = mk (trivial (FundamentalGroupoid S) G))
    (x : FundamentalGroupoid S) (a : x ⟶ x) :
    (ρ.map ((FundamentalGroupoid.map f).map a) : G) = 1 := by
  obtain ⟨c, hc⟩ := Quotient.exact h
  have h1 := hc x x a
  rw [trivial_map] at h1
  have h2 : (ρ.map ((FundamentalGroupoid.map f).map a) : G) = (c x.as)⁻¹ * 1 * c x.as := by
    rw [h1]
    show _ = (c x.as)⁻¹ * (c x.as * (ρ.map ((FundamentalGroupoid.map f).map a) : G) *
      (c x.as)⁻¹) * c x.as
    group
  rw [h2, mul_one, inv_mul_cancel]

/-- On a simply connected space every flat connection is gauge equivalent to the trivial one: the
moduli space is a point. -/
theorem subsingleton_of_simplyConnected [SimplyConnectedSpace M] :
    Subsingleton (FlatModuli M G) := by
  refine ⟨fun c d => ?_⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  refine (basedClass_bijective (G := G) x).1 ?_
  induction c using Quotient.inductionOn with
  | _ ρ =>
    induction d using Quotient.inductionOn with
    | _ σ =>
      refine congrArg (Quotient.mk _) (MonoidHom.ext fun a => ?_)
      rw [Subsingleton.elim a 1, map_one, map_one]

/-! ### The circle -/

/-- The circle carries a flat connection that is not gauge equivalent to the trivial one, for
every structure group with more than one element: its transport around a loop is not `1`. -/
theorem exists_ne_trivial_circle [Nontrivial G] :
    ∃ c : FlatModuli Circle G,
      pullback (ContinuousMap.id Circle) c ≠ mk (trivial (FundamentalGroupoid Circle) G) := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨ρ, a, ha⟩ := FundamentalGroupoid.exists_map_loop_circle_eq g
  refine ⟨mk ρ, fun h => hg ?_⟩
  have h1 := map_loop_eq_one_of_pullback_eq (ContinuousMap.id Circle) ρ h _ a
  rw [FundamentalGroupoid.map_id] at h1
  exact ha.symm.trans h1

/-- A point of the circle: the pull-back to the moduli space of the point is constant,
although the circle has more than one class. -/
theorem pullback_const_circle [Nontrivial G] :
    (∀ c d : FlatModuli Circle G,
      pullback (ContinuousMap.const PUnit.{1} (1 : Circle)) c =
        pullback (ContinuousMap.const PUnit.{1} (1 : Circle)) d) ∧
      ∃ c d : FlatModuli Circle G, c ≠ d := by
  refine ⟨fun c d => by rw [pullback_const, pullback_const], ?_⟩
  obtain ⟨c, hc⟩ := exists_ne_trivial_circle (G := G)
  exact ⟨c, mk (trivial (FundamentalGroupoid Circle) G), fun h => hc (by rw [pullback_id, h])⟩

/-! ### The solid torus and its boundary torus -/

/-- The closed unit disc of the complex plane. -/
abbrev Disc : Type :=
  Metric.closedBall (0 : ℂ) 1

/-- The closed disc is simply connected. -/
theorem simplyConnectedSpace_disc : SimplyConnectedSpace Disc :=
  have : ContractibleSpace Disc := Metric.contractibleSpace_closedBall zero_le_one
  inferInstance

/-- A point of the unit circle lies in the closed unit disc. -/
theorem coe_circle_mem_disc (z : Circle) : (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff]
  exact (Circle.norm_coe z).le

/-- The inclusion of the unit circle into the closed unit disc. -/
noncomputable def circleInclusion : C(Circle, Disc) :=
  ⟨fun z => ⟨(z : ℂ), coe_circle_mem_disc z⟩, by fun_prop⟩

/-- The inclusion of the boundary torus `S¹ × S¹` into the solid torus `D² × S¹`. -/
noncomputable def torusInclusion : C(Circle × Circle, Disc × Circle) :=
  ⟨fun p => (circleInclusion p.1, p.2), by fun_prop⟩

/-- The meridian circle `S¹ × {1}` of the boundary torus. -/
noncomputable def meridian : C(Circle, Circle × Circle) :=
  ⟨fun z => (z, 1), by fun_prop⟩

/-- The longitude circle `{1} × S¹` of the boundary torus. -/
noncomputable def longitude : C(Circle, Circle × Circle) :=
  ⟨fun z => (1, z), by fun_prop⟩

/-- The meridian bounds a disc of the solid torus: its inclusion factors through the disc
`D² × {1}`. -/
theorem torusInclusion_comp_meridian :
    torusInclusion.comp meridian =
      (⟨fun d => (d, 1), by fun_prop⟩ : C(Disc, Disc × Circle)).comp circleInclusion :=
  rfl

/-- The solid torus: the pull-back along the inclusion of the boundary torus is not surjective.
The flat connection of the torus pulled back from the circle along the first projection has
non-trivial transport around the meridian, which bounds a disc in the solid torus, so it does not
extend. -/
theorem pullback_torusInclusion_not_surjective [Nontrivial G] :
    ¬ Function.Surjective (pullback (G := G) torusInclusion) := by
  intro hsurj
  obtain ⟨c, hc⟩ := exists_ne_trivial_circle (G := G)
  rw [pullback_id] at hc
  obtain ⟨d, hd⟩ := hsurj (pullback (ContinuousMap.fst : C(Circle × Circle, Circle)) c)
  have h1 := congrArg (pullback meridian) hd
  rw [← pullback_comp, ← pullback_comp, torusInclusion_comp_meridian, pullback_comp] at h1
  have h2 : (ContinuousMap.fst : C(Circle × Circle, Circle)).comp meridian =
      ContinuousMap.id Circle := rfl
  rw [h2, pullback_id] at h1
  have := simplyConnectedSpace_disc
  have : Subsingleton (FlatModuli Disc G) := subsingleton_of_simplyConnected
  rw [Subsingleton.elim (pullback _ d) (mk (trivial (FundamentalGroupoid Disc) G)),
    pullback_mk_trivial] at h1
  exact hc h1.symm

/-- The solid torus: the pull-back along the inclusion of the boundary torus is not constant.
The flat connection pulled back from the circle along the second projection has non-trivial
transport around the longitude of the boundary. -/
theorem pullback_torusInclusion_not_const [Nontrivial G] :
    ∃ c d : FlatModuli (Disc × Circle) G,
      pullback torusInclusion c ≠ pullback torusInclusion d := by
  obtain ⟨c, hc⟩ := exists_ne_trivial_circle (G := G)
  rw [pullback_id] at hc
  refine ⟨pullback (ContinuousMap.snd : C(Disc × Circle, Circle)) c,
    mk (trivial (FundamentalGroupoid (Disc × Circle)) G), fun h => hc ?_⟩
  have h1 := congrArg (pullback longitude) h
  rw [← pullback_comp, ← pullback_comp, pullback_mk_trivial, pullback_mk_trivial] at h1
  have h2 : (ContinuousMap.snd : C(Disc × Circle, Circle)).comp (torusInclusion.comp longitude) =
      ContinuousMap.id Circle := rfl
  rwa [h2, pullback_id] at h1

/-! ### The closed ball and its boundary sphere -/

/-- The closed unit ball of Euclidean 3-space. -/
abbrev Ball : Type :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The unit sphere of Euclidean 3-space, the boundary of the closed unit ball. -/
abbrev BallBoundary : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The inclusion of the boundary sphere into the closed ball. -/
noncomputable def sphereInclusion : C(BallBoundary, Ball) :=
  ⟨fun p => ⟨p.1, Metric.sphere_subset_closedBall p.2⟩, by fun_prop⟩

/-- The closed ball: every flat connection on the ball and on its boundary sphere is gauge
equivalent to the trivial one, both moduli spaces are points and the pull-back along the
inclusion of the sphere is the bijection between them. -/
theorem pullback_sphereInclusion :
    Subsingleton (FlatModuli Ball G) ∧ Subsingleton (FlatModuli BallBoundary G) ∧
      Function.Bijective (pullback (G := G) sphereInclusion) := by
  have : ContractibleSpace Ball := Metric.contractibleSpace_closedBall zero_le_one
  have : SimplyConnectedSpace BallBoundary :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have h1 : Subsingleton (FlatModuli Ball G) := subsingleton_of_simplyConnected
  have h2 : Subsingleton (FlatModuli BallBoundary G) := subsingleton_of_simplyConnected
  exact ⟨h1, h2, fun _ _ _ => Subsingleton.elim _ _,
    fun c => ⟨mk (trivial (FundamentalGroupoid Ball) G), Subsingleton.elim _ _⟩⟩

/-! ### Two disjoint circles -/

/-- Two disjoint circles: there are two classes whose pull-backs to the first circle agree and
whose pull-backs to the second circle differ. A class on a disconnected space is not seen from
one base point. -/
theorem exists_pullback_inl_eq_inr_ne [Nontrivial G] :
    ∃ c d : FlatModuli (Circle ⊕ Circle) G,
      pullback (⟨Sum.inl, continuous_inl⟩ : C(Circle, Circle ⊕ Circle)) c =
          pullback (⟨Sum.inl, continuous_inl⟩ : C(Circle, Circle ⊕ Circle)) d ∧
        pullback (⟨Sum.inr, continuous_inr⟩ : C(Circle, Circle ⊕ Circle)) c ≠
          pullback (⟨Sum.inr, continuous_inr⟩ : C(Circle, Circle ⊕ Circle)) d := by
  obtain ⟨w, hw⟩ := exists_ne_trivial_circle (G := G)
  rw [pullback_id] at hw
  let F₁ : C(Circle ⊕ Circle, Circle) := ⟨Sum.elim id id, by fun_prop⟩
  let F₂ : C(Circle ⊕ Circle, Circle) := ⟨Sum.elim id fun _ => 1, by fun_prop⟩
  refine ⟨pullback F₁ w, pullback F₂ w, ?_, ?_⟩
  · rw [← pullback_comp, ← pullback_comp]
    rfl
  · rw [← pullback_comp, ← pullback_comp]
    have h1 : F₁.comp (⟨Sum.inr, continuous_inr⟩ : C(Circle, Circle ⊕ Circle)) =
        ContinuousMap.id Circle := rfl
    have h2 : F₂.comp (⟨Sum.inr, continuous_inr⟩ : C(Circle, Circle ⊕ Circle)) =
        ContinuousMap.const Circle (1 : Circle) := rfl
    rw [h1, h2, pullback_id, pullback_const]
    exact hw

/-! ### The restriction map of a manifold with boundary -/

section Boundary

/-- The inclusion of the boundary of a manifold with boundary. -/
def boundaryInclusion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (X : Type u) [TopologicalSpace X]
    [ChartedSpace H X] : C(I.boundary X, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

/-- The restriction map is the pull-back along the inclusion of the boundary. -/
theorem restriction_eq_pullback :
    restriction (G := G) I = pullback (boundaryInclusion I M) :=
  rfl

/-- Value: the class of a transport `ρ` on `M` goes to the class of the transport that carries a
path of the boundary by `ρ` along the same path, seen in `M`. -/
theorem restriction_mk (ρ : FundamentalGroupoid M ⥤ SingleObj G) :
    restriction I (mk ρ) = mk (FundamentalGroupoid.map (boundaryInclusion I M) ⋙ ρ) :=
  rfl

/-- Gauge transformations vary from point to point: for every function `c : M → G`, the
transport that carries a path from `x` to `y` by `c y * (c x)⁻¹` restricts on the boundary to the
class of the trivial transport. -/
theorem restriction_mk_coboundary (c : M → G) :
    restriction I (mk (coboundary fun x : FundamentalGroupoid M => c x.as)) =
      mk (trivial (FundamentalGroupoid (I.boundary M)) G) :=
  (pullback_mk_coboundary (boundaryInclusion I M) c).trans (pullback_mk_trivial _)

/-- The formula at a base point `s` of the boundary: the holonomy class of the restriction at `s`
is the holonomy class on `M` at `s` composed with the homomorphism `π₁(∂M, s) → π₁(M, s)` that
comes from the inclusion of the boundary. -/
theorem basedClass_restriction (s : I.boundary M) (c : FlatModuli M G) :
    basedClass s (restriction I c) =
      compMap (boundaryInclusion I M) s (basedClass (s : M) c) :=
  basedClass_pullback (boundaryInclusion I M) s c

/-- The connected case with a base point on the boundary: for `M` and `∂M` path-connected the
two moduli spaces are the homomorphisms from the fundamental groups to `G` up to conjugation,
and the restriction map is composition with the homomorphism `π₁(∂M, s) → π₁(M, s)`. -/
theorem restriction_based [PathConnectedSpace M] [PathConnectedSpace (I.boundary M)]
    (s : I.boundary M) :
    Function.Bijective (basedClass (G := G) (s : M)) ∧
      Function.Bijective (basedClass (G := G) s) ∧
      ∀ c : FlatModuli M G, basedClass s (restriction I c) =
        compMap (boundaryInclusion I M) s (basedClass (s : M) c) :=
  pullback_based (boundaryInclusion I M) s

/-- The moduli space of flat connections on the empty space is a point. -/
theorem subsingleton_of_isEmpty {S : Type u} [TopologicalSpace S] [IsEmpty S] :
    Subsingleton (FlatModuli S G) := by
  refine ⟨fun c d => ?_⟩
  induction c using Quotient.inductionOn with
  | _ ρ =>
    induction d using Quotient.inductionOn with
    | _ σ => exact Quotient.sound ⟨fun s => isEmptyElim s, fun x => isEmptyElim x.as⟩

/-- A manifold without boundary: the boundary is empty, its moduli space is a point and all
classes have the same restriction. -/
theorem restriction_eq_of_boundaryless [BoundarylessManifold I M] (c d : FlatModuli M G) :
    restriction I c = restriction I d :=
  subsingleton_of_isEmpty.elim _ _

end Boundary


/-! ### The collar of a manifold without boundary -/

section Collar

open Set Fact.Manifold
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (N : Type u) [TopologicalSpace N] [ChartedSpace H N]
  [BoundarylessManifold I N] (x y : ℝ) [Fact (x < y)]

/-- The boundary of the collar `N × [x, y]` of a manifold `N` without boundary is
`N × {x, y}`. -/
theorem mem_boundary_collar_iff (p : N × Icc x y) :
    p ∈ (I.prod (𝓡∂ 1)).boundary (N × Icc x y) ↔ p.2 = ⊥ ∨ p.2 = ⊤ := by
  rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
  exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

/-- The end `N × {t}` of the collar, for `t` an end point of the interval. -/
def collarEnd (t : Icc x y) (ht : t = ⊥ ∨ t = ⊤) :
    C(N, (I.prod (𝓡∂ 1)).boundary (N × Icc x y)) :=
  ⟨fun n => ⟨(n, t), (mem_boundary_collar_iff I N x y (n, t)).2 ht⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

/-- The point of `[x, y]` at the fraction `t` of the way from `x` to `s`. -/
def collarPoint (t : unitInterval) (s : Icc x y) : Icc x y :=
  ⟨x + t * (s - x), by
    have h0 := t.2.1
    have h1 := t.2.2
    have hx := s.2.1
    have hy := s.2.2
    constructor <;> nlinarith⟩

omit [Fact (x < y)] in
theorem continuous_collarPoint :
    Continuous fun p : unitInterval × Icc x y => collarPoint x y p.1 p.2 :=
  Continuous.subtype_mk (by fun_prop) _

variable {N x y}

/-- A flat connection on the collar is the pull-back, along the projection to `N`, of its
restriction to the lower end `N × {x}` of the boundary. -/
theorem pullback_fst_pullback_collarEnd_restriction (c : FlatModuli (N × Icc x y) G) :
    pullback (ContinuousMap.fst : C(N × Icc x y, N))
      (pullback (collarEnd I N x y ⊥ (Or.inl rfl)) (restriction (I.prod (𝓡∂ 1)) c)) = c := by
  rw [restriction_eq_pullback, ← pullback_comp, ← pullback_comp]
  have h : ((boundaryInclusion (I.prod (𝓡∂ 1)) (N × Icc x y)).comp
      ((collarEnd I N x y ⊥ (Or.inl rfl)).comp
        (ContinuousMap.fst : C(N × Icc x y, N)))).Homotopic (ContinuousMap.id (N × Icc x y)) :=
    ⟨{ toFun := fun p => (p.2.1, collarPoint x y p.1 p.2.2)
       continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
         ((continuous_collarPoint x y).comp
           (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
       map_zero_left := fun p => Prod.ext rfl (Subtype.ext (by simp [collarPoint, boundaryInclusion,
         collarEnd, Set.Icc.coe_bot]))
       map_one_left := fun p => Prod.ext rfl (Subtype.ext (by simp [collarPoint])) }⟩
  rw [pullback_eq_of_homotopic h, pullback_id]

/-- The restriction map of the collar is injective: a flat connection on `N × [x, y]` is
determined by its restriction to the boundary. -/
theorem restriction_collar_injective :
    Function.Injective
      (restriction (G := G) (I.prod (𝓡∂ 1)) : FlatModuli (N × Icc x y) G → _) :=
  Function.LeftInverse.injective
    (g := fun d => pullback (ContinuousMap.fst : C(N × Icc x y, N))
      (pullback (collarEnd I N x y ⊥ (Or.inl rfl)) d))
    (pullback_fst_pullback_collarEnd_restriction I)

/-- The restriction of a flat connection on the collar is the same on the two ends `N × {x}` and
`N × {y}` of the boundary. -/
theorem pullback_collarEnd_restriction_eq (c : FlatModuli (N × Icc x y) G) :
    pullback (collarEnd I N x y ⊥ (Or.inl rfl)) (restriction (I.prod (𝓡∂ 1)) c) =
      pullback (collarEnd I N x y ⊤ (Or.inr rfl)) (restriction (I.prod (𝓡∂ 1)) c) := by
  rw [restriction_eq_pullback, ← pullback_comp, ← pullback_comp]
  have h : ((boundaryInclusion (I.prod (𝓡∂ 1)) (N × Icc x y)).comp
      (collarEnd I N x y ⊥ (Or.inl rfl))).Homotopic
        ((boundaryInclusion (I.prod (𝓡∂ 1)) (N × Icc x y)).comp
          (collarEnd I N x y ⊤ (Or.inr rfl))) :=
    ⟨{ toFun := fun p => (p.2, collarPoint x y p.1 ⊤)
       continuous_toFun := continuous_snd.prodMk
         ((continuous_collarPoint x y).comp (continuous_fst.prodMk continuous_const))
       map_zero_left := fun p => Prod.ext rfl (Subtype.ext (by simp [collarPoint, boundaryInclusion,
         collarEnd, Set.Icc.coe_bot]))
       map_one_left := fun p => Prod.ext rfl (Subtype.ext (by simp [collarPoint, boundaryInclusion,
         collarEnd, Set.Icc.coe_top])) }⟩
  rw [pullback_eq_of_homotopic h]

open scoped Classical in
/-- The map from the boundary `N × {x, y}` of the collar to `N` that is the projection on
the lower end `N × {x}` and is constant on the upper end `N × {y}`. -/
noncomputable def collarLower (n₀ : N) : C((I.prod (𝓡∂ 1)).boundary (N × Icc x y), N) :=
  ⟨fun b => if b.1.2 = ⊥ then b.1.1 else n₀, by
    have hc : Continuous fun b : (I.prod (𝓡∂ 1)).boundary (N × Icc x y) => b.1.2 := by fun_prop
    have hclopen : IsClopen {b : (I.prod (𝓡∂ 1)).boundary (N × Icc x y) | b.1.2 = ⊥} := by
      refine ⟨isClosed_eq hc continuous_const, ?_⟩
      have h2 : {b : (I.prod (𝓡∂ 1)).boundary (N × Icc x y) | b.1.2 = ⊥}ᶜ =
          {b | b.1.2 = ⊤} := by
        ext b
        have hb := (mem_boundary_collar_iff I N x y b.1).1 b.2
        have hne : (⊤ : Icc x y) ≠ ⊥ := fun h =>
          (Fact.out : x < y).ne' (congrArg Subtype.val h)
        constructor
        · intro h
          exact hb.resolve_left h
        · intro h h'
          exact hne (h.symm.trans h')
      rw [← isClosed_compl_iff, h2]
      exact isClosed_eq hc continuous_const
    refine Continuous.if (fun b hb => ?_) (by fun_prop) continuous_const
    rw [hclopen.frontier_eq] at hb
    exact hb.elim⟩

/-- The restriction map of the collar is not surjective when `N` carries a flat connection that
is not gauge equivalent to the trivial one: the flat connection on the boundary that is this one
on the lower end and trivial on the upper end does not extend, since an extension has the same
class on the two ends. -/
theorem restriction_collar_not_surjective (n₀ : N) {c : FlatModuli N G}
    (hc : c ≠ mk (trivial (FundamentalGroupoid N) G)) :
    ¬ Function.Surjective
      (restriction (G := G) (I.prod (𝓡∂ 1)) : FlatModuli (N × Icc x y) G → _) := by
  intro hsurj
  obtain ⟨e, he⟩ := hsurj (pullback (collarLower I n₀) c)
  have h := pullback_collarEnd_restriction_eq I e
  rw [he, ← pullback_comp, ← pullback_comp] at h
  have hne : (⊤ : Icc x y) ≠ ⊥ := fun h => (Fact.out : x < y).ne' (congrArg Subtype.val h)
  have h1 : (collarLower I n₀).comp (collarEnd I N x y ⊥ (Or.inl rfl)) = ContinuousMap.id N :=
    ContinuousMap.ext fun n => if_pos rfl
  have h2 : (collarLower I n₀).comp (collarEnd I N x y ⊤ (Or.inr rfl)) =
      ContinuousMap.const N n₀ :=
    ContinuousMap.ext fun n => if_neg hne
  rw [h1, h2, pullback_id, pullback_const] at h
  exact hc h

end Collar

/-! ### The thickened torus -/

section ThickenedTorus

open Set Fact.Manifold
open scoped Manifold

/-- The thickened torus `T² × [x, y]`, a compact 3-manifold whose boundary is two copies of the
torus: the restriction map is injective, it is not surjective and it is not constant. -/
theorem restriction_thickenedTorus (x y : ℝ) [Fact (x < y)] [Nontrivial G] :
    CompactSpace ((Circle × Circle) × Icc x y) ∧
      Function.Injective (restriction (G := G) (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) :
        FlatModuli ((Circle × Circle) × Icc x y) G → _) ∧
      ¬ Function.Surjective (restriction (G := G) (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) :
        FlatModuli ((Circle × Circle) × Icc x y) G → _) ∧
      ∃ c d : FlatModuli ((Circle × Circle) × Icc x y) G,
        restriction (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) c ≠
          restriction (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) d := by
  obtain ⟨w, hw⟩ := exists_ne_trivial_circle (G := G)
  rw [pullback_id] at hw
  have hc₁ : pullback (ContinuousMap.fst : C(Circle × Circle, Circle)) w ≠
      mk (trivial (FundamentalGroupoid (Circle × Circle)) G) := fun h => hw (by
    have h1 := congrArg (pullback meridian) h
    rw [← pullback_comp, pullback_mk_trivial] at h1
    have h2 : (ContinuousMap.fst : C(Circle × Circle, Circle)).comp meridian =
        ContinuousMap.id Circle := rfl
    rwa [h2, pullback_id] at h1)
  refine ⟨inferInstance, restriction_collar_injective _,
    restriction_collar_not_surjective _ (1, 1) hc₁,
    pullback (ContinuousMap.fst : C((Circle × Circle) × Icc x y, Circle × Circle))
      (pullback (ContinuousMap.fst : C(Circle × Circle, Circle)) w),
    mk (trivial (FundamentalGroupoid ((Circle × Circle) × Icc x y)) G), fun h => hc₁ ?_⟩
  have h1 := congrArg (pullback ((boundaryInclusion (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1))
    ((Circle × Circle) × Icc x y)).comp (collarEnd ((𝓡 1).prod (𝓡 1)) (Circle × Circle) x y ⊥
      (Or.inl rfl)))) (restriction_collar_injective _ h)
  rw [← pullback_comp, pullback_mk_trivial] at h1
  have h2 : (ContinuousMap.fst : C((Circle × Circle) × Icc x y, Circle × Circle)).comp
      ((boundaryInclusion (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × Icc x y)).comp
        (collarEnd ((𝓡 1).prod (𝓡 1)) (Circle × Circle) x y ⊥ (Or.inl rfl))) =
      ContinuousMap.id (Circle × Circle) := rfl
  rwa [h2, pullback_id] at h1

end ThickenedTorus

end FlatRestrictionSanity

end ChernSimons
