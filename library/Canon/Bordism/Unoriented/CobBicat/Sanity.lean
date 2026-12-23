/-
Tests of the constructed bordism bicategory.
-/
import Canon.Bordism.Unoriented.Category
import Canon.Bordism.Unoriented.Category.Sanity
import Canon.Bordism.Unoriented.CobBicat
import Canon.Bordism.Unoriented.Forget
import Canon.Bordism.Unoriented.TwoClass.Sanity
import Canon.Bordism.Unoriented.TwoSum
import Canon.Bordism.Unoriented.Witnesses.Elbow
import Canon.Bordism.Unoriented.Witnesses.Interval
import Canon.Bordism.Unoriented.Witnesses.SwapCylinder
import Canon.Bordism.Unoriented.Witnesses.ThreePoints
import Canon.Bordism.Unoriented.Witnesses.TwoIntervals
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Unoriented.Category
import Canon.Lemmas.Bordism.Unoriented.Cylinder
import Canon.Lemmas.Bordism.Unoriented.Equiv
import Canon.Lemmas.Bordism.Unoriented.GluingCongr
import Canon.Lemmas.Bordism.Unoriented.GluingUnique
import Canon.Lemmas.Bordism.Unoriented.ThreeSpheres
import Canon.Lemmas.Bordism.Unoriented.TwoAddClosed
import Canon.Lemmas.Bordism.Unoriented.TwoCornerCollarUnique
import Canon.Lemmas.Manifold.CircleTimesSphere

/-!
# Tests of the bordism bicategory

The 1-morphisms.  They are bordisms and not classes of bordisms: the interval and the interval
with a squeezed collar are two different 1-morphisms of the point, and they are isomorphic.  The
bordisms equivalent to the composite of two 1-morphisms are exactly the gluings of the two
bordisms; so the classes of the 1-morphisms compose as in the bordism category, where the
identities are units.  The space of a composite is the union of the two bordisms along the
common object: maps out of the two which agree there come from one map out of it, it is
connected when the two are and the object has a point, and never when both have points and the
object has none.  Two intervals compose to an interval, and two crossed pairs of intervals to the
straight pair.  Failure: the identity composed with the crossed pair of intervals is not the
straight pair.  The identity of an object is a product with a segment; the identity of the empty
object has no point, and a sphere is an endomorphism of the empty object which is not the
identity.

The 2-morphisms.  Each is the class of a bordism between bordisms, and the class of a bordism is
the identity exactly when the bordism is equivalent to the cylinder.  Two bordisms have one
class as soon as they are diffeomorphic compatibly with the identifications of their four faces:
the collars which a bordism carries do not show in its class.  The vertical composite of
the classes of two bordisms is the class of every vertical gluing of them, whatever the
identification of two stacked segments with one.  The horizontal composite, formed from the two
whiskerings, is the class of every horizontal gluing of two representatives, and a whiskering
is the horizontal composite with an identity.  A bordism and the same bordism with the
identifications of its sides replaced by pseudo-isotopic ones are one 2-morphism (Lemma 3.11 of
the source).  Isomorphic bordisms are isomorphic 1-morphisms,
by the class of a mapping cylinder; the classes of automorphisms of a bordism compose as the
automorphisms do, the first one below, and those of the permutations of three spheres do not
commute.  The endomorphisms of the identity of the empty object are closed manifolds, composed
by disjoint union.  Failure: some 2-morphism from a 1-morphism to itself is
not the identity, and some 2-morphism has no inverse, also after whiskering with an identity on
either side.  A 1-morphism with a point is not isomorphic to one without points, so a sphere,
as an endomorphism of the empty object, has no inverse even up to 2-morphisms.

The constraints.  The associator is the class of the mapping cylinder of every isomorphism
between the two bracketings which respects the three pieces, and there is one.  The unitors are
the classes of the mapping cylinders of all the squeezes; over an empty object the squeezes are
the inverses of the inclusion of the bordism, and such an inverse followed by the exchange of
two copies of a sphere is no squeeze.

Dimension two.  The objects are finite sets of points, the identity of the point is an
interval, and the identity 2-morphism of this identity is the class of a square.
-/

namespace Unoriented.CobBicat.Sanity

open CategoryTheory Bicategory
open Unoriented.BordismB Unoriented.BordismB.TwoBordism
open scoped Manifold ContDiff

variable {m : ℕ}

/-- A closed manifold of dimension `m`, as an object of the bordism bicategory. -/
abbrev obj (M : ClosedManifold m) : CobBicat m :=
  M

/-- The 2-morphism which a bordism between bordisms represents: its class. -/
abbrev mk₂ {X Y : CobBicat m} {f g : X ⟶ Y} (W : TwoBordism f g) : f ⟶ g :=
  Class.mk W

/-- The invertible 2-morphism of an isomorphism of bordisms: the class of its mapping cylinder,
with the class of the mapping cylinder of the inverse isomorphism as its inverse. -/
noncomputable def isoOfDiffeo {X Y : CobBicat m} {f g : X ⟶ Y} (p : CollarDiffeo f g) : f ≅ g :=
  ⟨Class.ofDiffeo p, Class.ofDiffeo p.symm, Class.vcomp_ofDiffeo_symm p,
    Class.vcomp_ofDiffeo_symm' p⟩

/-! ### The 1-morphisms -/

/-- A bordism from `X` to `Z` is equivalent to the composite `f ≫ g` exactly when it is a
gluing of `f` and `g` along `Y`: the composite is the gluing, `f` first, and nothing else is
asked of it. -/
theorem equiv_comp_iff {X Y Z : CobBicat m} (f : X ⟶ Y) (g : Y ⟶ Z) (W : BordismB X Z) :
    W.Equiv (f ≫ g) ↔
      ∃ (j₁ : BordismB.carrier f → W.carrier) (j₂ : BordismB.carrier g → W.carrier),
        IsGluing f g W j₁ j₂ := by
  have key : ∀ {M N P : ClosedManifold m} (f : BordismB M N) (g : BordismB N P)
      (W : BordismB M P), W.Equiv (glue f g) ↔
        ∃ (j₁ : f.carrier → W.carrier) (j₂ : g.carrier → W.carrier), IsGluing f g W j₁ j₂ := by
    intro M N P f g W
    rw [← Hom.mk_comp_mk_eq_mk_iff, Hom.mk_comp_mk, Hom.mk_eq_mk_iff]
    exact ⟨fun h => ((equiv_equivalence M P).symm h), fun h => ((equiv_equivalence M P).symm h)⟩
  exact key f g W

/-- The classes of the 1-morphisms compose as in the bordism category, and the classes of the
identities are its identities. -/
theorem mk_comp_and_mk_id {X Y Z : CobBicat m} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.mk (f ≫ g) = (Hom.mk f).comp (Hom.mk g) ∧ (Hom.mk (𝟙 X ≫ f)) = Hom.mk f ∧
      Hom.mk (f ≫ 𝟙 Y) = Hom.mk f :=
  ⟨(Hom.mk_comp_mk f g).symm, (Hom.mk_comp_mk (cylinder X) f).symm.trans (Hom.id_comp _),
    (Hom.mk_comp_mk f (cylinder Y)).symm.trans (Hom.comp_id _)⟩

/-- The space of the composite is the union of the two bordisms along the common object: two
continuous maps out of the two bordisms which agree on the common object come from exactly one
continuous map out of the composite. -/
theorem existsUnique_continuous_comp {X Y Z : CobBicat m} (f : X ⟶ Y) (g : Y ⟶ Z) {T : Type*}
    [TopologicalSpace T] {φ : BordismB.carrier f → T} {ψ : BordismB.carrier g → T}
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (hφψ : ∀ y, φ (BordismB.outCollar f (Manifold.halfLineMk 0, y)) =
      ψ (BordismB.inCollar g (Manifold.halfLineMk 0, y))) :
    ∃! χ : BordismB.carrier (f ≫ g) → T,
      Continuous χ ∧ (∀ w, χ (glueInl f g w) = φ w) ∧ ∀ w, χ (glueInr f g w) = ψ w := by
  have h := isGluing_glue f g
  refine ⟨h.desc φ ψ, ⟨h.continuous_desc hφψ hφ hψ, h.desc_left φ ψ, h.desc_right hφψ⟩, ?_⟩
  rintro χ ⟨-, hχ₁, hχ₂⟩
  funext x
  rcases h.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [hχ₁, h.desc_left]
  · rw [hχ₂, h.desc_right hφψ]

/-- The composite of two connected bordisms along an object which has a point is connected. -/
theorem connectedSpace_comp {X Y Z : CobBicat m} (f : X ⟶ Y) (g : Y ⟶ Z)
    [ConnectedSpace (BordismB.carrier f)] [ConnectedSpace (BordismB.carrier g)]
    [Nonempty (ClosedManifold.carrier Y)] : ConnectedSpace (BordismB.carrier (f ≫ g)) := by
  obtain ⟨y⟩ := ‹Nonempty (ClosedManifold.carrier Y)›
  have h := isGluing_glue f g
  have hu : IsPreconnected (Set.range (glueInl f g) ∪ Set.range (glueInr f g)) :=
    (isPreconnected_range h.continuous_left).union' ⟨_, ⟨_, rfl⟩, ⟨_, (h.seam y).symm⟩⟩
      (isPreconnected_range h.continuous_right)
  exact { isPreconnected_univ := h.range_union ▸ hu
          toNonempty := ⟨glueInl f g (BordismB.outCollar f (Manifold.halfLineMk 0, y))⟩ }

/-- The composite of two bordisms which have points along the empty object is not connected:
nothing is glued, and the two bordisms are disjoint closed pieces of it. -/
theorem not_connectedSpace_comp_of_isEmpty {X Y Z : CobBicat m} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsEmpty (ClosedManifold.carrier Y)] [Nonempty (BordismB.carrier f)]
    [Nonempty (BordismB.carrier g)] : ¬ ConnectedSpace (BordismB.carrier (f ≫ g)) := by
  intro hconn
  have h := isGluing_glue f g
  obtain ⟨x, -, ⟨w₁, rfl⟩, w₂, hw⟩ := isPreconnected_closed_iff.1
    (isPreconnected_univ (α := BordismB.carrier (glue f g))) _ _
    (isCompact_range h.continuous_left).isClosed (isCompact_range h.continuous_right).isClosed
    h.range_union.ge ⟨glueInl f g (Classical.arbitrary _), trivial, Set.mem_range_self _⟩
    ⟨glueInr f g (Classical.arbitrary _), trivial, Set.mem_range_self _⟩
  obtain ⟨y, -⟩ := (h.eq_iff w₁ w₂).1 hw.symm
  exact isEmptyElim y

/-- Two intervals compose to an interval: the composite of the interval with itself is
equivalent to the interval, and its space is connected. -/
theorem comp_interval_interval (f : obj point ⟶ obj point) (hf : f = interval) :
    BordismB.Equiv (f ≫ f) interval ∧ ConnectedSpace (BordismB.carrier (f ≫ f)) := by
  subst hf
  have hsub : Subsingleton point.carrier :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  have hcyl : interval.Equiv (cylinder point) := by
    refine equiv_cylinder_of_diffeomorph interval
      { toFun := fun z => (z, (0 : EuclideanSpace ℝ (Fin 0)))
        invFun := fun p => p.1
        left_inv := fun _ => rfl
        right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
        contMDiff_toFun := contMDiff_id.prodMk contMDiff_const
        contMDiff_invFun := contMDiff_fst } (fun p => ?_) (fun p => ?_)
    · exact Prod.ext rfl (Subsingleton.elim _ _)
    · exact Prod.ext rfl (Subsingleton.elim _ _)
  have : ConnectedSpace interval.carrier := inferInstanceAs (ConnectedSpace (Set.Icc (0 : ℝ) 1))
  have : Nonempty point.carrier := ⟨default⟩
  exact ⟨((isGluing_glue interval interval).equiv_of_equiv
      (isGluing_glue interval (cylinder point)) (BordismB.Equiv.refl interval) hcyl).trans
      (isGluing_glue interval (cylinder point)).equiv_of_cylinder_right,
    connectedSpace_comp (X := obj point) (Y := obj point) (Z := obj point) interval interval⟩

/-- Failure: the identity of two points composed with the crossed pair of intervals is
equivalent to the crossed pair, and not to the straight pair of intervals. -/
theorem comp_crossedIntervals (f : obj twoPoints ⟶ obj twoPoints) (hf : f = crossedIntervals) :
    BordismB.Equiv (𝟙 (obj twoPoints) ≫ f) crossedIntervals ∧
      ¬ BordismB.Equiv (𝟙 (obj twoPoints) ≫ f) twoIntervals := by
  subst hf
  exact ⟨(isGluing_glue (cylinder twoPoints) crossedIntervals).equiv_of_cylinder_left, fun h =>
    not_equiv_twoIntervals_crossedIntervals
      (BordismB.Equiv.trans (BordismB.Equiv.symm h)
        (isGluing_glue (cylinder twoPoints) crossedIntervals).equiv_of_cylinder_left)⟩

/-- Two crossings cancel: the crossed pair of intervals composed with itself is equivalent to the
straight pair of intervals, and not to the crossed pair.  So the two bordisms are glued along the
identity of the two points between them, and not along their exchange. -/
theorem comp_crossedIntervals_self (f : obj twoPoints ⟶ obj twoPoints)
    (hf : f = crossedIntervals) :
    BordismB.Equiv (f ≫ f) twoIntervals ∧ ¬ BordismB.Equiv (f ≫ f) crossedIntervals := by
  subst hf
  have e : BordismB.Equiv (glue crossedIntervals crossedIntervals) twoIntervals :=
    Hom.mk_eq_mk_iff.1 ((Hom.mk_comp_mk _ _).symm.trans
      (CategorySanity.mk_crossedIntervals_comp_self.trans
        CategorySanity.mk_twoIntervals_eq_id.symm))
  exact ⟨e, fun h => not_equiv_twoIntervals_crossedIntervals (e.symm.trans h)⟩

/-- An arc glued at both of its end points to another arc closes up: the composite of the two
elbows, from the empty manifold through two points back to it, is connected, has no boundary and
is not an interval. -/
theorem comp_coelbow_elbow (f : obj (ClosedManifold.empty 0) ⟶ obj (point.sum point))
    (g : obj (point.sum point) ⟶ obj (ClosedManifold.empty 0)) (hf : f = coelbow)
    (hg : g = elbow) :
    ConnectedSpace (BordismB.carrier (f ≫ g)) ∧
      (𝓡∂ (0 + 1)).boundary (BordismB.carrier (f ≫ g)) = ∅ ∧
      IsEmpty (BordismB.carrier (f ≫ g) ≃ₜ Set.Icc (0 : ℝ) 1) := by
  subst hf hg
  have : ConnectedSpace (BordismB.carrier coelbow) :=
    inferInstanceAs (ConnectedSpace (Set.Icc (0 : ℝ) 1))
  have : ConnectedSpace (BordismB.carrier elbow) :=
    inferInstanceAs (ConnectedSpace (Set.Icc (0 : ℝ) 1))
  have hpt : Nonempty (point.sum point).carrier :=
    ⟨Sum.inl (0 : EuclideanSpace ℝ (Fin 0))⟩
  have : Nonempty (ClosedManifold.carrier (obj (point.sum point))) := hpt
  refine ⟨connectedSpace_comp (X := obj (ClosedManifold.empty 0))
    (Y := obj (point.sum point)) (Z := obj (ClosedManifold.empty 0)) coelbow elbow, ?_, ⟨fun e => ?_⟩⟩
  · exact (BordismB.boundary_eq (glue coelbow elbow)).trans
      (Set.union_empty_iff.2
        ⟨Set.eq_empty_iff_forall_notMem.2 fun _ ⟨q, _, _⟩ => isEmptyElim q.2,
          Set.eq_empty_iff_forall_notMem.2 fun _ ⟨q, _, _⟩ => isEmptyElim q.2⟩)
  · let l := fun w => e (glueInl coelbow elbow w)
    let r := fun w => e (glueInr coelbow elbow w)
    have h := isGluing_glue coelbow elbow
    let seam : (point.sum point).carrier → Set.Icc (0 : ℝ) 1 := fun y =>
      l (coelbow.outCollar (Manifold.halfLineMk 0, y))
    have hsub : Set.range l ∩ Set.range r = Set.range seam := by
      ext z
      constructor
      · rintro ⟨⟨w₁, rfl⟩, w₂, hw⟩
        obtain ⟨y, rfl, -⟩ := (h.eq_iff w₁ w₂).1 (e.injective hw).symm
        exact ⟨y, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨⟨_, rfl⟩, _, congrArg e (h.seam y).symm⟩
    have hconn : _root_.IsPreconnected (Set.range seam) := by
      rw [← hsub]
      exact isPreconnected_iff_ordConnected.2
        ((isPreconnected_range (e.continuous.comp h.continuous_left)).ordConnected.inter
          (isPreconnected_range (e.continuous.comp h.continuous_right)).ordConnected)
    have hfin : Finite (point.sum point).carrier :=
      inferInstanceAs (Finite (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)))
    have hsing : (Set.range seam).Subsingleton :=
      (Set.finite_range seam).countable.isTotallyDisconnected _ subset_rfl hconn
    have hinj : Function.Injective seam := fun a b hab =>
      (Prod.ext_iff.1 (coelbow.injective_outCollar
        (injective_glueInl coelbow elbow (e.injective hab)))).2
    exact Sum.inl_ne_inr (hinj (hsing ⟨Sum.inl (0 : EuclideanSpace ℝ (Fin 0)), rfl⟩
      ⟨Sum.inr (0 : EuclideanSpace ℝ (Fin 0)), rfl⟩))

/-- The identity of an object is a product with a segment. -/
theorem nonempty_homeomorph_id (M : ClosedManifold m) :
    Nonempty (BordismB.carrier (M := M) (N := M) (𝟙 (obj M)) ≃ₜ Set.Icc (0 : ℝ) 1 × M.carrier) :=
  ⟨(cylinderDiffeomorph M).toHomeomorph⟩

/-- The empty manifold is an object, and its identity has no point. -/
theorem exists_isEmpty_id (m : ℕ) : ∃ X : CobBicat m, IsEmpty (BordismB.carrier (𝟙 X)) :=
  ⟨ClosedManifold.empty m, ⟨fun w =>
    isEmptyElim (cylinderDiffeomorph (ClosedManifold.empty m) w).2⟩⟩

/-- A sphere is an endomorphism of the empty object which is not the identity. -/
theorem exists_hom_ne_id (m : ℕ) :
    ∃ f : obj (ClosedManifold.empty m) ⟶ obj (ClosedManifold.empty m), f ≠ 𝟙 _ := by
  have hne : Nonempty (_root_.BordismB.sphere m).forget.carrier :=
    _root_.BordismB.nonempty_sphere_carrier m
  have key : ∀ W : BordismB (ClosedManifold.empty m) (ClosedManifold.empty m),
      Nonempty W.carrier → W ≠ cylinder (ClosedManifold.empty m) := by
    rintro W ⟨w⟩ rfl
    exact isEmptyElim (cylinderDiffeomorph (ClosedManifold.empty m) w).2
  exact ⟨(_root_.BordismB.sphere m).forget, key _ hne⟩

/-- Equivalent bordisms are isomorphic 1-morphisms. -/
theorem nonempty_iso_of_equiv {X Y : CobBicat m} {f g : X ⟶ Y} (h : BordismB.Equiv f g) :
    Nonempty (f ≅ g) := by
  obtain ⟨ψ, hin, hout⟩ := h
  exact ⟨isoOfDiffeo ⟨ψ, hin, hout⟩⟩

/-- The 1-morphisms are bordisms, not classes of bordisms: the interval and the interval with a
squeezed collar are two different 1-morphisms of the point, and they are isomorphic. -/
theorem exists_ne_and_iso :
    ∃ f g : obj point ⟶ obj point, f ≠ g ∧ Nonempty (f ≅ g) := by
  refine ⟨interval, squeezedInterval, fun h => ?_, nonempty_iso_of_equiv
    interval_equiv_squeezedInterval⟩
  have key : ∀ W : BordismB point point, interval = W →
      ∃ χ : interval.carrier → W.carrier, Continuous χ ∧
        (∀ p, χ (interval.inCollar p) = W.inCollar p) ∧
        ∀ q, χ (interval.outCollar q) = W.outCollar q := by
    rintro W rfl
    exact ⟨id, continuous_id, fun _ => rfl, fun _ => rfl⟩
  exact not_exists_continuous_interval_squeezedInterval (key _ h)

/-- Composition follows the arrow of time: the cylinders of the exchange of the first two of three
points and of the exchange of the last two compose to the cylinder of the first followed by the
second, and not to that of the other order. -/
theorem comp_swapFirst_swapLast :
    ∀ f g : obj threePoints ⟶ obj threePoints, f = BordismB.ofDiffeo swapFirst →
      g = BordismB.ofDiffeo swapLast →
      BordismB.Equiv (f ≫ g) (BordismB.ofDiffeo (swapFirst.trans swapLast)) ∧
        ¬ BordismB.Equiv (f ≫ g) (BordismB.ofDiffeo (swapLast.trans swapFirst)) := by
  rintro f g rfl rfl
  have e := Hom.mk_comp_mk (BordismB.ofDiffeo swapFirst) (BordismB.ofDiffeo swapLast)
  exact ⟨Hom.mk_eq_mk_iff.1
      (e.symm.trans (Hom.mk_ofDiffeo_comp_mk_ofDiffeo_eq swapFirst swapLast)),
    fun h => CategorySanity.mk_swapFirst_comp_mk_swapLast_ne (e.trans (Hom.mk_eq_mk h))⟩

/-! ### The 2-morphisms -/

/-- Every 2-morphism is the class of a bordism between bordisms: a property of the 2-morphisms
from `f` to `g` holds as soon as it holds for the classes of the bordisms from `f` to `g`. -/
theorem forall_hom₂_iff {X Y : CobBicat m} {f g : X ⟶ Y} (P : (f ⟶ g) → Prop) :
    (∀ η, P η) ↔ ∀ W : TwoBordism f g, P (mk₂ W) :=
  ⟨fun h W => h _, fun h η => by
    obtain ⟨W, rfl⟩ := Class.exists_rep (S := f) (T := g) η
    exact h W⟩

/-- The class of a bordism from `f` to itself is the identity 2-morphism exactly when the
bordism is equivalent to the cylinder over `f`. -/
theorem mk_eq_id_iff {X Y : CobBicat m} {f : X ⟶ Y} (W : TwoBordism f f) :
    mk₂ W = 𝟙 f ↔ W.Equiv (TwoBordism.cylinder f) :=
  Class.mk_eq_mk_iff

/-- The choice of collars is harmless: two bordisms from `f` to `g` are the same 2-morphism
exactly when a diffeomorphism between them is compatible with the identifications of the four
faces, whatever it does to the collars.  So the 2-morphisms are the classes of the source, of
diffeomorphism relative to the boundary. -/
theorem mk_eq_mk_iff_exists_faces {X Y : CobBicat m} {f g : X ⟶ Y} {W W' : TwoBordism f g} :
    mk₂ W = mk₂ W' ↔
      ∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier,
        (∀ p : BordismB.carrier f, ψ (W.sourceCollar (Manifold.halfLineMk 0, p)) =
          W'.sourceCollar (Manifold.halfLineMk 0, p)) ∧
        (∀ q : BordismB.carrier g, ψ (W.targetCollar (Manifold.halfLineMk 0, q)) =
          W'.targetCollar (Manifold.halfLineMk 0, q)) ∧
        (∀ c : (BordismB.cylinder X).carrier, ψ (W.inCollar (Manifold.halfLineMk 0, c)) =
          W'.inCollar (Manifold.halfLineMk 0, c)) ∧
        ∀ c : (BordismB.cylinder Y).carrier, ψ (W.outCollar (Manifold.halfLineMk 0, c)) =
          W'.outCollar (Manifold.halfLineMk 0, c) :=
  Class.mk_eq_mk_iff.trans TwoBordism.equiv_iff_exists_faces

/-- Lemma 3.11 of the source, for the 2-morphisms: if `W'` is `W` with the identifications of its
two sides run through maps `φ` and `χ` of the cylinders over `X` and over `Y` which are
pseudo-isotopic to the identity relative to the ends, then `W` and `W'` are the same
2-morphism. -/
theorem mk_eq_mk_of_isPseudoIsotopicToId {X Y : CobBicat m} {f g : X ⟶ Y}
    {W W' : TwoBordism f g}
    (ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier)
    {φ : (BordismB.cylinder X).carrier → (BordismB.cylinder X).carrier}
    {χ : (BordismB.cylinder Y).carrier → (BordismB.cylinder Y).carrier}
    (hψ : TwoClassSanity.IsSideChange ψ φ χ) (hφ : TwoClassSanity.IsPseudoIsotopicToId X φ)
    (hχ : TwoClassSanity.IsPseudoIsotopicToId Y χ) : mk₂ W = mk₂ W' :=
  TwoClassSanity.mk_eq_mk_of_isPseudoIsotopicToId ψ hψ hφ hχ

/-- The vertical composite of the classes of two bordisms is the class of every vertical gluing
of the two bordisms, whatever the identification of two stacked segments with one. -/
theorem mk_comp_mk_eq_of_isVGluing {X Y : CobBicat m} {f g h : X ⟶ Y} {W₁ : TwoBordism f g}
    {W₂ : TwoBordism g h} {V : TwoBordism f h} {k₁ k₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1}
    {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
    (hV : IsVGluing k₁ k₂ W₁ W₂ V j₁ j₂) :
    mk₂ W₁ ≫ mk₂ W₂ = mk₂ V :=
  (Class.IsVComp.eq_vcomp ⟨W₁, W₂, V, j₁, j₂, rfl, rfl, rfl, hV⟩).symm

/-- The vertical composition is determined by the gluings: for every identification `k₁`, `k₂`
of two stacked segments with one, the composite `η ≫ θ` is the only vertical composite of `η`
and `θ`. -/
theorem isVComp_iff {X Y : CobBicat m} {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h) (c : f ⟶ h)
    {k₁ k₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1}
    (hX : IsGluing (cylinder X) (cylinder X) (cylinder X) (cylinderMap X k₁) (cylinderMap X k₂))
    (hY : IsGluing (cylinder Y) (cylinder Y) (cylinder Y) (cylinderMap Y k₁)
      (cylinderMap Y k₂)) :
    Class.IsVComp k₁ k₂ η θ c ↔ c = η ≫ θ :=
  ⟨fun H => H.eq_vcomp, fun e => e ▸ (Class.isVComp_vcomp η θ).of_segments hX hY⟩

/-- One identification of two stacked segments with one serves for all vertical composites. -/
theorem exists_segments_isVComp_comp :
    ∃ k₁ k₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
      ∀ {m : ℕ} {X Y : CobBicat m} {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h),
        Class.IsVComp k₁ k₂ η θ (η ≫ θ) :=
  ⟨stdLower, stdUpper, fun η θ => Class.isVComp_vcomp η θ⟩

/-- The horizontal composition is determined by the gluings: the composite of the two
whiskerings `η ▷ g` and `f' ◁ θ` is the only horizontal composite of `η` and `θ`, for the
presentations of `f ≫ g` and `f' ≫ g'` as gluings. -/
theorem isHComp_iff {X Y Z : CobBicat m} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (η : f ⟶ f')
    (θ : g ⟶ g') (c : f ≫ g ⟶ f' ≫ g') :
    Class.IsHComp (glueL f g) (glueR f g) (glueL f' g') (glueR f' g') η θ c ↔
      c = (η ▷ g) ≫ (f' ◁ θ) := by
  have e : (η ▷ g) ≫ (f' ◁ θ) = Class.hglue η θ := (Class.hglue_eq_vcomp η θ).symm
  rw [e]
  exact ⟨fun H => H.eq_hcomp _ _, fun e => e ▸ Class.isHComp_hcomp _ _ η θ⟩

/-- The horizontal composite of the classes of two bordisms is the class of every horizontal
gluing of the two bordisms along the cylinder over the common object. -/
theorem mk_whisker_eq_of_isHGluing {X Y Z : CobBicat m} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}
    {W : TwoBordism f f'} {W' : TwoBordism g g'} {V : TwoBordism (f ≫ g) (f' ≫ g')}
    {j : W.carrier → V.carrier} {j' : W'.carrier → V.carrier}
    (hV : IsHGluing W W' V (glueL f g) (glueR f g) (glueL f' g') (glueR f' g') j j') :
    (mk₂ W ▷ g) ≫ (f' ◁ mk₂ W') = mk₂ V :=
  ((isHComp_iff _ _ _).1 ⟨W, W', V, j, j', rfl, rfl, rfl, hV⟩).symm

/-- A whiskering on the right is the horizontal composite with an identity 2-morphism. -/
theorem isHComp_whiskerRight {X Y Z : CobBicat m} {f f' : X ⟶ Y} (η : f ⟶ f') (g : Y ⟶ Z) :
    Class.IsHComp (glueL f g) (glueR f g) (glueL f' g) (glueR f' g) η (𝟙 g) (η ▷ g) :=
  (isHComp_iff η (𝟙 g) _).2 (by rw [whiskerLeft_id, Category.comp_id])

/-- A whiskering on the left is the horizontal composite with an identity 2-morphism. -/
theorem isHComp_whiskerLeft {X Y Z : CobBicat m} (f : X ⟶ Y) {g g' : Y ⟶ Z} (θ : g ⟶ g') :
    Class.IsHComp (glueL f g) (glueR f g) (glueL f g') (glueR f g') (𝟙 f) θ (f ◁ θ) :=
  (isHComp_iff (𝟙 f) θ _).2 (by rw [id_whiskerRight, Category.id_comp])

/-- The class of the mapping cylinder of an isomorphism of bordisms is an invertible
2-morphism, whose inverse is the class of the mapping cylinder of the inverse. -/
theorem mk_mappingCylinder_comp {X Y : CobBicat m} {f g : X ⟶ Y} (p : CollarDiffeo f g) :
    mk₂ (mappingCylinder p.toDiffeomorph p.inCollar p.outCollar) ≫
        mk₂ (mappingCylinder p.symm.toDiffeomorph p.symm.inCollar p.symm.outCollar) = 𝟙 f :=
  (isoOfDiffeo p).hom_inv_id

/-- Whiskering by a bordism glues an isomorphism with the identity of that bordism: on either
side it gives the class of the isomorphism of the composites which is the given one on its piece
and the identity on the other. -/
theorem whisker_ofDiffeo {X Y Z : CobBicat m} (f f' : X ⟶ Y) (g g' : Y ⟶ Z)
    (p : CollarDiffeo f f') (q : CollarDiffeo g g') (η : f ⟶ f') (θ : g ⟶ g')
    (hη : η = Class.ofDiffeo p) (hθ : θ = Class.ofDiffeo q)
    (a : CollarDiffeo (f ≫ g) (f' ≫ g)) (b : CollarDiffeo (f ≫ g) (f ≫ g'))
    (ha : ∀ w, a (glueL f g w) = glueL f' g (p w)) (ha' : ∀ w, a (glueR f g w) = glueR f' g w)
    (hb : ∀ w, b (glueL f g w) = glueL f g' w) (hb' : ∀ w, b (glueR f g w) = glueR f g' (q w)) :
    η ▷ g = Class.ofDiffeo a ∧ f ◁ θ = Class.ofDiffeo b := by
  subst hη hθ
  constructor
  · show Class.hglue (Class.ofDiffeo p) (Class.id g) = _
    rw [← Class.ofDiffeo_refl]
    exact Class.hcomp_ofDiffeo _ _ p (CollarDiffeo.refl _) a ha ha'
  · show Class.hglue (Class.id f) (Class.ofDiffeo q) = _
    rw [← Class.ofDiffeo_refl]
    exact Class.hcomp_ofDiffeo _ _ (CollarDiffeo.refl _) q b hb hb'

/-- Over isomorphisms the vertical composition is the composition of maps, the first one below:
the classes of the mapping cylinders of two automorphisms of a bordism compose to that of the
first followed by the second. -/
theorem ofDiffeo_comp_ofDiffeo {X Y : CobBicat m} {f : X ⟶ Y} (p q : CollarDiffeo f f)
    (η θ : f ⟶ f) (hη : η = Class.ofDiffeo p) (hθ : θ = Class.ofDiffeo q) :
    η ≫ θ = Class.ofDiffeo (p.trans q) := by
  subst hη hθ
  exact Class.vcomp_ofDiffeo p q

/-- The order matters: two automorphisms of three spheres give two 2-morphisms which do not
commute. -/
theorem exists_comp_ne_comp (m : ℕ) :
    ∃ (X Y : CobBicat m) (f : X ⟶ Y) (η θ : f ⟶ f), η ≫ θ ≠ θ ≫ η := by
  obtain ⟨M, N, S, p, q, h⟩ := exists_ofDiffeo_trans_ne m
  refine ⟨obj M, obj N, S, Class.ofDiffeo p, Class.ofDiffeo q, fun e => h ?_⟩
  rw [← Class.vcomp_ofDiffeo, ← Class.vcomp_ofDiffeo]
  exact e

/-- The endomorphisms of the identity of the empty object are closed manifolds, and they compose
vertically by disjoint union: the composite is represented by a manifold homeomorphic to the
disjoint union of representatives of the two factors. -/
theorem exists_homeomorph_comp_sum (η θ : (𝟙 (obj (ClosedManifold.empty m))) ⟶ 𝟙 _) :
    ∃ W₁ W₂ V : TwoBordism (cylinder (ClosedManifold.empty m))
        (cylinder (ClosedManifold.empty m)),
      mk₂ (X := obj (ClosedManifold.empty m)) (Y := obj (ClosedManifold.empty m)) W₁ = η ∧
      mk₂ (X := obj (ClosedManifold.empty m)) (Y := obj (ClosedManifold.empty m)) W₂ = θ ∧
      mk₂ (X := obj (ClosedManifold.empty m)) (Y := obj (ClosedManifold.empty m)) V = η ≫ θ ∧
      Nonempty (W₁.carrier ⊕ W₂.carrier ≃ₜ V.carrier) := by
  obtain ⟨W₁, W₂, V, j₁, j₂, h₁, h₂, h₃, hc, hi, ⟨hr, he⟩, -⟩ :=
    Class.isVComp_vcomp (S := cylinder (ClosedManifold.empty m))
      (T := cylinder (ClosedManifold.empty m)) (U := cylinder (ClosedManifold.empty m)) η θ
  refine ⟨W₁, W₂, V, h₁, h₂, h₃, ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (Sum.elim j₁ j₂) ⟨?_, ?_⟩) (continuous_sum_dom.2 ⟨hc.1, hc.2⟩)⟩⟩
  · refine hi.1.sumElim hi.2 fun a b e => ?_
    obtain ⟨q, -⟩ := (he a b).1 e
    exact isEmptyElim (cylinderDiffeomorph (ClosedManifold.empty m) q).2
  · intro v
    rcases hr.symm ▸ Set.mem_univ v with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr b, rfl⟩

/-! ### Failures -/

/-- Some 2-morphism from a 1-morphism to itself is not the identity: over two copies of a
sphere, the class of the mapping cylinder of the exchange of the two copies. -/
theorem exists_hom₂_ne_id (m : ℕ) : ∃ (X : CobBicat m) (f : X ⟶ X) (η : f ⟶ f), η ≠ 𝟙 f := by
  have : IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty m).forget.carrier :=
    inferInstanceAs (IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty m).carrier)
  have : Nonempty (_root_.BordismB.sphere m).forget.carrier :=
    _root_.BordismB.nonempty_sphere_carrier m
  exact ⟨_, (_root_.BordismB.sphere m).forget.sum (_root_.BordismB.sphere m).forget,
    Class.mk (swapCylinder (_root_.BordismB.sphere m).forget), fun h =>
      not_equiv_cylinder_swapCylinder _ (Class.mk_eq_mk_iff.1 h.symm)⟩

/-- A 2-morphism whose bordisms have a point, from the identity of the empty object to itself,
has no inverse: a vertical gluing with such a bordism has a point, and the cylinder over the
identity of the empty object has none. -/
theorem not_isIso_mk_of_nonempty (W : TwoBordism (cylinder (ClosedManifold.empty m))
    (cylinder (ClosedManifold.empty m))) [Nonempty W.carrier] :
    ¬ IsIso (mk₂ (X := obj (ClosedManifold.empty m)) (Y := obj (ClosedManifold.empty m)) W) := by
  intro hiso
  obtain ⟨θ, hθ, -⟩ := hiso.out
  obtain ⟨W₁, W₂, V, j₁, j₂, h₁, -, h₃, -⟩ := Class.isVComp_vcomp (Class.mk W) θ
  obtain ⟨ψ, -⟩ := Class.mk_eq_mk_iff.1 h₁
  obtain ⟨χ, -⟩ := Class.mk_eq_mk_iff.1 (h₃.trans hθ)
  obtain ⟨w⟩ := ‹Nonempty W.carrier›
  exact isEmptyElim (cylinderDiffeomorph (ClosedManifold.empty m) (χ (j₁ (ψ.symm w))).2).2

/-- Some 2-morphism has no inverse: the class of the cylinder over the identity of the empty
object with a closed manifold beside it. -/
theorem exists_not_isIso (m : ℕ) : ∃ (X : CobBicat m) (f : X ⟶ X) (η : f ⟶ f), ¬ IsIso η :=
  haveI : Nonempty ((TwoBordism.cylinder (cylinder (ClosedManifold.empty m))).addClosed
      (Manifold.CircleTimesSphere m)).carrier :=
    ⟨Sum.inr (Classical.arbitrary (Manifold.CircleTimesSphere m))⟩
  ⟨_, _, _, not_isIso_mk_of_nonempty ((TwoBordism.cylinder
    (cylinder (ClosedManifold.empty m))).addClosed (Manifold.CircleTimesSphere m))⟩

/-- A 1-morphism with a point is not isomorphic to one without points: in a vertical gluing
along a bordism without points the two pieces are disjoint, while the segment over a point joins
the source of a cylinder to its target. -/
theorem isEmpty_iso_of_isEmpty {X Y : CobBicat m} (f g : X ⟶ Y) [Nonempty (BordismB.carrier f)]
    [IsEmpty (BordismB.carrier g)] : IsEmpty (f ≅ g) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨W₁, W₂, V, j₁, j₂, -, -, h₃, hV⟩ := Class.isVComp_vcomp (S := f) (T := g) (U := f)
    e.hom e.inv
  have hid : Class.mk V = Class.mk (TwoBordism.cylinder f) := h₃.trans e.hom_inv_id
  obtain ⟨ψ, δ, hδ, hs, ht, -, -⟩ := Class.mk_eq_mk_iff.1 hid
  obtain ⟨⟨hc₁, hc₂⟩, -, ⟨hr, he⟩, -, -, -, ⟨ε₁, hε₁, hsrc⟩, ⟨ε₂, hε₂, htgt⟩, -⟩ := hV
  obtain ⟨p⟩ := ‹Nonempty (BordismB.carrier f)›
  let z : EuclideanHalfSpace 1 := Manifold.halfLineMk 0
  have hz : z.1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  let γ : Set.Icc (0 : ℝ) 1 → V.carrier := fun u => ψ.symm (u, p)
  have hγ : Continuous γ :=
    ψ.symm.continuous.comp (Continuous.prodMk continuous_id continuous_const)
  let A : Set (Set.Icc (0 : ℝ) 1) := γ ⁻¹' Set.range j₁
  have hA : IsClopen A := by
    refine ⟨(isCompact_range hc₁).isClosed.preimage hγ, ?_⟩
    have hcompl : Set.range j₁ = (Set.range j₂)ᶜ := by
      ext x
      constructor
      · rintro ⟨a, rfl⟩ ⟨b, hb⟩
        obtain ⟨q, -, -⟩ := (he a b).1 hb.symm
        exact isEmptyElim (α := BordismB.carrier g) q
      · intro hx
        have hx' : x ∈ Set.range j₁ ∪ Set.range j₂ := hr ▸ Set.mem_univ x
        exact hx'.resolve_right hx
    change IsOpen (γ ⁻¹' Set.range j₁)
    rw [hcompl]
    exact ((isCompact_range hc₂).isClosed.isOpen_compl).preimage hγ
  have h0 : (_root_.BordismB.cylinderInCollar (BordismB.carrier f) (z, p)).1 ∈ A := by
    refine ⟨W₁.sourceCollar (z, p), ?_⟩
    rw [hsrc (z, p) (by rw [hz]; exact hε₁)]
    refine (ψ.symm_apply_apply _).symm.trans (congrArg ψ.symm ?_)
    exact hs (z, p) (by rw [hz]; exact hδ)
  have h1 : (_root_.BordismB.cylinderOutCollar (BordismB.carrier f) (z, p)).1 ∉ A := by
    rintro ⟨a, ha⟩
    have hb : j₂ (W₂.targetCollar (z, p)) =
        γ (_root_.BordismB.cylinderOutCollar (BordismB.carrier f) (z, p)).1 := by
      rw [htgt (z, p) (by rw [hz]; exact hε₂)]
      refine (ψ.symm_apply_apply _).symm.trans (congrArg ψ.symm ?_)
      exact ht (z, p) (by rw [hz]; exact hδ)
    obtain ⟨q, -, -⟩ := (he a _).1 (ha.trans hb.symm)
    exact isEmptyElim (α := BordismB.carrier g) q
  rcases isClopen_iff.1 hA with h | h
  · rw [h] at h0
    exact h0
  · rw [h] at h1
    exact h1 (Set.mem_univ _)

/-- Some 1-morphism has no inverse: the composite of a sphere with any endomorphism of the
empty object has a point, so it is not isomorphic to the identity. -/
theorem exists_not_invertible (m : ℕ) :
    ∃ (X : CobBicat m) (f : X ⟶ X), ∀ g : X ⟶ X, IsEmpty (f ≫ g ≅ 𝟙 X) := by
  refine ⟨(_root_.BordismB.ClosedOrientedManifold.empty m).forget,
    (_root_.BordismB.sphere m).forget, fun g => ?_⟩
  obtain ⟨x⟩ : Nonempty (_root_.BordismB.sphere m).forget.carrier :=
    _root_.BordismB.nonempty_sphere_carrier m
  have hE : IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty m).forget.carrier :=
    inferInstanceAs (IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty m).carrier)
  have : Nonempty (BordismB.carrier
      (glue (_root_.BordismB.sphere m).forget g)) := ⟨glueL _ _ x⟩
  have : IsEmpty (BordismB.carrier (cylinder
      (_root_.BordismB.ClosedOrientedManifold.empty m).forget)) :=
    ⟨fun w => hE.false (cylinderDiffeomorph _ w).2⟩
  exact isEmpty_iso_of_isEmpty _ _

/-- Whiskering keeps what is not invertible: the identity of some object followed by some
2-morphism is a 2-morphism without inverse. -/
theorem exists_not_isIso_whiskerLeft (m : ℕ) :
    ∃ (X : CobBicat m) (f : X ⟶ X) (η : f ⟶ f), ¬ IsIso (𝟙 X ◁ η) := by
  obtain ⟨X, f, η, hη⟩ := exists_not_isIso m
  refine ⟨X, f, η, fun h => hη ?_⟩
  have e : η = (λ_ f).inv ≫ (𝟙 X ◁ η) ≫ (λ_ f).hom := by
    rw [id_whiskerLeft]
    simp
  rw [e]
  infer_instance

/-- Whiskering on the other side keeps it as well. -/
theorem exists_not_isIso_whiskerRight (m : ℕ) :
    ∃ (X : CobBicat m) (f : X ⟶ X) (η : f ⟶ f), ¬ IsIso (η ▷ 𝟙 X) := by
  obtain ⟨X, f, η, hη⟩ := exists_not_isIso m
  refine ⟨X, f, η, fun h => hη ?_⟩
  have e : η = (ρ_ f).inv ≫ (η ▷ 𝟙 X) ≫ (ρ_ f).hom := by
    rw [whiskerRight_id]
    simp
  rw [e]
  infer_instance

/-! ### The constraints -/

/-- The isomorphism between the two bracketings of a triple gluing which respects the three
pieces is unique: the three pieces cover the gluing. -/
theorem isReassociation_unique {M N P Q : ClosedManifold m} (W₁ : BordismB M N)
    (W₂ : BordismB N P) (W₃ : BordismB P Q)
    (a b : CollarDiffeo (glue (glue W₁ W₂) W₃) (glue W₁ (glue W₂ W₃)))
    (ha : IsReassociation W₁ W₂ W₃ a) (hb : IsReassociation W₁ W₂ W₃ b)
    (x : BordismB.carrier (glue (glue W₁ W₂) W₃)) : a x = b x := by
  rw [ha.eq hb]

/-- The associator and its inverse are the classes of the mapping cylinders of every
isomorphism between the two bracketings which carries each point of `f`, of `g` and of `h` to
the same point, and of its inverse. -/
theorem associator_eq {W X Y Z : CobBicat m} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    (a : CollarDiffeo ((f ≫ g) ≫ h) (f ≫ g ≫ h))
    (h₁ : ∀ w, a (glueL (f ≫ g) h (glueL f g w)) = glueL f (g ≫ h) w)
    (h₂ : ∀ w, a (glueL (f ≫ g) h (glueR f g w)) = glueR f (g ≫ h) (glueL g h w))
    (h₃ : ∀ w, a (glueR (f ≫ g) h w) = glueR f (g ≫ h) (glueR g h w)) :
    (α_ f g h).hom = mk₂ (mappingCylinder a.toDiffeomorph a.inCollar a.outCollar) ∧
      (α_ f g h).inv =
        mk₂ (mappingCylinder a.symm.toDiffeomorph a.symm.inCollar a.symm.outCollar) := by
  have e : a = reassociation f g h :=
    IsReassociation.eq ⟨h₁, h₂, h₃⟩ (isReassociation_reassociation f g h)
  subst e
  exact ⟨rfl, rfl⟩

/-- Some isomorphism between the two bracketings of a triple composite respects the three
pieces, so that the associator is the class of a mapping cylinder. -/
theorem exists_associator_eq {W X Y Z : CobBicat m} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    ∃ a : CollarDiffeo ((f ≫ g) ≫ h) (f ≫ g ≫ h), IsReassociation f g h a ∧
      (α_ f g h).hom = mk₂ (mappingCylinder a.toDiffeomorph a.inCollar a.outCollar) :=
  ⟨reassociation f g h, isReassociation_reassociation f g h, rfl⟩

/-- The left unitor and its inverse are the classes of the mapping cylinders of every squeeze
of the glued cylinder into the incoming collar, and of its inverse: the class does not depend
on the squeeze. -/
theorem leftUnitor_eq {X Y : CobBicat m} (f : X ⟶ Y) (p : CollarDiffeo (𝟙 X ≫ f) f)
    (hp : IsSqueezeIn f p) :
    (λ_ f).hom = mk₂ (mappingCylinder p.toDiffeomorph p.inCollar p.outCollar) ∧
      (λ_ f).inv =
        mk₂ (mappingCylinder p.symm.toDiffeomorph p.symm.inCollar p.symm.outCollar) := by
  have e : (λ_ f) = isoOfDiffeo p :=
    Iso.ext ((isSqueezeIn_squeezeIn f).ofDiffeo_eq hp)
  rw [e]
  exact ⟨rfl, rfl⟩

/-- The right unitor and its inverse are the classes of the mapping cylinders of every squeeze
of the glued cylinder into the outgoing collar, and of its inverse. -/
theorem rightUnitor_eq {X Y : CobBicat m} (f : X ⟶ Y) (p : CollarDiffeo (f ≫ 𝟙 Y) f)
    (hp : IsSqueezeOut f p) :
    (ρ_ f).hom = mk₂ (mappingCylinder p.toDiffeomorph p.inCollar p.outCollar) ∧
      (ρ_ f).inv =
        mk₂ (mappingCylinder p.symm.toDiffeomorph p.symm.inCollar p.symm.outCollar) := by
  have e : (ρ_ f) = isoOfDiffeo p :=
    Iso.ext ((isSqueezeOut_squeezeOut f).ofDiffeo_eq hp)
  rw [e]
  exact ⟨rfl, rfl⟩

/-- Over an empty object the squeezes into the incoming collar are the inverses of the inclusion
of the bordism: the glued cylinder has no point. -/
theorem isSqueezeIn_iff_of_isEmpty {M N : ClosedManifold m} [IsEmpty M.carrier]
    (W : BordismB M N) (p : CollarDiffeo (glue (cylinder M) W) W) :
    IsSqueezeIn W p ↔ ∀ w, p (glueR (cylinder M) W w) = w := by
  constructor
  · rintro ⟨σ, β, T, -, -, h⟩ w
    exact h w (by rintro ⟨q, -, -⟩; exact isEmptyElim q.2)
  · intro h
    exact ⟨id, fun _ => Manifold.halfLineMk 0, 0,
      fun _ x => isEmptyElim x, fun _ x => isEmptyElim x, fun w _ => h w⟩

/-- Over an empty object the left unitor is the class of the mapping cylinder of the inverse
of the inclusion of the bordism into the composite. -/
theorem leftUnitor_hom_of_isEmpty {M N : ClosedManifold m} [IsEmpty M.carrier]
    (f : obj M ⟶ obj N) (p : CollarDiffeo (𝟙 (obj M) ≫ f) f)
    (hp : ∀ w, p (glueR (cylinder M) f w) = w) :
    (λ_ f).hom = mk₂ (mappingCylinder p.toDiffeomorph p.inCollar p.outCollar) :=
  (leftUnitor_eq f p ((isSqueezeIn_iff_of_isEmpty f p).2 hp)).1

/-- A squeeze followed by an isomorphism which moves a point off the collar is no squeeze: over
empty ends, a squeeze of two copies of a sphere followed by the exchange of the two copies. -/
theorem exists_not_isSqueezeIn_trans (m : ℕ) :
    ∃ (M N : ClosedManifold m) (W : BordismB M N)
      (p : CollarDiffeo (glue (cylinder M) W) W) (q : CollarDiffeo W W),
      IsSqueezeIn W p ∧ ¬ IsSqueezeIn W (p.trans q) := by
  have hE : IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty m).forget.carrier :=
    inferInstanceAs (IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty m).carrier)
  have hE₂ : IsEmpty ((_root_.BordismB.ClosedOrientedManifold.empty m).forget.sum
      (_root_.BordismB.ClosedOrientedManifold.empty m).forget).carrier :=
    ⟨fun x => by rcases x with x | x <;> exact hE.false x⟩
  obtain ⟨x⟩ : Nonempty (_root_.BordismB.sphere m).forget.carrier :=
    _root_.BordismB.nonempty_sphere_carrier m
  refine ⟨_, _, (_root_.BordismB.sphere m).forget.sum (_root_.BordismB.sphere m).forget,
    squeezeIn _,
    ⟨Diffeomorph.sumComm (𝓡∂ (m + 1)) (_root_.BordismB.sphere m).forget.carrier ∞
        (_root_.BordismB.sphere m).forget.carrier,
      ⟨1, one_pos, fun p _ => hE₂.elim p.2⟩, ⟨1, one_pos, fun p _ => hE₂.elim p.2⟩⟩,
    isSqueezeIn_squeezeIn _, fun h => ?_⟩
  have h₁ := (isSqueezeIn_iff_of_isEmpty _ _).1 (isSqueezeIn_squeezeIn
    ((_root_.BordismB.sphere m).forget.sum (_root_.BordismB.sphere m).forget)) (Sum.inl x)
  have h₂ := (isSqueezeIn_iff_of_isEmpty _ _).1 h (Sum.inl x)
  rw [CollarDiffeo.trans_apply, h₁] at h₂
  exact Sum.inr_ne_inl h₂

/-! ### Dimension two -/

/-- In dimension two the objects are finite sets of points. -/
theorem finite_obj (X : CobBicat 0) : Finite (ClosedManifold.carrier X) := by
  have : DiscreteTopology (ClosedManifold.carrier X) :=
    discreteTopology_iff_isOpen_singleton.2 fun x => by
      have h := (chartAt (EuclideanSpace ℝ (Fin 0)) x).open_source
      have hs : (chartAt (EuclideanSpace ℝ (Fin 0)) x).source = {x} := by
        refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_chart_source _ x, fun y hy => ?_⟩
        exact (chartAt (EuclideanSpace ℝ (Fin 0)) x).injOn hy (mem_chart_source _ x)
          (Subsingleton.elim _ _)
      rwa [hs] at h
  exact finite_of_compact_of_discrete

/-- In dimension two the identity of the point is an interval. -/
theorem nonempty_homeomorph_id_point :
    Nonempty (BordismB.carrier (𝟙 (obj point)) ≃ₜ Set.Icc (0 : ℝ) 1) :=
  ⟨(cylinderDiffeomorph point).toHomeomorph.trans (Homeomorph.prodUnique _ _)⟩

/-- In dimension two the identity 2-morphism of the identity of the point is the class of a
square. -/
theorem exists_homeomorph_id_id_point :
    ∃ V : TwoBordism (𝟙 (obj point)) (𝟙 (obj point)),
      mk₂ V = 𝟙 (𝟙 (obj point)) ∧
        Nonempty (V.carrier ≃ₜ Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) := by
  obtain ⟨e⟩ := nonempty_homeomorph_id_point
  exact ⟨TwoBordism.cylinder _, rfl, ⟨(Homeomorph.refl _).prodCongr e⟩⟩

end Unoriented.CobBicat.Sanity
