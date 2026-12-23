/-
Bordant maps and the oriented bordism group of a topological space.
-/
import Canon.Bordism.SingularBordismGroup
import Canon.Lemmas.Bordism.BordismGroup
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.Topology.Homotopy.Basic

/-!
# Bordant maps and the oriented bordism group of a space

The oriented bordism group of a space `X` is the group of the bordism classes of the continuous
maps from closed oriented manifolds of dimension `d` to `X`: every element is the class of a
map, and two maps have the same class exactly when they are bordant.  A bordism invariant of
maps which is additive for disjoint unions gives a homomorphism out of the group.  A continuous
map `X → Y` induces a homomorphism of the bordism groups, which only depends on the homotopy
class of the map, and the bordism group of a one-point space is the oriented bordism group of
manifolds.

## Main definitions

* `BordismB.SingularBordismGroup.lift`: the homomorphism out of the bordism group of `X` given
  by a bordism invariant of maps that is additive for disjoint unions.
* `BordismB.SingularBordismGroup.map ψ`: the homomorphism induced by a continuous map `ψ`.
* `BordismB.SingularBordismGroup.toBordismGroup`: the homomorphism to the bordism group of
  manifolds which forgets the map.
* `BordismB.SingularBordismGroup.equivBordismGroup`: for a space with exactly one point, the
  isomorphism with the bordism group of manifolds.

## Main results

* `BordismB.IsBordantMap.of_homotopic`: homotopic maps are bordant.
* `BordismB.SingularBordismGroup.mk_eq_mk_iff`: two maps have the same class exactly when they
  are bordant.
* `BordismB.SingularBordismGroup.mk_sumMap`, `mk_empty`, `mk_reverse`: the class of a disjoint
  union, of the empty manifold and of a map on the manifold with the opposite orientation.
* `BordismB.SingularBordismGroup.exists_eq_mk`: every element is the class of a map.
* `BordismB.SingularBordismGroup.map_eq_of_homotopic`: homotopic maps induce the same
  homomorphism.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

open ClosedOrientedManifold

universe u v w

variable {X : Type u} [TopologicalSpace X] {d : ℕ}

namespace IsBordantMap

variable {M N : ClosedOrientedManifold d}

/-- Homotopic maps are bordant: a homotopy is a map on the cylinder. -/
theorem of_homotopic {f g : C(M.carrier, X)} (h : f.Homotopic g) : IsBordantMap f g := by
  obtain ⟨H⟩ := h
  refine ⟨cylinder M,
    H.toContinuousMap.comp ⟨cylinderDiffeomorph M, (cylinderDiffeomorph M).continuous⟩,
    fun x => ?_, fun y => ?_⟩
  · have h0 : (cylinderDiffeomorph M) ((cylinder M).inCollar (Manifold.halfLineMk 0, x)) =
        ((0 : unitInterval), x) := by
      show cylinderInCollar M.carrier (Manifold.halfLineMk 0, x) = _
      simp [cylinderInCollar, collarProfile_zero]
    show H ((cylinderDiffeomorph M) ((cylinder M).inCollar (Manifold.halfLineMk 0, x))) = f x
    rw [h0]
    exact H.apply_zero x
  · have h1 : (cylinderDiffeomorph M) ((cylinder M).outCollar (Manifold.halfLineMk 0, y)) =
        ((1 : unitInterval), y) := by
      show cylinderOutCollar M.carrier (Manifold.halfLineMk 0, y) = _
      simp [cylinderOutCollar, collarProfile_zero]
    show H ((cylinderDiffeomorph M) ((cylinder M).outCollar (Manifold.halfLineMk 0, y))) = g y
    rw [h1]
    exact H.apply_one y

/-- Bordant maps are defined on cobordant manifolds. -/
theorem nonempty_bordism {f : C(M.carrier, X)} {g : C(N.carrier, X)} (h : IsBordantMap f g) :
    Nonempty (BordismB M N) :=
  h.elim fun W _ => ⟨W⟩

/-- Composition with a continuous map `ψ : X → Y` carries bordant maps to bordant maps. -/
theorem comp_left {Y : Type v} [TopologicalSpace Y] (ψ : C(X, Y)) {f : C(M.carrier, X)}
    {g : C(N.carrier, X)} (h : IsBordantMap f g) : IsBordantMap (ψ.comp f) (ψ.comp g) := by
  obtain ⟨W, F, hf, hg⟩ := h
  exact ⟨W, ψ.comp F, fun x => congrArg ψ (hf x), fun y => congrArg ψ (hg y)⟩

/-- Maps to a space with exactly one point are bordant as soon as their manifolds are
cobordant. -/
theorem of_subsingleton [Subsingleton X] {f : C(M.carrier, X)}
    {g : C(N.carrier, X)} (W : BordismB M N) [Nonempty X] : IsBordantMap f g :=
  ⟨W, ContinuousMap.const _ (Classical.arbitrary X), fun _ => Subsingleton.elim _ _,
    fun _ => Subsingleton.elim _ _⟩

end IsBordantMap

namespace SingularBordismGroup

variable {M N : ClosedOrientedManifold d}

/-- Two continuous maps from closed oriented manifolds to `X` have the same class in the
oriented bordism group of `X` exactly when they are bordant. -/
theorem mk_eq_mk_iff {f : C(M.carrier, X)} {g : C(N.carrier, X)} :
    mk f = mk g ↔ IsBordantMap f g :=
  Quotient.eq (r := bordantMapSetoid X d)

/-- Bordant maps have the same class in the oriented bordism group. -/
theorem mk_eq_mk {f : C(M.carrier, X)} {g : C(N.carrier, X)} (h : IsBordantMap f g) :
    mk f = mk g :=
  mk_eq_mk_iff.2 h

/-- The class of the map on a disjoint union is the sum of the classes. -/
theorem mk_sumMap (f : C(M.carrier, X)) (g : C(N.carrier, X)) :
    mk (sumMap f g) = mk f + mk g :=
  rfl

/-- The zero of the oriented bordism group is the class of the map on the empty manifold. -/
theorem mk_emptyMap : mk (emptyMap X d) = 0 :=
  rfl

/-- The class of a map on the empty manifold is zero. -/
theorem mk_empty (e : C((ClosedOrientedManifold.empty d).carrier, X)) : mk e = 0 := by
  have h : e = emptyMap X d := by
    ext x
    exact isEmptyElim x
  rw [h, mk_emptyMap]

/-- The class of a map on the manifold with the opposite orientation is the opposite of the
class of the map. -/
theorem mk_reverse (f : C(M.carrier, X)) : mk (M := M.reverse) f = -mk f :=
  rfl

/-- Every element of the oriented bordism group of `X` is the class of a continuous map from a
closed oriented manifold to `X`. -/
theorem exists_eq_mk (x : SingularBordismGroup X d) :
    ∃ (M : ClosedOrientedManifold d) (f : C(M.carrier, X)), x = mk f :=
  Quotient.inductionOn (s := bordantMapSetoid X d) x fun a => ⟨a.1, a.2, rfl⟩

section Lift

variable {A : Type*} [AddCommGroup A]
  (φ : ∀ M : ClosedOrientedManifold d, C(M.carrier, X) → A)
  (hφ : ∀ (M N : ClosedOrientedManifold d) (f : C(M.carrier, X)) (g : C(N.carrier, X)),
    IsBordantMap f g → φ M f = φ N g)
  (hsum : ∀ (M N : ClosedOrientedManifold d) (f : C(M.carrier, X)) (g : C(N.carrier, X)),
    φ (M.sum N) (sumMap f g) = φ M f + φ N g)

/-- The homomorphism from the oriented bordism group of `X` to an abelian group given by a
function of the continuous maps from closed oriented manifolds to `X` which takes the same value
on bordant maps and is additive for disjoint unions. -/
def lift : SingularBordismGroup X d →+ A :=
  AddMonoidHom.mk' (Quotient.lift (s := bordantMapSetoid X d) (fun a => φ a.1 a.2)
    fun a b h => hφ a.1 b.1 a.2 b.2 h) fun x y =>
      Quotient.inductionOn₂ (s₁ := bordantMapSetoid X d) (s₂ := bordantMapSetoid X d) x y
        fun a b => hsum a.1 b.1 a.2 b.2

/-- The homomorphism given by a bordism invariant of maps sends the class of a map to the value
of the invariant. -/
theorem lift_mk (f : C(M.carrier, X)) : lift φ hφ hsum (mk f) = φ M f :=
  rfl

end Lift

/-- Homotopic maps have the same class in the oriented bordism group. -/
theorem mk_eq_mk_of_homotopic {f g : C(M.carrier, X)} (h : f.Homotopic g) : mk f = mk g :=
  mk_eq_mk (IsBordantMap.of_homotopic h)

section Map

variable {Y : Type v} [TopologicalSpace Y] {Z : Type w} [TopologicalSpace Z]

/-- The homomorphism of oriented bordism groups induced by a continuous map `ψ : X → Y`: the
class of a map `f` goes to the class of `ψ ∘ f`. -/
def map (ψ : C(X, Y)) : SingularBordismGroup X d →+ SingularBordismGroup Y d :=
  lift (fun _ f => mk (ψ.comp f)) (fun _ _ _ _ h => mk_eq_mk (h.comp_left ψ)) fun M N f g => by
    have h : ψ.comp (sumMap f g) = sumMap (ψ.comp f) (ψ.comp g) := by
      ext (x | x) <;> rfl
    rw [h, mk_sumMap]

/-- The induced homomorphism sends the class of `f` to the class of `ψ ∘ f`. -/
theorem map_mk (ψ : C(X, Y)) (f : C(M.carrier, X)) : map ψ (mk f) = mk (ψ.comp f) :=
  lift_mk _ _ _ f

/-- The identity map induces the identity of the oriented bordism group. -/
theorem map_id (x : SingularBordismGroup X d) : map (ContinuousMap.id X) x = x := by
  obtain ⟨M, f, rfl⟩ := exists_eq_mk x
  rw [map_mk, ContinuousMap.id_comp]

/-- The homomorphism induced by a composite is the composite of the induced homomorphisms. -/
theorem map_comp (χ : C(Y, Z)) (ψ : C(X, Y)) (x : SingularBordismGroup X d) :
    map (χ.comp ψ) x = map χ (map ψ x) := by
  obtain ⟨M, f, rfl⟩ := exists_eq_mk x
  rw [map_mk, map_mk, map_mk, ContinuousMap.comp_assoc]

/-- Homotopic maps induce the same homomorphism of oriented bordism groups. -/
theorem map_eq_of_homotopic {ψ ψ' : C(X, Y)} (h : ψ.Homotopic ψ')
    (x : SingularBordismGroup X d) : map ψ x = map ψ' x := by
  obtain ⟨M, f, rfl⟩ := exists_eq_mk x
  rw [map_mk, map_mk]
  exact mk_eq_mk_of_homotopic (h.comp (ContinuousMap.Homotopic.refl f))

end Map

/-- The homomorphism from the oriented bordism group of `X` to the oriented bordism group of
manifolds which forgets the map: the class of `f : M → X` goes to the class of `M`. -/
def toBordismGroup (X : Type u) [TopologicalSpace X] (d : ℕ) :
    SingularBordismGroup X d →+ BordismGroup d :=
  lift (fun M _ => BordismGroup.mk M)
    (fun _ _ _ _ h => BordismGroup.mk_eq_mk h.nonempty_bordism)
    fun M N _ _ => BordismGroup.mk_sum M N

/-- The forgetful homomorphism sends the class of a map `M → X` to the class of `M`. -/
theorem toBordismGroup_mk (f : C(M.carrier, X)) :
    toBordismGroup X d (mk f) = BordismGroup.mk M :=
  lift_mk _ _ _ f

/-- For a space `X` with exactly one point, the oriented bordism group of `X` is the oriented
bordism group of manifolds: forgetting the map is an isomorphism. -/
def equivBordismGroup (X : Type u) [TopologicalSpace X] [Unique X] (d : ℕ) :
    SingularBordismGroup X d ≃+ BordismGroup d :=
  AddEquiv.ofBijective (toBordismGroup X d) <| by
    refine ⟨fun x y h => ?_, fun c => ?_⟩
    · obtain ⟨M, f, rfl⟩ := exists_eq_mk x
      obtain ⟨N, g, rfl⟩ := exists_eq_mk y
      rw [toBordismGroup_mk, toBordismGroup_mk] at h
      obtain ⟨W⟩ := BordismGroup.mk_eq_mk_iff.1 h
      exact mk_eq_mk (IsBordantMap.of_subsingleton W)
    · obtain ⟨M, rfl⟩ := BordismGroup.exists_eq_mk c
      exact ⟨mk (ContinuousMap.const _ default), toBordismGroup_mk _⟩

/-- The isomorphism for a one-point space sends the class of a map `M → X` to the class of
`M`. -/
theorem equivBordismGroup_mk [Unique X] (f : C(M.carrier, X)) :
    equivBordismGroup X d (mk f) = BordismGroup.mk M :=
  toBordismGroup_mk f

end SingularBordismGroup

end BordismB
