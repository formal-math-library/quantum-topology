/-
Tests for the oriented bordism group of a space.
-/
import Canon.Bordism.SingularBordismGroup
import Canon.Bordism.Ends
import Canon.Bordism.TwoDim
import Canon.Bordism.Witnesses.Interval
import Canon.Bordism.Witnesses.SignedCount
import Canon.Bordism.Witnesses.SignedCountInvariant
import Canon.Bordism.Witnesses.WeightedCount
import Canon.Lemmas.Bordism.BordismGroup
import Canon.Lemmas.Bordism.IntervalBordism
import Canon.Lemmas.Bordism.SingularBordism
import Canon.Lemmas.Bordism.Unbend
import Mathlib.Topology.Homotopy.Equiv

/-!
# Tests for `Canon.Bordism.SingularBordismGroup`

The relation: two maps are bordant exactly when the map made of them on `M ⊔ N̄` extends from
the boundary over a compact oriented manifold bounded by `M ⊔ N̄`, the form of the source; the
map on the bordism restricts to the two maps on the ends; being bordant is an equivalence
relation.

The classes: two maps have the same class exactly when they are bordant, in each of the forms of
the relation; homotopic maps and maps that differ by an orientation-preserving diffeomorphism
have the same class; maps with the same class are defined on cobordant manifolds; every element
of the group is the class of a map; a bordism invariant of maps which is additive for disjoint
unions factors through the group by exactly one homomorphism.

The group law: the class of the map on a disjoint union is the sum of the classes, the class of
a map on the empty manifold is zero, the class of a map on the manifold with the opposite
orientation is the opposite, and a map that extends over a manifold bounded by its source has
class zero.

The space: a continuous map of spaces induces a homomorphism, compatible with identities and
composites, which only depends on the homotopy class of the map, so homotopy equivalent spaces
have isomorphic groups; for a one-point space the group is the oriented bordism group of
manifolds; for the empty space it is trivial.

Dimension zero: the class of a positive point is not zero and not of order two, the classes of
the positive and of the negative point at the same place add up to zero, two points joined by a
path have the same class, and the two points of the discrete two-point space have different
classes, so maps on cobordant manifolds need not be bordant.
-/

namespace BordismB.SingularBordismGroupSanity

open scoped Manifold ContDiff

open ClosedOrientedManifold

universe u v w

variable {X : Type u} [TopologicalSpace X] {d : ℕ} {M N : ClosedOrientedManifold d}

/-! ### The relation of being bordant -/

/-- The source's form of the relation: `f : M → X` and `g : N → X` are bordant exactly when
there are a compact oriented manifold `V` whose boundary is `M ⊔ N̄`, here a bordism from the
empty manifold to `M ⊔ N̄`, and a continuous map `V → X` which is the map made of `f` and `g` on
the boundary. -/
theorem isBordantMap_iff_exists_boundary {f : C(M.carrier, X)} {g : C(N.carrier, X)} :
    IsBordantMap f g ↔
      ∃ (V : BordismB (ClosedOrientedManifold.empty d) (M.sum N.reverse)) (F : C(V.carrier, X)),
        ∀ p, F (V.outCollar (Manifold.halfLineMk 0, p)) =
          sumMap (M := M) (N := N.reverse) f g p := by
  constructor
  · rintro ⟨W, F, hf, hg⟩
    refine ⟨W.reverse.bendIn, F, ?_⟩
    rintro (x | y)
    · exact hf x
    · exact hg y
  · rintro ⟨V, F, hF⟩
    exact ⟨(V.reverse.relabelIn (sumComm N.reverse M) (preserves_sumComm N.reverse M)).unbendOut,
      F, fun x => hF (Sum.inl x), fun y => hF (Sum.inr y)⟩

/-- Two maps are bordant exactly when some continuous map on a bordism between their manifolds
restricts to them on the two ends. -/
theorem isBordantMap_iff_comp_ends {f : C(M.carrier, X)} {g : C(N.carrier, X)} :
    IsBordantMap f g ↔
      ∃ (W : BordismB M N) (F : C(W.carrier, X)), F.comp W.inEnd = f ∧ F.comp W.outEnd = g :=
  ⟨fun ⟨W, F, hf, hg⟩ => ⟨W, F, ContinuousMap.ext hf, ContinuousMap.ext hg⟩,
    fun ⟨W, F, hf, hg⟩ => ⟨W, F, fun x => congrArg (fun k => k x) hf,
      fun y => congrArg (fun k => k y) hg⟩⟩

/-- Being bordant is an equivalence relation on the continuous maps from closed oriented
manifolds to `X`. -/
theorem equivalence_isBordantMap :
    Equivalence fun a b : Σ M : ClosedOrientedManifold d, C(M.carrier, X) =>
      IsBordantMap a.2 b.2 :=
  ⟨fun a => IsBordantMap.refl a.2, IsBordantMap.symm, IsBordantMap.trans⟩

/-! ### The classes -/

/-- Two maps have the same class in the oriented bordism group exactly when they are bordant. -/
theorem mk_eq_mk_iff {f : C(M.carrier, X)} {g : C(N.carrier, X)} :
    SingularBordismGroup.mk f = SingularBordismGroup.mk g ↔ IsBordantMap f g :=
  SingularBordismGroup.mk_eq_mk_iff

/-- The source's form of the relation, for the classes: `f : M → X` and `g : N → X` have the same
class exactly when the map made of `f` and `g` on `M ⊔ N̄` is the restriction to the boundary of
a continuous map on a compact oriented manifold whose boundary is `M ⊔ N̄`. -/
theorem mk_eq_mk_iff_exists_boundary {f : C(M.carrier, X)} {g : C(N.carrier, X)} :
    SingularBordismGroup.mk f = SingularBordismGroup.mk g ↔
      ∃ (V : BordismB (ClosedOrientedManifold.empty d) (M.sum N.reverse)) (F : C(V.carrier, X)),
        ∀ p, F (V.outCollar (Manifold.halfLineMk 0, p)) =
          sumMap (M := M) (N := N.reverse) f g p :=
  SingularBordismGroup.mk_eq_mk_iff.trans isBordantMap_iff_exists_boundary

/-- Two maps have the same class exactly when some continuous map on a bordism between their
manifolds restricts to them on the two ends. -/
theorem mk_eq_mk_iff_comp_ends {f : C(M.carrier, X)} {g : C(N.carrier, X)} :
    SingularBordismGroup.mk f = SingularBordismGroup.mk g ↔
      ∃ (W : BordismB M N) (F : C(W.carrier, X)), F.comp W.inEnd = f ∧ F.comp W.outEnd = g :=
  SingularBordismGroup.mk_eq_mk_iff.trans isBordantMap_iff_comp_ends

/-- A map composed with an orientation-preserving diffeomorphism has the same class as the
map. -/
theorem mk_comp_diffeomorph (φ : M.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ N.carrier)
    (hφ : M.orientation.Preserves N.orientation φ) (g : C(N.carrier, X)) :
    SingularBordismGroup.mk (g.comp ⟨φ, φ.continuous⟩) = SingularBordismGroup.mk g :=
  SingularBordismGroup.mk_eq_mk (IsBordantMap.of_diffeo φ hφ g)

/-- Maps with the same class are defined on cobordant manifolds. -/
theorem nonempty_bordism_of_mk_eq_mk {f : C(M.carrier, X)} {g : C(N.carrier, X)}
    (h : SingularBordismGroup.mk f = SingularBordismGroup.mk g) : Nonempty (BordismB M N) :=
  (SingularBordismGroup.mk_eq_mk_iff.1 h).nonempty_bordism

/-- Every element of the oriented bordism group of `X` is the class of a continuous map from a
closed oriented manifold to `X`. -/
theorem exists_eq_mk (x : SingularBordismGroup X d) :
    ∃ (M : ClosedOrientedManifold d) (f : C(M.carrier, X)), x = SingularBordismGroup.mk f :=
  SingularBordismGroup.exists_eq_mk x

/-- The oriented bordism group of `X` is presented by the maps up to bordism with the disjoint
union as sum: a function of the maps from closed oriented manifolds to `X` with values in an
abelian group which takes the same value on bordant maps and is additive for disjoint unions
factors through the classes by exactly one homomorphism. -/
theorem existsUnique_lift {A : Type v} [AddCommGroup A]
    (φ : ∀ M : ClosedOrientedManifold d, C(M.carrier, X) → A)
    (hφ : ∀ (M N : ClosedOrientedManifold d) (f : C(M.carrier, X)) (g : C(N.carrier, X)),
      IsBordantMap f g → φ M f = φ N g)
    (hsum : ∀ (M N : ClosedOrientedManifold d) (f : C(M.carrier, X)) (g : C(N.carrier, X)),
      φ (M.sum N) (sumMap f g) = φ M f + φ N g) :
    ∃! ψ : SingularBordismGroup X d →+ A,
      ∀ (M : ClosedOrientedManifold d) (f : C(M.carrier, X)),
        ψ (SingularBordismGroup.mk f) = φ M f := by
  refine ⟨SingularBordismGroup.lift φ hφ hsum, fun M f => SingularBordismGroup.lift_mk _ _ _ f,
    fun ψ hψ => ?_⟩
  ext x
  obtain ⟨M, f, rfl⟩ := SingularBordismGroup.exists_eq_mk x
  rw [hψ, SingularBordismGroup.lift_mk]

/-! ### The group law -/

/-- The class of the map on a disjoint union is the sum of the classes. -/
theorem mk_sumMap (f : C(M.carrier, X)) (g : C(N.carrier, X)) :
    SingularBordismGroup.mk (sumMap f g) =
      SingularBordismGroup.mk f + SingularBordismGroup.mk g :=
  SingularBordismGroup.mk_sumMap f g

/-- The class of a map on the empty manifold is zero. -/
theorem mk_empty (e : C((ClosedOrientedManifold.empty d).carrier, X)) :
    SingularBordismGroup.mk e = 0 :=
  SingularBordismGroup.mk_empty e

/-- The class of a map on the manifold with the opposite orientation is the opposite of the
class of the map. -/
theorem mk_reverse (f : C(M.carrier, X)) :
    SingularBordismGroup.mk (M := M.reverse) f = -SingularBordismGroup.mk f :=
  SingularBordismGroup.mk_reverse f

/-- The classes of the maps made of two maps on `M ⊔ N` and on `N ⊔ M` are equal. -/
theorem mk_sumMap_comm (f : C(M.carrier, X)) (g : C(N.carrier, X)) :
    SingularBordismGroup.mk (sumMap f g) = SingularBordismGroup.mk (sumMap g f) := by
  rw [mk_sumMap, mk_sumMap, add_comm]

/-- A map on `M` with the opposite orientation and the same map on `M` have classes that add up
to zero. -/
theorem mk_reverse_add_mk (f : C(M.carrier, X)) :
    SingularBordismGroup.mk (M := M.reverse) f + SingularBordismGroup.mk f = 0 := by
  rw [mk_reverse, neg_add_cancel]

/-- The map made of a map on `M` with the opposite orientation and of the same map on `M` has
class zero. -/
theorem mk_sumMap_reverse_self (f : C(M.carrier, X)) :
    SingularBordismGroup.mk (sumMap (M := M.reverse) (N := M) f f) = 0 :=
  (mk_sumMap (M := M.reverse) (N := M) f f).trans (mk_reverse_add_mk f)

/-- A map that extends over a compact oriented manifold bounded by its source has class zero. -/
theorem mk_eq_zero_of_bordism (W : BordismB (ClosedOrientedManifold.empty d) M)
    (F : C(W.carrier, X)) :
    SingularBordismGroup.mk (F.comp W.outEnd) = 0 := by
  have e : C((ClosedOrientedManifold.empty d).carrier, X) := F.comp W.inEnd
  rw [← SingularBordismGroup.mk_empty e]
  exact (SingularBordismGroup.mk_eq_mk ⟨W, F, fun x => isEmptyElim x, fun _ => rfl⟩).symm

/-- A constant map on the circle has class zero: it extends over the disc. -/
theorem mk_const_circle (x : X) :
    SingularBordismGroup.mk (ContinuousMap.const circle.carrier x) = 0 :=
  mk_eq_zero_of_bordism disc (ContinuousMap.const disc.carrier x)

/-! ### The space -/

section Space

variable {Y : Type v} [TopologicalSpace Y] {Z : Type w} [TopologicalSpace Z]

/-- A continuous map `ψ : X → Y` induces a homomorphism of oriented bordism groups which sends
the class of `f` to the class of `ψ ∘ f`. -/
theorem exists_map (ψ : C(X, Y)) :
    ∃ φ : SingularBordismGroup X d →+ SingularBordismGroup Y d,
      ∀ (M : ClosedOrientedManifold d) (f : C(M.carrier, X)),
        φ (SingularBordismGroup.mk f) = SingularBordismGroup.mk (ψ.comp f) :=
  ⟨SingularBordismGroup.map ψ, fun _ f => SingularBordismGroup.map_mk ψ f⟩

/-- The identity map induces the identity of the oriented bordism group. -/
theorem map_id (x : SingularBordismGroup X d) :
    SingularBordismGroup.map (ContinuousMap.id X) x = x :=
  SingularBordismGroup.map_id x

/-- The homomorphism induced by a composite is the composite of the induced homomorphisms. -/
theorem map_comp (χ : C(Y, Z)) (ψ : C(X, Y)) (x : SingularBordismGroup X d) :
    SingularBordismGroup.map (χ.comp ψ) x =
      SingularBordismGroup.map χ (SingularBordismGroup.map ψ x) :=
  SingularBordismGroup.map_comp χ ψ x

/-- Homotopic maps have the same class. -/
theorem mk_eq_mk_of_homotopic {f g : C(M.carrier, X)} (h : f.Homotopic g) :
    SingularBordismGroup.mk f = SingularBordismGroup.mk g :=
  SingularBordismGroup.mk_eq_mk_of_homotopic h

/-- Homotopic maps of spaces induce the same homomorphism of oriented bordism groups. -/
theorem map_eq_of_homotopic {ψ ψ' : C(X, Y)} (h : ψ.Homotopic ψ')
    (x : SingularBordismGroup X d) :
    SingularBordismGroup.map ψ x = SingularBordismGroup.map ψ' x :=
  SingularBordismGroup.map_eq_of_homotopic h x

/-- A homotopy equivalence of spaces induces a bijection of oriented bordism groups. -/
theorem bijective_map_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    Function.Bijective (SingularBordismGroup.map (d := d) e.toFun) := by
  refine Function.bijective_iff_has_inverse.2 ⟨SingularBordismGroup.map e.invFun, fun x => ?_,
    fun y => ?_⟩
  · rw [← SingularBordismGroup.map_comp,
      SingularBordismGroup.map_eq_of_homotopic e.left_inv, SingularBordismGroup.map_id]
  · rw [← SingularBordismGroup.map_comp,
      SingularBordismGroup.map_eq_of_homotopic e.right_inv, SingularBordismGroup.map_id]

end Space

/-- For a space with exactly one point, the oriented bordism group of the space is the oriented
bordism group of manifolds: an isomorphism carries the class of each map `M → X` to the class
of `M`. -/
theorem exists_addEquiv_bordismGroup (X : Type u) [TopologicalSpace X] [Unique X] (d : ℕ) :
    ∃ e : SingularBordismGroup X d ≃+ BordismGroup d,
      ∀ (M : ClosedOrientedManifold d) (f : C(M.carrier, X)),
        e (SingularBordismGroup.mk f) = BordismGroup.mk M :=
  ⟨SingularBordismGroup.equivBordismGroup X d, fun _ f =>
    SingularBordismGroup.equivBordismGroup_mk f⟩

/-- Forgetting the map is a homomorphism from the oriented bordism group of any space to the
oriented bordism group of manifolds. -/
theorem exists_toBordismGroup (X : Type u) [TopologicalSpace X] (d : ℕ) :
    ∃ φ : SingularBordismGroup X d →+ BordismGroup d,
      ∀ (M : ClosedOrientedManifold d) (f : C(M.carrier, X)),
        φ (SingularBordismGroup.mk f) = BordismGroup.mk M :=
  ⟨SingularBordismGroup.toBordismGroup X d, fun _ f =>
    SingularBordismGroup.toBordismGroup_mk f⟩

/-- The oriented bordism group of the empty space is trivial: only the empty manifold maps to
the empty space. -/
theorem subsingleton_of_isEmpty [IsEmpty X] : Subsingleton (SingularBordismGroup X d) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨M, f, rfl⟩ := SingularBordismGroup.exists_eq_mk x
  have hM : IsEmpty M.carrier := Function.isEmpty f
  let φ : M.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ (ClosedOrientedManifold.empty d).carrier :=
    { toEquiv := Equiv.equivOfIsEmpty _ _
      contMDiff_toFun := fun x => isEmptyElim x
      contMDiff_invFun := fun x => isEmptyElim x }
  let e : C((ClosedOrientedManifold.empty d).carrier, X) := f.comp ⟨φ.symm, φ.symm.continuous⟩
  have h := IsBordantMap.of_diffeo φ (fun x => isEmptyElim x) e
  have h' : e.comp ⟨φ, φ.continuous⟩ = f := ContinuousMap.ext fun x => isEmptyElim x
  rw [h'] at h
  exact (SingularBordismGroup.mk_eq_mk h).trans (SingularBordismGroup.mk_empty e)

/-! ### Dimension zero -/

/-- For a one-point space the signed count of points is an isomorphism from the oriented bordism
group of dimension zero onto the integers. -/
theorem exists_addEquiv_int (X : Type u) [TopologicalSpace X] [Unique X] :
    ∃ e : SingularBordismGroup X 0 ≃+ ℤ,
      ∀ (M : ClosedOrientedManifold 0) (f : C(M.carrier, X)),
        e (SingularBordismGroup.mk f) = signedCount M := by
  let φ : SingularBordismGroup X 0 →+ ℤ :=
    SingularBordismGroup.lift (fun M _ => signedCount M)
      (fun M N _ _ h => h.nonempty_bordism.elim fun W => signedCount_eq_of_bordism W)
      fun M N _ _ => signedCount_sum M N
  have hφ : ∀ (M : ClosedOrientedManifold 0) (f : C(M.carrier, X)),
      φ (SingularBordismGroup.mk f) = signedCount M := fun M f =>
    SingularBordismGroup.lift_mk _ _ _ f
  have hbij : Function.Bijective φ := by
    refine ⟨fun x y h => ?_, fun n => ?_⟩
    · obtain ⟨M, f, rfl⟩ := SingularBordismGroup.exists_eq_mk x
      obtain ⟨N, g, rfl⟩ := SingularBordismGroup.exists_eq_mk y
      rw [hφ, hφ] at h
      obtain ⟨W⟩ := nonempty_bordism_of_signedCount_eq h
      exact SingularBordismGroup.mk_eq_mk (IsBordantMap.of_subsingleton W)
    · obtain ⟨M, hM⟩ := exists_signedCount_eq n
      exact ⟨SingularBordismGroup.mk (ContinuousMap.const M.carrier default), (hφ M _).trans hM⟩
  exact ⟨AddEquiv.ofBijective φ hbij, hφ⟩

/-- The class of a positive point of `X` is not zero. -/
theorem mk_const_point_ne_zero (x : X) :
    SingularBordismGroup.mk (ContinuousMap.const point.carrier x) ≠ 0 := by
  intro h
  have hc : IsLocallyConstant fun _ : X => (1 : ℤ) := IsLocallyConstant.const 1
  have h1 := congrArg (SingularBordismGroup.weightedCountHom _ hc) h
  rw [SingularBordismGroup.weightedCountHom_mk_const_point, map_zero] at h1
  exact absurd h1 (by decide)

/-- The class of a positive point of `X` is not of order two. -/
theorem mk_const_point_add_mk_const_point_ne_zero (x : X) :
    SingularBordismGroup.mk (ContinuousMap.const point.carrier x) +
      SingularBordismGroup.mk (ContinuousMap.const point.carrier x) ≠ 0 := by
  intro h
  have hc : IsLocallyConstant fun _ : X => (1 : ℤ) := IsLocallyConstant.const 1
  have h1 := congrArg (SingularBordismGroup.weightedCountHom _ hc) h
  rw [map_add, SingularBordismGroup.weightedCountHom_mk_const_point, map_zero] at h1
  exact absurd h1 (by decide)

/-- The positive point and the negative point at the same place of `X` have different
classes. -/
theorem mk_const_point_ne_mk_const_negPoint (x : X) :
    SingularBordismGroup.mk (ContinuousMap.const point.carrier x) ≠
      SingularBordismGroup.mk (ContinuousMap.const negPoint.carrier x) := by
  intro h
  have hc : IsLocallyConstant fun _ : X => (1 : ℤ) := IsLocallyConstant.const 1
  have h1 := congrArg (SingularBordismGroup.weightedCountHom _ hc) h
  rw [SingularBordismGroup.weightedCountHom_mk_const_point,
    SingularBordismGroup.weightedCountHom_mk_const_negPoint] at h1
  exact absurd h1 (by decide)

/-- The positive point and the negative point at the same place of `X` bound an interval mapped
to that place: their classes add up to zero. -/
theorem mk_const_point_add_mk_const_negPoint (x : X) :
    SingularBordismGroup.mk (ContinuousMap.const point.carrier x) +
      SingularBordismGroup.mk (ContinuousMap.const negPoint.carrier x) = 0 := by
  have h : SingularBordismGroup.mk (ContinuousMap.const negPoint.carrier x) =
      -SingularBordismGroup.mk (ContinuousMap.const point.carrier x) :=
    mk_reverse (M := point) (ContinuousMap.const point.carrier x)
  rw [h, add_neg_cancel]

/-- Two points of `X` joined by a path have the same class. -/
theorem mk_const_point_eq_of_joined {x y : X} (h : Joined x y) :
    SingularBordismGroup.mk (ContinuousMap.const point.carrier x) =
      SingularBordismGroup.mk (ContinuousMap.const point.carrier y) := by
  obtain ⟨γ⟩ := h
  exact SingularBordismGroup.mk_eq_mk_of_homotopic
    ⟨{ toFun := fun p => γ p.1
       continuous_toFun := γ.continuous.comp continuous_fst
       map_zero_left := fun _ => γ.source
       map_one_left := fun _ => γ.target }⟩

/-- The two points of the discrete space of two points have different classes: the class of a
map depends on the map and not only on its manifold. -/
theorem mk_const_true_ne_mk_const_false :
    SingularBordismGroup.mk (ContinuousMap.const point.carrier true) ≠
      SingularBordismGroup.mk (ContinuousMap.const point.carrier false) := by
  intro h
  have hc : IsLocallyConstant fun b : Bool => if b then (1 : ℤ) else 0 :=
    IsLocallyConstant.of_discrete _
  have h1 := congrArg (SingularBordismGroup.weightedCountHom _ hc) h
  rw [SingularBordismGroup.weightedCountHom_mk_const_point,
    SingularBordismGroup.weightedCountHom_mk_const_point] at h1
  exact absurd h1 (by decide)

/-- The two points of the discrete space of two points, taken as maps from the positive point,
are not bordant, although they are defined on the same manifold. -/
theorem not_isBordantMap_const_true_const_false :
    ¬ IsBordantMap (ContinuousMap.const point.carrier true)
      (ContinuousMap.const point.carrier false) := fun h =>
  mk_const_true_ne_mk_const_false (SingularBordismGroup.mk_eq_mk_iff.2 h)

end BordismB.SingularBordismGroupSanity
