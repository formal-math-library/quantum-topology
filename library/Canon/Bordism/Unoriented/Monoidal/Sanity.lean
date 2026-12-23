/-
Tests of the symmetric monoidal structure of the unoriented bordism category.
-/
import Canon.Bordism.Unoriented.Monoidal
import Canon.Bordism.Unoriented.Witnesses.Interval
import Canon.Bordism.Unoriented.Witnesses.NonOrientable
import Canon.Bordism.Unoriented.Witnesses.ThreePoints
import Canon.Bordism.Unoriented.Witnesses.TwoIntervals
import Canon.Bordism.Witnesses.Interval
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Dual
import Canon.Lemmas.Bordism.PantsAssoc
import Canon.Lemmas.Bordism.PantsComm
import Canon.Lemmas.Bordism.Unoriented.CylinderJoin
import Canon.Lemmas.Bordism.Unoriented.Dual
import Canon.Lemmas.Bordism.Unoriented.ForgetBend
import Canon.Lemmas.Bordism.Unoriented.ForgetMonoidal
import Canon.Lemmas.Topology.SumComponentMem
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Tests: the symmetric monoidal structure of the unoriented bordism category

The tensor product, the unit and the braiding of the unoriented bordism category are computed on
classes of bordisms and on the classes which the cylinder construction attaches to
diffeomorphisms: the tensor product is the disjoint union, of manifolds and of classes of
bordisms, the unit object is the empty manifold, and the associativity and unit isomorphisms and
the braiding are attached to the diffeomorphisms which move the summands of a disjoint union.
The isomorphism attached to a diffeomorphism is the identity for the identity, composes as the
diffeomorphisms do, is inverted with the diffeomorphism, and is not the identity for the exchange
of two copies of a nonempty manifold.

The examples: two points are the tensor square of the point, the straight pair of intervals is
the tensor square of the interval, and the braiding of two points is the crossed pair of
intervals, which is not the identity; on three points the two neighbouring braidings do not
commute; the composite of two closed bordisms, two spheres or two Klein bottles, is their
disjoint union; every manifold is its own dual, through the cylinder bent to either side; in
dimension one, the circle with the pair of pants and the disc is a commutative monoid of the
unoriented bordism category.

The structure is compared with that of the oriented bordism category: forgetting the
orientations carries the tensor product, the unit and the four structure isomorphisms of the
oriented bordism category to those tested here.  What the comparison loses: the positive and the
negative point have the same underlying manifold, so the underlying manifold of their tensor
product is a tensor square.

The structure is also read on the bordisms themselves, without naming the diffeomorphisms: a
bordism joins a point of its incoming end to a point of its outgoing end when the two lie in one
connected component of its manifold.  A representative of a tensor product of two morphisms
joins the ends of each factor as that factor does and joins no end of one factor to an end of
the other; a representative of the braiding joins each point of `X ⊔ Y` to the same point in
the other summand of `Y ⊔ X`; representatives of the associativity and unit isomorphisms join
each point to itself in its own summand.  Each of these isomorphisms is the class of a cylinder
over its source whose far end is read through the map that moves the summands.

What fails: a tensor product of nonempty manifolds is not connected, a nonempty closed bordism
beside the identity of the empty manifold is not the identity, a nonempty manifold is not
isomorphic to the unit object, the braiding of a nonempty manifold with itself is not the
identity, whiskering it on the left is not whiskering it on the right, no representative of the
braiding of two points joins a point to itself, and the identity of two points is not a cylinder
read through the exchange.
-/

namespace Unoriented

namespace BordismB.MonoidalSanity

open CategoryTheory MonoidalCategory ClosedManifold

open _root_.BordismB (ClosedOrientedManifold forgetFunctor sphere circle pants disc)

open scoped Manifold ContDiff

variable {m : ℕ} {M N P M' N' P' : ClosedManifold m}

/-! ### Objects: disjoint unions and the empty manifold -/

/-- The manifold under a tensor product is the disjoint union of the manifolds under the two
factors, the first factor on the left. -/
theorem carrier_tensorObj (M N : ClosedManifold m) :
    (M ⊗ N).carrier = (M.carrier ⊕ N.carrier) :=
  rfl

/-- Every point of a tensor product is a point of the first factor or a point of the second. -/
theorem exists_eq_inl_or_exists_eq_inr (x : (M ⊗ N).carrier) :
    (∃ a : M.carrier, x = Sum.inl a) ∨ ∃ b : N.carrier, x = Sum.inr b := by
  rcases x with a | b
  exacts [Or.inl ⟨a, rfl⟩, Or.inr ⟨b, rfl⟩]

/-- A tensor product of two nonempty manifolds is not connected: it is a disjoint union, not a
product. -/
theorem not_connectedSpace_tensorObj (M N : ClosedManifold m) [Nonempty M.carrier]
    [Nonempty N.carrier] : ¬ ConnectedSpace (M ⊗ N).carrier := by
  intro h
  obtain ⟨a⟩ := ‹Nonempty M.carrier›
  obtain ⟨b⟩ := ‹Nonempty N.carrier›
  have h' : ConnectedSpace (M.carrier ⊕ N.carrier) := h
  have h1 : (Sum.inr b : M.carrier ⊕ N.carrier) ∈ connectedComponent (Sum.inl a) :=
    (PreconnectedSpace.connectedComponent_eq_univ
      (Sum.inl a : M.carrier ⊕ N.carrier)).symm ▸ Set.mem_univ _
  have h2 : connectedComponent (Sum.inl a : M.carrier ⊕ N.carrier) ⊆ Set.range Sum.inl :=
    IsClopen.connectedComponent_subset ⟨isClosed_range_inl, isOpen_range_inl⟩ ⟨a, rfl⟩
  obtain ⟨y, hy⟩ := h2 h1
  exact Sum.inl_ne_inr hy

/-- The unit object is the empty manifold. -/
theorem tensorUnit_eq_empty (m : ℕ) : 𝟙_ (ClosedManifold m) = empty m :=
  rfl

/-- The unit object has no point. -/
theorem isEmpty_carrier_tensorUnit (m : ℕ) : IsEmpty (𝟙_ (ClosedManifold m)).carrier :=
  inferInstanceAs (IsEmpty (empty m).carrier)

/-- A nonempty manifold is not isomorphic to the unit object: a bordism from the empty manifold
to a nonempty one has a point, so no gluing of it is the cylinder over the empty manifold. -/
theorem isEmpty_iso_tensorUnit (M : ClosedManifold m) [Nonempty M.carrier] :
    IsEmpty (M ≅ 𝟙_ (ClosedManifold m)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨W, hW⟩ := Hom.exists_rep e.inv
  obtain ⟨V, hV⟩ := Hom.exists_rep e.hom
  obtain ⟨X, j₁, j₂, hX⟩ := exists_isGluing W V
  have hc : e.inv ≫ e.hom = Hom.mk X := by
    rw [← hW, ← hV]
    exact Hom.mk_comp_mk_eq_of_isGluing hX
  rw [e.inv_hom_id] at hc
  obtain ⟨ψ, -⟩ := Hom.mk_eq_mk_iff.1 hc
  obtain ⟨x⟩ := ‹Nonempty M.carrier›
  exact (isEmpty_cylinder_empty m).false (ψ.symm (j₁ (W.outCollar (Manifold.halfLineMk 0, x))))

/-- The manifold which serves as the unit object has no point, in any dimension. -/
theorem isEmpty_carrier_empty (m : ℕ) : IsEmpty (empty m).carrier :=
  inferInstanceAs (IsEmpty Empty)

/-- Two points are the tensor square of the point. -/
theorem point_tensorObj_point : point ⊗ point = twoPoints :=
  rfl

/-- Three points are the tensor cube of the point, bracketed on the left. -/
theorem point_tensorObj_point_tensorObj_point : (point ⊗ point) ⊗ point = threePoints :=
  rfl

/-! ### Morphisms: disjoint unions of bordisms -/

/-- The tensor product of the classes of two bordisms is the class of their disjoint union. -/
theorem mk_tensorHom_mk (W : BordismB M N) (W' : BordismB M' N') :
    (Hom.mk W ⊗ₘ Hom.mk W' : M ⊗ M' ⟶ N ⊗ N') = Hom.mk (W.sum W') :=
  rfl

/-- Whiskering the class of a bordism on the left with `X` adds the cylinder over `X` on the
left. -/
theorem whiskerLeft_mk (X : ClosedManifold m) (W : BordismB M N) :
    X ◁ (Hom.mk W : M ⟶ N) = Hom.mk ((cylinder X).sum W) :=
  rfl

/-- Whiskering the class of a bordism on the right with `X` adds the cylinder over `X` on the
right. -/
theorem mk_whiskerRight (W : BordismB M N) (X : ClosedManifold m) :
    (Hom.mk W : M ⟶ N) ▷ X = Hom.mk (W.sum (cylinder X)) :=
  rfl

/-- The tensor product does not depend on the representatives: disjoint unions of equivalent
bordisms have the same class. -/
theorem mk_tensorHom_mk_eq_of_equiv {W V : BordismB M N} {W' V' : BordismB M' N'} (h : W.Equiv V)
    (h' : W'.Equiv V') : (Hom.mk W ⊗ₘ Hom.mk W' : M ⊗ M' ⟶ N ⊗ N') = Hom.mk (V.sum V') :=
  Hom.mk_eq_mk (h.sum h')

/-- The incoming collar of a disjoint union of bordisms, at a point of the tensor product of the
two incoming manifolds: the incoming collar of the first bordism on the first factor, and that
of the second bordism on the second. -/
theorem sum_inCollar (W : BordismB M N) (W' : BordismB M' N') (t : EuclideanHalfSpace 1)
    (p : (M ⊗ M').carrier) :
    (W.sum W').inCollar (t, p) =
      Sum.map (fun x => W.inCollar (t, x)) (fun x => W'.inCollar (t, x)) p := by
  rcases p with x | x <;> rfl

/-- The outgoing collar of a disjoint union of bordisms, at a point of the tensor product of the
two outgoing manifolds: the outgoing collar of the first bordism on the first factor, and that
of the second bordism on the second. -/
theorem sum_outCollar (W : BordismB M N) (W' : BordismB M' N') (t : EuclideanHalfSpace 1)
    (q : (N ⊗ N').carrier) :
    (W.sum W').outCollar (t, q) =
      Sum.map (fun y => W.outCollar (t, y)) (fun y => W'.outCollar (t, y)) q := by
  rcases q with y | y <;> rfl

/-- The disjoint union of bordisms is symmetric on representatives, collars included: exchanging
the two summands carries the incoming collar of `W ⊔ W'` to that of `W' ⊔ W`, at every depth of
the collar. -/
theorem swap_sum_inCollar (W : BordismB M N) (W' : BordismB M' N') (t : EuclideanHalfSpace 1)
    (p : (M.sum M').carrier) :
    Sum.swap ((W.sum W').inCollar (t, p)) = (W'.sum W).inCollar (t, Sum.swap p) := by
  rcases p with x | x <;> rfl

/-- The disjoint union of bordisms is symmetric on representatives also at the outgoing ends:
exchanging the two summands carries the outgoing collar of `W ⊔ W'` to that of `W' ⊔ W`. -/
theorem swap_sum_outCollar (W : BordismB M N) (W' : BordismB M' N') (t : EuclideanHalfSpace 1)
    (q : (N.sum N').carrier) :
    Sum.swap ((W.sum W').outCollar (t, q)) = (W'.sum W).outCollar (t, Sum.swap q) := by
  rcases q with y | y <;> rfl

/-- The tensor product of the classes attached to two diffeomorphisms `f : M ≃ N` and
`g : M' ≃ N'` is the class attached to their disjoint union `f ⊔ g : M ⊔ M' ≃ N ⊔ N'`. -/
theorem ofDiffeo_tensorHom_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (g : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) :
    ((Hom.ofDiffeo f : M ⟶ N) ⊗ₘ (Hom.ofDiffeo g : M' ⟶ N') : M ⊗ M' ⟶ N ⊗ N') =
      Hom.ofDiffeo (sumCongr f g) :=
  Hom.ofDiffeo_tensor_ofDiffeo f g

/-- Adding an identity in front forgets nothing of the second factor: if two diffeomorphisms give
the same class after that, they carry each point into the same component. -/
theorem apply_mem_connectedComponent_of_id_tensor_ofDiffeo_eq (M : ClosedManifold m)
    {f g : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier}
    (h : Hom.tensor (Hom.id M) (Hom.ofDiffeo f) = Hom.tensor (Hom.id M) (Hom.ofDiffeo g))
    (x : M'.carrier) : f x ∈ connectedComponent (g x) := by
  rw [← Hom.ofDiffeo_refl M, Hom.ofDiffeo_tensor_ofDiffeo, Hom.ofDiffeo_tensor_ofDiffeo] at h
  exact inr_mem_connectedComponent_inr_iff.1
    (Hom.apply_mem_connectedComponent_of_ofDiffeo_eq h (Sum.inr x))

/-- The disjoint union of the cylinders over `M` and `N` represents the identity of `M ⊗ N`:
it is equivalent to the cylinder over the disjoint union. -/
theorem mk_cylinder_sum_cylinder (M N : ClosedManifold m) :
    (Hom.mk ((cylinder M).sum (cylinder N)) : M ⊗ N ⟶ M ⊗ N) = 𝟙 (M ⊗ N) :=
  (mk_tensorHom_mk (cylinder M) (cylinder N)).symm.trans (id_tensorHom_id M N)

/-- The interchange law on representatives: gluing two disjoint unions along the disjoint union
of the middle manifolds gives the disjoint union of the two gluings. -/
theorem mk_tensorHom_mk_comp_of_isGluing {W₁ : BordismB M N} {W₂ : BordismB N P}
    {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    {W₁' : BordismB M' N'} {W₂' : BordismB N' P'} {X' : BordismB M' P'}
    {j₁' : W₁'.carrier → X'.carrier} {j₂' : W₂'.carrier → X'.carrier}
    (h : IsGluing W₁ W₂ X j₁ j₂) (h' : IsGluing W₁' W₂' X' j₁' j₂') :
    (Hom.mk W₁ ⊗ₘ Hom.mk W₁' : M ⊗ M' ⟶ N ⊗ N') ≫ (Hom.mk W₂ ⊗ₘ Hom.mk W₂') =
      Hom.mk (X.sum X') :=
  Hom.mk_comp_mk_eq_of_isGluing (h.sum h')

/-- The straight pair of intervals is the tensor square of the interval. -/
theorem mk_interval_tensorHom_mk_interval :
    (Hom.mk interval ⊗ₘ Hom.mk interval : point ⊗ point ⟶ point ⊗ point) = Hom.mk twoIntervals :=
  rfl

/-! ### The isomorphism attached to a diffeomorphism -/

/-- The isomorphism attached to the identity diffeomorphism is the identity isomorphism. -/
theorem isoOfDiffeo_refl (M : ClosedManifold m) :
    isoOfDiffeo (Diffeomorph.refl (𝓡 m) M.carrier ∞) = Iso.refl M :=
  Iso.ext (Hom.ofDiffeo_refl M)

/-- The isomorphisms attached to two composable diffeomorphisms compose to the isomorphism
attached to the composite diffeomorphism. -/
theorem isoOfDiffeo_trans (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier) :
    isoOfDiffeo f ≪≫ isoOfDiffeo g = isoOfDiffeo (f.trans g) :=
  Iso.ext (Hom.ofDiffeo_comp_ofDiffeo f g)

/-- The isomorphism attached to the inverse of a diffeomorphism is the inverse isomorphism. -/
theorem isoOfDiffeo_symm (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) :
    isoOfDiffeo f.symm = (isoOfDiffeo f).symm :=
  Iso.ext rfl

/-- The isomorphism attached to the exchange of the two copies of a nonempty manifold `M` in
`M ⊔ M` is not the identity: the isomorphism attached to a diffeomorphism of a manifold onto
itself remembers the diffeomorphism. -/
theorem isoOfDiffeo_sumComm_hom_ne_id (M : ClosedManifold m) [Nonempty M.carrier] :
    (isoOfDiffeo (sumComm M M)).hom ≠ 𝟙 (M.sum M) :=
  Hom.ofDiffeo_sumComm_ne_id M

/-- The disjoint union keeps what its second factor does: the identity of a nonempty manifold
`M` beside the exchange of two copies of `M` is not the identity of the three copies, as the
second and the third of them change places. -/
theorem id_tensor_ofDiffeo_sumComm_ne_id (M : ClosedManifold m) [Nonempty M.carrier] :
    Hom.tensor (Hom.id M) (Hom.ofDiffeo (sumComm M M)) ≠ Hom.id (M.sum (M.sum M)) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M.carrier›
  rw [← Hom.ofDiffeo_refl M, Hom.ofDiffeo_tensor_ofDiffeo, ← Hom.ofDiffeo_refl] at h
  exact inl_notMem_connectedComponent_inr (inr_mem_connectedComponent_inr_iff.1
    (Hom.apply_mem_connectedComponent_of_ofDiffeo_eq h (Sum.inr (Sum.inr x))))

/-- The disjoint union keeps closed components: a nonempty closed bordism beside the identity of
the empty manifold is not the identity. -/
theorem id_tensor_mk_ne_id_of_nonempty (W : BordismB (empty m) (empty m)) [Nonempty W.carrier] :
    Hom.tensor (Hom.id (empty m)) (Hom.mk W) ≠ Hom.id ((empty m).sum (empty m)) := by
  intro h
  obtain ⟨w⟩ := ‹Nonempty W.carrier›
  obtain ⟨ψ, -, -⟩ := Hom.mk_eq_mk_iff.1 h
  exact ((cylinderDiffeomorph ((empty m).sum (empty m)) (ψ (Sum.inr w))).2).elim isEmptyElim isEmptyElim

/-- The isomorphism attached to a diffeomorphism depends on the diffeomorphism, not only on the
two manifolds being diffeomorphic: two diffeomorphisms which give the same isomorphism carry each
point into the same component. -/
theorem apply_mem_connectedComponent_of_isoOfDiffeo_eq
    {f g : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier} (h : isoOfDiffeo f = isoOfDiffeo g)
    (x : M.carrier) : f x ∈ connectedComponent (g x) :=
  Hom.apply_mem_connectedComponent_of_ofDiffeo_eq (congrArg Iso.hom h) x

/-! ### The associativity and unit isomorphisms and the braiding -/

/-- The associativity isomorphism is the class of the bordism attached to a diffeomorphism
`(X ⊔ Y) ⊔ Z ≃ X ⊔ (Y ⊔ Z)` which moves no point out of its summand. -/
theorem exists_associator_hom_eq_ofDiffeo (X Y Z : ClosedManifold m) :
    ∃ f : ((X ⊗ Y) ⊗ Z).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (X ⊗ (Y ⊗ Z)).carrier,
      (α_ X Y Z).hom = Hom.ofDiffeo f ∧
        (∀ x : X.carrier, f (Sum.inl (Sum.inl x)) = Sum.inl x) ∧
        (∀ y : Y.carrier, f (Sum.inl (Sum.inr y)) = Sum.inr (Sum.inl y)) ∧
        ∀ z : Z.carrier, f (Sum.inr z) = Sum.inr (Sum.inr z) :=
  ⟨sumAssoc X Y Z, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The inverse of the associativity isomorphism is attached to the inverse diffeomorphism. -/
theorem associator_inv_eq_ofDiffeo (X Y Z : ClosedManifold m) :
    (α_ X Y Z).inv = Hom.ofDiffeo (sumAssoc X Y Z).symm :=
  rfl

/-- The left unit isomorphism is the class of the bordism attached to the diffeomorphism
`∅ ⊔ X ≃ X` which is the identity on `X`. -/
theorem exists_leftUnitor_hom_eq_ofDiffeo (X : ClosedManifold m) :
    ∃ f : (𝟙_ (ClosedManifold m) ⊗ X).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ X.carrier,
      (λ_ X).hom = Hom.ofDiffeo f ∧ ∀ x : X.carrier, f (Sum.inr x) = x :=
  ⟨emptySum X, rfl, fun _ => rfl⟩

/-- The right unit isomorphism is the class of the bordism attached to the diffeomorphism
`X ⊔ ∅ ≃ X` which is the identity on `X`. -/
theorem exists_rightUnitor_hom_eq_ofDiffeo (X : ClosedManifold m) :
    ∃ f : (X ⊗ 𝟙_ (ClosedManifold m)).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ X.carrier,
      (ρ_ X).hom = Hom.ofDiffeo f ∧ ∀ x : X.carrier, f (Sum.inl x) = x :=
  ⟨sumEmpty X, rfl, fun _ => rfl⟩

/-- The composite of the right unit isomorphism with the inverse of the left one is the class
attached to the canonical diffeomorphism `M ⊔ ∅ ≃ ∅ ⊔ M`. -/
theorem rightUnitor_hom_comp_leftUnitor_inv (M : ClosedManifold m) :
    (ρ_ M).hom ≫ (λ_ M).inv = Hom.ofDiffeo ((sumEmpty M).trans (emptySum M).symm) :=
  Hom.ofDiffeo_comp_ofDiffeo (sumEmpty M) (emptySum M).symm

/-- The braiding is the class of the bordism attached to the diffeomorphism `X ⊔ Y ≃ Y ⊔ X`
which exchanges the two summands. -/
theorem exists_braiding_hom_eq_ofDiffeo (X Y : ClosedManifold m) :
    ∃ f : (X ⊗ Y).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (Y ⊗ X).carrier,
      (β_ X Y).hom = Hom.ofDiffeo f ∧ (∀ x : X.carrier, f (Sum.inl x) = Sum.inr x) ∧
        ∀ y : Y.carrier, f (Sum.inr y) = Sum.inl y :=
  ⟨sumComm X Y, rfl, fun _ => rfl, fun _ => rfl⟩

/-- The inverse of the braiding of `X` and `Y` is the braiding of `Y` and `X`. -/
theorem braiding_inv_eq (X Y : ClosedManifold m) : (β_ X Y).inv = (β_ Y X).hom :=
  rfl

/-- The braiding is symmetric: exchanging the summands twice gives the identity. -/
theorem braiding_hom_comp_braiding_hom (X Y : ClosedManifold m) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  SymmetricCategory.symmetry X Y

/-- The braiding is natural: a disjoint union of bordisms followed by the exchange of its
outgoing ends is the exchange of the incoming ends followed by the disjoint union in the other
order. -/
theorem mk_sum_comp_braiding_hom (W : BordismB M N) (W' : BordismB M' N') :
    (Hom.mk (W.sum W') : M ⊗ M' ⟶ N ⊗ N') ≫ (β_ N N').hom =
      (β_ M M').hom ≫ Hom.mk (W'.sum W) := by
  have h := BraidedCategory.braiding_naturality (show M ⟶ N from Hom.mk W)
    (show M' ⟶ N' from Hom.mk W')
  exact h

/-- The braiding of a manifold with the empty manifold is made of the two unit isomorphisms. -/
theorem braiding_hom_tensorUnit (X : ClosedManifold m) :
    (β_ X (𝟙_ (ClosedManifold m))).hom = (ρ_ X).hom ≫ (λ_ X).inv :=
  braiding_tensorUnit_right X

/-- The symmetry of a nonempty manifold with itself is not the identity. -/
theorem braiding_hom_ne_id (M : ClosedManifold m) [Nonempty M.carrier] :
    (β_ M M).hom ≠ 𝟙 (M ⊗ M) :=
  Hom.ofDiffeo_sumComm_ne_id M

/-- The braiding of `M` with itself followed by the isomorphism attached to a diffeomorphism `g`
of `M ⊔ M` is the isomorphism attached to the exchange of the two copies followed by `g`: the
isomorphisms attached to diffeomorphisms compose in the order of the diffeomorphisms. -/
theorem braiding_hom_comp_isoOfDiffeo_hom (M : ClosedManifold m)
    (g : (M ⊗ M).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (M ⊗ M).carrier) :
    (β_ M M).hom ≫ (isoOfDiffeo g).hom = (isoOfDiffeo ((sumComm M M).trans g)).hom :=
  Hom.ofDiffeo_comp_ofDiffeo (sumComm M M) g

/-! ### The side of a whiskering -/

/-- Whiskering the exchange of two copies of `M` on the left by `M ⊔ M` fixes the first two of
the four copies of `M` and exchanges the last two: it is the class of the bordism attached to
the disjoint union of the identity of `M ⊔ M` and the exchange. -/
theorem whiskerLeft_braiding (M : ClosedManifold m) :
    (M ⊗ M) ◁ (β_ M M).hom =
      Hom.ofDiffeo (sumCongr (Diffeomorph.refl (𝓡 m) (M.sum M).carrier ∞) (sumComm M M)) :=
  Hom.ofDiffeo_tensor_ofDiffeo (Diffeomorph.refl (𝓡 m) (M.sum M).carrier ∞) (sumComm M M)

/-- Whiskering the exchange of two copies of `M` on the right by `M ⊔ M` exchanges the first two
of the four copies of `M` and fixes the last two. -/
theorem braiding_whiskerRight (M : ClosedManifold m) :
    (β_ M M).hom ▷ (M ⊗ M) =
      Hom.ofDiffeo (sumCongr (sumComm M M) (Diffeomorph.refl (𝓡 m) (M.sum M).carrier ∞)) :=
  Hom.ofDiffeo_tensor_ofDiffeo (sumComm M M) (Diffeomorph.refl (𝓡 m) (M.sum M).carrier ∞)

/-- For a nonempty manifold `M`, whiskering the exchange of two copies of `M` on the left by
`M ⊔ M` is not whiskering it on the right: the first carries the first copy of `M` to itself and
the second carries it to the second copy. -/
theorem whiskerLeft_braiding_ne_braiding_whiskerRight (M : ClosedManifold m)
    [Nonempty M.carrier] : (M ⊗ M) ◁ (β_ M M).hom ≠ (β_ M M).hom ▷ (M ⊗ M) := by
  rw [whiskerLeft_braiding, braiding_whiskerRight]
  intro h
  obtain ⟨x⟩ := ‹Nonempty M.carrier›
  let isFirst : (M.carrier ⊕ M.carrier) ⊕ (M.carrier ⊕ M.carrier) → Bool :=
    Sum.elim (Sum.elim (fun _ => true) fun _ => false) fun _ => false
  have hc : Continuous isFirst :=
    (continuous_const.sumElim continuous_const).sumElim continuous_const
  have h1 := Hom.apply_mem_connectedComponent_of_ofDiffeo_eq h (Sum.inl (Sum.inl x))
  have h2 := hc.image_connectedComponent_subset _ (Set.mem_image_of_mem _ h1)
  rw [connectedComponent_eq_singleton] at h2
  exact Bool.false_ne_true h2.symm

/-- Whiskering on the left keeps what the whiskered morphism does: the exchange of two copies of
a nonempty manifold `M`, whiskered by `M`, is not the identity of the three copies. -/
theorem whiskerLeft_braiding_hom_ne_id (M : ClosedManifold m) [Nonempty M.carrier] :
    M ◁ (β_ M M).hom ≠ 𝟙 (M ⊗ (M ⊗ M)) :=
  id_tensor_ofDiffeo_sumComm_ne_id M

/-- The braiding of a nonempty manifold `M` with itself is not the isomorphism attached to the
identity diffeomorphism of `M ⊔ M`, though both go from `M ⊔ M` to `M ⊔ M`: the isomorphism
remembers how the boundary is identified with the two ends. -/
theorem braiding_hom_ne_isoOfDiffeo_refl (M : ClosedManifold m) [Nonempty M.carrier] :
    (β_ M M).hom ≠ (isoOfDiffeo (Diffeomorph.refl (𝓡 m) (M ⊗ M).carrier ∞)).hom :=
  fun h => braiding_hom_ne_id M (h.trans (Hom.ofDiffeo_refl (M.sum M)))

/-! ### Closed bordisms -/

/-- The composite of two closed bordisms, which are endomorphisms of the unit object, is their
disjoint union, read as an endomorphism of the unit object through `∅ ⊔ ∅ ≃ ∅`. -/
theorem mk_comp_mk_of_closed (X Y : BordismB (empty m) (empty m)) :
    (Hom.mk X ≫ Hom.mk Y : 𝟙_ (ClosedManifold m) ⟶ 𝟙_ (ClosedManifold m)) =
      (λ_ (𝟙_ (ClosedManifold m))).inv ≫ Hom.mk (X.sum Y) ≫
        (λ_ (𝟙_ (ClosedManifold m))).hom := by
  have key : ∀ f g : 𝟙_ (ClosedManifold m) ⟶ 𝟙_ (ClosedManifold m),
      f ≫ g = (λ_ (𝟙_ (ClosedManifold m))).inv ≫ (f ⊗ₘ g) ≫
        (λ_ (𝟙_ (ClosedManifold m))).hom := by
    intro f g
    rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
      rightUnitor_naturality_assoc, ← unitors_equal, Iso.inv_hom_id_assoc]
  exact key (Hom.mk X) (Hom.mk Y)

/-- A tensor product keeps the closed components: a nonempty closed bordism beside the identity
of the unit object is not the identity. -/
theorem whiskerLeft_mk_ne_id_of_nonempty (W : BordismB (empty m) (empty m)) [Nonempty W.carrier] :
    𝟙_ (ClosedManifold m) ◁ (Hom.mk W : 𝟙_ (ClosedManifold m) ⟶ 𝟙_ (ClosedManifold m)) ≠
      𝟙 (𝟙_ (ClosedManifold m) ⊗ 𝟙_ (ClosedManifold m)) :=
  id_tensor_mk_ne_id_of_nonempty W

/-- Two spheres, as an endomorphism of the unit object, are the sphere composed with itself. -/
theorem mk_forget_sphere_comp_mk_forget_sphere (m : ℕ) :
    (Hom.mk (sphere m).forget ≫ Hom.mk (sphere m).forget :
        𝟙_ (ClosedManifold m) ⟶ 𝟙_ (ClosedManifold m)) =
      (λ_ (𝟙_ (ClosedManifold m))).inv ≫ Hom.mk ((sphere m).forget.sum (sphere m).forget) ≫
        (λ_ (𝟙_ (ClosedManifold m))).hom :=
  mk_comp_mk_of_closed (sphere m).forget (sphere m).forget

/-- Two Klein bottles, as an endomorphism of the unit object, are the Klein bottle composed with
itself. -/
theorem mk_kleinBottle_comp_mk_kleinBottle :
    (Hom.mk kleinBottle ≫ Hom.mk kleinBottle :
        𝟙_ (ClosedManifold 1) ⟶ 𝟙_ (ClosedManifold 1)) =
      (λ_ (𝟙_ (ClosedManifold 1))).inv ≫ Hom.mk (kleinBottle.sum kleinBottle) ≫
        (λ_ (𝟙_ (ClosedManifold 1))).hom :=
  mk_comp_mk_of_closed kleinBottle kleinBottle

/-! ### Two points: the straight and the crossed pair of intervals -/

/-- The straight pair of intervals is the identity of the tensor square of the point: the
interval is equivalent to the cylinder over the point, through `z ↦ (z, *)`. -/
theorem mk_twoIntervals_eq_id :
    (Hom.mk twoIntervals : point ⊗ point ⟶ point ⊗ point) = 𝟙 (point ⊗ point) := by
  have : Subsingleton point.carrier := inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  have h : interval.Equiv (cylinder point) := by
    refine equiv_cylinder_of_diffeomorph interval
      { toFun := fun z => (z, (0 : EuclideanSpace ℝ (Fin 0)))
        invFun := fun p => p.1
        left_inv := fun _ => rfl
        right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
        contMDiff_toFun := contMDiff_id.prodMk contMDiff_const
        contMDiff_invFun := contMDiff_fst } (fun p => ?_) (fun p => ?_)
    · exact Prod.ext rfl (Subsingleton.elim _ _)
    · exact Prod.ext rfl (Subsingleton.elim _ _)
  exact Hom.mk_eq_mk ((h.sum h).trans (cylinder_sum_equiv point point))

/-- The braiding of two points is the class of the crossed pair of intervals. -/
theorem braiding_hom_point_point :
    (β_ point point).hom = (Hom.mk crossedIntervals : point ⊗ point ⟶ point ⊗ point) := by
  have h : crossedIntervals.Equiv (twoIntervals.relabelOut (sumComm point point)) :=
    Equiv.of_forall (Diffeomorph.refl _ _ _) (fun p => rfl) (fun p => rfl)
  have h₁ : (Hom.mk twoIntervals : point ⊗ point ⟶ point ⊗ point) ≫ (β_ point point).hom =
      Hom.mk (twoIntervals.relabelOut (sumComm point point)) :=
    Hom.mk_comp_ofDiffeo twoIntervals _
  rw [mk_twoIntervals_eq_id, Category.id_comp] at h₁
  exact h₁.trans (Hom.mk_eq_mk h).symm

/-- The braiding of two points is not the straight pair of intervals. -/
theorem braiding_hom_point_point_ne :
    (β_ point point).hom ≠ (Hom.mk twoIntervals : point ⊗ point ⟶ point ⊗ point) := by
  rw [braiding_hom_point_point]
  exact fun h => not_equiv_twoIntervals_crossedIntervals (Hom.mk_eq_mk_iff.1 h.symm)

/-! ### Three points: the neighbouring braidings do not commute -/

/-- The braiding of the first two of three points is attached to the exchange of the first two
points. -/
theorem braiding_hom_whiskerRight_point :
    (β_ point point).hom ▷ point = Hom.ofDiffeo swapFirst := by
  change Hom.tensor (Hom.ofDiffeo (sumComm point point)) (Hom.id point) = _
  rw [← Hom.ofDiffeo_refl point, Hom.ofDiffeo_tensor_ofDiffeo]
  rfl

/-- The braiding of the last two of three points, moved to the left bracketing by the
associativity isomorphisms, is attached to the exchange of the last two points. -/
theorem associator_hom_comp_whiskerLeft_braiding_hom_comp_associator_inv :
    (α_ point point point).hom ≫ (point ◁ (β_ point point).hom) ≫ (α_ point point point).inv =
      Hom.ofDiffeo swapLast := by
  change (Hom.ofDiffeo (sumAssoc point point point)).comp
    ((Hom.tensor (Hom.id point) (Hom.ofDiffeo (sumComm point point))).comp
      (Hom.ofDiffeo (sumAssoc point point point).symm)) = _
  rw [← Hom.ofDiffeo_refl point, Hom.ofDiffeo_tensor_ofDiffeo, Hom.ofDiffeo_comp_ofDiffeo,
    Hom.ofDiffeo_comp_ofDiffeo]
  exact Hom.ofDiffeo_congr fun _ => rfl

/-- The two neighbouring braidings of three points do not commute. -/
theorem braiding_hom_whiskerRight_point_comp_ne :
    ((β_ point point).hom ▷ point) ≫
        ((α_ point point point).hom ≫ (point ◁ (β_ point point).hom) ≫
          (α_ point point point).inv) ≠
      ((α_ point point point).hom ≫ (point ◁ (β_ point point).hom) ≫
        (α_ point point point).inv) ≫ ((β_ point point).hom ▷ point) := by
  rw [braiding_hom_whiskerRight_point,
    associator_hom_comp_whiskerLeft_braiding_hom_comp_associator_inv]
  change (Hom.ofDiffeo swapFirst).comp (Hom.ofDiffeo swapLast) ≠
    (Hom.ofDiffeo swapLast).comp (Hom.ofDiffeo swapFirst)
  rw [Hom.ofDiffeo_comp_ofDiffeo, Hom.ofDiffeo_comp_ofDiffeo]
  intro h
  have h₁ : (Sum.inr (0 : EuclideanSpace ℝ (Fin 0)) : threePoints.carrier) ∈
      connectedComponent (Sum.inl (Sum.inr (0 : EuclideanSpace ℝ (Fin 0)))) :=
    Hom.apply_mem_connectedComponent_of_ofDiffeo_eq h
      (Sum.inl (Sum.inl (0 : EuclideanSpace ℝ (Fin 0))))
  have h₂ : connectedComponent
      (Sum.inl (Sum.inr (0 : EuclideanSpace ℝ (Fin 0))) : threePoints.carrier) ⊆
      Set.range Sum.inl :=
    IsClopen.connectedComponent_subset ⟨isClosed_range_inl, isOpen_range_inl⟩ ⟨_, rfl⟩
  obtain ⟨y, hy⟩ := h₂ h₁
  exact Sum.inl_ne_inr hy

/-! ### Duals -/

/-- Every manifold is its own dual: the cylinder over `M`, read as a bordism from the empty
manifold to `M ⊔ M` and as a bordism from `M ⊔ M` to the empty manifold, gives a coevaluation
and an evaluation which satisfy the two zigzag identities. -/
theorem exists_coevaluation_evaluation (M : ClosedManifold m) :
    ∃ (η : 𝟙_ (ClosedManifold m) ⟶ M ⊗ M) (ε : M ⊗ M ⟶ 𝟙_ (ClosedManifold m)),
      η = Hom.mk (cylinder M).bendIn ∧ ε = Hom.mk (cylinder M).bendOut ∧
        (η ▷ M) ≫ (α_ M M M).hom ≫ (M ◁ ε) = (λ_ M).hom ≫ (ρ_ M).inv ∧
        (M ◁ η) ≫ (α_ M M M).inv ≫ (ε ▷ M) = (ρ_ M).hom ≫ (λ_ M).inv :=
  ⟨_, _, rfl, rfl, Hom.zigzag M, Hom.zigzag_mate M⟩

/-- The unoriented bordism category is rigid, every manifold being its own right dual. -/
theorem rightDual_eq (M : ClosedManifold m) : Mᘁ = M :=
  rfl

/-- The evaluation of a nonempty manifold with itself is not an isomorphism: a gluing of a
bordism from the empty manifold with the bent cylinder has a point. -/
theorem not_isIso_evaluation (M : ClosedManifold m) [Nonempty M.carrier] :
    ¬ IsIso (ε_ M M) := by
  rintro ⟨g, -, hg⟩
  obtain ⟨V, rfl⟩ := Hom.exists_rep g
  obtain ⟨X, j₁, j₂, hX⟩ := exists_isGluing V (cylinder M).bendOut
  have hc : (Hom.mk V ≫ ε_ M M : 𝟙_ (ClosedManifold m) ⟶ 𝟙_ (ClosedManifold m)) = Hom.mk X :=
    Hom.mk_comp_mk_eq_of_isGluing hX
  rw [hc] at hg
  obtain ⟨ψ, -⟩ := Hom.mk_eq_mk_iff.1 hg
  obtain ⟨x⟩ := ‹Nonempty M.carrier›
  exact (isEmpty_cylinder_empty m).false
    (ψ (j₂ ((cylinder M).outCollar (Manifold.halfLineMk 0, x))))

/-! ### The oriented bordism category -/

section Forget

variable {A B A' B' : ClosedOrientedManifold m}

/-- The manifold underlying a tensor product of oriented manifolds is the tensor product of the
underlying manifolds. -/
theorem forget_tensorObj (A B : ClosedOrientedManifold m) :
    (A ⊗ B).forget = A.forget ⊗ B.forget :=
  rfl

/-- The manifold underlying the unit object of the oriented bordism category is the unit
object. -/
theorem forget_tensorUnit (m : ℕ) :
    (𝟙_ (ClosedOrientedManifold m)).forget = 𝟙_ (ClosedManifold m) :=
  rfl

/-- Forgetting the orientations carries the tensor product of the classes of two oriented
bordisms to the class of the disjoint union of the underlying bordisms. -/
theorem forgetFunctor_map_mk_tensorHom_mk (W : _root_.BordismB A B) (W' : _root_.BordismB A' B') :
    (forgetFunctor m).map
        (_root_.BordismB.Hom.mk W ⊗ₘ _root_.BordismB.Hom.mk W' : A ⊗ A' ⟶ B ⊗ B') =
      Hom.mk (W.forget.sum W'.forget) :=
  rfl

/-- Forgetting the orientations carries tensor products of morphisms to tensor products. -/
theorem forgetFunctor_map_tensorHom (f : A ⟶ B) (g : A' ⟶ B') :
    (forgetFunctor m).map (f ⊗ₘ g) = (forgetFunctor m).map f ⊗ₘ (forgetFunctor m).map g :=
  _root_.BordismB.forgetFunctor_map_tensorHom f g

/-- Forgetting the orientations carries the associativity isomorphism of three oriented
manifolds to that of the underlying manifolds. -/
theorem forgetFunctor_map_associator_hom (X Y Z : ClosedOrientedManifold m) :
    (forgetFunctor m).map (α_ X Y Z).hom = (α_ X.forget Y.forget Z.forget).hom :=
  rfl

/-- Forgetting the orientations carries the left unit isomorphism of an oriented manifold to
that of the underlying manifold. -/
theorem forgetFunctor_map_leftUnitor_hom (X : ClosedOrientedManifold m) :
    (forgetFunctor m).map (λ_ X).hom = (λ_ X.forget).hom :=
  rfl

/-- Forgetting the orientations carries the right unit isomorphism of an oriented manifold to
that of the underlying manifold. -/
theorem forgetFunctor_map_rightUnitor_hom (X : ClosedOrientedManifold m) :
    (forgetFunctor m).map (ρ_ X).hom = (ρ_ X.forget).hom :=
  rfl

/-- Forgetting the orientations carries the braiding of two oriented manifolds to that of the
underlying manifolds. -/
theorem forgetFunctor_map_braiding_hom (X Y : ClosedOrientedManifold m) :
    (forgetFunctor m).map (β_ X Y).hom = (β_ X.forget Y.forget).hom :=
  rfl

/-- The positive and the negative point have the same underlying manifold, the point, so the
manifold underlying the tensor product of a positive and a negative point is the tensor square
of the point. -/
theorem forget_point_tensorObj_negPoint :
    (_root_.BordismB.point ⊗ _root_.BordismB.negPoint).forget = point ⊗ point :=
  rfl

/-- Forgetting the orientations carries the evaluation of an oriented manifold with its
reverse, its dual in the oriented bordism category, to the evaluation of the underlying manifold
with itself. -/
theorem forgetFunctor_map_evaluation (A : ClosedOrientedManifold m) :
    (forgetFunctor m).map (ε_ A A.reverse) = ε_ A.forget A.forget :=
  rfl

end Forget

/-! ### Dimension one: the circle, the disc and the pair of pants -/

/-- The pair of pants is commutative: the braiding of two circles followed by the pair of pants
is the pair of pants. -/
theorem braiding_hom_comp_mk_forget_pants :
    (β_ circle.forget circle.forget).hom ≫
        (Hom.mk pants.forget : circle.forget ⊗ circle.forget ⟶ circle.forget) =
      Hom.mk pants.forget := by
  have h := congrArg (forgetFunctor 1).map _root_.BordismB.braiding_hom_comp_mk_pants
  rw [Functor.map_comp] at h
  exact h

/-- The disc is a left unit of the pair of pants: the disc on the first leg, followed by the
pair of pants, is the left unit isomorphism of the circle. -/
theorem mk_forget_disc_whiskerRight_comp_mk_forget_pants :
    ((Hom.mk disc.forget : 𝟙_ (ClosedManifold 1) ⟶ circle.forget) ▷ circle.forget) ≫
      (Hom.mk pants.forget : circle.forget ⊗ circle.forget ⟶ circle.forget) =
        (λ_ circle.forget).hom := by
  have h := congrArg (forgetFunctor 1).map _root_.BordismB.mk_disc_whiskerRight_comp_mk_pants
  rw [Functor.map_comp] at h
  exact h

/-- The disc is a right unit of the pair of pants: the disc on the second leg, followed by the
pair of pants, is the right unit isomorphism of the circle. -/
theorem whiskerLeft_mk_forget_disc_comp_mk_forget_pants :
    (circle.forget ◁ (Hom.mk disc.forget : 𝟙_ (ClosedManifold 1) ⟶ circle.forget)) ≫
      (Hom.mk pants.forget : circle.forget ⊗ circle.forget ⟶ circle.forget) =
        (ρ_ circle.forget).hom := by
  have h := congrArg (forgetFunctor 1).map _root_.BordismB.whiskerLeft_mk_disc_comp_mk_pants
  rw [Functor.map_comp] at h
  exact h

/-- The pair of pants is associative: two pairs of pants glued along the first leg of the second
are, through the associativity isomorphism of three circles, two pairs of pants glued along the
second leg. -/
theorem mk_forget_pants_whiskerRight_comp_mk_forget_pants :
    ((Hom.mk pants.forget : circle.forget ⊗ circle.forget ⟶ circle.forget) ▷ circle.forget) ≫
        (Hom.mk pants.forget : circle.forget ⊗ circle.forget ⟶ circle.forget) =
      (α_ circle.forget circle.forget circle.forget).hom ≫
        (circle.forget ◁
          (Hom.mk pants.forget : circle.forget ⊗ circle.forget ⟶ circle.forget)) ≫
        (Hom.mk pants.forget : circle.forget ⊗ circle.forget ⟶ circle.forget) := by
  have h := congrArg (forgetFunctor 1).map _root_.BordismB.mk_pants_whiskerRight_comp_mk_pants
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at h
  exact h

/-! ### Which points of the two ends a morphism joins -/

/-- The bordism `W` joins the point `x` of its incoming end to the point `y` of its outgoing
end: the two points, read in the manifold of `W` through the collars, lie in one connected
component of that manifold. -/
def Joins (W : BordismB M N) (x : M.carrier) (y : N.carrier) : Prop :=
  W.outCollar (Manifold.halfLineMk 0, y) ∈
    connectedComponent (W.inCollar (Manifold.halfLineMk 0, x))

/-- The direction of the class attached to a diffeomorphism `f : M ≃ N`: each of its
representatives joins the point `x` of `M` to the points of the component of `f x` in `N`, and
to no other point. -/
theorem joins_iff_of_mk_eq_ofDiffeo {f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier} {W : BordismB M N}
    (h : Hom.mk W = Hom.ofDiffeo f) (x : M.carrier) (y : N.carrier) :
    Joins W x y ↔ y ∈ connectedComponent (f x) :=
  (Hom.mk_eq_mk_iff.1 h).outCollar_mem_connectedComponent_iff_of_ofDiffeo x y

/-- Which points a bordism joins depends on its class only. -/
theorem joins_iff_of_mk_eq_mk {W W' : BordismB M N} (h : Hom.mk W = Hom.mk W') (x : M.carrier)
    (y : N.carrier) : Joins W x y ↔ Joins W' x y :=
  (Hom.mk_eq_mk_iff.1 h).outCollar_mem_connectedComponent_iff x y

/-- A tensor product of morphisms is their disjoint union: a bordism which represents the tensor
product of the classes of `W` and `W'` joins the ends of `W` as `W` does, the ends of `W'` as
`W'` does, and no end of the one to an end of the other. -/
theorem joins_tensorHom_iff {W : BordismB M N} {W' : BordismB M' N'}
    {V : BordismB (M ⊗ M') (N ⊗ N')}
    (h : Hom.mk V = (Hom.mk W ⊗ₘ Hom.mk W' : M ⊗ M' ⟶ N ⊗ N')) (x : M.carrier)
    (y : N.carrier) (x' : M'.carrier) (y' : N'.carrier) :
    (Joins V (Sum.inl x) (Sum.inl y) ↔ Joins W x y) ∧
      (Joins V (Sum.inr x') (Sum.inr y') ↔ Joins W' x' y') ∧
      ¬ Joins V (Sum.inl x) (Sum.inr y') ∧ ¬ Joins V (Sum.inr x') (Sum.inl y) := by
  have key (a : (M ⊗ M').carrier) (b : (N ⊗ N').carrier) : Joins V a b ↔ Joins (W.sum W') a b :=
    joins_iff_of_mk_eq_mk h a b
  exact ⟨(key _ _).trans inl_mem_connectedComponent_inl_iff,
    (key _ _).trans inr_mem_connectedComponent_inr_iff,
    fun hj => inr_notMem_connectedComponent_inl ((key _ _).1 hj),
    fun hj => inl_notMem_connectedComponent_inr ((key _ _).1 hj)⟩

/-- The braiding exchanges the summands: a bordism which represents the braiding of `X` and `Y`
joins each point of `X`, in the first summand of `X ⊔ Y`, to the points of its component of `X`
in the second summand of `Y ⊔ X`, each point of `Y` to the points of its component of `Y` in the
first summand, and no point of `X` to a point of `Y`. -/
theorem joins_braiding_iff {X Y : ClosedManifold m} {W : BordismB (X ⊗ Y) (Y ⊗ X)}
    (h : Hom.mk W = (β_ X Y).hom) (x x' : X.carrier) (y y' : Y.carrier) :
    (Joins W (Sum.inl x) (Sum.inr x') ↔ x' ∈ connectedComponent x) ∧
      (Joins W (Sum.inr y) (Sum.inl y') ↔ y' ∈ connectedComponent y) ∧
      ¬ Joins W (Sum.inl x) (Sum.inl y) ∧ ¬ Joins W (Sum.inr y) (Sum.inr x) := by
  have key := joins_iff_of_mk_eq_ofDiffeo (f := sumComm X Y) h
  exact ⟨(key _ _).trans inr_mem_connectedComponent_inr_iff,
    (key _ _).trans inl_mem_connectedComponent_inl_iff,
    fun hj => inl_notMem_connectedComponent_inr ((key _ _).1 hj),
    fun hj => inr_notMem_connectedComponent_inl ((key _ _).1 hj)⟩

/-- No bordism which represents the braiding of two points joins a point to itself: the first
point of the incoming end is joined to the second point of the outgoing end only. -/
theorem not_joins_braiding_point {W : BordismB (point ⊗ point) (point ⊗ point)}
    (h : Hom.mk W = (β_ point point).hom) (a b : point.carrier) :
    ¬ Joins W (Sum.inl a) (Sum.inl b) ∧ ¬ Joins W (Sum.inr a) (Sum.inr b) :=
  (joins_braiding_iff h a a b b).2.2.imp id fun hj hab => hj (by
    rwa [Subsingleton.elim a b, Subsingleton.elim b a] at hab ⊢)

/-- The associativity isomorphism moves no point out of its summand: a bordism which represents
it joins each point of `X`, `Y` or `Z` in `(X ⊔ Y) ⊔ Z` to the points of its component in the
same one of the three manifolds in `X ⊔ (Y ⊔ Z)`. -/
theorem joins_associator_iff {X Y Z : ClosedManifold m}
    {W : BordismB ((X ⊗ Y) ⊗ Z) (X ⊗ (Y ⊗ Z))} (h : Hom.mk W = (α_ X Y Z).hom)
    (x x' : X.carrier) (y y' : Y.carrier) (z z' : Z.carrier) :
    (Joins W (Sum.inl (Sum.inl x)) (Sum.inl x') ↔ x' ∈ connectedComponent x) ∧
      (Joins W (Sum.inl (Sum.inr y)) (Sum.inr (Sum.inl y')) ↔ y' ∈ connectedComponent y) ∧
      (Joins W (Sum.inr z) (Sum.inr (Sum.inr z')) ↔ z' ∈ connectedComponent z) := by
  have key := joins_iff_of_mk_eq_ofDiffeo (f := sumAssoc X Y Z) h
  exact ⟨(key _ _).trans inl_mem_connectedComponent_inl_iff,
    (key _ _).trans (inr_mem_connectedComponent_inr_iff.trans inl_mem_connectedComponent_inl_iff),
    (key _ _).trans (inr_mem_connectedComponent_inr_iff.trans inr_mem_connectedComponent_inr_iff)⟩

/-- The unit isomorphisms forget the empty summand: a bordism which represents the left unit
isomorphism of `X` joins each point of `X` in `∅ ⊔ X` to the points of its component in `X`, and
one which represents the right unit isomorphism does the same from `X ⊔ ∅`. -/
theorem joins_unitors_iff {X : ClosedManifold m} {W : BordismB (𝟙_ (ClosedManifold m) ⊗ X) X}
    {W' : BordismB (X ⊗ 𝟙_ (ClosedManifold m)) X} (h : Hom.mk W = (λ_ X).hom)
    (h' : Hom.mk W' = (ρ_ X).hom) (x x' : X.carrier) :
    (Joins W (Sum.inr x) x' ↔ x' ∈ connectedComponent x) ∧
      (Joins W' (Sum.inl x) x' ↔ x' ∈ connectedComponent x) :=
  ⟨joins_iff_of_mk_eq_ofDiffeo (f := emptySum X) h _ _,
    joins_iff_of_mk_eq_ofDiffeo (f := sumEmpty X) h' _ _⟩

/-- Whiskering on the left acts on the right-hand summand: a bordism which represents the
braiding of two points whiskered on the left by two points joins each of the first two of the
four points to itself and exchanges the last two. -/
theorem joins_whiskerLeft_braiding_point
    {W : BordismB ((point ⊗ point) ⊗ (point ⊗ point)) ((point ⊗ point) ⊗ (point ⊗ point))}
    (h : Hom.mk W = (point ⊗ point) ◁ (β_ point point).hom) (a : point.carrier) :
    Joins W (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl a)) ∧
      Joins W (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inr a)) ∧
      Joins W (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inr a)) ∧
      Joins W (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inl a)) := by
  obtain ⟨V, hV⟩ := Hom.exists_rep (𝟙 (point ⊗ point))
  obtain ⟨V', hV'⟩ := Hom.exists_rep (β_ point point).hom
  have h₁ : Hom.mk W = (Hom.mk V ⊗ₘ Hom.mk V' : (point ⊗ point) ⊗ (point ⊗ point) ⟶ _) := by
    rw [hV, hV']
    exact h
  have hV₀ : Hom.mk V = Hom.ofDiffeo (Diffeomorph.refl (𝓡 0) (point ⊗ point).carrier ∞) :=
    hV.trans (Hom.ofDiffeo_refl _).symm
  have e := joins_tensorHom_iff h₁
  have b := joins_iff_of_mk_eq_ofDiffeo hV₀
  have c := joins_braiding_iff hV'
  exact ⟨((e _ _ (Sum.inl a) (Sum.inl a)).1).2 ((b _ _).2 mem_connectedComponent),
    ((e _ _ (Sum.inl a) (Sum.inl a)).1).2 ((b _ _).2 mem_connectedComponent),
    ((e (Sum.inl a) (Sum.inl a) _ _).2.1).2 ((c a a a a).1.2 mem_connectedComponent),
    ((e (Sum.inl a) (Sum.inl a) _ _).2.1).2 ((c a a a a).2.1.2 mem_connectedComponent)⟩

/-! ### The structure isomorphisms as cylinders -/

/-- The bordism `V` from `M` to `N` is a cylinder over `M` read through `g`: a diffeomorphism
identifies its manifold with the product `[0, 1] × M`, so that the incoming end is `{0} × M`
and the point `y` of the outgoing end is the point `(1, g y)` of `{1} × M`. -/
def IsCylinderAlong (V : BordismB M N) (g : N.carrier → M.carrier) : Prop :=
  ∃ e : V.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Set.Icc (0 : ℝ) 1 × M.carrier),
    (∀ x : M.carrier, e (V.inCollar (Manifold.halfLineMk 0, x)) = (⟨0, by simp⟩, x)) ∧
      ∀ y : N.carrier, e (V.outCollar (Manifold.halfLineMk 0, y)) = (⟨1, by simp⟩, g y)

/-- The bordism attached to a diffeomorphism `f : M ≃ N` is a cylinder over `M` whose outgoing
end is read through the inverse of `f`: the point `f x` of `N` is the point `(1, x)`. -/
theorem isCylinderAlong_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) :
    IsCylinderAlong (ofDiffeo f) f.symm :=
  ⟨cylinderDiffeomorph M, fun x => cylinderDiffeomorph_ofDiffeo_inCollar_zero f x,
    fun y => cylinderDiffeomorph_ofDiffeo_outCollar_zero f y⟩

/-- The cylinder over `M` is a cylinder whose outgoing end is read through the identity map. -/
theorem isCylinderAlong_cylinder (M : ClosedManifold m) : IsCylinderAlong (cylinder M) id :=
  ⟨cylinderDiffeomorph M, fun x => cylinderDiffeomorph_inCollar_zero x,
    fun y => cylinderDiffeomorph_outCollar_zero y⟩

/-- A cylinder read through `g` joins the point `g y` of its incoming end to the point `y` of its
outgoing end: the two are the end points of the segment `[0, 1] × {g y}`. -/
theorem joins_of_isCylinderAlong {V : BordismB M N} {g : N.carrier → M.carrier}
    (h : IsCylinderAlong V g) (y : N.carrier) : Joins V (g y) y := by
  obtain ⟨e, hin, hout⟩ := h
  have hc : IsPreconnected (e.symm '' (Set.univ ×ˢ {g y})) :=
    (isPreconnected_univ.prod isPreconnected_singleton).image _ e.symm.continuous.continuousOn
  have h0 : V.inCollar (Manifold.halfLineMk 0, g y) ∈ e.symm '' (Set.univ ×ˢ {g y}) :=
    ⟨e (V.inCollar (Manifold.halfLineMk 0, g y)), by rw [hin]; exact ⟨Set.mem_univ _, rfl⟩,
      e.symm_apply_apply _⟩
  have h1 : V.outCollar (Manifold.halfLineMk 0, y) ∈ e.symm '' (Set.univ ×ˢ {g y}) :=
    ⟨e (V.outCollar (Manifold.halfLineMk 0, y)), by rw [hout]; exact ⟨Set.mem_univ _, rfl⟩,
      e.symm_apply_apply _⟩
  exact hc.subset_connectedComponent h0 h1

/-- The braiding of `X` and `Y` is the class of a cylinder over `X ⊔ Y` whose outgoing end
`{1} × (X ⊔ Y)` is read through the exchange of the two summands. -/
theorem exists_mk_eq_braiding_hom_isCylinderAlong (X Y : ClosedManifold m) :
    ∃ V : BordismB (X ⊗ Y) (Y ⊗ X), Hom.mk V = (β_ X Y).hom ∧ IsCylinderAlong V Sum.swap :=
  ⟨_, rfl, isCylinderAlong_ofDiffeo (sumComm X Y)⟩

/-- The associativity isomorphism is the class of a cylinder over `(X ⊔ Y) ⊔ Z` whose outgoing
end is read through the bijection `X ⊔ (Y ⊔ Z) ≃ (X ⊔ Y) ⊔ Z` which moves no point out of its
summand. -/
theorem exists_mk_eq_associator_hom_isCylinderAlong (X Y Z : ClosedManifold m) :
    ∃ V : BordismB ((X ⊗ Y) ⊗ Z) (X ⊗ (Y ⊗ Z)), Hom.mk V = (α_ X Y Z).hom ∧
      IsCylinderAlong V (Equiv.sumAssoc X.carrier Y.carrier Z.carrier).symm :=
  ⟨_, rfl, isCylinderAlong_ofDiffeo (sumAssoc X Y Z)⟩

/-- The unit isomorphisms are the classes of cylinders over `∅ ⊔ X` and over `X ⊔ ∅` whose
outgoing end `X` is read through the inclusion of the summand `X`. -/
theorem exists_mk_eq_unitor_hom_isCylinderAlong (X : ClosedManifold m) :
    (∃ V : BordismB (𝟙_ (ClosedManifold m) ⊗ X) X,
        Hom.mk V = (λ_ X).hom ∧ IsCylinderAlong V Sum.inr) ∧
      ∃ V : BordismB (X ⊗ 𝟙_ (ClosedManifold m)) X,
        Hom.mk V = (ρ_ X).hom ∧ IsCylinderAlong V Sum.inl :=
  ⟨⟨_, rfl, isCylinderAlong_ofDiffeo (emptySum X)⟩, ⟨_, rfl, isCylinderAlong_ofDiffeo (sumEmpty X)⟩⟩

/-- The identity of two points is not the class of a cylinder read through the exchange: a
bordism in the class of the identity joins the first point to the first point only. -/
theorem not_isCylinderAlong_swap_of_mk_eq_id {V : BordismB (point ⊗ point) (point ⊗ point)}
    (h : Hom.mk V = 𝟙 (point ⊗ point)) : ¬ IsCylinderAlong V Sum.swap := by
  intro hV
  have hj := joins_of_isCylinderAlong hV (Sum.inr (0 : EuclideanSpace ℝ (Fin 0)))
  have h0 : Hom.mk V = Hom.ofDiffeo (Diffeomorph.refl (𝓡 0) (point ⊗ point).carrier ∞) :=
    h.trans (Hom.ofDiffeo_refl _).symm
  exact inr_notMem_connectedComponent_inl ((joins_iff_of_mk_eq_ofDiffeo h0 _ _).1 hj)

end BordismB.MonoidalSanity

end Unoriented
