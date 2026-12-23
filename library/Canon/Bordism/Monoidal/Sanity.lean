/-
Tests of the symmetric monoidal structure of the bordism category.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Monoidal
import Canon.Bordism.Witnesses.ThreePoints
import Canon.Bordism.Witnesses.TwoIntervals
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.CylinderJoin
import Canon.Lemmas.Bordism.PantsAssoc
import Canon.Lemmas.Bordism.PantsComm
import Canon.Lemmas.Topology.SumComponentMem
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Geometry.Manifold.Bordism

/-!
# Tests: the symmetric monoidal structure of the bordism category

The tensor product, the unit and the braiding of the bordism category are computed on classes of
bordisms and on the classes which the cylinder construction attaches to diffeomorphisms: the
tensor product is the disjoint union, of manifolds and of classes of bordisms, the unit object
is the empty manifold, and the associativity and unit isomorphisms and the braiding are attached
to the diffeomorphisms which move the summands of a disjoint union.

The cylinder construction itself: the bordism attached to a diffeomorphism `f : M ≃ N` is the
cylinder over `M` whose outgoing end `{1} × M` is read through `f`; the construction is
functorial, it may be built on either of the two manifolds, and the class attached to `f`
remembers the component to which `f` carries each point.  The braiding composes with the classes
attached to diffeomorphisms as the exchange of the summands composes with the diffeomorphisms.

The examples: two points are the tensor square of the point, the straight pair of intervals is
the tensor square of the interval, and the braiding of two points is the crossed pair of
intervals, which is not the identity; on three points the two neighbouring braidings do not
commute; the composite of two closed bordisms is their disjoint union; in dimension one, the
circle with the pair of pants and the disc is a commutative monoid of the bordism category.

What fails: a tensor product of nonempty manifolds is not connected, a nonempty manifold is not
isomorphic to the unit object, the braiding of a nonempty manifold with itself is not the
identity, and whiskering it on the left is not whiskering it on the right.

Which points are joined: a bordism joins a point of its incoming end to a point of its outgoing
end when the two lie in one component of it, and equivalent bordisms join the same points.  Every
bordism in the class of a disjoint union joins the ends of each of the two bordisms as that
bordism does and never an end of the one to an end of the other; every bordism in the braiding of
`X` and `Y` joins each point of `X` in `X ⊔ Y` to its own component of `X` in `Y ⊔ X`, and
likewise for the associativity and unit isomorphisms; on four points, the braiding of two points
whiskered on the left by two points fixes the first two and exchanges the last two.

The tensor product of objects as an oriented manifold: the two factors are open and closed pieces
which cover it, a map out of it is smooth, or preserves orientation, exactly when its
restrictions to the two factors are, its charts are the charts of the factors, no component
meets both factors, and forgetting the orientations gives the disjoint union of singular
manifolds of Mathlib; its orientation is the only one for which the inclusions of both factors
preserve orientation, and reversing it reverses both factors.  On points the signs are kept: in
`point ⊗ negPoint` the first point is positive and the second negative, their exchange does not
preserve orientation, the signed count of points is additive, and the bent interval is a bordism
from the unit object to `point ⊗ negPoint`.

On representatives: a bordism represents the tensor product of two classes exactly when it is,
near its boundary, the oriented disjoint union of representatives of the two classes, with their
own orientations and their own collars over the respective factors of the ends.

The structure isomorphisms as cylinders: diagram (2.17) is read on a bordism from `M` as an
orientation-preserving identification with the product `[0, 1] × M` under which the incoming end
is `{0} × M` and the outgoing end is `{1} × M` read through a map.  The braiding is the class of
such a cylinder over `X ⊔ Y` read through the exchange of the summands, and the associativity and
unit isomorphisms are classes of cylinders read through the canonical bijections; a cylinder
joins each point of its incoming end to the point of its outgoing end which is read as that
point, so no bordism in the class of the identity of two points is a cylinder read through the
exchange.
-/

namespace BordismB.MonoidalSanity

open CategoryTheory MonoidalCategory ClosedOrientedManifold

open scoped Manifold ContDiff

variable {m : ℕ} {M N P M' N' P' : ClosedOrientedManifold m}

/-! ### Objects: disjoint unions and the empty manifold -/

/-- The manifold under a tensor product is the disjoint union of the manifolds under the two
factors, the first factor on the left. -/
theorem carrier_tensorObj (M N : ClosedOrientedManifold m) :
    (M ⊗ N).carrier = (M.carrier ⊕ N.carrier) :=
  rfl

/-- A tensor product carries the two orientations of its factors. -/
theorem orientation_tensorObj (M N : ClosedOrientedManifold m) :
    (M ⊗ N).orientation = M.orientation.sum N.orientation :=
  rfl

/-- Every point of a tensor product is a point of the first factor or a point of the second. -/
theorem exists_eq_inl_or_exists_eq_inr (x : (M ⊗ N).carrier) :
    (∃ a : M.carrier, x = Sum.inl a) ∨ ∃ b : N.carrier, x = Sum.inr b := by
  rcases x with a | b
  exacts [Or.inl ⟨a, rfl⟩, Or.inr ⟨b, rfl⟩]

/-- The two factors sit in a tensor product with their own orientations: the inclusions of the
factors preserve orientation. -/
theorem preserves_inl_inr_tensorObj (M N : ClosedOrientedManifold m) :
    M.orientation.Preserves (M ⊗ N).orientation Sum.inl ∧
      N.orientation.Preserves (M ⊗ N).orientation Sum.inr :=
  ⟨Manifold.Orientation.preserves_inl _ _, Manifold.Orientation.preserves_inr _ _⟩

/-- A tensor product of two nonempty manifolds is not connected: it is a disjoint union, not a
product. -/
theorem not_connectedSpace_tensorObj (M N : ClosedOrientedManifold m) [Nonempty M.carrier]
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
theorem tensorUnit_eq_empty (m : ℕ) : 𝟙_ (ClosedOrientedManifold m) = empty m :=
  rfl

/-- The unit object has no point. -/
theorem isEmpty_carrier_tensorUnit (m : ℕ) : IsEmpty (𝟙_ (ClosedOrientedManifold m)).carrier :=
  inferInstanceAs (IsEmpty (empty m).carrier)

/-- A nonempty manifold is not isomorphic to the unit object: a bordism from the empty manifold
to a nonempty one has a point, so no gluing of it is the cylinder over the empty manifold. -/
theorem isEmpty_iso_tensorUnit (M : ClosedOrientedManifold m) [Nonempty M.carrier] :
    IsEmpty (M ≅ 𝟙_ (ClosedOrientedManifold m)) := by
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
theorem whiskerLeft_mk (X : ClosedOrientedManifold m) (W : BordismB M N) :
    X ◁ (Hom.mk W : M ⟶ N) = Hom.mk ((cylinder X).sum W) :=
  rfl

/-- Whiskering the class of a bordism on the right with `X` adds the cylinder over `X` on the
right. -/
theorem mk_whiskerRight (W : BordismB M N) (X : ClosedOrientedManifold m) :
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

/-- The tensor product of the classes attached to two orientation-preserving diffeomorphisms
`f : M ≃ N` and `g : M' ≃ N'` is the class attached to their disjoint union
`f ⊔ g : M ⊔ M' ≃ N ⊔ N'`. -/
theorem ofDiffeo_tensorHom_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (g : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (hg : M'.orientation.Preserves N'.orientation g) :
    ((Hom.ofDiffeo f hf : M ⟶ N) ⊗ₘ (Hom.ofDiffeo g hg : M' ⟶ N') : M ⊗ M' ⟶ N ⊗ N') =
      Hom.ofDiffeo (sumCongr f g) (preserves_sumCongr hf hg) :=
  Hom.ofDiffeo_tensor_ofDiffeo f hf g hg

/-- The disjoint union of the cylinders over `M` and `N` represents the identity of `M ⊗ N`:
it is equivalent to the cylinder over the disjoint union. -/
theorem mk_cylinder_sum_cylinder (M N : ClosedOrientedManifold m) :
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

/-! ### The cylinder construction -/

/-- The manifold under a disjoint union of bordisms is the disjoint union of the manifolds under
the two bordisms, the first bordism on the left. -/
theorem carrier_sum (W : BordismB M N) (W' : BordismB M' N') :
    (W.sum W').carrier = (W.carrier ⊕ W'.carrier) :=
  rfl

/-- A disjoint union of bordisms carries the orientations of the two bordisms. -/
theorem orientation_sum (W : BordismB M N) (W' : BordismB M' N') :
    (W.sum W').orientation = W.orientation.sum W'.orientation :=
  rfl

/-- The class attached to an orientation-preserving diffeomorphism `f : M ≃ N` is the class of
the cylinder over `M` whose outgoing end is relabelled through `f`. -/
theorem ofDiffeo_eq_mk_relabelOut (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    (Hom.ofDiffeo f hf : M ⟶ N) = Hom.mk ((cylinder M).relabelOut f hf) :=
  rfl

/-- The two ends of the bordism attached to `f : M ≃ N`, read in the product `[0, 1] × M`: the
incoming end is `{0} × M`, and the outgoing end is `{1} × M` parametrised by `N` through `f`, so
that `y` sits at `(1, f⁻¹ y)`. -/
theorem cylinderDiffeomorph_ofDiffeo_collar_zero (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (x : M.carrier) (y : N.carrier) :
    cylinderDiffeomorph M ((ofDiffeo f hf).inCollar (Manifold.halfLineMk 0, x)) =
        (⟨0, by simp⟩, x) ∧
      cylinderDiffeomorph M ((ofDiffeo f hf).outCollar (Manifold.halfLineMk 0, y)) =
        (⟨1, by simp⟩, f.symm y) :=
  ⟨cylinderDiffeomorph_inCollar_zero x, cylinderDiffeomorph_ofDiffeo_outCollar_zero f hf y⟩

/-- The cylinder construction is functorial: the classes attached to two composable
diffeomorphisms compose to the class attached to the composite. -/
theorem ofDiffeo_comp_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier)
    (hg : N.orientation.Preserves P.orientation g) :
    ((Hom.ofDiffeo f hf : M ⟶ N) ≫ (Hom.ofDiffeo g hg : N ⟶ P) : M ⟶ P) =
      Hom.ofDiffeo (f.trans g) (preserves_trans hf hg) :=
  Hom.ofDiffeo_comp_ofDiffeo f hf g hg

/-- The class attached to the identity diffeomorphism is the identity, the class of the
cylinder. -/
theorem ofDiffeo_refl (M : ClosedOrientedManifold m) :
    (Hom.ofDiffeo (Diffeomorph.refl (𝓡 m) M.carrier ∞) (preserves_refl M) : M ⟶ M) = 𝟙 M :=
  Hom.ofDiffeo_refl M

/-- The class attached to `f : M ≃ N` may be built on either manifold: it is also the class of
the cylinder over `N` whose incoming end is relabelled through `f`. -/
theorem ofDiffeo_eq_mk_relabelIn (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    (Hom.ofDiffeo f hf : M ⟶ N) = Hom.mk ((cylinder N).relabelIn f hf) :=
  Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder f hf)

/-- The class attached to a diffeomorphism remembers where the components go: the classes
attached to `f, g : M ≃ N` are equal only if `f` and `g` carry every point of `M` into the same
connected component of `N`. -/
theorem apply_mem_connectedComponent_of_ofDiffeo_eq
    {f g : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier} {hf : M.orientation.Preserves N.orientation f}
    {hg : M.orientation.Preserves N.orientation g}
    (h : (Hom.ofDiffeo f hf : M ⟶ N) = Hom.ofDiffeo g hg) (x : M.carrier) :
    f x ∈ connectedComponent (g x) :=
  Hom.apply_mem_connectedComponent_of_ofDiffeo_eq h x

/-- The isomorphisms attached to diffeomorphisms compose as the diffeomorphisms do. -/
theorem isoOfDiffeo_trans (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier)
    (hg : N.orientation.Preserves P.orientation g) :
    isoOfDiffeo f hf ≪≫ isoOfDiffeo g hg = isoOfDiffeo (f.trans g) (preserves_trans hf hg) :=
  Iso.ext (Hom.ofDiffeo_comp_ofDiffeo f hf g hg)

/-- The isomorphism attached to the identity diffeomorphism is the identity. -/
theorem isoOfDiffeo_refl (M : ClosedOrientedManifold m) :
    isoOfDiffeo (Diffeomorph.refl (𝓡 m) M.carrier ∞) (preserves_refl M) = Iso.refl M :=
  Iso.ext (Hom.ofDiffeo_refl M)

/-- The isomorphism attached to the inverse of a diffeomorphism is the inverse isomorphism. -/
theorem isoOfDiffeo_symm (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    isoOfDiffeo f.symm (preserves_symm f hf) = (isoOfDiffeo f hf).symm :=
  Iso.ext rfl

/-- The cylinder construction is functorial and compatible with disjoint unions: the composite
of the tensor products of the classes attached to `f`, `f'` and to `g`, `g'` is the class attached
to the disjoint union of the composites `g ∘ f` and `g' ∘ f'`. -/
theorem ofDiffeo_tensorHom_ofDiffeo_comp (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier)
    (hg : N.orientation.Preserves P.orientation g)
    (f' : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (hf' : M'.orientation.Preserves N'.orientation f')
    (g' : N'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P'.carrier)
    (hg' : N'.orientation.Preserves P'.orientation g') :
    (((Hom.ofDiffeo f hf : M ⟶ N) ⊗ₘ (Hom.ofDiffeo f' hf' : M' ⟶ N') : M ⊗ M' ⟶ N ⊗ N') ≫
        ((Hom.ofDiffeo g hg : N ⟶ P) ⊗ₘ (Hom.ofDiffeo g' hg' : N' ⟶ P')) : M ⊗ M' ⟶ P ⊗ P') =
      Hom.ofDiffeo (sumCongr (f.trans g) (f'.trans g'))
        (preserves_sumCongr (preserves_trans hf hg) (preserves_trans hf' hg')) := by
  rw [tensorHom_comp_tensorHom, ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo]
  exact ofDiffeo_tensorHom_ofDiffeo _ _ _ _

/-- The tensor product of the isomorphisms attached to two diffeomorphisms `f : M ≃ N` and
`g : M' ≃ N'` is the isomorphism attached to their disjoint union `f ⊔ g : M ⊔ M' ≃ N ⊔ N'`. -/
theorem isoOfDiffeo_tensorIso_isoOfDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (g : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (hg : M'.orientation.Preserves N'.orientation g) :
    (isoOfDiffeo f hf ⊗ᵢ isoOfDiffeo g hg : M ⊗ M' ≅ N ⊗ N') =
      isoOfDiffeo (sumCongr f g) (preserves_sumCongr hf hg) :=
  Iso.ext (ofDiffeo_tensorHom_ofDiffeo f hf g hg)

/-! ### The associativity and unit isomorphisms and the braiding -/

/-- The associativity isomorphism is the class of the bordism attached to a diffeomorphism
`(X ⊔ Y) ⊔ Z ≃ X ⊔ (Y ⊔ Z)` which moves no point out of its summand. -/
theorem exists_associator_hom_eq_ofDiffeo (X Y Z : ClosedOrientedManifold m) :
    ∃ (f : ((X ⊗ Y) ⊗ Z).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (X ⊗ (Y ⊗ Z)).carrier)
      (hf : ((X ⊗ Y) ⊗ Z).orientation.Preserves (X ⊗ (Y ⊗ Z)).orientation f),
      (α_ X Y Z).hom = Hom.ofDiffeo f hf ∧
        (∀ x : X.carrier, f (Sum.inl (Sum.inl x)) = Sum.inl x) ∧
        (∀ y : Y.carrier, f (Sum.inl (Sum.inr y)) = Sum.inr (Sum.inl y)) ∧
        ∀ z : Z.carrier, f (Sum.inr z) = Sum.inr (Sum.inr z) :=
  ⟨sumAssoc X Y Z, preserves_sumAssoc X Y Z, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The inverse of the associativity isomorphism is attached to the inverse diffeomorphism. -/
theorem associator_inv_eq_ofDiffeo (X Y Z : ClosedOrientedManifold m) :
    (α_ X Y Z).inv = Hom.ofDiffeo (sumAssoc X Y Z).symm (preserves_sumAssoc_symm X Y Z) :=
  rfl

/-- The left unit isomorphism is the class of the bordism attached to the diffeomorphism
`∅ ⊔ X ≃ X` which is the identity on `X`. -/
theorem exists_leftUnitor_hom_eq_ofDiffeo (X : ClosedOrientedManifold m) :
    ∃ (f : (𝟙_ (ClosedOrientedManifold m) ⊗ X).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ X.carrier)
      (hf : (𝟙_ (ClosedOrientedManifold m) ⊗ X).orientation.Preserves X.orientation f),
      (λ_ X).hom = Hom.ofDiffeo f hf ∧ ∀ x : X.carrier, f (Sum.inr x) = x :=
  ⟨emptySum X, preserves_emptySum X, rfl, fun _ => rfl⟩

/-- The right unit isomorphism is the class of the bordism attached to the diffeomorphism
`X ⊔ ∅ ≃ X` which is the identity on `X`. -/
theorem exists_rightUnitor_hom_eq_ofDiffeo (X : ClosedOrientedManifold m) :
    ∃ (f : (X ⊗ 𝟙_ (ClosedOrientedManifold m)).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ X.carrier)
      (hf : (X ⊗ 𝟙_ (ClosedOrientedManifold m)).orientation.Preserves X.orientation f),
      (ρ_ X).hom = Hom.ofDiffeo f hf ∧ ∀ x : X.carrier, f (Sum.inl x) = x :=
  ⟨sumEmpty X, preserves_sumEmpty X, rfl, fun _ => rfl⟩

/-- The composite of the right unit isomorphism with the inverse of the left one is the class
attached to the canonical diffeomorphism `M ⊔ ∅ ≃ ∅ ⊔ M`. -/
theorem rightUnitor_hom_comp_leftUnitor_inv (M : ClosedOrientedManifold m) :
    (ρ_ M).hom ≫ (λ_ M).inv =
      Hom.ofDiffeo ((sumEmpty M).trans (emptySum M).symm)
        (preserves_trans (preserves_sumEmpty M) (preserves_symm _ (preserves_emptySum M))) :=
  Hom.ofDiffeo_comp_ofDiffeo (sumEmpty M) (preserves_sumEmpty M) (emptySum M).symm
    (preserves_symm _ (preserves_emptySum M))

/-- The braiding is the class of the bordism attached to the diffeomorphism `X ⊔ Y ≃ Y ⊔ X`
which exchanges the two summands. -/
theorem exists_braiding_hom_eq_ofDiffeo (X Y : ClosedOrientedManifold m) :
    ∃ (f : (X ⊗ Y).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (Y ⊗ X).carrier)
      (hf : (X ⊗ Y).orientation.Preserves (Y ⊗ X).orientation f),
      (β_ X Y).hom = Hom.ofDiffeo f hf ∧ (∀ x : X.carrier, f (Sum.inl x) = Sum.inr x) ∧
        ∀ y : Y.carrier, f (Sum.inr y) = Sum.inl y :=
  ⟨sumComm X Y, preserves_sumComm X Y, rfl, fun _ => rfl, fun _ => rfl⟩

/-- The inverse of the braiding of `X` and `Y` is the braiding of `Y` and `X`. -/
theorem braiding_inv_eq (X Y : ClosedOrientedManifold m) : (β_ X Y).inv = (β_ Y X).hom :=
  rfl

/-- The braiding is symmetric: exchanging the summands twice gives the identity. -/
theorem braiding_hom_comp_braiding_hom (X Y : ClosedOrientedManifold m) :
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

/-- The braiding followed by the class attached to an orientation-preserving diffeomorphism `g`
of `Y ⊔ X` onto `P` is the class attached to the exchange of the summands followed by `g`. -/
theorem braiding_hom_comp_ofDiffeo (X Y : ClosedOrientedManifold m)
    (g : (Y ⊗ X).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier)
    (hg : (Y ⊗ X).orientation.Preserves P.orientation g) :
    (β_ X Y).hom ≫ (Hom.ofDiffeo g hg : Y ⊗ X ⟶ P) =
      Hom.ofDiffeo ((sumComm X Y).trans g) (preserves_trans (preserves_sumComm X Y) hg) :=
  Hom.ofDiffeo_comp_ofDiffeo (sumComm X Y) (preserves_sumComm X Y) g hg

/-- The braiding of `M` with itself followed by the isomorphism attached to an
orientation-preserving diffeomorphism `g` of `M ⊔ M` is the isomorphism attached to the exchange
of the two copies followed by `g`: the isomorphisms attached to diffeomorphisms compose in the
order of the diffeomorphisms. -/
theorem braiding_hom_comp_isoOfDiffeo_hom (M : ClosedOrientedManifold m)
    (g : (M ⊗ M).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (M ⊗ M).carrier)
    (hg : (M ⊗ M).orientation.Preserves (M ⊗ M).orientation g) :
    (β_ M M).hom ≫ (isoOfDiffeo g hg).hom =
      (isoOfDiffeo ((sumComm M M).trans g) (preserves_trans (preserves_sumComm M M) hg)).hom :=
  Hom.ofDiffeo_comp_ofDiffeo (sumComm M M) (preserves_sumComm M M) g hg

/-- The braiding of a manifold with the empty manifold is made of the two unit isomorphisms. -/
theorem braiding_hom_tensorUnit (X : ClosedOrientedManifold m) :
    (β_ X (𝟙_ (ClosedOrientedManifold m))).hom = (ρ_ X).hom ≫ (λ_ X).inv :=
  braiding_tensorUnit_right X

/-- The symmetry of a nonempty manifold with itself is not the identity. -/
theorem braiding_hom_ne_id (M : ClosedOrientedManifold m) [Nonempty M.carrier] :
    (β_ M M).hom ≠ 𝟙 (M ⊗ M) :=
  Hom.ofDiffeo_sumComm_ne_id M

/-! ### The side of a whiskering -/

/-- Whiskering the exchange of two copies of `M` on the left by `M ⊔ M` fixes the first two of
the four copies of `M` and exchanges the last two: it is the class of the bordism attached to
the disjoint union of the identity of `M ⊔ M` and the exchange. -/
theorem whiskerLeft_braiding (M : ClosedOrientedManifold m) :
    (M ⊗ M) ◁ (β_ M M).hom =
      Hom.ofDiffeo (sumCongr (Diffeomorph.refl (𝓡 m) (M.sum M).carrier ∞) (sumComm M M))
        (preserves_sumCongr (preserves_refl (M.sum M)) (preserves_sumComm M M)) :=
  Hom.ofDiffeo_tensor_ofDiffeo (Diffeomorph.refl (𝓡 m) (M.sum M).carrier ∞)
    (preserves_refl (M.sum M)) (sumComm M M) (preserves_sumComm M M)

/-- Whiskering the exchange of two copies of `M` on the right by `M ⊔ M` exchanges the first two
of the four copies of `M` and fixes the last two. -/
theorem braiding_whiskerRight (M : ClosedOrientedManifold m) :
    (β_ M M).hom ▷ (M ⊗ M) =
      Hom.ofDiffeo (sumCongr (sumComm M M) (Diffeomorph.refl (𝓡 m) (M.sum M).carrier ∞))
        (preserves_sumCongr (preserves_sumComm M M) (preserves_refl (M.sum M))) :=
  Hom.ofDiffeo_tensor_ofDiffeo (sumComm M M) (preserves_sumComm M M)
    (Diffeomorph.refl (𝓡 m) (M.sum M).carrier ∞) (preserves_refl (M.sum M))

/-- For a nonempty manifold `M`, whiskering the exchange of two copies of `M` on the left by
`M ⊔ M` is not whiskering it on the right: the first carries the first copy of `M` to itself and
the second carries it to the second copy. -/
theorem whiskerLeft_braiding_ne_braiding_whiskerRight (M : ClosedOrientedManifold m)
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

/-! ### Closed bordisms -/

/-- The composite of two closed bordisms, which are endomorphisms of the unit object, is their
disjoint union, read as an endomorphism of the unit object through `∅ ⊔ ∅ ≃ ∅`. -/
theorem mk_comp_mk_of_closed (X Y : BordismB (empty m) (empty m)) :
    (Hom.mk X ≫ Hom.mk Y : 𝟙_ (ClosedOrientedManifold m) ⟶ 𝟙_ (ClosedOrientedManifold m)) =
      (λ_ (𝟙_ (ClosedOrientedManifold m))).inv ≫ Hom.mk (X.sum Y) ≫
        (λ_ (𝟙_ (ClosedOrientedManifold m))).hom := by
  have key : ∀ f g : 𝟙_ (ClosedOrientedManifold m) ⟶ 𝟙_ (ClosedOrientedManifold m),
      f ≫ g = (λ_ (𝟙_ (ClosedOrientedManifold m))).inv ≫ (f ⊗ₘ g) ≫
        (λ_ (𝟙_ (ClosedOrientedManifold m))).hom := by
    intro f g
    rw [tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
      rightUnitor_naturality_assoc, ← unitors_equal, Iso.inv_hom_id_assoc]
  exact key (Hom.mk X) (Hom.mk Y)

/-- Two spheres, as an endomorphism of the unit object, are the sphere composed with itself. -/
theorem mk_sphere_comp_mk_sphere (m : ℕ) :
    (Hom.mk (sphere m) ≫ Hom.mk (sphere m) :
        𝟙_ (ClosedOrientedManifold m) ⟶ 𝟙_ (ClosedOrientedManifold m)) =
      (λ_ (𝟙_ (ClosedOrientedManifold m))).inv ≫ Hom.mk ((sphere m).sum (sphere m)) ≫
        (λ_ (𝟙_ (ClosedOrientedManifold m))).hom :=
  mk_comp_mk_of_closed (sphere m) (sphere m)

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
  have h : crossedIntervals.Equiv (twoIntervals.relabelOut (sumComm point point)
      (preserves_sumComm point point)) :=
    Equiv.of_forall (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
      (fun p => rfl) (fun p => rfl)
  have h₁ : (Hom.mk twoIntervals : point ⊗ point ⟶ point ⊗ point) ≫ (β_ point point).hom =
      Hom.mk (twoIntervals.relabelOut (sumComm point point) (preserves_sumComm point point)) :=
    Hom.mk_comp_ofDiffeo twoIntervals _ _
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
    (β_ point point).hom ▷ point = Hom.ofDiffeo swapFirst preserves_swapFirst := by
  change Hom.tensor (Hom.ofDiffeo (sumComm point point) (preserves_sumComm point point))
    (Hom.id point) = _
  rw [← Hom.ofDiffeo_refl point, Hom.ofDiffeo_tensor_ofDiffeo]
  rfl

/-- The braiding of the last two of three points, moved to the left bracketing by the
associativity isomorphisms, is attached to the exchange of the last two points. -/
theorem associator_hom_comp_whiskerLeft_braiding_hom_comp_associator_inv :
    (α_ point point point).hom ≫ (point ◁ (β_ point point).hom) ≫ (α_ point point point).inv =
      Hom.ofDiffeo swapLast preserves_swapLast := by
  change (Hom.ofDiffeo (sumAssoc point point point) (preserves_sumAssoc point point point)).comp
    ((Hom.tensor (Hom.id point)
      (Hom.ofDiffeo (sumComm point point) (preserves_sumComm point point))).comp
      (Hom.ofDiffeo (sumAssoc point point point).symm
        (preserves_sumAssoc_symm point point point))) = _
  rw [← Hom.ofDiffeo_refl point, Hom.ofDiffeo_tensor_ofDiffeo, Hom.ofDiffeo_comp_ofDiffeo,
    Hom.ofDiffeo_comp_ofDiffeo]
  exact Hom.ofDiffeo_congr _ _ fun _ => rfl

/-- The two neighbouring braidings of three points do not commute. -/
theorem braiding_hom_whiskerRight_point_comp_ne :
    ((β_ point point).hom ▷ point) ≫
        ((α_ point point point).hom ≫ (point ◁ (β_ point point).hom) ≫
          (α_ point point point).inv) ≠
      ((α_ point point point).hom ≫ (point ◁ (β_ point point).hom) ≫
        (α_ point point point).inv) ≫ ((β_ point point).hom ▷ point) := by
  rw [braiding_hom_whiskerRight_point,
    associator_hom_comp_whiskerLeft_braiding_hom_comp_associator_inv]
  change (Hom.ofDiffeo swapFirst preserves_swapFirst).comp
      (Hom.ofDiffeo swapLast preserves_swapLast) ≠
    (Hom.ofDiffeo swapLast preserves_swapLast).comp (Hom.ofDiffeo swapFirst preserves_swapFirst)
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

/-! ### Dimension one: the circle, the disc and the pair of pants -/

/-- The pair of pants is commutative: the braiding of two circles followed by the pair of pants
is the pair of pants. -/
theorem braiding_hom_comp_mk_pants :
    (β_ circle circle).hom ≫ (Hom.mk pants : circle ⊗ circle ⟶ circle) = Hom.mk pants :=
  BordismB.braiding_hom_comp_mk_pants

/-- The disc is a left unit of the pair of pants: the disc on the first leg, followed by the
pair of pants, is the left unit isomorphism of the circle. -/
theorem mk_disc_whiskerRight_comp_mk_pants :
    ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ▷ circle) ≫
      (Hom.mk pants : circle ⊗ circle ⟶ circle) = (λ_ circle).hom :=
  BordismB.mk_disc_whiskerRight_comp_mk_pants

/-- The disc is a right unit of the pair of pants: the disc on the second leg, followed by the
pair of pants, is the right unit isomorphism of the circle. -/
theorem whiskerLeft_mk_disc_comp_mk_pants :
    (circle ◁ (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle)) ≫
      (Hom.mk pants : circle ⊗ circle ⟶ circle) = (ρ_ circle).hom :=
  BordismB.whiskerLeft_mk_disc_comp_mk_pants

/-- The pair of pants is associative: two pairs of pants glued along the first leg of the second
are, through the associativity isomorphism of three circles, two pairs of pants glued along the
second leg. -/
theorem mk_pants_whiskerRight_comp_mk_pants :
    ((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ circle) ≫
        (Hom.mk pants : circle ⊗ circle ⟶ circle) =
      (α_ circle circle circle).hom ≫ (circle ◁ (Hom.mk pants : circle ⊗ circle ⟶ circle)) ≫
        (Hom.mk pants : circle ⊗ circle ⟶ circle) :=
  BordismB.mk_pants_whiskerRight_comp_mk_pants

/-! ### Which points of the two ends a morphism joins -/

/-- The bordism `W` joins the point `x` of its incoming end to the point `y` of its outgoing
end: the two points lie in one connected component of the manifold of `W`. -/
def Joins (W : BordismB M N) (x : M.carrier) (y : N.carrier) : Prop :=
  W.outCollar (Manifold.halfLineMk 0, y) ∈
    connectedComponent (W.inCollar (Manifold.halfLineMk 0, x))

/-- The direction of the cylinder construction: every bordism which represents the morphism
attached to a diffeomorphism `f : M ≃ N` joins the point `x` of `M` to the points of the
component of `f x` in `N`, and to no others. -/
theorem joins_iff_of_mk_eq_ofDiffeo {f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier}
    {hf : M.orientation.Preserves N.orientation f} {W : BordismB M N}
    (h : Hom.mk W = Hom.ofDiffeo f hf) (x : M.carrier) (y : N.carrier) :
    Joins W x y ↔ y ∈ connectedComponent (f x) :=
  (Hom.mk_eq_mk_iff.1 h).outCollar_mem_connectedComponent_iff_of_ofDiffeo x y

/-- Every bordism which represents the disjoint union of the classes of `W` and `W'` joins the
ends of `W` as `W` does and the ends of `W'` as `W'` does, and joins no end of the one to an
end of the other. -/
theorem joins_tensorHom_iff {W : BordismB M N} {W' : BordismB M' N'}
    {V : BordismB (M ⊗ M') (N ⊗ N')}
    (h : Hom.mk V = (Hom.mk W ⊗ₘ Hom.mk W' : M ⊗ M' ⟶ N ⊗ N')) (x : M.carrier)
    (y : N.carrier) (x' : M'.carrier) (y' : N'.carrier) :
    (Joins V (Sum.inl x) (Sum.inl y) ↔ Joins W x y) ∧
      (Joins V (Sum.inr x') (Sum.inr y') ↔ Joins W' x' y') ∧
      ¬ Joins V (Sum.inl x) (Sum.inr y') ∧ ¬ Joins V (Sum.inr x') (Sum.inl y) := by
  have key (a : (M ⊗ M').carrier) (b : (N ⊗ N').carrier) :
      Joins V a b ↔ (W.sum W').outCollar (Manifold.halfLineMk 0, b) ∈
        connectedComponent ((W.sum W').inCollar (Manifold.halfLineMk 0, a)) :=
    (Hom.mk_eq_mk_iff.1 h).outCollar_mem_connectedComponent_iff a b
  exact ⟨(key _ _).trans inl_mem_connectedComponent_inl_iff,
    (key _ _).trans inr_mem_connectedComponent_inr_iff,
    fun hj => inr_notMem_connectedComponent_inl ((key _ _).1 hj),
    fun hj => inl_notMem_connectedComponent_inr ((key _ _).1 hj)⟩

/-- Every bordism which represents the braiding of `X` and `Y` joins each point of `X`, in the
first summand of `X ⊔ Y`, to the points of its component of `X` in the second summand of
`Y ⊔ X`, each point of `Y` to the points of its component of `Y` in the first summand, and no
point of `X` to a point of `Y`. -/
theorem joins_braiding_iff {X Y : ClosedOrientedManifold m} {W : BordismB (X ⊗ Y) (Y ⊗ X)}
    (h : Hom.mk W = (β_ X Y).hom) (x x' : X.carrier) (y y' : Y.carrier) :
    (Joins W (Sum.inl x) (Sum.inr x') ↔ x' ∈ connectedComponent x) ∧
      (Joins W (Sum.inr y) (Sum.inl y') ↔ y' ∈ connectedComponent y) ∧
      ¬ Joins W (Sum.inl x) (Sum.inl y) ∧ ¬ Joins W (Sum.inr y) (Sum.inr x) := by
  have key := joins_iff_of_mk_eq_ofDiffeo (f := sumComm X Y) (hf := preserves_sumComm X Y) h
  exact ⟨(key _ _).trans inr_mem_connectedComponent_inr_iff,
    (key _ _).trans inl_mem_connectedComponent_inl_iff,
    fun hj => inl_notMem_connectedComponent_inr ((key _ _).1 hj),
    fun hj => inr_notMem_connectedComponent_inl ((key _ _).1 hj)⟩

/-- Every bordism which represents the associativity isomorphism of `X`, `Y` and `Z` joins each
point of `X`, `Y` or `Z` in `(X ⊔ Y) ⊔ Z` to the points of its component in the same one of the
three manifolds in `X ⊔ (Y ⊔ Z)`. -/
theorem joins_associator_iff {X Y Z : ClosedOrientedManifold m}
    {W : BordismB ((X ⊗ Y) ⊗ Z) (X ⊗ (Y ⊗ Z))} (h : Hom.mk W = (α_ X Y Z).hom)
    (x x' : X.carrier) (y y' : Y.carrier) (z z' : Z.carrier) :
    (Joins W (Sum.inl (Sum.inl x)) (Sum.inl x') ↔ x' ∈ connectedComponent x) ∧
      (Joins W (Sum.inl (Sum.inr y)) (Sum.inr (Sum.inl y')) ↔ y' ∈ connectedComponent y) ∧
      (Joins W (Sum.inr z) (Sum.inr (Sum.inr z')) ↔ z' ∈ connectedComponent z) := by
  have key := joins_iff_of_mk_eq_ofDiffeo (f := sumAssoc X Y Z) (hf := preserves_sumAssoc X Y Z) h
  exact ⟨(key _ _).trans inl_mem_connectedComponent_inl_iff,
    (key _ _).trans (inr_mem_connectedComponent_inr_iff.trans inl_mem_connectedComponent_inl_iff),
    (key _ _).trans (inr_mem_connectedComponent_inr_iff.trans inr_mem_connectedComponent_inr_iff)⟩

/-- Every bordism which represents the left unit isomorphism of `X` joins each point of `X` in
`∅ ⊔ X` to the points of its component in `X`, and likewise for the right unit isomorphism and
`X ⊔ ∅`. -/
theorem joins_unitors_iff {X : ClosedOrientedManifold m}
    {W : BordismB (𝟙_ (ClosedOrientedManifold m) ⊗ X) X}
    {W' : BordismB (X ⊗ 𝟙_ (ClosedOrientedManifold m)) X} (h : Hom.mk W = (λ_ X).hom)
    (h' : Hom.mk W' = (ρ_ X).hom) (x x' : X.carrier) :
    (Joins W (Sum.inr x) x' ↔ x' ∈ connectedComponent x) ∧
      (Joins W' (Sum.inl x) x' ↔ x' ∈ connectedComponent x) :=
  ⟨joins_iff_of_mk_eq_ofDiffeo (f := emptySum X) (hf := preserves_emptySum X) h _ _,
    joins_iff_of_mk_eq_ofDiffeo (f := sumEmpty X) (hf := preserves_sumEmpty X) h' _ _⟩

/-- Whiskering on the left acts on the right-hand summand: every bordism which represents the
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
  have hV₀ : Hom.mk V = Hom.ofDiffeo (Diffeomorph.refl (𝓡 0) (point ⊗ point).carrier ∞)
      (preserves_refl (point ⊗ point)) := hV.trans (Hom.ofDiffeo_refl _).symm
  have e := joins_tensorHom_iff h₁
  have b := joins_iff_of_mk_eq_ofDiffeo hV₀
  have c := joins_braiding_iff hV'
  exact ⟨((e _ _ (Sum.inl a) (Sum.inl a)).1).2 ((b _ _).2 mem_connectedComponent),
    ((e _ _ (Sum.inl a) (Sum.inl a)).1).2 ((b _ _).2 mem_connectedComponent),
    ((e (Sum.inl a) (Sum.inl a) _ _).2.1).2 ((c a a a a).1.2 mem_connectedComponent),
    ((e (Sum.inl a) (Sum.inl a) _ _).2.1).2 ((c a a a a).2.1.2 mem_connectedComponent)⟩

/-! ### The tensor product of objects as a manifold -/

/-- The two factors are open and closed pieces of a tensor product which together cover it:
the inclusions of the factors are open embeddings with complementary images. -/
theorem isOpenEmbedding_inl_inr_tensorObj (M N : ClosedOrientedManifold m) :
    Topology.IsOpenEmbedding (Sum.inl : M.carrier → (M ⊗ N).carrier) ∧
      Topology.IsOpenEmbedding (Sum.inr : N.carrier → (M ⊗ N).carrier) ∧
        IsCompl (Set.range (Sum.inl : M.carrier → (M ⊗ N).carrier))
          (Set.range (Sum.inr : N.carrier → (M ⊗ N).carrier)) :=
  ⟨Topology.IsOpenEmbedding.inl, Topology.IsOpenEmbedding.inr, Set.isCompl_range_inl_range_inr⟩

/-- The universal property of a tensor product as a manifold: a map out of `M ⊗ N` is smooth
exactly when its restrictions to the two factors are smooth. -/
theorem contMDiff_tensorObj_iff (f : (M ⊗ N).carrier → P.carrier) :
    ContMDiff (𝓡 m) (𝓡 m) ∞ f ↔
      ContMDiff (𝓡 m) (𝓡 m) ∞ (f ∘ Sum.inl) ∧ ContMDiff (𝓡 m) (𝓡 m) ∞ (f ∘ Sum.inr) := by
  refine ⟨fun h => ⟨h.comp ContMDiff.inl, h.comp ContMDiff.inr⟩, fun h => ?_⟩
  have h' := ContMDiff.sumElim h.1 h.2
  have e : Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) = f := by
    funext p
    cases p <;> rfl
  rwa [e] at h'

/-- The charts of a tensor product are the charts of its factors: at a point of the first factor
the chart of `M ⊗ N` is the chart of `M`, and at a point of the second it is the chart of `N`. -/
theorem chartAt_tensorObj (M N : ClosedOrientedManifold m) :
    (∀ x y : M.carrier, chartAt (EuclideanSpace ℝ (Fin m)) (Sum.inl x : (M ⊗ N).carrier)
        (Sum.inl y) = chartAt (EuclideanSpace ℝ (Fin m)) x y) ∧
      ∀ x y : N.carrier, chartAt (EuclideanSpace ℝ (Fin m)) (Sum.inr x : (M ⊗ N).carrier)
        (Sum.inr y) = chartAt (EuclideanSpace ℝ (Fin m)) x y :=
  ⟨fun _ _ => sum_chartAt_inl_apply, fun _ _ => sum_chartAt_inr_apply⟩

/-- No point of the second factor lies in the connected component of a point of the first: the
two factors of a tensor product are not joined. -/
theorem inr_notMem_connectedComponent_inl_tensorObj (x : M.carrier) (y : N.carrier) :
    (Sum.inr y : (M ⊗ N).carrier) ∉ connectedComponent (Sum.inl x : (M ⊗ N).carrier) :=
  inr_notMem_connectedComponent_inl

/-- The tensor square of the circle, two circles, is not homeomorphic to the circle. -/
theorem isEmpty_homeomorph_circle_tensorObj_circle :
    IsEmpty ((circle ⊗ circle).carrier ≃ₜ circle.carrier) :=
  haveI : Nonempty circle.carrier := inferInstanceAs (Nonempty Circle)
  haveI : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  ⟨fun e => not_connectedSpace_tensorObj circle circle
    (e.symm.surjective.connectedSpace e.symm.continuous)⟩

/-- In dimension zero, where the objects are finite sets of points, a tensor product has as many
points as its two factors together. -/
theorem natCard_tensorObj (M N : ClosedOrientedManifold 0) :
    Nat.card (M ⊗ N).carrier = Nat.card M.carrier + Nat.card N.carrier := by
  have : Finite M.carrier := Manifold.finite_of_chartedSpace_euclidean_zero _
  have : Finite N.carrier := Manifold.finite_of_chartedSpace_euclidean_zero _
  exact Nat.card_sum

/-- A tensor product has no point only if neither factor has one: the tensor product with a
nonempty manifold is never empty. -/
theorem isEmpty_carrier_tensorObj_iff (M N : ClosedOrientedManifold m) :
    IsEmpty (M ⊗ N).carrier ↔ IsEmpty M.carrier ∧ IsEmpty N.carrier :=
  isEmpty_sum

/-- Forgetting the orientations, the tensor product is the disjoint union of singular manifolds
of Mathlib's bordism theory. -/
theorem toPUnit_sum_M (M N : ClosedOrientedManifold m) :
    ((SingularManifold.toPUnit (k := ∞) M.carrier (𝓡 m)).sum
      (SingularManifold.toPUnit N.carrier (𝓡 m))).M = (M ⊗ N).carrier :=
  rfl

/-! ### The orientation of a tensor product -/

/-- The orientation of a tensor product is the only orientation of the underlying manifold for
which the inclusions of both factors preserve orientation. -/
theorem eq_orientation_tensorObj_of_preserves (M N : ClosedOrientedManifold m)
    (o : Manifold.Orientation (𝓡 m) (M ⊗ N).carrier)
    (hl : M.orientation.Preserves o Sum.inl) (hr : N.orientation.Preserves o Sum.inr) :
    o = (M ⊗ N).orientation := by
  have key : ∀ {Q : ClosedOrientedManifold m} {f : Q.carrier → (M.sum N).carrier} {x : Q.carrier},
      Q.orientation.PreservesAt o f x → Q.orientation.PreservesAt (M.sum N).orientation f x →
        o.toFun (f x) = (M.sum N).orientation.toFun (f x) := by
    rintro Q f x ⟨A, hA, hAo⟩ ⟨B, hB, hBo⟩
    have hAB : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
    subst hAB
    exact hAo.symm.trans hBo
  refine Manifold.Orientation.ext ?_
  rintro (x | y)
  · exact key (hl x) (Manifold.Orientation.preserves_inl _ _ x)
  · exact key (hr y) (Manifold.Orientation.preserves_inr _ _ y)

/-- The universal property of a tensor product as an oriented manifold: a map out of `M ⊗ N`
preserves orientation exactly when its restrictions to the two factors do. -/
theorem preserves_tensorObj_iff (f : (M ⊗ N).carrier → P.carrier) :
    (M ⊗ N).orientation.Preserves P.orientation f ↔
      M.orientation.Preserves P.orientation (f ∘ Sum.inl) ∧
        N.orientation.Preserves P.orientation (f ∘ Sum.inr) :=
  Manifold.Orientation.preserves_sum_iff _ _ _ _

/-- Reversing the orientation of a tensor product reverses the orientations of both factors. -/
theorem reverse_tensorObj (M N : ClosedOrientedManifold m) :
    (M ⊗ N).reverse = M.reverse ⊗ N.reverse :=
  congrArg (fun o => (⟨M.carrier ⊕ N.carrier, o⟩ : ClosedOrientedManifold m))
    (Manifold.Orientation.neg_sum M.orientation N.orientation)

/-- Reversing one factor only gives another oriented manifold: the inclusion of a nonempty `N`
into `M ⊗ N.reverse` does not preserve orientation. -/
theorem not_preserves_inr_tensorObj_reverse (M N : ClosedOrientedManifold m)
    [Nonempty N.carrier] : ¬ N.orientation.Preserves (M ⊗ N.reverse).orientation Sum.inr :=
  fun h => (h (Classical.arbitrary N.carrier)).not_neg
    (Manifold.Orientation.neg_preserves_iff.1
      (Manifold.Orientation.preserves_inr M.orientation N.reverse.orientation)
      (Classical.arbitrary N.carrier))

/-! ### Points with signs -/

/-- In the tensor product of the positive point and the negative point, in this order, the first
point is the positive one: the inclusion of the positive point as the first point preserves
orientation. -/
theorem preservesAt_inl_point_tensorObj_negPoint :
    point.orientation.PreservesAt (point ⊗ negPoint).orientation Sum.inl
      (0 : EuclideanSpace ℝ (Fin 0)) :=
  Manifold.Orientation.preserves_inl point.orientation negPoint.orientation _

/-- In the tensor product of the positive point and the negative point, in this order, the
second point is the negative one: the inclusion of the negative point as the second point
preserves orientation. -/
theorem preservesAt_inr_point_tensorObj_negPoint :
    negPoint.orientation.PreservesAt (point ⊗ negPoint).orientation Sum.inr
      (0 : EuclideanSpace ℝ (Fin 0)) :=
  Manifold.Orientation.preserves_inr point.orientation negPoint.orientation _

/-- The exchange of the two points of `point ⊗ negPoint`, a diffeomorphism of the underlying
manifold, does not preserve its orientation: the two points carry different signs. -/
theorem not_preserves_swap_point_tensorObj_negPoint :
    ¬ (point ⊗ negPoint).orientation.Preserves (point ⊗ negPoint).orientation Sum.swap := by
  intro h
  have h1 : point.orientation.PreservesAt (point.sum negPoint).orientation
      (Sum.swap ∘ Sum.inl) (0 : EuclideanSpace ℝ (Fin 0)) :=
    ((Manifold.Orientation.preserves_sum_iff _ _ _ _).1 h).1 _
  have h2 : point.orientation.Reverses (point.sum negPoint).orientation Sum.inr :=
    Manifold.Orientation.neg_preserves_iff.1
      (Manifold.Orientation.preserves_inr point.orientation negPoint.orientation)
  exact h1.not_neg (h2 _)

/-- In dimension zero a point of a tensor product has the sign that it has in its factor. -/
theorem pointSign_tensorObj (M N : ClosedOrientedManifold 0) :
    (∀ x : M.carrier, pointSign (M ⊗ N) (Sum.inl x) = pointSign M x) ∧
      ∀ y : N.carrier, pointSign (M ⊗ N) (Sum.inr y) = pointSign N y :=
  ⟨fun x => pointSign_eq_of_preservesAt (Manifold.Orientation.preserves_inl _ _ x),
    fun y => pointSign_eq_of_preservesAt (Manifold.Orientation.preserves_inr _ _ y)⟩

/-- The signs of the two points of `point ⊗ negPoint` are `1` and `-1`, in this order. -/
theorem pointSign_point_tensorObj_negPoint :
    pointSign (point ⊗ negPoint) (Sum.inl (0 : EuclideanSpace ℝ (Fin 0))) = 1 ∧
      pointSign (point ⊗ negPoint) (Sum.inr (0 : EuclideanSpace ℝ (Fin 0))) = -1 :=
  ⟨((pointSign_tensorObj point negPoint).1 _).trans (pointSign_point _),
    ((pointSign_tensorObj point negPoint).2 _).trans (pointSign_negPoint _)⟩

/-- The signed count of points is additive on tensor products, and the unit object counts
`0`. -/
theorem signedCount_tensorObj (M N : ClosedOrientedManifold 0) :
    signedCount (M ⊗ N) = signedCount M + signedCount N ∧
      signedCount (𝟙_ (ClosedOrientedManifold 0)) = 0 :=
  ⟨signedCount_sum M N, signedCount_of_isEmpty (empty 0)⟩

/-- Two positive points count `2`; a positive and a negative point count `0`. -/
theorem signedCount_point_tensorObj :
    signedCount (point ⊗ point) = 2 ∧ signedCount (point ⊗ negPoint) = 0 := by
  rw [(signedCount_tensorObj point point).1, (signedCount_tensorObj point negPoint).1,
    signedCount_point, signedCount_negPoint]
  norm_num

/-- The positive and the negative point together bound: the interval, bent, is a bordism from
the unit object to `point ⊗ negPoint`. -/
theorem nonempty_bordism_tensorUnit_point_tensorObj_negPoint :
    Nonempty (BordismB (𝟙_ (ClosedOrientedManifold 0)) (point ⊗ negPoint)) :=
  ⟨interval.bendIn⟩

/-- Two circles side by side are the incoming end of the pair of pants. -/
theorem nonempty_bordism_circle_tensorObj_circle :
    Nonempty (BordismB (circle ⊗ circle) circle) :=
  ⟨pants⟩

/-! ### The tensor product of two classes, on representatives -/

/-- A bordism represents the tensor product of the classes of `W` and `W'` as soon as it is the
oriented disjoint union of `W` and `W'` with their own collars: an orientation-preserving
diffeomorphism from the disjoint union onto it which carries the collars of `W` to its collars
over the first factors and the collars of `W'` to its collars over the second factors. -/
theorem mk_eq_mk_tensorHom_mk_of_diffeomorph {W : BordismB M N} {W' : BordismB M' N'}
    {V : BordismB (M ⊗ M') (N ⊗ N')}
    (φ : (W.carrier ⊕ W'.carrier) ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ V.carrier)
    (hφ : (W.orientation.sum W'.orientation).Preserves V.orientation φ)
    (hin : ∀ t x, φ (Sum.inl (W.inCollar (t, x))) = V.inCollar (t, Sum.inl x))
    (hin' : ∀ t x, φ (Sum.inr (W'.inCollar (t, x))) = V.inCollar (t, Sum.inr x))
    (hout : ∀ t y, φ (Sum.inl (W.outCollar (t, y))) = V.outCollar (t, Sum.inl y))
    (hout' : ∀ t y, φ (Sum.inr (W'.outCollar (t, y))) = V.outCollar (t, Sum.inr y)) :
    Hom.mk V = (Hom.mk W ⊗ₘ Hom.mk W' : M ⊗ M' ⟶ N ⊗ N') := by
  refine (Hom.mk_eq_mk (Equiv.of_forall (W := W.sum W') φ hφ ?_ ?_)).symm
  · rintro ⟨t, x | x⟩
    exacts [hin t x, hin' t x]
  · rintro ⟨t, y | y⟩
    exacts [hout t y, hout' t y]

/-- Conversely, every bordism which represents the tensor product of the classes of `W` and `W'`
is the oriented disjoint union of `W` and `W'`, with their own collars near the boundary. -/
theorem exists_diffeomorph_of_mk_eq_tensorHom_mk {W : BordismB M N} {W' : BordismB M' N'}
    {V : BordismB (M ⊗ M') (N ⊗ N')}
    (h : Hom.mk V = (Hom.mk W ⊗ₘ Hom.mk W' : M ⊗ M' ⟶ N ⊗ N')) :
    ∃ φ : (W.carrier ⊕ W'.carrier) ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ V.carrier,
      (W.orientation.sum W'.orientation).Preserves V.orientation φ ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : EuclideanHalfSpace 1, t.1 0 < ε →
        (∀ x, φ (Sum.inl (W.inCollar (t, x))) = V.inCollar (t, Sum.inl x)) ∧
        (∀ x, φ (Sum.inr (W'.inCollar (t, x))) = V.inCollar (t, Sum.inr x)) ∧
        (∀ y, φ (Sum.inl (W.outCollar (t, y))) = V.outCollar (t, Sum.inl y)) ∧
        ∀ y, φ (Sum.inr (W'.outCollar (t, y))) = V.outCollar (t, Sum.inr y) := by
  obtain ⟨ψ, hψ, ⟨ε₁, hε₁, hin⟩, ⟨ε₂, hε₂, hout⟩⟩ := Hom.mk_eq_mk_iff.1 h.symm
  refine ⟨ψ, hψ, min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht => ⟨fun x => ?_, fun x => ?_, fun y => ?_,
    fun y => ?_⟩⟩
  · exact hin (t, Sum.inl x) (lt_of_lt_of_le ht (min_le_left _ _))
  · exact hin (t, Sum.inr x) (lt_of_lt_of_le ht (min_le_left _ _))
  · exact hout (t, Sum.inl y) (lt_of_lt_of_le ht (min_le_right _ _))
  · exact hout (t, Sum.inr y) (lt_of_lt_of_le ht (min_le_right _ _))

/-! ### The structure isomorphisms as cylinders -/

/-- Diagram (2.17), read on a bordism `V` from `M` to `N`: an orientation-preserving
diffeomorphism identifies `V` with the product `[0, 1] × M`, so that the incoming end is
`{0} × M` and the point `y` of the outgoing end is the point `(1, g y)` of `{1} × M`. -/
def IsCylinderAlong (V : BordismB M N) (g : N.carrier → M.carrier) : Prop :=
  ∃ e : V.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Set.Icc (0 : ℝ) 1 × M.carrier),
    V.orientation.Preserves ((Manifold.Orientation.icc 0 1).prod M.orientation) e ∧
      (∀ x : M.carrier, e (V.inCollar (Manifold.halfLineMk 0, x)) = (⟨0, by simp⟩, x)) ∧
      ∀ y : N.carrier, e (V.outCollar (Manifold.halfLineMk 0, y)) = (⟨1, by simp⟩, g y)

/-- The bordism attached to a diffeomorphism `f : M ≃ N` is a cylinder over `M` whose outgoing
end is read through `f`: the point `f x` of `N` is the point `(1, x)`. -/
theorem isCylinderAlong_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    IsCylinderAlong (ofDiffeo f hf) f.symm :=
  ⟨cylinderDiffeomorph M, preserves_cylinderDiffeomorph M,
    fun x => cylinderDiffeomorph_inCollar_zero x,
    fun y => cylinderDiffeomorph_ofDiffeo_outCollar_zero f hf y⟩

/-- The cylinder over `M` is a cylinder whose outgoing end is read through the identity map. -/
theorem isCylinderAlong_cylinder (M : ClosedOrientedManifold m) :
    IsCylinderAlong (cylinder M) id :=
  ⟨cylinderDiffeomorph M, preserves_cylinderDiffeomorph M,
    fun x => cylinderDiffeomorph_inCollar_zero x, fun y => cylinderDiffeomorph_outCollar_zero y⟩

/-- A cylinder joins the point `g y` of its incoming end to the point `y` of its outgoing end:
the two are the end points of the segment `[0, 1] × {g y}`. -/
theorem joins_of_isCylinderAlong {V : BordismB M N} {g : N.carrier → M.carrier}
    (h : IsCylinderAlong V g) (y : N.carrier) : Joins V (g y) y := by
  obtain ⟨e, -, hin, hout⟩ := h
  have hc : IsPreconnected (e.symm '' (Set.univ ×ˢ {g y})) :=
    (isPreconnected_univ.prod isPreconnected_singleton).image _ e.symm.continuous.continuousOn
  have h0 : V.inCollar (Manifold.halfLineMk 0, g y) ∈ e.symm '' (Set.univ ×ˢ {g y}) :=
    ⟨e (V.inCollar (Manifold.halfLineMk 0, g y)), by rw [hin]; exact ⟨Set.mem_univ _, rfl⟩,
      e.symm_apply_apply _⟩
  have h1 : V.outCollar (Manifold.halfLineMk 0, y) ∈ e.symm '' (Set.univ ×ˢ {g y}) :=
    ⟨e (V.outCollar (Manifold.halfLineMk 0, y)), by rw [hout]; exact ⟨Set.mem_univ _, rfl⟩,
      e.symm_apply_apply _⟩
  exact hc.subset_connectedComponent h0 h1

/-- The braiding (2.18) by the cylinder construction (2.17): the braiding of `X` and `Y` is the
class of a cylinder over `X ⊔ Y` whose outgoing end `{1} × (X ⊔ Y)` is read through the exchange
of the summands. -/
theorem exists_mk_eq_braiding_hom_isCylinderAlong (X Y : ClosedOrientedManifold m) :
    ∃ V : BordismB (X ⊗ Y) (Y ⊗ X), Hom.mk V = (β_ X Y).hom ∧ IsCylinderAlong V Sum.swap :=
  ⟨_, rfl, isCylinderAlong_ofDiffeo (sumComm X Y) (preserves_sumComm X Y)⟩

/-- The associativity isomorphism is the class of a cylinder over `(X ⊔ Y) ⊔ Z` whose outgoing
end is read through the bijection `(X ⊔ Y) ⊔ Z ≃ X ⊔ (Y ⊔ Z)` which moves no point out of its
summand. -/
theorem exists_mk_eq_associator_hom_isCylinderAlong (X Y Z : ClosedOrientedManifold m) :
    ∃ V : BordismB ((X ⊗ Y) ⊗ Z) (X ⊗ (Y ⊗ Z)), Hom.mk V = (α_ X Y Z).hom ∧
      IsCylinderAlong V (Equiv.sumAssoc X.carrier Y.carrier Z.carrier).symm :=
  ⟨_, rfl, isCylinderAlong_ofDiffeo (sumAssoc X Y Z) (preserves_sumAssoc X Y Z)⟩

/-- The unit isomorphisms are classes of cylinders over `∅ ⊔ X` and over `X ⊔ ∅` whose outgoing
end `X` is read through the inclusion of the summand `X`. -/
theorem exists_mk_eq_unitor_hom_isCylinderAlong (X : ClosedOrientedManifold m) :
    (∃ V : BordismB (𝟙_ (ClosedOrientedManifold m) ⊗ X) X,
        Hom.mk V = (λ_ X).hom ∧ IsCylinderAlong V Sum.inr) ∧
      ∃ V : BordismB (X ⊗ 𝟙_ (ClosedOrientedManifold m)) X,
        Hom.mk V = (ρ_ X).hom ∧ IsCylinderAlong V Sum.inl :=
  ⟨⟨_, rfl, isCylinderAlong_ofDiffeo (emptySum X) (preserves_emptySum X)⟩,
    ⟨_, rfl, isCylinderAlong_ofDiffeo (sumEmpty X) (preserves_sumEmpty X)⟩⟩

/-- The identity of two points is not the class of a cylinder read through the exchange: a
bordism in the class of the identity joins the first point to the first point only. -/
theorem not_isCylinderAlong_swap_of_mk_eq_id {V : BordismB (point ⊗ point) (point ⊗ point)}
    (h : Hom.mk V = 𝟙 (point ⊗ point)) : ¬ IsCylinderAlong V Sum.swap := by
  intro hV
  have hj := joins_of_isCylinderAlong hV (Sum.inr (0 : EuclideanSpace ℝ (Fin 0)))
  have h0 : Hom.mk V = Hom.ofDiffeo (Diffeomorph.refl (𝓡 0) (point ⊗ point).carrier ∞)
      (preserves_refl (point ⊗ point)) := h.trans (Hom.ofDiffeo_refl _).symm
  exact inr_notMem_connectedComponent_inl ((joins_iff_of_mk_eq_ofDiffeo h0 _ _).1 hj)

end BordismB.MonoidalSanity
