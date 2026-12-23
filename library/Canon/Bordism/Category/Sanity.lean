/-
Tests of the oriented bordism category.
-/
import Canon.Bordism.Category
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Bordism.DisjointUnion
import Canon.Lemmas.Bordism.Dual
import Canon.Lemmas.Bordism.GluingClosed
import Canon.Lemmas.Bordism.PantsAssoc
import Canon.Lemmas.Bordism.PantsComm
import Canon.Bordism.Witnesses.Interval
import Canon.Bordism.Witnesses.TwoIntervals
import Canon.Bordism.Witnesses.ThreePoints
import Canon.Models.FurtherNotions.ChiralBordism

/-!
# Tests of the oriented bordism category

The morphisms are the classes of bordisms under `BordismB.Equiv`, that is up to
orientation-preserving diffeomorphisms commuting with the parametrisations of the boundary
(Carqueville–Runkel, (2.16)); a composite is represented by the gluings of representatives, the
identity by the bordisms which are cylinders, and the bordism attached to a diffeomorphism is an
isomorphism (Carqueville–Runkel, (2.17)).

The examples: the interval is the identity of the point; the straight pair of intervals is the
identity of two points, and the crossed pair is the isomorphism attached to the exchange of the
two points, which is not the identity and whose square is; two exchanges of three points do not
commute, which tells the composite `f ≫ g` from the composite in the other order; the sphere is
an endomorphism of the empty manifold which is neither the identity nor an isomorphism, and
two spheres compose to their disjoint union, which is not a sphere: the endomorphisms of the
empty manifold are the closed manifolds up to orientation-preserving diffeomorphism, so that the
lens space `L(4, 1)` with its two orientations gives two of them; the
cylinder over `M`, a manifold with boundary `M ⊔ M̄`, read as a bordism from the empty manifold
and as a bordism to it, satisfies the zigzag identity; the disc, a bordism from the empty
manifold to the circle, is a unit for the pair of pants, which is commutative and associative.

Composition is compatible with the disjoint union of bordisms, the tensor product of the
symmetric monoidal structure `BordismB.ClosedOrientedManifold.symmetricCategory`, whose symmetry
is the morphism attached to the exchange of the two summands (Carqueville–Runkel, (2.18)).
-/

namespace BordismB.CategorySanity

open CategoryTheory MonoidalCategory

open scoped Manifold ContDiff

variable {m : ℕ} {M N P M' N' P' : ClosedOrientedManifold m}

/-! ### Morphisms -/

/-- Every morphism of the bordism category is the class of a bordism. -/
theorem exists_mk_eq (f : M ⟶ N) : ∃ W : BordismB M N, Hom.mk W = f :=
  Hom.exists_rep f

/-- Two bordisms define the same morphism exactly when they are equivalent. -/
theorem mk_eq_mk_iff_equiv (W W' : BordismB M N) :
    (Hom.mk W : M ⟶ N) = Hom.mk W' ↔ W.Equiv W' :=
  Hom.mk_eq_mk_iff

/-- Two bordisms define the same morphism exactly when some orientation-preserving
diffeomorphism between them commutes with the parametrisations of the boundary, the maps
`x ↦ inCollar (0, x)` and `y ↦ outCollar (0, y)`: this is diagram (2.16) of the source.  The
collars away from the boundary do not matter. -/
theorem mk_eq_mk_iff_exists_boundary (W W' : BordismB M N) :
    (Hom.mk W : M ⟶ N) = Hom.mk W' ↔
      ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier,
        W.orientation.Preserves W'.orientation ψ ∧
        (∀ x : M.carrier, ψ (W.inCollar (Manifold.halfLineMk 0, x)) =
          W'.inCollar (Manifold.halfLineMk 0, x)) ∧
        ∀ y : N.carrier, ψ (W.outCollar (Manifold.halfLineMk 0, y)) =
          W'.outCollar (Manifold.halfLineMk 0, y) :=
  Hom.mk_eq_mk_iff.trans equiv_iff_exists_boundary

/-! ### Composition -/

/-- The composite of the classes of `W₁` and `W₂` is the class of `X` exactly when `X` is a
gluing of `W₁` and `W₂` along their common boundary. -/
theorem mk_comp_mk_eq_mk_iff (W₁ : BordismB M N) (W₂ : BordismB N P) (X : BordismB M P) :
    (Hom.mk W₁ ≫ Hom.mk W₂ : M ⟶ P) = Hom.mk X ↔
      ∃ (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier), IsGluing W₁ W₂ X j₁ j₂ :=
  Hom.mk_comp_mk_eq_mk_iff

/-- Two composable bordisms have a gluing, and it represents the composite of their classes. -/
theorem exists_isGluing_and_comp_eq (W₁ : BordismB M N) (W₂ : BordismB N P) :
    ∃ (X : BordismB M P) (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier),
      IsGluing W₁ W₂ X j₁ j₂ ∧ (Hom.mk W₁ ≫ Hom.mk W₂ : M ⟶ P) = Hom.mk X :=
  ⟨glue W₁ W₂, glueInl W₁ W₂, glueInr W₁ W₂, isGluing_glue W₁ W₂, Hom.mk_comp_mk W₁ W₂⟩

/-- The composite of two morphisms is the only class which contains a gluing of a bordism of the
first and a bordism of the second: nothing in it depends on a choice. -/
theorem isComp_iff_comp_eq (f : M ⟶ N) (g : N ⟶ P) (h : M ⟶ P) :
    Hom.IsComp f g h ↔ f ≫ g = h :=
  ⟨Hom.comp_eq_of_isComp, fun H => H ▸ Hom.isComp_comp f g⟩

/-- Gluings of equivalent bordisms are equivalent: composition is well defined on classes. -/
theorem equiv_of_isGluing_of_equiv {W₁ W₁' : BordismB M N} {W₂ W₂' : BordismB N P}
    {X X' : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    {j₁' : W₁'.carrier → X'.carrier} {j₂' : W₂'.carrier → X'.carrier}
    (h : IsGluing W₁ W₂ X j₁ j₂) (h' : IsGluing W₁' W₂' X' j₁' j₂') (e₁ : W₁.Equiv W₁')
    (e₂ : W₂.Equiv W₂') : X.Equiv X' := by
  have h₁ : (Hom.mk W₁ : M ⟶ N) = Hom.mk W₁' := Hom.mk_eq_mk e₁
  have h₂ : (Hom.mk W₂ : N ⟶ P) = Hom.mk W₂' := Hom.mk_eq_mk e₂
  have hX := (mk_comp_mk_eq_mk_iff W₁ W₂ X).2 ⟨j₁, j₂, h⟩
  have hX' := (mk_comp_mk_eq_mk_iff W₁' W₂' X').2 ⟨j₁', j₂', h'⟩
  rw [h₁, h₂, hX'] at hX
  exact Hom.mk_eq_mk_iff.1 hX.symm

/-! ### Identities -/

/-- A bordism from `M` to itself represents the identity of `M` exactly when it is equivalent to
the cylinder over `M`. -/
theorem mk_eq_id_iff (C : BordismB M M) : (Hom.mk C : M ⟶ M) = 𝟙 M ↔ C.Equiv (cylinder M) :=
  Hom.mk_eq_mk_iff

/-- A bordism from `M` to itself whose manifold is diffeomorphic to `[0, 1] × M`, its collars
becoming the standard collars `(t, x) ↦ (t / (1 + 2 t), x)` and `(t, x) ↦ (1 - t / (1 + 2 t), x)`
of the two ends, represents the identity of `M`. -/
theorem mk_eq_id_of_diffeomorph (C : BordismB M M)
    (e : C.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Set.Icc (0 : ℝ) 1 × M.carrier))
    (hin : ∀ p, e (C.inCollar p) = cylinderInCollar M.carrier p)
    (hout : ∀ p, e (C.outCollar p) = cylinderOutCollar M.carrier p) :
    (Hom.mk C : M ⟶ M) = 𝟙 M :=
  Hom.mk_eq_mk (equiv_cylinder_of_diffeomorph C e hin hout)

/-- Every bordism is a gluing of itself and the cylinder over its target, and a gluing of the
cylinder over its source and itself: the unit laws, on representatives. -/
theorem exists_isGluing_cylinder (W : BordismB M N) :
    (∃ (j₁ : W.carrier → W.carrier) (j₂ : (cylinder N).carrier → W.carrier),
        IsGluing W (cylinder N) W j₁ j₂) ∧
      ∃ (j₁ : (cylinder M).carrier → W.carrier) (j₂ : W.carrier → W.carrier),
        IsGluing (cylinder M) W W j₁ j₂ :=
  ⟨(mk_comp_mk_eq_mk_iff W (cylinder N) W).1
      (show (Hom.mk W ≫ 𝟙 N : M ⟶ N) = Hom.mk W from Category.comp_id _),
    (mk_comp_mk_eq_mk_iff (cylinder M) W W).1
      (show (𝟙 M ≫ Hom.mk W : M ⟶ N) = Hom.mk W from Category.id_comp _)⟩

/-! ### Diffeomorphisms give isomorphisms -/

section OfDiffeo

variable (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f)

/-- The bordism attached to the identity diffeomorphism represents the identity. -/
theorem mk_ofDiffeo_refl
    (h : M.orientation.Preserves M.orientation (Diffeomorph.refl (𝓡 m) M.carrier ∞)) :
    (Hom.mk (ofDiffeo (Diffeomorph.refl (𝓡 m) M.carrier ∞) h) : M ⟶ M) = 𝟙 M :=
  rfl

/-- The bordism attached to a composite of diffeomorphisms represents the composite of the
morphisms attached to them. -/
theorem mk_ofDiffeo_comp_mk_ofDiffeo (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier)
    (hg : N.orientation.Preserves P.orientation g)
    (h : M.orientation.Preserves P.orientation (f.trans g)) :
    (Hom.mk (ofDiffeo f hf) ≫ Hom.mk (ofDiffeo g hg) : M ⟶ P) =
      Hom.mk (ofDiffeo (f.trans g) h) :=
  Hom.mk_ofDiffeo_comp_mk_ofDiffeo_eq f hf g hg h

/-- The morphism attached to a diffeomorphism, followed by the morphism attached to its inverse,
is the identity. -/
theorem mk_ofDiffeo_comp_mk_ofDiffeo_symm
    (hf' : N.orientation.Preserves M.orientation f.symm) :
    (Hom.mk (ofDiffeo f hf) ≫ Hom.mk (ofDiffeo f.symm hf') : M ⟶ M) = 𝟙 M :=
  Hom.mk_ofDiffeo_comp_mk_ofDiffeo_symm f hf hf'

/-- The morphism attached to an orientation-preserving diffeomorphism is an isomorphism. -/
theorem isIso_mk_ofDiffeo : IsIso (X := M) (Y := N) (Hom.mk (ofDiffeo f hf)) :=
  BordismB.isIso_mk_ofDiffeo f hf

/-- Composing a morphism with the morphism attached to a diffeomorphism of its target is
relabelling the outgoing end. -/
theorem mk_comp_mk_ofDiffeo (W : BordismB P M) :
    (Hom.mk W ≫ Hom.mk (ofDiffeo f hf) : P ⟶ N) = Hom.mk (W.relabelOut f hf) :=
  Hom.mk_comp_mk_ofDiffeo f hf W

/-- Composing the morphism attached to a diffeomorphism of the source with a morphism is
relabelling the incoming end. -/
theorem mk_ofDiffeo_comp_mk (W : BordismB N P) :
    (Hom.mk (ofDiffeo f hf) ≫ Hom.mk W : M ⟶ P) = Hom.mk (W.relabelIn f hf) :=
  Hom.mk_ofDiffeo_comp_mk f hf W

end OfDiffeo

/-! ### The interval -/

/-- The interval is equivalent to the cylinder over the point: `z ↦ (z, *)` is a diffeomorphism
from `[0, 1]` to `[0, 1] × ℝ⁰` which carries the collars of the interval to the standard collars
of the two ends. -/
theorem interval_equiv_cylinder : interval.Equiv (cylinder point) := by
  have : Subsingleton point.carrier := inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  refine equiv_cylinder_of_diffeomorph interval
    { toFun := fun z => (z, (0 : EuclideanSpace ℝ (Fin 0)))
      invFun := fun p => p.1
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      contMDiff_toFun := contMDiff_id.prodMk contMDiff_const
      contMDiff_invFun := contMDiff_fst } (fun p => ?_) (fun p => ?_)
  · exact Prod.ext rfl (Subsingleton.elim _ _)
  · exact Prod.ext rfl (Subsingleton.elim _ _)

/-- The interval is the identity of the point. -/
theorem mk_interval_eq_id : (Hom.mk interval : point ⟶ point) = 𝟙 point :=
  Hom.mk_eq_mk interval_equiv_cylinder

/-- Two intervals glued end to end are an interval again. -/
theorem mk_interval_comp_mk_interval :
    (Hom.mk interval ≫ Hom.mk interval : point ⟶ point) = Hom.mk interval := by
  rw [mk_interval_eq_id]
  exact Category.comp_id _

/-! ### Two intervals, straight and crossed -/

/-- The straight and the crossed pair of intervals are different endomorphisms of two points. -/
theorem mk_twoIntervals_ne_mk_crossedIntervals :
    (Hom.mk twoIntervals : twoPoints ⟶ twoPoints) ≠ Hom.mk crossedIntervals := fun h =>
  not_equiv_twoIntervals_crossedIntervals (Hom.mk_eq_mk_iff.1 h)

/-- The straight pair of intervals is the identity of two points. -/
theorem mk_twoIntervals_eq_id : (Hom.mk twoIntervals : twoPoints ⟶ twoPoints) = 𝟙 twoPoints :=
  Hom.mk_eq_mk ((interval_equiv_cylinder.sum interval_equiv_cylinder).trans
    (cylinder_sum_equiv point point))

/-- The crossed pair of intervals is the morphism attached to the diffeomorphism which exchanges
the two points. -/
theorem mk_crossedIntervals_eq_mk_ofDiffeo :
    (Hom.mk crossedIntervals : twoPoints ⟶ twoPoints) =
      Hom.mk (ofDiffeo (ClosedOrientedManifold.sumComm point point)
        (ClosedOrientedManifold.preserves_sumComm point point)) := by
  have h : crossedIntervals.Equiv (twoIntervals.relabelOut
      (ClosedOrientedManifold.sumComm point point)
      (ClosedOrientedManifold.preserves_sumComm point point)) :=
    Equiv.of_forall (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
      (fun p => rfl) (fun p => rfl)
  exact Hom.mk_eq_mk (h.trans
    (((interval_equiv_cylinder.sum interval_equiv_cylinder).trans
      (cylinder_sum_equiv point point)).relabelOut _ _))

/-- The crossed pair of intervals, composed with itself, is the identity of two points. -/
theorem mk_crossedIntervals_comp_self :
    (Hom.mk crossedIntervals ≫ Hom.mk crossedIntervals : twoPoints ⟶ twoPoints) =
      𝟙 twoPoints := by
  rw [mk_crossedIntervals_eq_mk_ofDiffeo]
  exact Hom.mk_ofDiffeo_comp_mk_ofDiffeo_symm (ClosedOrientedManifold.sumComm point point)
    (ClosedOrientedManifold.preserves_sumComm point point)
    (ClosedOrientedManifold.preserves_sumComm point point)

/-- The crossed pair of intervals is not the identity of two points. -/
theorem mk_crossedIntervals_ne_id :
    (Hom.mk crossedIntervals : twoPoints ⟶ twoPoints) ≠ 𝟙 twoPoints := fun h =>
  mk_twoIntervals_ne_mk_crossedIntervals (mk_twoIntervals_eq_id.trans h.symm)

/-- The straight pair of intervals is a composite of the crossed pair with itself: two crossed
pairs of intervals glued end to end are a straight pair. -/
theorem isComp_mk_crossedIntervals_self :
    Hom.IsComp (Hom.mk crossedIntervals) (Hom.mk crossedIntervals) (Hom.mk twoIntervals) :=
  (isComp_iff_comp_eq _ _ _).2 (mk_crossedIntervals_comp_self.trans mk_twoIntervals_eq_id.symm)

/-- The crossed pair of intervals is not a composite of the crossed pair with itself, although
it is a gluing of itself and a bordism which is not crossed, the cylinder over two points: both
factors of a composite lie in the given classes. -/
theorem not_isComp_mk_crossedIntervals_self :
    ¬ Hom.IsComp (Hom.mk crossedIntervals) (Hom.mk crossedIntervals) (Hom.mk crossedIntervals) :=
  fun h => mk_crossedIntervals_ne_id
    (((isComp_iff_comp_eq _ _ _).1 h).symm.trans mk_crossedIntervals_comp_self)

/-! ### Three points: the order of composition -/

/-- The exchange of the first two of three points, followed by the exchange of the last two, is
the morphism attached to the composite diffeomorphism "first the first exchange, then the
second", which sends the first point to the third. -/
theorem mk_swapFirst_comp_mk_swapLast :
    (Hom.mk (ofDiffeo swapFirst preserves_swapFirst) ≫
        Hom.mk (ofDiffeo swapLast preserves_swapLast) : threePoints ⟶ threePoints) =
      Hom.mk (ofDiffeo (swapFirst.trans swapLast) preserves_swapFirst_trans_swapLast) :=
  Hom.mk_ofDiffeo_comp_mk_ofDiffeo_eq _ _ _ _ _

/-- It is not the morphism attached to the composite in the other order, which sends the first
point to the second: `f ≫ g` is `f` followed by `g`, and the two exchanges do not commute in the
bordism category. -/
theorem mk_swapFirst_comp_mk_swapLast_ne :
    (Hom.mk (ofDiffeo swapFirst preserves_swapFirst) ≫
        Hom.mk (ofDiffeo swapLast preserves_swapLast) : threePoints ⟶ threePoints) ≠
      Hom.mk (ofDiffeo (swapLast.trans swapFirst) preserves_swapLast_trans_swapFirst) := by
  rw [mk_swapFirst_comp_mk_swapLast]
  intro h
  have h₁ : (Sum.inr (0 : EuclideanSpace ℝ (Fin 0)) : threePoints.carrier) ∈
      connectedComponent (Sum.inl (Sum.inr (0 : EuclideanSpace ℝ (Fin 0)))) :=
    apply_mem_connectedComponent_of_ofDiffeo_equiv (Hom.mk_eq_mk_iff.1 h)
      (Sum.inl (Sum.inl (0 : EuclideanSpace ℝ (Fin 0))))
  have h₂ : connectedComponent
      (Sum.inl (Sum.inr (0 : EuclideanSpace ℝ (Fin 0))) : threePoints.carrier) ⊆
      Set.range Sum.inl :=
    IsClopen.connectedComponent_subset ⟨isClosed_range_inl, isOpen_range_inl⟩ ⟨_, rfl⟩
  obtain ⟨y, hy⟩ := h₂ h₁
  exact Sum.inl_ne_inr hy

/-! ### Closed manifolds, and bordisms from the empty manifold -/

section Closed

open ClosedOrientedManifold

/-- The bordism without points is the identity of the empty manifold. -/
theorem mk_emptyBordism_eq_id (m : ℕ) :
    (Hom.mk (emptyBordism (empty m) (empty m)) : empty m ⟶ empty m) = 𝟙 (empty m) := by
  have := isEmpty_cylinder_empty m
  exact Hom.mk_eq_mk ⟨
    { toEquiv := Equiv.equivOfIsEmpty _ _
      contMDiff_toFun := fun x => isEmptyElim x
      contMDiff_invFun := fun x => isEmptyElim x }, fun x => isEmptyElim x,
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩⟩

/-- The sphere of dimension `m + 1`, a closed manifold read as a bordism from the empty manifold
to itself, is not the identity of the empty manifold. -/
theorem mk_sphere_ne_id (m : ℕ) :
    (Hom.mk (sphere m) : empty m ⟶ empty m) ≠ 𝟙 (empty m) := fun h =>
  have := isEmpty_cylinder_empty m
  not_equiv_of_isEmpty_of_nonempty (cylinder (empty m)) (sphere m) (Hom.mk_eq_mk_iff.1 h).symm

/-- A bordism from the empty manifold which has a point is not an isomorphism of the bordism
category: a gluing of it with a bordism back to the empty manifold has a point, and the cylinder
over the empty manifold has none. -/
theorem not_isIso_mk_of_nonempty (W : BordismB (empty m) N) [Nonempty W.carrier] :
    ¬ IsIso (X := empty m) (Y := N) (Hom.mk W) := by
  rintro ⟨g, hg, -⟩
  obtain ⟨V, rfl⟩ := Hom.exists_rep g
  obtain ⟨X, j₁, j₂, hX⟩ := exists_isGluing W V
  have hc : (Hom.mk W ≫ Hom.mk V : empty m ⟶ empty m) = Hom.mk X :=
    Hom.mk_comp_mk_eq_of_isGluing hX
  rw [hc] at hg
  obtain ⟨ψ, -⟩ := Hom.mk_eq_mk_iff.1 hg
  exact (isEmpty_cylinder_empty m).false (ψ (j₁ (Classical.arbitrary _)))

/-- The sphere is not an isomorphism of the bordism category. -/
theorem not_isIso_mk_sphere (m : ℕ) :
    ¬ IsIso (X := empty m) (Y := empty m) (Hom.mk (sphere m)) :=
  not_isIso_mk_of_nonempty (sphere m)

/-- Two closed manifolds, read as bordisms from the empty manifold to itself, define the same
morphism exactly when there is an orientation-preserving diffeomorphism between them: there is
no boundary to respect, and the endomorphisms of the empty manifold are the closed manifolds up
to orientation-preserving diffeomorphism. -/
theorem mk_eq_mk_iff_of_closed (W W' : BordismB (empty m) (empty m)) :
    (Hom.mk W : empty m ⟶ empty m) = Hom.mk W' ↔
      ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier,
        W.orientation.Preserves W'.orientation ψ := by
  rw [mk_eq_mk_iff_equiv]
  constructor
  · rintro ⟨ψ, hψ, -⟩
    exact ⟨ψ, hψ⟩
  · rintro ⟨ψ, hψ⟩
    exact ⟨ψ, hψ, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩,
      ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩⟩

/-- The lens space `L(4, 1)` with its two orientations gives two endomorphisms of the empty surface:
the bordisms are diffeomorphic, and define different morphisms. -/
theorem exists_diffeomorph_mk_ne :
    ∃ W W' : BordismB (empty 2) (empty 2),
      Nonempty (W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier) ∧
        (Hom.mk W : empty 2 ⟶ empty 2) ≠ Hom.mk W' :=
  have ⟨W, W', hψ, h⟩ := exists_diffeomorph_not_equiv
  ⟨W, W', hψ, fun hW => h (Hom.mk_eq_mk_iff.1 hW)⟩

/-- The composite of two closed manifolds, read as bordisms from the empty manifold to itself,
is their disjoint union: gluing along the empty manifold adds nothing. -/
theorem mk_comp_mk_of_closed (W W' : BordismB (empty m) (empty m)) :
    (Hom.mk W ≫ Hom.mk W' : empty m ⟶ empty m) =
      (λ_ (empty m)).inv ≫ (Hom.mk (W.sum W') : empty m ⊗ empty m ⟶ empty m ⊗ empty m) ≫
        (λ_ (empty m)).hom := by
  have h1 : (Hom.mk (W.sum W') : empty m ⊗ empty m ⟶ empty m ⊗ empty m) =
      (Hom.mk W ▷ empty m) ≫ (empty m ◁ Hom.mk W') :=
    tensorHom_def (C := ClosedOrientedManifold m) (Hom.mk W) (Hom.mk W')
  have h2 : (empty m ◁ Hom.mk W') ≫ (λ_ (empty m)).hom = (λ_ (empty m)).hom ≫ Hom.mk W' :=
    leftUnitor_naturality (C := ClosedOrientedManifold m) (Hom.mk W')
  have h3 : (Hom.mk W ▷ empty m) ≫ (ρ_ (empty m)).hom = (ρ_ (empty m)).hom ≫ Hom.mk W :=
    rightUnitor_naturality (C := ClosedOrientedManifold m) (Hom.mk W)
  have h4 : (λ_ (empty m)).hom = (ρ_ (empty m)).hom :=
    unitors_equal (C := ClosedOrientedManifold m)
  rw [h1, Category.assoc, h2, ← Category.assoc (Hom.mk W ▷ empty m), h4, h3, Category.assoc,
    ← h4, Iso.inv_hom_id_assoc]

/-- The sphere followed by the sphere is not the sphere: the composite is represented by a
gluing of two spheres along the empty manifold, which is not connected. -/
theorem mk_sphere_comp_mk_sphere_ne (m : ℕ) :
    (Hom.mk (sphere m) ≫ Hom.mk (sphere m) : empty m ⟶ empty m) ≠ Hom.mk (sphere m) := by
  intro h
  obtain ⟨j₁, j₂, hj⟩ := (mk_comp_mk_eq_mk_iff _ _ _).1 h
  exact not_isGluing_sphere m j₁ j₂ hj

/-- The cylinder over `M`, a manifold with boundary `M ⊔ M̄`, read as a bordism from the empty
manifold to `M ⊔ M̄` and as a bordism from `M̄ ⊔ M` to the empty manifold: the first next to a
cylinder over `M`, glued along `M ⊔ M̄ ⊔ M` with the second next to a cylinder over `M`, is the
cylinder over `M` again (the zigzag identity). -/
theorem mk_bendIn_whiskerRight_comp_whiskerLeft_mk_bendOut (M : ClosedOrientedManifold m) :
    ((Hom.mk (cylinder M).bendIn : 𝟙_ (ClosedOrientedManifold m) ⟶ M ⊗ M.reverse) ▷ M) ≫
        (α_ M M.reverse M).hom ≫
          (M ◁ (Hom.mk (cylinder M).bendOut : M.reverse ⊗ M ⟶ 𝟙_ (ClosedOrientedManifold m))) =
      (λ_ M).hom ≫ (ρ_ M).inv :=
  Hom.zigzag M

end Closed

/-! ### Disjoint union -/

section DisjointUnion

open ClosedOrientedManifold

/-- The tensor product of the classes of two bordisms is the class of their disjoint union. -/
theorem mk_tensorHom_mk (W : BordismB M N) (W' : BordismB M' N') :
    (Hom.mk W ⊗ₘ Hom.mk W' : M ⊗ M' ⟶ N ⊗ N') = Hom.mk (W.sum W') :=
  rfl

/-- Gluing commutes with disjoint union: the composite of the classes of two disjoint unions is
the disjoint union of the composites. -/
theorem mk_sum_comp_mk_sum (W₁ : BordismB M N) (W₂ : BordismB N P) (W₁' : BordismB M' N')
    (W₂' : BordismB N' P') :
    (Hom.mk (W₁.sum W₁') ≫ Hom.mk (W₂.sum W₂') : M ⊗ M' ⟶ P ⊗ P') =
      (Hom.mk W₁ ≫ Hom.mk W₂) ⊗ₘ (Hom.mk W₁' ≫ Hom.mk W₂') :=
  tensorHom_comp_tensorHom (C := ClosedOrientedManifold m) (X₁ := M) (Y₁ := N) (Z₁ := P)
    (X₂ := M') (Y₂ := N') (Z₂ := P') (Hom.mk W₁) (Hom.mk W₁') (Hom.mk W₂) (Hom.mk W₂')

/-- The unit isomorphism `∅ ⊔ M ≅ M` is the morphism attached to the canonical diffeomorphism. -/
theorem leftUnitor_hom_eq_mk_ofDiffeo (M : ClosedOrientedManifold m) :
    (λ_ M).hom = Hom.mk (ofDiffeo (emptySum M) (preserves_emptySum M)) :=
  rfl

/-- The symmetry `M ⊔ N ≅ N ⊔ M` is the morphism attached to the exchange of the two summands,
(2.18) of the source. -/
theorem braiding_hom_eq_mk_ofDiffeo (M N : ClosedOrientedManifold m) :
    (β_ M N).hom = Hom.mk (ofDiffeo (sumComm M N) (preserves_sumComm M N)) :=
  rfl

/-- The symmetry of the point with itself is the crossed pair of intervals. -/
theorem braiding_point_point_hom : (β_ point point).hom = Hom.mk crossedIntervals :=
  mk_crossedIntervals_eq_mk_ofDiffeo.symm

/-- The symmetry of the point with itself is not the identity of two points. -/
theorem braiding_point_point_hom_ne_id : (β_ point point).hom ≠ 𝟙 (point ⊗ point) := by
  rw [braiding_point_point_hom]
  exact mk_crossedIntervals_ne_id

/-- The symmetry, composed with the symmetry in the other order, is the identity. -/
theorem braiding_hom_comp_braiding_hom (M N : ClosedOrientedManifold m) :
    (β_ M N).hom ≫ (β_ N M).hom = 𝟙 (M ⊗ N) :=
  SymmetricCategory.symmetry M N

end DisjointUnion

/-! ### Dimension two: the disc and the pair of pants -/

section TwoDim

/-- The disc, a surface with boundary the circle read as a bordism from the empty manifold to
the circle, glued into the first leg of the pair of pants, gives the cylinder over the circle:
the composite is the unit isomorphism `∅ ⊔ S¹ ≅ S¹`. -/
theorem mk_disc_whiskerRight_comp_mk_pants :
    ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ▷ circle) ≫
      (Hom.mk pants : circle ⊗ circle ⟶ circle) = (λ_ circle).hom :=
  BordismB.mk_disc_whiskerRight_comp_mk_pants

/-- The disc is not an isomorphism from the empty manifold to the circle. -/
theorem not_isIso_mk_disc :
    ¬ IsIso (X := ClosedOrientedManifold.empty 1) (Y := circle) (Hom.mk disc) :=
  have : Nonempty disc.carrier := ⟨disc.outCollar (Manifold.halfLineMk 0, (1 : Circle))⟩
  not_isIso_mk_of_nonempty disc

/-- Exchanging the two legs of the pair of pants does not change its class. -/
theorem braiding_hom_comp_mk_pants :
    (β_ circle circle).hom ≫ (Hom.mk pants : circle ⊗ circle ⟶ circle) = Hom.mk pants :=
  BordismB.braiding_hom_comp_mk_pants

/-- Two pairs of pants glued along a leg, on the left or on the right, give the same morphism
from three circles to one. -/
theorem mk_pants_whiskerRight_comp_mk_pants :
    ((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ circle) ≫
        (Hom.mk pants : circle ⊗ circle ⟶ circle) =
      (α_ circle circle circle).hom ≫ (circle ◁ (Hom.mk pants : circle ⊗ circle ⟶ circle)) ≫
        (Hom.mk pants : circle ⊗ circle ⟶ circle) :=
  BordismB.mk_pants_whiskerRight_comp_mk_pants

end TwoDim

end BordismB.CategorySanity
