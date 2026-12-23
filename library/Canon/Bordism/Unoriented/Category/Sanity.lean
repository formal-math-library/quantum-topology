/-
Tests of the unoriented bordism category.
-/
import Canon.Bordism.Unoriented.Category
import Canon.Bordism.Unoriented.Monoidal
import Canon.Bordism.Unoriented.Witnesses.Circle
import Canon.Bordism.Unoriented.Witnesses.Elbow
import Canon.Bordism.Unoriented.Witnesses.Interval
import Canon.Bordism.Unoriented.Witnesses.NonOrientable
import Canon.Bordism.Unoriented.Witnesses.ThreePoints
import Canon.Bordism.Unoriented.Witnesses.TwoIntervals
import Canon.Bordism.Witnesses.Interval
import Canon.Bordism.Witnesses.TwoIntervals
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.PantsComm
import Canon.Lemmas.Bordism.Unoriented.Category
import Canon.Lemmas.Bordism.Unoriented.CollarUnique
import Canon.Lemmas.Bordism.Unoriented.Dual
import Canon.Lemmas.Bordism.Unoriented.ForgetMonoidal

/-!
# Tests of the unoriented bordism category

The morphisms are the classes of bordisms under `Unoriented.BordismB.Equiv`, that is up to
diffeomorphisms commuting with the identifications of the boundary; a composite is represented
by the gluings of representatives, the identity by the bordisms which are cylinders, and the
bordism attached to a diffeomorphism, any diffeomorphism, is an isomorphism.

The examples: the interval is the identity of the point; the straight pair of intervals is the
identity of two points, and the crossed pair is the isomorphism attached to the exchange of the
two points, which is not the identity and whose square is; two exchanges of three points do not
commute, which tells the composite `f ≫ g` from the composite in the other order; the sphere and
the Klein bottle are endomorphisms of the empty manifold which are neither the identity nor
isomorphisms; the cylinder over `M`, a manifold with boundary `M ⊔ M`, read as a bordism from
the empty manifold and as a bordism to it, satisfies the zigzag identity; the disc, a bordism
from the empty manifold to the circle, is a unit for the pair of pants.  In dimension one the
bordisms are made of the interval, the circle and the two half-circles: the half-circles are
not isomorphisms, glued along their two ends they make a closed curve and not the identity of
the empty manifold, and one circle is not two.

The category is compared with the oriented bordism category: forgetting the orientations is a
functor, which carries the class of an oriented bordism to the class of the underlying bordism,
gluings to gluings and cylinders to cylinders.  It carries the oriented interval and the two
oriented pairs of intervals to the bordisms tested here, it identifies the positive and the
negative point, and the Klein bottle is a morphism which is not in its image.

Composition is compatible with the disjoint union of bordisms, the tensor product of the
symmetric monoidal structure `Unoriented.BordismB.ClosedManifold.symmetricCategory`, whose
symmetry is the morphism attached to the exchange of the two summands.
-/

namespace Unoriented

namespace BordismB.CategorySanity

open CategoryTheory MonoidalCategory

open _root_.BordismB (ClosedOrientedManifold forgetFunctor emptyBordism sphere circle pants disc)

open scoped Manifold ContDiff

variable {m : ℕ} {M N P M' N' P' : ClosedManifold m}

/-! ### Morphisms -/

/-- Every morphism of the bordism category is the class of a bordism. -/
theorem exists_mk_eq (f : M ⟶ N) : ∃ W : BordismB M N, Hom.mk W = f :=
  Hom.exists_rep f

/-- Two bordisms define the same morphism exactly when they are equivalent. -/
theorem mk_eq_mk_iff_equiv (W W' : BordismB M N) :
    (Hom.mk W : M ⟶ N) = Hom.mk W' ↔ W.Equiv W' :=
  Hom.mk_eq_mk_iff

/-- Two bordisms define the same morphism exactly when some diffeomorphism between them commutes
with the identifications of the boundary with `M` and `N`, the maps `x ↦ inCollar (0, x)` and
`y ↦ outCollar (0, y)`: a morphism is a class of bordisms up to diffeomorphisms relative to the
boundary.  The collars away from the boundary do not matter. -/
theorem mk_eq_mk_iff_exists_boundary (W W' : BordismB M N) :
    (Hom.mk W : M ⟶ N) = Hom.mk W' ↔
      ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier,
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

/-- The class of `X` is a composite of the classes of `W₁` and `W₂` exactly when `X` is a gluing
of `W₁` and `W₂` along their common boundary: the second bordism counts as much as the first, so
the crossed pair of intervals is no composite of a cylinder and the straight pair. -/
theorem isComp_mk_mk_iff (W₁ : BordismB M N) (W₂ : BordismB N P) (X : BordismB M P) :
    Hom.IsComp (Hom.mk W₁) (Hom.mk W₂) (Hom.mk X) ↔
      ∃ (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier), IsGluing W₁ W₂ X j₁ j₂ :=
  (isComp_iff_comp_eq _ _ _).trans (mk_comp_mk_eq_mk_iff W₁ W₂ X)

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
    (hin : ∀ p, e (C.inCollar p) = _root_.BordismB.cylinderInCollar M.carrier p)
    (hout : ∀ p, e (C.outCollar p) = _root_.BordismB.cylinderOutCollar M.carrier p) :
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

variable (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)

/-- The bordism attached to the identity diffeomorphism represents the identity. -/
theorem mk_ofDiffeo_refl (M : ClosedManifold m) :
    (Hom.mk (ofDiffeo (Diffeomorph.refl (𝓡 m) M.carrier ∞)) : M ⟶ M) = 𝟙 M :=
  rfl

/-- The bordism attached to a composite of diffeomorphisms represents the composite of the
morphisms attached to them. -/
theorem mk_ofDiffeo_comp_mk_ofDiffeo (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier) :
    (Hom.mk (ofDiffeo f) ≫ Hom.mk (ofDiffeo g) : M ⟶ P) = Hom.mk (ofDiffeo (f.trans g)) :=
  Hom.mk_ofDiffeo_comp_mk_ofDiffeo_eq f g

/-- The morphism attached to a diffeomorphism, followed by the morphism attached to its inverse,
is the identity. -/
theorem mk_ofDiffeo_comp_mk_ofDiffeo_symm :
    (Hom.mk (ofDiffeo f) ≫ Hom.mk (ofDiffeo f.symm) : M ⟶ M) = 𝟙 M :=
  Hom.mk_ofDiffeo_comp_mk_ofDiffeo_symm f

/-- The morphism attached to a diffeomorphism is an isomorphism: no condition on orientations is
left. -/
theorem isIso_mk_ofDiffeo : IsIso (X := M) (Y := N) (Hom.mk (ofDiffeo f)) :=
  BordismB.isIso_mk_ofDiffeo f

/-- Composing a morphism with the morphism attached to a diffeomorphism of its target is
relabelling the outgoing end. -/
theorem mk_comp_mk_ofDiffeo (W : BordismB P M) :
    (Hom.mk W ≫ Hom.mk (ofDiffeo f) : P ⟶ N) = Hom.mk (W.relabelOut f) :=
  Hom.mk_comp_mk_ofDiffeo f W

/-- Composing the morphism attached to a diffeomorphism of the source with a morphism is
relabelling the incoming end. -/
theorem mk_ofDiffeo_comp_mk (W : BordismB N P) :
    (Hom.mk (ofDiffeo f) ≫ Hom.mk W : M ⟶ P) = Hom.mk (W.relabelIn f) :=
  Hom.mk_ofDiffeo_comp_mk f W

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

/-- The straight and the crossed pair of intervals are different endomorphisms of two points:
a diffeomorphism which respects the incoming ends carries each interval to itself, and then it
does not respect the outgoing ends. -/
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
      Hom.mk (ofDiffeo (ClosedManifold.sumComm point point)) := by
  have h : crossedIntervals.Equiv
      (twoIntervals.relabelOut (ClosedManifold.sumComm point point)) :=
    Equiv.of_forall (Diffeomorph.refl _ _ _) (fun p => rfl) (fun p => rfl)
  exact Hom.mk_eq_mk (h.trans
    (((interval_equiv_cylinder.sum interval_equiv_cylinder).trans
      (cylinder_sum_equiv point point)).relabelOut _))

/-- The crossed pair of intervals, composed with itself, is the identity of two points. -/
theorem mk_crossedIntervals_comp_self :
    (Hom.mk crossedIntervals ≫ Hom.mk crossedIntervals : twoPoints ⟶ twoPoints) =
      𝟙 twoPoints := by
  rw [mk_crossedIntervals_eq_mk_ofDiffeo]
  exact Hom.mk_ofDiffeo_comp_mk_ofDiffeo_symm (ClosedManifold.sumComm point point)

/-- The crossed pair of intervals is not the identity of two points. -/
theorem mk_crossedIntervals_ne_id :
    (Hom.mk crossedIntervals : twoPoints ⟶ twoPoints) ≠ 𝟙 twoPoints := fun h =>
  mk_twoIntervals_ne_mk_crossedIntervals (mk_twoIntervals_eq_id.trans h.symm)

/-! ### Three points: the order of composition -/

/-- The exchange of the first two of three points, followed by the exchange of the last two, is
the morphism attached to the composite diffeomorphism "first the first exchange, then the
second", which sends the first point to the third. -/
theorem mk_swapFirst_comp_mk_swapLast :
    (Hom.mk (ofDiffeo swapFirst) ≫ Hom.mk (ofDiffeo swapLast) : threePoints ⟶ threePoints) =
      Hom.mk (ofDiffeo (swapFirst.trans swapLast)) :=
  Hom.mk_ofDiffeo_comp_mk_ofDiffeo_eq swapFirst swapLast

/-- It is not the morphism attached to the composite in the other order, which sends the first
point to the second: `f ≫ g` is `f` followed by `g`, and the two exchanges do not commute in the
bordism category. -/
theorem mk_swapFirst_comp_mk_swapLast_ne :
    (Hom.mk (ofDiffeo swapFirst) ≫ Hom.mk (ofDiffeo swapLast) : threePoints ⟶ threePoints) ≠
      Hom.mk (ofDiffeo (swapLast.trans swapFirst)) := by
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

open ClosedManifold

/-- A bordism from the empty manifold to itself which has no point is the identity of the empty
manifold. -/
theorem mk_eq_id_of_isEmpty (W : BordismB (empty m) (empty m)) [IsEmpty W.carrier] :
    (Hom.mk W : empty m ⟶ empty m) = 𝟙 (empty m) := by
  have := isEmpty_cylinder_empty m
  exact Hom.mk_eq_mk ⟨
    { toEquiv := Equiv.equivOfIsEmpty _ _
      contMDiff_toFun := fun x => isEmptyElim x
      contMDiff_invFun := fun x => isEmptyElim x },
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩⟩

/-- The bordism without points is the identity of the empty manifold. -/
theorem mk_forget_emptyBordism_eq_id (m : ℕ) :
    (Hom.mk (emptyBordism (ClosedOrientedManifold.empty m)
        (ClosedOrientedManifold.empty m)).forget : empty m ⟶ empty m) = 𝟙 (empty m) :=
  have : IsEmpty (emptyBordism (ClosedOrientedManifold.empty m)
      (ClosedOrientedManifold.empty m)).forget.carrier :=
    inferInstanceAs (IsEmpty (emptyBordism (ClosedOrientedManifold.empty m)
      (ClosedOrientedManifold.empty m)).carrier)
  mk_eq_id_of_isEmpty _

/-- A bordism from the empty manifold to itself which has a point is not the identity of the
empty manifold. -/
theorem mk_ne_id_of_nonempty (W : BordismB (empty m) (empty m)) [Nonempty W.carrier] :
    (Hom.mk W : empty m ⟶ empty m) ≠ 𝟙 (empty m) := by
  intro h
  obtain ⟨ψ, -⟩ := Hom.mk_eq_mk_iff.1 h
  exact (isEmpty_cylinder_empty m).false (ψ (Classical.arbitrary _))

/-- The sphere of dimension `m + 1`, a closed manifold read as a bordism from the empty manifold
to itself, is not the identity of the empty manifold. -/
theorem mk_forget_sphere_ne_id (m : ℕ) :
    (Hom.mk (sphere m).forget : empty m ⟶ empty m) ≠ 𝟙 (empty m) :=
  have : Nonempty (sphere m).forget.carrier := _root_.BordismB.nonempty_sphere_carrier m
  mk_ne_id_of_nonempty _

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
theorem not_isIso_mk_forget_sphere (m : ℕ) :
    ¬ IsIso (X := empty m) (Y := empty m) (Hom.mk (sphere m).forget) :=
  have : Nonempty (sphere m).forget.carrier := _root_.BordismB.nonempty_sphere_carrier m
  not_isIso_mk_of_nonempty _

/-- The Klein bottle, a closed surface without an orientation read as a bordism from the empty
manifold to itself, is neither the identity of the empty manifold nor an isomorphism. -/
theorem mk_kleinBottle_ne_id_and_not_isIso :
    (Hom.mk kleinBottle : empty 1 ⟶ empty 1) ≠ 𝟙 (empty 1) ∧
      ¬ IsIso (X := empty 1) (Y := empty 1) (Hom.mk kleinBottle) :=
  have : Nonempty kleinBottle.carrier :=
    inferInstanceAs (Nonempty Manifold.KleinBottle)
  ⟨mk_ne_id_of_nonempty _, not_isIso_mk_of_nonempty _⟩

/-- The cylinder over `M`, a manifold with boundary `M ⊔ M`, read as a bordism from the empty
manifold to `M ⊔ M` and as a bordism from `M ⊔ M` to the empty manifold: the first next to a
cylinder over `M`, glued along `M ⊔ M ⊔ M` with the second next to a cylinder over `M`, is the
cylinder over `M` again (the zigzag identity).  Without orientations the second copy of `M` is
`M` itself. -/
theorem mk_bendIn_whiskerRight_comp_whiskerLeft_mk_bendOut (M : ClosedManifold m) :
    ((Hom.mk (cylinder M).bendIn : 𝟙_ (ClosedManifold m) ⟶ M ⊗ M) ▷ M) ≫ (α_ M M M).hom ≫
        (M ◁ (Hom.mk (cylinder M).bendOut : M ⊗ M ⟶ 𝟙_ (ClosedManifold m))) =
      (λ_ M).hom ≫ (ρ_ M).inv :=
  Hom.zigzag M

end Closed

/-! ### The oriented bordism category -/

section Forget

variable {A B C : ClosedOrientedManifold m}

/-- Forgetting the orientations carries the class of an oriented bordism to the class of the
underlying bordism. -/
theorem forgetFunctor_map_mk (W : _root_.BordismB A B) :
    (forgetFunctor m).map (_root_.BordismB.Hom.mk W : A ⟶ B) = Hom.mk W.forget :=
  rfl

/-- The bordism underlying the cylinder over an oriented manifold is the cylinder over the
underlying manifold, so that forgetting the orientations carries identities to identities. -/
theorem forget_cylinder (A : ClosedOrientedManifold m) :
    (_root_.BordismB.cylinder A).forget = cylinder A.forget :=
  rfl

/-- A gluing of two oriented bordisms is a gluing of the underlying bordisms, so that forgetting
the orientations carries composites to composites. -/
theorem mk_forget_comp_mk_forget_of_isGluing {W₁ : _root_.BordismB A B} {W₂ : _root_.BordismB B C}
    {X : _root_.BordismB A C} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : _root_.BordismB.IsGluing W₁ W₂ X j₁ j₂) :
    (Hom.mk W₁.forget ≫ Hom.mk W₂.forget : A.forget ⟶ C.forget) = Hom.mk X.forget :=
  Hom.mk_comp_mk_eq_of_isGluing h.forget

/-- Equivalent oriented bordisms have equivalent underlying bordisms. -/
theorem forget_equiv_forget {W W' : _root_.BordismB A B} (h : W.Equiv W') :
    W.forget.Equiv W'.forget :=
  h.forget

/-- The bordism underlying the bordism attached to an orientation-preserving diffeomorphism `f`
is the bordism attached to `f`. -/
theorem forget_ofDiffeo (f : A.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ B.carrier)
    (hf : A.orientation.Preserves B.orientation f) :
    (_root_.BordismB.ofDiffeo f hf).forget = ofDiffeo (M := A.forget) (N := B.forget) f :=
  rfl

/-- The positive and the negative point have the same underlying manifold, the point:
forgetting the orientations identifies two objects between which no diffeomorphism preserves the
orientations. -/
theorem forget_point_eq_and_forget_negPoint_eq :
    _root_.BordismB.point.forget = point ∧ _root_.BordismB.negPoint.forget = point :=
  ⟨rfl, rfl⟩

/-- The bordism underlying the oriented interval is the interval. -/
theorem forget_interval : _root_.BordismB.interval.forget = interval :=
  rfl

/-- The bordisms underlying the straight and the crossed pair of oriented intervals are the
straight and the crossed pair of intervals. -/
theorem forget_twoIntervals_eq_and_forget_crossedIntervals_eq :
    _root_.BordismB.twoIntervals.forget = twoIntervals ∧
      _root_.BordismB.crossedIntervals.forget = crossedIntervals :=
  ⟨rfl, rfl⟩

/-- The class of the Klein bottle is not the image of a morphism of the oriented bordism
category: forgetting the orientations is not surjective on morphisms. -/
theorem forgetFunctor_map_ne_mk_kleinBottle
    (f : ClosedOrientedManifold.empty 1 ⟶ ClosedOrientedManifold.empty 1) :
    (forgetFunctor 1).map f ≠ Hom.mk kleinBottle :=
  forget_ne_mk_kleinBottle f

end Forget

/-! ### Dimension one: the half-circles and the circle -/

section OneDim

open ClosedManifold

/-- The half-circle read as a bordism from the empty manifold to two points is not an
isomorphism. -/
theorem not_isIso_mk_coelbow :
    ¬ IsIso (X := empty 0) (Y := point.sum point) (Hom.mk coelbow) :=
  have : Nonempty coelbow.carrier := ⟨interval.inEnd (0 : EuclideanSpace ℝ (Fin 0))⟩
  not_isIso_mk_of_nonempty _

/-- The half-circle read as a bordism from two points to the empty manifold is not an
isomorphism: a gluing of a bordism back with it has a point. -/
theorem not_isIso_mk_elbow :
    ¬ IsIso (X := point.sum point) (Y := empty 0) (Hom.mk elbow) := by
  rintro ⟨g, -, hg⟩
  obtain ⟨V, rfl⟩ := Hom.exists_rep g
  obtain ⟨X, j₁, j₂, hX⟩ := exists_isGluing V elbow
  have hc : (Hom.mk V ≫ Hom.mk elbow : empty 0 ⟶ empty 0) = Hom.mk X :=
    Hom.mk_comp_mk_eq_of_isGluing hX
  rw [hc] at hg
  have : Nonempty X.carrier := ⟨j₂ (interval.inEnd (0 : EuclideanSpace ℝ (Fin 0)))⟩
  exact mk_ne_id_of_nonempty X hg

/-- The two half-circles, glued along the two points, make a closed curve: the composite is an
endomorphism of the empty manifold which is not the identity. -/
theorem mk_coelbow_comp_mk_elbow_ne_id :
    (Hom.mk coelbow ≫ Hom.mk elbow : empty 0 ⟶ empty 0) ≠ 𝟙 (empty 0) := by
  obtain ⟨X, j₁, j₂, hX⟩ := exists_isGluing coelbow elbow
  have hc : (Hom.mk coelbow ≫ Hom.mk elbow : empty 0 ⟶ empty 0) = Hom.mk X :=
    Hom.mk_comp_mk_eq_of_isGluing hX
  rw [hc]
  have : Nonempty X.carrier := ⟨j₁ (interval.inEnd (0 : EuclideanSpace ℝ (Fin 0)))⟩
  exact mk_ne_id_of_nonempty X

/-- Straightening a zigzag of half-circles: the half-circle from the empty manifold to two
points, next to the point, followed by the point next to the half-circle from two points to the
empty manifold, is the identity of the point up to the unit isomorphisms. -/
theorem mk_coelbow_whiskerRight_comp_whiskerLeft_mk_elbow :
    ((Hom.mk coelbow : 𝟙_ (ClosedManifold 0) ⟶ point ⊗ point) ▷ point) ≫
        (α_ point point point).hom ≫
          (point ◁ (Hom.mk elbow : point ⊗ point ⟶ 𝟙_ (ClosedManifold 0))) =
      (λ_ point).hom ≫ (ρ_ point).inv :=
  BordismB.mk_coelbow_whiskerRight_comp_whiskerLeft_mk_elbow

/-- The half-circle from two points to the empty manifold is not the image of a morphism of the
oriented bordism category from two positive points to the empty manifold: an oriented interval
ends at a positive and a negative point. -/
theorem forgetFunctor_map_ne_mk_elbow
    (f : _root_.BordismB.point.sum _root_.BordismB.point ⟶ ClosedOrientedManifold.empty 0) :
    (forgetFunctor 0).map f ≠ Hom.mk elbow :=
  forget_ne_mk_elbow f

/-- The circle, a closed curve read as a bordism from the empty manifold to itself, is neither
the identity of the empty manifold nor an isomorphism. -/
theorem mk_circleBordism_ne_id_and_not_isIso :
    (Hom.mk circleBordism : empty 0 ⟶ empty 0) ≠ 𝟙 (empty 0) ∧
      ¬ IsIso (X := empty 0) (Y := empty 0) (Hom.mk circleBordism) :=
  have := nonempty_circleBordism
  ⟨mk_ne_id_of_nonempty _, not_isIso_mk_of_nonempty _⟩

/-- A gluing along the empty manifold of two bordisms which have points is not connected: it
is the union of two disjoint closed pieces. -/
theorem not_connectedSpace_of_isGluing_empty {W₁ : BordismB M (empty m)}
    {W₂ : BordismB (empty m) P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (hX : IsGluing W₁ W₂ X j₁ j₂) [Nonempty W₁.carrier]
    [Nonempty W₂.carrier] : ¬ ConnectedSpace X.carrier := by
  intro hconn
  have h₁ : IsClosed (Set.range j₁) := (isCompact_range hX.continuous_left).isClosed
  have h₂ : IsClosed (Set.range j₂) := (isCompact_range hX.continuous_right).isClosed
  obtain ⟨x, -, ⟨w₁, rfl⟩, w₂, hw⟩ := isPreconnected_closed_iff.1
    (isPreconnected_univ (α := X.carrier)) _ _ h₁ h₂ hX.range_union.ge
    ⟨j₁ (Classical.arbitrary _), trivial, Set.mem_range_self _⟩
    ⟨j₂ (Classical.arbitrary _), trivial, Set.mem_range_self _⟩
  obtain ⟨y, -⟩ := (hX.eq_iff w₁ w₂).1 hw.symm
  exact isEmptyElim (α := (empty m).carrier) y

/-- The circle composed with itself, two circles, is not the circle: the circle is connected
and two circles are not. -/
theorem mk_circleBordism_comp_mk_circleBordism_ne :
    (Hom.mk circleBordism ≫ Hom.mk circleBordism : empty 0 ⟶ empty 0) ≠
      Hom.mk circleBordism := by
  obtain ⟨X, j₁, j₂, hX⟩ := exists_isGluing circleBordism circleBordism
  have hc : (Hom.mk circleBordism ≫ Hom.mk circleBordism : empty 0 ⟶ empty 0) = Hom.mk X :=
    Hom.mk_comp_mk_eq_of_isGluing hX
  rw [hc]
  intro h
  obtain ⟨ψ, -⟩ := Hom.mk_eq_mk_iff.1 h
  have := nonempty_circleBordism
  have := connectedSpace_circleBordism
  exact not_connectedSpace_of_isGluing_empty hX
    (ψ.symm.surjective.connectedSpace ψ.symm.continuous)

end OneDim

/-! ### Disjoint union -/

section DisjointUnion

open ClosedManifold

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
  tensorHom_comp_tensorHom (C := ClosedManifold m) (X₁ := M) (Y₁ := N) (Z₁ := P)
    (X₂ := M') (Y₂ := N') (Z₂ := P') (Hom.mk W₁) (Hom.mk W₁') (Hom.mk W₂) (Hom.mk W₂')

/-- The unit isomorphism `∅ ⊔ M ≅ M` is the morphism attached to the canonical diffeomorphism. -/
theorem leftUnitor_hom_eq_mk_ofDiffeo (M : ClosedManifold m) :
    (λ_ M).hom = Hom.mk (ofDiffeo (emptySum M)) :=
  rfl

/-- The symmetry `M ⊔ N ≅ N ⊔ M` is the morphism attached to the exchange of the two
summands. -/
theorem braiding_hom_eq_mk_ofDiffeo (M N : ClosedManifold m) :
    (β_ M N).hom = Hom.mk (ofDiffeo (sumComm M N)) :=
  rfl

/-- The symmetry of the point with itself is the crossed pair of intervals. -/
theorem braiding_point_point_hom : (β_ point point).hom = Hom.mk crossedIntervals :=
  mk_crossedIntervals_eq_mk_ofDiffeo.symm

/-- The symmetry of the point with itself is not the identity of two points. -/
theorem braiding_point_point_hom_ne_id : (β_ point point).hom ≠ 𝟙 (point ⊗ point) := by
  rw [braiding_point_point_hom]
  exact mk_crossedIntervals_ne_id

/-- The symmetry, composed with the symmetry in the other order, is the identity. -/
theorem braiding_hom_comp_braiding_hom (M N : ClosedManifold m) :
    (β_ M N).hom ≫ (β_ N M).hom = 𝟙 (M ⊗ N) :=
  SymmetricCategory.symmetry M N

end DisjointUnion

/-! ### Dimension two: the disc and the pair of pants -/

section TwoDim

/-- The disc, a surface with boundary the circle read as a bordism from the empty manifold to
the circle, glued into the first leg of the pair of pants, gives the cylinder over the circle:
the composite is the unit isomorphism `∅ ⊔ S¹ ≅ S¹`. -/
theorem mk_forget_disc_whiskerRight_comp_mk_forget_pants :
    ((Hom.mk disc.forget : 𝟙_ (ClosedManifold 1) ⟶ circle.forget) ▷ circle.forget) ≫
      (Hom.mk pants.forget : circle.forget ⊗ circle.forget ⟶ circle.forget) =
        (λ_ circle.forget).hom := by
  have h := congrArg (forgetFunctor 1).map _root_.BordismB.mk_disc_whiskerRight_comp_mk_pants
  rw [Functor.map_comp] at h
  exact h

/-- The disc is not an isomorphism from the empty manifold to the circle. -/
theorem not_isIso_mk_forget_disc :
    ¬ IsIso (X := ClosedManifold.empty 1) (Y := circle.forget) (Hom.mk disc.forget) :=
  have : Nonempty disc.forget.carrier :=
    ⟨disc.forget.outCollar (Manifold.halfLineMk 0, (1 : Circle))⟩
  not_isIso_mk_of_nonempty disc.forget

end TwoDim

end BordismB.CategorySanity

end Unoriented
