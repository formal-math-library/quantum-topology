/-
Tests for half-projective topological quantum field theories.
-/
import Canon.AlgebraicTopology.TQFT.ThreeDim.Basic
import Canon.Bordism.EulerTheory
import Canon.Bordism.HalfProjective
import Canon.Lemmas.Bordism.GluingRank
import Canon.Lemmas.Bordism.HalfProjectiveDual
import Canon.Lemmas.Bordism.HalfProjectiveTheories

/-!
# Tests for `Canon.Bordism.HalfProjective`

The number `μ(W₁, W₂)`.  The seam map sends a component of the common end to the pair of the
components that contain it.  The number is `0` when one of the two bordisms is a cylinder or a
mapping cylinder, and when the common end is connected; it does not depend on the
representatives of the two classes, nor on the direction in which the gluing is read.  For every
gluing `X` of `W₁` and `W₂` along `N` it is `b₀(N) + b₀(X) - b₀(W₁) - b₀(W₂)`, the rank of the
connecting homomorphism by the exactness of the Mayer–Vietoris sequence; for connected `W₁` and
`W₂` and nonempty `N` it is `b₀(N) - 1`.  For the two halves of `M × S¹`, the cylinder over a
connected `M` with both ends outgoing and its reverse, it is `1`: this is the case of
`S² × S¹`.

The theories.  The value on a cylinder is the identity; the value on any gluing `X` of `W₁` and
`W₂` is `x ^ μ(W₁, W₂)` times the composite of the values; the rule is the functorial one when
the common end is connected and when one of the bordisms is a mapping cylinder; the value on
`S² × S¹` is `x` times the composite of the values on its two halves.  With respect to `0` the
value on `S² × S¹` is zero.  The module of the empty manifold is the ground ring and the module
of a disjoint union is the tensor product.  The modules are finitely generated and projective,
and the module of `M` with the opposite orientation is the dual of the module of `M`, for every
`x`: these requirements on a topological quantum field theory need no separate field.

Examples.  The theories with respect to `1` are the topological quantum field theories with
values in modules, in both directions; the Euler characteristic theory is one.  For a unit `x`
the component theory, whose value on `W : M → N` is `x ^ (b₀(W) - b₀(M))`, is a half-projective
theory with respect to `x`: its value on `S² × S¹` is `x`, while the values on the two halves
are `x` and `x⁻¹`, so that for `x ≠ 1` it is not functorial.  A theory that is functorial on the
two halves of `S² × S¹` and does not vanish on `S² × S¹` is half-projective with respect to `1`
only.  The component theory with respect to `2` over `ℚ` does not vanish on the cylinder over
`S²` nor on this cylinder with both ends outgoing.
-/

namespace BordismB.HalfProjectiveSanity

open CategoryTheory MonoidalCategory BordismB.ClosedOrientedManifold
open scoped TensorProduct

variable {m : ℕ} {R : Type} [CommRing R] {x : R} {M N P : ClosedOrientedManifold m}

/-! ### The number `μ(W₁, W₂)` -/

/-- The seam map sends the component of a point `y` of the common end to the pair of the
components of `y` in the two bordisms. -/
theorem seamMap_single_mk (W₁ : BordismB M N) (W₂ : BordismB N P) (y : N.carrier) :
    seamMap W₁ W₂ (Finsupp.single (ConnectedComponents.mk y) 1) =
      (Finsupp.single (ConnectedComponents.mk (W₁.outCollar (Manifold.halfLineMk 0, y))) 1,
        Finsupp.single (ConnectedComponents.mk (W₂.inCollar (Manifold.halfLineMk 0, y))) 1) :=
  seamMap_single W₁ W₂ _ 1

/-- Gluing the cylinder to the outgoing end: the number `μ` is `0`. -/
theorem gluingRank_cylinder_right_eq_zero (W : BordismB M N) : gluingRank W (cylinder N) = 0 :=
  gluingRank_cylinder_right W

/-- Gluing the cylinder to the incoming end: the number `μ` is `0`. -/
theorem gluingRank_cylinder_left_eq_zero (W : BordismB M N) : gluingRank (cylinder M) W = 0 :=
  gluingRank_cylinder_left W

/-- The number `μ` is `0` when the common end is connected. -/
theorem gluingRank_eq_zero_of_connectedSpace (W₁ : BordismB M N) (W₂ : BordismB N P)
    [ConnectedSpace N.carrier] : gluingRank W₁ W₂ = 0 :=
  gluingRank_eq_zero_of_injective_compOut W₁ W₂ fun _ _ _ => Subsingleton.elim _ _

/-- The number `μ` depends only on the classes of the two bordisms. -/
theorem gluingRank_eq_of_equiv {W₁ W₁' : BordismB M N} {W₂ W₂' : BordismB N P}
    (h₁ : W₁.Equiv W₁') (h₂ : W₂.Equiv W₂') : gluingRank W₁ W₂ = gluingRank W₁' W₂' :=
  h₁.gluingRank_eq h₂

/-- The number `μ` of the gluing read backwards, of the reversed bordisms in the other order,
is the same. -/
theorem gluingRank_reverse_reverse (W₁ : BordismB M N) (W₂ : BordismB N P) :
    gluingRank W₂.reverse W₁.reverse = gluingRank W₁ W₂ :=
  gluingRank_reverse W₁ W₂

/-- For every gluing `X` of `W₁` and `W₂` along `N`, the number `μ` is
`b₀(N) + b₀(X) - b₀(W₁) - b₀(W₂)`: the end `H₁(X) → H₀(N) → H₀(W₁) ⊕ H₀(W₂) → H₀(X) → 0` of
the Mayer–Vietoris sequence is exact. -/
theorem gluingRank_add_card_of_isGluing {W₁ : BordismB M N} {W₂ : BordismB N P}
    {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : IsGluing W₁ W₂ X j₁ j₂) :
    gluingRank W₁ W₂ + Nat.card (ConnectedComponents W₁.carrier) +
        Nat.card (ConnectedComponents W₂.carrier) =
      Nat.card (ConnectedComponents N.carrier) + Nat.card (ConnectedComponents X.carrier) := by
  simpa only [Nat.card_eq_fintype_card] using h.gluingRank_add_card

/-- For connected bordisms `W₁` and `W₂` with a nonempty common end `N`, the number `μ` is
`b₀(N) - 1`. -/
theorem gluingRank_add_one_of_connectedSpace (W₁ : BordismB M N) (W₂ : BordismB N P)
    [Nonempty N.carrier] [ConnectedSpace W₁.carrier] [ConnectedSpace W₂.carrier] :
    gluingRank W₁ W₂ + 1 = Nat.card (ConnectedComponents N.carrier) := by
  rw [Nat.card_eq_fintype_card]
  exact gluingRank_add_one_of_card_eq_one W₁ W₂
    (Fintype.card_eq_one_iff.2 ⟨ConnectedComponents.mk (Classical.arbitrary W₁.carrier),
      fun _ => Subsingleton.elim _ _⟩)
    (Fintype.card_eq_one_iff.2 ⟨ConnectedComponents.mk (Classical.arbitrary W₂.carrier),
      fun _ => Subsingleton.elim _ _⟩)

/-- The two halves of `M × S¹` for a connected closed manifold `M`, the cylinder over `M` with
both ends outgoing and its reverse: the number `μ` is `1`. -/
theorem gluingRank_bendIn_cylinder_reverse_eq_one (M : ClosedOrientedManifold m)
    [ConnectedSpace M.carrier] :
    gluingRank (cylinder M).bendIn (cylinder M).bendIn.reverse = 1 :=
  gluingRank_bendIn_cylinder_reverse M

/-- The two halves of `S² × S¹`: the number `μ` is `1`. -/
theorem gluingRank_sphere_two :
    gluingRank (cylinder (sphere 2)).bendIn (cylinder (sphere 2)).bendIn.reverse = 1 :=
  gluingRank_bendIn_cylinder_reverse (sphere 2)

/-- The gluing of the zigzag identity of the cylinder over `M` with both ends outgoing and the
cylinder with both ends incoming, along `M ⊔ M̄ ⊔ M`: the number `μ` is `0`. -/
theorem gluingRank_zigzag_eq_zero (M : ClosedOrientedManifold m) :
    gluingRank (((cylinder M).bendIn.sum (cylinder M)).relabelOut (sumAssoc M M.reverse M)
        (preserves_sumAssoc M M.reverse M)) ((cylinder M).sum (cylinder M).bendOut) = 0 :=
  gluingRank_zigzag M

/-! ### The rule for gluings -/

/-- The value on the cylinder over `M` is the identity. -/
theorem map_mk_cylinder (Z : HalfProjectiveTQFT m R x) (M : ClosedOrientedManifold m) :
    Z.map (Hom.mk (cylinder M) : M ⟶ M) = 𝟙 (Z.obj M) :=
  Z.map_id M

/-- The value on any gluing `X` of `W₁` and `W₂` along their common end is `x ^ μ(W₁, W₂)`
times the composite of the value on `W₁` followed by the value on `W₂`. -/
theorem map_mk_of_isGluing (Z : HalfProjectiveTQFT m R x) {W₁ : BordismB M N}
    {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    Z.map (Hom.mk X : M ⟶ P) =
      x ^ gluingRank W₁ W₂ • (Z.map (Hom.mk W₁ : M ⟶ N) ≫ Z.map (Hom.mk W₂ : N ⟶ P)) := by
  rw [← Z.map_comp W₁ W₂]
  exact congrArg (fun f => Z.map f) (Hom.mk_comp_mk_eq_of_isGluing h).symm

/-- Along a connected common end the rule is the functorial one. -/
theorem map_comp_of_connectedSpace (Z : HalfProjectiveTQFT m R x) [ConnectedSpace N.carrier]
    (f : M ⟶ N) (g : N ⟶ P) : Z.map (f ≫ g) = Z.map f ≫ Z.map g := by
  obtain ⟨W₁, rfl⟩ := Hom.exists_rep f
  obtain ⟨W₂, rfl⟩ := Hom.exists_rep g
  exact Z.map_comp_of_gluingRank_eq_zero W₁ W₂ (gluingRank_eq_zero_of_connectedSpace W₁ W₂)

open scoped Manifold ContDiff in
/-- The rule is the functorial one when the second bordism is the mapping cylinder of a
diffeomorphism. -/
theorem map_comp_mk_ofDiffeo (Z : HalfProjectiveTQFT m R x) (g : M ⟶ N)
    (f : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier) (hf : N.orientation.Preserves P.orientation f) :
    Z.map (g ≫ (Hom.mk (ofDiffeo f hf) : N ⟶ P)) =
      Z.map g ≫ Z.map (Hom.mk (ofDiffeo f hf) : N ⟶ P) :=
  Z.map_comp_ofDiffeo g f hf

/-- The value on `M × S¹`, for a connected closed manifold `M`, is `x` times the composite of
the values on its two halves. -/
theorem map_bendIn_cylinder_comp_reverse (Z : HalfProjectiveTQFT m R x)
    (M : ClosedOrientedManifold m) [ConnectedSpace M.carrier] :
    Z.map ((Hom.mk (cylinder M).bendIn : empty m ⟶ M.sum M.reverse) ≫
        (Hom.mk (cylinder M).bendIn.reverse : M.sum M.reverse ⟶ empty m)) =
      x • (Z.map (Hom.mk (cylinder M).bendIn : empty m ⟶ M.sum M.reverse) ≫
        Z.map (Hom.mk (cylinder M).bendIn.reverse : M.sum M.reverse ⟶ empty m)) := by
  rw [Z.map_comp, gluingRank_bendIn_cylinder_reverse, pow_one]

/-- With respect to `0`, the value on a gluing with `μ ≠ 0` is zero. -/
theorem map_comp_eq_zero_of_gluingRank_ne_zero (Z : HalfProjectiveTQFT m R 0) (W₁ : BordismB M N)
    (W₂ : BordismB N P) (h : gluingRank W₁ W₂ ≠ 0) :
    Z.map ((Hom.mk W₁ : M ⟶ N) ≫ (Hom.mk W₂ : N ⟶ P)) = 0 :=
  Z.map_comp_eq_zero W₁ W₂ h

/-- With respect to `0`, the value on `S² × S¹` is zero. -/
theorem map_sphere_two_eq_zero (Z : HalfProjectiveTQFT 2 R 0) :
    Z.map ((Hom.mk (cylinder (sphere 2)).bendIn : empty 2 ⟶ (sphere 2).sum (sphere 2).reverse) ≫
      (Hom.mk (cylinder (sphere 2)).bendIn.reverse :
        (sphere 2).sum (sphere 2).reverse ⟶ empty 2)) = 0 :=
  Z.map_comp_eq_zero _ _ (by rw [gluingRank_bendIn_cylinder_reverse]; exact one_ne_zero)

/-- With respect to `1`, the rule is the functorial one. -/
theorem map_comp_of_one (Z : HalfProjectiveTQFT m R 1) (f : M ⟶ N) (g : N ⟶ P) :
    Z.map (f ≫ g) = Z.map f ≫ Z.map g :=
  Z.map_comp_one f g

/-- Over a field, a theory that is functorial on the two halves of `S² × S¹` and does not
vanish on `S² × S¹` is half-projective with respect to `1` only. -/
theorem eq_one_of_map_sphere_two_ne_zero {K : Type} [Field K] {x : K}
    (Z : HalfProjectiveTQFT 2 K x)
    (h : Z.map ((Hom.mk (cylinder (sphere 2)).bendIn :
        empty 2 ⟶ (sphere 2).sum (sphere 2).reverse) ≫
        (Hom.mk (cylinder (sphere 2)).bendIn.reverse :
          (sphere 2).sum (sphere 2).reverse ⟶ empty 2)) =
      Z.map (Hom.mk (cylinder (sphere 2)).bendIn : empty 2 ⟶ (sphere 2).sum (sphere 2).reverse) ≫
        Z.map (Hom.mk (cylinder (sphere 2)).bendIn.reverse :
          (sphere 2).sum (sphere 2).reverse ⟶ empty 2))
    (h0 : Z.map ((Hom.mk (cylinder (sphere 2)).bendIn :
        empty 2 ⟶ (sphere 2).sum (sphere 2).reverse) ≫
        (Hom.mk (cylinder (sphere 2)).bendIn.reverse :
          (sphere 2).sum (sphere 2).reverse ⟶ empty 2)) ≠ 0) : x = 1 := by
  have h1 := map_bendIn_cylinder_comp_reverse Z (sphere 2)
  rw [← h] at h1
  by_contra hx
  refine h0 ?_
  have h2 : (x - 1) • Z.map ((Hom.mk (cylinder (sphere 2)).bendIn :
      empty 2 ⟶ (sphere 2).sum (sphere 2).reverse) ≫
      (Hom.mk (cylinder (sphere 2)).bendIn.reverse :
        (sphere 2).sum (sphere 2).reverse ⟶ empty 2)) = 0 := by
    rw [sub_smul, one_smul, ← h1, sub_self]
  exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hx)

/-! ### The other requirements on a topological quantum field theory -/

/-- The module of the empty manifold is the ground ring. -/
theorem nonempty_obj_empty_linearEquiv (Z : HalfProjectiveTQFT m R x) :
    Nonempty (Z.obj (empty m) ≃ₗ[R] R) :=
  ⟨Z.unitIso.symm.toLinearEquiv⟩

/-- The module of a disjoint union is the tensor product of the modules. -/
theorem nonempty_obj_sum_linearEquiv (Z : HalfProjectiveTQFT m R x)
    (M N : ClosedOrientedManifold m) :
    Nonempty (Z.obj (M.sum N) ≃ₗ[R] Z.obj M ⊗[R] Z.obj N) :=
  ⟨(Z.tensorIso M N).symm.toLinearEquiv⟩

/-- The modules are finitely generated, for every `x`. -/
theorem finite_obj (Z : HalfProjectiveTQFT m R x) (M : ClosedOrientedManifold m) :
    Module.Finite R (Z.obj M) :=
  Z.finite_obj M

/-- The modules are projective, for every `x`. -/
theorem projective_obj (Z : HalfProjectiveTQFT m R x) (M : ClosedOrientedManifold m) :
    Module.Projective R (Z.obj M) :=
  Z.projective_obj M

/-- The module of `M` with the opposite orientation is the dual of the module of `M`, for every
`x`: there is a linear equivalence which sends `b` to the linear form `a ↦ ⟨b, a⟩`, the pairing
being the value on the cylinder over `M` with both ends incoming. -/
theorem exists_dual_linearEquiv (Z : HalfProjectiveTQFT m R x) (M : ClosedOrientedManifold m) :
    ∃ e : Z.obj M.reverse ≃ₗ[R] Module.Dual R (Z.obj M), ∀ (b : Z.obj M.reverse) (a : Z.obj M),
      e b a = Z.unitIso.inv.hom ((Z.map (Hom.mk (cylinder M).bendOut :
        M.reverse.sum M ⟶ empty m)).hom ((Z.tensorIso M.reverse M).hom.hom (b ⊗ₜ[R] a))) :=
  ⟨Z.dualEquiv M, fun _ _ => rfl⟩

/-! ### Examples -/

/-- A topological quantum field theory with values in modules is a half-projective theory with
respect to `1`, with the same modules. -/
theorem ofTQFT_obj (Z : TQFT m (ModuleCat.{0} R)) (M : ClosedOrientedManifold m) :
    (HalfProjectiveTQFT.ofTQFT Z).obj M = Z.obj M :=
  rfl

/-- A topological quantum field theory with values in modules is a half-projective theory with
respect to `1`, with the same maps. -/
theorem ofTQFT_map (Z : TQFT m (ModuleCat.{0} R)) (f : M ⟶ N) :
    (HalfProjectiveTQFT.ofTQFT Z).map f = Z.map f :=
  rfl

/-- A half-projective theory with respect to `1` is a topological quantum field theory, with
the same maps. -/
theorem toTQFT_map (Z : HalfProjectiveTQFT m R 1) (f : M ⟶ N) : Z.toTQFT.map f = Z.map f :=
  rfl

/-- A half-projective theory with respect to `1` is a topological quantum field theory, with
the same tensor comparisons. -/
theorem toTQFT_μ (Z : HalfProjectiveTQFT m R 1) (M N : ClosedOrientedManifold m) :
    Functor.LaxMonoidal.μ Z.toTQFT.toFunctor M N = (Z.tensorIso M N).hom :=
  rfl

/-- A half-projective theory with respect to `1` is a topological quantum field theory, with
the same unit comparison. -/
theorem toTQFT_ε (Z : HalfProjectiveTQFT m R 1) :
    Functor.LaxMonoidal.ε Z.toTQFT.toFunctor = Z.unitIso.hom :=
  rfl

/-- From a half-projective theory with respect to `1` to a topological quantum field theory and
back: the same theory. -/
theorem ofTQFT_toTQFT (Z : HalfProjectiveTQFT m R 1) : HalfProjectiveTQFT.ofTQFT Z.toTQFT = Z := by
  obtain ⟨obj, map, map_id, map_comp, unitIso, tensorIso, _, _, _, _, _⟩ := Z
  unfold HalfProjectiveTQFT.ofTQFT
  congr 1
  · exact Iso.ext rfl
  · funext M N
    exact Iso.ext rfl

/-- From a topological quantum field theory to a half-projective theory with respect to `1` and
back: the same functor. -/
theorem toTQFT_ofTQFT_toFunctor (Z : TQFT m (ModuleCat.{0} R)) :
    (HalfProjectiveTQFT.ofTQFT Z).toTQFT.toFunctor = Z.toFunctor :=
  rfl

/-- The Euler characteristic theory is a half-projective theory with respect to `1`: its value
on the class of a bordism `W` is the multiplication by the weight of `W`. -/
theorem ofTQFT_eulerTQFT_map_mk (κ ℓ : ℂ) (W : BordismB M N) :
    (HalfProjectiveTQFT.ofTQFT (eulerTQFT m κ ℓ)).map (Hom.mk W : M ⟶ N) =
      ModuleCat.ofHom (eulerWeight κ ℓ W • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) :=
  rfl

/-- The component theory with respect to a unit `x`: the value on the class of a bordism
`W : M → N` is the multiplication by `x ^ (b₀(W) - b₀(M))`. -/
theorem componentTheory_map_mk_apply (x : Rˣ) (W : BordismB M N) (r : R) :
    ((HalfProjectiveTQFT.componentTheory m x).map (Hom.mk W : M ⟶ N)).hom r =
      ((x ^ ((Nat.card (ConnectedComponents W.carrier) : ℤ) -
        Nat.card (ConnectedComponents M.carrier)) : Rˣ) : R) * r := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rfl

/-- The component theory on the cylinder over a connected closed manifold `M` with both ends
outgoing, one half of `M × S¹`: the multiplication by `x`. -/
theorem componentTheory_map_bendIn_cylinder_apply (x : Rˣ) (M : ClosedOrientedManifold m)
    [ConnectedSpace M.carrier] (r : R) :
    ((HalfProjectiveTQFT.componentTheory m x).map
        (Hom.mk (cylinder M).bendIn : empty m ⟶ M.sum M.reverse)).hom r = (x : R) * r := by
  rw [HalfProjectiveTQFT.componentTheory_map_apply, componentScalar_mk,
    componentWeight_bendIn_cylinder]

/-- The component theory on the reverse of the cylinder over a connected closed manifold `M`
with both ends outgoing, the other half of `M × S¹`: the multiplication by `x⁻¹`. -/
theorem componentTheory_map_bendIn_cylinder_reverse_apply (x : Rˣ) (M : ClosedOrientedManifold m)
    [ConnectedSpace M.carrier] (r : R) :
    ((HalfProjectiveTQFT.componentTheory m x).map
        (Hom.mk (cylinder M).bendIn.reverse : M.sum M.reverse ⟶ empty m)).hom r =
      ((x⁻¹ : Rˣ) : R) * r := by
  rw [HalfProjectiveTQFT.componentTheory_map_apply, componentScalar_mk,
    componentWeight_bendIn_cylinder_reverse]

/-- The component theory on `M × S¹`, for a connected closed manifold `M`: the multiplication
by `x`, while the composite of the values on the two halves is the identity. -/
theorem componentTheory_map_bendIn_cylinder_comp_reverse_apply (x : Rˣ)
    (M : ClosedOrientedManifold m) [ConnectedSpace M.carrier] (r : R) :
    ((HalfProjectiveTQFT.componentTheory m x).map
        ((Hom.mk (cylinder M).bendIn : empty m ⟶ M.sum M.reverse) ≫
          (Hom.mk (cylinder M).bendIn.reverse : M.sum M.reverse ⟶ empty m))).hom r =
      (x : R) * r := by
  rw [HalfProjectiveTQFT.componentTheory_map_apply, componentScalar_mk_comp_mk,
    gluingRank_bendIn_cylinder_reverse, componentWeight_bendIn_cylinder,
    componentWeight_bendIn_cylinder_reverse, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    mul_one, pow_one]

/-- For `x ≠ 1` the component theory is not functorial: its value on `S² × S¹` is not the
composite of its values on the two halves. -/
theorem componentTheory_map_sphere_two_ne (x : Rˣ) (hx : (x : R) ≠ 1) :
    (HalfProjectiveTQFT.componentTheory 2 x).map
        ((Hom.mk (cylinder (sphere 2)).bendIn : empty 2 ⟶ (sphere 2).sum (sphere 2).reverse) ≫
          (Hom.mk (cylinder (sphere 2)).bendIn.reverse :
            (sphere 2).sum (sphere 2).reverse ⟶ empty 2)) ≠
      (HalfProjectiveTQFT.componentTheory 2 x).map
          (Hom.mk (cylinder (sphere 2)).bendIn : empty 2 ⟶ (sphere 2).sum (sphere 2).reverse) ≫
        (HalfProjectiveTQFT.componentTheory 2 x).map
          (Hom.mk (cylinder (sphere 2)).bendIn.reverse :
            (sphere 2).sum (sphere 2).reverse ⟶ empty 2) := by
  intro h
  have e3 := componentTheory_map_bendIn_cylinder_comp_reverse_apply x (sphere 2) 1
  have e1 := componentTheory_map_bendIn_cylinder_apply x (sphere 2) 1
  have e2 := componentTheory_map_bendIn_cylinder_reverse_apply x (sphere 2) ((x : R) * 1)
  rw [h] at e3
  have e4 : ((x⁻¹ : Rˣ) : R) * ((x : R) * 1) = (x : R) * 1 :=
    e2.symm.trans ((congrArg _ e1).symm.trans e3)
  rw [mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one] at e4
  exact hx e4.symm

/-- There is a half-projective theory of dimension three over the rational numbers with respect
to `2`. -/
theorem nonempty_halfProjectiveTQFT_two : Nonempty (HalfProjectiveTQFT 2 ℚ 2) :=
  ⟨HalfProjectiveTQFT.componentTheory 2 (Units.mk0 (2 : ℚ) two_ne_zero)⟩

/-- There is a half-projective theory of dimension three over the rational numbers with respect
to `2` whose values on the cylinder over the sphere `S²` and on this cylinder with both ends
outgoing are not zero: gluing a cylinder to a bordism has `μ = 0` and leaves the value of the
bordism as it is, whereas a rule with a positive exponent of `2` for such a gluing would make the
value zero. -/
theorem exists_map_cylinder_ne_zero_and_map_bendIn_cylinder_ne_zero :
    ∃ Z : HalfProjectiveTQFT 2 ℚ 2,
      Z.map (Hom.mk (cylinder (sphere 2)) : sphere 2 ⟶ sphere 2) ≠ 0 ∧
        Z.map (Hom.mk (cylinder (sphere 2)).bendIn :
          empty 2 ⟶ (sphere 2).sum (sphere 2).reverse) ≠ 0 := by
  refine ⟨HalfProjectiveTQFT.componentTheory 2 (Units.mk0 (2 : ℚ) two_ne_zero), fun h => ?_,
    fun h => ?_⟩
  · have e := map_mk_cylinder
      (HalfProjectiveTQFT.componentTheory 2 (Units.mk0 (2 : ℚ) two_ne_zero)) (sphere 2)
    rw [h] at e
    have e1 : (0 : ℚ) = 1 := congrArg (fun f => f.hom (1 : ℚ)) e
    exact zero_ne_one e1
  · have e := componentTheory_map_bendIn_cylinder_apply (Units.mk0 (2 : ℚ) two_ne_zero)
      (sphere 2) 1
    rw [h] at e
    have e1 : (0 : ℚ) = 2 * 1 := e
    norm_num at e1

/-! ### The older part of the library -/

/-- The exponent in the older part of the library's `HalfProjectiveTQFT` is the same number: for three
cobordisms of that library whose spaces are homeomorphic to those of `W₁`, of `W₂` and of a
gluing `X` of them, with the middle manifold homeomorphic to the common end, the number
`ClosedOrientedManifold.Cobordism.gluingDefect` is `μ(W₁, W₂)`. -/
theorem gluingDefect_eq_gluingRank {Y₀ Y₁ Y₂ : _root_.ClosedOrientedManifold.{0} m}
    (V₁ : Y₀.Cobordism Y₁) (V₂ : Y₁.Cobordism Y₂) (V : Y₀.Cobordism Y₂) {W₁ : BordismB M N}
    {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) (eN : Y₁.carrier ≃ₜ N.carrier)
    (e₁ : V₁.W ≃ₜ W₁.carrier) (e₂ : V₂.W ≃ₜ W₂.carrier) (e : V.W ≃ₜ X.carrier) :
    V₁.gluingDefect V₂ V = gluingRank W₁ W₂ := by
  have hc := gluingRank_add_card_of_isGluing h
  have hN : Nat.card (ConnectedComponents Y₁.carrier) =
      Nat.card (ConnectedComponents N.carrier) := Nat.card_congr eN.connectedComponentsEquiv
  have h₁ : Nat.card (ConnectedComponents V₁.W) = Nat.card (ConnectedComponents W₁.carrier) :=
    Nat.card_congr e₁.connectedComponentsEquiv
  have h₂ : Nat.card (ConnectedComponents V₂.W) = Nat.card (ConnectedComponents W₂.carrier) :=
    Nat.card_congr e₂.connectedComponentsEquiv
  have hX : Nat.card (ConnectedComponents V.W) = Nat.card (ConnectedComponents X.carrier) :=
    Nat.card_congr e.connectedComponentsEquiv
  change Nat.card (ConnectedComponents Y₁.carrier) + Nat.card (ConnectedComponents V.W) -
    Nat.card (ConnectedComponents V₁.W) - Nat.card (ConnectedComponents V₂.W) = _
  omega

end BordismB.HalfProjectiveSanity
