import Canon.AlgebraicGeometry.Spectral.EllipticCurve.Preoriented
import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack.Sanity
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Tests for the moduli stack of elliptic curves and its invariant differentials
-/

namespace AlgebraicGeometry.EllipticCurve

universe u

open CategoryTheory Opposite

attribute [local instance] grpObj

/-- `Mc` is fibred in groupoids: a map of `Mc` lying over an isomorphism of rings is an
isomorphism, so the fibre over `R` is the groupoid `Ell(R)^≃`.
See more: Lurie, Elliptic Cohomology I, Remark 2.4.2.
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
See more: Lurie, A survey of elliptic cohomology, §1.3, unnumbered.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 275).
See more: Lurie, A survey of elliptic cohomology, p. 28, prose (§4.1).
Catalogue: ht-def-moduli-stack-of-elliptic-curves. -/
theorem moduliStack_p_reflectsIsomorphisms : moduliStack.{u}.p.ReflectsIsomorphisms := by
  refine ⟨fun {X Y} f hf => ?_⟩
  have : IsIso (Total.Hom.ring f) := (isIso_op_iff _).mp hf
  have : IsIso (Total.Hom.map f) := f.isPullback.isIso_fst_of_isIso
  refine ⟨⟨⟨inv (Total.Hom.ring f), inv (Total.Hom.map f), ?_, ?_⟩, ?_, ?_⟩⟩
  · refine IsPullback.of_horiz_isIso ⟨?_⟩
    rw [IsIso.inv_comp_eq, ← Category.assoc, f.isPullback.w, Category.assoc, ← Spec.map_comp,
      IsIso.inv_hom_id, Spec.map_id, Category.comp_id]
  · rw [IsIso.comp_inv_eq, Category.assoc, f.zero_comp, ← Category.assoc, ← Spec.map_comp,
      IsIso.hom_inv_id, Spec.map_id]
    exact (Category.id_comp _).symm
  · exact Total.Hom.ext (IsIso.inv_hom_id _) (IsIso.hom_inv_id _)
  · exact Total.Hom.ext (IsIso.hom_inv_id _) (IsIso.inv_hom_id _)

/-- Every elliptic curve over every commutative ring `R` is an `R`-point of `Mc`: the fibre of
`Mc` over `R` is nonempty as soon as `Ell(R)` is.
See more: Lurie, Elliptic Cohomology I, Remark 2.4.2.
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
See more: Lurie, A survey of elliptic cohomology, §1.3, unnumbered.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 275).
See more: Lurie, A survey of elliptic cohomology, p. 28, prose (§4.1).
Catalogue: ht-def-moduli-stack-of-elliptic-curves. -/
theorem exists_moduliStack_point (R : CommRingCat.{u}) (E : EllipticCurve R) :
    ∃ X : moduliStack.{u}.obj, moduliStack.p.obj X = op R :=
  ⟨⟨R, E⟩, rfl⟩

/-- Degenerate case: the fibre of `Mc` over the zero ring is nonempty. It contains the empty
scheme `Spec 0`, an elliptic curve over `0`, so `Ell(0)^≃` is not empty.
See more: Lurie, Elliptic Cohomology I, Remark 2.4.2.
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
See more: Lurie, A survey of elliptic cohomology, §1.3, unnumbered.
See more: Lurie, Elliptic Cohomology II: Orientations, §7, unnumbered, prose (p. 275).
See more: Lurie, A survey of elliptic cohomology, p. 28, prose (§4.1).
Catalogue: ht-def-moduli-stack-of-elliptic-curves. -/
theorem moduliStack_fiber_zeroRing_nonempty :
    Nonempty (moduliStack.{u}.p.Fiber (op (CommRingCat.of PUnit.{u + 1}))) :=
  ⟨⟨⟨CommRingCat.of PUnit.{u + 1}, ⟨_, isEllipticCurve_zeroRing⟩⟩, rfl⟩⟩

variable {R : CommRingCat.{u}}

open scoped MonObj in
/-- On `Lie E`, scaling by `0` (`ε ↦ 0`) sends every tangent vector to the zero tangent vector.
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
theorem dualNumbersScale_zero_comp (E : EllipticCurve R) (x : E.tangentSpace) :
    dualNumbersScale (0 : R) ≫ x.1 = 1 := by
  have h : dualNumbersScale (0 : R) =
      Over.homMk (U := dualNumbers R) (V := Over.mk (𝟙 (Spec R)))
        (Spec.map (CommRingCat.ofHom (algebraMap R (DualNumber R)))) (Category.comp_id _) ≫
        dualNumbersFst R := by
    ext1
    simp only [dualNumbersScale, dualNumbersFst, Over.comp_left, Over.homMk_left,
      ← Spec.map_comp]
    congr 1
    ext a <;> simp only [zero_smul, AlgHom.toRingHom_eq_coe, ConcreteCategory.hom_ofHom,
      RingHom.coe_coe, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
      AlgHom.comp_algebraMap_of_tower, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      TrivSqZeroExt.fst_map, TrivSqZeroExt.snd_map, DualNumber.fst_eps, DualNumber.snd_eps,
      LinearMap.zero_apply, TrivSqZeroExt.fstHom_apply, map_zero, TrivSqZeroExt.fst_zero,
      TrivSqZeroExt.snd_zero]
  rw [h, Category.assoc, x.2.out, MonObj.comp_one]

/-- On `Lie E`, scaling by `1` (`ε ↦ ε`) is the identity.
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
theorem dualNumbersScale_one_comp (E : EllipticCurve R) (x : E.tangentSpace) :
    dualNumbersScale (1 : R) ≫ x.1 = x.1 := by
  have h : dualNumbersScale (1 : R) = 𝟙 _ := by
    ext1
    simp only [dualNumbersScale, Over.homMk_left, Over.id_left]
    show Spec.map _ = 𝟙 (Spec (CommRingCat.of (DualNumber R)))
    rw [← Spec.map_id]
    congr 1
    ext a <;> simp only [one_smul, TrivSqZeroExt.map_id, AlgHom.toRingHom_eq_coe,
      AlgHom.id_toRingHom, CommRingCat.ofHom_id, CommRingCat.hom_id, RingHomCompTriple.comp_eq,
      RingHom.id_apply, DualNumber.fst_eps, DualNumber.snd_eps]
  rw [h, Category.id_comp]

/-- Degenerate case: over the zero ring `ω_E = 0`.
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
theorem hodge_subsingleton [Subsingleton R] (E : EllipticCurve R) : Subsingleton E.hodge := by
  refine ⟨fun a b => Subtype.ext (funext fun S => funext fun x => ?_)⟩
  have : Subsingleton S := by
    refine ⟨fun p q => ?_⟩
    have h01 : (0 : S) = 1 := by
      rw [← map_zero S.hom.hom, ← map_one S.hom.hom, Subsingleton.elim (0 : R) 1]
    rw [← mul_one p, ← mul_one q, ← h01, mul_zero, mul_zero]
  exact Subsingleton.elim _ _

/-- An invariant differential vanishes on the zero tangent vector `Spec S[ε] → Spec R → E`.
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
theorem hodge_apply_zero (E : EllipticCurve R) (ℓ : E.hodge) (S : Under R) (x : E.lie S)
    (hx : x.1 = Spec.map (S.hom ≫ dualNumbersInl S.right) ≫ E.obj.hom.left) : ℓ.1 S x = 0 := by
  have h0 : dualNumbersInl S.right ≫ dualNumbersScaleHom (0 : S) = dualNumbersInl S.right :=
    CommRingCat.hom_ext (RingHom.ext fun a => TrivSqZeroExt.map_inl _ a)
  have h : x.1 = Spec.map (dualNumbersScaleHom (0 : S)) ≫ x.1 := by
    rw [hx, ← Category.assoc, ← Spec.map_comp, Category.assoc, h0]
  rw [ℓ.2.1 S 0 x x h, zero_mul]

/-- Over a nonzero ring the constant family `1` is not an invariant differential.
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
theorem const_one_not_mem_hodge [Nontrivial R] (E : EllipticCurve R) :
    (fun _ _ => 1) ∉ E.hodge := by
  intro h
  let S : Under R := Under.mk (𝟙 R)
  have hx : Spec.map (S.hom ≫ dualNumbersInl S.right) ≫ E.obj.hom.left ∈ E.lie S := by
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, Over.w E.obj.hom]
      exact Category.comp_id _
    · have h1 : dualNumbersInl S.right ≫ dualNumbersFstHom S.right = 𝟙 _ :=
        CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
      rw [← Category.assoc, ← Spec.map_comp, Category.assoc, h1, Category.comp_id]
  exact (one_ne_zero : (1 : R) ≠ 0) (hodge_apply_zero E ⟨_, h⟩ S ⟨_, hx⟩ rfl)

/-- The `R`-module structure of `ω_E` is the geometric one: `(r • ℓ)_S(x) = ℓ_S(r · x)`, where
`r · x` is `x` precomposed with `ε ↦ rε`. (An unfolding of the homogeneity clause.)
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
theorem hodge_smul_apply (E : EllipticCurve R) (ℓ : E.hodge) (r : R) (S : Under R)
    (x y : E.lie S) (h : y.1 = Spec.map (dualNumbersScaleHom (algebraMap R S r)) ≫ x.1) :
    (r • ℓ).1 S x = ℓ.1 S y := by
  rw [Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, ℓ.2.1 S _ x y h]

/-- The base-change maps of `ω` are functorial: along an isomorphism `f` of `Mc`, the map
`hodgeMap f : ω_E → ω_{E'}` is bijective, with inverse `hodgeMap f⁻¹`.
See more: Lurie, A survey of elliptic cohomology, p. 29, prose (§4.1).
See more: Behrens, Topological automorphic forms, §1.3, unnumbered (p. 8).
Catalogue: ht-con-hodge-line-bundle-on-the-moduli-stack-of-elliptic-curves. -/
theorem hodgeMap_bijective_of_isIso {X Y : Total.{u}} (f : Y ⟶ X) [IsIso f] :
    Function.Bijective (hodgeMap f) := by
  have hid : ∀ (Z : Total.{u}) (ℓ : Z.E.hodge), hodgeMap (𝟙 Z) ℓ = ℓ := fun Z ℓ =>
    Subtype.ext (funext fun S => funext fun x => by
      change ℓ.1 S ⟨x.1 ≫ 𝟙 _, _⟩ = ℓ.1 S x
      congr 1)
  have hcomp : ∀ {Z Y' X' : Total.{u}} (g : Z ⟶ Y') (f' : Y' ⟶ X') (ℓ : X'.E.hodge),
      hodgeMap (g ≫ f') ℓ = hodgeMap g (hodgeMap f' ℓ) := fun g f' ℓ =>
    Subtype.ext (funext fun S => funext fun x =>
      congrArg (ℓ.1 _) (Subtype.ext (Category.assoc _ _ _).symm))
  refine Function.bijective_iff_has_inverse.mpr ⟨hodgeMap (inv f), fun ℓ => ?_, fun ℓ => ?_⟩
  · rw [← hcomp, IsIso.inv_hom_id, hid]
  · rw [← hcomp, IsIso.hom_inv_id, hid]

end AlgebraicGeometry.EllipticCurve
