/-
The formal group of a Weierstrass curve on points.
-/
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.PointLogarithm
import Canon.Lemmas.FurtherNotions.EllipticCurve.FormalGroup
import Canon.Lemmas.FurtherNotions.EllipticCurve.Weierstrass

/-!
# Points of the formal group of a Weierstrass curve

The formal group of a Weierstrass curve `W` with invertible discriminant over a ring `R` has as
points over an `R`-algebra `B` the nilpotent elements of `B`: the coordinate `x / y` of a point.
If `R` contains the rational numbers, the group law becomes addition in another coordinate, the
logarithm.

## Main definitions and results

* `ComplementaryLemmas.WeierstrassPoints.ellipticCurve`: the curve.
* `ComplementaryLemmas.WeierstrassPoints.coord`: the coordinate `x / y`.
* `ComplementaryLemmas.WeierstrassPoints.bijective_coord`: points are nilpotent elements.
* `ComplementaryLemmas.WeierstrassPoints.exists_logarithm`: the logarithm.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open WeierstrassCurve (Projective)
open FurtherNotions.WeierstrassScheme
open scoped WeierstrassCurve.Projective MonObj

universe u

noncomputable section

namespace ComplementaryLemmas.WeierstrassPoints

variable {R : Type u} [CommRing R] (W : Projective R) [W.IsElliptic] {B C : Type u} [CommRing B]
  [CommRing C] [Algebra R B] [Algebra R C]

/-- A Weierstrass curve with invertible discriminant as an elliptic curve. -/
def ellipticCurve : EllipticCurve (.of R) :=
  ⟨_, isEllipticCurve W⟩

/-- The group law of a Weierstrass curve. -/
abbrev curveGroup : GrpObj (curve W) :=
  (ellipticCurve W).grpObj

attribute [local instance] curveGroup

/-- The neutral element of the group of points. -/
theorem hasCoord_one : HasCoord W (1 : specOver R B ⟶ curve W).left ![0, 1, 0] := by
  have h : η[curve W] = zeroSection W :=
    Classical.choose_spec (ellipticCurve W).property.2.2.2
  rw [Hom.one_def, h]
  refine ((hasCoord_zeroSection W).map (Algebra.ofId R B)).congr_coord (funext fun k => ?_)
  match k with
  | 0 => exact map_zero _
  | 1 => exact map_one _
  | 2 => exact map_zero _

/-- A point is neutral if it has the coordinates of the zero section. -/
theorem eq_one_iff {q : specOver R B ⟶ curve W} : q = 1 ↔ HasCoord W q.left ![0, 1, 0] :=
  ⟨fun h => h ▸ hasCoord_one W, fun h => Over.OverMorphism.ext (h.unique (hasCoord_one W))⟩

/-- The points of the formal group are those with nilpotent coordinates. -/
theorem mem_formalPoints_iff {p : specOver R B ⟶ curve W} :
    p ∈ (ellipticCurve W).formalPoints (specOver R B) ↔
      ∃ t z, IsNilpotent t ∧ IsNilpotent z ∧ HasCoord W p.left ![t, 1, z] := by
  rw [exists_hasCoord_isNilpotent_iff W (Over.w p)]
  refine ⟨fun hp K _ _ θ => ?_, fun hp K _ s k => ?_⟩
  · exact (eq_one_iff W).1 (hp K _ (specOverMap θ))
  · obtain ⟨f, rfl⟩ := Spec.map_surjective s
    obtain ⟨g, hg⟩ := Spec.map_surjective k.left
    let _ : Algebra R K := f.hom.toAlgebra
    have hfg : CommRingCat.ofHom (algebraMap R B) ≫ g = f := Spec.map_injective
      ((Spec.map_comp _ _).trans ((congrArg (· ≫ _) hg).trans (Over.w k)))
    let θ : B →ₐ[R] K := ⟨g.hom, fun r => congrArg (fun f => f.hom r) hfg⟩
    have hk : k = specOverMap θ := Over.OverMorphism.ext hg.symm
    rw [hk]
    exact (eq_one_iff W).2 (hp K θ)

variable {W}

omit [W.IsElliptic] in
/-- Two pairs of coordinates of one point have the same first coordinate. -/
theorem eq_of_hasCoord {p : Spec (.of B) ⟶ scheme W} {t t' z z' : B} (h : HasCoord W p ![t, 1, z])
    (h' : HasCoord W p ![t', 1, z']) : t = t' := by
  obtain ⟨b, -, hb⟩ := h.exists_smul h'
  have h₁ : 1 = b := (congrFun hb 1).trans (mul_one b)
  have h₂ : t' = b * t := congrFun hb 0
  rw [h₂, ← h₁, one_mul]

/-- The coordinate `x / y` of a point of the formal group. -/
def coord (p : (ellipticCurve W).formalPoints (specOver R B)) : {t : B // IsNilpotent t} :=
  ⟨((mem_formalPoints_iff W).1 p.2).choose,
    ((mem_formalPoints_iff W).1 p.2).choose_spec.choose_spec.1⟩

/-- The point has the coordinate. -/
theorem exists_hasCoord_coord (p : (ellipticCurve W).formalPoints (specOver R B)) :
    ∃ z, IsNilpotent z ∧ HasCoord W p.1.left ![(coord p).1, 1, z] :=
  ((mem_formalPoints_iff W).1 p.2).choose_spec.imp fun _ h => h.2

/-- The points of the formal group are the nilpotent elements. -/
theorem bijective_coord : Function.Bijective
    (coord : (ellipticCurve W).formalPoints (specOver R B) → {t : B // IsNilpotent t}) := by
  refine ⟨fun p q h => ?_, fun t => ?_⟩
  · obtain ⟨z, hz, hp⟩ := exists_hasCoord_coord p
    obtain ⟨z', hz', hq⟩ := exists_hasCoord_coord q
    rw [h] at hp
    have e : z = z' := (existsUnique_equation_of_isNilpotent W (coord q).2).unique
      ⟨hz, hp.equation⟩ ⟨hz', hq.equation⟩
    exact Subtype.ext (Over.OverMorphism.ext (hp.unique (e ▸ hq)))
  · obtain ⟨z, ⟨hz, he⟩, -⟩ := existsUnique_equation_of_isNilpotent W t.2
    obtain ⟨p, hp⟩ := exists_hasCoord he (i := 0) isUnit_one
    let q : (ellipticCurve W).formalPoints (specOver R B) :=
      ⟨Over.homMk p hp.comp_structureMap, (mem_formalPoints_iff W).2 ⟨t, z, t.2, hz, hp⟩⟩
    obtain ⟨z', -, hq⟩ := exists_hasCoord_coord q
    exact ⟨q, Subtype.ext (eq_of_hasCoord hq hp)⟩

/-- The coordinate of the neutral element. -/
theorem coord_one : (coord (1 : (ellipticCurve W).formalPoints (specOver R B))).1 = 0 := by
  obtain ⟨z, -, h⟩ := exists_hasCoord_coord (1 : (ellipticCurve W).formalPoints (specOver R B))
  exact eq_of_hasCoord h (hasCoord_one W)

/-- Homomorphisms of algebras commute with the coordinate. -/
theorem coord_map (φ : B →ₐ[R] C) (p : (ellipticCurve W).formalPoints (specOver R B))
    (q : (ellipticCurve W).formalPoints (specOver R C)) (h : q.1 = specOverMap φ ≫ p.1) :
    (coord q).1 = φ (coord p).1 := by
  obtain ⟨z, -, hp⟩ := exists_hasCoord_coord p
  obtain ⟨z', -, hq⟩ := exists_hasCoord_coord q
  rw [h] at hq
  refine eq_of_hasCoord hq ((hp.map φ).congr_coord (Q := ![φ (coord p).1, 1, φ z])
    (funext fun k => ?_))
  match k with
  | 0 => rfl
  | 1 => exact map_one φ
  | 2 => rfl

/-- The image of a point of the formal group under a homomorphism of algebras. -/
def pull (φ : B →ₐ[R] C) :
    (ellipticCurve W).formalPoints (specOver R B) →*
      (ellipticCurve W).formalPoints (specOver R C) :=
  ((ellipticCurve W).formalGroup.map (specOverMap φ).op).hom

/-- The coordinate of an image. -/
theorem coord_pull (φ : B →ₐ[R] C) (p : (ellipticCurve W).formalPoints (specOver R B)) :
    (coord (pull φ p)).1 = φ (coord p).1 :=
  coord_map φ p (pull φ p) rfl

variable (W) in
/-- Points of the formal group are nilpotent elements. -/
def coordEquiv (B : CommAlgCat.{u} R) :
    (ellipticCurve W).formalPoints (specOver R B) ≃ {t : B // IsNilpotent t} :=
  .ofBijective coord bijective_coord

/-- The point whose coordinate is the image of a coordinate. -/
theorem coordEquiv_symm_map {B C : CommAlgCat.{u} R} (φ : B →ₐ[R] C)
    (t : {t : B // IsNilpotent t}) :
    (coordEquiv W C).symm ⟨φ t.1, t.2.map φ⟩ = pull φ ((coordEquiv W B).symm t) := by
  rw [Equiv.symm_apply_eq]
  refine Subtype.ext ((coord_pull φ _).trans (congrArg φ ?_)).symm
  exact congrArg Subtype.val ((coordEquiv W B).apply_symm_apply t)

/-- The point with coordinate zero. -/
theorem coordEquiv_symm_zero (B : CommAlgCat.{u} R) :
    (coordEquiv W B).symm ⟨0, IsNilpotent.zero⟩ = 1 := by
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext coord_one.symm

variable (W) in
/-- The group law in the coordinate is a formal group law. -/
theorem exists_formalGroup : ∃ F : FormalGroup R, ∀ (B : CommAlgCat.{u} R)
    (p q : (ellipticCurve W).formalPoints (specOver R B)),
      (coord (p * q)).1 = F.evalNilpotent (coord p).1 (coord q).1 := by
  obtain ⟨F, hF⟩ := NilpotentValues.exists_formalGroup (R := R)
    (fun B t s => coordEquiv W B ((coordEquiv W B).symm t * (coordEquiv W B).symm s))
    (fun B C φ x y => by
      rw [coordEquiv_symm_map, coordEquiv_symm_map, ← map_mul]
      exact coord_pull φ _)
    (fun B x => by rw [coordEquiv_symm_zero, one_mul, Equiv.apply_symm_apply])
    (fun B x => by rw [coordEquiv_symm_zero, mul_one, Equiv.apply_symm_apply])
    (fun B x y z => by rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, mul_assoc])
  refine ⟨F, fun B p q => ?_⟩
  have h := hF B (coordEquiv W B p) (coordEquiv W B q)
  rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h

variable (W) in
/-- **The logarithm of an elliptic curve.**  Over an algebra over the rational numbers the formal
group of a Weierstrass curve is additive. -/
theorem exists_logarithm [Algebra ℚ R] :
    ∃ ψ : ∀ B : CommAlgCat.{u} R, (ellipticCurve W).formalPoints (specOver R B) →
        {t : B // IsNilpotent t},
      (∀ B, Function.Bijective (ψ B)) ∧ (∀ B p q, (ψ B (p * q)).1 = (ψ B p).1 + (ψ B q).1) ∧
        ∀ (B C : CommAlgCat.{u} R) (φ : B →ₐ[R] C) p, (ψ C (pull φ p)).1 = φ (ψ B p).1 := by
  obtain ⟨F, hF⟩ := exists_formalGroup W
  obtain ⟨f, hf⟩ := Landweber.exists_isLogarithm F
  refine ⟨fun B p => NilpotentValues.pointMap f hf.1 (coord p), fun B => ?_, fun B p q => ?_,
    fun B C φ p => ?_⟩
  · exact (NilpotentValues.bijective_pointMap f hf.1 (hf.2.1 ▸ isUnit_one)).comp bijective_coord
  · exact NilpotentValues.pointMap_evalNilpotent hf _ _ _ (hF B p q)
  · rw [NilpotentValues.map_pointMap]
    exact congrArg (fun t => (NilpotentValues.pointMap f hf.1 t).1) (Subtype.ext (coord_pull φ p))

end ComplementaryLemmas.WeierstrassPoints
