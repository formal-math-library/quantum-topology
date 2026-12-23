import Canon.Lemmas.ClassicalLanglands.GroupDifferentials.SquareZero
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_

/-!
# Invariant derivations of a commutative group scheme commute

A tangent vector at the identity of a group scheme `G` over `k` gives on every affine chart the
derivation of the point `x ↦ x v`. When `G` is commutative two such derivations commute: both
composites are read off the point `x v w` over `k[ε₁, ε₂]`.

## Main results

* `AlgebraicGeometry.invariantDerivation`: the derivation of a tangent vector.
* `AlgebraicGeometry.invariantDerivation_comm`: invariant derivations commute.
-/

noncomputable section

open CategoryTheory Opposite CartesianMonoidalCategory MonObj TrivSqZeroExt

open scoped DualNumber

universe u

namespace AlgebraicGeometry

variable {k B C : Type u} [CommRing k] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

/-- The map of spectra over `k` of a map of algebras. -/
abbrev specMap (φ : B →ₐ[k] C) : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C)) ⟶
    (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B)) :=
  (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom φ).op

/-- Maps of spectra compose contravariantly. -/
theorem specMap_comp {D : Type u} [CommRing D] [Algebra k D] (φ : B →ₐ[k] C) (ψ : C →ₐ[k] D) :
    specMap (ψ.comp φ) = specMap ψ ≫ specMap φ := by
  simp only [specMap, CommAlgCat.ofHom_comp, op_comp, Functor.map_comp]

/-- The map of dual numbers of a map of algebras. -/
def dualNumberMap (φ : B →ₐ[k] C) : B[ε] →ₐ[k] C[ε] where
  toFun x := inl (φ x.fst) + inr (φ x.snd)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' x y := TrivSqZeroExt.ext (by simp) (by simp [mul_comm])
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' x y := TrivSqZeroExt.ext (by simp) (by simp)
  commutes' r := TrivSqZeroExt.ext (by simp [algebraMap_eq_inl']) (by simp [algebraMap_eq_inl'])

/-- Maps of dual numbers compose. -/
theorem dualNumberMap_comp {D : Type u} [CommRing D] [Algebra k D] (φ : B →ₐ[k] C)
    (ψ : C →ₐ[k] D) : (dualNumberMap ψ).comp (dualNumberMap φ) = dualNumberMap (ψ.comp φ) :=
  AlgHom.ext fun x => TrivSqZeroExt.ext (by simp [dualNumberMap]) (by simp [dualNumberMap])

/-- A derivation acting on the coefficients of dual numbers. -/
def dualNumberDerivation (d : Derivation k B B) : Derivation k B[ε] B[ε] where
  toFun x := inl (d x.fst) + inr (d x.snd)
  map_add' x y := TrivSqZeroExt.ext (by simp) (by simp)
  map_smul' r x := TrivSqZeroExt.ext (by simp) (by simp)
  map_one_eq_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  leibniz' x y := TrivSqZeroExt.ext (by simp) (by simp; ring)

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

variable (k) in
/-- A tangent vector at the identity of a group scheme: a `k[ε]`-point reducing to the
identity. -/
abbrev TangentVector (G : Over (Spec (CommRingCat.of k))) [GrpObj G] : Type u :=
  SqZeroLift k k (1 : (algSpec (.of k)).obj (op (CommAlgCat.of k k)) ⟶ G)

/-- The point of a dual number algebra given by a tangent vector. -/
abbrev tangentPoint (v : TangentVector k G) (φ : k[ε] →ₐ[k] C) :
    (algSpec (.of k)).obj (op (CommAlgCat.of k C)) ⟶ G :=
  (algSpec (.of k)).map (CommAlgCat.ofHom φ).op ≫ v.1

variable (j : (algSpec (.of k)).obj (op (CommAlgCat.of k B)) ⟶ G)

/-- The translate of a chart by a tangent vector. -/
def invariantLift (v : TangentVector k G) : SqZeroLift B B (chartPoint B B j) :=
  ⟨(sqZeroProj k B B ≫ chartPoint B B j) * tangentPoint v (dualNumberMap (Algebra.ofId k B)), by
    rw [MonObj.comp_mul, sqZeroIncl_proj_assoc, tangentPoint, ← Category.assoc,
      ← Functor.map_comp, ← op_comp, ← CommAlgCat.ofHom_comp,
      show (fstHom k B B).comp (dualNumberMap (Algebra.ofId k B)) =
        (Algebra.ofId k B).comp (fstHom k k k) from AlgHom.ext fun x => by simp [dualNumberMap],
      CommAlgCat.ofHom_comp, op_comp, Functor.map_comp, Category.assoc, v.2, MonObj.comp_one,
      _root_.mul_one]⟩

variable [IsOpenImmersion j.left]

/-- The invariant derivation of a tangent vector on a chart. -/
def invariantDerivation (v : TangentVector k G) : Derivation k B B :=
  (sqZeroLiftEquiv (A := B) j).symm (invariantLift j v)

/-- The lift of an invariant derivation is translation. -/
theorem invariantDerivation_spec (v : TangentVector k G) :
    (algSpec (.of k)).map
        (CommAlgCat.ofHom (derivationLift (A := B) (invariantDerivation j v))).op ≫ j =
      (algSpec (.of k)).map (CommAlgCat.ofHom (inlAlgHom k B B)).op ≫ j *
        tangentPoint v (dualNumberMap (Algebra.ofId k B)) := by
  rw [← sqZeroLiftEquiv_apply (A := B), invariantDerivation, Equiv.apply_symm_apply]
  change (_ ≫ chartPoint B B j) * _ = _
  rw [chartPoint, show IsScalarTower.toAlgHom k B B = AlgHom.id k B from AlgHom.ext fun _ => rfl]
  rw [show (algSpec (.of k)).map (CommAlgCat.ofHom (AlgHom.id k B)).op = 𝟙 _ from
    (algSpec (.of k)).map_id _, Category.id_comp]

/-- Invariant derivations of a commutative group scheme commute. -/
theorem invariantDerivation_comm [IsCommMonObj G] (v w : TangentVector k G) (b : B) :
    invariantDerivation j v (invariantDerivation j w b) =
      invariantDerivation j w (invariantDerivation j v b) := by
  set dv := invariantDerivation j v
  set dw := invariantDerivation j w
  let g₁ : B[ε] →ₐ[k] B[ε][ε] := dualNumberMap (derivationLift (A := B) dv)
  let g₂ : B[ε] →ₐ[k] B[ε][ε] := derivationLift (A := B[ε]) (dualNumberDerivation dw)
  have h₁v : g₁.comp (inlAlgHom k B B) =
      (inlAlgHom k B[ε] B[ε]).comp (derivationLift (A := B) dv) :=
    AlgHom.ext fun x => TrivSqZeroExt.ext (by simp [g₁, dualNumberMap])
      (by simp [g₁, dualNumberMap])
  have h₁w : g₁.comp (dualNumberMap (Algebra.ofId k B)) =
      dualNumberMap (Algebra.ofId k B[ε]) := by
    rw [dualNumberMap_comp]
    congr 1
    exact Subsingleton.elim _ _
  have h₂w : g₂.comp (inlAlgHom k B B) =
      (dualNumberMap (inlAlgHom k B B)).comp (derivationLift (A := B) dw) :=
    AlgHom.ext fun x => TrivSqZeroExt.ext
      (by simp [g₂, dualNumberMap, derivationLift])
      (by simp [g₂, dualNumberMap, derivationLift, dualNumberDerivation])
  have h₂v : g₂.comp (dualNumberMap (Algebra.ofId k B)) =
      (inlAlgHom k B[ε] B[ε]).comp (dualNumberMap (Algebra.ofId k B)) :=
    AlgHom.ext fun x => TrivSqZeroExt.ext (by simp [g₂, derivationLift])
      (by simp [g₂, derivationLift, dualNumberDerivation, dualNumberMap])
  have h₃ : (dualNumberMap (inlAlgHom k B B)).comp (dualNumberMap (Algebra.ofId k B)) =
      dualNumberMap (Algebra.ofId k B[ε]) := by
    rw [dualNumberMap_comp]
    congr 1
  have h₄ : (dualNumberMap (inlAlgHom k B B)).comp (inlAlgHom k B B) =
      (inlAlgHom k B[ε] B[ε]).comp (inlAlgHom k B B) :=
    AlgHom.ext fun x => TrivSqZeroExt.ext (by simp [dualNumberMap]) (by simp [dualNumberMap])
  have sv : specMap (derivationLift (A := B) dv) ≫ j = specMap (inlAlgHom k B B) ≫ j *
      specMap (dualNumberMap (Algebra.ofId k B)) ≫ v.1 := invariantDerivation_spec j v
  have sw : specMap (derivationLift (A := B) dw) ≫ j = specMap (inlAlgHom k B B) ≫ j *
      specMap (dualNumberMap (Algebra.ofId k B)) ≫ w.1 := invariantDerivation_spec j w
  have key : specMap (C := B[ε][ε]) (g₁.comp (derivationLift (A := B) dw)) ≫ j =
      specMap (C := B[ε][ε]) (g₂.comp (derivationLift (A := B) dv)) ≫ j := by
    rw [specMap_comp, specMap_comp, Category.assoc, Category.assoc, sv, sw, MonObj.comp_mul, MonObj.comp_mul,
      ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← specMap_comp, ← specMap_comp, ← specMap_comp,
      ← specMap_comp, h₁v, h₁w, h₂v, h₂w]
    simp only [specMap_comp, Category.assoc]
    rw [sv, sw]
    simp only [MonObj.comp_mul, ← Category.assoc, ← specMap_comp, h₃, h₄]
    exact mul_right_comm _ _ _
  have key' := congrArg (fun φ : B →ₐ[k] B[ε][ε] => ((φ b).snd).snd)
    (show g₁.comp (derivationLift (A := B) dw) = g₂.comp (derivationLift (A := B) dv) from
      congrArg (fun f => f.unop.hom) (algSpec.fullyFaithful.map_injective
        (Over.OverMorphism.ext ((cancel_mono j.left).1 (congrArg CommaMorphism.left key)))))
  simpa [g₁, g₂, dualNumberMap, derivationLift, dualNumberDerivation] using key'

end AlgebraicGeometry

end
