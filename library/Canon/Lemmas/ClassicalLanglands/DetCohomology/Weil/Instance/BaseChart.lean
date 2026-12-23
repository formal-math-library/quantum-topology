import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Hom
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.Bundle
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The charts of a curve and their products with an affine open

The functions on two charts of a curve with inverse coordinates form two charts of the functions
on their overlap over the base field, and the charts of the boxes over an affine open of `S` are a
change of base of these.

## Main definitions

* `AlgebraicGeometry.DetCohomology.curveCharts`.
* `AlgebraicGeometry.DetCohomology.curveChartsHom`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Polynomial
open ClassicalLanglands.CurveBridge ClassicalLanglands.Picard

namespace DetCohomology.Weil

/-- A domain finite over the polynomials over a field in a transcendental element is free over
them. -/
theorem exists_basis_of_finite_aeval {k A : Type u} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] {t : A} (hfin : (aeval t : k[X] →ₐ[k] A).toRingHom.Finite)
    (ht : Transcendental k t) :
    letI := (aeval t : k[X] →ₐ[k] A).toRingHom.toAlgebra
    ∃ n, Nonempty (Module.Basis (Fin n) k[X] A) := by
  let := (aeval (R := k) t).toRingHom.toAlgebra
  have : Module.Finite k[X] A := hfin
  have : Module.IsTorsionFree k[X] A :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (transcendental_iff_injective.1 ht)
  exact ⟨_, ⟨Module.finBasis k[X] A⟩⟩

end DetCohomology.Weil

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {V : S.left.Opens} {U U' : X.Opens}

variable (f) in
/-- Restriction of functions of the curve, as algebras over the field. -/
def resCurve (h : U' ≤ U) :
    letI := (constants f U).toAlgebra
    letI := (constants f U').toAlgebra
    Γ(X, U) →ₐ[k] Γ(X, U') :=
  letI := (constants f U).toAlgebra
  letI := (constants f U').toAlgebra
  { (X.presheaf.map (homOfLE h).op).hom with commutes' := map_constants f h }

/-- The functions on a box as an algebra over the field. -/
@[reducible]
def boxFieldAlgebra (U : X.Opens) (V : S.left.Opens) :
    Algebra k Γ(Total f S, box f S U V) :=
  ((algebraMap Γ(S.left, V) Γ(Total f S, box f S U V)).comp (constants S.hom V)).toAlgebra

/-- The functions on the first factor of a box, as algebras over the field. -/
def boxPullback (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    letI := (constants f U).toAlgebra
    letI := boxFieldAlgebra (f := f) U V
    Γ(X, U) →ₐ[k] Γ(Total f S, box f S U V) :=
  letI := (constants f U).toAlgebra
  letI := boxFieldAlgebra (f := f) U V
  { ((pullback.fst f S.hom).appLE U (box f S U V) (box_le_preimage_fst U V)).hom with
    commutes' := fun c => ConcreteCategory.congr_hom (isPushout_box_constants hU hV).w c }

/-- The functions on the first factor generate those of the box over the base. -/
theorem span_range_appLE_fst (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    Submodule.span Γ(S.left, V) (Set.range ((pullback.fst f S.hom).appLE U (box f S U V)
      (box_le_preimage_fst U V))) = ⊤ := by
  let _ : Module k Γ(X, U) := Module.compHom _ (constants f U)
  exact (isBaseChangeMap_appLE_fst (f := f) (S := S) hU hV).span_range

variable [IsIntegral X] (C : TwoChartCover f)

/-- The coordinate on the overlap, as an invertible function. -/
def curveCoord : Γ(X, C.U₀ ⊓ C.U₁)ˣ :=
  ⟨_, _, C.mul_eq_one, (mul_comm _ _).trans C.mul_eq_one⟩

/-- The functions on the overlap are a domain. -/
theorem isDomain_overlap : IsDomain Γ(X, C.U₀ ⊓ C.U₁) :=
  have := C.nonempty_inf
  inferInstance

/-- An affine open of the curve finite over the line gives a chart of the locus where the
coordinate is invertible. -/
theorem exists_curveChart [Nonempty U] [Nonempty U'] (hU : IsAffineOpen U) {t : Γ(X, U)}
    (hfin : letI := (constants f U).toAlgebra
      (aeval t : k[X] →ₐ[k] Γ(X, U)).toRingHom.Finite)
    (ht : letI := (constants f U).toAlgebra
      Transcendental k t)
    (h : U' ≤ U) (hU' : X.basicOpen t = U') {u : Γ(X, U')ˣ}
    (hu : X.presheaf.map (homOfLE h).op t = u) :
    letI := (constants f U').toAlgebra
    ∃ Z : Weil.Chart k u, Z.ring = letI := (constants f U).toAlgebra; (resCurve f h).range := by
  let := (constants f U).toAlgebra
  let := (constants f U').toAlgebra
  obtain ⟨n, ⟨b⟩⟩ := Weil.exists_basis_of_finite_aeval hfin ht
  refine Weil.exists_chart_of_basis (resCurve f h) hu b (map_injective_of_isIntegral X (homOfLE h))
    fun p => ?_
  let := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  have := hU.isLocalization_of_eq_basicOpen t (homOfLE h) hU'.symm
  obtain ⟨m, x, hx⟩ := IsLocalization.Away.surj t p
  refine ⟨m, x, hx.symm.trans ?_⟩
  rw [RingHom.algebraMap_toAlgebra, ← hu]
  exact mul_comm _ _

/-- The functions on two charts of a curve form two charts of those on the overlap. -/
theorem exists_curveCharts :
    letI := (constants f (C.U₀ ⊓ C.U₁)).toAlgebra
    ∃ Q : Weil.Charts k Γ(X, C.U₀ ⊓ C.U₁), Q.t = curveCoord C ∧
      Q.zero.ring = (letI := (constants f C.U₀).toAlgebra
        (resCurve f (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀)).range) ∧
      Q.infty.ring = (letI := (constants f C.U₁).toAlgebra
        (resCurve f (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁)).range) := by
  let := (constants f (C.U₀ ⊓ C.U₁)).toAlgebra
  have := C.nonempty_inf
  have : Nonempty C.U₀ := C.nonempty_inf.map fun x => ⟨x.1, x.2.1⟩
  have : Nonempty C.U₁ := C.nonempty_inf.map fun x => ⟨x.1, x.2.2⟩
  obtain ⟨Z, hZ⟩ := exists_curveChart (f := f) C.isAffineOpen₀ C.finite₀ C.transcendental₀
    (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀) C.basicOpen_t (u := curveCoord C) rfl
  obtain ⟨I, hI⟩ := exists_curveChart (f := f) C.isAffineOpen₁ C.finite₁ C.transcendental₁
    (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁) C.basicOpen_s (u := (curveCoord C)⁻¹) rfl
  exact ⟨⟨curveCoord C, Z, I⟩, rfl, hZ, hI⟩

/-- The two charts of the overlap of a curve over its field. -/
def curveCharts :
    letI := (constants f (C.U₀ ⊓ C.U₁)).toAlgebra
    Weil.Charts k Γ(X, C.U₀ ⊓ C.U₁) :=
  letI := (constants f (C.U₀ ⊓ C.U₁)).toAlgebra
  { t := curveCoord C
    zero := (exists_curveCharts C).choose.zero.copy (exists_curveCharts C).choose_spec.1
      (exists_curveCharts C).choose_spec.2.1
    infty := (exists_curveCharts C).choose.infty.copy
      (congrArg (·⁻¹) (exists_curveCharts C).choose_spec.1)
      (exists_curveCharts C).choose_spec.2.2 }

omit [IsIntegral X] in
/-- Pullback to a box carries the functions on a chart to a spanning set of those on its box. -/
theorem spans_range_resFunBox (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : U' ≤ U) :
    Weil.Spans Γ(S.left, V)
      ((pullback.fst f S.hom).appLE U' (box f S U' V) (box_le_preimage_fst U' V))
      (Set.range (X.presheaf.map (homOfLE h).op))
      (Set.range (resFunBox (f := f) (S := S) (V := V) h)) where
  mapsTo := by
    rintro _ ⟨a, rfl⟩
    exact ⟨_, resFunBox_appLE_fst h a⟩
  mem_span := by
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ Submodule.span Γ(S.left, V) (Set.range ((pullback.fst f S.hom).appLE U
        (box f S U V) (box_le_preimage_fst U V))) := by
      rw [span_range_appLE_fst hU hV]; trivial
    have := Submodule.mem_map_of_mem (f := (resFunBox (f := f) (S := S) (V := V) h).toLinearMap) hy
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, (resFunBox_appLE_fst h a).symm⟩

/-- The charts of the boxes over an affine open are a change of base of those of the curve. -/
def curveChartsHom (hV : IsAffineOpen V) :
    letI := (constants S.hom V).toAlgebra
    letI := (constants f (C.U₀ ⊓ C.U₁)).toAlgebra
    letI := boxFieldAlgebra (f := f) (C.U₀ ⊓ C.U₁) V
    haveI : IsScalarTower k Γ(S.left, V) Γ(Total f S, box f S (C.U₀ ⊓ C.U₁) V) :=
      .of_algebraMap_eq' rfl
    (curveCharts C).Hom Γ(S.left, V) (boxCharts C hV) :=
  letI := (constants S.hom V).toAlgebra
  letI := (constants f (C.U₀ ⊓ C.U₁)).toAlgebra
  letI := boxFieldAlgebra (f := f) (C.U₀ ⊓ C.U₁) V
  haveI : IsScalarTower k Γ(S.left, V) Γ(Total f S, box f S (C.U₀ ⊓ C.U₁) V) :=
    .of_algebraMap_eq' rfl
  haveI hU : IsAffineOpen (C.U₀ ⊓ C.U₁) := C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t
  { φ := boxPullback hU hV
    isBaseChange := by
      have hb : (constants S.hom V).IsBaseChangeMap
          (boxPullback (f := f) hU hV).toLinearMap.toAddMonoidHom := by
        convert isBaseChangeMap_appLE_fst (f := f) (S := S) hU hV using 1
        · exact Module.ext' _ _ fun c a => Algebra.smul_def c a
        · exact Module.ext' _ _ fun c a => Algebra.smul_def c a
        · rfl
      exact RingHom.IsBaseChangeMap.isBaseChange rfl _ (fun _ => rfl) hb
    map_t := rfl
    zero := spans_range_resFunBox C.isAffineOpen₀ hV inf_le_left
    infty := spans_range_resFunBox C.isAffineOpen₁ hV inf_le_right }

end AlgebraicGeometry.DetCohomology
