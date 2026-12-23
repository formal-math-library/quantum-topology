import Canon.Lemmas.ClassicalLanglands.Connection.InvertibleTensor
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.BundleClassMul
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.DegreeClass

/-!
# Degrees of tensor products of line bundles on a family of curves

On a smooth projective curve over an algebraically closed field, base changed to any field, the
degree of a line bundle is additive in tensor products, so the same holds for degrees on the
fibres of a family.

## Main results

* `AlgebraicGeometry.HasFibreDegree.tensorObj`, `hasFibreDegree_unit`, `HasFibreDegree.of_tensorObj_iso_unit`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open ClassicalLanglands.Picard

noncomputable section

namespace AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

include C

/-- Degrees over a field are read from classes on two charts. -/
theorem exists_hasLineDegree_iff {K : Type u} [Field K]
    (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) :
    ∃ ev : (X ⊗ Over.mk b).left.LineBundle → ℤ,
      (∀ L d, Scheme.Modules.HasLineDegree (snd X (Over.mk b)).left L.1 d ↔ ev L = d) ∧
      (∀ L L' : (X ⊗ Over.mk b).left.LineBundle,
        ev ⟨Scheme.Modules.tensorObj L.1 L'.1, L.2.tensorObj L'.2⟩ = ev L + ev L') ∧
      ev (Scheme.LineBundle.trivial _) = 0 := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective b
  obtain ⟨φ, rfl⟩ : ∃ ψ : k →+* K, CommRingCat.ofHom ψ = φ := ⟨φ.hom, rfl⟩
  let := φ.toAlgebra
  refine ⟨fun L ↦ (C.bundleClass (R := K) L).euler -
      (1 : C.toTwoChartCurve.BundleClass K).euler,
    fun L d ↦ (C.hasLineDegree_iff L d).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun L L' ↦ ?_, ?_⟩
  · change (C.bundleClass (R := K) L).euler - _ = _
    rw [h, add_sub_cancel_left]
  · exact (sub_eq_iff_eq_add'.1 h)
  · change (C.bundleClass (R := K) _).euler - _ = _
    rw [C.bundleClass_tensorObj, TwoChartCurve.BundleClass.euler_mul]
    ring
  · change (C.bundleClass (R := K) _).euler - _ = _
    exact sub_eq_zero.2 (congrArg _ (C.bundleClass_unit _))

variable {S : Over (Spec (CommRingCat.of k))} {L L' : (X ⊗ S).left.Modules} {d e : ℤ}

/-- Degrees on the fibres add in tensor products. -/
theorem HasFibreDegree.tensorObj (h : HasFibreDegree L d) (h' : HasFibreDegree L' e)
    (hL : L.IsInvertible) (hL' : L'.IsInvertible) :
    HasFibreDegree (Scheme.Modules.tensorObj L L') (d + e) := fun K _ b s ↦ by
  obtain ⟨ev, hev, hadd, -⟩ := exists_hasLineDegree_iff C b
  obtain ⟨i⟩ := Scheme.Modules.nonempty_pullback_tensorObj_iso (X ◁ s).left hL hL'
  refine Scheme.Modules.HasLineDegree.of_iso
    ((hev ⟨_, (hL.pullback _).tensorObj (hL'.pullback _)⟩ (d + e)).2 ?_) i.symm
  rw [hadd ⟨_, hL.pullback _⟩ ⟨_, hL'.pullback _⟩,
    (hev ⟨_, hL.pullback _⟩ d).1 (h K b s), (hev ⟨_, hL'.pullback _⟩ e).1 (h' K b s)]

/-- The structure sheaf has degree zero on the fibres. -/
theorem hasFibreDegree_unit :
    HasFibreDegree (Scheme.LineBundle.trivial (X ⊗ S).left).1 0 := fun K _ b s ↦ by
  obtain ⟨ev, hev, -, hone⟩ := exists_hasLineDegree_iff C b
  exact Scheme.Modules.HasLineDegree.of_iso ((hev _ 0).2 hone)
    (Scheme.Modules.pullbackUnitIso _).symm

/-- An inverse for the tensor product has the opposite degree on the fibres. -/
theorem HasFibreDegree.of_tensorObj_iso_unit (h : HasFibreDegree L d) (hL : L.IsInvertible)
    (hL' : L'.IsInvertible)
    (a : Scheme.Modules.tensorObj L L' ≅ (Scheme.LineBundle.trivial (X ⊗ S).left).1) :
    HasFibreDegree L' (-d) := fun K _ b s ↦ by
  obtain ⟨ev, hev, hadd, hone⟩ := exists_hasLineDegree_iff C b
  obtain ⟨i⟩ := Scheme.Modules.nonempty_pullback_tensorObj_iso (X ◁ s).left hL hL'
  refine (hev ⟨_, hL'.pullback _⟩ (-d)).2 ?_
  have h0 := (hev ⟨_, (hL.pullback (X ◁ s).left).tensorObj (hL'.pullback _)⟩ 0).1
    (Scheme.Modules.HasLineDegree.of_iso ((hev _ 0).2 hone)
      ((Scheme.Modules.pullbackUnitIso (X ◁ s).left).symm ≪≫
        (Scheme.Modules.pullback (X ◁ s).left).mapIso a.symm ≪≫ i))
  rw [hadd ⟨_, hL.pullback _⟩ ⟨_, hL'.pullback _⟩,
    (hev ⟨_, hL.pullback _⟩ d).1 (h K b s)] at h0
  omega

end AlgebraicGeometry
