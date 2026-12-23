import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Model
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Point
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Divisor
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.FiniteType

/-!
# The curve over a field is integral

A scheme covered by two charts with the rings of a two-chart curve over a field is integral and
locally Noetherian.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Model.isIntegral`, `isLocallyNoetherian`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open scoped TensorProduct

noncomputable section

namespace AlgebraicGeometry

variable {Y : Scheme.{u}}

/-- An affine open with a domain of functions is irreducible. -/
theorem IsAffineOpen.isIrreducible_of_isDomain {U : Y.Opens} (hU : IsAffineOpen U)
    [IsDomain Γ(Y, U)] : IsIrreducible (U : Set Y) := by
  rw [← hU.range_fromSpec, ← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ (PrimeSpectrum Γ(Y, U))).image _
    hU.fromSpec.continuous.continuousOn

/-- Two affine opens with domains of functions and non-trivial intersection cover an integral
scheme. -/
theorem isIntegral_of_sup_eq_top {U V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    [IsDomain Γ(Y, U)] [IsDomain Γ(Y, V)] [Nonempty (U ⊓ V : Y.Opens)] (h : U ⊔ V = ⊤) :
    IsIntegral Y := by
  have hcov : ∀ x : Y, x ∈ U ∨ x ∈ V := fun x ↦ h.ge (Set.mem_univ x)
  obtain ⟨⟨z, hzU, hzV⟩⟩ := ‹Nonempty (U ⊓ V : Y.Opens)›
  have hirr : ∀ O : Set Y, IsOpen O → O.Nonempty → (U ∩ O : Set Y).Nonempty := by
    rintro O hO ⟨x, hx⟩
    rcases hcov x with hxU | hxV
    · exact ⟨x, hxU, hx⟩
    · obtain ⟨y, -, hy₁, hy₂⟩ := hV.isIrreducible_of_isDomain.2 _ _ (U.2.inter V.2) hO
        ⟨z, hzV, hzU, hzV⟩ ⟨x, hxV, hx⟩
      exact ⟨y, hy₁.1, hy₂⟩
  have : IrreducibleSpace Y :=
    { isPreirreducible_univ := fun O O' hO hO' h₁ h₂ ↦ by
        obtain ⟨y, -, hy⟩ := hU.isIrreducible_of_isDomain.2 O O' hO hO'
          (hirr O hO (by simpa using h₁)) (hirr O' hO' (by simpa using h₂))
        exact ⟨y, trivial, hy⟩
      toNonempty := ⟨z⟩ }
  have key : ∀ {W : Y.Opens}, IsAffineOpen W → IsDomain Γ(Y, W) → ∀ x : W,
      _root_.IsReduced (Y.presheaf.stalk x) := fun {W} hW _ x ↦ by
    let : Algebra Γ(Y, W) (Y.presheaf.stalk x) :=
      TopCat.Presheaf.algebra_section_stalk Y.presheaf x
    have : IsLocalization.AtPrime (Y.presheaf.stalk x) (hW.primeIdealOf x).asIdeal :=
      hW.isLocalization_stalk x
    have : IsDomain (Y.presheaf.stalk x) := IsLocalization.isDomain_of_le_nonZeroDivisors
      (M := (hW.primeIdealOf x).asIdeal.primeCompl) (Y.presheaf.stalk x)
      (Ideal.primeCompl_le_nonZeroDivisors _)
    infer_instance
  have : ∀ x : Y, _root_.IsReduced (Y.presheaf.stalk x) := fun x ↦
    (hcov x).elim (fun hx ↦ key hU inferInstance ⟨x, hx⟩) fun hx ↦ key hV inferInstance ⟨x, hx⟩
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).2
    ⟨inferInstance, isReduced_of_isReduced_stalk Y⟩

end AlgebraicGeometry

namespace ClassicalLanglands.Picard.TwoChartCurve.Model

variable {k : Type u} [Field k] {C : TwoChartCurve k} {K : Type u} [Field K] [Algebra k K]
  {Y : Scheme.{u}} (M : C.Model K Y)

section

variable [IsAlgClosed k]

include M

/-- The functions on the first chart form a domain. -/
theorem isDomain₀ : IsDomain Γ(Y, M.U₀) :=
  have := C.isDomain₀ (K := K)
  M.e₀.symm.toMulEquiv.isDomain _

/-- The functions on the second chart form a domain. -/
theorem isDomain₁ : IsDomain Γ(Y, M.U₁) :=
  have := C.isDomain₁ (K := K)
  M.e₁.symm.toMulEquiv.isDomain _

/-- The functions on the overlap form a domain. -/
theorem isDomain : IsDomain Γ(Y, M.U₀ ⊓ M.U₁) :=
  have := C.isDomain (K := K)
  M.e.symm.toMulEquiv.isDomain _

/-- The overlap is not empty. -/
theorem nonempty_inf : Nonempty (M.U₀ ⊓ M.U₁ : Y.Opens) := by
  have := M.isDomain
  obtain ⟨y⟩ := (inferInstance : Nonempty (PrimeSpectrum Γ(Y, M.U₀ ⊓ M.U₁)))
  exact ⟨⟨_, M.isAffineOpen.range_fromSpec.le (Set.mem_range_self y)⟩⟩

/-- A curve over a field is integral. -/
theorem isIntegral : AlgebraicGeometry.IsIntegral Y :=
  have := M.isDomain₀
  have := M.isDomain₁
  have := M.nonempty_inf
  isIntegral_of_sup_eq_top M.isAffineOpen₀ M.isAffineOpen₁ M.sup_eq_top

end

include M in
/-- A curve over a field is locally Noetherian. -/
theorem isLocallyNoetherian : IsLocallyNoetherian Y := by
  have := C.finiteType₀
  have := C.finiteType₁
  have : IsNoetherianRing (K ⊗[k] C.A₀) := Algebra.FiniteType.isNoetherianRing K _
  have : IsNoetherianRing (K ⊗[k] C.A₁) := Algebra.FiniteType.isNoetherianRing K _
  refine isLocallyNoetherian_of_affine_cover
    (S := fun b : Bool ↦ cond b (⟨M.U₀, M.isAffineOpen₀⟩ : Y.affineOpens)
      ⟨M.U₁, M.isAffineOpen₁⟩) ?_ fun b ↦ ?_
  · rw [iSup_bool_eq]
    exact M.sup_eq_top
  · cases b
    · exact isNoetherianRing_of_ringEquiv _ M.e₁
    · exact isNoetherianRing_of_ringEquiv _ M.e₀

end ClassicalLanglands.Picard.TwoChartCurve.Model
