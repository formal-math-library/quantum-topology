/-
The cotangent line classes as Chern classes.
-/
import Canon.Lemmas.FurtherTheory.DeligneMumford.Uniqueness
import Canon.Lemmas.GromovWitten.ChernClass.DualLine
import Canon.Lemmas.GromovWitten.Tangent.Euler

/-!
# The cotangent line classes as Chern classes

Let `φ` be the map of the Deligne–Mumford spaces that forgets the last marked point, and `σ_i` its
section at the `i`-th point.  The relative cotangent bundle of `φ` pulls back along `σ_i` to the
bundle of the cotangent lines of the curves at the `i`-th marked point.  The class `ψ_i` of the
intersection data is the first Chern class of this bundle.

## Main definitions

* `StableNodalCurve.CotangentLine g i`: the total space of the cotangent lines at a marked point.

## Main results

* `StableNodalCurve.CotangentLine.isChernClasses_proj_iff`: their Chern classes.
* `ModuliIntersectionData.exists_psiClass_eq_chern_cotangentLine`: the classes `ψ_i` of the data of
  the Deligne–Mumford spaces.
-/

open GromovWitten

noncomputable section

namespace StableNodalCurve

variable {g n : ℕ}

/-- The total space of the **cotangent lines at the `i`-th marked point**: the stable curves with a
covector at this point, up to isomorphism. -/
abbrev CotangentLine (g : ℕ) {n : ℕ} (i : Fin n) : Type 1 :=
  (tangentBundle (g := g) i).dual.Total

namespace CotangentLine

/-- The projection of the cotangent lines to the Deligne–Mumford space. -/
def proj (i : Fin n) : C(CotangentLine g i, Moduli g n) :=
  ⟨_, (tangentBundle i).dual.continuous_proj⟩

/-- **The first Chern class of the cotangent lines** at the `i`-th marked point is `ψ_i`. -/
theorem isChernClasses_proj_iff (h : 2 < 2 * g + n) (i : Fin n)
    {c : ℕ → ComplexCohomology (Moduli g n)} : IsChernClasses (proj i) 1 c ↔
      c 0 = 1 ∧ c 1 = FurtherTheory.DeligneMumford.psi i ∧ ∀ j, 1 < j → c j = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  refine ((tangentBundle i).isChernClasses_dual_iff h).trans ?_
  simp [eulerPolynomial_tangentBundle]

end CotangentLine

end StableNodalCurve

namespace ModuliIntersectionData

open StableNodalCurve

/-- **The class `ψ_i` is the first Chern class of the cotangent lines** `σ_i^*T^*_φ` at the `i`-th
marked point of the stable curves, for the data of the Deligne–Mumford spaces.  The spaces are
identified with those of stable curves by one of the possible ways: complex conjugation of the
curves gives another, in which the sign of the class changes. -/
theorem exists_psiClass_eq_chern_cotangentLine (M : ModuliIntersectionData.{1})
    (hM : M.IsDeligneMumford) : ∃ e, M.GluesStableCurves e ∧
      ∀ {g n : ℕ} (i : Fin n), 2 < 2 * g + n → ∃ c, IsChernClasses (CotangentLine.proj i) 1 c ∧
        M.psiClass i = ComplexCohomology.pullback (e g n : C(M.space g n, Moduli g n)) (c 1) := by
  obtain ⟨e, h₁, h₂, h₃, -⟩ := hM
  obtain ⟨e, he, -, -, -, -, hψ⟩ :=
    FurtherTheory.DeligneMumford.exists_equiv_data M ⟨e, h₁, h₂, h₃⟩
  refine ⟨e, he, fun {g n} i hg => ⟨fun j => if j = 0 then 1 else if j = 1 then
    FurtherTheory.DeligneMumford.psi i else 0, (CotangentLine.isChernClasses_proj_iff hg i).2
      ⟨rfl, rfl, fun j hj => ?_⟩, (hψ i).trans ?_⟩⟩
  · rw [if_neg (by omega), if_neg (by omega)]
  · rw [FurtherTheory.DeligneMumford.psiClass_data]
    rfl

end ModuliIntersectionData
