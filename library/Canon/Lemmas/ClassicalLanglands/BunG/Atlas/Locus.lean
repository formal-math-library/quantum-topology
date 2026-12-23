/-
The open locus of families with a frame of given length.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Agrees
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Vanishing
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# The locus of families with a frame

A family has vanishing first cohomology at `m - 1` and a frame of `a` sections of the twist `m`
near every point at which some extension of its residue field gives such a family.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.IsFrame.card_eq`: frames have equally many members.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_framed_locus`: the locus is open.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H} {T : TwoChartTorsor H C R} {m : ℤ}
  {a : ℕ}

/-- Over a non-zero ring all frames of one twist have equally many members. -/
theorem IsFrame.card_eq [Nontrivial R] {b : ℕ} {v : Fin a → T.P₀.rows c × T.P₁.rows c}
    {w : Fin b → T.P₀.rows c × T.P₁.rows c} (hv : T.IsFrame c m v) (hw : T.IsFrame c m w) :
    a = b := by
  obtain ⟨hvi, hvr⟩ := T.isFrame_iff.1 hv
  obtain ⟨hwi, hwr⟩ := T.isFrame_iff.1 hw
  exact eq_of_fin_equiv R ((LinearEquiv.ofInjective _ hvi).trans
    ((LinearEquiv.ofEq _ _ (hvr.trans hwr.symm)).trans (LinearEquiv.ofInjective _ hwi).symm))

/-- Over an extension of a residue field vanishing and frames spread to a basic open around the
point. -/
theorem exists_framed_locus (hc : FDComod.IsComatrix (k := k) c) {K : Type u} [Field K]
    [Algebra k K] {f : R →ₐ[k] K} {T' : TwoChartTorsor H C K} (h : Hom f T T')
    (hs : Function.Surjective (T'.cech c (m - 1))) {v : Fin a → T'.P₀.rows c × T'.P₁.rows c}
    (hv : T'.IsFrame c m v) :
    ∃ g, f g ≠ 0 ∧ ∀ (R' : Type u) [CommRing R'] [Algebra k R'] (f' : R →ₐ[k] R')
      (T'' : TwoChartTorsor H C R'), Hom f' T T'' → IsUnit (f' g) →
        Function.Surjective (T''.cech c (m - 1)) ∧ ∃ w : Fin a → _, T''.IsFrame c m w := by
  let p : Ideal R := RingHom.ker f
  have : p.IsPrime := RingHom.ker_isPrime _
  have hp : p.primeCompl ≤ (IsUnit.submonoid K).comap f := fun r hr ↦
    show IsUnit (f r) from isUnit_iff_ne_zero.2 fun h0 ↦ hr h0
  let j : p.ResidueField →ₐ[k] K := Ideal.ResidueField.liftₐ p f le_rfl hp
  obtain ⟨T₀, ⟨h₀⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R p.ResidueField)
  obtain ⟨hj, -⟩ := h₀.exists_agrees_factor (χ := j)
    (Ideal.ResidueField.liftₐ_comp_toAlgHom _ _ _ hp) h
  have hs₀ : Function.Surjective (T₀.cech c (m - 1)) := by
    let : Algebra p.ResidueField K := j.toRingHom.toAlgebra
    have : IsScalarTower k p.ResidueField K := IsScalarTower.of_algHom j
    obtain ⟨e, e', -, he⟩ := Hom.exists_cechEquiv (m := m - 1)
      (hj : Hom (IsScalarTower.toAlgHom k p.ResidueField K) T₀ T') hc
    refine T₀.surjective_cechBase_iff.1
      ((Module.FaithfullyFlat.lTensor_surjective_iff_surjective p.ResidueField K _).1 fun y ↦ ?_)
    obtain ⟨x, hx⟩ := T'.surjective_cechBase_iff.2 hs (e' y)
    exact ⟨e.symm x, e'.injective (by
      rw [← LinearMap.baseChange_eq_ltensor, ← he, e.apply_symm_apply, hx])⟩
  obtain ⟨g, hg, a', b, hgood⟩ := T.exists_frames_of_surjective_residue hc p h₀ hs₀
  have hg' : f g ≠ 0 := hg
  obtain ⟨-, ⟨w, hw⟩, -⟩ := hgood K f T' h (isUnit_iff_ne_zero.2 hg')
  obtain rfl := hv.card_eq hw
  exact ⟨g, hg', fun R' _ _ f' T'' h' hu ↦
    ⟨(hgood R' f' T'' h' hu).1, (hgood R' f' T'' h' hu).2.1⟩⟩

end ClassicalLanglands.BunG.TwoChartTorsor
