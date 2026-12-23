import Canon.Bridge.Proofs.Knot.Link
import Canon.Bridge.Proofs.SpinModular.Link.WeightedValue
import Canon.Bridge.Proofs.SpinModular.Pair.Motion
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedExistence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.FramingChange

/-!
# Coloured links of space with two framings

Framed links on isotopic links of space have, in given colours, values that differ by the twists of
the colours to the differences of the framing numbers.

## Main definitions

* `Canon.RibbonValue.colouredValue`

## Main results

* `Canon.RibbonValue.colouredValue_eq_prod_zpow_mul`
* `Canon.RibbonValue.colouredValue_eq_of_isotopicB`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Real
open scoped Manifold ContDiff

namespace Canon.RibbonValue

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [HasScalarEnd_o k (𝟙_ C)]

/-- The value of a framed link of space in given colours. -/
def colouredValue (F : SpatialFramedLink) (c : Fin F.numComponents → C) : k :=
  value k (withLoops (emptyGraph C) F.toFramedLink c (disjoint_emptyGraph _))

variable {k}

/-- Two framings of one link. -/
theorem colouredValue_eq_prod_zpow_mul {M : Link} {φ φ' : Fin M.numComponents → ℝ → E3}
    (hφ : ∀ i, IsFraming (M.curve i) (φ i)) (hφ' : ∀ i, IsFraming (M.curve i) (φ' i))
    (c : Fin M.numComponents → C) [hs : ∀ i, HasScalarEnd_o k (c i)] :
    colouredValue k ⟨M, φ, hφ⟩ c =
      (∏ i, twistScalar k (c i) ^ ((⟨M, φ, hφ⟩ : SpatialFramedLink).framingNumber i -
          (⟨M, φ', hφ'⟩ : SpatialFramedLink).framingNumber i)) *
        colouredValue k ⟨M, φ', hφ'⟩ c := by
  obtain ⟨d, hd⟩ := (⟨M, φ, hφ⟩ : SpatialFramedLink).exists_isNumberedDiagram
  obtain ⟨d', hd'⟩ := (⟨M, φ', hφ'⟩ : SpatialFramedLink).exists_isNumberedDiagram
  let θ : Fin M.numComponents → kˣ := fun i =>
    Units.mk0 (twistScalar k (c i)) (twistScalar_ne_zero _)
  have e := SlicedTangle.eval_eq_smul_of_plainIsotopic (F := c) (θ := θ)
    (fun i => twist_eq_smul (c i)) (d := d) (d' := d')
    (SlicedTangle.plainIsotopic_of_isNumberedDiagram hd hd')
  refine (value_loops_eq_eval _ hd c).trans (Eq.trans ?_
    (congrArg _ (value_loops_eq_eval _ hd' c)).symm)
  refine (congrArg (fun g : 𝟙_ C ⟶ 𝟙_ C => endScalar k g) e).trans ?_
  refine (endScalar_smul _ _).trans ?_
  rw [hd.selfWeight_eq, hd'.selfWeight_eq, ← Finset.prod_div_distrib, Units.coe_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [div_eq_mul_inv, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val,
    Units.val_zpow_eq_zpow_val, zpow_sub₀ (twistScalar_ne_zero _), div_eq_mul_inv]
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Isotopic framed links have one value. -/
theorem colouredValue_eq_of_isIsotopicVia {F G : SpatialFramedLink}
    (e : Fin F.numComponents ≃ Fin G.numComponents) (h : F.IsIsotopicVia G e)
    (c : Fin F.numComponents → C) : colouredValue k F c = colouredValue k G (c ∘ e.symm) := by
  obtain ⟨ψ, g, H, hfr⟩ := h
  exact value_eq_of_isIsotopic (withLoops_isIsotopic_of_motion F G e ψ
    (fun i => ⟨g i, H i, hfr i⟩) ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    c _ _)

/-- **Isotopic links with any framings.** -/
theorem colouredValue_eq_of_isotopicB {n : ℕ} {K K' : Knot.Link (𝓡 3) E3 n} (h : K.IsotopicB K')
    {v v' : Fin n → ℝ → E3} (hv : ∀ i, IsFraming (K.toPeriodOne.curve i) (v i))
    (hv' : ∀ i, IsFraming (K'.toPeriodOne.curve i) (v' i)) (c : Fin n → C)
    [hc : ∀ i, HasScalarEnd_o k (c i)] :
    colouredValue k ⟨K.toPeriodOne, v, hv⟩ c =
      (∏ i, twistScalar k (c i) ^
        ((⟨K.toPeriodOne, v, hv⟩ : SpatialFramedLink).framingNumber i -
          (⟨K'.toPeriodOne, v', hv'⟩ : SpatialFramedLink).framingNumber i)) *
        colouredValue k ⟨K'.toPeriodOne, v', hv'⟩ c := by
  obtain ⟨Φ, hΦ, h0, h1⟩ := h
  obtain ⟨w, hw, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply K'.toPeriodOne
    (⟨K.toPeriodOne, v, hv⟩ : SpatialFramedLink).framingNumber
  have hH : ∀ i, ContDiff ℝ ∞ (uncurry fun u t => Φ u i (2 * π * t)) := fun i => by
    have h := hΦ i
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiff.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  obtain ⟨ψ, hψ⟩ := Link.exists_ambientIsotopy_of_family
    (H := fun i u t => Φ u i (2 * π * t)) hH (a := 0) (b := 1)
    fun u _ => ⟨(Φ u).toPeriodOne, Equiv.refl (Fin n), fun i => rfl⟩
  have hiso : (⟨K.toPeriodOne, v, hv⟩ : SpatialFramedLink).IsIsotopicVia
      ⟨K'.toPeriodOne, w, hw⟩ (Equiv.refl (Fin n)) :=
    SpatialFramedLink.isIsotopicVia_of_framingNumber_eq _ ψ (fun _ => .id)
      (fun i t => by
        have := hψ i t
        rw [h0, h1] at this
        exact this) hn
  have hc : ∀ i : Fin K'.toPeriodOne.numComponents, HasScalarEnd_o k (c i) := hc
  refine (colouredValue_eq_of_isIsotopicVia _ hiso c).trans
    ((colouredValue_eq_prod_zpow_mul (M := K'.toPeriodOne) hw hv' c).trans (congrArg (· * _) ?_))
  exact Finset.prod_congr rfl fun i _ => by rw [hn]

end Canon.RibbonValue

end
