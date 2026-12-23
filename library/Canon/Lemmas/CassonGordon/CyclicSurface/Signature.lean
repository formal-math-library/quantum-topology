/-
The weighted signatures of the square of the triangulated Fermat surface.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.DefectForm
import Canon.Lemmas.CassonGordon.CyclicSurface.IntersectionForm
import Canon.Lemmas.CassonGordon.CyclicSurface.ProductAction
import Canon.Lemmas.CassonGordon.Signature.ClassRepresentation
import Canon.Lemmas.CassonGordon.Signature.TranslationForm
import Canon.Lemmas.CassonGordon.Signature.Weighted

/-!
# The weighted signatures of the square of the Fermat surface

The two top classes span a plane fixed by the action with signature zero.  On the products of
classes of degree one the weighted form is invariant under translations, so its signature is
read off the characters: the weight enters at `i + b i'` with the multiplicity
`f i * f i'`, `f` the eigen-signatures of one factor.

## Main definitions

* `Knot.CassonGordon.SquareSurface.characterValue`: the value of a weight at a character.

## Main results

* `Knot.CassonGordon.SquareSurface.exists_signatureOn_weighted`.
* `Knot.CassonGordon.SquareSurface.exists_sign_forall_signatureOn_weighted`: one sign for all `b`.
-/

open Set Function AlgebraicTopology Finset

noncomputable section

namespace Knot.CassonGordon.SquareSurface

open CyclicSurface

variable {N : ℕ} [NeZero N] {b : ZMod N}

/-- The value of a weight at the character `t`. -/
def characterValue (w : MonoidAlgebra ℚ (Multiplicative (ZMod N))) (t : ZMod N) : ℝ :=
  ∑ g, (w.coeff g : ℝ) * (ZMod.stdAddChar (t * g.toAdd)).re

variable [Fact (1 < N)]

/-- The top class of the first factor. -/
def topFst : singularCohomologyB ℚ (SquareSurface N b) ℚ 2 := fstTop (N := N)

/-- The top class of the second factor. -/
def topSnd : singularCohomologyB ℚ (SquareSurface N b) ℚ 2 := sndTop (N := N)

/-- The product of the classes of the factors with given defects. -/
def productClass (u : (ZMod N × ZMod N) × (ZMod N × ZMod N)) :
    singularCohomologyB ℚ (SquareSurface N b) ℚ 2 :=
  crossClass (classOf (Pi.single u.1 1)) (classOf (Pi.single u.2 1))

/-- An element fixes the top classes. -/
theorem cohomologyRep_top (g : Multiplicative (ZMod N)) :
    cohomologyRep (Multiplicative (ZMod N)) (SquareSurface N b) 2 g topFst = topFst ∧
      cohomologyRep (Multiplicative (ZMod N)) (SquareSurface N b) 2 g topSnd = topSnd := by
  let F : C(CyclicSurface N × CyclicSurface N, CyclicSurface N × CyclicSurface N) :=
    ((Homeomorph.smul g⁻¹ : SquareSurface N b ≃ₜ SquareSurface N b) :
      C(SquareSurface N b, SquareSurface N b))
  have h1 : ContinuousMap.fst.comp F = ((rotate (-g.toAdd) : CyclicSurface N ≃ₜ CyclicSurface N) :
      C(CyclicSurface N, CyclicSurface N)).comp ContinuousMap.fst := rfl
  have h2 : ContinuousMap.snd.comp F =
      ((rotate (b * -g.toAdd) : CyclicSurface N ≃ₜ CyclicSurface N) :
        C(CyclicSurface N, CyclicSurface N)).comp ContinuousMap.snd := rfl
  constructor
  · show singularCohomologyB.map ℚ ℚ 2 F (singularCohomologyB.map ℚ ℚ 2 ContinuousMap.fst topClass) =
      singularCohomologyB.map ℚ ℚ 2 ContinuousMap.fst topClass
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h1, singularCohomologyB.map_comp,
      LinearMap.comp_apply, rotate, map_translate_topClass]
  · show singularCohomologyB.map ℚ ℚ 2 F (singularCohomologyB.map ℚ ℚ 2 ContinuousMap.snd topClass) =
      singularCohomologyB.map ℚ ℚ 2 ContinuousMap.snd topClass
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h2, singularCohomologyB.map_comp,
      LinearMap.comp_apply, rotate, map_translate_topClass]

/-- An element translates the products. -/
theorem cohomologyRep_productClass (g : Multiplicative (ZMod N))
    (u : (ZMod N × ZMod N) × (ZMod N × ZMod N)) :
    cohomologyRep (Multiplicative (ZMod N)) (SquareSurface N b) 2 g (productClass u) =
      productClass (u.1 - (g.toAdd, -g.toAdd), u.2 - (b * g.toAdd, -(b * g.toAdd))) := by
  let F : C(CyclicSurface N × CyclicSurface N, CyclicSurface N × CyclicSurface N) :=
    ((Homeomorph.smul g⁻¹ : SquareSurface N b ≃ₜ SquareSurface N b) :
      C(SquareSurface N b, SquareSurface N b))
  have h1 : ContinuousMap.fst.comp F = ((rotate (-g.toAdd) : CyclicSurface N ≃ₜ CyclicSurface N) :
      C(CyclicSurface N, CyclicSurface N)).comp ContinuousMap.fst := rfl
  have h2 : ContinuousMap.snd.comp F =
      ((rotate (b * -g.toAdd) : CyclicSurface N ≃ₜ CyclicSurface N) :
        C(CyclicSurface N, CyclicSurface N)).comp ContinuousMap.snd := rfl
  show singularCohomologyB.map ℚ ℚ 2 F (crossClass _ _) = crossClass _ _
  rw [crossClass, LinearMap.compl₁₂_apply, LinearMap.compl₁₂_apply]
  change singularCohomologyB.map ℚ ℚ (1 + 1) F _ = _
  rw [singularCohomologyB.map_cupProductB,
    ← LinearMap.comp_apply (singularCohomologyB.map ℚ ℚ 1 F),
    ← LinearMap.comp_apply (singularCohomologyB.map ℚ ℚ 1 F), ← singularCohomologyB.map_comp,
    ← singularCohomologyB.map_comp, h1, h2, singularCohomologyB.map_comp,
    singularCohomologyB.map_comp, LinearMap.comp_apply, LinearMap.comp_apply, rotate, rotate,
    map_translate_classOf, map_translate_classOf, single_comp_shift, single_comp_shift]
  simp

/-- The classes are combinations of the top classes and the products. -/
theorem span_productClass (z : singularCohomologyB ℚ (SquareSurface N b) ℚ 2) :
    ∃ (a c : ℚ) (T : (ZMod N × ZMod N) × (ZMod N × ZMod N) → ℚ),
      z = a • topFst + c • topSnd + ∑ u, T u • productClass u := by
  obtain ⟨a, c, x, hz⟩ := exists_eq_combination z
  choose D hD using fun u => surjective_classOf (x u)
  refine ⟨a, c, fun u => D u.2 u.1, hz.trans ?_⟩
  refine congrArg (HAdd.hAdd _) ?_
  refine Eq.trans ?_ (Fintype.sum_prod_type_right _).symm
  refine Finset.sum_congr rfl fun v _ => ?_
  show crossClass (x v) (classOf (Pi.single v 1)) = _
  rw [← hD v]
  conv_lhs => rw [← Finset.univ_sum_single (D v)]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [show Pi.single u (D v u) = (D v u) • (Pi.single u 1 : ZMod N × ZMod N → ℚ) by
    rw [← Pi.single_smul', smul_eq_mul, mul_one], map_smul, map_smul, LinearMap.smul_apply]
  rfl

/-- The Fourier value of a shifted form. -/
theorem sum_defectForm_sub_mul (α β : ZMod N) (c : ZMod N × ZMod N) :
    ∑ x, (defectForm (Pi.single (0 : ZMod N × ZMod N) 1) (Pi.single (x - c) 1) : ℂ) *
      ZMod.stdAddChar (α * x.1 + β * x.2) =
      ZMod.stdAddChar (α * c.1 + β * c.2) * fourierFactor α β := by
  rw [← sum_defectForm_mul, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight c) _ _ fun x => ?_
  rw [Equiv.subRight_apply, mul_left_comm, ← AddChar.map_add_eq_mul, Prod.fst_sub, Prod.snd_sub]
  ring_nf

omit [Fact (1 < N)] in
/-- The signs of the pairs of characters, sorted by the character of the rotation. -/
theorem sum_mul_characterSign (G : ZMod N → ℤ) :
    ∑ q : ZMod N × ZMod N, G (q.1 - q.2) * characterSign q.1 q.2 =
      ∑ i, G i * eigenSignature i := by
  rw [Fintype.sum_prod_type_right]
  calc _ = ∑ β, ∑ i, G i * characterSign (i + β) β := Finset.sum_congr rfl fun β _ =>
        (Fintype.sum_equiv (Equiv.addRight β) _ _ fun i => by simp).symm
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, sum_characterSign]

/-- The Fourier values of the weighted form on the products. -/
theorem sum_kernel_mul (w : MonoidAlgebra ℚ (Multiplicative (ZMod N))) (b : ZMod N) (κ : ℚ)
    (α β α' β' : ZMod N) :
    (∑ z : (ZMod N × ZMod N) × (ZMod N × ZMod N),
      ((∑ g, w.coeff g * (-κ *
        defectForm (Pi.single (0 : ZMod N × ZMod N) 1)
          (Pi.single (z.1 - (g.toAdd, -g.toAdd)) 1) *
        defectForm (Pi.single (0 : ZMod N × ZMod N) 1)
          (Pi.single (z.2 - (b * g.toAdd, -(b * g.toAdd))) 1)) : ℚ) : ℂ) *
        (ZMod.stdAddChar (α * z.1.1 + β * z.1.2) *
          ZMod.stdAddChar (α' * z.2.1 + β' * z.2.2))).re =
      κ * characterValue w (α - β + b * (α' - β')) *
        ((fourierFactor α β).im * (fourierFactor α' β').im) := by
  have h : ∑ z : (ZMod N × ZMod N) × (ZMod N × ZMod N),
      ((∑ g, w.coeff g * (-κ *
        defectForm (Pi.single (0 : ZMod N × ZMod N) 1)
          (Pi.single (z.1 - (g.toAdd, -g.toAdd)) 1) *
        defectForm (Pi.single (0 : ZMod N × ZMod N) 1)
          (Pi.single (z.2 - (b * g.toAdd, -(b * g.toAdd))) 1)) : ℚ) : ℂ) *
        (ZMod.stdAddChar (α * z.1.1 + β * z.1.2) *
          ZMod.stdAddChar (α' * z.2.1 + β' * z.2.2)) =
      ((-κ : ℚ) : ℂ) * (fourierFactor α β * fourierFactor α' β') *
        ∑ g, (w.coeff g : ℂ) * ZMod.stdAddChar ((α - β + b * (α' - β')) * g.toAdd) := by
    simp only [Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    have h2 : ZMod.stdAddChar ((α - β + b * (α' - β')) * g.toAdd) =
        ZMod.stdAddChar (α * g.toAdd + β * -g.toAdd) *
          ZMod.stdAddChar (α' * (b * g.toAdd) + β' * -(b * g.toAdd)) := by
      rw [← AddChar.map_add_eq_mul]
      ring_nf
    rw [h2, show ((-κ : ℚ) : ℂ) * (fourierFactor α β * fourierFactor α' β') *
        ((w.coeff g : ℂ) * (ZMod.stdAddChar (α * g.toAdd + β * -g.toAdd) *
          ZMod.stdAddChar (α' * (b * g.toAdd) + β' * -(b * g.toAdd)))) =
        (w.coeff g : ℂ) * ((-κ : ℚ) : ℂ) *
          ((ZMod.stdAddChar (α * g.toAdd + β * -g.toAdd) * fourierFactor α β) *
            (ZMod.stdAddChar (α' * (b * g.toAdd) + β' * -(b * g.toAdd)) *
              fourierFactor α' β')) by ring,
      ← sum_defectForm_sub_mul α β (g.toAdd, -g.toAdd),
      ← sum_defectForm_sub_mul α' β' (b * g.toAdd, -(b * g.toAdd)), Finset.sum_mul_sum,
      ← Fintype.sum_prod_type', Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [h]
  simp only [Complex.mul_re, Complex.mul_im, (sign_im_fourierFactor α β).1,
    (sign_im_fourierFactor α' β').1, Complex.ratCast_re, Complex.ratCast_im, Complex.re_sum,
    characterValue]
  push_cast
  ring_nf

/-- **The weighted signatures**, with the sign of the product of the two top classes. -/
theorem exists_signatureOn_weighted_of_formula :
    ∃ κ : ℚ, κ ≠ 0 ∧
      Oriented.selfPairing (isOrientation_chainOrientation (N := N) (b := b)) (rfl : 2 + 2 = 4)
        topFst topSnd = κ ∧
      ∀ w : MonoidAlgebra ℚ (Multiplicative (ZMod N)), w.mapDomain (·⁻¹) = w →
      ((Oriented.selfPairing (isOrientation_chainOrientation (N := N) (b := b))
          (rfl : 2 + 2 = 4)).weighted
        (cohomologyRep (Multiplicative (ZMod N)) (SquareSurface N b) 2) w).signatureOn ⊤ =
      ((SignType.sign (κ : ℝ) : SignType) : ℤ) *
        ∑ i, ∑ i', (SignType.sign (characterValue w (i + b * i')) : SignType) *
          (eigenSignature i * eigenSignature i') := by
  classical
  set hO := isOrientation_chainOrientation (N := N) (b := b)
  obtain ⟨κ, hκ, hpp, htp, hff, hss, hfs⟩ :=
    exists_formula_selfPairing (N := N) (O := chainOrientation (N := N) (b := b)) hO
  refine ⟨κ, hκ, hfs, fun w hw => ?_⟩
  let V := singularCohomologyB ℚ (SquareSurface N b) ℚ 2
  let B : LinearMap.BilinForm ℚ V := Oriented.selfPairing hO (rfl : 2 + 2 = 4)
  let ρ := cohomologyRep (Multiplicative (ZMod N)) (SquareSurface N b) 2
  let p : ((ZMod N × ZMod N) × (ZMod N × ZMod N) → ℚ) →ₗ[ℚ] V :=
    Fintype.linearCombination ℚ productClass
  let q : ℚ × ℚ →ₗ[ℚ] V := (LinearMap.toSpanSingleton ℚ V topFst).coprod
    (LinearMap.toSpanSingleton ℚ V topSnd)
  let q' : ℚ × ℚ →ₗ[ℚ] V := (LinearMap.toSpanSingleton ℚ V topFst).coprod
    (LinearMap.toSpanSingleton ℚ V (-topSnd))
  have hq : ∀ v, q v = v.1 • topFst + v.2 • topSnd := fun v => rfl
  have hp : ∀ T, p T = ∑ u, T u • productClass u := fun T => rfl
  have hsurj : Surjective (q.coprod p) := fun z => by
    obtain ⟨a, c, T, rfl⟩ := span_productClass z
    exact ⟨((a, c), T), by rw [LinearMap.coprod_apply, hq, hp]⟩
  have : FiniteDimensional ℚ V := Module.Finite.of_surjective _ hsurj
  have hB : B.IsSymm := Oriented.selfPairing_isSymm hO (rfl : 2 + 2 = 4) (by decide)
  have hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y := fun g x y =>
    Oriented.selfPairing_cohomologyRep hO smul_mapsOrientation rfl g x y
  set Bw := B.weighted ρ w
  have hBw : Bw.IsSymm := LinearMap.BilinForm.weighted_isSymm hB hρ hw
  have hval : ∀ x y, Bw x y = ∑ g, w.coeff g * B x (ρ g y) := fun x y => by
    rw [show Bw x y = B x (ρ.asAlgebraHom w y) from rfl]
    conv_lhs => rw [← MonoidAlgebra.sum_single_eq w]
    simp [Representation.asAlgebraHom_single]
  have hBwq : ∀ x v, Bw x (q v) = (∑ g, w.coeff g) * B x (q v) := fun x v => by
    rw [hval, Finset.sum_mul]
    exact Finset.sum_congr rfl fun g _ => by
      rw [show ρ g (q v) = q v by
        rw [hq, map_add, map_smul, map_smul, (cohomologyRep_top g).1, (cohomologyRep_top g).2]]
  have horth : ∀ x ∈ LinearMap.range q, ∀ y ∈ LinearMap.range p, Bw x y = 0 := by
    rintro _ ⟨v, rfl⟩ _ ⟨T, rfl⟩
    rw [hBw.eq, hBwq, hB.eq, hq, hp]
    simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ => ?_)
    rw [show B topFst (productClass u) = 0 from (htp _ _).1,
      show B topSnd (productClass u) = 0 from (htp _ _).2]
    simp
  have htop : Bw.signatureOn (LinearMap.range q) = 0 := by
    have hsf : B (topSnd (N := N) (b := b)) topFst = κ := (hB.eq _ _).trans hfs
    have hrange : LinearMap.range q' = LinearMap.range q := by
      have hneg : ∀ v, q' v = q (v.1, -v.2) := fun v => by simp [q, q']
      refine le_antisymm ?_ ?_ <;> rintro _ ⟨v, rfl⟩
      · exact ⟨_, (hneg v).symm⟩
      · exact ⟨(v.1, -v.2), (hneg _).trans (by rw [neg_neg])⟩
    have h := LinearMap.BilinForm.signatureOn_eq_of_pullback Bw (-Bw) (p := q) (p' := q') rfl
      hrange fun v => by
        have hv : q' v = q (v.1, -v.2) := by simp [q, q']
        rw [hv, LinearMap.neg_apply, LinearMap.neg_apply, hBwq, hBwq, hq, hq]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          show B topFst topFst = 0 from hff, show B topSnd topSnd = 0 from hss,
          show B topFst topSnd = κ from hfs, hsf]
        ring
    rw [LinearMap.BilinForm.signatureOn_neg] at h
    linarith
  have hrange : LinearMap.range q ⊔ LinearMap.range p = ⊤ := by
    rw [← LinearMap.range_coprod, LinearMap.range_eq_top.2 hsurj]
  change Bw.signatureOn ⊤ = _
  rw [← hrange,
    LinearMap.BilinForm.signatureOn_sup hBw horth, htop, zero_add]
  -- the products
  let k : (ZMod N × ZMod N) × (ZMod N × ZMod N) → ℚ := fun z => ∑ g, w.coeff g * (-κ *
    defectForm (Pi.single (0 : ZMod N × ZMod N) 1) (Pi.single (z.1 - (g.toAdd, -g.toAdd)) 1) *
    defectForm (Pi.single (0 : ZMod N × ZMod N) 1)
      (Pi.single (z.2 - (b * g.toAdd, -(b * g.toAdd))) 1))
  have hk : ∀ x y, Bw (p (Pi.single x 1)) (p (Pi.single y 1)) = k (y - x) := fun x y => by
    simp only [p, Fintype.linearCombination_apply_single, one_smul]
    rw [hval]
    refine Finset.sum_congr rfl fun g _ => congrArg _ ?_
    rw [show ρ g (productClass y) = _ from cohomologyRep_productClass g y,
      Prod.fst_sub, Prod.snd_sub, sub_right_comm y.1, sub_right_comm y.2, ← defectForm_single,
      ← defectForm_single]
    exact hpp _ _ _ _
  let ψ : (ZMod N × ZMod N) × (ZMod N × ZMod N) →
      AddChar ((ZMod N × ZMod N) × (ZMod N × ZMod N)) ℂ := fun s =>
    { toFun := fun z => ZMod.stdAddChar (s.1.1 * z.1.1 + s.1.2 * z.1.2) *
        ZMod.stdAddChar (s.2.1 * z.2.1 + s.2.2 * z.2.2)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun z z' => by
        simp only [Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
        ring }
  have hψ : Injective ψ := fun s s' h => by
    have e : ∀ z, ψ s z = ψ s' z := fun z => DFunLike.congr_fun h z
    have e1 := e ((1, 0), 0)
    have e2 := e ((0, 1), 0)
    have e3 := e (0, (1, 0))
    have e4 := e (0, (0, 1))
    simp only [ψ, AddChar.coe_mk, Prod.fst_zero, Prod.snd_zero, mul_one, mul_zero, add_zero,
      zero_add, AddChar.map_zero_eq_one, one_mul] at e1 e2 e3 e4
    exact Prod.ext (Prod.ext (ZMod.injective_stdAddChar e1) (ZMod.injective_stdAddChar e2))
      (Prod.ext (ZMod.injective_stdAddChar e3) (ZMod.injective_stdAddChar e4))
  rw [LinearMap.BilinForm.signatureOn_range_of_translation hBw p hk ψ hψ rfl]
  have hterm : ∀ s : (ZMod N × ZMod N) × (ZMod N × ZMod N),
      ((SignType.sign (∑ z, (k z : ℂ) * ψ s z).re : SignType) : ℤ) =
        (SignType.sign (κ : ℝ) : SignType) *
          (characterSign s.1.1 s.1.2 * ((SignType.sign
            (characterValue w (s.1.1 - s.1.2 + b * (s.2.1 - s.2.2))) : SignType) *
            characterSign s.2.1 s.2.2)) := fun s => by
    rw [show (∑ z, (k z : ℂ) * ψ s z).re = _ from sum_kernel_mul w b κ _ _ _ _, sign_mul, sign_mul,
      sign_mul, ← (sign_im_fourierFactor s.1.1 s.1.2).2, ← (sign_im_fourierFactor s.2.1 s.2.2).2]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun s _ => hterm s, ← Finset.mul_sum, Fintype.sum_prod_type]
  congr 1
  simp only [← Finset.mul_sum]
  have hin : ∀ i : ZMod N, ∑ q : ZMod N × ZMod N,
      ((SignType.sign (characterValue w (i + b * (q.1 - q.2))) : SignType) : ℤ) *
        characterSign q.1 q.2 =
      ∑ i', ((SignType.sign (characterValue w (i + b * i')) : SignType) : ℤ) * eigenSignature i' :=
    fun i => sum_mul_characterSign
      fun i' => ((SignType.sign (characterValue w (i + b * i')) : SignType) : ℤ)
  simp only [hin]
  rw [Finset.sum_congr rfl fun q _ => mul_comm (characterSign q.1 q.2) _,
    sum_mul_characterSign fun i => ∑ i', ((SignType.sign (characterValue w (i + b * i')) :
      SignType) : ℤ) * eigenSignature i']
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i' _ => by ring

/-- **The weighted signatures, with one sign for all weights of the action.** -/
theorem exists_sign_forall_signatureOn_weighted :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ (b : ZMod N) (w : MonoidAlgebra ℚ (Multiplicative (ZMod N))),
      w.mapDomain (·⁻¹) = w →
      ((Oriented.selfPairing (isOrientation_chainOrientation (N := N) (b := b))
          (rfl : 2 + 2 = 4)).weighted
        (cohomologyRep (Multiplicative (ZMod N)) (SquareSurface N b) 2) w).signatureOn ⊤ =
      ε * ∑ i, ∑ i', (SignType.sign (characterValue w (i + b * i')) : SignType) *
        (eigenSignature i * eigenSignature i') := by
  obtain ⟨κ, hκ, hfs, -⟩ := exists_signatureOn_weighted_of_formula (N := N) (b := (0 : ZMod N))
  refine ⟨((SignType.sign (κ : ℝ) : SignType) : ℤ), ?_, fun b w hw => ?_⟩
  · rcases lt_or_gt_of_ne hκ with h | h
    · exact Or.inr (by rw [sign_neg (Rat.cast_lt_zero.2 h)]; rfl)
    · exact Or.inl (by rw [sign_pos (Rat.cast_pos.2 h)]; rfl)
  · obtain ⟨κ', -, hfs', h⟩ := exists_signatureOn_weighted_of_formula (N := N) (b := b)
    obtain rfl : κ' = κ := hfs'.symm.trans hfs
    exact h w hw

/-- **The weighted signatures**, up to one sign. -/
theorem exists_signatureOn_weighted :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ w : MonoidAlgebra ℚ (Multiplicative (ZMod N)),
      w.mapDomain (·⁻¹) = w →
      ((Oriented.selfPairing (isOrientation_chainOrientation (N := N) (b := b))
          (rfl : 2 + 2 = 4)).weighted
        (cohomologyRep (Multiplicative (ZMod N)) (SquareSurface N b) 2) w).signatureOn ⊤ =
      ε * ∑ i, ∑ i', (SignType.sign (characterValue w (i + b * i')) : SignType) *
        (eigenSignature i * eigenSignature i') :=
  let ⟨ε, hε, h⟩ := exists_sign_forall_signatureOn_weighted (N := N)
  ⟨ε, hε, h b⟩

end Knot.CassonGordon.SquareSurface
