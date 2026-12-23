/-
Localising first and extending the coefficients afterwards, for the crossed product.
-/
import Canon.Lemmas.Checks.DAHA.InducedTensor
import Canon.Lemmas.DAHA.RankOne.CoefficientExtension
import Canon.Lemmas.DAHA.RankOne.Embedding
import Canon.Lemmas.DAHA.RankOne.FreeExtension

/-!
# Localisation and extension of coefficients

The algebra `D_q` and the localisation of a module over the crossed product `A_q ⋊ ℤ/2` invert the
nonzero Laurent polynomials in `X`.  To extend the coefficients, for example from `ℂ[q^±1]` to
`ℂ[q^±1, t^±1]`, one may extend those of `D_q` and of the localised module, or localise the extended
module at the polynomials with the new coefficients.  The first way gives submodules of the second,
and the deformed algebras lie in the extension of `D_q`.

## Main results

* `Checks.exists_embedding_extended_localization`
-/

open Skein LaurentPolynomial DAHA.RankOne Function
open scoped TensorProduct

noncomputable section

namespace Checks

section CrossedProduct

variable {R : Type*} [CommRing R] {q : Rˣ} {S : Type*} [CommRing S] [Algebra R S] {q' : Sˣ}

/-- Every element of the crossed product is a sum of multiples of `e v` and of `e v * s`. -/
theorem crossedProduct_induction {p : CrossedProduct R q → Prop}
    (torus : ∀ v, p (ofTorus q (QuantumTorus.e q detForm v))) (involution : p (s q))
    (add : ∀ a b, p a → p b → p (a + b)) (mul : ∀ a b, p a → p b → p (a * b))
    (smul : ∀ (r : R) a, p a → p (r • a)) (a : CrossedProduct R q) : p a := by
  have h0 : p 0 := by simpa using smul 0 _ involution
  have ht (x : QuantumTorus R q detForm) : p (ofTorus q x) := by
    induction (Submodule.eq_top_iff'.1 (QuantumTorus.span_e (q := q) (ω := detForm)) x)
      using Submodule.span_induction with
    | mem x hx => obtain ⟨v, rfl⟩ := hx; exact torus v
    | zero => simpa using h0
    | add a b _ _ ha hb => rw [map_add]; exact add _ _ ha hb
    | smul r a _ ha => rw [map_smul]; exact smul _ _ ha
  induction a using SkewMonoidAlgebra.induction_on with
  | zero => exact h0
  | single g x =>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) g.toAdd with hg | hg
    · obtain rfl : g = 1 := hg
      exact ht x
    · obtain rfl : g = Multiplicative.ofAdd 1 := hg
      have e : ofTorus q x * s q = SkewMonoidAlgebra.single (Multiplicative.ofAdd 1) x := by
        rw [ofTorus_apply, s, SkewMonoidAlgebra.single_mul_single, one_mul, smul_one, mul_one]
      exact e ▸ mul _ _ (ht x) involution
  | add a b ha hb => exact add _ _ ha hb

/-- The map of crossed products given by an extension of coefficients. -/
theorem exists_crossedProduct_extension (hq : (q' : S) = algebraMap R S (q : R)) :
    ∃ φ : CrossedProduct R q →+* CrossedProduct S q',
      (∀ (r : R) a, φ (r • a) = algebraMap R S r • φ a) ∧
      (∀ v, φ (ofTorus q (QuantumTorus.e q detForm v)) =
        ofTorus q' (QuantumTorus.e q' detForm v)) ∧ φ (s q) = s q' := by
  let _ : Algebra R (CrossedProduct S q') := Algebra.compHom _ (algebraMap R S)
  let f : QuantumTorus R q detForm →ₐ[R] CrossedProduct S q' :=
    QuantumTorus.lift (fun v => ofTorus q' (QuantumTorus.e q' detForm v))
      (fun a b => by
        rw [← map_mul, QuantumTorus.e_mul_e, map_smul, coe_zpow_eq hq]
        rfl)
      (by rw [QuantumTorus.e_zero, map_one])
  have hf (v : ℤ × ℤ) : f (QuantumTorus.e q detForm v) = ofTorus q' (QuantumTorus.e q' detForm v) :=
    QuantumTorus.lift_e _ _ _ v
  let g : Multiplicative (ZMod 2) →* CrossedProduct S q' :=
    SkewMonoidAlgebra.of (QuantumTorus S q' detForm) (Multiplicative (ZMod 2))
  have hσ (x : QuantumTorus R q detForm) :
      f (QuantumTorus.sigma q detForm x) * s q' = s q' * f x := by
    have h : (LinearMap.mulRight R (s q')).comp
        (f.toLinearMap.comp (QuantumTorus.sigma q detForm).toLinearMap) =
          (LinearMap.mulLeft R (s q')).comp f.toLinearMap :=
      QuantumTorus.linearMap_ext fun v => by
        change f (QuantumTorus.sigma q detForm (QuantumTorus.e q detForm v)) * s q' =
          s q' * f (QuantumTorus.e q detForm v)
        rw [QuantumTorus.sigma_e, hf, hf, s_mul_ofTorus, QuantumTorus.sigma_e]
    exact LinearMap.congr_fun h x
  let φ : CrossedProduct R q →ₐ[R] CrossedProduct S q' :=
    SkewMonoidAlgebra.liftNCAlgHom f g fun {x y} => by
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) y.toAdd with hy | hy
      · obtain rfl : y = 1 := hy
        rw [one_smul, map_one, one_mul, mul_one]
      · obtain rfl : y = Multiplicative.ofAdd 1 := hy
        exact hσ x
  have hφ (i x) : φ (SkewMonoidAlgebra.single i x) = f x * g i :=
    SkewMonoidAlgebra.liftNC_single _ _ _ _
  refine ⟨φ, fun r a => map_smul φ r a, fun v => ?_, ?_⟩
  · rw [ofTorus_apply, ← hf]
    exact (hφ _ _).trans (by rw [map_one, mul_one])
  · exact (hφ _ _).trans (by rw [map_one, one_mul]; rfl)

variable {φ : CrossedProduct R q →+* CrossedProduct S q'}
  (hφr : ∀ (r : R) a, φ (r • a) = algebraMap R S r • φ a)
  (hφe : ∀ v, φ (ofTorus q (QuantumTorus.e q detForm v)) = ofTorus q' (QuantumTorus.e q' detForm v))
  (hφs : φ (s q) = s q')

include hφr hφe hφs in
/-- An extension of coefficients of modules is linear over the map of crossed products. -/
theorem map_smul_of_isCoefficientExtension {N N' : Type*} [AddCommGroup N] [Module R N]
    [Module (CrossedProduct R q) N] [IsScalarTower R (CrossedProduct R q) N]
    [AddCommGroup N'] [Module S N'] [Module R N'] [IsScalarTower R S N']
    [Module (CrossedProduct S q') N'] [IsScalarTower S (CrossedProduct S q') N']
    {ψ : N →ₗ[R] N'} (hψ : IsCoefficientExtension (q := q) q' ψ) (a : CrossedProduct R q) (x : N) :
    ψ (a • x) = φ a • ψ x := by
  induction a using crossedProduct_induction generalizing x with
  | torus v => rw [hφe, map_ofTorus_e_smul hψ]
  | involution => rw [hφs, hψ.2.2.2.1]
  | add a b ha hb => rw [add_smul, map_add, ha, hb, map_add, add_smul]
  | mul a b ha hb => rw [mul_smul, ha, hb, map_mul, mul_smul]
  | smul r a ha => rw [smul_assoc, map_smul, ha, hφr, smul_assoc, algebraMap_smul]

include hφr hφe in
/-- The map of crossed products extends the coefficients of the polynomials in `X`. -/
theorem map_evalX (f : R[T;T⁻¹]) :
    φ (evalX q f) = evalX q' (AddMonoidAlgebra.mapRingHom ℤ (algebraMap R S) f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | C_mul_T n r =>
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single, single_eq_C_mul_T,
      single_eq_C_mul_T, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul (evalX q), hφr,
      map_smul (evalX q'), evalX_T, evalX_T, hφe]

end CrossedProduct

section Localization

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ} {S : Type*} [CommRing S] [IsDomain S]
  [Algebra R S] {q' : Sˣ} {φ : CrossedProduct R q →+* CrossedProduct S q'}
  (hφr : ∀ (r : R) a, φ (r • a) = algebraMap R S r • φ a)
  (hφe : ∀ v, φ (ofTorus q (QuantumTorus.e q detForm v)) = ofTorus q' (QuantumTorus.e q' detForm v))
  (hRS : Injective (algebraMap R S))

omit [IsDomain R] [IsDomain S] in
include hRS in
/-- Extensions of coefficients keep nonzero polynomials. -/
theorem mapRingHom_ne_zero {f : R[T;T⁻¹]} (hf : f ≠ 0) :
    AddMonoidAlgebra.mapRingHom ℤ (algebraMap R S) f ≠ 0 := fun h => hf (by
  ext n
  have := congrArg (fun g : S[T;T⁻¹] => g.coeff n) h
  exact (map_eq_zero_iff _ hRS).1 (by simpa using! this))

include hφr hφe hRS in
/-- The map of the fractions given by an extension of coefficients. -/
theorem exists_differenceAlgebra_extension :
    ∃ θ : DifferenceAlgebra R q →+* DifferenceAlgebra S q',
      (∀ a, θ (toDifferenceAlgebra q a) = toDifferenceAlgebra q' (φ a)) ∧
      ∀ f hf, θ (overPolynomial q f hf) =
        overPolynomial q' (AddMonoidAlgebra.mapRingHom ℤ (algebraMap R S) f)
          (mapRingHom_ne_zero hRS hf) := by
  have hmem (s : polynomialsInX q) : φ s ∈ polynomialsInX q' := by
    obtain ⟨f, hf, hs⟩ := (mem_polynomialsInX_iff q).1 s.2
    exact (mem_polynomialsInX_iff q').2 ⟨_, mapRingHom_ne_zero hRS hf, by
      rw [← hs, map_evalX hφr hφe]⟩
  let u : polynomialsInX q →* DifferenceAlgebra S q' :=
    ((toDifferenceAlgebra q' : CrossedProduct S q' →* DifferenceAlgebra S q').comp
      (φ : CrossedProduct R q →* CrossedProduct S q')).comp (polynomialsInX q).subtype
  have hu (s : polynomialsInX q) : IsUnit (u s) :=
    OreLocalization.numerator_isUnit (⟨φ s, hmem s⟩ : polynomialsInX q')
  let θ : DifferenceAlgebra R q →+* DifferenceAlgebra S q' := OreLocalization.universalHom
    ((toDifferenceAlgebra q' : CrossedProduct S q' →+* DifferenceAlgebra S q').comp φ)
    (IsUnit.liftRight u hu) fun s => (IsUnit.coe_liftRight u hu s).symm
  have hθ (a) : θ (toDifferenceAlgebra q a) = toDifferenceAlgebra q' (φ a) :=
    OreLocalization.universalHom_commutes _ _ _
  refine ⟨θ, hθ, fun f hf => ?_⟩
  refine left_inv_eq_right_inv ?_
    (toDifferenceAlgebra_evalX_mul_overPolynomial q' _ (mapRingHom_ne_zero hRS hf)).2
  rw [← map_evalX hφr hφe, ← hθ, ← map_mul,
    (toDifferenceAlgebra_evalX_mul_overPolynomial q f hf).1, map_one]

variable {N N' : Type*} [AddCommGroup N] [Module R N] [Module (CrossedProduct R q) N]
  [IsScalarTower R (CrossedProduct R q) N] [AddCommGroup N'] [Module S N'] [Module R N']
  [IsScalarTower R S N'] [Module (CrossedProduct S q') N']
  [IsScalarTower S (CrossedProduct S q') N']

/-- The fractions of a module with extended coefficients contain the fractions of the module with
coefficients extended afterwards. -/
theorem exists_localized_extension {θ : DifferenceAlgebra R q →+* DifferenceAlgebra S q'}
    (hθ : ∀ a, θ (toDifferenceAlgebra q a) = toDifferenceAlgebra q' (φ a))
    (hφr : ∀ (r : R) a, φ (r • a) = algebraMap R S r • φ a)
    {ψ : N →ₗ[R] N'} (hψ : ∀ (a : CrossedProduct R q) x, ψ (a • x) = φ a • ψ x)
    (hψi : Injective (ψ.liftBaseChange S)) (hN' : Injective (localizationMap q' N')) :
    ∃ ι : S ⊗[R] OreLocalization (polynomialsInX q) N →ₗ[S] OreLocalization (polynomialsInX q') N',
      Injective ι ∧ (∀ x, ι (1 ⊗ₜ localizationMap q N x) = localizationMap q' N' (ψ x)) ∧
      ∀ r u x, ι (r ⊗ₜ (u • x)) = θ u • ι (r ⊗ₜ x) := by
  let _ : Module (DifferenceAlgebra R q) (OreLocalization (polynomialsInX q') N') :=
    Module.compHom _ θ
  let _ : Module R (OreLocalization (polynomialsInX q') N') := Module.compHom _ (algebraMap R S)
  have : IsScalarTower R S (OreLocalization (polynomialsInX q') N') :=
    ⟨fun r s x => by
      rw [Algebra.smul_def]
      exact mul_smul (algebraMap R S r) s x⟩
  obtain ⟨h, hh, -⟩ := existsUnique_oreLocalization (S := polynomialsInX q)
    (P := OreLocalization (polynomialsInX q') N')
    ((localizationMap q' N').toAddMonoidHom.comp ψ.toAddMonoidHom) fun a x => by
      change localizationMap q' N' (ψ (a • x)) =
        θ (toDifferenceAlgebra q a) • localizationMap q' N' (ψ x)
      rw [hθ, toDifferenceAlgebra_smul_localizationMap, hψ]
  have hh' (x : N) : h (localizationMap q N x) = localizationMap q' N' (ψ x) := hh x
  have hsmul (u : DifferenceAlgebra R q) (x) : h (u • x) = θ u • h x := map_smul h u x
  let ι₀ : OreLocalization (polynomialsInX q) N →ₗ[R] OreLocalization (polynomialsInX q') N' :=
    { toFun := h
      map_add' := map_add h
      map_smul' := fun r x => by
        have e : θ (r • 1) = algebraMap R S r • 1 := by
          rw [← map_one (toDifferenceAlgebra q), ← map_smul, hθ, hφr, map_one, map_smul, map_one]
        rw [← smul_one_smul (DifferenceAlgebra R q) r x, hsmul, e, smul_one_smul]
        rfl }
  let U (u : DifferenceAlgebra R q) := (Algebra.lsmul R R (OreLocalization (polynomialsInX q) N) u)
  let ι := ι₀.liftBaseChange S
  have hι (r : S) (x) : ι (r ⊗ₜ x) = r • h x := LinearMap.liftBaseChange_tmul _ _ _ _
  have hιu (r : S) (u : DifferenceAlgebra R q) (x) : ι (r ⊗ₜ (u • x)) = θ u • ι (r ⊗ₜ x) := by
    rw [hι, hι, hsmul, smul_comm]
  refine ⟨ι, (injective_iff_map_eq_zero ι).2 fun z hz => ?_,
    fun x => (hι 1 _).trans ((one_smul S _).trans (hh' x)), hιu⟩
  have hU (u : DifferenceAlgebra R q) (z) : ι ((U u).baseChange S z) = θ u • ι z := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, smul_zero]
    | tmul r x => exact hιu r u x
    | add x y hx hy => rw [map_add, map_add, map_add, smul_add, hx, hy]
  have hUU (u v : DifferenceAlgebra R q) (z) :
      (U u).baseChange S ((U v).baseChange S z) = (U (u * v)).baseChange S z := by
    simp only [U, map_mul]
    exact (LinearMap.congr_fun (LinearMap.baseChange_comp _ _) z).symm
  let V (a : CrossedProduct R q) := Algebra.lsmul R R N a
  have hV (a : CrossedProduct R q) (w : S ⊗[R] N) :
      (localizationMap q N).baseChange S ((V a).baseChange S w) =
        (U (toDifferenceAlgebra q a)).baseChange S ((localizationMap q N).baseChange S w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul r x =>
      exact congrArg (r ⊗ₜ[R] ·) (toDifferenceAlgebra_smul_localizationMap a x).symm
    | add x y hx hy => simp only [map_add, hx, hy]
  have hιw (w : S ⊗[R] N) : ι ((localizationMap q N).baseChange S w) =
      localizationMap q' N' (ψ.liftBaseChange S w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul r x =>
      refine (hι r _).trans ?_
      rw [hh', LinearMap.liftBaseChange_tmul, map_smul]
    | add x y hx hy => simp only [map_add, hx, hy]
  -- a common denominator
  have hden (z : S ⊗[R] OreLocalization (polynomialsInX q) N) : ∃ f : R[T;T⁻¹], f ≠ 0 ∧
      ∃ w : S ⊗[R] N, (U (toDifferenceAlgebra q (evalX q f))).baseChange S z =
        (localizationMap q N).baseChange S w := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨1, one_ne_zero, 0, by rw [map_zero, map_zero]⟩
    | tmul r x =>
      induction x using OreLocalization.ind with
      | _ n t =>
        obtain ⟨f, hf, ht⟩ := (mem_polynomialsInX_iff q).1 t.2
        refine ⟨f, hf, r ⊗ₜ n, ?_⟩
        rw [ht]
        exact congrArg (r ⊗ₜ[R] ·) (OreLocalization.smul_cancel (r := n) (s := t) (t := 1))
    | add x y hx hy =>
      obtain ⟨f, hf, v, hv⟩ := hx
      obtain ⟨g, hg, w, hw⟩ := hy
      refine ⟨f * g, mul_ne_zero hf hg, (V (evalX q g)).baseChange S v +
        (V (evalX q f)).baseChange S w, ?_⟩
      rw [map_add, map_add, hV, hV, ← hv, ← hw, hUU, hUU, ← map_mul, ← map_mul, ← map_mul,
        ← map_mul, mul_comm g f]
  obtain ⟨f, hf, w, hw⟩ := hden z
  have hw0 : w = 0 := hψi (hN' (by rw [← hιw, ← hw, hU, hz, smul_zero, map_zero, map_zero]))
  have hz' := congrArg ((U (overPolynomial q f hf)).baseChange S) hw
  rw [hUU, (toDifferenceAlgebra_evalX_mul_overPolynomial q f hf).1, hw0, map_zero, map_zero] at hz'
  simpa [U] using! hz'

omit [IsDomain R] [IsDomain S] in
include hφr hφe in
/-- The crossed product over `S` contains the extension of coefficients of the one over `R`. -/
theorem injective_liftBaseChange_crossedProduct [Module R (CrossedProduct S q')]
    [IsScalarTower R S (CrossedProduct S q')] (hq : (q' : S) = algebraMap R S (q : R))
    (hφs : φ (s q) = s q') {ψ : CrossedProduct R q →ₗ[R] CrossedProduct S q'}
    (hψ : ∀ a, ψ a = φ a) :
    Injective (ψ.liftBaseChange S) := by
  have key (a b : CrossedProduct R q) (r : S) :
      extendedAction q' (CrossedProduct R q) hq (φ a) (r ⊗ₜ b) = r ⊗ₜ (a • b) := by
    induction a using crossedProduct_induction generalizing r b with
    | torus v => rw [hφe, extendedAction_ofTorus]
    | involution => rw [hφs, extendedAction_s]
    | add a b ha hb =>
      rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_smul, TensorProduct.tmul_add]
    | mul a b ha hb => rw [map_mul, map_mul, Module.End.mul_apply, hb, ha, mul_smul]
    | smul c a ha =>
      rw [hφr, map_smul, LinearMap.smul_apply, ha, algebraMap_smul]
      exact (TensorProduct.tmul_smul c r (a • b)).symm.trans
        (congrArg (r ⊗ₜ[R] ·) (smul_assoc c a b).symm)
  refine LeftInverse.injective
    (g := fun b => extendedAction q' (CrossedProduct R q) hq b (1 ⊗ₜ 1)) fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r a =>
    simp only [LinearMap.liftBaseChange_tmul, hψ, map_smul, LinearMap.smul_apply, key]
    rw [smul_eq_mul, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- **Extension of coefficients after localisation.** Let the coefficients `S` extend `R`, and let
`N'` be the extension of a module `N` free over the Laurent polynomials in `X`.  The extensions of
`D_q` and of the localised module embed in the localisations over `S`, where all nonzero polynomials
with coefficients in `S` are inverted; the deformed algebras lie in the extension of `D_q`. -/
theorem exists_embedding_extended_localization {N N' : Type*} [AddCommGroup N] [Module R N]
    [Module (CrossedProduct R q) N] [IsScalarTower R (CrossedProduct R q) N] [AddCommGroup N']
    [Module S N'] [Module R N'] [IsScalarTower R S N'] [Module (CrossedProduct S q') N']
    [IsScalarTower S (CrossedProduct S q') N'] {ψ : N →ₗ[R] N'}
    (hψ : IsCoefficientExtension (q := q) q' ψ) (hN : IsFreeOverX q N)
    (hRS : Injective (algebraMap R S)) :
    ∃ (Θ : S ⊗[R] DifferenceAlgebra R q →ₐ[S] DifferenceAlgebra S q')
      (ι : S ⊗[R] OreLocalization (polynomialsInX q) N →ₗ[S]
        OreLocalization (polynomialsInX q') N'),
      Injective Θ ∧ Injective ι ∧
      Θ (1 ⊗ₜ toDifferenceAlgebra q (X q)) = toDifferenceAlgebra q' (X q') ∧
      Θ (1 ⊗ₜ toDifferenceAlgebra q (Y q)) = toDifferenceAlgebra q' (Y q') ∧
      Θ (1 ⊗ₜ toDifferenceAlgebra q (s q)) = toDifferenceAlgebra q' (s q') ∧
      (∀ x, ι (1 ⊗ₜ localizationMap q N x) = localizationMap q' N' (ψ x)) ∧
      (∀ r r' u x, ι ((r * r') ⊗ₜ (u • x)) = Θ (r ⊗ₜ u) • ι (r' ⊗ₜ x)) ∧
      ∀ t₁ t₂, deformedAlgebra q' t₁ t₂ ≤ Θ.range := by
  obtain ⟨φ, hφr, hφe, hφs⟩ := exists_crossedProduct_extension hψ.2.2.2.2.symm
  obtain ⟨θ, hθ, hθf⟩ := exists_differenceAlgebra_extension hφr hφe hRS
  have hψi : Injective (ψ.liftBaseChange S) := by
    have e : ψ.liftBaseChange S = hψ.1.equiv.toLinearMap :=
      TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring
        (LinearMap.ext fun x => by simp [IsBaseChange.equiv_tmul]))
    rw [e]
    exact hψ.1.equiv.injective
  obtain ⟨ι, hι, hιψ, hιu⟩ := exists_localized_extension hθ hφr
    (map_smul_of_isCoefficientExtension hφr hφe hφs hψ) hψi (localizationMap_injective
      (isFreeOverX_of_isCoefficientExtension hψ hN))
  let _ : Algebra R (DifferenceAlgebra S q') := Algebra.compHom _ (algebraMap R S)
  have : IsScalarTower R S (DifferenceAlgebra S q') := ⟨fun r s x =>
    (congrArg (· • x) (Algebra.smul_def r s)).trans (mul_smul (algebraMap R S r) s x)⟩
  have hθr (r : R) : θ (algebraMap R _ r) = algebraMap S _ (algebraMap R S r) := by
    rw [← (toDifferenceAlgebra q).commutes, Algebra.algebraMap_eq_smul_one, hθ, hφr, map_one,
      ← Algebra.algebraMap_eq_smul_one, (toDifferenceAlgebra q').commutes]
  let Θ : S ⊗[R] DifferenceAlgebra R q →ₐ[S] DifferenceAlgebra S q' :=
    Algebra.TensorProduct.lift (Algebra.ofId S _) { θ with commutes' := hθr }
      fun r u => Algebra.commutes r _
  have hΘ (r u) : Θ (r ⊗ₜ u) = r • θ u :=
    (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (Algebra.smul_def r (θ u)).symm
  refine ⟨Θ, ι, ?_, hι, ?_, ?_, ?_, hιψ, fun r r' u x => ?_, fun t₁ t₂ => ?_⟩
  · let _ : Module R (CrossedProduct S q') := Module.compHom _ (algebraMap R S)
    have : IsScalarTower R S (CrossedProduct S q') := ⟨fun r s x =>
      (congrArg (· • x) (Algebra.smul_def r s)).trans (mul_smul (algebraMap R S r) s x)⟩
    let φ' : CrossedProduct R q →ₗ[R] CrossedProduct S q' :=
      { toFun := φ, map_add' := map_add φ, map_smul' := hφr }
    obtain ⟨κ, hκ, hκφ, hκu⟩ := exists_localized_extension (N := CrossedProduct R q)
      (N' := CrossedProduct S q') hθ hφr (ψ := φ') (map_mul φ)
      (injective_liftBaseChange_crossedProduct hφr hφe hψ.2.2.2.2.symm hφs fun _ => rfl)
      (injective_toDifferenceAlgebra q')
    have e (z) : Θ z = κ z := by
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | tmul r u =>
        have h1 : κ (1 ⊗ₜ 1) = 1 := by
          have h := hκφ 1
          rwa [show φ' 1 = 1 from map_one φ,
            show localizationMap q (CrossedProduct R q) 1 = 1 from OreLocalization.one_def.symm,
            show localizationMap q' (CrossedProduct S q') 1 = 1 from
              OreLocalization.one_def.symm] at h
        have h2 : r ⊗ₜ[R] u = r • (1 : S) ⊗ₜ[R] (u • (1 : DifferenceAlgebra R q)) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_eq_mul, mul_one]
        rw [hΘ, h2, map_smul, hκu, h1, smul_eq_mul, mul_one]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    exact fun x y h => hκ (by rwa [e, e] at h)
  · rw [hΘ, one_smul, hθ, X, hφe]
    rfl
  · rw [hΘ, one_smul, hθ, Y, hφe]
    rfl
  · rw [hΘ, one_smul, hθ, hφs]
  · have e : r * r' = r • r' := rfl
    rw [hιu, hΘ, e, ← TensorProduct.smul_tmul', map_smul, ← smul_comm r (θ u), smul_assoc]
  · have hmem (a) : toDifferenceAlgebra q' (φ a) ∈ Θ.range :=
      ⟨1 ⊗ₜ toDifferenceAlgebra q a, by
        rw [← hθ]
        exact (hΘ _ _).trans (one_smul _ _)⟩
    have hX (n : ℤ) : toDifferenceAlgebra q' (evalX q' (T n)) ∈ Θ.range := by
      rw [evalX_T, ← hφe]
      exact hmem _
    have hsY : toDifferenceAlgebra q' (s q' * Y q') ∈ Θ.range := by
      rw [Y, ← hφe, ← hφs, ← map_mul]
      exact hmem _
    have hover : overPolynomial q' (((q'⁻¹ : Sˣ) : S) • T (-1) - (q' : S) • T 1)
        (operatorDenominator_ne_zero q') ∈ Θ.range := by
      refine ⟨1 ⊗ₜ overPolynomial q _ (operatorDenominator_ne_zero q),
        (hΘ _ _).trans ((one_smul _ _).trans ((hθf _ _).trans ?_))⟩
      have hq : algebraMap R S ((q⁻¹ : Rˣ) : R) = ((q'⁻¹ : Sˣ) : S) := by
        simpa using! (coe_zpow_eq hψ.2.2.2.2.symm (-1)).symm
      congr 1
      rw [operatorDenominator, map_sub, smul_eq_C_mul, smul_eq_C_mul, ← single_eq_C_mul_T,
        ← single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.mapRingHom_single,
        hq, hψ.2.2.2.2, single_eq_C_mul_T, single_eq_C_mul_T, smul_eq_C_mul, smul_eq_C_mul]
    rw [deformedAlgebra_eq_adjoin, Algebra.adjoin_le_iff]
    rintro _ (rfl | rfl | rfl | rfl)
    · exact (show φ (X q) = X q' from hφe (1, 0)) ▸ hmem (X q)
    · exact (show φ (Xinv q) = Xinv q' from hφe (-1, 0)) ▸ hmem (Xinv q)
    · exact hφs ▸ hmem (s q)
    · refine sub_mem (Subalgebra.smul_mem _ hsY _) (mul_mem (mul_mem ?_ hover)
        (sub_mem (one_mem _) hsY))
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
      exact add_mem (Subalgebra.smul_mem _ (hX 1) _) (Subalgebra.smul_mem _ (hX 0) _)

end Localization

end Checks
