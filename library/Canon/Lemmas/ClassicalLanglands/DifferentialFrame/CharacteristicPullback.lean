/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CharacteristicPrimes
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.SmoothSupport

/-!
# Characteristic varieties of inverse images of modules that need not be finitely generated

Along a smooth map the covectors in the characteristic variety of an inverse image are the
pullbacks of those of the module. A finitely generated submodule of the inverse image lies in the
inverse image of one of the module, so this follows from the case of good filtrations.

## Main definition

* `DifferentialFrame.IsCharacteristic`: covectors with values in a domain.

## Main results

* `DifferentialFrame.mem_characteristicPrimes_pullback_iff`: in terms of primes.
* `DifferentialFrame.isCharacteristic_pullback_iff`: in terms of covectors.
-/

noncomputable section

open MvPolynomial TensorProduct

universe u

namespace DifferentialFrame

variable {R B : Type u} {D E M N : Type*} [CommRing R] [CommRing B] [Ring D] [Ring E]
  [AddCommGroup M] [Module D M] [AddCommGroup N] [Module E N] {n m : ℕ}
  {Φ : DifferentialFrame R D n} {Ψ : DifferentialFrame B E m} {c : Fin m → Fin n → B}

/-- The points of the characteristic variety of a module with a good filtration are the primes
over the annihilator of its graded module. -/
theorem Filtration.IsGood.mem_support_iff {G : Φ.Filtration M} (hG : G.IsGood)
    (P : PrimeSpectrum (MvPolynomial (Fin n) R)) :
    P ∈ Module.support (MvPolynomial (Fin n) R) G.Gr ↔
      Module.annihilator (MvPolynomial (Fin n) R) G.Gr ≤ P.asIdeal := by
  have : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  rw [Module.support_eq_zeroLocus]
  rfl

/-- The submodule of the inverse image which a submodule generates. -/
def pullbackSubmodule {ℓ : M →+ N}
    (hop : ∀ i x, Ψ.op i • ℓ x = ∑ l, Ψ.coeff (c i l) • ℓ (Φ.op l • x)) (S : Submodule D M) :
    Submodule E N where
  __ := pullbackSpan Ψ ℓ S.toAddSubgroup
  smul_mem' P y hy := by
    obtain ⟨s, rfl⟩ := Ψ.nf.surjective P
    induction s using MvPolynomial.induction_on generalizing y with
    | C b => rw [nf_C]; exact coeff_mul_smul_mem_pullbackSpan b hy
    | add p q hp hq => rw [map_add, add_smul]; exact AddSubgroup.add_mem _ (hp y hy) (hq y hy)
    | mul_X p i hp =>
      rw [nf_mul_X, mul_smul]
      refine hp _ ?_
      change Ψ.op i • y ∈ pullbackSpan Ψ ℓ S.toAddSubgroup
      induction hy using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨⟨b, x⟩, ⟨-, hx⟩, rfl⟩ := hz
        rw [← mul_smul, Ψ.op_coeff, add_smul, mul_smul, hop, Finset.smul_sum]
        refine add_mem (sum_mem fun l _ => ?_) (coeff_smul_mem_pullbackSpan _ hx)
        rw [← mul_smul, ← map_mul]
        exact coeff_smul_mem_pullbackSpan _ (S.smul_mem _ hx)
      | zero => rw [smul_zero]; exact zero_mem _
      | add p q _ _ hp hq => rw [smul_add]; exact add_mem hp hq
      | neg p _ hp => rw [smul_neg]; exact neg_mem hp

variable [Module R M] [Module R N] [Module B N] [Algebra R B] [IsScalarTower R B N]

/-- The inverse image of a submodule is the submodule that it generates in the inverse image. -/
theorem exists_isGood_pullbackSubmodule [Module.Flat R B]
    (hM : ∀ (r : R) (x : M), r • x = Φ.coeff r • x)
    (hN : ∀ (b : B) (y : N), b • y = Ψ.coeff b • y) {ℓ : M →ₗ[R] N} (hℓ : IsBaseChange B ℓ)
    (hop : ∀ i x, Ψ.op i • ℓ.toAddMonoidHom x =
      ∑ l, Ψ.coeff (c i l) • ℓ.toAddMonoidHom (Φ.op l • x))
    {a : Fin n → Fin m → B} (hac : ∀ l l', ∑ i, a l i * c i l' = if l = l' then 1 else 0)
    (S : Submodule D M) {G : Φ.Filtration S} (hG : G.IsGood) :
    ∃ H : Ψ.Filtration (pullbackSubmodule hop S), H.IsGood ∧
      ∀ P : PrimeSpectrum (MvPolynomial (Fin m) B),
        P ∈ Module.support (MvPolynomial (Fin m) B) H.Gr ↔
          (∀ v : Fin m → B, (∀ l, ∑ i, v i * c i l = 0) → ∑ i, C (v i) * X i ∈ P.asIdeal) ∧
            PrimeSpectrum.comap (Filtration.symbolPullback a) P ∈
              Module.support (MvPolynomial (Fin n) R) G.Gr := by
  let T := pullbackSubmodule hop S
  let _ : Module R S := Module.compHom S Φ.coeff
  let _ : Module B T := Module.compHom T Ψ.coeff
  let _ : Module R T := Module.compHom T (algebraMap R B)
  have : IsScalarTower R B T := ⟨fun r b y => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  have hR : ∀ (r : R) (x : S), r • x = Φ.coeff r • x := fun _ _ => rfl
  have hB : ∀ (b : B) (y : T), b • y = Ψ.coeff b • y := fun _ _ => rfl
  have hRB : ∀ (r : R) (y : T), r • y = Ψ.coeff (algebraMap R B r) • y := fun _ _ => rfl
  have hmem : ∀ x : S, ℓ x ∈ T := fun x => by
    have h := coeff_smul_mem_pullbackSpan (Ψ := Ψ) (ℓ := ℓ.toAddMonoidHom) (1 : B)
      (s := S.toAddSubgroup) x.2
    rw [map_one, one_smul] at h
    exact h
  let j : S →ₗ[R] M :=
    { toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun r x => (hM r x).symm }
  let j' : T →ₗ[B] N :=
    { toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun b y => (hN b y).symm }
  let ℓ₀ : S →ₗ[R] T :=
    { toFun := fun x => ⟨ℓ x, hmem x⟩
      map_add' := fun x y => Subtype.ext (map_add ℓ (x : M) y)
      map_smul' := fun r x => Subtype.ext <| by
        show ℓ (Φ.coeff r • (x : M)) = Ψ.coeff (algebraMap R B r) • ℓ x
        rw [← hM, ← hN, map_smul, algebraMap_smul] }
  have hgen : AddSubgroup.closure
      (Set.range fun p : B × S => Ψ.coeff p.1 • ℓ₀.toAddMonoidHom p.2) = ⊤ := by
    refine eq_top_iff.2 fun ⟨y, hy⟩ _ => ?_
    induction hy using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨⟨b, x⟩, ⟨-, hx⟩, rfl⟩ := hz
      exact AddSubgroup.subset_closure ⟨(b, ⟨x, hx⟩), rfl⟩
    | zero => exact zero_mem _
    | add p q hp hq h1 h2 => exact add_mem (h1 trivial) (h2 trivial)
    | neg p hp h1 => exact neg_mem (h1 trivial)
  let e : B ⊗[R] S →ₗ[B] T := (TensorProduct.isBaseChange R S B).lift ℓ₀
  have he : ∀ x, e (1 ⊗ₜ x) = ℓ₀ x := (TensorProduct.isBaseChange R S B).lift_eq ℓ₀
  have hinj : Function.Injective e := by
    have h : j' ∘ₗ e = hℓ.equiv.toLinearMap ∘ₗ j.baseChange B :=
      TensorProduct.AlgebraTensorModule.curry_injective <| by
        ext x
        simp only [TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.coe_restrictScalars,
          TensorProduct.curry_apply, LinearMap.comp_apply, he, LinearMap.baseChange_tmul]
        exact (hℓ.equiv_tmul 1 (x : M)).trans (one_smul B _) |>.symm
    refine Function.Injective.of_comp (f := j') ?_
    rw [← LinearMap.coe_comp, h, LinearMap.coe_comp]
    exact hℓ.equiv.injective.comp (Module.Flat.lTensor_preserves_injective_linearMap j
      Subtype.val_injective)
  have hsurj : Function.Surjective e := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro y _
    have hy := hgen.ge (AddSubgroup.mem_top y)
    induction hy using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨⟨b, x⟩, rfl⟩ := hz
      exact ⟨b • 1 ⊗ₜ x, by rw [map_smul, he]; rfl⟩
    | zero => exact zero_mem _
    | add p q _ _ h1 h2 => exact add_mem (h1 trivial) (h2 trivial)
    | neg p _ h1 => exact neg_mem (h1 trivial)
  have hb : IsBaseChange B ℓ₀ := .of_equiv (LinearEquiv.ofBijective e ⟨hinj, hsurj⟩) he
  have hop₀ : ∀ i x, Ψ.op i • ℓ₀.toAddMonoidHom x =
      ∑ l, Ψ.coeff (c i l) • ℓ₀.toAddMonoidHom (Φ.op l • x) := fun i x =>
    Subtype.ext <| (hop i x).trans (by
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl)
  exact ⟨G.pullback hop₀ hgen, hG.pullback (fun r x => (map_smul ℓ₀ r x :)) hop₀ hgen hac,
    G.mem_support_pullback_iff hR hB hb hop₀ hgen hac hG⟩

/-- **The characteristic variety of an inverse image along a smooth map**, for modules that need
not be finitely generated. -/
theorem mem_characteristicPrimes_pullback_iff [IsNoetherianRing B] [Module.Flat R B]
    (hM : ∀ (r : R) (x : M), r • x = Φ.coeff r • x)
    (hN : ∀ (b : B) (y : N), b • y = Ψ.coeff b • y) {ℓ : M →ₗ[R] N} (hℓ : IsBaseChange B ℓ)
    (hop : ∀ i x, Ψ.op i • ℓ.toAddMonoidHom x =
      ∑ l, Ψ.coeff (c i l) • ℓ.toAddMonoidHom (Φ.op l • x))
    {a : Fin n → Fin m → B} (hac : ∀ l l', ∑ i, a l i * c i l' = if l = l' then 1 else 0)
    (P : PrimeSpectrum (MvPolynomial (Fin m) B)) :
    P ∈ Ψ.characteristicPrimes N ↔
      (∀ v : Fin m → B, (∀ l, ∑ i, v i * c i l = 0) → ∑ i, C (v i) * X i ∈ P.asIdeal) ∧
        PrimeSpectrum.comap (Filtration.symbolPullback a) P ∈ Φ.characteristicPrimes M := by
  constructor
  · rintro ⟨L, G, hG, hP⟩
    have hy : ∀ y : N, ∃ S : Submodule D M, S.FG ∧ y ∈ pullbackSubmodule hop S := by
      intro y
      induction y using hℓ.inductionOn with
      | zero => exact ⟨⊥, Submodule.fg_bot, zero_mem _⟩
      | tmul x =>
        refine ⟨Submodule.span D {x}, Submodule.fg_span_singleton x, ?_⟩
        have h := coeff_smul_mem_pullbackSpan (Ψ := Ψ) (ℓ := ℓ.toAddMonoidHom) (1 : B)
          (s := (Submodule.span D {x}).toAddSubgroup) (Submodule.mem_span_singleton_self x)
        rw [map_one, one_smul] at h
        exact h
      | smul b y hy =>
        obtain ⟨S, hS, hyS⟩ := hy
        exact ⟨S, hS, hN b y ▸ Submodule.smul_mem _ _ hyS⟩
      | add y z hy hz =>
        obtain ⟨S, hS, hyS⟩ := hy
        obtain ⟨T, hT, hzT⟩ := hz
        exact ⟨S ⊔ T, hS.sup hT, add_mem (pullbackSpan_mono (le_sup_left (a := S)) hyS)
          (pullbackSpan_mono (le_sup_right (a := S)) hzT)⟩
    choose S hS hyS using hy
    obtain ⟨t, ht⟩ := Module.Finite.iff_fg.1 hG.finite
    have hle : L ≤ pullbackSubmodule hop (t.sup S) := by
      rw [← ht, Submodule.span_le]
      exact fun y hy => pullbackSpan_mono (Finset.le_sup (f := S) hy) (hyS y)
    have : Module.Finite D ↥(t.sup S) :=
      Module.Finite.iff_fg.2 (Submodule.fg_finset_sup t S fun y _ => hS y)
    obtain ⟨G', hG'⟩ := exists_isGood Φ ↥(t.sup S)
    obtain ⟨H, hH, h⟩ := exists_isGood_pullbackSubmodule hM hN hℓ hop hac _ hG'
    have h1 : P ∈ Ψ.characteristicPrimes (pullbackSubmodule hop (t.sup S)) :=
      characteristicPrimes_subset_of_injective (Submodule.inclusion hle)
        (Submodule.inclusion_injective hle) (hG.characteristicPrimes_eq ▸ hP)
    rw [hH.characteristicPrimes_eq] at h1
    obtain ⟨h2, h3⟩ := (h P).1 ((hH.mem_support_iff P).2 h1)
    exact ⟨h2, _, G', hG', (hG'.mem_support_iff _).1 h3⟩
  · rintro ⟨hv, S, G, hG, hP⟩
    obtain ⟨H, hH, h⟩ := exists_isGood_pullbackSubmodule hM hN hℓ hop hac S hG
    exact ⟨_, H, hH, (hH.mem_support_iff P).1 ((h P).2 ⟨hv, (hG.mem_support_iff _).2 hP⟩)⟩

variable (Φ M) in
/-- A covector at a point with values in a domain, given by its values on the fields of the frame,
belongs to the characteristic variety. -/
def IsCharacteristic {K : Type*} [CommRing K] [IsDomain K] (q : R →+* K) (η : Fin n → K) : Prop :=
  PrimeSpectrum.comap (eval₂Hom q η) ⊥ ∈ Φ.characteristicPrimes M

omit [Module R M] [Module R N] [Module B N] [IsScalarTower R B N] in
/-- The condition on primes over the source of a smooth map, for covectors. -/
theorem mem_comap_symbolPullback_iff {a : Fin n → Fin m → B}
    (hac : ∀ l l', ∑ i, a l i * c i l' = if l = l' then 1 else 0)
    {K : Type*} [CommRing K] [IsDomain K] (q : B →+* K) (ζ : Fin m → K) :
    (∀ v : Fin m → B, (∀ l, ∑ i, v i * c i l = 0) → ∑ i, C (v i) * X i ∈
        (PrimeSpectrum.comap (eval₂Hom q ζ) ⊥).asIdeal) ∧
      PrimeSpectrum.comap (Filtration.symbolPullback a) (PrimeSpectrum.comap (eval₂Hom q ζ) ⊥) ∈
        Φ.characteristicPrimes M ↔ ∃ η : Fin n → K, (∀ i, ζ i = ∑ l, q (c i l) * η l) ∧
      Φ.IsCharacteristic M (q.comp (algebraMap R B)) η := by
  have hP : ∀ v : Fin m → B, ∑ i, C (v i) * X i ∈
      (PrimeSpectrum.comap (eval₂Hom q ζ) ⊥).asIdeal ↔ ∑ i, q (v i) * ζ i = 0 := fun v => by
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    simp
  have hcomap : PrimeSpectrum.comap (Filtration.symbolPullback a)
      (PrimeSpectrum.comap (eval₂Hom q ζ) ⊥) = PrimeSpectrum.comap
        (eval₂Hom (q.comp (algebraMap R B)) fun l => ∑ i, q (a l i) * ζ i) ⊥ := by
    rw [← PrimeSpectrum.comap_comp_apply]
    congr 1
    ext <;> simp
  rw [hcomap]
  simp only [hP]
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨_, fun i => ?_, h⟩
    have h1 := hv (fun i' => (if i' = i then 1 else 0) - ∑ l, c i l * a l i') fun l => by
      simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, hac]
    simp only [map_sub, apply_ite q, map_one, map_zero, map_sum, map_mul, sub_mul, ite_mul,
      one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_mul, mul_assoc, sub_eq_zero] at h1
    rw [h1, Finset.sum_comm]
    simp only [Finset.mul_sum]
  · rintro ⟨η, hη, h⟩
    refine ⟨fun v hv => ?_, ?_⟩
    · have h1 : ∑ i, q (v i) * ζ i = ∑ l, q (∑ i, v i * c i l) * η l := by
        simp only [hη, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      simp [h1, hv]
    · have h1 : (fun l => ∑ i, q (a l i) * ζ i) = η := funext fun l => by
        have h2 : ∑ i, q (a l i) * ζ i = ∑ l', q (∑ i, a l i * c i l') * η l' := by
          simp only [hη, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
        simp [h2, hac, apply_ite q]
      exact h1 ▸ h

/-- **The covectors of an inverse image along a smooth map** are the pullbacks of those of the
module. -/
theorem isCharacteristic_pullback_iff [IsNoetherianRing B] [Module.Flat R B]
    (hM : ∀ (r : R) (x : M), r • x = Φ.coeff r • x)
    (hN : ∀ (b : B) (y : N), b • y = Ψ.coeff b • y) {ℓ : M →ₗ[R] N} (hℓ : IsBaseChange B ℓ)
    (hop : ∀ i x, Ψ.op i • ℓ.toAddMonoidHom x =
      ∑ l, Ψ.coeff (c i l) • ℓ.toAddMonoidHom (Φ.op l • x))
    {a : Fin n → Fin m → B} (hac : ∀ l l', ∑ i, a l i * c i l' = if l = l' then 1 else 0)
    {K : Type*} [CommRing K] [IsDomain K] (q : B →+* K) (ζ : Fin m → K) :
    Ψ.IsCharacteristic N q ζ ↔ ∃ η : Fin n → K, (∀ i, ζ i = ∑ l, q (c i l) * η l) ∧
      Φ.IsCharacteristic M (q.comp (algebraMap R B)) η := by
  rw [IsCharacteristic, mem_characteristicPrimes_pullback_iff hM hN hℓ hop hac,
    mem_comap_symbolPullback_iff hac]

end DifferentialFrame
