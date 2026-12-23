/-
Translations and infinitesimal translations of the algebra of quantum observables.
-/
import Canon.Lemmas.FieldTheory.AlgebraOfElementsHom
import Canon.Lemmas.FieldTheory.BV.Quantum.Translation.Leibniz
import Canon.Lemmas.FurtherTheory.FieldTheory.QuantumObservables.Deformation
import Canon.Lemmas.FurtherNotions.CompletedDescent.Elements

/-!
# Translations of the algebra of quantum observables

For a quantisation that does not change under translations the translates of observables give chain
maps between the values of the algebra of observables on an open and on its translate, and the
derivatives along the axes form derivations of this algebra.

## Main definitions

* `BVTheory.Quantisation.IsTranslationInvariant.translate`: the chain maps.
* `BVTheory.Quantisation.IsTranslationInvariant.deriv`: the derivations.
-/

open scoped Manifold ContDiff Topology
open TopologicalSpace Set PrefactorizationAlgebra

noncomputable section

namespace BVTheory

namespace QuantumSeries.IsAxisDeriv

variable {n : ℕ} {T : ClassicalTheory n (EuclideanSpace ℝ (Fin n))} {G : GaugeFixing T}
  {Φ : Parametrix G} {i : Fin n} {O O' A A' : QuantumSeries G}

theorem add (h : IsAxisDeriv Φ i O A) (h' : IsAxisDeriv Φ i O' A') :
    IsAxisDeriv Φ i (O + O') (A + A') := fun j =>
  (congrArg₂ (· + ·) (h j) (h' j)).trans (map_add (derivJet i) _ _).symm

theorem smul (c : PowerSeries ℝ) (h : IsAxisDeriv Φ i O A) :
    IsAxisDeriv Φ i (c • O) (c • A) := fun j => by
  have e : ∀ Q : QuantumSeries G, (c • Q).family Φ j = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal j,
      PowerSeries.coeff q.1 c • Q.family Φ q.2 := fun Q => rfl
  rw [e, e, map_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [map_smul, h q.2]

end QuantumSeries.IsAxisDeriv

namespace Quantisation.IsTranslationInvariant

variable {n : ℕ} {T : ClassicalTheory n (EuclideanSpace ℝ (Fin n))} {G : GaugeFixing T}
  {I : Quantisation G} {hG : G.IsTranslationInvariant} (hI : I.IsTranslationInvariant hG)
  {Φ₁ : Parametrix G} (hΦ : ∀ x, hG.translate x Φ₁ = Φ₁)
  {F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) (EuclideanSpace ℝ (Fin n))}
  {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
  {mul : QuantumSeries G → QuantumSeries G → QuantumSeries G}
  {d : QuantumSeries G → QuantumSeries G} (hF : I.IsObservablesAlgebra F e mul d)

include hI hF

/-- Translations commute with the differential. -/
theorem differential_translate (x : EuclideanSpace ℝ (Fin n)) {U : Opens (EuclideanSpace ℝ (Fin n))}
    {p : ℤ} {O : QuantumSeries G} (hO : I.IsObservable U p O.family) :
    d (QuantumSeries.translate hG x O) = QuantumSeries.translate hG x (d O) := by
  have hO' : I.IsObservable (translateOpens x U) p (QuantumSeries.translate hG x O).family :=
    hI.isObservable_translate x hO
  exact I.differential_unique exists_isRegularisedKernel (hF.d_mem hO')
    (hI.isObservable_translate x (hF.d_mem hO)) (hF.isObservableOperations.1 _ p _ hO')
    (hI.isObservableDifferential_translate x (hF.isObservableOperations.1 U p O hO))

/-- The translation from the observables of an open to those of its translate. -/
def translate {x : EuclideanSpace ℝ (Fin n)} {U V : Opens (EuclideanSpace ℝ (Fin n))}
    (h : translateOpens x U = V) : F.obj U ⟶ F.obj V :=
  IsAlgebraOfElements.hom hF.toIsAlgebraOfElements (QuantumSeries.translate hG x)
    (fun _ _ hO => h ▸ hI.isObservable_translate x hO)
    fun _ _ hO => (differential_translate hI hF x hO).symm

theorem translate_apply {x : EuclideanSpace ℝ (Fin n)} {U V : Opens (EuclideanSpace ℝ (Fin n))}
    (h : translateOpens x U = V) (p : ℤ) (a : (F.obj U).X p) :
    e V p ((hI.translate hF h).f p a) = QuantumSeries.translate hG x (e U p a) :=
  IsAlgebraOfElements.hom_apply hF.toIsAlgebraOfElements _ _ _ p a

include hΦ in
/-- Derivatives along the axes commute with the differential. -/
theorem isAxisDeriv_differential {i : Fin n} {p : ℤ} {O A : QuantumSeries G}
    (hO : I.IsObservable univ p O.family) (hA : I.IsObservable univ p A.family)
    (h : QuantumSeries.IsAxisDeriv Φ₁ i O A) : QuantumSeries.IsAxisDeriv Φ₁ i (d O) (d A) := by
  obtain ⟨hwithin, hex⟩ := (StatementNotions.QuantumObservables.exists_parametrices G).2
  have hP := fun Φ Ψ : Parametrix G => (hex Φ Ψ).1
  have hmem : ∀ {q : ℤ} {Q : QuantumSeries G}, I.IsObservable univ q Q.family →
      I.IsObservable univ (q + 1) (d Q).family := fun hQ => hF.d_mem (U := ⊤) hQ
  obtain ⟨B, hB, hd⟩ := exists_isAxisDeriv (hG := hG) (Φ₁ := Φ₁) (hmem hO) i
  suffices B = d A from this ▸ hd
  refine I.eq_of_forall_testKernel hB (hmem hA) fun Φ j m w hw => ?_
  have hφ : (fun Q : QuantumSeries G => d Q (j, m) Φ w) ∈ I.observablesDual univ p := by
    refine ⟨fun Q hQ Q' hQ' => ?_, fun c Q hQ => ?_, fun S hS hb => ?_⟩
    · exact congrArg (fun R : QuantumSeries G => R (j, m) Φ w) (hF.d_add (U := ⊤) hQ hQ')
    · have hc : c • Q = PowerSeries.C c • Q := by
        funext a Φ s
        rw [QuantumSeries.smul_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
        rfl
      rw [hc]
      refine (congrArg (fun R : QuantumSeries G => R (j, m) Φ w) (hF.d_smul (U := ⊤) _ hQ)).trans ?_
      refine (QuantumSeries.smul_apply _ _ _ _ _).trans ?_
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    · have h1 := I.isScalarlyBoundedMap_differentialOf hP hwithin
        (fun U _ _ => I.exists_observableDifferential U.isOpen) ⊤ p S hS
        ((I.isScalarlyBounded_eval_iff_isBoundedObservables hP hwithin isOpen_univ hS).2 hb)
      have heq : ∀ Q ∈ S, I.differentialOf Q = d Q := fun Q hQ =>
        hF.differentialOf_eq (U := ⊤) (hS hQ)
      rw [image_congr heq] at h1
      obtain ⟨c, hc⟩ := ((I.isScalarlyBounded_eval_iff_isBoundedObservables (p := p + 1) hP hwithin
        isOpen_univ (by
          rintro _ ⟨Q, hQ, rfl⟩
          exact hmem (hS hQ))).1 h1).1 (j, m) Φ w hw
      exact ⟨c, fun Q hQ => hc _ ⟨Q, hQ, rfl⟩⟩
  have hρ : ContDiff ℝ ∞ fun r : ℝ =>
      r • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n)) := by fun_prop
  have h1 := hasDerivAt_dual_translate hI hΦ hO isOpen_univ hA h hρ (fun _ _ _ => trivial)
    (hasDerivAt_smul_single i 0) hφ
  simp only [differential_translate hI hF _ (U := ⊤) hO, zero_smul,
    QuantumSeries.translate_zero] at h1
  exact (hasDerivAt_translate hI hΦ (hmem hO) hB hd (j, m) Φ hw).unique h1

include hΦ in
/-- The derivative of an element along an axis. -/
theorem existsUnique_deriv (i : Fin n) (U : Opens (EuclideanSpace ℝ (Fin n))) {p q : ℤ}
    (h : p + 0 = q) (a : (F.obj U).X p) :
    ∃! b : (F.obj U).X q, QuantumSeries.IsAxisDeriv Φ₁ i (e U p a) (e U q b) := by
  obtain rfl : p = q := (add_zero p).symm.trans h
  have huniv : ∀ b : (F.obj U).X p, I.IsObservable univ p (e U p b).family := fun b =>
    (hF.apply_mem U p b).mono isOpen_univ (subset_univ _)
  obtain ⟨A, hA, hd⟩ := exists_isAxisDeriv (hG := hG) (Φ₁ := Φ₁) (huniv a) i
  obtain ⟨b, rfl⟩ := (hF.range_eq U p).symm.subset
    (isObservable_of_isAxisDeriv hI hΦ (hF.apply_mem U p a) hA hd)
  exact ⟨b, hd, fun b' hb' => hF.injective U p ((I.bijOn_family Φ₁).injOn (huniv b') (huniv b)
    (funext fun j => (hb' j).trans (hd j).symm))⟩

include hΦ in
/-- Elements with the same derivative are equal. -/
theorem eq_of_isAxisDeriv {i : Fin n} {U : Opens (EuclideanSpace ℝ (Fin n))} {p q : ℤ}
    (h : p + 0 = q) {a : (F.obj U).X p} {b b' : (F.obj U).X q}
    (hb : QuantumSeries.IsAxisDeriv Φ₁ i (e U p a) (e U q b))
    (hb' : QuantumSeries.IsAxisDeriv Φ₁ i (e U p a) (e U q b')) : b = b' :=
  (existsUnique_deriv hI hΦ hF i U h a).unique hb hb'

/-- The infinitesimal translations of the algebra of observables. -/
def deriv (i : Fin n) : F.Derivation 0 where
  app U p q h := IsLinearMap.mk' (fun a => (existsUnique_deriv hI hΦ hF i U h a).choose)
    ⟨fun a b => eq_of_isAxisDeriv hI hΦ hF h (existsUnique_deriv hI hΦ hF i U h _).choose_spec.1 (by
        rw [map_add, map_add]
        exact (existsUnique_deriv hI hΦ hF i U h a).choose_spec.1.add
          (existsUnique_deriv hI hΦ hF i U h b).choose_spec.1),
      fun c a => eq_of_isAxisDeriv hI hΦ hF h
        (existsUnique_deriv hI hΦ hF i U h _).choose_spec.1 (by
        rw [map_smul, map_smul]
        exact (existsUnique_deriv hI hΦ hF i U h a).choose_spec.1.smul c)⟩
  app_extend {U V} hUV p q h a :=
    eq_of_isAxisDeriv hI hΦ hF h (existsUnique_deriv hI hΦ hF i V h _).choose_spec.1 (by
      rw [hF.map_extend, hF.map_extend]
      exact (existsUnique_deriv hI hΦ hF i U h a).choose_spec.1)
  app_mul {U V W} hU hV hd {p q r s} hr hs a b :=
    eq_of_isAxisDeriv hI hΦ hF hs (existsUnique_deriv hI hΦ hF i W hs _).choose_spec.1 (by
      have hmem : ∀ {U : Opens (EuclideanSpace ℝ (Fin n))} {p p' : ℤ} (_ : p' = p)
          (x : (F.obj U).X p'), I.IsObservable U p (e U p' x).family := by
        rintro U p _ rfl x
        exact hF.apply_mem U _ x
      have huniv : ∀ {p : ℤ} (_ : p = r) (x : (F.obj W).X p),
          I.IsObservable univ r (e W p x).family := fun hp x =>
        (hmem hp x).mono isOpen_univ (subset_univ _)
      have hUV : Disjoint (U : Set (EuclideanSpace ℝ (Fin n))) V := by
        rwa [← Opens.coe_disjoint] at hd
      have hprod : ∀ {p q r : ℤ} (hr : p + q = r) (x : (F.obj U).X p) (y : (F.obj V).X q),
          I.IsObservableProduct (e U p x).family (e V q y).family
            (e W r (F.mul hU hV hd hr x y)).family := fun hr x y => by
        rw [hF.map_mul]
        exact hF.isObservableOperations.2 U V hd _ _ _ (hmem rfl x) _ (hmem rfl y)
      have hr' : s = r := hs.symm.trans (add_zero r)
      rw [zero_mul, Int.negOnePow_zero, one_smul, map_add]
      exact isAxisDeriv_product hI hΦ U.isOpen V.isOpen hUV (hmem rfl a) (hmem (add_zero p) _)
        (existsUnique_deriv hI hΦ hF i U rfl a).choose_spec.1 (hmem rfl b) (hmem (add_zero q) _)
        (existsUnique_deriv hI hΦ hF i V rfl b).choose_spec.1 (huniv rfl _) (huniv hr' _)
        (huniv hr' _) (hprod _ _ _) (hprod _ _ _) (hprod _ _ _))

theorem deriv_apply (i : Fin n) (U : Opens (EuclideanSpace ℝ (Fin n))) {p q : ℤ} (h : p + 0 = q)
    (a : (F.obj U).X p) :
    QuantumSeries.IsAxisDeriv Φ₁ i (e U p a) (e U q ((deriv hI hΦ hF i).app U h a)) :=
  (existsUnique_deriv hI hΦ hF i U h a).choose_spec.1

end Quantisation.IsTranslationInvariant

end BVTheory
