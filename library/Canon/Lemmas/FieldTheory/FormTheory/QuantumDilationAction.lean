/-
The action of dilations on the quantum observables of a free theory of forms.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Free.Truncation
import Canon.Lemmas.FieldTheory.DerivationCommutator
import Canon.Lemmas.FieldTheory.FormTheory.DilateOperations
import Canon.Lemmas.FieldTheory.FormTheory.SmoothDilates

/-!
# Dilations of quantum observables of forms

The dilations act smoothly on the quantum observables of a free theory of forms on `ℝⁿ`.  The action
is trivial up to homotopy, by the contraction with a radial vector field.

## Main results

* `BVTheory.PairedForms.exists_quantum_dilationAction`: the action.
* `BVTheory.exists_quantisation_translationAction_dilationAction`: quantisations with such actions
  in all dimensions.
-/

open scoped Manifold ContDiff
open FurtherTheory.BVExamples PrefactorizationAlgebra TopologicalSpace Real Set

noncomputable section

namespace BVTheory

namespace PairedForms

variable {n N : ℕ} {X : PairedForms n (Fin N)} {p q : ℤ} {O O' : QuantumSeries X.gaugeFixing}

/-- Dilations keep the parts of low weight. -/
theorem truncate_dilate (hO : X.quantisation.IsObservable univ p O.family) (l : ℝ) (k : ℕ) :
    (X.dilate l O).truncate k = X.dilate l (O.truncate k) := by
  have hO' : X.quantisation.IsObservable univ p (O.truncate k).family :=
    X.gaugeFixing.isObservable_truncate rfl k hO
  have h : X.quantisation.IsObservable univ p ((X.dilate l O).truncate k).family :=
    X.gaugeFixing.isObservable_truncate rfl k (dilate_spec hO l).1
  refine h.ext_of_family_eq (dilate_spec hO' l).1 (Ψ := X.scale 0) (funext₂ fun i m => ?_)
  rw [family_dilate hO']
  show (if 2 * i + m < k then (X.dilate l O).family (X.scale 0) i m else 0) =
    onSmooth fun s => (if 2 * i + m < k then O (i, m) _ else 0) _
  rw [family_dilate hO]
  split_ifs
  · rfl
  · exact funext fun s => (ite_self _).symm

/-- A coefficient of the derivative of the dilates depends on two coefficients. -/
theorem eulerSeries_congr {Y Y' : Series X.fields} {i m : ℕ} (h : Y i m = Y' i m)
    (h' : ∀ j, j + 1 = i → Y j (2 + m) = Y' j (2 + m)) :
    X.eulerSeries Y i m = X.eulerSeries Y' i m := by
  rcases i with _ | i
  · simp only [eulerSeries, hbarShift, h]
  · simp only [eulerSeries, hbarShift, h, h' i rfl]

/-- The derivative of the dilates keeps the parts of low weight. -/
theorem family_truncate_eulerSeries
    (h : O'.family (X.scale 0) = X.eulerSeries (O.family (X.scale 0))) (k : ℕ) :
    (O'.truncate k).family (X.scale 0) = X.eulerSeries ((O.truncate k).family (X.scale 0)) := by
  funext i m
  have h1 (j l : ℕ) : (O.truncate k).family (X.scale 0) j l =
      if 2 * j + l < k then O.family (X.scale 0) j l else 0 := rfl
  show (if 2 * i + m < k then O'.family (X.scale 0) i m else 0) = _
  split_ifs with hk
  · rw [h]
    refine eulerSeries_congr (h1 i m ▸ (if_pos hk).symm) fun j hj => ?_
    rw [h1, if_pos (by omega)]
  · refine Eq.trans ?_ (eulerSeries_congr (Y := 0) (h1 i m ▸ (if_neg hk).symm) fun j hj => ?_)
    · rcases i with _ | i <;> simp [eulerSeries, hbarShift, contract, onSmooth, funext_iff]
    · rw [h1, if_neg (by omega)]
      rfl

variable {F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) (Rn n)}
  {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries X.gaugeFixing}
  {mul : QuantumSeries X.gaugeFixing → QuantumSeries X.gaugeFixing → QuantumSeries X.gaugeFixing}
  {d : QuantumSeries X.gaugeFixing → QuantumSeries X.gaugeFixing}
  (hF : X.quantisation.IsObservablesAlgebra F e mul d) {U V : Opens (Rn n)}
include hF

/-- **The commutator of the contraction with the differential** is the derivative of the dilates. -/
theorem family_commutator (h : p + 0 = q) (a : (F.obj U).X p) :
    (e U q ((radialDerivation hF).commutator.app U h a)).family (X.scale 0) =
      X.eulerSeries ((e U p a).family (X.scale 0)) := by
  obtain rfl : q = p := by omega
  obtain ⟨r, rfl⟩ : ∃ r, r + 1 = q := ⟨q - 1, by omega⟩
  have hY := (isObservable_univ hF a).isClassicalObservable (X.scale 0)
  have h1 : ∀ O O' : QuantumSeries X.gaugeFixing, (O + O').family (X.scale 0) =
    O.family (X.scale 0) + O'.family (X.scale 0) := fun _ _ => rfl
  funext i m w
  rw [Derivation.commutator_app _ U _ (q := r) (by omega) rfl, map_add, h1, hF.map_d,
    family_radialDerivation, hF.map_d]
  show (d _).family (X.scale 0) i m w + X.derivation _ ((d _).family (X.scale 0) i) m w = _
  rw [family_differential hF (hF.apply_mem U r _), family_radialDerivation,
    family_differential hF (hF.apply_mem U _ a)]
  by_cases hw : IsSmoothKernel w
  · rw [X.scaleDifferential_derivation contDiff_neg hY 0 i hw, X.lieDeriv_neg,
      (isFieldOperator_eulerOp (fun _ => rfl) _).neg_sum_applyAt_neg (hY i) hw,
      coderivation_eulerOp (hY i) hw, eulerSeries, onSmooth_apply _ hw]
    rcases i with _ | i
    · rfl
    · simp [shiftSeq, hbarShift, observableContract, onSmooth_apply _ hw]
  · simp [scaleDifferential, derivation, affineDerivation, eulerSeries, onSmooth_of_not _ hw]

/-- **Dilates depend smoothly on the factor**, with the derivative given by the commutator. -/
theorem exists_contDiffOn_dilateHom (a : (F.obj U).X p) {ψ : QuantumSeries X.gaugeFixing → ℝ}
    (hψ : ψ ∈ X.quantisation.observablesDual (V : Set (Rn n)) p) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (dilationDomain U V) ∧ ∀ t (h : t ∈ dilationDomain U V),
      g t = ψ (e V p ((dilateHom hF h).f p a)) ∧
        HasDerivWithinAt g (t⁻¹ * ψ (e V p ((dilateHom hF h).f p
          ((radialDerivation hF).commutator.app U (add_zero p) a)))) (dilationDomain U V) t := by
  obtain ⟨k, hk⟩ := X.gaugeFixing.exists_dual_truncate rfl V.isOpen hψ
  obtain ⟨C, hCU, hC, hO⟩ := X.gaugeFixing.exists_compact_truncate rfl k (hF.apply_mem U p a)
  have hval (b : (F.obj U).X p) {t : ℝ} (h : t ∈ dilationDomain U V) :
      ψ (X.dilate (log t) ((e U p b).truncate k)) = ψ (e V p ((dilateHom hF h).f p b)) := by
    rw [← truncate_dilate (isObservable_univ hF b), ← dilateHom_apply hF h]
    exact hk _ (hF.apply_mem V p _)
  have key {t : ℝ} (h : t ∈ dilationDomain U V) := hasDerivAt_dual_dilate hC hO V.isOpen
    (l₀ := log t) (fun y hy => by rw [exp_log h.1]; exact h.2 y (hCU hy))
    (X.gaugeFixing.isObservable_truncate rfl k (isObservable_univ hF _))
    (family_truncate_eulerSeries (family_commutator hF (add_zero p) a) k) hψ
  refine ⟨fun t => ψ (X.dilate (log t) ((e U p a).truncate k)), fun t h =>
    ((key h).1.comp t (contDiffAt_log.2 h.1.ne')).contDiffWithinAt, fun t h => ⟨hval a h, ?_⟩⟩
  rw [← hval _ h, _root_.mul_comm]
  exact ((key h).2.comp t (hasDerivAt_log h.1.ne')).hasDerivWithinAt

/-- **The dilations act smoothly on the quantum observables, trivially up to homotopy.** -/
theorem exists_quantum_dilationAction : ∃ δ : F.DilationAction fun U p =>
      {φ | ∃ ψ ∈ X.quantisation.observablesDual (U : Set (Rn n)) p, φ = fun a => ψ (e U p a)},
    Nonempty δ.TrivialisingHomotopy := by
  obtain ⟨τ, -⟩ := X.exists_quantum_translationAction hF
  have hη (U : Opens (Rn n)) {p q : ℤ} (h : p + -1 = q) :=
    (X.isScaleDerivation_derivation contDiff_neg X.sum_radial_propagator
      ).isScalarlyBoundedMap_derivation hF X.tendsToZero_scale_neg U h
  have hD {t : ℝ} {U V : Opens (Rn n)} (h : t ∈ dilationDomain U V) {p : ℤ} (a : (F.obj U).X p) :=
    dilateHom_apply hF h a
  let δ : F.DilationAction fun U p =>
      {φ | ∃ ψ ∈ X.quantisation.observablesDual (U : Set (Rn n)) p, φ = fun a => ψ (e U p a)} := {
    isConvenientOn := τ.isConvenientOn
    isScalarlyBoundedMap_d := τ.isScalarlyBoundedMap_d
    isScalarlyBounded_mul := τ.isScalarlyBounded_mul
    dilate := dilateHom hF
    isScalarlyBoundedMap_dilate := fun {t U V} h p B _ hB => by
      rw [hF.isScalarlyBounded_iff] at hB ⊢
      have h1 := isBoundedObservables_dilate V.isOpen (p := p) (by
        rintro _ ⟨a, -, rfl⟩
        exact hF.apply_mem U p a) hB (l := log t) (by rw [exp_log h.1]; exact h.2)
      rw [image_image] at h1 ⊢
      rwa [image_congr fun a _ => hD h a]
    dilate_one := fun {U V} h hUV => HomologicalComplex.hom_ext _ _ fun p =>
      ModuleCat.hom_ext (LinearMap.ext fun a => hF.injective V p ((hD h a).trans (by
        rw [log_one, dilate_zero (isObservable_univ hF a)]
        exact (hF.map_extend hUV p a).symm)))
    dilate_comp := fun {s t U V W} h h' h'' => HomologicalComplex.hom_ext _ _ fun p =>
      ModuleCat.hom_ext (LinearMap.ext fun a => hF.injective W p ((hD h' _).trans
        ((congrArg _ (hD h a)).trans (by
          rw [dilate_dilate (isObservable_univ hF a), ← log_mul h'.1.ne' h.1.ne']
          exact (hD h'' a).symm))))
    dilate_mul := fun {t U V W U' V' W'} hx hy hz hU hV h hU' hV' h' {p q r} hr a b => by
      subst hr
      have ha := hF.apply_mem U p a
      have hb := hF.apply_mem V q b
      have ha' := hD hx a ▸ hF.apply_mem U' p _
      have hb' := hD hy b ▸ hF.apply_mem V' q _
      have huniv {W : Opens (Rn n)} {r : ℤ} {O : QuantumSeries X.gaugeFixing}
          (hO : X.quantisation.IsObservable (W : Set (Rn n)) r O.family) :=
        hO.mono isOpen_univ (subset_univ _)
      refine hF.injective W' _ ?_
      rw [hD, hF.map_mul, hF.map_mul, hD, hD]
      exact dilate_product (Opens.coe_disjoint.2 h) (Opens.coe_disjoint.2 h') ha hb
        (huniv (hF.mul_mem h ha hb)) (huniv (hF.mul_mem h' ha' hb')) ha' hb'
        (hF.isObservableOperations.2 U V h _ _ _ ha _ hb)
        (hF.isObservableOperations.2 U' V' h' _ _ _ ha' _ hb')
    dilate_unit := fun {t} h => by
      have h1 := isObservable_univ hF F.one
      refine hF.injective ⊥ 0 ((hD h _).trans ((dilate_spec h1 _).1.ext_of_family_eq h1
        (Ψ := X.scale 0) (funext fun i => ?_)))
      rw [family_dilate h1, hF.map_one]
      rcases i with _ | i
      · have e (Ψ : Parametrix X.gaugeFixing) :
            (QuantumSeries.one X.gaugeFixing).family Ψ 0 = observableOne X.fields :=
          funext fun m => by rcases m with _ | m <;> rfl
        rw [e, e]
        exact dilateJet_observableOne _
      · exact map_zero _
    deriv := (radialDerivation hF).commutator
    isScalarlyBoundedMap_deriv := fun U p B _ hB ⟨_, ψ, hψ, h⟩ => by
      subst h
      obtain ⟨c, hc⟩ := τ.isScalarlyBoundedMap_d U (p + -1) p _ (subset_univ _)
        (hη U rfl B (subset_univ _) hB) ⟨_, ψ, hψ, rfl⟩
      obtain ⟨c', hc'⟩ := hη U (p := p + 1) (q := p) (by omega) _ (subset_univ _)
        (τ.isScalarlyBoundedMap_d U p (p + 1) B (subset_univ _) hB) ⟨_, ψ, hψ, rfl⟩
      refine ⟨c + c', ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      refine (congrArg _ ?_).trans_le ((abs_add_le _ _).trans (add_le_add
        (hc _ (mem_image_of_mem _ (mem_image_of_mem _ ha)))
        (hc' _ (mem_image_of_mem _ (mem_image_of_mem _ ha)))))
      rw [Derivation.commutator_app _ U _ rfl rfl]
      exact (congrArg ψ (map_add (e U p) _ _)).trans
        (hψ.1 _ (hF.apply_mem U p _) _ (hF.apply_mem U p _))
    deriv_d := (radialDerivation hF).commutator_d
    smooth := fun U V p a φ hφ => by
      obtain ⟨ψ, hψ, rfl⟩ := hφ
      exact exists_contDiffOn_dilateHom hF a hψ }
  refine ⟨δ, ⟨{
    η := radialDerivation hF
    isScalarlyBoundedMap_η := hη
    η_dilate := fun {t U V} ht {p q} h a => by
      have h1 := isObservable_univ hF a
      refine hF.ext_of_family_eq (X.scale 0) (funext fun i => ?_)
      rw [family_radialDerivation, hD, hD, family_dilate (isObservable_univ hF _),
        family_radialDerivation]
      exact (congrArg _ (family_dilate h1 _ _ i)).trans
        (X.derivation_dilateJet (h1.isClassicalObservable _ i) _)
    η_η := fun U {p q r} h h' a => by
      refine hF.ext_of_family_eq (X.scale 0) (funext fun i => ?_)
      rw [family_radialDerivation, family_radialDerivation, map_zero]
      exact self_eq_neg.1 (X.derivation_derivation contDiff_neg contDiff_neg
        ((isObservable_univ hF a).isClassicalObservable _ i))
    η_d := fun U {p q r} h h' a =>
      ((radialDerivation hF).commutator_app U _ h (by omega) a).symm }⟩⟩

end PairedForms

/-- **Quantisations with translations and dilations that are trivial up to homotopy** exist in all
dimensions: the free theory of the action `∫ B dA` for forms `A` and `B`. -/
theorem exists_quantisation_translationAction_dilationAction (n : ℕ) :
    ∃ (T : ClassicalTheory n (Rn n)) (G : GaugeFixing T) (I : Quantisation G),
      0 < T.bundle.size ∧ ∀ (F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) (Rn n))
        (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G)
        (mul : QuantumSeries G → QuantumSeries G → QuantumSeries G)
        (d : QuantumSeries G → QuantumSeries G), I.IsObservablesAlgebra F e mul d →
        (∃ τ : F.TranslationAction fun U p =>
          {φ | ∃ ψ ∈ I.observablesDual (U : Set (Rn n)) p, φ = fun a => ψ (e U p a)},
            Nonempty τ.TrivialisingHomotopy) ∧
        ∃ δ : F.DilationAction fun U p =>
          {φ | ∃ ψ ∈ I.observablesDual (U : Set (Rn n)) p, φ = fun a => ψ (e U p a)},
            Nonempty δ.TrivialisingHomotopy := by
  obtain ⟨ι, _, _, _, ⟨X⟩⟩ := exists_formOperators n
  let Y := X.cotangent.reindex (Fintype.equivFin (ι ⊕ ι)).symm
  exact ⟨Y.theory, Y.gaugeFixing, Y.quantisation, Fintype.card_pos, fun F e mul d hF =>
    ⟨Y.exists_quantum_translationAction hF, PairedForms.exists_quantum_dilationAction hF⟩⟩

end BVTheory
