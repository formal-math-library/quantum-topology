/-
Exponentials of linear functionals of the boundary fields.
-/
import Canon.Lemmas.Manifold.Integral.WedgeNondegenerate
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.ProductIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.TwoFieldValue
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.WedgeTools
import Canon.Lemmas.FieldTheoryResults.BVBFV.PrincipalPart
import Canon.Lemmas.FieldTheoryResults.BVBFV.TestFunctional.FieldTuples
import Canon.Manifold.Orientation.Sphere

/-!
# Exponentials of linear functionals

For a smooth form `γ` the exponential of `∫ γ X`, a linear functional of one boundary field `X`, has
as its part of `k` fields the integral over `N ^ k` of `γ` at each point wedged with the fields.

## Main definitions

* `FieldTheoryResults.BVBFV.TestFunctional.powerForm`: the form `γ` at each of `k` points.
* `FieldTheoryResults.BVBFV.TestFunctional.exponential`: the exponential.
* `FieldTheoryResults.BVBFV.TestFunctional.exponentialForms`: the forms that give its principal parts.

## Main results

* `FieldTheoryResults.BVBFV.TestFunctional.hasPrincipalForms_exponential`: they do.
* `FieldTheoryResults.BVBFV.TestFunctional.configurationIntegral_powerForm`: the integral of the product
  of two such forms.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV QuantisationTheory.BVBFV Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.TestFunctional

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n p k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {aPart : Set N}

/-- A product of smooth forms at single points is smooth on the compactified configurations. -/
theorem isSmoothOnCompactification_wedgeForm {p : Fin k → ℕ}
    {γ : ∀ a, (y : N) → TangentSpace (𝓡 n) y [⋀^Fin (p a)]→L[ℝ] ℝ}
    (hγ : ∀ a, Manifold.IsSmoothForm (𝓡 n) (γ a)) (M : ℕ) :
    IsSmoothOnCompactification fun y => wedgeForm M (fieldFactors γ y) := by
  intro D ε hε hemb hinj
  choose Θ hΘ h using fun a => isSmoothOnCompactification_pointForm a (hγ a) D ε hε hemb hinj
  refine ⟨fun z => wedgeForm M ((List.finRange k).map fun a => (⟨p a, Θ a z⟩ : HomForm _)),
    contDiffOn_univ.1 (contDiffOn_wedgeForm p Θ _ fun a _ => (hΘ a).contDiffOn),
    fun y hy w => ?_⟩
  let A : PowerVector n k →L[ℝ] BlowupSpace D k := (fderiv ℝ blowupMap (ε ∘ y)).comp
    (ContinuousLinearMap.pi fun i =>
      (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin D) from
        mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε (y i)).comp (ContinuousLinearMap.proj i))
  have hl : fieldFactors γ y = ((List.finRange k).map fun a =>
      (⟨p a, Θ a (blowupMap (ε ∘ y))⟩ : HomForm (BlowupSpace D k))).map
        fun a => HomForm.comp a A := by
    rw [fieldFactors, List.ofFn_eq_map, List.map_map]
    exact List.map_congr_left fun a _ => congrArg (Sigma.mk (p a))
      (ContinuousAlternatingMap.ext fun v => h a y hy v)
  rw [wedgeForm_apply, hl, wedgeValue_map_comp]
  exact (wedgeForm_apply _ _).symm

/-- The form `γ` at each of `k` points. -/
def powerForm (γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ) (k : ℕ) : PointForm n N k :=
  (1, ⟨k * p, fun y => wedgeForm (k * p) (fieldFactors (fun _ => γ) y)⟩)

variable (oN : Manifold.Orientation (𝓡 n) N) {γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}

/-- The part of `k` fields of the exponential, as an integral over configurations. -/
def powerTerm (hγ : Manifold.IsSmoothForm (𝓡 n) γ) (k : ℕ) : ConfigurationTerm n N k where
  weight := 1
  points := k
  place := id
  degree := k * p
  kernel := (powerForm γ k).2.2
  isSmooth := isSmoothOnCompactification_wedgeForm (fun _ => hγ) _

open Classical in
/-- The exponential of `∫ γ X` for the boundary field `X` of the representation `b`. -/
def exponential (b : Bool) (hγ : Manifold.IsSmoothForm (𝓡 n) γ) :
    List (boundarySpace n N Unit aPart).Point → LaurentSeries ℂ :=
  ofTuples fun x => if x.2.1 = singleFields (fun _ => b) fun _ => () then
    HahnSeries.C ((powerTerm hγ x.1).value oN x.2.1 x.2.2.1 x.2.2.2) else 0

open Classical in
/-- The orders in `ħ` of the exponential. -/
theorem orderCoefficient_exponential (b : Bool) (hγ : Manifold.IsSmoothForm (𝓡 n) γ)
    (c : Fin k → WordKind Unit) (e : ℤ) :
    orderCoefficient (exponential (aPart := aPart) oN b hγ) [] c e = fun q β =>
      if e = 0 ∧ c = singleFields (fun _ => b) fun _ => () then (powerTerm hγ k).value oN c q β
      else 0 := by
  rw [exponential, orderCoefficient_ofTuples]
  funext q β
  dsimp only
  by_cases h : c = singleFields (fun _ => b) fun _ => ()
  · rw [if_pos h, HahnSeries.C_apply, HahnSeries.coeff_single]
    by_cases he : e = 0
    · rw [if_pos he, if_pos ⟨he, h⟩]
    · rw [if_neg he, if_neg fun h' => he h'.1]
  · rw [if_neg h, if_neg fun h' => h h'.2]
    rfl

open Classical in
/-- The forms that give the principal parts of the exponential. -/
def exponentialForms (b : Bool) (γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ)
    (b' : Fin k → Bool) (e : ℤ) : List (PointForm n N k) :=
  if e = 0 ∧ b' = fun _ => b then [powerForm γ k] else []

/-- **They give its principal parts.** -/
theorem hasPrincipalForms_exponential {b : Bool} (hb : ∀ y, y ∈ bif b then aPart else aPartᶜ)
    (hγ : Manifold.IsSmoothForm (𝓡 n) γ) (b' : Fin k → Bool) (i : Fin k → Unit) (e : ℤ) :
    HasPrincipalForms oN (exponential (aPart := aPart) oN b hγ) b' i e
      (exponentialForms b γ b' e) := by
  classical
  have hv : ∀ (c : Fin k → WordKind Unit) q
      (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
      pointFunctional oN c [powerForm γ k] q β = (powerTerm hγ k).value oN c q β := fun c q β => by
    simp only [pointFunctional, ConfigurationTerm.value, ConfigurationTerm.parameterExponent,
      Finset.filter_gt_eq_Iio, List.map_singleton, List.sum_singleton]
    rfl
  have hF : orderCoefficient (exponential (aPart := aPart) oN b hγ) [] (singleFields b' i) e =
      pointFunctional oN _ (exponentialForms b γ b' e) := by
    have hc : singleFields b' i = singleFields (fun _ => b) (fun _ => ()) ↔ b' = fun _ => b :=
      ⟨fun h => funext fun a => congrArg (fun c : WordKind Unit => c.1) (congrFun h a),
        fun h => h ▸ rfl⟩
    rw [orderCoefficient_exponential, exponentialForms]
    funext q β
    simp only [hc]
    split_ifs
    · exact (hv _ q β).symm
    · rfl
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨⟨he, rfl⟩, rfl⟩ : (e = 0 ∧ b' = fun _ => b) ∧ x = powerForm γ k := by
      rw [exponentialForms] at hx
      split_ifs at hx with h
      · exact ⟨h, List.mem_singleton.1 hx⟩
      · exact absurd hx List.not_mem_nil
    exact PointForm.isAdmissible (isLogForm_of_isSmoothOnCompactification (powerTerm hγ k).isSmooth)
      fun y ⟨a, ha⟩ => absurd (hb (y a)) ha
  · refine ⟨if e = 0 ∧ b' = fun _ => b then [powerTerm hγ k] else [], [], fun t ht => ?_, by simp,
      fun q β => ⟨?_, by rw [hF]; simp⟩⟩
    · obtain rfl : t = powerTerm hγ k := by
        split_ifs at ht
        · exact List.mem_singleton.1 ht
        · exact absurd ht List.not_mem_nil
      exact injective_id
    · rw [exponentialForms]
      split_ifs
      · rw [hv, List.map_singleton, List.sum_singleton]
      · rfl

/-- The products of the forms of two exponentials can be integrated. -/
theorem isConfigurationIntegrable_exponentialForms {q : ℕ} {b b' : Bool}
    {γ' : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ} (hγ : Manifold.IsSmoothForm (𝓡 n) γ)
    (hγ' : Manifold.IsSmoothForm (𝓡 n) γ') {c c' : Fin k → Bool} {e e' : ℤ} {x x' : PointForm n N k}
    (hx : x ∈ exponentialForms b γ c e) (hx' : x' ∈ exponentialForms b' γ' c' e') :
    IsConfigurationIntegrable (emptyOrientation n) oN
      (productIntegrand fun y => [⟨x.2.1, x.2.2 y⟩, ⟨x'.2.1, x'.2.2 y⟩]) := by
  have key : ∀ {r : ℕ} {b : Bool} {δ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin r]→L[ℝ] ℝ},
      Manifold.IsSmoothForm (𝓡 n) δ → ∀ {c : Fin k → Bool} {e : ℤ} {x : PointForm n N k},
        x ∈ exponentialForms b δ c e → IsLogForm x.2.2 := fun hδ c e x hx => by
    obtain rfl : x = powerForm _ k := by
      rw [exponentialForms] at hx
      split_ifs at hx
      · exact List.mem_singleton.1 hx
      · exact absurd hx List.not_mem_nil
    exact isLogForm_of_isSmoothOnCompactification (powerTerm hδ k).isSmooth
  exact isConfigurationIntegrable_wedgeValue oN [x.2, x'.2]
    (List.forall_mem_cons.2 ⟨key hγ hx, List.forall_mem_cons.2 ⟨key hγ' hx', by simp⟩⟩)

/-- **The integral of the product of two such forms** of complementary degrees. -/
theorem configurationIntegral_powerForm {q : ℕ} (hn : 1 ≤ n) (hpq : q + p = n)
    {γ' : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ} (hγ : Manifold.IsSmoothForm (𝓡 n) γ)
    (hγ' : Manifold.IsSmoothForm (𝓡 n) γ') (k : ℕ) :
    configurationIntegral (emptyOrientation n) oN (productIntegrand fun y : Fin k → N =>
        [⟨(powerForm γ k).2.1, (powerForm γ k).2.2 y⟩,
          ⟨(powerForm γ' k).2.1, (powerForm γ' k).2.2 y⟩]) =
      (-1) ^ (k * (q * p) + k.choose 2 * (q * p)) * (formPairing oN γ' γ : ℂ) ^ k := by
  have h := configurationIntegral_fieldFactors hn oN (fun _ : Fin k => p) (fun _ => q)
    (fun _ => hpq) (fun _ => ⟨γ, hγ, fun y hy => absurd (Set.mem_univ y) hy⟩)
    fun _ => ⟨γ', hγ', fun y hy => absurd (Set.mem_univ y) hy⟩
  have hs : ∑ a : Fin k, (Finset.univ.filter fun a' => a < a').card = k.choose 2 := by
    simp only [Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
    rw [Fin.sum_univ_eq_sum_range (fun a => k - 1 - a), Finset.sum_range_reflect (fun a => a) k,
      Finset.sum_range_id, Nat.choose_two_right]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.prod_const,
    ← Finset.sum_mul, hs] at h
  rw [← h]
  refine congrArg _ (funext fun x => funext fun y => funext fun w => congrArg Complex.ofReal ?_)
  have hd : ∀ {r : ℕ} (δ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin r]→L[ℝ] ℝ),
      degreeSum (fieldFactors (fun _ : Fin k => δ) y) = k * r := fun δ => by
    rw [fieldFactors, degreeSum_ofFn]
    simp
  have h1 := wedgeValue_wedgeForm_block [] (fieldFactors (fun _ : Fin k => γ) y)
    [⟨k * q, (powerForm γ' k).2.2 y⟩] (hd γ) fun s => (w s).2
  have h2 := wedgeValue_wedgeForm_block (fieldFactors (fun _ : Fin k => γ) y)
    (fieldFactors (fun _ : Fin k => γ') y) [] (hd γ') fun s => (w s).2
  simp only [List.nil_append, List.append_nil] at h1 h2
  exact h1.trans h2

/-- On a closed manifold of positive dimension there are forms of degree one and `n - 1` whose
product has integral one. -/
theorem exists_formPairing_eq_one_of_nonempty {q : ℕ} (hq : q + 1 = n) [Nonempty N] :
    ∃ (γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin 1]→L[ℝ] ℝ)
      (γ' : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ),
      Manifold.IsSmoothForm (𝓡 n) γ ∧ Manifold.IsSmoothForm (𝓡 n) γ' ∧ formPairing oN γ' γ = 1 := by
  subst hq
  obtain ⟨x⟩ := ‹Nonempty N›
  let a : EuclideanSpace ℝ (Fin (q + 1)) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin (q + 1))) ℝ (0 : Fin 1)
      (EuclideanSpace.proj 0)
  have ha : a (fun _ => EuclideanSpace.single 0 1) = 1 := by simp [a]
  obtain ⟨γ, hγ, hx⟩ := Manifold.exists_isSmoothForm_apply_eq x a
  obtain ⟨γ', h⟩ := exists_formPairing_eq_one oN (p := q) rfl
    (⟨γ, hγ, fun y hy => absurd (Set.mem_univ y) hy⟩ : sideForms (q + 1) N Set.univ 1) fun h => by
      rw [← hx, show γ x = 0 from congrFun h x] at ha
      exact zero_ne_one ha
  exact ⟨γ, γ'.1, hγ, γ'.2.1, h⟩

/-- There are such forms on the sphere. -/
theorem exists_formPairing_sphere (q : ℕ) :
    ∃ (γ : (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1 + 1))) 1) →
        TangentSpace (𝓡 (q + 1)) y [⋀^Fin 1]→L[ℝ] ℝ)
      (γ' : (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1 + 1))) 1) →
        TangentSpace (𝓡 (q + 1)) y [⋀^Fin q]→L[ℝ] ℝ),
      Manifold.IsSmoothForm (𝓡 (q + 1)) γ ∧ Manifold.IsSmoothForm (𝓡 (q + 1)) γ' ∧
        formPairing (Manifold.sphereOrientation (q + 1)) γ' γ = 1 :=
  haveI := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin (q + 1 + 1)))).2
    zero_le_one).to_subtype
  exists_formPairing_eq_one_of_nonempty _ rfl

/-- The forms of the exponentials of `∫ γ 𝔹` and `∫ γ' 𝔸` in all orders. -/
theorem exponentialForms_spec {q : ℕ} {γ' : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}
    (hγ : Manifold.IsSmoothForm (𝓡 n) γ) (hγ' : Manifold.IsSmoothForm (𝓡 n) γ') (b : Fin k → Bool)
    (i : Fin k → Unit) (e : ℤ) :
    (e ∈ Set.Iio 0 →
      exponentialForms false γ b e = [] ∧ exponentialForms true γ' (fun a => !b a) e = []) ∧
    HasPrincipalForms oN (exponential (aPart := ∅) oN false hγ) b i e
      (exponentialForms false γ b e) ∧
    HasPrincipalForms oN (exponential (aPart := ∅ᶜ) oN true hγ') (fun a => !b a) i e
      (exponentialForms true γ' (fun a => !b a) e) :=
  ⟨fun he => by simp [exponentialForms, (Set.mem_Iio.1 he).ne],
    hasPrincipalForms_exponential oN (fun y => by simp) hγ b i e,
    hasPrincipalForms_exponential oN (fun y => by simp) hγ' _ i e⟩

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] in
/-- The sum over all representations, components and orders of a function of the forms of two
exponentials, whose orders add up to `e - s`, has one term. -/
theorem sum_exponentialForms {q : ℕ} (γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ)
    (γ' : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
    (C : (Fin k → Bool) → PointForm n N k × PointForm n N k → ℂ) (s e : ℤ) :
    ∑ b : Fin k → Bool, ∑ _i : Fin k → Unit, ∑ e₁ ∈ Finset.Icc (0 : ℤ) (e - s - 0),
        ((exponentialForms false γ b e₁ ×ˢ
          exponentialForms true γ' (fun a => !b a) (e - s - e₁)).map (C b)).sum =
      if e = s then C (fun _ => false) (powerForm γ k, powerForm γ' k) else 0 := by
  classical
  have h0 : ∀ b : Fin k → Bool, ∀ e₁ : ℤ,
      ((exponentialForms false γ b e₁ ×ˢ
        exponentialForms true γ' (fun a => !b a) (e - s - e₁)).map (C b)).sum =
      if b = (fun _ => false) then
        if e₁ = 0 then if e = s then C (fun _ => false) (powerForm γ k, powerForm γ' k) else 0
        else 0 else 0 := fun b e₁ => by
    by_cases hb : b = fun _ => false
    · subst hb
      by_cases h₁ : e₁ = 0
      · subst h₁
        by_cases he : e = s
        · simp [exponentialForms, he]
        · simp [exponentialForms, he, sub_eq_zero]
      · simp [exponentialForms, h₁]
    · simp [exponentialForms, hb]
  simp only [h0]
  rw [Finset.sum_eq_single fun _ => false]
  · simp only [if_true, Finset.sum_ite_eq', Finset.mem_Icc, le_refl, true_and, Finset.sum_const,
      Finset.card_univ, Fintype.card_pi, Fintype.card_unit, Finset.prod_const_one, one_smul]
    by_cases he : e = s
    · simp [he]
    · simp [he]
  · intro b _ hb
    simp [hb]
  · simp

end FieldTheoryResults.BVBFV.TestFunctional
