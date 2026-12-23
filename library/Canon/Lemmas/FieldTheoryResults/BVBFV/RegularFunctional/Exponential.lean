/-
Exponentials of integrals of boundary fields are states, and no finite sums of regular functionals.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GradedLinearMap
import Canon.Lemmas.Manifold.LocalCohomology.PairingDetection
import Canon.Lemmas.QuantisationTheory.BVBFV.DiscSpace.InteriorForms
import Canon.Lemmas.FieldTheoryResults.BVBFV.RegularFunctional

/-!
# Exponentials and finite sums

The full state is an exponential of integrals of boundary fields.  It has terms with any number of
fields, whereas in a finite sum of regular functionals the number of fields is bounded.  So a space
that contains the full states consists of formal sums of regular functionals.

## Main results

* `FieldTheoryResults.BVBFV.exponential_mem_stateSpace`: **the exponential of a state is a state.**
* `FieldTheoryResults.BVBFV.exists_exponential_notMem_span`: on every non-empty manifold of positive dimension
  the exponential of some integral of a boundary field is no finite sum of regular functionals.
-/

open scoped Manifold ContDiff Topology
open _root_.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}
  {oN : Manifold.Orientation (𝓡 n) N}

/-- The number of composite fields in a regular functional is bounded. -/
theorem exists_forall_eq_zero_of_mem_regularFunctionals
    {G : List (compositeSpace n N ι ρ aPart deg).Point → ℂ}
    (hG : G ∈ regularFunctionals ι ρ aPart deg oN) :
    ∃ K : ℕ, ∀ (r : List ((Bool × ι × ρ) × ℝ)) {k : ℕ} (c : Fin k → WordKind ι) (q : Fin k → ℕ)
      (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))), K < k →
        G (variableList r (fun a => (c a).inDegree (q a)) β) = 0 := by
  induction hG using Submodule.span_induction with
  | mem G h =>
    obtain ⟨E, K, m, d, I, place, L, -, -, h⟩ := h
    refine ⟨K, fun r k c q β hk => ?_⟩
    have : IsEmpty (Fin k ≃ Fin K) := ⟨fun π => hk.ne' (by simpa using Fintype.card_congr π)⟩
    rw [h, expressionValue, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
  | zero => exact ⟨0, fun _ _ _ _ _ _ => rfl⟩
  | add G G' _ _ h h' =>
    obtain ⟨⟨K, h⟩, K', h'⟩ := And.intro h h'
    exact ⟨max K K', fun r k c q β hk => by
      rw [Pi.add_apply, h r c q β ((le_max_left _ _).trans_lt hk),
        h' r c q β ((le_max_right _ _).trans_lt hk), add_zero]⟩
  | smul z G _ h =>
    obtain ⟨K, h⟩ := h
    exact ⟨K, fun r k c q β hk => by rw [Pi.smul_apply, h r c q β hk, smul_zero]⟩

/-- A functional that agrees on the lists of each length with a state is a state. -/
theorem mem_stateSpace_of_forall_length
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (h : ∀ m : ℕ, ∃ G ∈ stateSpace ι aPart ρ deg oN, ∀ l, l.length = m → F l = G l) :
    F ∈ stateSpace ι aPart ρ deg oN := by
  choose G hG hF using h
  refine ⟨⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩,
    fun pre post inA u v a b q α => ?_, fun r k c => ?_⟩
  · have h1 := (hG (pre.length + (post.length + 1))).1.1 pre post i v v'
    rwa [← hF _ _ (by simp), ← hF _ _ (by simp), ← hF _ _ (by simp)] at h1
  · have h1 := (hG (pre.length + (post.length + 1))).1.2.1 pre post i c v
    rwa [← hF _ _ (by simp), ← hF _ _ (by simp)] at h1
  · have h1 := (hG (pre.length + (post.length + 2))).1.2.2 pre post x y
    rwa [← hF _ _ (by simp), ← hF _ _ (by simp)] at h1
  · have h1 := (hG (pre.length + (post.length + 1))).2.1 pre post inA u v a b q α
    rwa [← hF _ _ (by simp), ← hF _ _ (by simp)] at h1
  · have h1 : orderCoefficient F r c = orderCoefficient (G (r.length + k)) r c := by
      funext e q β
      rw [orderCoefficient, orderCoefficient, hF (r.length + k) _ (by simp [variableList])]
    rw [h1]
    exact (hG _).2.2 r k c

/-- **The exponential of a state is a state.** -/
theorem exponential_mem_stateSpace (hn : 1 ≤ n) (hA : IsClopen aPart)
    {S : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    (hS : S ∈ stateSpace ι aPart Empty Empty.elim oN) (h0 : S [] = 0) :
    exponential S h0 ∈ stateSpace ι aPart Empty Empty.elim oN := by
  have hpow : ∀ m, pow S m ∈ stateSpace ι aPart Empty Empty.elim oN := fun m => by
    induction m with
    | zero => exact one_mem_stateSpace
    | succ m ih => exact mul_mem_stateSpace hn hA hS ih
  refine mem_stateSpace_of_forall_length fun m =>
    ⟨∑ j ∈ Finset.range (m + 1), algebraMap ℝ (LaurentSeries ℂ) (j.factorial : ℝ)⁻¹ • pow S j,
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hpow j), fun l hl => ?_⟩
  subst hl
  simp [exponential, Finset.sum_apply, Algebra.smul_def]

/-- The exponential of an even functional of one field, on copies of a field. -/
theorem exponential_replicate {W : GradedSpace.{0}} {R : Type*} [CommRing R] [Algebra ℝ R]
    {S : List W.Point → R} (h0 : S [] = 0) (heven : ∀ b, twist b S = S)
    (hone : ∀ x l, l ≠ [] → S (x :: l) = 0) (x : W.Point) (k : ℕ) :
    exponential S h0 (List.replicate k x) = S [x] ^ k := by
  rw [exponential_eq_exp]
  induction k with
  | zero => simp
  | succ k ih =>
    have h : insertion x S = S [x] • (one : List W.Point → R) := by
      funext l
      rcases l with _ | ⟨y, l⟩
      · simp [insertion, one]
      · simp [insertion, one, hone x (y :: l) (List.cons_ne_nil _ _)]
    rw [List.replicate_succ, exp_cons heven, h, BVBFV.smul_mul', one_mul', Pi.smul_apply, ih,
      smul_eq_mul, pow_succ']

variable (oN) in
open Classical in
/-- The functional `(i / ħ) ∫ γ X` of the component `X` of the boundary field with the index `i`, in
the representation `b`. -/
def fieldTerm (b : Bool) (i : ι) {p : ℕ} (γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ) :
    List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ :=
  (HahnSeries.single (-1) Complex.I : LaurentSeries ℂ) •
    singleFunctional oN (fun c => if c = (b, ⟨[i], List.cons_ne_nil _ _⟩) then 1 else 0) γ

/-- It has no constant term. -/
theorem fieldTerm_nil (b : Bool) (i : ι) {p : ℕ}
    (γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ) :
    fieldTerm (aPart := aPart) oN b i γ [] = 0 :=
  mul_zero _

/-- **Exponentials are no finite sums.**  On every non-empty manifold of positive dimension there is
a smooth form `γ` such that `exp ((i / ħ) ∫ γ X)`, for a component `X` of the boundary field, is a
state but no linear combination of regular functionals over the Laurent series in `ħ`. -/
theorem exists_exponential_notMem_span [Nonempty N] (hn : 1 ≤ n) (hA : IsClopen aPart) (i : ι) :
    ∃ (b : Bool) (p : ℕ) (γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ),
      Manifold.IsSmoothForm (𝓡 n) γ ∧
      exponential (fieldTerm oN b i γ) (fieldTerm_nil b i γ) ∈
        stateSpace ι aPart Empty Empty.elim oN ∧
      exponential (fieldTerm oN b i γ) (fieldTerm_nil b i γ) ∉ Submodule.span (LaurentSeries ℂ)
        {F | ∃ G ∈ regularFunctionals ι Empty aPart Empty.elim oN,
          F = fun l => HahnSeries.C (G l)} := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty N›
  obtain ⟨b, hb⟩ : ∃ b : Bool, x₀ ∈ bif b then aPart else aPartᶜ := by
    by_cases h : x₀ ∈ aPart
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  obtain ⟨p, q, hpq, hq⟩ : ∃ p q : ℕ, p + q = n ∧ compositeDegree n b 1 - (q : ℤ) = 0 := by
    cases b
    · exact ⟨1, n - 1, by omega, by simp [compositeDegree]; omega⟩
    · exact ⟨n - 1, 1, by omega, by simp [compositeDegree]⟩
  have hs : (bif b then aPart else aPartᶜ) ∈ 𝓝 x₀ := by
    cases b
    · exact hA.compl.isOpen.mem_nhds hb
    · exact hA.isOpen.mem_nhds hb
  obtain ⟨a, ha⟩ := AcyclicPair.exists_form_ne_zero (show q ≤ n by omega)
  obtain ⟨β, hβ, hβa, hβs⟩ :=
    Manifold.LocalCohomology.exists_isSmoothForm_apply_eq_of_mem_nhds (I := 𝓡 n) hs a
  obtain ⟨γ, hγ, hγβ⟩ : ∃ γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡 n) γ ∧ formPairing oN γ β ≠ 0 := by
    by_contra! h
    exact ha (hβa.symm.trans (congrFun (eq_zero_of_forall_formPairing_eq_zero oN hpq hβ h) x₀))
  let x : (boundarySpace n N ι aPart).Point :=
    ⟨Sum.inr (b, ⟨[i], List.cons_ne_nil _ _⟩, q), (⟨β, hβ, hβs⟩ : sideForms n N _ q)⟩
  have hx : fieldTerm oN b i γ [x] ≠ 0 := by
    refine mul_ne_zero (HahnSeries.single_ne_zero Complex.I_ne_zero) ?_
    show HahnSeries.C (_ * (formPairing oN γ β : ℂ)) ≠ 0
    simpa [HahnSeries.C_apply] using hγβ
  have hone : ∀ (x : (boundarySpace n N ι aPart).Point) l, l ≠ [] →
      fieldTerm oN b i γ (x :: l) = 0 := fun x l hl =>
    mul_eq_zero_of_right _ (singleFunctional_of_length_ne _ _ (by simpa using hl))
  have hdeg : ∀ y, fieldTerm oN b i γ [y] ≠ 0 → (boundarySpace n N ι aPart).degree y.1 = 0 := by
    rintro ⟨⟨_, _, r⟩ | ⟨b', J, q'⟩, α⟩ hy
    · exact r.elim
    have h : ((b', J) : WordKind ι) = (b, ⟨[i], List.cons_ne_nil _ _⟩) := by
      by_contra h
      refine hy (mul_eq_zero_of_right _ ?_)
      show HahnSeries.C ((if (b', J) = (b, ⟨[i], List.cons_ne_nil _ _⟩) then (1 : ℂ) else 0) *
        _) = 0
      rw [if_neg h, zero_mul, map_zero]
    have h' : p + q' = n := by
      by_contra h'
      refine hy (mul_eq_zero_of_right _ ?_)
      show HahnSeries.C (_ * (formPairing oN γ α.1 : ℂ)) = 0
      rw [formPairing_of_degree_ne oN h', Complex.ofReal_zero, mul_zero, map_zero]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain rfl : q' = q := by omega
    exact hq
  have heven : ∀ d, twist d (fieldTerm (aPart := aPart) oN b i γ) = fieldTerm oN b i γ := by
    intro d
    funext l
    rcases l with _ | ⟨y, _ | ⟨y', l⟩⟩
    · simp [twist, fieldTerm_nil]
    · by_cases hy : fieldTerm oN b i γ [y] = 0
      · rw [twist, hy, mul_zero]
      · rw [twist, GradedSpace.listDegree, List.map_singleton, List.sum_singleton, hdeg y hy,
          koszulSign_zero_right, one_mul]
    · simp [twist, hone _ (y' :: l) (List.cons_ne_nil _ _)]
  have hword : ∀ (inA : Bool) (u v : List ι) (a a' : ι) (h : u ++ a :: a' :: v ≠ []),
      ((inA, ⟨u ++ a :: a' :: v, h⟩) : WordKind ι) ≠ (b, ⟨[i], List.cons_ne_nil _ _⟩) :=
    fun inA u v a a' h e => by
      have := congrArg (fun c : WordKind ι => c.2.1.length) e
      simp at this
      omega
  have key : ∀ F ∈ Submodule.span (LaurentSeries ℂ)
      {F | ∃ G ∈ regularFunctionals ι Empty aPart Empty.elim oN, F = fun l => HahnSeries.C (G l)},
      ∃ K : ℕ, ∀ k, K < k → F (List.replicate k x) = 0 := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem F h =>
      obtain ⟨G, hG, rfl⟩ := h
      obtain ⟨K, hK⟩ := exists_forall_eq_zero_of_mem_regularFunctionals hG
      refine ⟨K, fun k hk => ?_⟩
      have h : G (List.replicate k x) = 0 := by
        rw [← List.ofFn_const]
        exact hK [] (fun _ => (b, ⟨[i], List.cons_ne_nil _ _⟩)) (fun _ => q) (fun _ => x.2) hk
      exact (congrArg HahnSeries.C h).trans (map_zero _)
    | zero => exact ⟨0, fun _ _ => rfl⟩
    | add F F' _ _ h h' =>
      obtain ⟨⟨K, h⟩, K', h'⟩ := And.intro h h'
      exact ⟨max K K', fun k hk => by
        rw [Pi.add_apply, h k ((le_max_left _ _).trans_lt hk),
          h' k ((le_max_right _ _).trans_lt hk), add_zero]⟩
    | smul z F _ h =>
      obtain ⟨K, h⟩ := h
      exact ⟨K, fun k hk => by rw [Pi.smul_apply, h k hk, smul_zero]⟩
  refine ⟨b, p, γ, hγ, exponential_mem_stateSpace hn hA (Submodule.smul_mem _ _
    (singleFunctional_mem_stateSpace (fun inA u v a a' => ?_) hγ)) _, fun hmem => ?_⟩
  · rw [if_neg (hword inA u v a a' _), if_neg (hword inA u v a' a _), mul_zero]
  · obtain ⟨K, hK⟩ := key _ hmem
    refine pow_ne_zero (K + 1) hx ?_
    rw [← exponential_replicate (fieldTerm_nil b i γ) heven hone]
    exact hK _ K.lt_succ_self

end FieldTheoryResults.BVBFV
