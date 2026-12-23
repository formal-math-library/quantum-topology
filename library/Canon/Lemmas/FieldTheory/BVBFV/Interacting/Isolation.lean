/-
Separating combinations of composite fields by probe functionals.
-/
import Canon.FieldTheory.BVBFV.GaugeEquivalence
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.CollapseField
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Probes

A combination of single composite fields and constants with series as coefficients vanishes on
all functionals symmetric in the letters as soon as, for each word up to order, it vanishes on
functionals whose lowest order sees the forms of this word alone, through separating real linear
forms, and on one whose lowest order sees the constants alone.

## Main results

* `BVBFV.exists_sign_of_perm`: a word may be brought into any order.
* `BVBFV.coeff_listKernelValue_eq_zero_of_probes`: the criterion, up to an order.
* `BVBFV.listKernelValue_eq_zero_of_probes`: at all orders.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N}

/-- A composite field of a word. -/
abbrev wordPoint (inA : Bool) (J : {I : List ι // I ≠ []}) (q : ℕ)
    (α : sideForms n N (bif inA then G.aPart else G.aPartᶜ) q) : (G.variables ι).Point :=
  ⟨Sum.inr (inA, J, q), α⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The functionals symmetric in the letters see a word up to sign in any order. -/
theorem exists_sign_of_perm {J R : List ι} (h : J.Perm R) :
    ∃ u : ℤˣ, ∀ (pre : List ι) (hJ : pre ++ J ≠ []) (hR : pre ++ R ≠ []) (inA : Bool) (q : ℕ)
      (α : sideForms n N (bif inA then G.aPart else G.aPartᶜ) q)
      (g : List (G.variables ι).Point → StateRing), IsWordSymmetric G g →
      (Even (if inA then (n : ℤ) - 1 else 1) →
        g [wordPoint inA ⟨pre ++ J, hJ⟩ q α] = g [wordPoint inA ⟨pre ++ R, hR⟩ q α]) ∧
      (Odd (if inA then (n : ℤ) - 1 else 1) →
        g [wordPoint inA ⟨pre ++ J, hJ⟩ q α] =
          ((u : ℤ) : StateRing) * g [wordPoint inA ⟨pre ++ R, hR⟩ q α]) := by
  induction h with
  | nil => exact ⟨1, fun pre _ _ inA q α g _ => ⟨fun _ => rfl, fun _ => by simp⟩⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u, fun pre hJ hR inA q α g hg => ?_⟩
    have h := hu (pre ++ [x]) (by simp) (by simp) inA q α g hg
    simpa only [List.append_assoc, List.singleton_append] using h
  | swap x y l =>
    refine ⟨-1, fun pre hJ hR inA q α g hg => ?_⟩
    have h := hg [] [] inA pre l y x q α
    simp only [List.nil_append] at h
    constructor <;> intro he <;> refine h.trans ?_
    · rw [koszulSign_of_even _ he, one_mul]
    · rw [show koszulSign StateRing (if inA then (n : ℤ) - 1 else 1)
        (if inA then (n : ℤ) - 1 else 1) = (((-1 : ℤˣ) : ℤ) : StateRing) by
          rw [koszulSign, Int.negOnePow_odd _ (he.mul he)]]
  | @trans l₁ l₂ l₃ h₁ _ ih₁ ih₂ =>
    obtain ⟨u, hu⟩ := ih₁
    obtain ⟨v, hv⟩ := ih₂
    refine ⟨u * v, fun pre hJ hR inA q α g hg => ?_⟩
    have h2 : pre ++ l₂ ≠ [] := fun e => hJ (by
      obtain ⟨e₁, e₂⟩ := List.append_eq_nil_iff.1 e
      simp [e₁, List.Perm.eq_nil (e₂ ▸ h₁)])
    obtain ⟨he₁, ho₁⟩ := hu pre hJ h2 inA q α g hg
    obtain ⟨he₂, ho₂⟩ := hv pre h2 hR inA q α g hg
    exact ⟨fun he => (he₁ he).trans (he₂ he), fun ho => by
      rw [ho₁ ho, ho₂ ho, Units.val_mul, Int.cast_mul, mul_assoc]⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A word in a chosen order, with a sign. -/
theorem exists_sign_wordPoint {J R : {I : List ι // I ≠ []}} (h : J.1.Perm R.1) (inA : Bool) :
    ∃ u : ℤˣ, ∀ (q : ℕ) (α : sideForms n N (bif inA then G.aPart else G.aPartᶜ) q)
      (g : List (G.variables ι).Point → StateRing), IsWordSymmetric G g →
      g [wordPoint inA J q α] = ((u : ℤ) : StateRing) * g [wordPoint inA R q α] := by
  obtain ⟨u, hu⟩ := exists_sign_of_perm (G := G) h
  rcases Int.even_or_odd (if inA then (n : ℤ) - 1 else 1) with he | ho
  · exact ⟨1, fun q α g hg => by simpa using (hu [] J.2 R.2 inA q α g hg).1 he⟩
  · exact ⟨u, fun q α g hg => by simpa using (hu [] J.2 R.2 inA q α g hg).2 ho⟩

/-- A combination killed by separating linear forms is killed by every linear map. -/
theorem sum_mul_eq_zero_of_separating {S A B : Type*} [AddCommGroup S] [Module ℝ S]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] {E : Type*} [Fintype E]
    (c : E → A) (α : E → S) (Ls : Set (S →ₗ[ℝ] ℝ))
    (hsep : ∀ v, (∀ L ∈ Ls, L v = 0) → v = 0) (h : ∀ L ∈ Ls, ∑ e, L (α e) • c e = 0)
    (μ : A →ₗ[ℝ] S →ₗ[ℝ] B) : ∑ e, μ (c e) (α e) = 0 := by
  set C := Submodule.span ℝ (Set.range c)
  have : FiniteDimensional ℝ C := FiniteDimensional.span_of_finite ℝ (Set.finite_range c)
  set b := Module.finBasis ℝ C
  set c' : E → C := fun e => ⟨c e, Submodule.subset_span ⟨e, rfl⟩⟩
  have hv : ∀ k, ∑ e, b.repr (c' e) k • α e = 0 := fun k => hsep _ fun L hL => by
    have h0 : ∑ e, L (α e) • c' e = 0 := Subtype.ext (by simpa [c'] using h L hL)
    have hk := congrArg (fun x => b.repr x k) h0
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hk ⊢
    rw [← hk]
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _
  calc ∑ e, μ (c e) (α e) = ∑ e, ∑ k, b.repr (c' e) k • μ (b k : A) (α e) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        have hce : c e = ∑ k, b.repr (c' e) k • (b k : A) := by
          have hb := congrArg Subtype.val (b.sum_repr (c' e))
          rw [Submodule.coe_sum] at hb
          exact hb.symm
        conv_lhs => rw [hce]
        simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
    _ = ∑ k, μ (b k : A) (∑ e, b.repr (c' e) k • α e) := by
        rw [Finset.sum_comm]
        simp only [map_sum, map_smul]
    _ = 0 := by simp [hv]

variable (G) in
/-- The functional at lowest order sees a word class alone, through a real linear form. -/
def IsProbe (inA : Bool) (R : {I : List ι // I ≠ []}) (q : ℕ)
    (L : sideForms n N (bif inA then G.aPart else G.aPartᶜ) q →ₗ[ℝ] ℝ)
    (ψ : List (G.variables ι).Point → StateRing) : Prop :=
  ψ ∈ formalFunctionals (G.variables ι) StateRing ∧ IsWordSymmetric G ψ ∧
    PowerSeries.coeff 0 (ψ []) = 0 ∧
    (∃ w : LaurentPolynomial ℂ, w ≠ 0 ∧
      ∀ α, PowerSeries.coeff 0 (ψ [wordPoint inA R q α]) = L α • w) ∧
    ∀ inA' (J : {I : List ι // I ≠ []}) q'
      (α : sideForms n N (bif inA' then G.aPart else G.aPartᶜ) q'),
      ¬(inA' = inA ∧ J.1.Perm R.1 ∧ q' = q) →
        PowerSeries.coeff 0 (ψ [wordPoint inA' J q' α]) = 0

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The criterion**: a combination of constants and single composite fields that kills probes up
to an order kills every functional symmetric in the letters up to this order. -/
theorem coeff_listKernelValue_eq_zero_of_probes {K : ℕ}
    (p : List (StateRing × List (G.variables ι).Point))
    (hp : ∀ e ∈ p, e.2 = [] ∨ ∃ inA J q α, e.2 = [wordPoint inA J q α])
    (hnil : ∃ ψ ∈ formalFunctionals (G.variables ι) StateRing, IsWordSymmetric G ψ ∧
      PowerSeries.coeff 0 (ψ []) ≠ 0 ∧
      (∀ inA J q α, PowerSeries.coeff 0 (ψ [wordPoint (G := G) inA J q α]) = 0) ∧
      ∀ j ≤ K, PowerSeries.coeff j (listKernelValue p ψ) = 0)
    (hword : ∀ inA (R : {I : List ι // I ≠ []}) q,
      (∀ g ∈ formalFunctionals (G.variables ι) StateRing, IsWordSymmetric G g → ∀ α,
        g [wordPoint inA R q α] = 0) ∨
      ∀ v : sideForms n N (bif inA then G.aPart else G.aPartᶜ) q,
        (∀ L ψ, IsProbe G inA R q L ψ →
          (∀ j ≤ K, PowerSeries.coeff j (listKernelValue p ψ) = 0) → L v = 0) → v = 0)
    (g : List (G.variables ι).Point → StateRing)
    (hg : g ∈ formalFunctionals (G.variables ι) StateRing) (hw : IsWordSymmetric G g)
    {k : ℕ} (hk : k ≤ K) :
    PowerSeries.coeff k (listKernelValue p g) = 0 := by
  classical
  let rep : {I : List ι // I ≠ []} → {I : List ι // I ≠ []} := fun J =>
    ⟨(J.1 : Multiset ι).toList, fun e => J.2 (by simpa using e)⟩
  have hrep : ∀ J : {I : List ι // I ≠ []}, J.1.Perm (rep J).1 := fun J =>
    Multiset.coe_eq_coe.1 (Multiset.coe_toList _).symm
  have hrep' : ∀ J R : {I : List ι // I ≠ []}, J.1.Perm R.1 → rep J = rep R := fun J R h =>
    Subtype.ext (congrArg Multiset.toList (Multiset.coe_eq_coe.2 h))
  let key : List (G.variables ι).Point → Option (Bool × {I : List ι // I ≠ []} × ℕ)
    | [⟨Sum.inr (inA, J, q), _⟩] => some (inA, rep J, q)
    | _ => none
  let c : Fin p.length → StateRing := fun e => (p.get e).1
  let m : Fin p.length → List (G.variables ι).Point := fun e => (p.get e).2
  let E := fun o => Finset.univ.filter fun e => key (m e) = o
  have hval : ∀ f, listKernelValue p f = ∑ o ∈ Finset.univ.image (fun e => key (m e)),
      ∑ e ∈ E o, c e * f (m e) := fun f => by
    rw [Finset.sum_fiberwise_of_maps_to (fun e _ => Finset.mem_image_of_mem _ (Finset.mem_univ e))
      (fun e => c e * f (m e)), listKernelValue, ← Fin.sum_univ_fun_getElem p fun e => e.1 * f e.2]
    rfl
  -- at each order of the coefficients every key is killed
  suffices hS : ∀ j ≤ K, ∀ f ∈ formalFunctionals (G.variables ι) StateRing, IsWordSymmetric G f →
      ∀ o i, ∑ e ∈ E o, PowerSeries.coeff j (c e) * PowerSeries.coeff i (f (m e)) = 0 by
    rw [hval, map_sum]
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [map_sum]
    simp only [PowerSeries.coeff_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun x hx => hS x.1
      (le_trans (by have := Finset.mem_antidiagonal.1 hx; omega) hk) g hg hw o x.2
  intro j hj
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  -- what a probe gives at this order
  have hprobe : ∀ ψ ∈ formalFunctionals (G.variables ι) StateRing, IsWordSymmetric G ψ →
      (∀ i ≤ K, PowerSeries.coeff i (listKernelValue p ψ) = 0) → ∀ o,
      (∀ e, key (m e) ≠ o → PowerSeries.coeff 0 (ψ (m e)) = 0) →
      ∑ e ∈ E o, PowerSeries.coeff j (c e) * PowerSeries.coeff 0 (ψ (m e)) = 0 := by
    intro ψ hψ hψw h0 o hother
    have h := h0 j hj
    rw [hval, map_sum] at h
    have hall : ∀ o', PowerSeries.coeff j (∑ e ∈ E o', c e * ψ (m e)) =
        ∑ e ∈ E o', PowerSeries.coeff j (c e) * PowerSeries.coeff 0 (ψ (m e)) := fun o' => by
      rw [map_sum]
      simp only [PowerSeries.coeff_mul]
      rw [Finset.sum_comm, Finset.sum_eq_single (j, 0)]
      · intro x hx hne
        have hx' := Finset.mem_antidiagonal.1 hx
        have hlt : x.1 < j := by
          rcases Nat.lt_or_ge x.1 j with h₁ | h₁
          · exact h₁
          · exact absurd (Prod.ext (show x.1 = j by omega) (show x.2 = 0 by omega)) hne
        exact ih x.1 hlt (hlt.le.trans hj) ψ hψ hψw o' x.2
      · exact fun hn => absurd (Finset.mem_antidiagonal.2 (add_zero j)) hn
    simp only [hall] at h
    by_cases ho : o ∈ Finset.univ.image fun e => key (m e)
    · rwa [Finset.sum_eq_single o (fun o' _ hne => Finset.sum_eq_zero fun e he => by
        rw [hother e (by rw [(Finset.mem_filter.1 he).2]; exact hne), mul_zero])
        (fun hn => absurd ho hn)] at h
    · exact Finset.sum_eq_zero fun e he => absurd
        (Finset.mem_image.2 ⟨e, Finset.mem_univ e, (Finset.mem_filter.1 he).2⟩) ho
  have hshape : ∀ e, m e = [] ∨ ∃ inA J q α, m e = [wordPoint inA J q α] :=
    fun e => hp _ (List.get_mem p e)
  intro f hf hfw o i
  rcases o with _ | ⟨inA, R, q⟩
  · -- constants
    obtain ⟨ψ, hψ, hψw, hψ0, hψ1, hψp⟩ := hnil
    have hm : ∀ e ∈ E none, m e = [] := fun e he => by
      rcases hshape e with h | ⟨a, J, q, α, h⟩
      · exact h
      · have := (Finset.mem_filter.1 he).2
        simp [key, h] at this
    have h := hprobe ψ hψ hψw hψp none fun e he => by
      rcases hshape e with h | ⟨a, J, q, α, h⟩
      · simp [key, h] at he
      · rw [h]; exact hψ1 a J q α
    rw [Finset.sum_congr rfl (fun e he => by rw [hm e he]), ← Finset.sum_mul] at h
    rw [Finset.sum_congr rfl (fun e he => by rw [hm e he]), ← Finset.sum_mul,
      (mul_eq_zero.1 h).resolve_right hψ0, zero_mul]
  · -- a word in a chosen order
    by_cases hne : E (some (inA, R, q)) = ∅
    · simp [hne]
    have hform : ∀ e ∈ E (some (inA, R, q)),
        ∃ s : sideForms n N (bif inA then G.aPart else G.aPartᶜ) q,
          ∀ f ∈ formalFunctionals (G.variables ι) StateRing, IsWordSymmetric G f →
            f (m e) = f [wordPoint inA R q s] := by
      intro e he
      rcases hshape e with h | ⟨a, J, q', α, h⟩
      · have := (Finset.mem_filter.1 he).2
        simp [key, h] at this
      have hk := (Finset.mem_filter.1 he).2
      simp only [key, h, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl, rfl⟩ := hk
      obtain ⟨u, hu⟩ := exists_sign_wordPoint (G := G) (hrep J) a
      refine ⟨(((u : ℤ) : ℝ)) • α, fun f hf hfw => ?_⟩
      rw [h, hu q' α f hfw]
      have hlin := hf.2.1 [] [] (Sum.inr (a, rep J, q')) ((u : ℤ) : ℝ) α
      simp only [List.nil_append] at hlin
      refine Eq.trans ?_ hlin.symm
      rw [Algebra.smul_def, map_intCast]
    choose! s hs using hform
    -- the value is real linear in the form
    let T : sideForms n N (bif inA then G.aPart else G.aPartᶜ) q →ₗ[ℝ] LaurentPolynomial ℂ :=
      { toFun := fun v => PowerSeries.coeff i (f [wordPoint inA R q v])
        map_add' := fun v v' => by
          rw [← map_add]
          exact congrArg _ (hf.1 [] [] (Sum.inr (inA, R, q)) v v')
        map_smul' := fun r v => by
          rw [RingHom.id_apply]
          refine (congrArg _ (hf.2.1 [] [] (Sum.inr (inA, R, q)) r v)).trans ?_
          exact LinearMap.map_smul_of_tower _ r _ }
    rw [Finset.sum_congr rfl (fun e he => by rw [hs e he f hf hfw]), ← Finset.sum_coe_sort]
    rcases hword inA R q with hz | hsep
    · refine Finset.sum_eq_zero fun e _ => ?_
      rw [hz f hf hfw, map_zero, mul_zero]
    · refine sum_mul_eq_zero_of_separating
        (fun e : E (some (inA, R, q)) => PowerSeries.coeff j (c e.1)) (fun e => s e.1)
        {L | ∃ ψ, IsProbe G inA R q L ψ ∧
          ∀ j ≤ K, PowerSeries.coeff j (listKernelValue p ψ) = 0}
        (fun v hv => hsep v fun L ψ hψ hψp => hv L ⟨ψ, hψ, hψp⟩) ?_
        ((LinearMap.mul ℝ (LaurentPolynomial ℂ)).compl₂ T)
      rintro L ⟨ψ, ⟨hψ, hψw, hψ0, ⟨w, hw0, hψR⟩, hψo⟩, hψp⟩
      obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have hR : rep R = R := by
        rcases hshape e₀ with h | ⟨a, J, q', α, h⟩
        · have := (Finset.mem_filter.1 he₀).2
          simp [key, h] at this
        · have hk := (Finset.mem_filter.1 he₀).2
          simp only [key, h, Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨rfl, rfl, rfl⟩ := hk
          exact hrep' _ _ (hrep J).symm
      have h := hprobe ψ hψ hψw hψp (some (inA, R, q)) fun e he => by
        rcases hshape e with h | ⟨a, J, q', α, h⟩
        · rw [h]; exact hψ0
        · rw [h]
          refine hψo a J q' α fun hh => he ?_
          obtain ⟨rfl, hperm, rfl⟩ := hh
          simp only [key, h]
          rw [hrep' _ _ hperm, hR]
      rw [Finset.sum_congr rfl (fun e he => by rw [hs e he ψ hψ hψw, hψR, mul_smul_comm,
        ← smul_mul_assoc]), ← Finset.sum_mul, ← Finset.sum_coe_sort] at h
      exact (mul_eq_zero.1 h).resolve_right hw0

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The criterion at all orders. -/
theorem listKernelValue_eq_zero_of_probes (p : List (StateRing × List (G.variables ι).Point))
    (hp : ∀ e ∈ p, e.2 = [] ∨ ∃ inA J q α, e.2 = [wordPoint inA J q α])
    (hnil : ∃ ψ ∈ formalFunctionals (G.variables ι) StateRing, IsWordSymmetric G ψ ∧
      PowerSeries.coeff 0 (ψ []) ≠ 0 ∧
      (∀ inA J q α, PowerSeries.coeff 0 (ψ [wordPoint (G := G) inA J q α]) = 0) ∧
      listKernelValue p ψ = 0)
    (hword : ∀ inA (R : {I : List ι // I ≠ []}) q,
      (∀ g ∈ formalFunctionals (G.variables ι) StateRing, IsWordSymmetric G g → ∀ α,
        g [wordPoint inA R q α] = 0) ∨
      ∀ v : sideForms n N (bif inA then G.aPart else G.aPartᶜ) q,
        (∀ L ψ, IsProbe G inA R q L ψ → listKernelValue p ψ = 0 → L v = 0) → v = 0)
    (g : List (G.variables ι).Point → StateRing)
    (hg : g ∈ formalFunctionals (G.variables ι) StateRing) (hw : IsWordSymmetric G g) :
    listKernelValue p g = 0 := by
  obtain ⟨ψ, hψ, hψw, hψ0, hψ1, hψp⟩ := hnil
  refine PowerSeries.ext fun k => ?_
  rw [map_zero]
  exact coeff_listKernelValue_eq_zero_of_probes p hp
    ⟨ψ, hψ, hψw, hψ0, hψ1, fun j _ => by rw [hψp, map_zero]⟩
    (fun inA R q => (hword inA R q).imp_right fun h v hv =>
      h v fun L φ hφ hφp => hv L φ hφ fun j _ => by rw [hφp, map_zero])
    g hg hw le_rfl

end BVBFV
