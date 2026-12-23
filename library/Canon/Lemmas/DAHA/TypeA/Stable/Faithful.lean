/-
The polynomial representation is faithful.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.FaithfulIndependence
import Canon.Lemmas.DAHA.TypeA.Stable.Parameters

/-!
# Faithfulness of the polynomial representation

The algebra is spanned by the products `f(X) Y^b T_w` over the normal words `w` of the
permutations, and their images are independent.

## Main definitions

* `DAHA.TypeA.normalWords`: the normal words.
* `DAHA.TypeA.normalForm`: the map that gives `∑ f_(b,w)(X) Y^b T_w`.

## Main results

* `DAHA.TypeA.normalForm_surjective`: the spanning.
* `DAHA.TypeA.polynomialRep_injective`: the faithfulness.
-/

noncomputable section

open MvPolynomial

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {q e v : Kˣ}

/-- The normal words: `[j, …, k - 1]` before a normal word in the letters below `k - 1`. -/
def normalWords : ℕ → Set (List ℕ)
  | 0 => {[]}
  | k + 1 => {u | ∃ j ≤ k, ∃ w ∈ normalWords k, u = List.range' j (k - j) ++ w}

/-- The product of the `T` of a word. -/
def wordElem (w : List ℕ) : (ScaledAlgebra n q e v)ˣ :=
  (w.map tUnit).prod

/-- The product of the `T` of a concatenation. -/
theorem wordElem_append (u w : List ℕ) :
    (wordElem (u ++ w) : (ScaledAlgebra n q e v)ˣ) = wordElem u * wordElem w := by
  simp [wordElem]

/-- The span of the normal products. -/
def normalSpan (n : ℕ) (q e v : Kˣ) (k : ℕ) : Submodule K (ScaledAlgebra n q e v) :=
  Submodule.span K ((fun w => ((wordElem w : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)) ''
    normalWords k)

/-- A normal product is in the span. -/
theorem wordElem_mem_normalSpan {w : List ℕ} {k : ℕ} (hw : w ∈ normalWords k) :
    ((wordElem w : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) ∈ normalSpan n q e v k :=
  Submodule.subset_span ⟨w, hw, rfl⟩

/-- A run before the span lands in the next span. -/
theorem range_mul_mem_normalSpan {j k : ℕ} (hj : j ≤ k) {a : ScaledAlgebra n q e v}
    (ha : a ∈ normalSpan n q e v k) :
    ((wordElem (List.range' j (k - j)) : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) * a ∈
      normalSpan n q e v (k + 1) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [← Units.val_mul, ← wordElem_append]
    exact wordElem_mem_normalSpan ⟨j, hj, w, hw, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

/-- A letter commutes with a run of letters far from it. -/
theorem commute_tUnit_range {i j l : ℕ} (hi : i + 1 < j) (hl : j + l ≤ n) :
    Commute (tUnit i : (ScaledAlgebra n q e v)ˣ) (wordElem (List.range' j l)) := by
  induction l generalizing j with
  | zero => exact Commute.one_right _
  | succ l ih =>
    rw [List.range'_succ, wordElem, List.map_cons, List.prod_cons]
    exact (rels.far i j hi (by omega)).mul_right (ih (by omega) (by omega))

/-- An element that commutes with the letters commutes with their product. -/
theorem wordElem_commute (g : (ScaledAlgebra n q e v)ˣ) (w : List ℕ)
    (h : ∀ l ∈ w, Commute g (tUnit l)) : Commute g (wordElem w) := by
  refine Commute.list_prod_right _ _ fun u hu => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
  exact h l hl

/-- A letter inside a run moves down through it. -/
theorem tUnit_mul_range {i j k : ℕ} (hji : j < i) (hik : i < k) (hk : k ≤ n) :
    (tUnit i : (ScaledAlgebra n q e v)ˣ) * wordElem (List.range' j (k - j)) =
      wordElem (List.range' j (k - j)) * tUnit (i - 1) := by
  have hsplit : List.range' j (k - j) =
      List.range' j (i - 1 - j) ++ ([i - 1, i] ++ List.range' (i + 1) (k - (i + 1))) := by
    rw [show ([i - 1, i] : List ℕ) = List.range' (i - 1) 2 by
      simp [List.range'_succ, show i - 1 + 1 = i by omega]]
    conv_lhs => rw [show k - j = (i - 1 - j) + (2 + (k - (i + 1))) by omega]
    rw [← List.range'_append_1, ← List.range'_append_1,
      show j + (i - 1 - j) = i - 1 by omega, show i - 1 + 2 = i + 1 by omega]
  have hfar : Commute (tUnit i : (ScaledAlgebra n q e v)ˣ) (wordElem (List.range' j (i - 1 - j))) := by
    refine wordElem_commute _ _ fun l hl => ?_
    rw [List.mem_range'_1] at hl
    exact ((rels (n := n) (q := q) (e := e) (v := v)).far l i (by omega) (by omega)).symm
  have hb := (rels (n := n) (q := q) (e := e) (v := v)).braid (i - 1) (by omega)
  rw [show i - 1 + 1 = i by omega] at hb
  have hlow : Commute (tUnit (i - 1) : (ScaledAlgebra n q e v)ˣ)
      (wordElem (List.range' (i + 1) (k - (i + 1)))) :=
    commute_tUnit_range (by omega) (by omega)
  set A : (ScaledAlgebra n q e v)ˣ := wordElem (List.range' j (i - 1 - j))
  set B : (ScaledAlgebra n q e v)ˣ := wordElem (List.range' (i + 1) (k - (i + 1)))
  have hmid : (wordElem [i - 1, i] : (ScaledAlgebra n q e v)ˣ) = tUnit (i - 1) * tUnit i := by
    simp [wordElem]
  rw [hsplit, wordElem_append, wordElem_append, hmid]
  calc tUnit i * (A * (tUnit (i - 1) * tUnit i * B))
      = A * (tUnit i * tUnit (i - 1) * tUnit i * B) := by
        rw [← mul_assoc, hfar.eq]; group
    _ = A * (tUnit (i - 1) * tUnit i * (tUnit (i - 1) * B)) := by rw [← hb]; group
    _ = _ := by rw [hlow.eq]; simp only [A, B, mul_assoc]

/-- A letter below `k - 1` keeps the span of the normal products. -/
theorem tUnit_mul_mem_normalSpan {k : ℕ} (hk : k ≤ n + 1) {i : ℕ} (hi : i + 1 < k)
    {a : ScaledAlgebra n q e v} (ha : a ∈ normalSpan n q e v k) :
    ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) * a ∈ normalSpan n q e v k := by
  induction k generalizing i a with
  | zero => omega
  | succ k ih =>
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, ⟨j, hj, w, hw, rfl⟩, rfl⟩ := hx
      have hwM := wordElem_mem_normalSpan (n := n) (q := q) (e := e) (v := v) hw
      rcases lt_trichotomy (i + 1) j with h | h | h
      · rw [← Units.val_mul, wordElem_append, ← mul_assoc,
          (commute_tUnit_range h (by omega)).eq, mul_assoc, Units.val_mul, Units.val_mul]
        exact range_mul_mem_normalSpan hj (ih (by omega) (by omega) hwM)
      · refine Submodule.subset_span ⟨List.range' i (k - i) ++ w, ⟨i, by omega, w, hw, rfl⟩, ?_⟩
        subst h
        rw [show k - i = k - (i + 1) + 1 by omega, List.range'_succ]
        simp [wordElem]
      · rcases eq_or_ne i j with rfl | hij
        · have hq2 : ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) *
              ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) =
              ((v : K) - ↑v⁻¹) • ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) + 1 := by
            have h' := (hecke_inv (tUnit_quadratic (q := q) (e := e) (v := v)
              (show i < n by omega))).1
            rw [mul_sub, sub_eq_iff_eq_add] at h'
            rw [h', Algebra.smul_def, Algebra.commutes, add_comm]
          have hrun : List.range' i (k - i) = i :: List.range' (i + 1) (k - (i + 1)) := by
            rw [show k - i = k - (i + 1) + 1 by omega, List.range'_succ]
          have hval : ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) *
              ((wordElem (List.range' i (k - i) ++ w) : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) =
              ((v : K) - ↑v⁻¹) •
                ((wordElem (List.range' i (k - i) ++ w) : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) +
              ((wordElem (List.range' (i + 1) (k - (i + 1)) ++ w) : (ScaledAlgebra n q e v)ˣ) :
                ScaledAlgebra n q e v) := by
            simp only [hrun, List.cons_append, wordElem, List.map_cons, List.prod_cons,
              Units.val_mul]
            rw [← mul_assoc, hq2, add_mul, smul_mul_assoc, one_mul]
          rw [hval]
          exact add_mem (Submodule.smul_mem _ _ (wordElem_mem_normalSpan ⟨i, hj, w, hw, rfl⟩))
            (wordElem_mem_normalSpan ⟨i + 1, by omega, w, hw, rfl⟩)
        · rw [← Units.val_mul, wordElem_append, ← mul_assoc,
            tUnit_mul_range (by omega) (by omega) (by omega), mul_assoc, Units.val_mul,
            Units.val_mul]
          exact range_mul_mem_normalSpan hj (ih (by omega) (by omega) hwM)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

/-- The sums `∑ f_(b,w)(X) Y^b T_w` over the normal words `w`. -/
def normalForm (n : ℕ) (q e v : Kˣ) :
    ((Exponent n × normalWords (n + 1)) →₀ Laurent K n) →ₗ[K] ScaledAlgebra n q e v :=
  Finsupp.lsum K fun p => LinearMap.mulRight K ((yLaurent (mon p.1) : ScaledAlgebra n q e v) *
    ((wordElem p.2.1 : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)) ∘ₗ
      (scaledOfLaurent (K := K) (n := n) (q := q) (e := e) (v := v)).toLinearMap

/-- The normal form of a single term. -/
theorem normalForm_single (p : Exponent n × normalWords (n + 1)) (f : Laurent K n) :
    normalForm n q e v (Finsupp.single p f) = scaledOfLaurent f * ((yLaurent (mon p.1) :
      ScaledAlgebra n q e v) * ((wordElem p.2.1 : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)) := by
  simp [normalForm, mul_assoc]

/-- A Laurent polynomial in the `X` keeps the normal forms. -/
theorem ofLaurent_mul_mem_range (g : Laurent K n) {a : ScaledAlgebra n q e v}
    (ha : a ∈ LinearMap.range (normalForm n q e v)) :
    scaledOfLaurent g * a ∈ LinearMap.range (normalForm n q e v) := by
  obtain ⟨l, rfl⟩ := ha
  induction l using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, mul_add]; exact add_mem hx hy
  | single p f => exact ⟨Finsupp.single p (g * f), by
      rw [normalForm_single, normalForm_single, map_mul, mul_assoc]⟩

/-- A function of the `Y` before a normal product is a normal form. -/
theorem yLaurent_mul_mem_range (g : Laurent K n) {a : ScaledAlgebra n q e v}
    (ha : a ∈ normalSpan n q e v (n + 1)) :
    yLaurent g * a ∈ LinearMap.range (normalForm n q e v) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f h hf hh => rw [map_add, add_mul]; exact add_mem hf hh
    | single b c => exact ⟨Finsupp.single (b, ⟨w, hw⟩) (c • 1), by
        rw [normalForm_single, map_smul, map_one, smul_one_mul, ← smul_mul_assoc,
          ← map_smul yLaurent]
        simp [mon, AddMonoidAlgebra.smul_single]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

/-- The rule that moves `T_(i+1)` to the right of `f(Y)`. -/
theorem tUnit_mul_yLaurent (i : Fin n) (f : Laurent K n) :
    ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) * yLaurent f =
      yLaurent (simpleSwap i f) * ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) -
        ((v : K) - ↑v⁻¹) •
          yLaurent (invertVars (dividedDifference i (invertVars (simpleSwap i f)))) := by
  have hswap : ∀ g : Laurent K n, simpleSwap i (invertVars g) = invertVars (simpleSwap i g) :=
    fun g => AlgHom.congr_fun (φ₁ := (simpleSwap i).toAlgHom.comp invertVars.toAlgHom)
      (φ₂ := (invertVars (K := K) (n := n)).toAlgHom.comp (simpleSwap i).toAlgHom)
      (laurent_algHom_ext fun j => by simp [invertVars_mon, simpleSwap_mon]) g
  have hsq : simpleSwap i (simpleSwap i f) = f :=
    AlgHom.congr_fun (φ₁ := (simpleSwap i).toAlgHom.comp (simpleSwap i).toAlgHom)
      (φ₂ := AlgHom.id K _) (laurent_algHom_ext fun j => by
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, simpleSwap_mon, AlgHom.id_apply]
        exact congrArg mon (funext fun l => congrArg (eps j) (Equiv.swap_apply_self _ _ l))) f
  have h := congrArg (fun H => (reverseHom H).unop)
    (tUnit_mul_ofLaurent (q := q) (e := e) (v := v) i (invertVars (simpleSwap i f)))
  simp only [map_mul, map_add, map_smul, MulOpposite.unop_mul, MulOpposite.unop_add,
    MulOpposite.unop_smul, reverseHom_ofLaurent, invertVars_invertVars, hswap, hsq,
    show (reverseHom ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)).unop =
      ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) from
      congrArg (fun u => MulOpposite.unop (Units.val u)) (reverseHom_apply.2.2 (i : ℕ))] at h
  rw [h, add_sub_cancel_right]

/-- The inverse of a letter is the letter minus a scalar. -/
theorem val_inv_tUnit {i : ℕ} (hi : i < n) :
    ((↑(tUnit i : (ScaledAlgebra n q e v)ˣ)⁻¹ : ScaledAlgebra n q e v)) =
      ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) -
        algebraMap K _ ((v : K) - ↑v⁻¹) :=
  Units.inv_eq_of_mul_eq_one_right (hecke_inv (tUnit_quadratic hi)).1

/-- Left multiplication by `T_i`, `π` and `π⁻¹` keeps the normal forms. -/
theorem generators_mul_mem_range {a : ScaledAlgebra n q e v}
    (ha : a ∈ LinearMap.range (normalForm n q e v)) :
    (∀ i < n, ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) * a ∈
        LinearMap.range (normalForm n q e v)) ∧
      ((piUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) * a ∈
        LinearMap.range (normalForm n q e v) ∧
      (↑(piUnit : (ScaledAlgebra n q e v)ˣ)⁻¹ : ScaledAlgebra n q e v) * a ∈
        LinearMap.range (normalForm n q e v) := by
  set R := LinearMap.range (normalForm n q e v)
  -- on the products without `X`
  let S : Submodule K (ScaledAlgebra n q e v) := Submodule.span K
    (Set.range fun p : Exponent n × normalWords (n + 1) => (yLaurent (mon p.1) :
      ScaledAlgebra n q e v) * ((wordElem p.2.1 : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v))
  have hSR : S ≤ R := Submodule.span_le.2 fun _ ⟨p, hp⟩ =>
    hp ▸ yLaurent_mul_mem_range _ (wordElem_mem_normalSpan p.2.2)
  have hY : ∀ (g : Laurent K n), ∀ x ∈ normalSpan n q e v (n + 1), yLaurent g * x ∈ S := by
    intro g x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      induction g using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add f h hf hh => rw [map_add, add_mul]; exact add_mem hf hh
      | single b c =>
        rw [show (AddMonoidAlgebra.single b c : Laurent K n) = c • mon b by
          simp [mon, AddMonoidAlgebra.smul_single], map_smul, smul_mul_assoc]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(b, ⟨w, hw⟩), rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  have hT : ∀ i < n, ∀ x ∈ S, ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) * x ∈ S := by
    intro i hi x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      have hw := wordElem_mem_normalSpan (n := n) (q := q) (e := e) (v := v) p.2.2
      rw [← mul_assoc, tUnit_mul_yLaurent ⟨i, hi⟩, sub_mul, mul_assoc, smul_mul_assoc]
      exact sub_mem (hY _ _ (tUnit_mul_mem_normalSpan le_rfl (by omega) hw))
        (Submodule.smul_mem _ _ (hY _ _ hw))
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  have hy0 : ∀ (g : Laurent K n), ∀ x ∈ S, yLaurent g * x ∈ S := by
    intro g x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      rw [← mul_assoc, ← map_mul]
      exact hY _ _ (wordElem_mem_normalSpan p.2.2)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  have hdown : ∀ k ≤ n, ∀ x ∈ S,
      ((Words.down tUnit k : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) * x ∈ S ∧
        (↑(Words.down tUnit k : (ScaledAlgebra n q e v)ˣ)⁻¹ : ScaledAlgebra n q e v) * x ∈ S := by
    intro k
    induction k with
    | zero => intro _ x hx; simp [Words.down, hx]
    | succ k ih =>
      intro hk x hx
      constructor
      · rw [Words.down, Units.val_mul, mul_assoc]
        exact hT k (by omega) _ (ih (by omega) x hx).1
      · rw [Words.down, mul_inv_rev, Units.val_mul, mul_assoc, val_inv_tUnit (by omega), sub_mul,
          ← Algebra.smul_def]
        exact (ih (by omega) _ (sub_mem (hT k (by omega) x hx) (Submodule.smul_mem _ _ hx))).2
  have hyv : ∀ j : Fin (n + 1), (yLaurent (mon (eps j)) : ScaledAlgebra n q e v) =
      (y j : (ScaledAlgebra n q e v)ˣ) := yLaurent_mon_eps
  have hpi : ∀ x ∈ S, ((piUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) * x ∈ S ∧
      (↑(piUnit : (ScaledAlgebra n q e v)ˣ)⁻¹ : ScaledAlgebra n q e v) * x ∈ S := fun x hx => by
    have h : (piUnit : (ScaledAlgebra n q e v)ˣ) = y (0 : Fin (n + 1)).val * (Words.down tUnit n)⁻¹ :=
      eq_mul_inv_of_mul_eq rfl
    constructor
    · rw [h, Units.val_mul, mul_assoc, ← hyv]
      exact hy0 _ _ (hdown n le_rfl x hx).2
    · rw [h, mul_inv_rev, inv_inv, Units.val_mul, mul_assoc,
        ← algHom_invertVars_mon_eps _ (hyv 0)]
      exact (hdown n le_rfl _ (hy0 _ x hx)).1
  obtain ⟨l, rfl⟩ := ha
  induction l using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, mul_add]
    exact ⟨fun i hi => add_mem (hx.1 i hi) (hy.1 i hi), add_mem hx.2.1 hy.2.1,
      add_mem hx.2.2 hy.2.2⟩
  | single p f =>
    rw [normalForm_single]
    set x := (yLaurent (mon p.1) : ScaledAlgebra n q e v) *
      ((wordElem p.2.1 : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)
    have hx : x ∈ S := Submodule.subset_span ⟨p, rfl⟩
    refine ⟨fun i hi => ?_, ?_, ?_⟩
    · rw [← mul_assoc, tUnit_mul_ofLaurent ⟨i, hi⟩, add_mul, mul_assoc, smul_mul_assoc]
      exact add_mem (ofLaurent_mul_mem_range _ (hSR (hT i hi x hx)))
        (Submodule.smul_mem _ _ (ofLaurent_mul_mem_range _ (hSR hx)))
    · rw [← mul_assoc, piUnit_mul_ofLaurent, mul_assoc]
      exact ofLaurent_mul_mem_range _ (hSR (hpi x hx).1)
    · obtain ⟨g, rfl⟩ := (scaledShift q e).surjective f
      have hcomm : (↑(piUnit : (ScaledAlgebra n q e v)ˣ)⁻¹ : ScaledAlgebra n q e v) *
          scaledOfLaurent (scaledShift q e g) =
          scaledOfLaurent g * (↑(piUnit : (ScaledAlgebra n q e v)ˣ)⁻¹ : ScaledAlgebra n q e v) := by
        rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, piUnit_mul_ofLaurent,
          Units.mul_inv_cancel_right]
      rw [← mul_assoc, hcomm, mul_assoc]
      exact ofLaurent_mul_mem_range _ (hSR (hpi x hx).2)

/-- The empty word is normal. -/
theorem nil_mem_normalWords : ∀ k, ([] : List ℕ) ∈ normalWords k
  | 0 => rfl
  | k + 1 => ⟨k, le_rfl, [], nil_mem_normalWords k, by simp⟩

/-- **The algebra is spanned by the normal forms.** -/
theorem normalForm_surjective : Function.Surjective (normalForm n q e v) := by
  intro a
  have key : ∀ a : ScaledAlgebra n q e v, ∀ b ∈ LinearMap.range (normalForm n q e v),
      a * b ∈ LinearMap.range (normalForm n q e v) := by
    intro a
    induction a using algebra_induction with
    | hc c => intro b hb; rw [← Algebra.smul_def]; exact Submodule.smul_mem _ c hb
    | hadd a a' ha ha' => intro b hb; rw [add_mul]; exact add_mem (ha b hb) (ha' b hb)
    | hmul a a' ha ha' => intro b hb; rw [mul_assoc]; exact ha _ (ha' b hb)
    | ht i hi => intro b hb; exact (generators_mul_mem_range hb).1 i hi
    | hx =>
      intro b hb
      rw [← Words.lift_zero tUnit xUnit, ← x, ← Fin.val_zero (n + 1), ← ofLaurent_mon_eps]
      exact ofLaurent_mul_mem_range _ hb
    | hxi =>
      intro b hb
      rw [← Words.lift_zero tUnit xUnit, ← x, ← Fin.val_zero (n + 1),
        ← algHom_invertVars_mon_eps _ (ofLaurent_mon_eps (0 : Fin (n + 1)))]
      exact ofLaurent_mul_mem_range _ hb
    | hp => intro b hb; exact (generators_mul_mem_range hb).2.1
    | hpi => intro b hb; exact (generators_mul_mem_range hb).2.2
  have hone : (1 : ScaledAlgebra n q e v) ∈ LinearMap.range (normalForm n q e v) :=
    ⟨Finsupp.single (0, ⟨[], nil_mem_normalWords (n + 1)⟩) 1, by
      simp [normalForm_single, mon_zero, wordElem]⟩
  simpa using key a 1 hone

/-! ### The permutations of the normal words -/

/-- The exchange of `i` and `i + 1`, and `1` outside the range. -/
def letterPerm (n i : ℕ) : Equiv.Perm (Fin (n + 1)) :=
  if h : i < n then Equiv.swap (⟨i, h⟩ : Fin n).castSucc (⟨i, h⟩ : Fin n).succ else 1

/-- The permutation by which a word acts on exponents at `v = 1`. -/
def wordPerm (n : ℕ) : List ℕ → Equiv.Perm (Fin (n + 1))
  | [] => 1
  | i :: w => wordPerm n w * letterPerm n i

/-- The permutation of a concatenation. -/
theorem wordPerm_append (u w : List ℕ) : wordPerm n (u ++ w) = wordPerm n w * wordPerm n u := by
  induction u with
  | nil => simp [wordPerm]
  | cons i u ih => rw [List.cons_append, wordPerm, wordPerm, ih, mul_assoc]

/-- A normal word fixes the places from `k` on. -/
theorem wordPerm_apply_of_le {k : ℕ} (hk : k ≤ n + 1) {w : List ℕ} (hw : w ∈ normalWords k)
    {l : Fin (n + 1)} (hl : k ≤ l) : wordPerm n w l = l := by
  induction k generalizing w with
  | zero => rw [Set.mem_singleton_iff.1 hw]; rfl
  | succ k ih =>
    obtain ⟨j, hj, w, hw', rfl⟩ := hw
    have hrun : ∀ m j', j' + m ≤ k → wordPerm n (List.range' j' m) l = l := fun m => by
      induction m with
      | zero => intro j' _; rfl
      | succ m ihm =>
        intro j' hm
        rw [List.range'_succ, wordPerm, Equiv.Perm.mul_apply, letterPerm, dif_pos (by omega),
          Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
            (by simp [Fin.ext_iff]; omega)]
        exact ihm _ (by omega)
    rw [wordPerm_append, Equiv.Perm.mul_apply, hrun _ j (by omega), ih (by omega) hw' (by omega)]

/-- A run carries its first place to the place after its last. -/
theorem wordPerm_range_apply {j m : ℕ} (h : j + m ≤ n) :
    wordPerm n (List.range' j m) ⟨j, by omega⟩ = ⟨j + m, by omega⟩ := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    rw [List.range'_succ, wordPerm, Equiv.Perm.mul_apply, letterPerm, dif_pos (by omega),
      show (⟨j, by omega⟩ : Fin (n + 1)) = (⟨j, by omega⟩ : Fin n).castSucc from rfl,
      Equiv.swap_apply_left]
    exact (ih (j := j + 1) (by omega)).trans (Fin.ext (by simp; omega))

/-- Different normal words have different permutations. -/
theorem wordPerm_injOn {k : ℕ} (hk : k ≤ n + 1) : Set.InjOn (wordPerm n) (normalWords k) := by
  induction k with
  | zero => intro u hu w hw _; rw [Set.mem_singleton_iff.1 hu, Set.mem_singleton_iff.1 hw]
  | succ k ih =>
    rintro _ ⟨j, hj, u, hu, rfl⟩ _ ⟨j', hj', u', hu', rfl⟩ h
    rw [wordPerm_append, wordPerm_append] at h
    have hend : ∀ {i : ℕ} (hi : i ≤ k) {w}, w ∈ normalWords k →
        (wordPerm n w * wordPerm n (List.range' i (k - i))) ⟨i, by omega⟩ =
          (⟨k, by omega⟩ : Fin (n + 1)) := fun {i} hi {w} hw => by
      rw [Equiv.Perm.mul_apply, wordPerm_range_apply (by omega),
        wordPerm_apply_of_le (by omega) hw (by simp; omega)]
      exact Fin.ext (by simp; omega)
    have e1 := hend hj hu
    rw [h] at e1
    have hjj : j = j' := congrArg Fin.val
      ((wordPerm n u' * wordPerm n (List.range' j' (k - j'))).injective
        (e1.trans (hend hj' hu').symm))
    subst hjj
    rw [ih (by omega) hu hu' (mul_right_cancel h)]

/-- The operator of a word. -/
def wordOperator (v : Kˣ) (w : List ℕ) : (Module.End K (Laurent K n))ˣ :=
  (w.map (heckeUnit v)).prod

/-- The operator of a word at `v = 1` permutes the variables. -/
theorem wordOperator_one_mon (w : List ℕ) (a : Exponent n) :
    (wordOperator (1 : Kˣ) w).val (mon a) = mon (a ∘ wordPerm n w) := by
  induction w generalizing a with
  | nil => simp [wordOperator, wordPerm]
  | cons i w ih =>
    rw [wordOperator, List.map_cons, List.prod_cons, Units.val_mul, Module.End.mul_apply,
      ← wordOperator, ih, wordPerm, Equiv.Perm.coe_mul, ← Function.comp_assoc, letterPerm]
    split_ifs with hi
    · rw [heckeUnit_one_mon hi]
      rfl
    · rw [heckeUnit, dif_neg hi, Units.val_one, Module.End.one_apply]
      rfl

/-- The algebra element of a word acts by its operator. -/
theorem polynomialRep_wordElem (w : List ℕ) :
    scaledRep n q e v ((wordElem w : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) =
      (wordOperator v w).val := by
  refine congrArg Units.val (?_ : Units.map
    (scaledRep n q e v : ScaledAlgebra n q e v →* Module.End K (Laurent K n)) (wordElem w) = _)
  rw [wordElem, map_list_prod, List.map_map, wordOperator]
  exact congrArg List.prod (List.map_congr_left fun i _ => (polynomialRep_units n q e v).2.2 i)

/-- The polynomial representation is faithful for `q = r²` with `r`, `v` the two variables. -/
theorem polynomialRep_injective {r v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
    (hr : (r : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0))
    (hv : (v : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1)) (n : ℕ) :
    Function.Injective (scaledRep n (r ^ 2) 1 v) := by
  set K := FractionRing (MvPolynomial (Fin 2) ℚ)
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨l, rfl⟩ := normalForm_surjective a
  have hsq : ((r ^ 2 : Kˣ) : K) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0 ^ 2) := by
    rw [Units.val_pow_eq_pow_val, hr, map_pow]
  have hq := hasValueAtOne_zpow (X 0 ^ 2) hsq (by simp [substOne])
  have hq1 : ∀ m : ℤ, (r ^ 2) ^ m = 1 → m = 0 := fun m h =>
    ((independentParameters_sq_variables hr hv).eq_zero (a := m) (b := 0) (by simpa using h)).1
  have hspec : ∀ w : List ℕ, SpecializesAtOne (K := K) (n := n) (wordOperator v w).val
      (wordOperator (1 : Kˣ) w).val := fun w => by
    induction w with
    | nil => exact fun _ _ h => h
    | cons i w ih => exact (specializesAtOne_heckeUnit hv i).1.mul ih
  have key := eq_zero_of_sum_normalForm_eq_zero hv hq (e := 1)
    (fun m => by simpa using hasValueAtOne_one (K := K))
    l.support (fun p => p.1)
    (fun p => wordPerm n p.2.1)
    (fun p _ p' _ h => Prod.ext (Prod.ext_iff.1 h).1
      (Subtype.ext (wordPerm_injOn le_rfl p.2.2 p'.2.2 (Prod.ext_iff.1 h).2)))
    (fun p => (wordOperator v p.2.1).val) (fun p => (wordOperator (1 : Kˣ) p.2.1).val)
    (fun p _ => hspec _) (fun p _ b => wordOperator_one_mon _ b) l
    (fun p _ p' _ h => funext fun k => by
      have h' := h (eps k)
      simp only [translationChar_mon, one_zpow, one_mul, Units.val_inj, eps, Pi.single_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h'
      have := hq1 (-p.1 k - -p'.1 k) (by rw [zpow_sub, h', mul_inv_cancel])
      omega)
    fun g => by
      have h := LinearMap.congr_fun ha g
      simp only [normalForm, Finsupp.lsum_apply, Finsupp.sum, map_sum, LinearMap.sum_apply,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply, map_mul,
        Module.End.mul_apply, polynomialRep_ofLaurent, polynomialRep_wordElem,
        LinearMap.zero_apply] at h
      exact h
  have hl : l = 0 := Finsupp.ext fun p => by
    by_contra hp
    exact hp (key p (Finsupp.mem_support_iff.2 hp))
  rw [hl, map_zero]

end DAHA.TypeA
