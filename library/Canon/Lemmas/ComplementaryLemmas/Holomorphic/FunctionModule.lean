import Canon.Lemmas.ComplementaryLemmas.Holomorphic.Germs
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono

/-!
# The module of holomorphic functions on the complex line

The holomorphic functions are the module over the differential operators on the complex line with
the generator `1` and the one relation `d/dz`. For the filtration by the order of operators the
associated graded module is concentrated in degree zero, and its annihilator is a radical ideal.

## Main results

* `ComplementaryLemmas.Holomorphic.Line.exact_valueAtOne`
* `ComplementaryLemmas.Holomorphic.Line.hasRegularFiltration_functionModule`
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace DerivedGeometry
open ClassicalLanglands.DerivedTensor
open scoped Manifold ContDiff

namespace ComplementaryLemmas.Holomorphic.Line

variable {U V W : Opens ℂ} {x : TopCat.of ℂ}

/-- The map from the differential operators to the functions that takes the value at `1`. -/
def valueAtOne : SheafOfModules.unit (operatorSheaf 𝓘(ℂ) ℂ) ⟶ functionModule 𝓘(ℂ) ℂ :=
  CyclicModule.ofGlobal (functionModule 𝓘(ℂ) ℂ) (1 : Fn ⊤)

theorem valueAtOne_app (Q : Op U) :
    (valueAtOne.val.app (op U) Q : Fn U) = Q.app le_rfl 1 :=
  rfl

instance : Epi valueAtOne := by
  have h : Epi valueAtOne.val := PresheafOfModules.epi_of_surjective fun U => fun f =>
    ⟨mulOp U.unop f, mul_one (M := Fn U.unop) f⟩
  exact (SheafOfModules.forget _).epi_of_epi_map h

theorem firstOrder_one_zero : firstOrder 1 0 = partialOp ⊤ := by
  rw [firstOrder, map_one, map_zero, one_mul, add_zero]

theorem partialOp_app_one (h : V ≤ U) : (partialOp U).app h 1 = 0 :=
  (derivative V).map_one_eq_zero

theorem firstOrderMap_comp_valueAtOne : firstOrderMap 1 0 ≫ valueAtOne = 0 := by
  refine (SheafOfModules.unitHomEquiv _).injective (PresheafOfModules.sections_ext _ _ fun U => ?_)
  change (1 * restrictOp le_top (firstOrder 1 0) : Op U.unop).app le_rfl (1 : Fn U.unop) = 0
  rw [firstOrder_one_zero, one_mul]
  exact partialOp_app_one le_rfl

/-- An operator that kills `1` is a multiple of the derivative. -/
theorem exists_eq_mul_partialOp {n : ℕ} {Q : Op U} (hQ : HasOrderLE n Q) (h : Q.app le_rfl 1 = 0) :
    ∃ T : Op U, Q = T * partialOp U := by
  obtain ⟨a, ha⟩ := hQ.exists_eq_sum
  let T := ∑ i ∈ Finset.range n, mulOp U (a (i + 1)) * partialOp U ^ i
  have h1 : Q = T * partialOp U + mulOp U (a 0) := by
    rw [ha, Finset.sum_range_succ', pow_zero, mul_one, Finset.sum_mul]
    simp only [mul_assoc, pow_succ]
  have h2 : a 0 = 0 := by
    rw [h1] at h
    change T.app le_rfl ((partialOp U).app le_rfl 1) + a 0 * 1 = 0 at h
    rwa [partialOp_app_one, map_zero, zero_add, mul_one] at h
  exact ⟨T, by rw [h1, h2, map_zero, add_zero]⟩

theorem exists_restrictOp_eq_mul_partialOp (hx : x ∈ U) (Q : Op U)
    (h : moduleGerm (functionModule 𝓘(ℂ) ℂ).val U x hx (Q.app le_rfl 1) = 0) :
    ∃ (V : Opens ℂ) (hV : V ≤ U) (_ : x ∈ V) (T : Op V), restrictOp hV Q = T * partialOp V := by
  obtain ⟨V, hV, hx', h2⟩ := (moduleGerm_eq_zero_iff hx _).1 h
  obtain ⟨W, hW, n, hn⟩ := Q.2.2 x hx
  have h3 : V ⊓ W ≤ U := inf_le_left.trans hV
  have h4 : HasOrderLE n (restrictOp h3 Q) := fun V' h => hn ⟨V', h.trans h3⟩ (h.trans inf_le_right)
  obtain ⟨T, hT⟩ := exists_eq_mul_partialOp h4 ((Q.restrict_app le_rfl h3 1).symm.trans
    ((congrArg (restrictFunctions 𝓘(ℂ) (inf_le_left : V ⊓ W ≤ V)) h2).trans (map_zero _)))
  exact ⟨V ⊓ W, h3, ⟨hx', hW⟩, T, hT⟩

theorem exact_valueAtOne :
    (ShortComplex.mk (firstOrderMap 1 0) valueAtOne firstOrderMap_comp_valueAtOne).Exact := by
  refine (SheafOfModules.exact_iff_stalkAb _).2 fun x =>
    (ShortComplex.ab_exact_iff _).2 fun t ht => ?_
  obtain ⟨U, hx, Q, rfl⟩ := SheafOfModules.exists_stalkGerm_eq t
  obtain ⟨V, hV, hx', T, hT⟩ := exists_restrictOp_eq_mul_partialOp hx Q
    ((SheafOfModules.stalkAb_map_stalkGerm valueAtOne U x hx Q).symm.trans ht)
  refine ⟨SheafOfModules.stalkGerm _ V x hx' T, ?_⟩
  refine (SheafOfModules.stalkAb_map_stalkGerm (firstOrderMap 1 0) V x hx' T).trans ?_
  have h6 : T * restrictOp le_top (firstOrder 1 0) = restrictOp hV Q := by
    rw [firstOrder_one_zero, restrictOp_partialOp, hT]
  exact (congrArg (SheafOfModules.stalkGerm (SheafOfModules.unit (operatorSheaf 𝓘(ℂ) ℂ)) V x
    hx') h6).trans
    (moduleGerm_res (M := (SheafOfModules.unit (operatorSheaf 𝓘(ℂ) ℂ)).val) hV hx' Q)

/-- The derivative is no right zero divisor. -/
theorem eq_zero_of_mul_partialOp {n : ℕ} {Q : Op U} (hQ : HasOrderLE n Q)
    (h : Q * partialOp U = 0) : Q = 0 := by
  obtain ⟨a, rfl⟩ := hQ.exists_eq_sum
  let b (i : ℕ) : Fn U := Nat.casesOn i 0 a
  have h0 : mulOp U (b 0) = 0 := map_zero _
  have h1 : ∑ i ∈ Finset.range (n + 2), mulOp U (b i) * partialOp U ^ i = 0 := by
    rw [Finset.sum_range_succ', h0, zero_mul, add_zero, ← h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h2 := eq_zero_of_sum_eq_zero (mulOp U) (mulOp_injective U) (partialOp_mul_coord U) h1 (i + 1)
    (Nat.succ_lt_succ (Finset.mem_range.1 hi))
  rw [show a i = 0 from h2, map_zero, zero_mul]

theorem eq_zero_of_mul_germ_partialOp {t : OpGerm x}
    (h : t * germ (Opens.mem_top x) (partialOp ⊤) = 0) : t = 0 := by
  obtain ⟨U, hx, Q, n, hQ, rfl⟩ := exists_germ_eq t
  rw [← germ_restrictOp le_top hx, restrictOp_partialOp, ← map_mul] at h
  obtain ⟨V, hV, hx', h1⟩ := exists_restrictOp_eq_zero h
  rw [map_mul, restrictOp_partialOp] at h1
  rw [← germ_restrictOp hV hx', eq_zero_of_mul_partialOp (hQ.restrictOp hV) h1, map_zero]

theorem generator_valueAtOne_ne_zero (x : TopCat.of ℂ) :
    CyclicModule.generator valueAtOne x ≠ 0 := fun h => by
  obtain ⟨V, hV, hx, h1⟩ := (moduleGerm_eq_zero_iff (Opens.mem_top x) _).1 h
  exact one_ne_zero (α := ℂ) (congrArg (fun f : Fn V => f ⟨x, hx⟩) h1)

/-- The stalks of the module of functions have an extension by the ring of operators. -/
theorem not_subsingleton_ext_functionModule (x : TopCat.of ℂ) :
    ¬ Subsingleton (Abelian.Ext (stalkObj (functionModule 𝓘(ℂ) ℂ).val x)
      (ModuleCat.of _ (OpGerm x)) 1) := by
  have h0 : CyclicModule.relation (firstOrderMap 1 0) x = germ (Opens.mem_top x) (partialOp ⊤) := by
    rw [relation_firstOrderMap, firstOrder_one_zero]
  refine CyclicModule.not_subsingleton_ext_one (CyclicModule.exists_smul_generator_eq valueAtOne)
    (CyclicModule.relation_smul_generator firstOrderMap_comp_valueAtOne x)
    (fun Q => CyclicModule.smul_generator_eq_zero exact_valueAtOne) (fun Q hQ => ?_)
    (fun Q hQ => ?_) (generator_valueAtOne_ne_zero x)
  · rw [h0] at hQ
    exact eq_zero_of_mul_germ_partialOp hQ
  · rw [relation_firstOrderMap] at hQ
    exact eq_zero_of_germ_firstOrder_mul (fun V f hf => by rwa [map_one, one_mul] at hf) hQ

theorem germ_mem_germsOfOrder {n : ℕ} (hx : x ∈ U) {Q : Op U} (hQ : HasOrderLE n Q) :
    germ hx Q ∈ germsOfOrder 𝓘(ℂ) ℂ x n :=
  ⟨U, hx, Q, fun V => hQ V.1 V.2, rfl⟩

theorem exists_of_mem_germsOfOrder {n : ℕ} {P : OpGerm x} (hP : P ∈ germsOfOrder 𝓘(ℂ) ℂ x n) :
    ∃ (U : Opens ℂ) (hx : x ∈ U) (Q : Op U), HasOrderLE n Q ∧ germ hx Q = P := by
  obtain ⟨U, hx, Q, hQ, h⟩ := hP
  exact ⟨U, hx, Q, fun V hV => hQ ⟨V, hV⟩, h⟩

/-- A cyclic module that is generated in each degree by the operators of order zero has a regular
filtration if it has no nilpotent symbols of degree zero. -/
theorem hasRegularFiltration_of_forall {D : Type*} [Ring D] {F : ℕ → Set D} {N : ModuleCat D}
    (e : N) (h₁ : ∀ (m : N) (j : ℕ), ∃ P ∈ F j, P • e = m)
    (h₂ : ∀ P ∈ F 0, ∀ r : ℕ, P ^ r • e = 0 → P = 0) : HasRegularFiltration F N := by
  have htop (m : N) (j : ℕ) : m ∈ generatedPiece F {(e, 0)} j := by
    obtain ⟨P, hP, rfl⟩ := h₁ m j
    exact AddSubgroup.subset_closure ⟨e, 0, Finset.mem_singleton_self _, j.zero_le, P, hP, rfl⟩
  refine ⟨{(e, 0)}, fun m => ⟨0, htop m 0⟩, fun i P hP h j m _ => ?_⟩
  obtain ⟨r, hr⟩ := h
  rcases i with - | i
  · rcases j with - | j
    · rw [h₂ P hP r (hr 0 e (htop e 0)), zero_smul]
      exact zero_mem _
    · rw [Nat.zero_add]
      exact htop _ _
  · rw [Nat.succ_add]
    exact htop _ _

/-- **The stalks of the module of holomorphic functions have a regular filtration.** -/
theorem hasRegularFiltration_functionModule (x : TopCat.of ℂ) :
    HasRegularFiltration (germsOfOrder 𝓘(ℂ) ℂ x) (stalkObj (functionModule 𝓘(ℂ) ℂ).val x) := by
  refine hasRegularFiltration_of_forall (CyclicModule.generator valueAtOne x) (fun m j => ?_)
    fun P hP r hr => ?_
  · obtain ⟨U, hx, f, rfl⟩ := exists_moduleGerm_eq m
    refine ⟨germ hx (mulOp U f), germ_mem_germsOfOrder hx (hasOrderLE_mulOp f _), ?_⟩
    exact (CyclicModule.ringGerm_smul_generator valueAtOne hx (mulOp U f)).trans
      (congrArg (moduleGerm (functionModule 𝓘(ℂ) ℂ).val U x hx) (mul_one (M := Fn U) f))
  · obtain ⟨U, hx, Q, hQ, rfl⟩ := exists_of_mem_germsOfOrder hP
    obtain ⟨a, ha⟩ := hQ.exists_eq_sum
    rw [Finset.sum_range_one, pow_zero, mul_one] at ha
    have h1 : moduleGerm (functionModule 𝓘(ℂ) ℂ).val U x hx (a 0 ^ r : Fn U) = 0 := by
      rw [ha, ← map_pow, ← map_pow] at hr
      exact ((CyclicModule.ringGerm_smul_generator valueAtOne hx (mulOp U (a 0 ^ r))).trans
        (congrArg (moduleGerm (functionModule 𝓘(ℂ) ℂ).val U x hx)
          (mul_one (a 0 ^ r)))).symm.trans hr
    obtain ⟨V, hV, hx', h2⟩ := (moduleGerm_eq_zero_iff hx _).1 h1
    have h3 : restrictFunctions 𝓘(ℂ) hV (a 0) = 0 := ContMDiffMap.ext fun y =>
      eq_zero_of_pow_eq_zero (congrArg (fun f : Fn V => f y) h2)
    rw [ha, ← germ_restrictOp hV hx', restrictOp_mulOp, h3, map_zero, map_zero]

end ComplementaryLemmas.Holomorphic.Line
