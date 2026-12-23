/-
Products of forms pulled back from the factors of a power of a vector space.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial

/-!
# Products of forms on the factors of a power

The product `π₁*α₁ ∧ ⋯ ∧ πₘ*αₘ` of alternating forms on the factors of a power of a vector space
is multilinear, and on vectors of the factors, put one after another, its value is the product of
the values of the factors.

## Main definitions

* `BVBFV.Kernel.blockWedge α`: the product.

## Main results

* `BVBFV.Kernel.blockWedgeMultilinear`: the product as a multilinear map.
* `BVBFV.Kernel.exists_vectors`: the value on vectors of the factors.
-/

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.Kernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {d : Fin m → ℕ}

/-- The product `π₁*α₁ ∧ ⋯ ∧ πₘ*αₘ` of forms on the factors of a power of a vector space. -/
def blockWedge (α : ∀ k, E [⋀^Fin (d k)]→L[ℝ] ℝ) : (Fin m → E) [⋀^Fin (∑ k, d k)]→L[ℝ] ℝ :=
  wedgeForm (∑ k, d k) (List.ofFn fun k =>
    ⟨d k, (α k).compContinuousLinearMap (ContinuousLinearMap.proj k)⟩)

/-- The degree of the list of the factors. -/
theorem degreeSum_ofFn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ∀ k, V [⋀^Fin (d k)]→L[ℝ] ℝ) :
    degreeSum (List.ofFn fun k => (⟨d k, f k⟩ : HomForm V)) = ∑ k, d k := by
  rw [List.ofFn_eq_map, degreeSum_map_mk, ← List.ofFn_eq_map, List.sum_ofFn]

/-- In the list of the values of a dependent function only one entry depends on a given value. -/
theorem exists_ofFn_update_eq {A : Fin m → Type*} {T : Type*} (F : ∀ k, A k → T) (α : ∀ k, A k)
    (p : Fin m) : ∃ pre post : List T, ∀ a : A p,
      (List.ofFn fun k => F k (Function.update α p a k)) = pre ++ F p a :: post := by
  obtain ⟨s, t, h⟩ := List.append_of_mem (List.mem_finRange p)
  have hn : (s ++ p :: t).Nodup := h ▸ List.nodup_finRange m
  have hs : p ∉ s := fun hp => (List.nodup_append.1 hn).2.2 p hp p List.mem_cons_self rfl
  have ht : p ∉ t := (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1
  refine ⟨s.map fun k => F k (α k), t.map fun k => F k (α k), fun a => ?_⟩
  have hF : ∀ l : List (Fin m), p ∉ l →
      (l.map fun k => F k (Function.update α p a k)) = l.map fun k => F k (α k) := fun l hl =>
    List.map_congr_left fun k hk => by
      have hkp : k ≠ p := fun h => hl (h ▸ hk)
      rw [Function.update_of_ne hkp]
  rw [List.ofFn_eq_map, h, List.map_append, List.map_cons, hF s hs, hF t ht, Function.update_self]

/-- The product is a smooth function of the factors. -/
theorem contDiff_blockWedge {r : WithTop ℕ∞} :
    ContDiff ℝ r (blockWedge : (∀ k, E [⋀^Fin (d k)]→L[ℝ] ℝ) → _) := by
  refine contDiffOn_univ.1 ((contDiffOn_wedgeForm d (fun k α => (α k).compContinuousLinearMap
    (ContinuousLinearMap.proj k)) (List.finRange m) fun k _ => ?_).congr fun α _ => ?_)
  · exact ((ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.proj k) :
      (E [⋀^Fin (d k)]→L[ℝ] ℝ) →L[ℝ] (Fin m → E) [⋀^Fin (d k)]→L[ℝ] ℝ).contDiff.comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun k => E [⋀^Fin (d k)]→L[ℝ] ℝ) k).contDiff).contDiffOn
  · rw [blockWedge, List.ofFn_eq_map]

variable (E d) in
/-- The product as a multilinear map. -/
def blockWedgeMultilinear : ContinuousMultilinearMap ℝ (fun k => E [⋀^Fin (d k)]→L[ℝ] ℝ)
    ((Fin m → E) [⋀^Fin (∑ k, d k)]→L[ℝ] ℝ) where
  toFun := blockWedge
  cont := (contDiff_blockWedge (r := 0)).continuous
  map_update_add' α p a a' := ContinuousAlternatingMap.ext fun w => by
    rename_i i
    rw [Subsingleton.elim i (instDecidableEqFin m)]
    obtain ⟨pre, post, h⟩ := exists_ofFn_update_eq (fun k (a : E [⋀^Fin (d k)]→L[ℝ] ℝ) =>
      (⟨d k, a.compContinuousLinearMap (ContinuousLinearMap.proj k)⟩ : HomForm (Fin m → E))) α p
    simp only [blockWedge, ContinuousAlternatingMap.add_apply, wedgeForm_apply, h]
    exact wedgeValue_add pre post (a.compContinuousLinearMap (ContinuousLinearMap.proj p))
      (a'.compContinuousLinearMap (ContinuousLinearMap.proj p)) w
  map_update_smul' α p c a := ContinuousAlternatingMap.ext fun w => by
    rename_i i
    rw [Subsingleton.elim i (instDecidableEqFin m)]
    obtain ⟨pre, post, h⟩ := exists_ofFn_update_eq (fun k (a : E [⋀^Fin (d k)]→L[ℝ] ℝ) =>
      (⟨d k, a.compContinuousLinearMap (ContinuousLinearMap.proj k)⟩ : HomForm (Fin m → E))) α p
    simp only [blockWedge, ContinuousAlternatingMap.smul_apply, wedgeForm_apply, h]
    exact wedgeValue_smul pre post c (a.compContinuousLinearMap (ContinuousLinearMap.proj p)) w

/-- **Vectors of the factors**, put one after another, have as value of the product the product of
the values of the factors. -/
theorem exists_vectors (v : ∀ k, Fin (d k) → E) :
    ∃ w : Fin (∑ k, d k) → Fin m → E, ∀ α : ∀ k, E [⋀^Fin (d k)]→L[ℝ] ℝ,
      blockWedge α w = ∏ k, α k (v k) := by
  simp only [blockWedge, wedgeForm_apply]
  induction m with
  | zero =>
    refine ⟨fun _ => 0, fun α => ?_⟩
    rw [List.ofFn_zero, Fin.prod_univ_zero]
    rfl
  | succ m ih =>
    obtain ⟨w, hw⟩ := ih (d := fun k => d k.succ) fun k => v k.succ
    let A : E × (Fin m → E) →L[ℝ] Fin (m + 1) → E := ContinuousLinearMap.pi fun k =>
      Fin.cases (ContinuousLinearMap.fst ℝ E (Fin m → E))
        (fun k => (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ E (Fin m → E))) k
    have hsum : ∑ k, d k = d 0 + ∑ k : Fin m, d k.succ := Fin.sum_univ_succ d
    refine ⟨(A ∘ Fin.append (fun i => (v 0 i, 0)) fun j => (0, w j)) ∘ Fin.cast hsum, fun α => ?_⟩
    have hlist : (List.ofFn fun k => (⟨d k, (α k).compContinuousLinearMap
        (ContinuousLinearMap.proj k)⟩ : HomForm (Fin (m + 1) → E))).map (HomForm.comp · A) =
        ([⟨d 0, α 0⟩] : List (HomForm E)).map (fun a => (⟨a.1, a.2.compContinuousLinearMap
            (ContinuousLinearMap.fst ℝ E (Fin m → E))⟩ : HomForm (E × (Fin m → E)))) ++
          (List.ofFn fun k : Fin m => (⟨d k.succ, (α k.succ).compContinuousLinearMap
            (ContinuousLinearMap.proj k)⟩ : HomForm (Fin m → E))).map fun a =>
              (⟨a.1, a.2.compContinuousLinearMap (ContinuousLinearMap.snd ℝ E (Fin m → E))⟩ :
                HomForm (E × (Fin m → E))) := by
      rw [List.ofFn_succ, List.map_cons, List.map_ofFn, List.map_ofFn]
      rfl
    rw [← wedgeValue_congr_cast, ← wedgeValue_map_comp, hlist,
      wedgeValue_fst_snd _ _ (by rfl) (degreeSum_ofFn _), hw, Fin.prod_univ_succ,
      wedgeValue_singleton_apply]

end BVBFV.Kernel
