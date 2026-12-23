import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkData
import Canon.Lemmas.Bordism.Higher.Tangent

/-!
# The vectors of links and the combinations of box vectors

The vectors of a representative of a point of a link are a basis of the tangent vectors of its
cylinder, and a combination of box vectors is zero only for zero components in the directions it
uses when the vectors of the frame are independent.

## Main results

* `CobordismSingularities.Structured.Excision.IsLinkData.linearIndependent_vec`
* `CobordismSingularities.Collar.eq_zero_of_boxComb_eq_zero`
-/

open Set Canon Canon.Bordism Module
open HigherBord (extendZero)

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

/-- **The vectors of a representative of a point of a link are independent.** -/
theorem IsLinkData.linearIndependent_vec {n k : ℕ} {X : ConfigShape n k} (hX : IsLinkData X)
    {i : Fin k} {f : X.Frame i.succ} {j : Fin ((i : ℕ) + 1)} {e : ℕ → ℝ}
    {r : StratumRep X (j.castLE (Nat.succ_le_succ i.isLt.le))} (h : (e, r) ∈ X.link i f j) :
    LinearIndependent ℝ (fun d : Fin (n - (j : ℕ)) ↦ r.vec (d.castLE (Nat.sub_le _ _))) := by
  classical
  obtain ⟨R, M, hM⟩ := hX.exists_double i f j
  obtain ⟨x, hx, -, he⟩ := (hM.exists_link_iff e).1 ⟨r, h⟩
  set v : Fin (n - (j : ℕ)) → Ambient n := fun d ↦ r.vec (d.castLE (Nat.sub_le _ _))
  set T := Submodule.span ℝ (tangentConeAt ℝ M x)
  let L : Ambient n →ₗ[ℝ] (Fin R → ℝ) × (Fin (n - (i : ℕ)) → ℝ) :=
    { toFun := fun U ↦ (fun q ↦ U.1 q, fun q ↦ U.2 ⟨q + i, by omega⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hle : T.prod (⊤ : Submodule ℝ (Fin (n - (i : ℕ)) → ℝ)) ≤
      (Submodule.span ℝ (range v)).map L := by
    rintro ⟨u, b⟩ ⟨hu, -⟩
    let U : Ambient n := (extendZero R u,
      fun d ↦ if hd : (i : ℕ) ≤ d then b ⟨d - i, by omega⟩ else 0)
    have hU : U ∈ Submodule.span ℝ (range r.vec) :=
      (hM.mem_span_iff e r h x hx he U).2 ⟨⟨u, hu, rfl⟩, fun d hd ↦ dif_neg (not_le.2 hd)⟩
    refine ⟨U, Submodule.span_le.2 (range_subset_iff.2 fun d ↦ ?_) hU,
      Prod.ext (funext fun q ↦ ?_) (funext fun q ↦ ?_)⟩
    · by_cases hd : (d : ℕ) < n - (j : ℕ)
      · exact Submodule.subset_span ⟨⟨d, hd⟩, rfl⟩
      · rw [hX.vec_eq_zero i f j e r h d (not_lt.1 hd)]
        exact Submodule.zero_mem _
    · simp [L, U, extendZero]
    · simp [L, U]
  have hT : (i : ℕ) - j ≤ finrank ℝ T := by
    obtain ⟨c, F, hc, hF⟩ := hM.isSubmanifold x hx
    have := hF.finrank_ker_add
    have hT : T = LinearMap.ker (fderiv ℝ F x : (Fin R → ℝ) →ₗ[ℝ] Fin c → ℝ) := by
      rw [show T = Submodule.span ℝ (tangentConeAt ℝ M x) from rfl, hF.tangentConeAt_eq hx,
        Submodule.span_eq]
    rw [hT]
    omega
  rw [linearIndependent_iff_card_le_finrank_span, Fintype.card_fin, Set.finrank]
  have : FiniteDimensional ℝ (Submodule.span ℝ (range v)) :=
    FiniteDimensional.span_of_finite ℝ (finite_range v)
  have h₁ := Submodule.finrank_mono hle
  have e : T.prod (⊤ : Submodule ℝ (Fin (n - (i : ℕ)) → ℝ)) =
      LinearMap.range (T.subtype.prodMap LinearMap.id) := by
    rw [LinearMap.range_prodMap, T.range_subtype, LinearMap.range_id]
  rw [e, LinearMap.finrank_range_of_inj (Subtype.val_injective.prodMap Function.injective_id),
    Module.finrank_prod, Module.finrank_fin_fun] at h₁
  have h₂ := h₁.trans (Submodule.finrank_map_le L _)
  omega

end CobordismSingularities.Structured.Excision

namespace CobordismSingularities.Collar

open CobordismSingularities.Structured.Excision (boxComb boxFrame)

/-- When the first `n - k` vectors are independent a combination of box vectors of codimension
`k + 1` vanishes only for components that vanish from the direction `k` on. -/
theorem eq_zero_of_boxComb_eq_zero {n k : ℕ} (hn : k < n) {v : Fin n → Ambient n}
    (hv : LinearIndependent ℝ fun d : Fin (n - k) ↦ v (d.castLE (Nat.sub_le n k)))
    {b : Fin n → ℝ} (hb : ∀ d : Fin n, (d : ℕ) < k → b d = 0)
    (h : boxComb (k + 1) v b = 0) : b = 0 := by
  classical
  let π : {d : Fin n // k ≤ (d : ℕ)} → Fin (n - k) := fun d ↦
    if hd : k + 1 ≤ (d.1 : ℕ) then ⟨d.1 - (k + 1), by omega⟩ else ⟨n - (k + 1), by omega⟩
  have hπ : Function.Injective π := fun d d' hdd ↦ by
    have := d.2
    have := d'.2
    have := d.1.isLt
    have := d'.1.isLt
    simp only [π] at hdd
    refine Subtype.ext (Fin.ext ?_)
    split_ifs at hdd <;> simp only [Fin.ext_iff] at hdd <;> omega
  have hframe : ∀ d : {d : Fin n // k ≤ (d : ℕ)},
      boxFrame (k + 1) v d = v ((π d).castLE (Nat.sub_le n k)) := fun d ↦ by
    have := d.2
    unfold boxFrame
    simp only [π]
    split_ifs <;> first | rfl | omega
  have hsum : ∑ d : {d : Fin n // k ≤ (d : ℕ)},
      b d • v ((π d).castLE (Nat.sub_le n k)) = 0 := by
    simp only [← hframe]
    rw [← h, boxComb, ← Finset.sum_filter_of_ne (p := fun d : Fin n ↦ k ≤ (d : ℕ))
      fun d _ hd ↦ not_lt.1 fun hdk ↦ hd (by rw [hb d hdk, zero_smul])]
    exact (Finset.sum_subtype _ (fun d ↦ by simp) fun d ↦ b d • boxFrame (k + 1) v d).symm
  funext d
  by_cases hd : (d : ℕ) < k
  · exact hb d hd
  · exact Fintype.linearIndependent_iff.1 (hv.comp π hπ) (fun d ↦ b d) hsum ⟨d, not_lt.1 hd⟩

end CobordismSingularities.Collar
