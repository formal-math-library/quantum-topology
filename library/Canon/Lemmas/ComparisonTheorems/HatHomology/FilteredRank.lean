/-
The rank of the homology of a filtered complex.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.CollapsedTilde
import Canon.Lemmas.Homology.Subquotient
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# The rank of a filtered complex

A differential `D` on a free module with a finite basis does not raise a height of the basis
vectors.  Let `D₀` be its part that keeps the height.  Then the rank of the homology of `D` is at
most that of `D₀`.

## Main results

* `ComparisonTheorems.HatHomology.finrank_supportedHomology_le`: the inequality, in one degree.
-/

open Finsupp Module

namespace ComparisonTheorems.HatHomology

/-- The rank of a submodule, by a linear map. -/
theorem finrank_map_add_finrank_inf_ker {V W : Type*} [AddCommGroup V] [IsNoetherian ℤ V]
    [AddCommGroup W] (f : V →ₗ[ℤ] W) (P : Submodule ℤ V) :
    finrank ℤ (P.map f) + finrank ℤ ↥(P ⊓ LinearMap.ker f) = finrank ℤ P := by
  rw [← (LinearMap.ker (f.domRestrict P)).finrank_quotient_add_finrank,
    (f.domRestrict P).quotKerEquivRange.finrank_eq, LinearMap.range_domRestrict,
    LinearMap.ker_domRestrict, ← Submodule.map_comap_subtype P (LinearMap.ker f),
    (Submodule.equivMapOfInjective P.subtype P.injective_subtype _).finrank_eq]

variable {α : Type*} [Finite α] {D D₀ : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ)} {h : α → ℕ}

/-- The part of a map that keeps the height has at most the rank of the map. -/
theorem finrank_map_le (hD₀ : ∀ x, D₀ (single x 1) ∈ supported ℤ ℤ {y | h y = h x})
    (hlow : ∀ x, (D - D₀) (single x 1) ∈ supported ℤ ℤ {y | h y < h x}) (s : Set α) :
    finrank ℤ ((supported ℤ ℤ s).map D₀) ≤ finrank ℤ ((supported ℤ ℤ s).map D) := by
  have key : ∀ k : ℕ, finrank ℤ ((supported ℤ ℤ (s ∩ {x | h x < k})).map D₀) ≤
      finrank ℤ ((supported ℤ ℤ (s ∩ {x | h x < k})).map D) := fun k => by
    induction k with
    | zero =>
      rw [show s ∩ {x | h x < 0} = ∅ by ext; simp, supported_empty, Submodule.map_bot,
        Submodule.map_bot]
    | succ k ih =>
      set V := supported ℤ ℤ (s ∩ {x | h x < k + 1})
      have hdisj : Disjoint {x | h x = k} {x | h x < k} :=
        Set.disjoint_left.2 fun x (hx : h x = k) (hx' : h x < k) => by omega
      have hlow' : ∀ v ∈ V, supportedPart {x | h x = k} ((D - D₀) v) = 0 := fun v hv =>
        supportedPart_eq_zero hdisj (map_mem_of_single_mem _ _ _ (fun x hx => supported_mono
          (fun y (hy : h y < h x) => show h y < k from hy.trans_le (Nat.le_of_lt_succ hx.2))
            (hlow x)) hv)
      have hcomm := supportedPart_comm hD₀ k
      have hpart : ∀ v ∈ V, supportedPart {x | h x = k} v ∈ V := fun v hv =>
        supported_mono (fun x hx => hx.1) (supportedPart_mem_of_mem (f := h) hv k)
      have hrest : ∀ v ∈ V, v - supportedPart {x | h x = k} v ∈
          supported ℤ ℤ (s ∩ {x | h x < k}) := fun v hv =>
        sub_supportedPart_mem (supported_mono (fun x hx => (Nat.lt_succ_iff_lt_or_eq.1 hx.2).elim
          (fun h' => Or.inr ⟨hx.1, h'⟩) Or.inl) hv)
      have hD : ∀ v ∈ V, supportedPart {x | h x = k} (D v) =
          D₀ (supportedPart {x | h x = k} v) := fun v hv => by
        rw [← hcomm, ← sub_eq_zero, ← map_sub, ← LinearMap.sub_apply, hlow' v hv]
      rw [← finrank_map_add_finrank_inf_ker (supportedPart {x | h x = k}) (V.map D₀),
        ← finrank_map_add_finrank_inf_ker (supportedPart {x | h x = k}) (V.map D)]
      refine add_le_add (Submodule.finrank_mono ?_)
        ((Submodule.finrank_mono ?_).trans (ih.trans (Submodule.finrank_mono ?_)))
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨D v, ⟨v, hv, rfl⟩, (hD v hv).trans (hcomm v).symm⟩
      · rintro _ ⟨⟨v, hv, rfl⟩, hv'⟩
        exact ⟨_, hrest v hv, by rw [map_sub, ← hcomm, LinearMap.mem_ker.1 hv', sub_zero]⟩
      · rintro _ ⟨v, hv, rfl⟩
        have hv' : v ∈ V := supported_mono
          (Set.inter_subset_inter_right s fun x hx => Nat.lt_succ_of_lt hx) hv
        refine ⟨⟨v, hv', rfl⟩, LinearMap.mem_ker.2 ?_⟩
        rw [hD v hv', supportedPart_eq_zero (hdisj.mono_right fun x hx => hx.2) hv, map_zero]
  have := Fintype.ofFinite α
  have hs : s ∩ {x | h x < Finset.univ.sup h + 1} = s := Set.inter_eq_left.2 fun x _ =>
    Nat.lt_succ_of_le (Finset.le_sup (f := h) (Finset.mem_univ x))
  have hk := key (Finset.univ.sup h + 1)
  rwa [hs] at hk

/-- **The rank of a filtered complex.**  If the differential `D` keeps or lowers the height, then
its homology has at most the rank of that of its part `D₀` that keeps the height. -/
theorem finrank_supportedHomology_le {s t : Set α}
    (hD₀ : ∀ x, D₀ (single x 1) ∈ supported ℤ ℤ {y | h y = h x})
    (hlow : ∀ x, (D - D₀) (single x 1) ∈ supported ℤ ℤ {y | h y < h x}) (hDD : ∀ v, D (D v) = 0)
    (hst : ∀ v ∈ supported ℤ ℤ t, D v ∈ supported ℤ ℤ s) :
    finrank ℤ (supportedHomology D s t) ≤ finrank ℤ (supportedHomology D₀ s t) := by
  have hdisj : ∀ x, Disjoint {y | h y = h x} {y | h y < h x} := fun x =>
    Set.disjoint_left.2 fun y (hy : h y = h x) (hy' : h y < h x) => by omega
  have hpart : ∀ x, D₀ (single x 1) = supportedPart {y | h y = h x} (D (single x 1)) := fun x => by
    rw [← sub_eq_zero, ← supportedPart_eq_self (hD₀ x), ← map_sub, ← neg_eq_zero, ← map_neg,
      neg_sub, ← LinearMap.sub_apply, supportedPart_eq_zero (hdisj x) (hlow x)]
  have hst₀ : ∀ v ∈ supported ℤ ℤ t, D₀ v ∈ supported ℤ ℤ s := fun v hv =>
    map_mem_of_single_mem _ _ _ (fun x hx => by
      rw [hpart]
      exact supported_mono (fun y hy => hy.1) (supportedPart_mem_of_mem (f := h)
        (hst _ (single_mem_supported ℤ 1 hx)) (h x))) hv
  have hDD₀ : ∀ v, D₀ (D₀ v) = 0 := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | single x c =>
      have hle : D (single x 1) ∈ supported ℤ ℤ {y | h y ≤ h x} := by
        rw [← add_sub_cancel (D₀ (single x 1)) (D (single x 1)), ← LinearMap.sub_apply]
        exact Submodule.add_mem _
          (supported_mono (fun y (hy : h y = h x) => show h y ≤ h x from hy.le) (hD₀ x))
          (supported_mono (fun y (hy : h y < h x) => show h y ≤ h x from hy.le) (hlow x))
      have h2 : (D - D₀) (D (single x 1)) ∈ supported ℤ ℤ {y | h y < h x} :=
        map_mem_of_single_mem _ _ _ (fun y (hy : h y ≤ h x) =>
          supported_mono (fun z (hz : h z < h y) => hz.trans_le hy) (hlow y)) hle
      rw [← smul_single_one, map_smul, map_smul, hpart, ← supportedPart_comm hD₀,
        show D₀ (D (single x 1)) = -(D - D₀) (D (single x 1)) by
          rw [LinearMap.sub_apply, hDD, zero_sub, neg_neg],
        map_neg, supportedPart_eq_zero (hdisj x) h2, neg_zero, smul_zero]
  have key : ∀ {F : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ)}, (∀ v, F (F v) = 0) →
      (∀ v ∈ supported ℤ ℤ t, F v ∈ supported ℤ ℤ s) →
      finrank ℤ (supportedHomology F s t) + finrank ℤ ((supported ℤ ℤ t).map F) +
        finrank ℤ ((supported ℤ ℤ s).map F) = finrank ℤ (supported ℤ ℤ s) := fun {F} hFF hF => by
    have hle : (supported ℤ ℤ t).map F ≤ LinearMap.ker F ⊓ supported ℤ ℤ s := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨hFF v, hF v hv⟩
    rw [← finrank_map_add_finrank_inf_ker F (supported ℤ ℤ s), inf_comm (supported ℤ ℤ s),
      ← (((supported ℤ ℤ t).map F).comap
        (LinearMap.ker F ⊓ supported ℤ ℤ s).subtype).finrank_quotient_add_finrank,
      (Submodule.comapSubtypeEquivOfLe hle).finrank_eq]
    exact add_comm _ _
  have h1 := key hDD hst
  have h2 := key hDD₀ hst₀
  have h3 := finrank_map_le hD₀ hlow s
  have h4 := finrank_map_le hD₀ hlow t
  omega

end ComparisonTheorems.HatHomology
