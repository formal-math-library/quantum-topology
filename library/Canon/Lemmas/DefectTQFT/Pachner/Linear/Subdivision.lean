/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Flips
import Canon.Lemmas.DefectTQFT.Pachner.Linear.GeneralPosition
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Rename

/-!
# Linear subdivisions of a complex

A linear subdivision of a complex with the vertex set `V` is given by the chains of top simplices
into which its simplices are divided.  The vertices are points of `V → ℝ`, in barycentric
coordinates.

* `DefectTQFT.Linear.IsSubdivision`: linear subdivisions.
* `DefectTQFT.Linear.stellar_cone`: the simplices into which a simplex with convex pieces is divided
  are joined to a cone over the boundary.
-/

open Finset Module

namespace DefectTQFT.Linear

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertices of the simplex `c`. -/
def corners (c : Finset V) : Finset (V → ℝ) := c.image fun v => Pi.single v 1

/-- The points of the simplex `c`. -/
def closedFace (c : Finset V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∀ v ∉ c, x v = 0}

/-- The points of the simplices of `B`. -/
def polyhedron (B : Finset (Finset V)) : Set (V → ℝ) := ⋃ c ∈ B, closedFace c

/-- The simplices `c` of the complex `K` are divided into the chains `C c`. -/
structure IsSubdivision (K : Finset (Finset V)) (C : Finset V → Chain (V → ℝ)) : Prop where
  empty : C ∅ = simplex ∅
  bd_eq : ∀ c ∈ K, bd (C c) = ∑ v ∈ c, C (c.erase v)
  card_eq : ∀ c ∈ K, ∀ F ∈ (C c).support, F.card = c.card
  subset : ∀ c ∈ K, ∀ F ∈ (C c).support, (F : Set (V → ℝ)) ⊆ closedFace c
  affineIndependent : ∀ c ∈ K, ∀ F ∈ (C c).support, AffineIndependent ℝ ((↑) : F → V → ℝ)

/-- The chain of all top simplices of the subdivision, in dimension `n`. -/
def total (n : ℕ) (K : Finset (Finset V)) (C : Finset V → Chain (V → ℝ)) : Chain (V → ℝ) :=
  ∑ c ∈ K with c.card = n + 1, C c

/-- The simplices into which the simplices of `K` outside `B` are divided are the linear pieces of
convex functions. -/
def IsConvexOn (K B : Finset (Finset V)) (C : Finset V → Chain (V → ℝ)) : Prop :=
  ∀ c ∈ K, c ∉ B → ∃ a : Finset (V → ℝ) → (V → ℝ) →ᵃ[ℝ] ℝ,
    ∀ F ∈ (C c).support, ∀ F' ∈ (C c).support, ∀ q ∈ F, ∀ q' ∈ F', F.erase q = F'.erase q' →
      q ≠ q' → (∀ x ∈ F.erase q, a F x = a F' x) ∧ a F q' < a F' q'

/-- A complex `K` of dimension `n` and a full subcomplex `B` that contains its boundary. -/
structure IsRelative (n : ℕ) (K B : Finset (Finset V)) : Prop where
  isLowerSet : IsLowerSet (K : Set (Finset V))
  isLowerSet' : IsLowerSet (B : Set (Finset V))
  subset : B ⊆ K
  empty_mem : ∅ ∈ B
  pure : ∀ c ∈ K, ∃ c' ∈ K, c ⊆ c' ∧ c'.card = n + 1
  full : ∀ c ∈ K, (∀ v ∈ c, {v} ∈ B) → c ∈ B
  boundary : ∀ s ∈ (bd (∑ c ∈ K with c.card = n + 1, simplex c)).support, s ∈ B

variable {n : ℕ} {K B : Finset (Finset V)} {C : Finset V → Chain (V → ℝ)}

namespace IsSubdivision

variable {c : Finset V} {F : Finset (V → ℝ)}

/-- The vertices of a simplex are linearly independent. -/
theorem linearIndependent (hC : IsSubdivision K C) (hc : c ∈ K) (hF : F ∈ (C c).support) :
    LinearIndependent ℝ fun x : F => (x : V → ℝ) := by
  refine linearIndependent_iff_weights.2 fun a ha =>
    affineIndependent_iff_weights.1 (hC.affineIndependent c hc F hF) a ?_ ha
  have := congrArg (fun x : V → ℝ => ∑ v, x v) ha
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sum_const_zero] at this
  rw [sum_comm] at this
  rw [← this]
  exact sum_congr rfl fun x hx => by
    rw [← mul_sum, (hC.subset c hc F hF hx).2.1, mul_one]

/-- A simplex into which `c` is divided lies in no proper face of `c`. -/
theorem exists_pos (hC : IsSubdivision K C) (hc : c ∈ K) (hF : F ∈ (C c).support) {v : V}
    (hv : v ∈ c) : ∃ x ∈ F, 0 < x v := by
  by_contra! h
  have h₀ : ∀ x ∈ F, ∀ u ∉ c.erase v, x u = 0 := fun x hx u hu => by
    obtain ⟨h₁, -, h₂⟩ := hC.subset c hc F hF hx
    by_cases huc : u ∈ c
    · obtain rfl : u = v := by_contra fun huv => hu (mem_erase.2 ⟨huv, huc⟩)
      exact (h x hx).antisymm (h₁ u)
    · exact h₂ u huc
  let r : (V → ℝ) → c.erase v → ℝ := fun x u => x u
  have hi : LinearIndependent ℝ fun x : F => r x := by
    refine linearIndependent_iff_weights.2 fun a ha => (linearIndependent_iff_weights
      (r := fun x : V → ℝ => x)).1 (hC.linearIndependent hc hF) a (funext fun u => ?_)
    rw [Finset.sum_apply, Pi.zero_apply]
    by_cases hu : u ∈ c.erase v
    · have := congrFun ha ⟨u, hu⟩
      rwa [Finset.sum_apply, Pi.zero_apply] at this
    · exact sum_eq_zero fun x hx => by rw [Pi.smul_apply, h₀ x hx u hu, smul_zero]
  have := hi.fintype_card_le_finrank
  rw [Fintype.card_coe, finrank_fintype_fun_eq_card, Fintype.card_coe, hC.card_eq c hc F hF,
    card_erase_of_mem hv] at this
  have := card_pos.2 ⟨v, hv⟩
  omega

/-- Simplices of different simplices are different. -/
theorem subset_of_subset (hC : IsSubdivision K C) (hc : c ∈ K) (hF : F ∈ (C c).support)
    {c' : Finset V} (h : (F : Set (V → ℝ)) ⊆ closedFace c') : c ⊆ c' := fun v hv => by
  obtain ⟨x, hx, hxv⟩ := hC.exists_pos hc hF hv
  by_contra hv'
  exact hxv.ne' ((h hx).2.2 v hv')

/-- The simplices into which a simplex is divided are faces of simplices of top dimension. -/
theorem exists_subset (hC : IsSubdivision K C) (hK : IsRelative n K B) (hc : c ∈ K)
    (hF : F ∈ (C c).support) : ∃ F' ∈ (total n K C).support, F ⊆ F' := by
  obtain ⟨c', hc', hcc', hn⟩ := hK.pure c hc
  induction hk : (c' \ c).card generalizing c F with
  | zero =>
    obtain rfl : c = c' := hcc'.antisymm (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hk))
    refine ⟨F, Finsupp.mem_support_iff.2 ?_, Subset.rfl⟩
    rw [total, Finsupp.finsetSum_apply,
      sum_eq_single_of_mem c (mem_filter.2 ⟨hc, hn⟩) fun c₁ hc₁ hne => ?_]
    · exact Finsupp.mem_support_iff.1 hF
    · obtain ⟨hc₁, hn₁⟩ := mem_filter.1 hc₁
      exact Finsupp.notMem_support_iff.1 fun h => hne (eq_of_subset_of_card_le
        (hC.subset_of_subset hc hF (hC.subset c₁ hc₁ F h)) (hn₁.trans hn.symm).le).symm
  | succ k ih =>
    obtain ⟨v, hv⟩ := card_pos.1 (k.succ_pos.trans_eq hk.symm)
    obtain ⟨hvc', hvc⟩ := Finset.mem_sdiff.1 hv
    have hs : insert v c ⊆ c' := insert_subset hvc' hcc'
    have hvK : insert v c ∈ K := hK.isLowerSet hs hc'
    have hb : F ∈ (bd (C (insert v c))).support := by
      rw [hC.bd_eq _ hvK, Finsupp.mem_support_iff, Finsupp.finsetSum_apply,
        sum_eq_single_of_mem v (mem_insert_self v c) fun u hu huv => ?_, erase_insert hvc]
      · exact Finsupp.mem_support_iff.1 hF
      · have huK : (insert v c).erase u ∈ K := hK.isLowerSet (erase_subset _ _) hvK
        exact Finsupp.notMem_support_iff.1 fun h => notMem_erase u _
          (hC.subset_of_subset hc hF (hC.subset _ huK F h) (mem_of_mem_insert_of_ne hu huv))
    obtain ⟨u, hu, q, -, rfl⟩ := exists_of_mem_support_bd hb
    obtain ⟨F', hF', h⟩ := ih hvK hu hs (by
      rw [sdiff_insert, card_erase_of_mem hv, hk, Nat.add_sub_cancel])
    exact ⟨F', hF', (erase_subset q u).trans h⟩

end IsSubdivision

/-- As many independent points of a simplex as it has vertices span it. -/
theorem closedFace_subset_affineSpan {c : Finset V} {F : Finset (V → ℝ)} (hFc : F.card = c.card)
    (h : (F : Set (V → ℝ)) ⊆ closedFace c) (hF : AffineIndependent ℝ ((↑) : F → V → ℝ)) :
    closedFace c ⊆ affineSpan ℝ (F : Set (V → ℝ)) := by
  have hc : closedFace c ⊆ affineSpan ℝ (corners c : Set (V → ℝ)) := fun x ⟨_, hx, hxc⟩ => by
    have h₁ : ∑ v ∈ c, x v = 1 := (sum_subset (subset_univ c) fun v _ hv => hxc v hv).trans hx
    have h₂ : ∑ v ∈ c, x v • (Pi.single v 1 : V → ℝ) = x := by
      ext u
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, sum_ite_eq]
      split_ifs with hu
      exacts [rfl, (hxc u hu).symm]
    have := affineCombination_mem_affineSpan_image h₁ (s' := (c : Set V))
      (fun v hv hvc => (hvc hv).elim) fun v => (Pi.single v 1 : V → ℝ)
    rwa [c.affineCombination_eq_linear_combination _ _ h₁, h₂, ← coe_image] at this
  have hr : Set.range ((↑) : F → V → ℝ) = F := by
    rw [Subtype.range_coe_subtype, setOfPred_mem]
  have hle := affineSpan_le.2 (h.trans hc)
  obtain rfl | hne := c.eq_empty_or_nonempty
  · exact fun x ⟨_, hx, hxc⟩ => (one_ne_zero (hx.symm.trans (sum_eq_zero fun v _ =>
      hxc v (notMem_empty v)))).elim
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne.card_ne_zero
  have h₁ := hF.finrank_vectorSpan ((Fintype.card_coe F).trans (hFc.trans hn))
  have h₂ := finrank_vectorSpan_image_finset_le ℝ (fun v => (Pi.single v 1 : V → ℝ)) c hn
  rw [hr] at h₁
  have h₃ := Submodule.finrank_mono (AffineSubspace.direction_le hle)
  rw [direction_affineSpan, direction_affineSpan, h₁] at h₃
  have := hF.affineSpan_eq_of_le_of_card_eq_finrank_add_one (hr.symm ▸ hle) (by
    rw [Fintype.card_coe, hFc, hn, direction_affineSpan, h₃.antisymm h₂])
  rw [← hr, this]
  exact hc

/-- A subdivided simplex, with the chain `L` around it, is joined to a cone. -/
theorem stellar_cone (hK : IsLowerSet (K : Set (Finset V))) (hC : IsSubdivision K C)
    {c : Finset V} (hc : c ∈ K) {a : Finset (V → ℝ) → (V → ℝ) →ᵃ[ℝ] ℝ}
    (ha : ∀ F ∈ (C c).support, ∀ F' ∈ (C c).support, ∀ q ∈ F, ∀ q' ∈ F', F.erase q = F'.erase q' →
      q ≠ q' → (∀ x ∈ F.erase q, a F x = a F' x) ∧ a F q' < a F' q')
    {L R : Chain (V → ℝ)} (hi : Set.InjOn point (weights (R + join (C c) L)))
    (hL : ∀ F ∈ L.support, ∀ x ∈ F, x ∉ closedFace c)
    (hR : ∀ F, F ∈ R.support ∨ F ∈ (bd (R + join (C c) L)).support →
      ∃ v ∈ c, ∀ x ∈ F, x ∈ closedFace c → x v = 0)
    {w : V → ℝ} (hw : w ∈ closedFace c) (hw' : ∀ v ∈ c, 0 < w v)
    (hwF : ∀ F ∈ (C c).support, ∀ q ∈ F, w ∉ affineSpan ℝ (F.erase q : Set (V → ℝ)))
    {Z : Set (V → ℝ)} (hZ : ∀ x : V → ℝ, (∀ v ∈ c, 0 < x v) → x ∉ Z) :
    Stellar Z (R + join (C c) L) (R + join (join (simplex {w}) (bd (C c))) L) := by
  refine stellar_join_cone
    (φ := fun v : c => (LinearMap.proj v.1 : (V → ℝ) →ₗ[ℝ] ℝ).toAffineMap)
    (fun x hx v => hx.1 v) hw (fun v => hw' v v.2) (fun F hF => ⟨hC.card_eq c hc F hF,
      hC.affineIndependent c hc F hF, hC.subset c hc F hF, closedFace_subset_affineSpan
        (hC.card_eq c hc F hF) (hC.subset c hc F hF) (hC.affineIndependent c hc F hF)⟩) ha hwF
    (fun F hF => ?_) hL (fun F hF => ?_) (fun x hx => hZ x fun v hv => hx ⟨v, hv⟩) hi
  · rw [hC.bd_eq c hc] at hF
    obtain ⟨v, hv, hF⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hF)
    exact ⟨⟨v, hv⟩, fun x hx => (hC.subset _ (hK (erase_subset v c) hc) F hF hx).2.2 v
      (notMem_erase v c)⟩
  · obtain ⟨v, hv, h⟩ := hR F hF
    exact ⟨⟨v, hv⟩, h⟩

end

end DefectTQFT.Linear
