/-
A dual block as the product of its parts inside and around its face.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.ChainSets
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.ChainSplit

/-!
# Splitting a block

Let `K₁` be a derived subdivision of `K` and take the dual cell in `K₁` of the centre of a face
`σ`.  The map that is linear on chains and sends a chain through the centre to its parts inside
and around `σ` is a piecewise affine bijection of this cell with the product of the two chain
sets: the meeting of the cell with `σ` and with the cell dual to `σ`.  It carries the chains
whose parts lie in given sets onto the product of the chain sets of these.

## Main definitions and results

* `HandleCalculus.splitMap`: the map.
* `HandleCalculus.bijOn_splitMap`, `HandleCalculus.isPiecewiseAffineBijOn_splitMap`: products.
* `HandleCalculus.splitMap_of_lowChains`, `HandleCalculus.splitMap_of_upChains`: the two axes.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet chain_weights_unique chainSet_subset_space)

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c} {σ : Finset E}

/-- The map of `K₁` that sends the centre of a chain to the centres of its two parts, linear on
chains. -/
def splitMap (σ : Finset E) (hc₁ : IsCentreMap (derived K c hc) c₁) : E → E × E :=
  vertexMap (derived (derived K c hc) c₁ hc₁) fun z ↦
    (c₁ (lowPart c σ (invFunOn c₁ (derived K c hc).faces z)),
      c₁ (upPart c σ (invFunOn c₁ (derived K c hc).faces z)))

variable {hc₁ : IsCentreMap (derived K c hc) c₁} {SA SB : Set (Finset E)}

/-- The chains through the centre with parts in given sets. -/
def splitChains (c : Finset E → E) (σ : Finset E) (SA SB : Set (Finset E)) : Set (Finset E) :=
  {r | c σ ∈ r ∧ lowPart c σ r ∈ SA ∧ upPart c σ r ∈ SB}

variable (hσ : σ ∈ K.faces)
include hσ

/-- The parts of the chains of a chain make chains. -/
theorem isFaceChain_image_parts {C : Finset (Finset E)} (hC : IsFaceChain (derived K c hc) C)
    (h : ∀ r ∈ C, c σ ∈ r) :
    IsFaceChain (derived K c hc) (C.image (lowPart c σ)) ∧
      IsFaceChain (derived K c hc) (C.image (upPart c σ)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Finset.forall_mem_image]
  · exact fun r hr ↦ (lowPart_mem hc hσ (hC.1 r hr) (h r hr)).1
  · exact fun r hr q hq ↦ (hC.2 r hr q hq).imp lowPart_mono lowPart_mono
  · exact fun r hr ↦ (upPart_mem hc hσ (hC.1 r hr) (h r hr)).1
  · exact fun r hr q hq ↦ (hC.2 r hr q hq).imp upPart_mono upPart_mono

/-- Weights on the chains of given chains inside and around can be spread over one chain of
their unions. -/
theorem exists_coupling {SA' SB' : Finset (Finset E)} {μ ν : Finset E → ℝ}
    (hA : IsFaceChain (derived K c hc) SA') (hB : IsFaceChain (derived K c hc) SB')
    (hA' : ↑SA' ⊆ lowChains K c σ) (hB' : ↑SB' ⊆ upChains K c σ)
    (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ b, 0 ≤ ν b) (hsum : ∑ a ∈ SA', μ a = ∑ b ∈ SB', ν b) :
    ∃ (C : Finset (Finset E)) (l : Finset E → ℝ), IsFaceChain (derived K c hc) C ∧
      (∀ r ∈ C, c σ ∈ r ∧ lowPart c σ r ∈ SA'.filter (μ · ≠ 0) ∧
        upPart c σ r ∈ SB'.filter (ν · ≠ 0)) ∧
      (∀ r, 0 ≤ l r) ∧ (∀ r ∉ C, l r = 0) ∧ ∑ r ∈ C, l r = ∑ a ∈ SA', μ a ∧
      ∑ r ∈ C, l r • c₁ (lowPart c σ r) = ∑ a ∈ SA', μ a • c₁ a ∧
      ∑ r ∈ C, l r • c₁ (upPart c σ r) = ∑ b ∈ SB', ν b • c₁ b := by
  induction hn : (SA'.filter (μ · ≠ 0)).card + (SB'.filter (ν · ≠ 0)).card
    using Nat.strong_induction_on generalizing μ ν with
  | _ n ih =>
  subst hn
  by_cases h0 : ∑ a ∈ SA', μ a = 0
  · have hμ0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hμ a).1 h0
    have hν0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hν b).1 (hsum ▸ h0)
    refine ⟨∅, fun _ ↦ 0, ⟨by simp, by simp⟩, by simp, fun _ ↦ le_rfl, fun _ _ ↦ rfl,
      by simp [h0], ?_, ?_⟩ <;> rw [Finset.sum_empty] <;> symm <;> refine Finset.sum_eq_zero ?_
    · exact fun a ha ↦ by rw [hμ0 a ha, zero_smul]
    · exact fun b hb ↦ by rw [hν0 b hb, zero_smul]
  obtain ⟨a, ha, hamax⟩ := (hA.mono (Finset.filter_subset (μ · ≠ 0) SA')).exists_top (by
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    exact ⟨a, Finset.mem_filter.2 ⟨ha, hne⟩⟩)
  obtain ⟨b, hb, hbmax⟩ := (hB.mono (Finset.filter_subset (ν · ≠ 0) SB')).exists_top (by
    obtain ⟨b, hb, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum ▸ h0)
    exact ⟨b, Finset.mem_filter.2 ⟨hb, hne⟩⟩)
  obtain ⟨haS, hμa⟩ := Finset.mem_filter.1 ha
  obtain ⟨hbS, hνb⟩ := Finset.mem_filter.1 hb
  set t := min (μ a) (ν b) with ht
  have ht0 : 0 < t := lt_min ((hμ a).lt_of_ne' hμa) ((hν b).lt_of_ne' hνb)
  set μ' : Finset E → ℝ := update μ a (μ a - t) with hμ'
  set ν' : Finset E → ℝ := update ν b (ν b - t) with hν'
  have hupd : ∀ (f : Finset E → ℝ) (x : Finset E) (S : Finset (Finset E)), x ∈ S →
      ∑ y ∈ S, update f x (f x - t) y • c₁ y = (∑ y ∈ S, f y • c₁ y) - t • c₁ x := by
    intro f x S hx
    rw [← Finset.add_sum_erase S _ hx, ← Finset.add_sum_erase S _ hx, update_self,
      Finset.sum_congr rfl fun y hy ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hy)], sub_smul]
    abel
  have hupd1 : ∀ (f : Finset E → ℝ) (x : Finset E) (S : Finset (Finset E)), x ∈ S →
      ∑ y ∈ S, update f x (f x - t) y = (∑ y ∈ S, f y) - t := fun f x S hx ↦ by
    rw [Finset.sum_update_of_mem hx, ← Finset.add_sum_erase S f hx,
      Finset.sdiff_singleton_eq_erase]
    ring
  have hsupp : ∀ (f : Finset E → ℝ) (x : Finset E), f x ≠ 0 → ∀ S : Finset (Finset E),
      S.filter (update f x (f x - t) · ≠ 0) ⊆ S.filter (f · ≠ 0) := by
    intro f x hx S y hy
    obtain ⟨hyS, hy⟩ := Finset.mem_filter.1 hy
    refine Finset.mem_filter.2 ⟨hyS, ?_⟩
    rcases eq_or_ne y x with rfl | hne
    · exact hx
    · rwa [update_of_ne hne] at hy
  have hdec : (SA'.filter (μ' · ≠ 0)).card + (SB'.filter (ν' · ≠ 0)).card <
      (SA'.filter (μ · ≠ 0)).card + (SB'.filter (ν · ≠ 0)).card := by
    rcases min_cases (μ a) (ν b) with ⟨he, -⟩ | ⟨he, -⟩
    · refine Nat.add_lt_add_of_lt_of_le (Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset (hsupp μ a hμa SA')).2 ⟨a, ha, ?_⟩))
        (Finset.card_le_card (hsupp ν b hνb SB'))
      simp [ht, he]
    · refine Nat.add_lt_add_of_le_of_lt (Finset.card_le_card (hsupp μ a hμa SA'))
        (Finset.card_lt_card ((Finset.ssubset_iff_of_subset (hsupp ν b hνb SB')).2 ⟨b, hb, ?_⟩))
      simp [ht, he]
  have hnn : ∀ (f : Finset E → ℝ) (x : Finset E), (∀ y, 0 ≤ f y) → t ≤ f x →
      ∀ y, 0 ≤ update f x (f x - t) y := fun f x hf hx y ↦ by
    rcases eq_or_ne y x with rfl | hne
    · simpa using hx
    · rw [update_of_ne hne]; exact hf y
  obtain ⟨C, l, hC, hCS, hl, hl0, hlsum, hlA, hlB⟩ :=
    ih _ hdec (μ := μ') (ν := ν') (hnn μ a hμ (min_le_left _ _)) (hnn ν b hν (min_le_right _ _))
      (by rw [hμ', hν', hupd1 μ a SA' haS, hupd1 ν b SB' hbS, hsum]) rfl
  have haL : a ∈ lowChains K c σ := hA' haS
  have hbU : b ∈ upChains K c σ := hB' hbS
  have haK := hA.1 a haS
  have hbK := hB.1 b hbS
  have hle : ∀ r ∈ C, r ⊆ a ∪ b := fun r hr ↦ by
    rw [← lowPart_union_upPart (c := c) (σ := σ) (r := r)]
    obtain ⟨-, h1, h2⟩ := hCS r hr
    exact Finset.union_subset_union (hamax _ (hsupp μ a hμa SA' h1))
      (hbmax _ (hsupp ν b hνb SB' h2))
  let l' : Finset E → ℝ := fun r ↦ l r + if r = a ∪ b then t else 0
  have hins : ∀ g : Finset E → E,
      ∑ r ∈ insert (a ∪ b) C, l' r • g r = (∑ r ∈ C, l r • g r) + t • g (a ∪ b) := fun g ↦ by
    simp only [l', add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_insert_self, if_true]
    congr 1
    exact (Finset.sum_subset (Finset.subset_insert _ _) fun r _ hr ↦ by
      rw [hl0 r hr, zero_smul]).symm
  refine ⟨insert (a ∪ b) C, l', ⟨?_, ?_⟩, ?_, fun r ↦ ?_, fun r hr ↦ ?_, ?_, ?_, ?_⟩
  · exact (Finset.forall_mem_insert _ _ _).2 ⟨union_mem_derived hc haK haL hbK hbU, hC.1⟩
  · intro r hr q hq
    rcases Finset.mem_insert.1 hr with rfl | hr <;> rcases Finset.mem_insert.1 hq with rfl | hq
    · exact .inl subset_rfl
    · exact .inr (hle q hq)
    · exact .inl (hle r hr)
    · exact hC.2 r hr q hq
  · refine (Finset.forall_mem_insert _ _ _).2 ⟨⟨Finset.mem_union_left b haL.1, ?_, ?_⟩,
      fun r hr ↦ ⟨(hCS r hr).1, hsupp μ a hμa SA' (hCS r hr).2.1,
        hsupp ν b hνb SB' (hCS r hr).2.2⟩⟩
    · rwa [lowPart_union hc hσ haK haL hbK hbU]
    · rwa [upPart_union hc hσ haK haL hbK hbU]
  · exact add_nonneg (hl r) (by split_ifs <;> simp [ht0.le])
  · rw [Finset.mem_insert, not_or] at hr
    simp [l', hl0 r hr.2, hr.1]
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_insert_self _ _),
      ← Finset.sum_subset (Finset.subset_insert _ C) fun r _ hr ↦ hl0 r hr, hlsum, hμ',
      hupd1 μ a SA' haS, sub_add_cancel]
  · refine (hins fun r ↦ c₁ (lowPart c σ r)).trans ?_
    rw [hlA, hμ', hupd μ a SA' haS, lowPart_union hc hσ haK haL hbK hbU, sub_add_cancel]
  · refine (hins fun r ↦ c₁ (upPart c σ r)).trans ?_
    rw [hlB, hν', hupd ν b SB' hbS, upPart_union hc hσ haK haL hbK hbU, sub_add_cancel]

variable [FiniteDimensional ℝ E]

omit hσ in
/-- On a chain through the centre the map is the combination of the two parts. -/
theorem splitMap_sum_smul {C : Finset (Finset E)} (hC : IsFaceChain (derived K c hc) C)
    {l : Finset E → ℝ} (hl : ∀ r ∈ C, 0 ≤ l r) (hl1 : ∑ r ∈ C, l r = 1) :
    splitMap σ hc₁ (∑ r ∈ C, l r • c₁ r) =
      (∑ r ∈ C, l r • c₁ (lowPart c σ r), ∑ r ∈ C, l r • c₁ (upPart c σ r)) := by
  refine (vertexMap_sum_smul hc₁ (h := fun r ↦ r) (by rwa [Finset.image_id']) hl hl1 _).trans ?_
  simp only [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]
  constructor <;> refine Finset.sum_congr rfl fun r hr ↦ ?_ <;>
    rw [hc₁.injOn.leftInvOn_invFunOn (hC.1 r hr)]

/-- The chains whose parts lie in given sets go one to one onto the product of their chain
sets. -/
theorem bijOn_splitMap (hA : SA ⊆ lowChains K c σ) (hB : SB ⊆ upChains K c σ) :
    BijOn (splitMap σ hc₁) (chainSet (derived K c hc) c₁ (splitChains c σ SA SB))
      (chainSet (derived K c hc) c₁ SA ×ˢ chainSet (derived K c hc) c₁ SB) := by
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, ?_⟩
  · obtain ⟨C, l, hC, hCS, hl, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hx
    obtain ⟨hlow, hup⟩ := isFaceChain_image_parts hσ hC fun r hr ↦ (hCS hr).1
    rw [splitMap_sum_smul hC (fun r _ ↦ hl r) hl1]
    exact ⟨sum_smul_mem_chainSet hlow (fun r hr ↦ (hCS hr).2.1) (fun r _ ↦ hl r) hl1,
      sum_smul_mem_chainSet hup (fun r hr ↦ (hCS hr).2.2) (fun r _ ↦ hl r) hl1⟩
  · obtain ⟨C, l, hC, hCS, hl, hl0, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hx
    obtain ⟨D, m, hD, hDS, hm, hm0, hm1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hy
    rw [splitMap_sum_smul hC (fun r _ ↦ hl r) hl1,
      splitMap_sum_smul hD (fun r _ ↦ hm r) hm1, Prod.mk.injEq] at hxy
    have hcov : ∀ {p : Finset E → Finset E},
        IsFaceChain (derived K c hc) (C.image p) → IsFaceChain (derived K c hc) (D.image p) →
        ∑ r ∈ C, l r • c₁ (p r) = ∑ r ∈ D, m r • c₁ (p r) → ∀ z : E,
        ∑ r ∈ C, l r * (if z ∈ p r then (1 : ℝ) else 0) =
          ∑ r ∈ D, m r * (if z ∈ p r then (1 : ℝ) else 0) := fun {p} hpC hpD he z ↦ by
      have hval : ∀ (C : Finset (Finset E)), IsFaceChain (derived K c hc) (C.image p) →
          ∀ l : Finset E → ℝ, (∀ r ∈ C, 0 ≤ l r) → ∑ r ∈ C, l r = 1 →
          vertexMap (derived (derived K c hc) c₁ hc₁)
              (fun w ↦ if z ∈ invFunOn c₁ (derived K c hc).faces w then (1 : ℝ) else 0)
              (∑ r ∈ C, l r • c₁ (p r)) =
            ∑ r ∈ C, l r * (if z ∈ p r then (1 : ℝ) else 0) := fun C hpC l hl hl1 ↦ by
        rw [vertexMap_sum_smul hc₁ hpC hl hl1]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [hc₁.injOn.leftInvOn_invFunOn (hpC.1 _ (Finset.mem_image_of_mem p hr)), smul_eq_mul]
      rw [← hval C hpC l (fun r _ ↦ hl r) hl1, he, hval D hpD m (fun r _ ↦ hm r) hm1]
    obtain ⟨hCl, hCu⟩ := isFaceChain_image_parts hσ hC fun r hr ↦ (hCS hr).1
    obtain ⟨hDl, hDu⟩ := isFaceChain_image_parts hσ hD fun r hr ↦ (hDS hr).1
    -- the weight at each vertex is known from the weights of the parts
    have hind : ∀ z r, r ∈ (derived K c hc).faces → c σ ∈ r →
        (if z ∈ r then (1 : ℝ) else 0) = (if z ∈ lowPart c σ r then (1 : ℝ) else 0) +
          (if z ∈ upPart c σ r then (1 : ℝ) else 0) - if z = c σ then (1 : ℝ) else 0 := by
      intro z r hr hσr
      obtain rfl | hz := eq_or_ne z (c σ)
      · simp [hσr, (mem_lowPart hc hσ hσ).2 ⟨hσr, subset_rfl⟩,
          (mem_upPart hc hσ hr hσr hσ).2 ⟨hσr, subset_rfl⟩]
      · have h := Finset.ext_iff.1 (lowPart_union_upPart (c := c) (σ := σ) (r := r)) z
        rw [Finset.mem_union] at h
        by_cases hzl : z ∈ lowPart c σ r
        · have hzu : z ∉ upPart c σ r := fun hzu ↦
            hz (eq_centre_of_mem_lowPart_of_mem_upPart hc hσ hr hσr hzl hzu)
          simp [hzl, hzu, hz, h.1 (.inl hzl)]
        · by_cases hzu : z ∈ upPart c σ r
          · simp [hzl, hzu, hz, h.1 (.inr hzu)]
          · simp [hzl, hzu, hz, mt h.2 (by simp [hzl, hzu])]
    have key : ∀ z, ∑ r ∈ C, l r * (if z ∈ r then (1 : ℝ) else 0) =
        ∑ r ∈ D, m r * (if z ∈ r then (1 : ℝ) else 0) := fun z ↦ by
      rw [Finset.sum_congr rfl fun r hr ↦ by rw [hind z r (hC.1 r hr) (hCS hr).1],
        Finset.sum_congr (s₁ := D) rfl fun r hr ↦ by rw [hind z r (hD.1 r hr) (hDS hr).1]]
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hl1, hm1, hcov hCl hDl hxy.1 z, hcov hCu hDu hxy.2 z]
    have hsum : ∀ {C' : Finset (Finset E)} {f : Finset E → ℝ}, C' ⊆ C ∪ D → (∀ r ∉ C', f r = 0) →
        ∀ z, ∑ r ∈ C ∪ D, (if z ∈ r then f r else 0) =
          ∑ r ∈ C', f r * (if z ∈ r then (1 : ℝ) else 0) := fun hsub hf z ↦ by
      rw [← Finset.sum_subset hsub fun r _ hr ↦ by rw [hf r hr, ite_self]]
      simp only [mul_ite, mul_one, mul_zero]
    have hlm := weights_ext_of_coverage (F := C ∪ D) (T := derived K c hc)
      (fun r hr ↦ (Finset.mem_union.1 hr).elim (hC.1 r) (hD.1 r))
      (fun r _ ↦ hl r) (fun r _ ↦ hm r)
      (fun r _ q _ h h' ↦ hC.2 r (by_contra fun hn ↦ h (hl0 r hn)) q
        (by_contra fun hn ↦ h' (hl0 q hn)))
      (fun r _ q _ h h' ↦ hD.2 r (by_contra fun hn ↦ h (hm0 r hn)) q
        (by_contra fun hn ↦ h' (hm0 q hn)))
      (fun z ↦ by
        rw [hsum Finset.subset_union_left hl0, hsum Finset.subset_union_right hm0, key z])
    rw [Finset.sum_subset (s₁ := C) (s₂ := C ∪ D) Finset.subset_union_left
        fun r _ hr ↦ by rw [hl0 r hr, zero_smul],
      Finset.sum_subset (s₁ := D) (s₂ := C ∪ D) Finset.subset_union_right
        fun r _ hr ↦ by rw [hm0 r hr, zero_smul]]
    exact Finset.sum_congr rfl fun r hr ↦ by rw [hlm r hr]
  · rintro ⟨u, v⟩ ⟨hu, hv⟩
    obtain ⟨SA', μ, hA₁, hA₂, hμ, -, hμ1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hu
    obtain ⟨SB', ν, hB₁, hB₂, hν, -, hν1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hv
    obtain ⟨C, l, hC, hCS, hl, -, hlsum, hlA, hlB⟩ := exists_coupling (c₁ := c₁) hσ hA₁ hB₁
      (hA₂.trans hA) (hB₂.trans hB) hμ hν (hμ1.trans hν1.symm)
    refine ⟨∑ r ∈ C, l r • c₁ r, sum_smul_mem_chainSet (h := fun r ↦ r) (by rwa [Finset.image_id'])
      (fun r hr ↦ ?_) (fun r _ ↦ hl r) (hlsum.trans hμ1), ?_⟩
    · obtain ⟨h, h₁, h₂⟩ := hCS r hr
      exact ⟨h, hA₂ (Finset.mem_filter.1 h₁).1, hB₂ (Finset.mem_filter.1 h₂).1⟩
    · rw [splitMap_sum_smul hC (fun r _ ↦ hl r) (hlsum.trans hμ1), hlA, hlB]

/-- The chains whose parts lie in given sets are a piecewise affine product. -/
theorem isPiecewiseAffineBijOn_splitMap (hK : K.faces.Finite) (hA : SA ⊆ lowChains K c σ)
    (hB : SB ⊆ upChains K c σ) :
    IsPiecewiseAffineBijOn (splitMap σ hc₁)
      (chainSet (derived K c hc) c₁ (splitChains c σ SA SB))
      (chainSet (derived K c hc) c₁ SA ×ˢ chainSet (derived K c hc) c₁ SB) :=
  ⟨(isPiecewiseAffineOn_vertexMap (finite_derived (finite_derived hK)) _).mono
    ((isSubdivision_derived hc₁).space_eq.symm ▸ chainSet_subset_space hc₁),
    bijOn_splitMap hσ hA hB⟩

/-- The map on the part of the block inside the face. -/
theorem splitMap_of_lowChains {x : E}
    (hx : x ∈ chainSet (derived K c hc) c₁ (lowChains K c σ)) :
    splitMap σ hc₁ x = (x, c σ) := by
  obtain ⟨C, l, hC, hCS, hl, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hx
  have hp := singleton_mem_derived (hc := hc).2 ⟨σ, hσ, rfl⟩
  rw [splitMap_sum_smul hC (fun r _ ↦ hl r) hl1, Prod.mk.injEq]
  constructor
  · exact Finset.sum_congr rfl fun r hr ↦ by
      rw [(parts_of_mem_lowChains hc hσ (hC.1 r hr) (hCS hr)).1]
  · rw [Finset.sum_congr rfl fun r hr ↦ by
      rw [(parts_of_mem_lowChains hc hσ (hC.1 r hr) (hCS hr)).2, hc₁.apply_singleton hp],
      ← Finset.sum_smul, hl1, one_smul]

/-- The map on the part of the block around the face. -/
theorem splitMap_of_upChains {x : E}
    (hx : x ∈ chainSet (derived K c hc) c₁ (upChains K c σ)) :
    splitMap σ hc₁ x = (c σ, x) := by
  obtain ⟨C, l, hC, hCS, hl, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hx
  have hp := singleton_mem_derived (hc := hc).2 ⟨σ, hσ, rfl⟩
  rw [splitMap_sum_smul hC (fun r _ ↦ hl r) hl1, Prod.mk.injEq]
  constructor
  · rw [Finset.sum_congr rfl fun r hr ↦ by
      rw [(parts_of_mem_upChains hc hσ (hC.1 r hr) (hCS hr)).1, hc₁.apply_singleton hp],
      ← Finset.sum_smul, hl1, one_smul]
  · exact Finset.sum_congr rfl fun r hr ↦ by
      rw [(parts_of_mem_upChains hc hσ (hC.1 r hr) (hCS hr)).2]

end HandleCalculus
