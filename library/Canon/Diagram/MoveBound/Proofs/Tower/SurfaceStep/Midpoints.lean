/-
Midpoints on the edges with a letter make the crossings of a surface a subcomplex.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.MarkedSplit

/-!
# The curves of the letters

On a surface whose edges carry single letters of a cocycle every triangle has no letter or one
letter on two edges.  Each edge with a letter gets its midpoint, which takes the value of the tail
of the letter.  Then the edges between midpoints form curves: one meets every midpoint of a
boundary edge and two meet every other, the letter is constant along them, and the two triangles
at one of their edges are on different sides.

## Main results

* `LowDimensionalTopology.Tower.exists_midpoints`: **the curves**.
-/

open Set Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {α κ : Type*} [DecidableEq α]

section Curves

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq V] [DecidableEq κ]

/-- Edges of placed triangles with one midpoint are equal. -/
theorem HasUniqueWeights.pair_eq_of_midpoint_eq {T : Finset (Finset V)} (hP : HasUniqueWeights T)
    {a b c d : V}
    (hab : ({a, b} : Finset V) ∈ edges T) (hcd : ({c, d} : Finset V) ∈ edges T)
    (h : midpoint ℝ a b = midpoint ℝ c d) : ({a, b} : Finset V) = {c, d} := by
  have half : ∀ x y : V, ({x, y} : Finset V) ∈ edges T → ∃ t ∈ T, ∃ u : V → ℝ, IsWeight t u ∧
      ∑ z ∈ t, u z • z = midpoint ℝ x y ∧ ∀ z, u z ≠ 0 ↔ z ∈ ({x, y} : Finset V) := by
    intro x y he
    obtain ⟨h2, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
    have hne : x ≠ y := fun e => by subst e; simp at h2
    set u : V → ℝ := fun z => if z ∈ ({x, y} : Finset V) then 1 / 2 else 0
    have hu : IsWeight ({x, y} : Finset V) u := by
      refine ⟨fun z => ?_, fun z hz => if_neg hz, ?_⟩
      · simp only [u]; split_ifs <;> norm_num
      · rw [sum_pair hne]
        simp [u]
        norm_num
    obtain ⟨hu', hsum⟩ := hu.mono het
    refine ⟨t, ht, u, hu', ?_, fun z => ?_⟩
    · rw [hsum, sum_pair hne, midpoint_eq_smul_add, smul_add]
      simp [u]
    · by_cases hz : z ∈ ({x, y} : Finset V)
      · simp only [u, if_pos hz, hz, iff_true]; norm_num
      · simp only [u, if_neg hz, hz, iff_false, not_not]
  obtain ⟨t, ht, u, hu, hus, huz⟩ := half a b hab
  obtain ⟨t', ht', v, hv, hvs, hvz⟩ := half c d hcd
  have e := hP ht ht' hu hv (by rw [hus, hvs, h])
  ext z
  rw [← huz, ← hvz, e]

/-- **The curves.**  The midpoints of the edges with a letter, and the values on them. -/
theorem exists_midpoints [Nonempty κ] {T₀ T : Finset (Finset V)} {φ : V → V → FreeGroup κ}
    {ρ : V → V} {ω : V → FreeGroup κ} (hT : IsSurface T) (hP : HasUniqueWeights T)
    (hφ : IsCocycle T₀ φ) (hA : IsAnchored T₀ T ρ)
    (h1 : ∀ e ∈ edges T, ∀ x ∈ e, ∀ y ∈ e, (transfer φ ρ ω x y).norm ≤ 1) :
    ∃ (T' : Finset (Finset V)) (ρ' : V → V) (ω' : V → FreeGroup κ) (W : Finset V) (lab : V → κ),
      IsSurface T' ∧ HasUniqueWeights T' ∧ IsAnchored T₀ T' ρ' ∧
      (⋃ t ∈ T', convexHull ℝ (t : Set V)) = ⋃ t ∈ T, convexHull ℝ (t : Set V) ∧
      (IsConnected T → IsConnected T') ∧ eulerChar T' = eulerChar T ∧
      vertices T' = vertices T ∪ W ∧ Disjoint (vertices T) W ∧
      (∀ x ∈ vertices T, ρ' x = ρ x ∧ ω' x = ω x) ∧
      IsMarked T' (transfer φ ρ' ω') W lab ∧
      (∀ e ∈ edges T', ∀ x ∈ e, ∀ y ∈ e, x ∉ W → y ∉ W → transfer φ ρ' ω' x y = 1) ∧
      (∀ w ∈ W, ∃ a b, ({a, b} : Finset V) ∈ edges T ∧
        transfer φ ρ ω a b = FreeGroup.of (lab w) ∧ w = midpoint ℝ a b ∧ ρ' w = ρ a ∧
        ω' w = ω a) ∧
      (∀ f, f ∈ boundary T' ↔ ∃ x y, ({x, y} : Finset V) ∈ boundary T ∧
        ((transfer φ ρ ω x y = 1 ∧ f = {x, y}) ∨
          (transfer φ ρ ω x y ≠ 1 ∧ f = {midpoint ℝ x y, x}))) ∧
      (∀ x y, ({x, y} : Finset V) ∈ edges T → transfer φ ρ ω x y = 1 →
        ({x, y} : Finset V) ∈ edges T') ∧
      (CarriesCocycles T₀ T ρ → CarriesCocycles T₀ T' ρ') ∧ T'.card ≤ 7 * T.card := by
  classical
  set ψ₀ := transfer φ ρ ω with hψ₀
  have hψ₀c : IsCocycle T ψ₀ := hφ.transfer hA
  set M : Finset V := ((vertices T ×ˢ vertices T).filter fun q =>
    ({q.1, q.2} : Finset V) ∈ edges T ∧ ψ₀ q.1 q.2 ≠ 1).image fun q => midpoint ℝ q.1 q.2 with hM
  have hMmem : ∀ m, m ∈ M ↔ ∃ a b, ({a, b} : Finset V) ∈ edges T ∧ ψ₀ a b ≠ 1 ∧
      midpoint ℝ a b = m := fun m => by
    simp only [hM, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
    refine ⟨fun ⟨a, b, ⟨_, h, h'⟩, e⟩ => ⟨a, b, h, h', e⟩, fun ⟨a, b, h, h', e⟩ =>
      ⟨a, b, ⟨⟨?_, ?_⟩, h, h'⟩, e⟩⟩ <;>
    obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 h <;>
    exact TriangleSurface.mem_vertices.2 ⟨t, ht, het (by simp)⟩
  have hMnot : ∀ m ∈ M, m ∉ vertices T := fun m hm => by
    obtain ⟨a, b, hab, hne, rfl⟩ := (hMmem m).1 hm
    exact hP.midpoint_notMem (fun e => hne (e ▸ hψ₀c.self a)) hab
  suffices main : ∀ n, ∀ (S : Finset (Finset V)) (r : V → V) (o : V → FreeGroup κ) (W : Finset V)
      (lab : V → κ), (M \ W).card = n → W ⊆ M → IsSurface S → HasUniqueWeights S →
      IsAnchored T₀ S r →
      (⋃ t ∈ S, convexHull ℝ (t : Set V)) = ⋃ t ∈ T, convexHull ℝ (t : Set V) →
      (IsConnected T → IsConnected S) → eulerChar S = eulerChar T →
      vertices S = vertices T ∪ W → (∀ x ∈ vertices T, r x = ρ x ∧ o x = ω x) →
      IsMarked S (transfer φ r o) W lab →
      (∀ w ∈ W, ∃ a b, ({a, b} : Finset V) ∈ edges T ∧ ψ₀ a b = FreeGroup.of (lab w) ∧
        w = midpoint ℝ a b ∧ r w = ρ a ∧ o w = ω a) →
      (∀ e ∈ edges S, Disjoint e W → e ∈ edges T) →
      (∀ x y, ({x, y} : Finset V) ∈ edges T → midpoint ℝ x y ∉ W →
        ({x, y} : Finset V) ∈ edges S) →
      (∀ f, f ∈ boundary S ↔ ∃ x y, ({x, y} : Finset V) ∈ boundary T ∧
        ((midpoint ℝ x y ∉ W ∧ f = {x, y}) ∨
          (midpoint ℝ x y ∈ W ∧ f = {midpoint ℝ x y, x}))) →
      (CarriesCocycles T₀ T ρ → CarriesCocycles T₀ S r) → S.card ≤ T.card + 2 * W.card →
      ∃ (T' : Finset (Finset V)) (ρ' : V → V) (ω' : V → FreeGroup κ) (W : Finset V) (lab : V → κ),
        IsSurface T' ∧ HasUniqueWeights T' ∧ IsAnchored T₀ T' ρ' ∧
        (⋃ t ∈ T', convexHull ℝ (t : Set V)) = ⋃ t ∈ T, convexHull ℝ (t : Set V) ∧
        (IsConnected T → IsConnected T') ∧ eulerChar T' = eulerChar T ∧
        vertices T' = vertices T ∪ W ∧ Disjoint (vertices T) W ∧
        (∀ x ∈ vertices T, ρ' x = ρ x ∧ ω' x = ω x) ∧
        IsMarked T' (transfer φ ρ' ω') W lab ∧
        (∀ e ∈ edges T', ∀ x ∈ e, ∀ y ∈ e, x ∉ W → y ∉ W → transfer φ ρ' ω' x y = 1) ∧
        (∀ w ∈ W, ∃ a b, ({a, b} : Finset V) ∈ edges T ∧ ψ₀ a b = FreeGroup.of (lab w) ∧
          w = midpoint ℝ a b ∧ ρ' w = ρ a ∧ ω' w = ω a) ∧
        (∀ f, f ∈ boundary T' ↔ ∃ x y, ({x, y} : Finset V) ∈ boundary T ∧
          ((ψ₀ x y = 1 ∧ f = {x, y}) ∨ (ψ₀ x y ≠ 1 ∧ f = {midpoint ℝ x y, x}))) ∧
        (∀ x y, ({x, y} : Finset V) ∈ edges T → ψ₀ x y = 1 → ({x, y} : Finset V) ∈ edges T') ∧
        (CarriesCocycles T₀ T ρ → CarriesCocycles T₀ T' ρ') ∧ T'.card ≤ 7 * T.card by
    obtain ⟨i₀⟩ := ‹Nonempty κ›
    refine main (M \ ∅).card T ρ ω ∅ (fun _ => i₀) rfl (Finset.empty_subset _) hT hP hA rfl id rfl
      (by simp) (fun _ _ => ⟨rfl, rfl⟩) ⟨h1, fun t ht => ?_, fun e he => ?_, by simp, by simp,
        by simp⟩ (by simp) (fun e he _ => he) (fun _ _ h _ => h) (fun f => ?_) id (by simp)
    · obtain ⟨x, hx⟩ := Finset.card_pos.1 (by rw [hT.card_eq t ht]; omega : 0 < t.card)
      exact ⟨x, hx, Finset.notMem_empty x⟩
    · obtain ⟨x, hx⟩ := Finset.card_pos.1
        (by rw [(TriangleSurface.mem_edges.1 (boundary_subset_edges he)).1]; omega : 0 < e.card)
      exact ⟨x, hx, Finset.notMem_empty x⟩
    · simp only [Finset.notMem_empty, not_false_eq_true, true_and, false_and, or_false]
      refine ⟨fun hf => ?_, fun ⟨x, y, hxy, e⟩ => e ▸ hxy⟩
      obtain ⟨x, y, -, rfl⟩ := Finset.card_eq_two.1
        (TriangleSurface.mem_edges.1 (boundary_subset_edges hf)).1
      exact ⟨x, y, hf, rfl⟩
  intro n
  induction n with
  | zero =>
    intro S r o W lab hn hWM hS hSP hSA hU hc hχ hv hr hMk hmid hold hkeep hbd hcar hcard
    have hWe : W = M := Finset.Subset.antisymm hWM
      (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn))
    have hdis : Disjoint (vertices T) W :=
      Finset.disjoint_left.2 fun x hx hxW => hMnot x (hWM hxW) hx
    have hiff : ∀ x y, ({x, y} : Finset V) ∈ edges T → (midpoint ℝ x y ∉ W ↔ ψ₀ x y = 1) := by
      intro x y he
      rw [hWe, hMmem]
      refine ⟨fun h => not_not.1 fun hne => h ⟨x, y, he, hne, rfl⟩, fun h ⟨a, b, hab, hne, e⟩ => ?_⟩
      have hpair := hP.pair_eq_of_midpoint_eq hab he e
      have ha : a ∈ ({x, y} : Finset V) := hpair ▸ by simp
      have hb : b ∈ ({x, y} : Finset V) := hpair ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      refine hne ?_
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [hψ₀c.self _, h, by rw [hψ₀c.inv, h, inv_one], hψ₀c.self _]
    refine ⟨S, r, o, W, lab, hS, hSP, hSA, hU, hc, hχ, hv, hdis, hr, hMk, ?_, hmid, fun f => ?_,
      fun x y h h₁ => hkeep x y h ((hiff x y h).2 h₁), hcar, ?_⟩
    · intro e he x hx y hy hxW hyW
      rcases eq_or_ne x y with rfl | hxy
      · exact (hφ.transfer hSA).self x
      have hee : e = {x, y} := (Finset.eq_of_subset_of_card_le
        (by simp [Finset.insert_subset_iff, hx, hy])
        (by rw [(TriangleSurface.mem_edges.1 he).1, Finset.card_pair hxy])).symm
      subst hee
      have heT := hold _ he (by simp [hxW, hyW])
      have hmem : ∀ z ∈ ({x, y} : Finset V), z ∈ vertices T := fun z hz => by
        obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 heT
        exact TriangleSurface.mem_vertices.2 ⟨t, ht, het hz⟩
      have hsame : transfer φ r o x y = ψ₀ x y := by
        simp [transfer, hψ₀, hr x (hmem x (by simp)), hr y (hmem y (by simp))]
      rw [hsame, ← hiff x y heT]
      intro hWxy
      -- a marked edge has been split
      obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
      have hv' : midpoint ℝ x y ∈ vertices S := by rw [hv]; exact Finset.mem_union_right _ hWxy
      exact hSP.midpoint_notMem hxy he hv'
    · rw [hbd f]
      refine exists_congr fun x => exists_congr fun y => and_congr_right fun h => ?_
      rw [ne_eq, ← hiff x y (boundary_subset_edges h), not_not]
    · have hMcard : M.card ≤ 3 * T.card := by
        refine le_trans ?_ ((card_biUnion_le_card_mul T (fun t => t.powersetCard 2) 3
          fun t ht => by rw [Finset.card_powersetCard, hT.card_eq t ht]; rfl).trans_eq
            (mul_comm _ _))
        let f : V → Finset V := fun m => if h : m ∈ M then
          {((hMmem m).1 h).choose, ((hMmem m).1 h).choose_spec.choose} else ∅
        refine Finset.card_le_card_of_injOn f (fun m hm => ?_) fun m hm m' hm' e => ?_
        · simp only [f, dif_pos (Finset.mem_coe.1 hm)]
          exact ((hMmem m).1 hm).choose_spec.choose_spec.1
        · simp only [f, dif_pos (Finset.mem_coe.1 hm), dif_pos (Finset.mem_coe.1 hm')] at e
          obtain ⟨h₁, -, h₂⟩ := ((hMmem m).1 hm).choose_spec.choose_spec
          obtain ⟨h₁', -, h₂'⟩ := ((hMmem m').1 hm').choose_spec.choose_spec
          have ha : ((hMmem m).1 hm).choose ∈ ({((hMmem m').1 hm').choose,
              ((hMmem m').1 hm').choose_spec.choose} : Finset V) := e ▸ by simp
          have hb : ((hMmem m).1 hm).choose_spec.choose ∈ ({((hMmem m').1 hm').choose,
              ((hMmem m').1 hm').choose_spec.choose} : Finset V) := e ▸ by simp
          have hne := Finset.card_pair_eq_two_iff.1 (TriangleSurface.mem_edges.1 h₁).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          refine h₂.symm.trans (Eq.trans ?_ h₂')
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · exact absurd (ha.trans hb.symm) hne
          · exact congrArg₂ (midpoint ℝ) ha hb
          · exact (congrArg₂ (midpoint ℝ) ha hb).trans (midpoint_comm _ _)
          · exact absurd (ha.trans hb.symm) hne
      rw [hWe] at hcard
      omega
  | succ n ih =>
    intro S r o W lab hn hWM hS hSP hSA hU hc hχ hv hr hMk hmid hold hkeep hbd hcar hcard
    obtain ⟨m, hm⟩ := Finset.card_pos.1 (by omega : 0 < (M \ W).card)
    obtain ⟨hmM, hmW⟩ := Finset.mem_sdiff.1 hm
    obtain ⟨a, b, i, hab, hψ, rfl⟩ : ∃ a b i, ({a, b} : Finset V) ∈ edges T ∧
        ψ₀ a b = FreeGroup.of i ∧ midpoint ℝ a b = m := by
      obtain ⟨a, b, hab, hne, rfl⟩ := (hMmem m).1 hmM
      obtain ⟨i, hi | hi⟩ := exists_of_norm_eq_one hne (h1 _ hab a (by simp) b (by simp))
      · exact ⟨a, b, i, hab, hi, rfl⟩
      · exact ⟨b, a, i, Finset.pair_comm a b ▸ hab, by rw [hψ₀c.inv, hi, inv_inv],
          (midpoint_comm _ _).trans rfl⟩
    set p := midpoint ℝ a b with hp
    have hne : a ≠ b := fun e => FreeGroup.of_ne_one i (by rw [← hψ, e, hψ₀c.self])
    have habT : a ∈ vertices T ∧ b ∈ vertices T := by
      obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 hab
      exact ⟨TriangleSurface.mem_vertices.2 ⟨t, ht, het (by simp)⟩,
        TriangleSurface.mem_vertices.2 ⟨t, ht, het (by simp)⟩⟩
    have hWdis : ∀ x ∈ vertices T, x ∉ W := fun x hx hxW => hMnot x (hWM hxW) hx
    have habS : ({a, b} : Finset V) ∈ edges S := hkeep a b hab hmW
    obtain ⟨hsp, hP', hU', hc'⟩ := hSP.exists_split hS hne habS
    set r' := Function.update r p (r a)
    set o' := Function.update o p (o a)
    have hA' : IsAnchored T₀ (splitEdge S a b p) r' := hSA.split hsp
    have hsame : ∀ x y, x ≠ p → y ≠ p → transfer φ r' o' x y = transfer φ r o x y :=
      fun x y hx hy => by simp [r', o', transfer, hx, hy]
    have hnew : ∀ y, y ≠ p → transfer φ r' o' p y = transfer φ r o a y := fun y hy => by
      simp [r', o', transfer, hy]
    have hMk' := hMk.split hS (hφ.transfer hSA) hsp (hWdis a habT.1) (hWdis b habT.2) hmW
      (i := i) (by rw [← hψ, hψ₀]; simp [transfer, hr a habT.1, hr b habT.2])
      (hφ.transfer hA') hsame hnew
    have hWp : ∀ w ∈ W, w ≠ p := fun w hw e => hmW (e ▸ hw)
    have hTp : ∀ x ∈ vertices T, x ≠ p := fun x hx e => hMnot p hmM (e ▸ hx)
    have hmidne : ∀ x y, ({x, y} : Finset V) ∈ edges T → ({x, y} : Finset V) ≠ {a, b} →
        midpoint ℝ x y ≠ p := fun x y h hne' e => hne' (hP.pair_eq_of_midpoint_eq h hab e)
    have hpEq : ∀ x y, ({x, y} : Finset V) = {a, b} → midpoint ℝ x y = p := fun x y e => by
      have hx : x ∈ ({a, b} : Finset V) := e ▸ by simp
      have hy : y ∈ ({a, b} : Finset V) := e ▸ by simp
      have h2 : ({x, y} : Finset V).card = 2 := by rw [e]; exact Finset.card_pair hne
      have hxy := Finset.card_pair_eq_two_iff.1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [absurd rfl hxy, rfl, midpoint_comm _ _, absurd rfl hxy]
    refine ih (splitEdge S a b p) r' o' (insert p W) (Function.update lab p i) ?_
      (Finset.insert_subset hmM hWM) (hsp.isSurface hS) hP' hA' (hU'.trans hU)
      (fun h => hsp.isConnected (hc h)) (hsp.eulerChar_splitEdge.trans hχ)
      (by rw [hsp.vertices_splitEdge, hv, Finset.union_insert])
      (fun x hx => by simpa [r', o', hTp x hx] using hr x hx) hMk' (fun w hw => ?_)
      (fun e he hdis => ?_) (fun x y he hxyW => ?_) (fun f => ?_) (fun h => (hcar h).split hsp) ?_
    · rw [Finset.sdiff_insert, Finset.card_erase_of_mem hm]
      omega
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · exact ⟨a, b, hab, by rw [hψ, Function.update_self], hp,
          by simp [r', hr a habT.1], by simp [o', hr a habT.1]⟩
      · obtain ⟨x, y, h, h', h'', h₃, h₄⟩ := hmid w hw
        refine ⟨x, y, h, ?_, h'', ?_, ?_⟩
        · rw [h', Function.update_of_ne (hWp w hw)]
        · simp [r', hWp w hw, h₃]
        · simp [o', hWp w hw, h₄]
    · rw [hsp.edges_splitEdge, Finset.mem_union, Finset.mem_image] at he
      rcases he with he | ⟨v, -, rfl⟩
      · exact hold e (Finset.mem_of_mem_erase he)
          (hdis.mono_right (Finset.subset_insert _ _))
      · exact absurd (Finset.mem_insert_self p W)
          (Finset.disjoint_left.1 hdis (Finset.mem_insert_self p {v}))
    · simp only [Finset.mem_insert, not_or] at hxyW
      rw [hsp.edges_splitEdge]
      exact Finset.mem_union_left _ (Finset.mem_erase.2
        ⟨fun e => hxyW.1 (hpEq x y e), hkeep x y he hxyW.2⟩)
    · have habW : ∀ x y, midpoint ℝ x y ∈ W → ({a, b} : Finset V) ≠ {midpoint ℝ x y, x} :=
        fun x y h e => by
          have : midpoint ℝ x y ∈ ({a, b} : Finset V) := e ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with e' | e'
          exacts [hWdis a habT.1 (e' ▸ h), hWdis b habT.2 (e' ▸ h)]
      rw [hsp.boundary_splitEdge]
      constructor
      · intro hf
        have old : f ∈ boundary S → f ≠ {a, b} → ∃ x y, ({x, y} : Finset V) ∈ boundary T ∧
            ((midpoint ℝ x y ∉ insert p W ∧ f = {x, y}) ∨
              (midpoint ℝ x y ∈ insert p W ∧ f = {midpoint ℝ x y, x})) := by
          intro hf hfab
          obtain ⟨x, y, hxy, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩ := (hbd f).1 hf
          · exact ⟨x, y, hxy, .inl ⟨by
              simp [h, hmidne x y (boundary_subset_edges hxy) hfab], rfl⟩⟩
          · exact ⟨x, y, hxy, .inr ⟨Finset.mem_insert_of_mem h, rfl⟩⟩
        split_ifs at hf with hbd'
        · have habT' : ({a, b} : Finset V) ∈ boundary T := by
            obtain ⟨x, y, hxy, ⟨-, e⟩ | ⟨h, e⟩⟩ := (hbd _).1 hbd'
            exacts [e ▸ hxy, absurd e (habW x y h)]
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
            Finset.mem_singleton] at hf
          rcases hf with ⟨h, hf⟩ | rfl | rfl
          · exact old hf h
          · exact ⟨a, b, habT', .inr ⟨by simp [hp], rfl⟩⟩
          · refine ⟨b, a, by rwa [Finset.pair_comm], .inr ⟨?_, ?_⟩⟩
            · rw [midpoint_comm, ← hp]
              exact Finset.mem_insert_self _ _
            · rw [midpoint_comm b a, ← hp]
        · exact old hf fun e => hbd' (e ▸ hf)
      · rintro ⟨x, y, hxy, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
        · simp only [Finset.mem_insert, not_or] at h
          have hS' : ({x, y} : Finset V) ∈ boundary S := (hbd _).2 ⟨x, y, hxy, .inl ⟨h.2, rfl⟩⟩
          split_ifs
          · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨fun e => h.1 (hpEq x y e), hS'⟩)
          · exact hS'
        · rcases Finset.mem_insert.1 h with e | h
          · have hpair := hP.pair_eq_of_midpoint_eq (boundary_subset_edges hxy) hab e
            have hS' : ({a, b} : Finset V) ∈ boundary S :=
              (hbd _).2 ⟨x, y, hxy, .inl ⟨e ▸ hmW, hpair.symm⟩⟩
            rw [if_pos hS', e]
            refine Finset.mem_union_right _ ?_
            have hx : x ∈ ({a, b} : Finset V) := hpair ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            exacts [.inl rfl, .inr rfl]
          · have hS' : ({midpoint ℝ x y, x} : Finset V) ∈ boundary S :=
              (hbd _).2 ⟨x, y, hxy, .inr ⟨h, rfl⟩⟩
            split_ifs
            · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨(habW x y h).symm, hS'⟩)
            · exact hS'
    · have := Finset.card_insert_of_notMem hmW
      rw [← hp] at hc'
      omega

end Curves

end LowDimensionalTopology.Tower
