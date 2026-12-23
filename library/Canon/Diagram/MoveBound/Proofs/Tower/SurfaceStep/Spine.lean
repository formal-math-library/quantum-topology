/-
Midpoints that cut a collapsed surface back to single letters of its spine.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.SpineSplit

/-!
# Single letters of the spine

The edges of a collapsed surface carry words in the edges that stay, and on every triangle the
word of the free edge is those of the other two in a row.  Of the longest words take that of the
triangle of greatest rank: both its parts are shorter and not empty, so the midpoint of the edge,
with the word of the third corner, leaves the same rule on the new triangles.  In the end every
edge has at most one letter, every midpoint hangs on an old vertex by empty edges, and every letter
is on exactly two edges of the boundary, as the splits keep its number there.

## Main definitions

* `LowDimensionalTopology.Tower.spineWord`.

## Main results

* `LowDimensionalTopology.Tower.exists_isSpineWords`: the words at the start.
* `LowDimensionalTopology.Tower.exists_spine`: **single letters of the spine**.
-/

open Set Finset Canon Canon.TriangleSurface FreeGroup

noncomputable section

namespace LowDimensionalTopology.Tower

section Start

variable {α : Type*} [LinearOrder α] {K : Finset (Finset α)} {rank : Finset α → ℕ}
  {free : Finset α → Finset α} {a b c : α}

open Classical in
/-- The letters of an edge pushed off free edges at most `n` times in a row, none cancelled. -/
def spineWord (K : Finset (Finset α)) (free : Finset α → Finset α) :
    ℕ → α → α → List ((α × α) × Bool)
  | 0, a, b => [edgeLetter a b]
  | n + 1, a, b =>
    if h : ∃ c, IsFreeEdge K free a b c then
      spineWord K free n a h.choose ++ spineWord K free n h.choose b
    else [edgeLetter a b]

/-- The letter of an edge from either end. -/
theorem edgeLetter_symm (hab : a ≠ b) : [edgeLetter b a] = invRev [edgeLetter a b] := by
  rcases hab.lt_or_gt with h | h <;> simp [edgeLetter, invRev, h, h.not_gt]

/-- The letters backwards. -/
theorem spineWord_symm (hK : IsCollapse K rank free) : ∀ (n : ℕ) (a b : α), a ≠ b →
    spineWord K free n b a = invRev (spineWord K free n a b)
  | 0, a, b, hab => edgeLetter_symm hab
  | n + 1, a, b, hab => by
    by_cases hc : ∃ c, IsFreeEdge K free a b c
    · have hc' : ∃ c, IsFreeEdge K free b a c := ⟨_, hc.choose_spec.symm⟩
      rw [spineWord, dif_pos hc', spineWord, dif_pos hc,
        hK.eq_of_isFreeEdge hc.choose_spec.symm hc'.choose_spec, invRev_append,
        ← spineWord_symm hK n _ _ hc.choose_spec.2.2.1,
        ← spineWord_symm hK n _ _ hc.choose_spec.2.2.2.1.symm]
    · have hc' : ¬ ∃ c, IsFreeEdge K free b a c := fun ⟨c, h⟩ => hc ⟨c, h.symm⟩
      rw [spineWord, dif_neg hc', spineWord, dif_neg hc]
      exact edgeLetter_symm hab

/-- A word is at most exponential. -/
theorem length_spineWord_le : ∀ (n : ℕ) (a b : α), (spineWord K free n a b).length ≤ 2 ^ n
  | 0, _, _ => le_rfl
  | n + 1, a, b => by
    have := Nat.one_le_two_pow (n := n)
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
    rw [spineWord]
    split_ifs with hc
    · have h₁ := length_spineWord_le n a hc.choose
      have h₂ := length_spineWord_le n hc.choose b
      rw [List.length_append]
      omega
    · rw [List.length_singleton]
      omega

/-- The letters of an edge make the value of its pushed walk. -/
theorem mk_spineWord : ∀ (n : ℕ) (a b : α), triangleFill K a a b → a ≠ b →
    FreeGroup.mk (spineWord K free n a b) = walkProd edgeValue (collapseWalk K free n a b)
  | 0, a, b, _, hab => by
    simp [spineWord, collapseWalk, walkProd_cons_cons, walkProd_singleton, edgeValue, hab]
  | n + 1, a, b, _, hab => by
    by_cases hc : ∃ c, IsFreeEdge K free a b c
    · obtain ⟨hs, -, hac, hbc, -⟩ := hc.choose_spec
      have h₁ : triangleFill K a a hc.choose := ⟨_, hs, by simp, by simp, by simp⟩
      have h₂ : triangleFill K hc.choose hc.choose b := ⟨_, hs, by simp, by simp, by simp⟩
      obtain ⟨t, ht⟩ := exists_eq_cons
        (IsCollapse.collapseWalk_spec (free := free) n hc.choose b h₂).1
      rw [spineWord, dif_pos hc, collapseWalk, dif_pos hc, ← mul_mk, mk_spineWord n _ _ h₁ hac,
        mk_spineWord n _ _ h₂ hbc.symm,
        walkProd_join _ _ (IsCollapse.collapseWalk_spec (free := free) n a hc.choose h₁).2.1, ht]
      rfl
    · rw [spineWord, dif_neg hc, collapseWalk, dif_neg hc]
      simp [walkProd_cons_cons, walkProd_singleton, edgeValue, hab]

/-- The letter of an edge that stays. -/
theorem edgeLetter_fst_mem (h : ({a, b} : Finset α) ∈ edges K \ K.image free) :
    (edgeLetter a b).1 ∈ spineLetters K free := by
  obtain ⟨he, hnot⟩ := Finset.mem_sdiff.1 h
  obtain ⟨h2, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
  have hab : a ≠ b := fun e => by simp [e] at h2
  have hva : a ∈ TriangleSurface.vertices K :=
    TriangleSurface.mem_vertices.2 ⟨t, ht, het (by simp)⟩
  have hvb : b ∈ TriangleSurface.vertices K :=
    TriangleSurface.mem_vertices.2 ⟨t, ht, het (by simp)⟩
  rw [edgeLetter]
  split_ifs with hlt
  · exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hva, hvb⟩, hlt, h⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hvb, hva⟩,
      lt_of_le_of_ne (not_lt.1 hlt) hab.symm, by rwa [Finset.pair_comm]⟩

/-- An edge in the image of the free edges has the third corner of its triangle. -/
theorem exists_isFreeEdge (hK : IsCollapse K rank free) (hab : a ≠ b)
    (h : ({a, b} : Finset α) ∈ K.image free) : ∃ c, IsFreeEdge K free a b c := by
  obtain ⟨t, ht, hf⟩ := Finset.mem_image.1 h
  obtain ⟨c, hc⟩ : ∃ c, (t.erase a).erase b = {c} := Finset.card_eq_one.1 (by
    have hat : a ∈ t := (hK.free_spec t ht).1 (by simp [hf])
    have hbt : b ∈ t := (hK.free_spec t ht).1 (by simp [hf])
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hbt⟩),
      Finset.card_erase_of_mem hat, hK.card t ht])
  have hmem : c ∈ (t.erase a).erase b := hc.ge (Finset.mem_singleton_self c)
  simp only [Finset.mem_erase] at hmem
  have ht' : t = {a, b, c} := by
    rw [← Finset.insert_erase ((hK.free_spec t ht).1 (by simp [hf]) : a ∈ t),
      ← Finset.insert_erase (Finset.mem_erase.2 ⟨hab.symm,
        (hK.free_spec t ht).1 (by simp [hf])⟩ : b ∈ t.erase a), hc]
  exact ⟨c, ht' ▸ ht, hab, Ne.symm hmem.2.1, Ne.symm hmem.1, ht' ▸ hf⟩

/-- Once the rounds are used up the letters stay, and are of edges that stay. -/
theorem spineWord_spec (hK : IsCollapse K rank free) : ∀ (n : ℕ) (a b : α), a ≠ b →
    ({a, b} : Finset α) ∈ edges K →
    (∀ c, IsFreeEdge K free a b c → K.card ≤ rank {a, b, c} + n) →
    spineWord K free (n + 1) a b = spineWord K free n a b ∧
      ∀ l ∈ spineWord K free n a b, l.1 ∈ spineLetters K free
  | 0, a, b, hab, he, h => by
    have hno : ¬ ∃ c, IsFreeEdge K free a b c := fun ⟨c, hc⟩ =>
      absurd (hK.lt _ hc.1) (by have := h c hc; omega)
    refine ⟨by simp [spineWord, hno], fun l hl => ?_⟩
    obtain rfl : l = edgeLetter a b := by simpa [spineWord] using hl
    exact edgeLetter_fst_mem
      (Finset.mem_sdiff.2 ⟨he, fun hi => hno (exists_isFreeEdge hK hab hi)⟩)
  | n + 1, a, b, hab, he, h => by
    by_cases hc : ∃ c, IsFreeEdge K free a b c
    · obtain ⟨hs, -, hac, hbc, -⟩ := hc.choose_spec
      have hrec : ∀ {x y : α}, x ∈ ({a, b, hc.choose} : Finset α) →
          y ∈ ({a, b, hc.choose} : Finset α) → x ≠ y → x = hc.choose ∨ y = hc.choose →
          spineWord K free (n + 1) x y = spineWord K free n x y ∧
            ∀ l ∈ spineWord K free n x y, l.1 ∈ spineLetters K free := fun {x y} hx hy hxy hz =>
        spineWord_spec hK n x y hxy (TriangleSurface.mem_edges.2
          ⟨Finset.card_pair hxy, _, hs, Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy)⟩)
          fun d hd => by
            have := hK.rank_lt hc.choose_spec hd hx hy hz
            have := h _ hc.choose_spec
            omega
      obtain ⟨e₁, l₁⟩ := hrec (x := a) (y := hc.choose) (by simp) (by simp) hac (Or.inr rfl)
      obtain ⟨e₂, l₂⟩ :=
        hrec (x := hc.choose) (y := b) (by simp) (by simp) hbc.symm (Or.inl rfl)
      refine ⟨?_, fun l hl => ?_⟩
      · rw [spineWord, dif_pos hc, e₁, e₂]
        conv_rhs => rw [spineWord, dif_pos hc]
      · rw [spineWord, dif_pos hc, List.mem_append] at hl
        exact hl.elim (l₁ l) (l₂ l)
    · refine ⟨?_, fun l hl => ?_⟩
      · rw [spineWord, dif_neg hc]
        conv_rhs => rw [spineWord, dif_neg hc]
      · obtain rfl : l = edgeLetter a b := by simpa [spineWord, hc] using hl
        exact edgeLetter_fst_mem
          (Finset.mem_sdiff.2 ⟨he, fun hi => hc (exists_isFreeEdge hK hab hi)⟩)

/-- **The words at the start.** -/
theorem exists_isSpineWords (hK : IsCollapse K rank free) (hS : IsSurface K) :
    ∃ wd, IsSpineWords K (collapseValue K free) (spineLetters K free) (TriangleSurface.vertices K)
      wd free rank ∧ ∀ x y, (wd x y).length ≤ 2 ^ K.card := by
  classical
  let wd : α → α → List ((α × α) × Bool) := fun x y =>
    if x = y then [] else spineWord K free K.card x y
  have hdiag : ∀ x, wd x x = [] := fun x => if_pos rfl
  have hne : ∀ {x y}, x ≠ y → wd x y = spineWord K free K.card x y := fun h => if_neg h
  have hsymm : ∀ x y, wd y x = invRev (wd x y) := fun x y => by
    rcases eq_or_ne x y with rfl | hxy
    · simp [hdiag]
    · rw [hne hxy, hne hxy.symm, spineWord_symm hK _ _ _ hxy]
  have hedge : ∀ {t : Finset α}, t ∈ K → ∀ {x y}, x ∈ t → y ∈ t → x ≠ y →
      ({x, y} : Finset α) ∈ edges K := fun {t} ht {x y} hx hy hxy =>
    TriangleSurface.mem_edges.2 ⟨Finset.card_pair hxy, _, ht,
      Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy)⟩
  have hspec : ∀ t ∈ K, ∃ x y z, t = {x, y, z} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ free t = {x, y} ∧
      wd x y = wd x z ++ wd z y := by
    intro t ht
    obtain ⟨x, y, hxy, hf⟩ := Finset.card_eq_two.1 (hK.free_spec t ht).2.1
    obtain ⟨z, hc⟩ := exists_isFreeEdge hK hxy (Finset.mem_image.2 ⟨t, ht, hf⟩)
    obtain rfl : t = {x, y, z} := by
      by_contra hne'
      have h₁ := (hK.free_spec t ht).2.2 _ hc.1 (Ne.symm hne') (by
        rw [hf]; simp [Finset.insert_subset_iff])
      have h₂ := (hK.free_spec _ hc.1).2.2 _ ht hne' (by
        rw [hc.2.2.2.2, ← hf]; exact (hK.free_spec t ht).1)
      omega
    refine ⟨x, y, z, rfl, hxy, hc.2.2.1, hc.2.2.2.1, hf, ?_⟩
    have hex : ∃ w, IsFreeEdge K free x y w := ⟨z, hc⟩
    obtain ⟨n, hn⟩ : ∃ n, K.card = n + 1 := ⟨K.card - 1, by have := hK.lt _ ht; omega⟩
    rw [hne hxy, hne hc.2.2.1, hne hc.2.2.2.1.symm, hn]
    conv_lhs => rw [spineWord, dif_pos hex, hK.eq_of_isFreeEdge hc hex.choose_spec]
    rw [(spineWord_spec hK n x z hc.2.2.1 (hedge ht (by simp) (by simp) hc.2.2.1) fun d hd => by
        have := hK.rank_lt hc hd (by simp) (by simp) (Or.inr rfl)
        omega).1,
      (spineWord_spec hK n z y hc.2.2.2.1.symm
        (hedge ht (by simp) (by simp) hc.2.2.2.1.symm) fun d hd => by
        have := hK.rank_lt hc hd (by simp) (by simp) (Or.inl rfl)
        omega).1]
  have hshort : ∀ {e}, e ∈ edges K \ K.image free → ∀ x ∈ e, ∀ y ∈ e, x ≠ y →
      wd x y = [edgeLetter x y] := by
    intro e he x hx y hy hxy
    obtain ⟨he, hnot⟩ := Finset.mem_sdiff.1 he
    obtain rfl : e = {x, y} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy))
      (by rw [(TriangleSurface.mem_edges.1 he).1, Finset.card_pair hxy])).symm
    have hno : ¬ ∃ c, IsFreeEdge K free x y c := fun ⟨c, hc⟩ =>
      hnot (Finset.mem_image.2 ⟨_, hc.1, hc.2.2.2.2⟩)
    rw [hne hxy]
    cases K.card with
    | zero => rfl
    | succ n => rw [spineWord, dif_neg hno]
  refine ⟨wd, ⟨hdiag, hsymm, ?_, ?_, hspec, fun u hu v hv => (hK.free_spec u hu).2.2 v hv, ?_,
    fun x hx => ⟨x, hx, Relation.ReflTransGen.refl⟩, ?_⟩, fun x y => ?_⟩
  · intro t ht x hx y hy
    rcases eq_or_ne x y with rfl | hxy
    · rw [hdiag, (hK.isCocycle_collapseValue).self]; rfl
    · rw [hne hxy]
      exact mk_spineWord _ _ _ ⟨t, ht, hx, hx, hy⟩ hxy
  · intro t ht x hx y hy l hl
    rcases eq_or_ne x y with rfl | hxy
    · simp [hdiag] at hl
    · rw [hne hxy] at hl
      exact (spineWord_spec hK K.card x y hxy (hedge ht hx hy hxy)
        fun c _ => Nat.le_add_left _ _).2 l hl
  · intro e he x hx y hy hlen
    by_contra hno
    rcases eq_or_ne x y with rfl | hxy
    · simp [hdiag] at hlen
    · rw [hshort (Finset.mem_sdiff.2 ⟨he, fun hi => hno (Finset.mem_image.1 hi)⟩) x hx y hy hxy]
        at hlen
      simp at hlen
  · intro i hi
    obtain ⟨-, hlt, hi'⟩ := Finset.mem_filter.1 hi
    set n : Finset α → ℕ := edgeCount wd i
    have hpow : ∀ t ∈ K, ∑ e ∈ t.powersetCard 2, n e = 2 * n (free t) := by
      intro t ht
      obtain ⟨x, y, z, rfl, hxy, hxz, hyz, hf, hw⟩ := hspec t ht
      have d₁ : ({x, y} : Finset α) ≠ {x, z} := fun e => by
        have : y ∈ ({x, z} : Finset α) := e ▸ by simp
        simp [hxy.symm, hyz] at this
      have d₂ : ({x, y} : Finset α) ≠ {z, y} := fun e => by
        have : x ∈ ({z, y} : Finset α) := e ▸ by simp
        simp [hxy, hxz] at this
      have hne₂ : ({x, z} : Finset α) ≠ {z, y} := fun e => by
        have : x ∈ ({z, y} : Finset α) := e ▸ by simp
        simp [hxy, hxz] at this
      have hne₁ : ({x, y} : Finset α) ∉ ({{x, z}, {z, y}} : Finset (Finset α)) := by
        simp [d₁, d₂]
      have hset : ({x, y, z} : Finset α).powersetCard 2 = {{x, y}, {x, z}, {z, y}} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · simp [Finset.insert_subset_iff, Finset.mem_powersetCard, hxy, hxz, hyz.symm]
        · rw [Finset.card_powersetCard, Finset.card_insert_of_notMem hne₁, Finset.card_pair hne₂,
            Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩]
          rfl
      rw [hset, Finset.sum_insert hne₁, Finset.sum_pair hne₂, hf]
      simp only [n, edgeCount_pair hdiag hsymm i hxy, edgeCount_pair hdiag hsymm i hxz,
        edgeCount_pair hdiag hsymm i hyz.symm, hw, List.countP_append]
      omega
    -- twice the free edges are every edge as often as it has triangles
    have hdeg : ∑ e ∈ edges K, degree K e * n e = 2 * ∑ e ∈ K.image free, n e := by
      rw [Finset.sum_image (fun u hu v hv huv => by_contra fun hne' => by
        have h₁ := (hK.free_spec u hu).2.2 v hv (Ne.symm hne') (huv ▸ (hK.free_spec v hv).1)
        have h₂ := (hK.free_spec v hv).2.2 u hu hne' (huv ▸ (hK.free_spec u hu).1)
        omega), Finset.mul_sum, ← Finset.sum_congr rfl hpow]
      simp only [degree, Finset.card_filter, Finset.sum_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
      rw [Finset.mem_filter, TriangleSurface.mem_edges, Finset.mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, t, ht, h.1⟩, h.1⟩⟩
    have hstay : ∑ e ∈ edges K \ K.image free, n e = 2 := by
      rw [Finset.sum_eq_single_of_mem _ hi' fun e he hne' => ?_]
      · simp only [n]
        rw [edgeCount_pair hdiag hsymm i hlt.ne, hshort hi' i.1 (by simp) i.2 (by simp) hlt.ne]
        simp [edgeLetter, hlt]
      · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1
          (TriangleSurface.mem_edges.1 (Finset.mem_sdiff.1 he).1).1
        simp only [n]
        rw [edgeCount_pair hdiag hsymm i hpq, hshort he p (by simp) q (by simp) hpq]
        have hi'' : (edgeLetter p q).1 ≠ i := fun e => hne' (by
          rw [← e, edgeLetter]
          split_ifs
          exacts [rfl, Finset.pair_comm _ _])
        simp [hi'']
    have hfree : K.image free ⊆ edges K := fun e he => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 he
      exact TriangleSurface.mem_edges.2 ⟨(hK.free_spec t ht).2.1, t, ht, (hK.free_spec t ht).1⟩
    have hsum : ∑ e ∈ boundary K, n e + ∑ e ∈ edges K, degree K e * n e =
        2 * ∑ e ∈ edges K, n e := by
      rw [boundary, Finset.sum_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
      have hpos : 0 < degree K e := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, het⟩⟩
      have := hS.degree_le e he
      rcases (show degree K e = 1 ∨ degree K e = 2 by omega) with h | h <;> simp [h, two_mul]
    rw [hdeg, ← Finset.sum_sdiff hfree, hstay] at hsum
    show ∑ e ∈ boundary K, n e = 4
    omega
  · rcases eq_or_ne x y with rfl | hxy
    · rw [hdiag]; exact Nat.zero_le _
    · rw [hne hxy]; exact length_spineWord_le _ _ _

end Start

/-- A letter is no inverse of a letter. -/
theorem inv_of_ne_of {κ : Type*} [DecidableEq κ] (i j : κ) :
    (FreeGroup.of i)⁻¹ ≠ FreeGroup.of j := fun e => by
  have := congrArg FreeGroup.toWord e
  simp [toWord_inv, invRev, toWord_of] at this

/-- **Single letters of the spine.**  Midpoints leave at most one letter on every edge, hang every
vertex on an old one by empty edges and put every letter on two edges of the boundary; what is
kept by such midpoints holds of the result. -/
theorem exists_spine {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [LinearOrder W]
    {R : Finset (Finset W)} {rank : Finset W → ℕ} {free : Finset W → Finset W}
    (hR : IsSurface R) (hconn : IsConnected R) (hP : HasUniqueWeights R)
    (hK : IsCollapse R rank free)
    (Q : Finset (Finset W) → (W → W) → (W → FreeGroup (W × W)) → Prop) (hQ₀ : Q R id 1)
    (hQ : ∀ (S : Finset (Finset W)) (ρ : W → W) (ω : W → FreeGroup (W × W)) (a b : W)
      (g : FreeGroup (W × W)), IsSurface S → HasUniqueWeights S → IsAnchored R S ρ → a ≠ b →
      ({a, b} : Finset W) ∈ edges S → Q S ρ ω →
      Q (splitEdge S a b (midpoint ℝ a b)) (Function.update ρ (midpoint ℝ a b) (ρ a))
        (Function.update ω (midpoint ℝ a b) g)) :
    ∃ (R₁ : Finset (Finset W)) (ρ : W → W) (ω : W → FreeGroup (W × W)),
      IsSurface R₁ ∧ HasUniqueWeights R₁ ∧ IsAnchored R R₁ ρ ∧
      (⋃ t ∈ R₁, convexHull ℝ (t : Set W)) = ⋃ t ∈ R, convexHull ℝ (t : Set W) ∧
      IsConnected R₁ ∧ eulerChar R₁ = eulerChar R ∧
      TriangleSurface.vertices R ⊆ TriangleSurface.vertices R₁ ∧
      (∀ x ∈ TriangleSurface.vertices R, ρ x = x ∧ ω x = 1) ∧
      (∀ e ∈ edges R₁, ∀ x ∈ e, ∀ y ∈ e, transfer (collapseValue R free) ρ ω x y = 1 ∨
        ∃ i ∈ spineLetters R free, transfer (collapseValue R free) ρ ω x y = FreeGroup.of i ∨
          transfer (collapseValue R free) ρ ω x y = (FreeGroup.of i)⁻¹) ∧
      (∀ x ∈ TriangleSurface.vertices R₁, ∃ v ∈ TriangleSurface.vertices R, Relation.ReflTransGen
        (EdgeLinked ((edges R₁).filter fun e =>
          ∀ a ∈ e, ∀ b ∈ e, transfer (collapseValue R free) ρ ω a b = 1)) x v) ∧
      (∀ i ∈ spineLetters R free, ((boundary R₁).filter fun e =>
          ∃ a ∈ e, ∃ b ∈ e, transfer (collapseValue R free) ρ ω a b = FreeGroup.of i).card = 2) ∧
      Q R₁ ρ ω ∧ R₁.card ≤ 7 ^ (2 ^ R.card) * (3 * R.card) := by
  classical
  set φ := collapseValue R free
  set I := spineLetters R free
  set V₀ := TriangleSurface.vertices R
  have hφ : IsCocycle R φ := hK.isCocycle_collapseValue
  let ok : Finset (Finset W) × (W → W) × (W → FreeGroup (W × W)) ×
      (W → W → List ((W × W) × Bool)) × (Finset W → Finset W) × (Finset W → ℕ) → Prop :=
    fun ⟨S, ρ, ω, wd, fr, rk⟩ => IsSurface S ∧ HasUniqueWeights S ∧ IsAnchored R S ρ ∧
      (⋃ t ∈ S, convexHull ℝ (t : Set W)) = ⋃ t ∈ R, convexHull ℝ (t : Set W) ∧
      IsConnected S ∧ eulerChar S = eulerChar R ∧ V₀ ⊆ TriangleSurface.vertices S ∧
      (∀ x ∈ V₀, ρ x = x ∧ ω x = 1) ∧ Q S ρ ω ∧
      IsSpineWords S (transfer φ ρ ω) I V₀ wd fr rk
  let σ := {q // ok q}
  let count : σ → ℕ → ℕ := fun s M => ((edges s.1.1).filter fun e =>
    ∃ x ∈ e, ∃ y ∈ e, (s.1.2.2.2.1 x y).length = M).card
  let size : σ → ℕ := fun s => 3 * s.1.1.card
  have hcount : ∀ s M, count s M ≤ size s := fun s M =>
    (Finset.card_filter_le _ _).trans ((Finset.card_biUnion_le_card_mul _ _ 3 fun t ht => by
      rw [Finset.card_powersetCard, s.2.1.card_eq t ht]; rfl).trans_eq (mul_comm _ _))
  have step : ∀ s M, 2 ≤ M → (∀ N, M < N → count s N = 0) → 0 < count s M →
      ∃ s', (∀ N, M < N → count s' N = 0) ∧ count s' M < count s M ∧ size s' ≤ size s + 6 := by
    rintro ⟨⟨S, r, o, wd, fr, rk⟩, hS, hSP, hSA, hU, hSc, hχ, hvs, hfix, hQs, hI⟩ M hM htop hpos
    have hle : ∀ e ∈ edges S, ∀ x ∈ e, ∀ y ∈ e, (wd x y).length ≤ M := fun e he x hx y hy => by
      by_contra hc
      have := Finset.card_eq_zero.1 (htop _ (Nat.lt_of_not_le hc))
      exact Finset.eq_empty_iff_forall_notMem.1 this e
        (Finset.mem_filter.2 ⟨he, x, hx, y, hy, rfl⟩)
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.1 hpos
    obtain ⟨s, hs, a, b, c, hab, hca, hcb, hseq, hfree, hw, hlen, hac, hcb', hor⟩ :=
      hI.exists_splitPoint hS hM ⟨e₀, (Finset.mem_filter.1 he₀).1, (Finset.mem_filter.1 he₀).2⟩
    have he : ({a, b} : Finset W) ∈ edges S := TriangleSurface.mem_edges.2
      ⟨Finset.card_pair hab, s, hs, by rw [hseq]; simp [Finset.insert_subset_iff]⟩
    obtain ⟨hsp, hP', hU', hcard⟩ := hSP.exists_split hS hab he
    set p := midpoint ℝ a b
    set r' := Function.update r p (r a)
    set o' := Function.update o p (o a * transfer φ r o a c)
    have hA' : IsAnchored R (splitEdge S a b p) r' := hSA.split hsp
    have hψ : IsCocycle S (transfer φ r o) := hφ.transfer hSA
    obtain ⟨wd', fr', rk', hI', hlens⟩ := hI.exists_split (ψ' := transfer φ r' o') hψ hsp hs hca
      hcb hseq hw hfree hac hcb' hor (hφ.transfer hA')
      (fun x y hx hy => by simp [r', o', transfer, hx, hy])
      fun x hx => by
        rw [hψ.inv a c]
        simp [r', o', transfer, hx, mul_assoc]
    refine ⟨⟨(splitEdge S a b p, r', o', wd', fr', rk'), hsp.isSurface hS, hP', hA',
      hU'.trans hU, hsp.isConnected hSc, hsp.eulerChar_splitEdge.trans hχ,
      hvs.trans (by rw [hsp.vertices_splitEdge]; exact Finset.subset_insert _ _),
      fun x hx => ?_, hQ S r o a b _ hS hSP hSA hab he hQs, hI'⟩, fun N hN => ?_, ?_, ?_⟩
    · have hxp : x ≠ p := fun e => hsp.notMem (e ▸ hvs hx)
      simpa [r', o', hxp] using hfix x hx
    · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun f hf => ?_)
      rintro ⟨x, hx, y, hy, hxy⟩
      dsimp only at hxy
      rcases hlens M hle hlen f hf x hx y hy with h | ⟨hf', heq⟩
      · omega
      · rw [heq] at hxy
        have := hle f (Finset.mem_of_mem_erase hf') x hx y hy
        omega
    · refine lt_of_le_of_lt (Finset.card_le_card ?_)
        (Finset.card_erase_lt_of_mem (Finset.mem_filter.2
          ⟨he, a, by simp, b, by simp, hlen⟩ : ({a, b} : Finset W) ∈
            (edges S).filter fun e => ∃ x ∈ e, ∃ y ∈ e, (wd x y).length = M))
      intro f hf
      obtain ⟨hf, x, hx, y, hy, hxy⟩ := Finset.mem_filter.1 hf
      dsimp only at hxy
      rcases hlens M hle hlen f hf x hx y hy with h | ⟨hf', heq⟩
      · omega
      · exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hf').1, Finset.mem_filter.2
          ⟨(Finset.mem_erase.1 hf').2, x, hx, y, hy,
            by show (wd x y).length = M; rw [← heq]; exact hxy⟩⟩
    · show 3 * (splitEdge S a b p).card ≤ 3 * S.card + 6
      omega
  obtain ⟨wd₀, hI₀, hL⟩ := exists_isSpineWords hK hR
  have hid : transfer φ id (1 : W → FreeGroup (W × W)) = φ := by
    funext x y
    simp [transfer]
  obtain ⟨⟨⟨R₁, ρ, ω, wd, fr, rk⟩, hS, hSP, hSA, hU, hSc, hχ, hvs, hfix, hQs, hI⟩, hzero, hsize⟩ :=
    exists_forall_count_eq_zero size count 6 hcount step (2 ^ R.card)
      ⟨(R, id, 1, wd₀, free, rank), hR, hP,
        fun t ht => ⟨t, ht, by rw [Finset.image_id], Set.Subset.refl _⟩, rfl, hconn, rfl,
        Finset.Subset.refl _, fun _ _ => ⟨rfl, rfl⟩, hQ₀, by rw [hid]; exact hI₀⟩
      fun N hN => Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun e _ =>
        fun ⟨x, _, y, _, h⟩ => absurd h (ne_of_lt ((hL x y).trans_lt hN)))
  have hshort : ∀ e ∈ edges R₁, ∀ x ∈ e, ∀ y ∈ e, wd x y = [] ∨
      ∃ i β, wd x y = [(i, β)] ∧ i ∈ I ∧ transfer φ ρ ω x y = FreeGroup.mk [(i, β)] := by
    intro e he x hx y hy
    obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
    match hl : wd x y with
    | [] => exact .inl rfl
    | [(i, β)] => exact .inr ⟨i, β, rfl,
        hI.letters t ht x (het hx) y (het hy) (i, β) (by simp [hl]),
        by rw [← hI.value t ht x (het hx) y (het hy), hl]⟩
    | _ :: _ :: _ =>
      exact (Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1
        (hzero (wd x y).length (by simp [hl]))) e
        (Finset.mem_filter.2 ⟨he, x, hx, y, hy, rfl⟩)).elim
  have hval : ∀ {e}, e ∈ edges R₁ → ∀ x ∈ e, ∀ y ∈ e,
      transfer φ ρ ω x y = FreeGroup.mk (wd x y) := fun he x hx y hy =>
    let ⟨_, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
    (hI.value t ht x (het hx) y (het hy)).symm
  refine ⟨R₁, ρ, ω, hS, hSP, hSA, hU, hSc, hχ, hvs, hfix, fun e he x hx y hy => ?_, fun x hx => ?_,
    fun i hi => ?_, hQs, (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 3)).trans hsize⟩
  · rcases hshort e he x hx y hy with h | ⟨i, β, -, hi, h⟩
    · exact .inl (by rw [hval he x hx y hy, h]; rfl)
    · refine .inr ⟨i, hi, ?_⟩
      cases β
      · exact .inr (h.trans (by rw [FreeGroup.of, inv_mk]; rfl))
      · exact .inl h
  · obtain ⟨v, hv, hxv⟩ := hI.linked x hx
    refine ⟨v, hv, Relation.ReflTransGen.mono (fun y z ⟨e, he, hye, hze⟩ => ⟨e,
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 he).1, fun a ha b hb => ?_⟩, hye, hze⟩) _ _ hxv⟩
    rw [hval (Finset.mem_filter.1 he).1 a ha b hb, (Finset.mem_filter.1 he).2 a ha b hb]
    rfl
  · have h4 := hI.ends i hi
    rw [Finset.sum_congr rfl (g := fun e => if ∃ a ∈ e, ∃ b ∈ e,
        transfer φ ρ ω a b = FreeGroup.of i then 2 else 0) fun e he => ?_,
      ← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at h4
    · omega
    have he' := boundary_subset_edges he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (TriangleSurface.mem_edges.1 he').1
    rw [edgeCount_pair hI.diag hI.symm i hab]
    have hone : ∀ x, transfer φ ρ ω x x = 1 := (hφ.transfer hSA).self
    have hinv : transfer φ ρ ω b a = (transfer φ ρ ω a b)⁻¹ := (hφ.transfer hSA).inv a b
    rcases hshort _ he' a (by simp) b (by simp) with h | ⟨j, β, h, -, hj⟩
    · have hab1 : transfer φ ρ ω a b = 1 := by rw [hval he' a (by simp) b (by simp), h]; rfl
      rw [if_neg, h, List.countP_nil]
      rintro ⟨x, hx, y, hy, hxy⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [hone, hinv, hab1, (FreeGroup.of_ne_one i).symm] at hxy
    · rw [h]
      by_cases hji : j = i
      · subst hji
        rw [if_pos]
        · simp
        cases β
        · exact ⟨b, by simp, a, by simp, by rw [hinv, hj, inv_mk]; rfl⟩
        · exact ⟨a, by simp, b, by simp, hj⟩
      · rw [if_neg]
        · simp [hji]
        rintro ⟨x, hx, y, hy, hxy⟩
        have hof : ∀ {g : FreeGroup (W × W)}, g = FreeGroup.mk [(j, β)] →
            g ≠ FreeGroup.of i ∧ g⁻¹ ≠ FreeGroup.of i := by
          rintro g rfl
          cases β
          · rw [show FreeGroup.mk [(j, false)] = (FreeGroup.of j)⁻¹ by
              rw [FreeGroup.of, inv_mk]; rfl, inv_inv]
            exact ⟨inv_of_ne_of j i, fun e => hji (FreeGroup.of_injective e)⟩
          · exact ⟨fun e => hji (FreeGroup.of_injective e), inv_of_ne_of j i⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (FreeGroup.of_ne_one i) ((hone _).symm.trans hxy).symm
        · exact (hof hj).1 hxy
        · exact (hof hj).2 (hinv ▸ hxy)
        · exact (FreeGroup.of_ne_one i) ((hone _).symm.trans hxy).symm

end LowDimensionalTopology.Tower
