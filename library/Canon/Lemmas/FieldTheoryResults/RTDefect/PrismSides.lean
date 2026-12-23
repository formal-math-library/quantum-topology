/-
Sides in the staircase product with an interval.
-/
import Canon.Lemmas.DefectTQFT.Bord.Staircase
import Canon.Lemmas.FieldTheoryResults.RTDefect.SideSign

/-!
# Sides in the staircase product with an interval

The orientation of a stratum times the interval has the interval last, so a simplex beside a wall
of the prism lies on the side opposite, as a sign, to that of its projection.

## Main results

* `FieldTheoryResults.RTDefect.sideSign_prism`.
-/

open Finset

noncomputable section

universe u

namespace FieldTheoryResults.RTDefect

open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Prebordism

variable {D : DefectData.{u} 3} {M : StratifiedComplex D.Label 1}

/-- Over the projected simplices the side in the prism is the negative of the side in the
complex. -/
theorem sideSign_prism {r : Finset ℕ} {d : ℕ} {y : D.Label 2} {z : D.Label 3}
    (hr : (prism M).label r = some ⟨2, y⟩) (hrc : r.card = 3) (hd : d ∉ r)
    (hT : (prism M).label (insert d r) = some ⟨3, z⟩) :
    (r.image (· / 3)).card = 2 ∧ d / 3 ∉ r.image (· / 3) ∧
      M.label (r.image (· / 3)) = some ⟨2, y⟩ ∧
      M.label (insert (d / 3) (r.image (· / 3))) = some ⟨3, z⟩ ∧
      sideSign (prism M) r d = -sideSign M (r.image (· / 3)) (d / 3) := by
  classical
  obtain ⟨⟨hlev, hmono⟩, hy⟩ := label_prism hr
  obtain ⟨⟨hlevT, hmonoT⟩, hz⟩ := label_prism hT
  rw [image_insert] at hz
  set r₀ := r.image (· / 3) with hr₀
  set d₀ := d / 3 with hd₀
  have hr₀c : r₀.card = 2 := by
    have h1 : r₀.card + 1 ≤ 2 + 1 := M.card_le hy
    have h2 := card_le_card_image_div_add_one r hlev hmono
    rw [← hr₀] at h2
    omega
  have hd₀r : d₀ ∉ r₀ := fun h => by
    rw [insert_eq_of_mem h, hy] at hz
    simp at hz
  obtain ⟨p, hp, q, hq, hpq, hlt⟩ : ∃ p ∈ r, ∃ q ∈ r, p / 3 = q / 3 ∧ p % 3 < q % 3 := by
    obtain ⟨a, ha, b, hb, hab, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := r) (t := r₀) (f := (· / 3)) (by omega) fun a ha => mem_image_of_mem _ ha
    rcases lt_trichotomy (a % 3) (b % 3) with h | h | h
    · exact ⟨a, ha, b, hb, e, h⟩
    · exact absurd (by omega : a = b) hab
    · exact ⟨b, hb, a, ha, e.symm, h⟩
  set e := p / 3 with he
  have hlevel : ∀ x ∈ insert d r, x % 3 = p % 3 ∨ x % 3 = q % 3 := fun x hx => by
    have h1 := hlevT x hx p (mem_insert_of_mem hp)
    have h2 := hlevT q (mem_insert_of_mem hq) x hx
    have h3 := hlev q hq p hp
    omega
  have hfib : ∀ x ∈ r, x = p ∨ ∀ x' ∈ r, x' ≠ p → x' / 3 = x / 3 → x' = x := by
    intro x hx
    by_cases hxp : x = p
    · exact Or.inl hxp
    refine Or.inr fun x' hx' hx'p he' => ?_
    have hinj : Set.InjOn (· / 3) (r.erase p : Set ℕ) := by
      refine injOn_of_card_image_eq ?_
      have himg : (r.erase p).image (· / 3) = r₀ := by
        refine subset_antisymm (image_subset_image (erase_subset _ _)) fun v hv => ?_
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
        by_cases hup : u = p
        · subst hup
          exact mem_image.2 ⟨q, mem_erase.2 ⟨fun h => by rw [h] at hlt; omega, hq⟩, hpq.symm⟩
        · exact mem_image_of_mem _ (mem_erase.2 ⟨hup, hu⟩)
      rw [himg, hr₀c, card_erase_of_mem hp, hrc]
    exact hinj (mem_coe.2 (mem_erase.2 ⟨hx'p, hx'⟩)) (mem_coe.2 (mem_erase.2 ⟨hxp, hx⟩)) he'
  have hcount : (r.filter fun x => d < x).card =
      (r₀.filter fun v => d₀ < v).card + if d₀ < e then 1 else 0 := by
    have h1 : r.filter (fun x => d < x) = r.filter fun x => d₀ < x / 3 := by
      refine filter_congr fun x hx => ?_
      have : d₀ ≠ x / 3 := fun h => hd₀r (h ▸ mem_image_of_mem _ hx)
      omega
    have h2 : ((r.erase p).filter fun x => d₀ < x / 3).card =
        (r₀.filter fun v => d₀ < v).card := by
      refine (card_bij (fun x _ => x / 3) (fun x hx => ?_) (fun x hx x' hx' h => ?_)
        fun v hv => ?_)
      · exact mem_filter.2 ⟨mem_image_of_mem _ (mem_erase.1 (mem_filter.1 hx).1).2,
          (mem_filter.1 hx).2⟩
      · obtain ⟨hxp, hxr⟩ := mem_erase.1 (mem_filter.1 hx).1
        obtain ⟨hx'p, hx'r⟩ := mem_erase.1 (mem_filter.1 hx').1
        exact ((hfib x' hx'r).resolve_left hx'p) x hxr hxp h
      · obtain ⟨hvr, hvd⟩ := mem_filter.1 hv
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hvr
        by_cases hup : u = p
        · subst hup
          exact ⟨q, mem_filter.2 ⟨mem_erase.2 ⟨fun h => by rw [h] at hlt; omega, hq⟩,
            by rwa [← hpq]⟩, hpq.symm⟩
        · exact ⟨u, mem_filter.2 ⟨mem_erase.2 ⟨hup, hu⟩, hvd⟩, rfl⟩
    rw [h1, ← h2, filter_erase]
    split_ifs with h
    · exact (card_erase_add_one (mem_filter.2 ⟨hp, h⟩)).symm
    · rw [add_zero, erase_eq_of_notMem (a := p) fun hm => h (mem_filter.1 hm).2]
  have hupper : ((insert d r).filter fun x => ∃ x' ∈ insert d r, x' % 3 < x % 3).card =
      (r.filter fun x => ∃ x' ∈ r, x' % 3 < x % 3).card + if e < d₀ then 1 else 0 := by
    have hiff : ∀ x, x % 3 = p % 3 ∨ x % 3 = q % 3 →
        ∀ t ⊆ insert d r, p ∈ t → ((∃ x' ∈ t, x' % 3 < x % 3) ↔ x % 3 = q % 3) := by
      intro x hx t ht hpt
      refine ⟨fun ⟨x', hx', h⟩ => ?_, fun h => ⟨p, hpt, by omega⟩⟩
      have := hlevel x' (ht hx')
      omega
    have hdq : d % 3 = q % 3 ↔ e < d₀ := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := hmonoT p (mem_insert_of_mem hp) d (mem_insert_self d r) (by omega)
        have : d₀ ≠ e := fun h' => hd₀r (h' ▸ mem_image_of_mem _ hp)
        omega
      · by_contra hne
        have hdl : d % 3 = p % 3 := (hlevel d (mem_insert_self d r)).resolve_right hne
        have := hmonoT d (mem_insert_self d r) q (mem_insert_of_mem hq) (by omega)
        omega
    have hfr : r.filter (fun x => ∃ x' ∈ insert d r, x' % 3 < x % 3) =
        r.filter fun x => ∃ x' ∈ r, x' % 3 < x % 3 := filter_congr fun x hx => by
      rw [hiff x (hlevel x (mem_insert_of_mem hx)) _ subset_rfl (mem_insert_of_mem hp),
        hiff x (hlevel x (mem_insert_of_mem hx)) r (subset_insert d r) hp]
    have hdd : (∃ x' ∈ insert d r, x' % 3 < d % 3) ↔ e < d₀ :=
      (hiff d (hlevel d (mem_insert_self d r)) _ subset_rfl (mem_insert_of_mem hp)).trans hdq
    rw [filter_insert, hfr]
    by_cases h : e < d₀
    · rw [if_pos (hdd.2 h), if_pos h, card_insert_of_notMem fun hm => hd (mem_filter.1 hm).1]
    · rw [if_neg fun h' => h (hdd.1 h'), if_neg h, add_zero]
  have hor : ∀ {t : Finset ℕ} {x : Σ i, D.Label i}, (prism M).label t = some x →
      t.card + 0 = x.1 + 1 → (prism M).orient t = M.orient (t.image (· / 3)) *
        (-1) ^ ((t.filter fun p => ∃ q ∈ t, q % 3 < p % 3).card + 1) :=
    fun hx hc => if_pos ⟨_, hx, hc⟩
  have hshuf : ∀ (t : Finset ℕ) (a : ℕ),
      shuffleSign t {a} = (-1) ^ (t.filter fun x => a < x).card := fun t a => by
    rw [shuffleSign, product_singleton, filter_map, card_map]
    rfl
  refine ⟨hr₀c, hd₀r, hy, hz, ?_⟩
  rw [sideSign_eq, sideSign_eq, hor hr (by simp [hrc]),
    hor hT (by simp [card_insert_of_notMem hd, hrc]), image_insert, ← hr₀, ← hd₀, hshuf, hshuf,
    hcount, hupper]
  have hne : e ≠ d₀ := fun h => hd₀r (h ▸ mem_image_of_mem _ hp)
  generalize M.orient r₀ = a, M.orient (insert d₀ r₀) = b,
    (r.filter fun x => ∃ x' ∈ r, x' % 3 < x % 3).card = k, (r₀.filter fun v => d₀ < v).card = l
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos h, if_neg h.asymm]
    rcases neg_one_pow_eq_or ℤˣ k with hk | hk <;> simp [pow_succ, hk]
  · rw [if_neg h.asymm, if_pos h]
    rcases neg_one_pow_eq_or ℤˣ k with hk | hk <;> simp [pow_succ, hk]

end FieldTheoryResults.RTDefect
