import Canon.Bridge.Proofs.Clasper.SlabCommutator.BraidTangle
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.CableAlgebra

/-!
# Cables of pure braids stay in the lower central series

Doubling one strand is a homomorphism of pure braid groups.  So when every strand of a pure
braid is replaced by parallels, one doubling after another, each term of the lower central series
goes into the same term.

## Main definitions

* `Canon.BraidGroup.doubleStrand`: doubling one strand of pure braids.

## Main results

* `Canon.BraidGroup.exists_isCabling_mem_lowerCentralSeries`
-/

noncomputable section

namespace Canon.BraidGroup

open SlicedTangle (cableWord)

variable {N n : ℕ}

/-- The doubled word of a pure word is pure. -/
theorem toPerm_ofWord_cableWord_two (h : N + 2 + 1 = N + 1 + 2) (p : Fin (N + 1))
    {w : BraidWord (N + 1)} (hw : toPerm (ofWord w) = 1) :
    toPerm (ofWord (cableWord h p w)) = 1 := by
  obtain ⟨h1, h2⟩ := SlicedTangle.toPerm_cableWord_two h p w
  rw [hw] at h1 h2
  simp only [Equiv.Perm.one_apply] at h1 h2
  refine Equiv.ext fun q => ?_
  rcases Fin.eq_self_or_eq_succAbove p.succ q with rfl | ⟨r, rfl⟩
  · simpa using h1
  · simpa using h2 r

/-- Doubling the strand at the position `p`, as a homomorphism of pure braid groups. -/
def doubleStrand (p : Fin (N + 1)) : pureBraidGroup (N + 1) →* pureBraidGroup (N + 2) :=
  MonoidHom.mk' (fun g => ⟨ofWord (cableWord (by omega) p (SlabTangle.exists_word g).choose),
      toPerm_ofWord_cableWord_two _ p (SlabTangle.exists_word g).choose_spec.2⟩)
    fun g g' => Subtype.ext (by
      obtain ⟨hg, hgp⟩ := (SlabTangle.exists_word g).choose_spec
      obtain ⟨hg', hgp'⟩ := (SlabTangle.exists_word g').choose_spec
      obtain ⟨hgg, -⟩ := (SlabTangle.exists_word (g * g')).choose_spec
      show ofWord (cableWord _ p _) = ofWord (cableWord _ p _) * ofWord (cableWord _ p _)
      rw [SlicedTangle.ofWord_cableWord_congr _ one_le_two p
          (v := (SlabTangle.exists_word (g * g')).choose)
        (w := (SlabTangle.exists_word g).choose ++ (SlabTangle.exists_word g').choose)
        (by rw [hgg, ofWord_append, hg, hg', Subgroup.coe_mul]),
        SlicedTangle.cableWord_append, hgp', Equiv.Perm.one_apply, ofWord_append])

theorem coe_doubleStrand (p : Fin (N + 1)) (h : N + 2 + 1 = N + 1 + 2) {w : BraidWord (N + 1)}
    (hw : toPerm (ofWord w) = 1) :
    (doubleStrand p ⟨ofWord w, hw⟩ : BraidGroup (N + 2)) = ofWord (cableWord h p w) :=
  SlicedTangle.ofWord_cableWord_congr h one_le_two p
    (SlabTangle.exists_word (⟨ofWord w, hw⟩ : pureBraidGroup (N + 1))).choose_spec.1

/-- **Cables of every strand.**  For every layout of parallels a pure braid in a term of the lower
central series has a cabling in the same term. -/
theorem exists_isCabling_mem_lowerCentralSeries {w : BraidWord n} (hw : toPerm (ofWord w) = 1)
    {a : ℕ} (ha : (⟨ofWord w, hw⟩ : pureBraidGroup n) ∈
      (⊤ : Subgroup (pureBraidGroup n)).lowerCentralSeries a) :
    ∀ {M : ℕ} {π : Fin M → Fin n}, Monotone π → Function.Surjective π →
      ∃ (g : BraidWord M) (hg : toPerm (ofWord g) = 1), IsCabling Finset.univ w π g ∧
        (⟨ofWord g, hg⟩ : pureBraidGroup M) ∈
          (⊤ : Subgroup (pureBraidGroup M)).lowerCentralSeries a := by
  intro M
  induction M with
  | zero =>
    intro π _ hs
    obtain rfl : n = 0 := by simpa using Fintype.card_le_of_surjective π hs
    obtain rfl : π = id := funext fun m => m.elim0
    exact ⟨w, hw, .refl, ha⟩
  | succ M ih =>
    intro π hm hs
    by_cases hinj : Function.Injective π
    · obtain rfl : n = M + 1 := by
        simpa using (Fintype.card_of_bijective ⟨hinj, hs⟩).symm
      have hid : π = id := (hm.strictMono_of_injective hinj).range_inj strictMono_id |>.1
        (by rw [Set.range_id, hs.range_eq])
      subst hid
      exact ⟨w, hw, .refl, ha⟩
    · classical
      obtain ⟨j, hj⟩ : ∃ j : Fin M, π j.castSucc = π j.succ := by
        by_contra hne
        push Not at hne
        exact hinj (Fin.strictMono_iff_lt_succ.2 fun j =>
          (hm (Fin.castSucc_le_succ j)).lt_of_ne (hne j)).injective
      obtain ⟨K, rfl⟩ : ∃ K, M = K + 1 := ⟨M - 1, by have := j.isLt; omega⟩
      set S := Finset.univ.filter fun j : Fin (K + 1) => π j.castSucc = π j.succ
      have hS : S.Nonempty := ⟨j, by simp [S, hj]⟩
      obtain ⟨p, hp, hmin⟩ : ∃ p : Fin (K + 1), π p.castSucc = π p.succ ∧
          ∀ i : Fin (K + 1), i < p → π i.castSucc ≠ π i.succ := by
        refine ⟨S.min' hS, (Finset.mem_filter.1 (S.min'_mem hS)).2, fun i hi e => ?_⟩
        exact absurd (S.min'_le i (by simp [S, e])) (not_le.2 hi)
      have hrepl : p.succ.succAbove p = p.castSucc := Fin.succAbove_succ_self p
      obtain ⟨g, hg, hcab, hmem⟩ := ih (π := π ∘ p.succ.succAbove)
        (hm.comp (Fin.strictMono_succAbove _).monotone) (fun q => by
          obtain ⟨m, rfl⟩ := hs q
          rcases Fin.eq_self_or_eq_succAbove p.succ m with rfl | ⟨r, rfl⟩
          · exact ⟨p, by rw [Function.comp_apply, hrepl, hp]⟩
          · exact ⟨r, rfl⟩)
      refine ⟨cableWord (by omega) p g, toPerm_ofWord_cableWord_two _ p hg,
        .double p _ hcab (Finset.mem_univ _) (fun i hi => ?_) (fun _ => rfl)
          (by rw [Function.comp_apply, hrepl, hp]), ?_⟩
      · refine lt_of_le_of_ne (hm.comp (Fin.strictMono_succAbove _).monotone hi.le) fun e => ?_
        simp only [Function.comp_apply, hrepl] at e
        have h1 : p.succ.succAbove i = i.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ ((Fin.castSucc_lt_castSucc_iff.2 hi).trans
            Fin.castSucc_lt_succ)
        rw [h1] at e
        refine hmin i hi (le_antisymm (hm (Fin.castSucc_le_succ i)) ?_)
        rw [e]
        exact hm (Fin.succ_le_castSucc_iff.2 hi)
      · have h1 := Subgroup.mem_map_of_mem (doubleStrand p) hmem
        rw [Subgroup.map_lowerCentralSeries] at h1
        convert Subgroup.lowerCentralSeries_mono a le_top h1 using 1
        exact Subtype.ext (coe_doubleStrand p _ hg).symm

end Canon.BraidGroup

end
