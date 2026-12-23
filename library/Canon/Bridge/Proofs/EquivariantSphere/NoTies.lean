/-
No common places at a minimum in a complex without first cohomology mod 2.
-/
import Canon.Bridge.Proofs.EquivariantSphere.Colouring

/-!
# No ties in a colourable complex

If all points of a connected pattern come in pairs at common places, then the numbers of pairs on
the edges are even on each rim, hence the differences of a potential on the vertices. The potential,
the pairs below a point and the side within its pair then give a label that is constant along arcs
and differs within each pair, which contradicts connectedness. So no parity hypothesis on the
pattern is needed, as for spheres in a simply connected manifold.

## Main results

* `EquivariantSphere.IsFull.isPlacing_of_minimal`: no common places at a minimum.
-/

open Finset

noncomputable section

namespace EquivariantSphere

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V]

variable {K : TetraComplex V} {P : K.Pattern} {u : Finset V × ℤ → ℝ} {T : Set (Finset V)}

/-- **No common places at a minimum** of a connected pattern without returns that is full in a
colourable complex. -/
theorem IsFull.isPlacing_of_minimal (hfull : IsFull T P) (hex : IsColourable T)
    (hR : HasNoReturn P) (hc : P.IsConnected) (hu : IsWeakPlacing P u)
    (hmin : ∀ v, IsWeakPlacing P v → energy P u ≤ energy P v) : IsPlacing P u := by
  classical
  by_contra hties
  obtain ⟨σ, hσ⟩ := hu.exists_pairing_of_minimal hR hc hmin hties
  have hmem : ∀ {y}, y ∈ P.pts → σ y ∈ P.pts := fun hy => (hσ _ hy).1
  have hedge : ∀ {y}, y ∈ P.pts → (σ y).1 = y.1 := fun hy => (hσ _ hy).2.1
  have hne : ∀ {y}, y ∈ P.pts → (σ y).2 ≠ y.2 := fun hy => (hσ _ hy).2.2.1
  have huniq := fun {y} (hy : y ∈ P.pts) => (hσ y hy).2.2.2.2
  have hinv : ∀ {y}, y ∈ P.pts → σ (σ y) = y := fun {y} hy =>
    (huniq (hmem hy) y hy (hedge hy).symm (hne hy).symm (hσ y hy).2.2.2.1.symm).symm
  -- no point lies between the two of a pair
  have hadj : ∀ {y z}, y ∈ P.pts → z ∈ P.pts → z.1 = y.1 → z ≠ y → z ≠ σ y →
      (z.2 < y.2 ↔ z.2 < (σ y).2) := by
    intro y z hy hz he h₁ h₂
    have hzy : z.2 ≠ y.2 := fun h => h₁ (Prod.ext he h)
    have hzσ : z.2 ≠ (σ y).2 := fun h => h₂ (Prod.ext (he.trans (hedge hy).symm) h)
    have hno : ∀ {p r}, p ∈ P.pts → r ∈ P.pts → p.1 = z.1 → r.1 = z.1 → u p = u r → u p = u y →
        p.2 < z.2 → z.2 < r.2 → False := fun hp hr ep er e ey l₁ l₂ =>
      h₂ (huniq hy z hz he hzy ((le_antisymm (hu.mono _ hz _ hr er.symm l₂ |>.trans_eq e.symm)
        (hu.mono _ hp _ hz ep l₁)).trans ey))
    have hue := (hσ y hy).2.2.2.1
    refine ⟨fun h => lt_of_not_ge fun h' => ?_, fun h => lt_of_not_ge fun h' => ?_⟩
    · exact hno (hmem hy) hy ((hedge hy).trans he.symm) he.symm hue hue
        (lt_of_le_of_ne h' hzσ.symm) h
    · exact hno hy (hmem hy) he.symm ((hedge hy).trans he.symm) hue.symm rfl
        (lt_of_le_of_ne h' hzy.symm) h
  have hpair : ∀ {F y}, P.IsIncidence F y → P.IsIncidence F (σ y) := fun hy =>
    ⟨hy.1, hmem hy.2.1, (hedge hy.2.1).symm ▸ hy.2.2⟩
  have hcomm : ∀ {F y}, P.IsIncidence F y → P.partner F (σ y) = σ (P.partner F y) := by
    intro F y hy
    have e := partner_fst_eq_of_shared hR hu hmin (hpair hy) hy (hedge hy.2.1)
      (hσ y hy.2.1).2.2.2.1
    exact huniq hy.partner.2.1 _ (hpair hy).partner.2.1 e.1 (fun h => hne hy.2.1
      (congrArg Prod.snd ((hpair hy).partner_inj hy (Prod.ext e.1 h)))) e.2
  -- the upper points of the pairs
  set U : Finset (Finset V × ℤ) := {y ∈ P.pts | (σ y).2 < y.2}
  have hUp : ∀ {y}, y ∈ P.pts → (y ∈ U ↔ (σ y).2 < y.2) := fun hy => by simp [U, hy]
  have hUσ : ∀ {y}, y ∈ P.pts → (σ y ∈ U ↔ y ∉ U) := fun {y} hy => by
    rw [hUp (hmem hy), hUp hy, hinv hy]
    exact ⟨lt_asymm, fun h => lt_of_le_of_ne (not_lt.1 h) (hne hy).symm⟩
  let g : Finset V × ℤ → ZMod 2 := fun y => if y ∈ U then 1 else 0
  let pick : Finset V × ℤ → Finset V × ℤ := fun y => if y ∈ U then y else σ y
  have hpick : ∀ {F y}, P.IsIncidence F y → pick y ∈ U ∧ P.IsIncidence F (pick y) ∧
      pick (σ y) = pick y ∧ (pick y).1 = y.1 := by
    intro F y hy
    by_cases h : y ∈ U
    · simp [pick, h, hy, mt (hUσ hy.2.1).1 (not_not.2 h), hinv hy.2.1]
    · simp [pick, h, hpair hy, (hUσ hy.2.1).2 h, hedge hy.2.1]
  have hpickeq : ∀ {F y}, P.IsIncidence F y →
      pick (P.partner F (pick y)) = pick (P.partner F y) := by
    intro F y hy
    by_cases h : y ∈ U
    · simp only [pick, if_pos h]
    · have e : pick y = σ y := if_neg h
      rw [e, hcomm hy]
      exact (hpick hy.partner).2.2.1
  let τ : Finset V → Finset V × ℤ → Finset V × ℤ := fun F y => pick (P.partner F y)
  have hτ : ∀ {F y}, P.IsIncidence F y → y ∈ U → τ F (τ F y) = y ∧ τ F y ≠ y := by
    intro F y hy hyU
    refine ⟨?_, fun h => ?_⟩
    · simp only [τ, hpickeq hy.partner, hy.partner_partner]
      exact if_pos hyU
    · have e := congrArg Prod.fst h
      rw [(hpick hy.partner).2.2.2] at e
      exact hR.partner_fst_ne hy e
  -- the numbers of pairs are exact
  obtain ⟨f, hf⟩ := hex.exists_potential (fun e => (({z ∈ U | z.1 = e}.card : ℕ) : ZMod 2)) (by
    rintro F ⟨s, hs, hFs⟩ hF3
    have hmaps : ∀ z ∈ ({z ∈ U | z.1 ⊆ F} : Finset _), z.1 ∈ F.powersetCard 2 := fun z hz => by
      obtain ⟨hzU, hzF⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_powersetCard.2 ⟨hzF, P.card_fst (Finset.mem_filter.1 hzU).1⟩
    have hfib : ∀ e ∈ F.powersetCard 2, ({z ∈ U | z.1 = e} : Finset _) =
        {z ∈ {z ∈ U | z.1 ⊆ F} | z.1 = e} := fun e he => by
      ext z
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨⟨h.1, h.2.symm ▸ (Finset.mem_powersetCard.1 he).1⟩, h.2⟩,
        fun h => ⟨h.1.1, h.2⟩⟩
    rw [← Nat.cast_sum, Finset.sum_congr rfl fun e he => congrArg Finset.card (hfib e he),
      ← Finset.card_eq_sum_card_fiberwise hmaps, Finset.cast_card]
    have hinc : ∀ z ∈ ({z ∈ U | z.1 ⊆ F} : Finset _), P.IsIncidence F z := fun z hz => by
      obtain ⟨hzU, hzF⟩ := Finset.mem_filter.1 hz
      have hzp := (Finset.mem_filter.1 hzU).1
      exact ⟨K.mem_triangles.2 ⟨s, hfull.complete z hzp s hs (hzF.trans hFs), hFs, hF3⟩, hzp, hzF⟩
    refine Finset.sum_involution (fun z _ => τ F z) (fun _ _ => CharTwo.add_self_eq_zero _)
      (fun z hz _ => (hτ (hinc z hz) (Finset.mem_filter.1 hz).1).2) (fun z hz => ?_)
      fun z hz => (hτ (hinc z hz) (Finset.mem_filter.1 hz).1).1
    obtain ⟨hU', hi, -, -⟩ := hpick (hinc z hz).partner
    exact Finset.mem_filter.2 ⟨hU', hi.2.2⟩)
  let L : Finset V × ℤ → ZMod 2 := fun y =>
    (({z ∈ U | z.1 = y.1 ∧ z.2 < y.2}.card : ℕ) : ZMod 2)
  let φ : Finset V × ℤ → ZMod 2 := fun y => lowValue f y.1 + L y + g y
  -- the label differs within a pair
  have hswap : ∀ {y}, y ∈ P.pts → φ (σ y) = φ y + 1 := by
    intro y hy
    have hL : L (σ y) = L y := by
      refine congrArg (fun n : ℕ => (n : ZMod 2)) (congrArg Finset.card
        (Finset.filter_congr fun z hz => ?_))
      rw [hedge hy]
      refine and_congr_right fun he => ?_
      by_cases h₁ : z = y
      · subst h₁
        exact iff_of_false ((hUp hy).1 hz).not_gt (lt_irrefl _)
      by_cases h₂ : z = σ y
      · subst h₂
        have := (hUp (hmem hy)).1 hz
        rw [hinv hy] at this
        exact iff_of_false (lt_irrefl _) this.not_gt
      exact (hadj hy (Finset.mem_filter.1 hz).1 he h₁ h₂).symm
    have hg : g (σ y) = g y + 1 := by
      by_cases h : y ∈ U
      · simp [g, h, mt (hUσ hy).1 (not_not.2 h), CharTwo.add_self_eq_zero]
      · simp [g, h, (hUσ hy).2 h]
    simp only [φ, hL, hg, hedge hy, add_assoc]
  -- and is kept along the arcs
  have harc : ∀ F y, P.IsIncidence F y → φ (P.partner F y) = φ y := by
    intro F x hx
    set y := P.partner F x with hy_def
    have hy : P.IsIncidence F y := hx.partner
    have hF := card_of_mem_triangles hx.1
    have hne' : y.1 ≠ x.1 := hR.partner_fst_ne hx
    have hsides : g x + g y = descent F x.1 + descent F y.1 + 1 := by
      have hp : (P.partner F (σ x)).1 = y.1 := by rw [hcomm hx]; exact hedge hy.2.1
      have solve : ∀ d : ZMod 2, d = 0 ∨ d = 1 := by decide
      by_cases h : x ∈ U
      · have hiff := hR.partner_lt_iff (hpair hx) hx (hedge hx.2.1) hp
          ((hUp hx.2.1).1 h)
        rw [hcomm hx, hedge hx.2.1, hedge hy.2.1, ← hUp hy.2.1] at hiff
        rcases solve (descent F x.1 + descent F y.1) with e | e <;>
          simp [g, h, hiff, e, CharTwo.add_self_eq_zero]
      · have hlt : x.2 < (σ x).2 :=
          lt_of_le_of_ne (not_lt.1 (mt (hUp hx.2.1).2 h)) (hne hx.2.1).symm
        have hiff := hR.partner_lt_iff hx (hpair hx) (hedge hx.2.1).symm hp.symm
          hlt
        rw [hcomm hx] at hiff
        have hlow : y ∉ U ↔ descent F x.1 + descent F y.1 = 1 := by
          rw [← hiff, ← hUσ hy.2.1, hUp (hmem hy.2.1), hinv hy.2.1]
        rcases solve (descent F x.1 + descent F y.1) with e | e
        · simp [g, h, not_not.1 (mt hlow.1 (e ▸ zero_ne_one)), e]
        · simp [g, h, hlow.2 e, e, CharTwo.add_self_eq_zero]
    -- the rim sums of the two ends differ by the two pairs alone
    have hrim : ∀ {z}, P.IsIncidence F z → ∑ w ∈ U with w.1 ⊆ F, before F w z =
        lowValue f F + lowValue f z.1 + L z + descent F z.1 * g z := by
      intro z hz
      obtain ⟨s, hs, hFs, -⟩ := K.mem_triangles.1 hz.1
      exact sum_before_rim hF (fun w hw => P.card_fst (Finset.mem_filter.1 hw).1)
        (fun e he he2 => hf e ⟨s, hfull.subset s hs, he.trans hFs⟩ he2) hz.2.2
        (P.card_fst hz.2.1)
    set h : Finset V × ℤ → ZMod 2 := fun w => before F w x + before F w y with h_def
    have hSinc : ∀ {w}, w ∈ U → w.1 ⊆ F → P.IsIncidence F w := fun hw hwF =>
      ⟨hx.1, (Finset.mem_filter.1 hw).1, hwF⟩
    have hpp : pick x ≠ pick y := fun e => hne' (by
      rw [← (hpick hy).2.2.2, ← e, (hpick hx).2.2.2])
    have hrest : ∑ w ∈ {w ∈ U | w.1 ⊆ F} \ {pick x, pick y}, h w = 0 := by
      have hout : ∀ {w}, w ∈ U → w ≠ pick x → w ≠ pick y →
          (w ≠ x ∧ w ≠ σ x) ∧ (w ≠ y ∧ w ≠ σ y) := by
        intro w hw n₁ n₂
        have e : pick w = w := if_pos hw
        exact ⟨⟨fun e' => n₁ (e' ▸ e.symm), fun e' => n₁ (by
            rw [← (hpick hx).2.2.1, ← e', e])⟩,
          fun e' => n₂ (e' ▸ e.symm), fun e' => n₂ (by rw [← (hpick hy).2.2.1, ← e', e])⟩
      have hτx : τ F (pick x) = pick y := hpickeq hx
      have hτy : τ F (pick y) = pick x := (hpickeq hy).trans (by rw [hy_def, hx.partner_partner])
      refine Finset.sum_involution (fun w _ => τ F w) ?_ ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          not_or] at hw
        obtain ⟨⟨hwU, hwF⟩, n₁, n₂⟩ := hw
        have hi := hSinc hwU hwF
        obtain ⟨⟨wx, wσx⟩, wy, wσy⟩ := hout hwU n₁ n₂
        have pne : ∀ {p}, P.IsIncidence F p → w ≠ P.partner F p → P.partner F w ≠ p :=
          fun hp n e => n (by rw [← e, hi.partner_partner])
        have px : P.partner F w ≠ x := pne hx wy
        have py : P.partner F w ≠ y := pne hy (by rwa [hy_def, hx.partner_partner])
        have pσx : P.partner F w ≠ σ x := pne (hpair hx) (by rw [hcomm hx]; exact wσy)
        have pσy : P.partner F w ≠ σ y :=
          pne (hpair hy) (by rw [hcomm hy, hy_def, hx.partner_partner]; exact wσx)
        have hnc := P.noncrossing F hx.1 x hx.2.1 hx.2.2 w hi.2.1 hi.2.2 wx wy
        have flip : ∀ {p r}, P.IsIncidence F p → P.IsIncidence F r → p ≠ r →
            before F p r = 1 + before F r p := fun {p r} hp hr n =>
          (by decide : ∀ a b : ZMod 2, a + b = 1 → a = 1 + b) _ _
            (before_add_before hF hp.2.2 (P.card_fst hp.2.1) hr.2.2 (P.card_fst hr.2.1) n)
        rw [flip hx hi wx.symm, flip hy hi wy.symm, flip hx hi.partner px.symm,
          flip hy hi.partner py.symm] at hnc
        -- the other member of the pair is on the same sides
        have hsame : h (τ F w) = h (P.partner F w) := by
          by_cases hU' : P.partner F w ∈ U
          · simp only [τ, pick, if_pos hU']
          · have key : ∀ {p}, P.IsIncidence F p → P.partner F w ≠ p → P.partner F w ≠ σ p →
                before F (σ (P.partner F w)) p = before F (P.partner F w) p := by
              intro p hp n n'
              have hp' := hi.partner
              have n'' : p ≠ σ (P.partner F w) := fun e => n' (by rw [e, hinv hp'.2.1])
              have := before_eq_of_adjacent (i := (P.partner F w).2)
                (j := (σ (P.partner F w)).2) hF hp'.2.2 (P.card_fst hp'.2.1) hp.2.2
                (P.card_fst hp.2.1) n.symm (fun e => n'' (e.trans (Prod.ext (hedge hp'.2.1).symm
                  rfl))) fun e => hadj hp'.2.1 hp.2.1 e n.symm n''
              rw [show ((P.partner F w).1, (σ (P.partner F w)).2) = σ (P.partner F w) from
                Prod.ext (hedge hp'.2.1).symm rfl] at this
              exact this.symm
            simp only [τ, pick, if_neg hU', h_def, key hx px pσx, key hy py pσy]
        change h w + h (τ F w) = 0
        rw [hsame]
        change before F w x + before F w y +
          (before F (P.partner F w) x + before F (P.partner F w) y) = 0
        revert hnc
        generalize before F w x = a, before F w y = b, before F (P.partner F w) x = c,
          before F (P.partner F w) y = d
        revert a b c d
        decide
      · intro w hw _
        simp only [Finset.mem_sdiff, Finset.mem_filter] at hw
        exact (hτ (hSinc hw.1.1 hw.1.2) hw.1.1).2
      · intro w hw
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          not_or] at hw ⊢
        have hi := hSinc hw.1.1 hw.1.2
        obtain ⟨hU', hi', -, -⟩ := hpick hi.partner
        exact ⟨⟨hU', hi'.2.2⟩,
          fun e => hw.2.2 (by rw [← (hτ hi hw.1.1).1, e, hτx]),
          fun e => hw.2.1 (by rw [← (hτ hi hw.1.1).1, e, hτy])⟩
      · intro w hw
        simp only [Finset.mem_sdiff, Finset.mem_filter] at hw
        exact (hτ (hSinc hw.1.1 hw.1.2) hw.1.1).1
    have hsum : ∑ w ∈ U with w.1 ⊆ F, h w = h (pick x) + h (pick y) := by
      rw [← Finset.sum_sdiff (s₁ := {pick x, pick y}) (by
        simp [Finset.insert_subset_iff, (hpick hx).1, (hpick hy).1, (hpick hx).2.1.2.2,
          (hpick hy).2.1.2.2]), hrest, zero_add, Finset.sum_pair hpp]
    have hown : ∀ {z}, P.IsIncidence F z →
        before F (pick z) z = descent F z.1 * (1 + g z) := by
      intro z hz
      by_cases hU' : z ∈ U
      · simp [pick, g, hU', before, CharTwo.add_self_eq_zero]
      · have hlt : z.2 < (σ z).2 :=
          lt_of_le_of_ne (not_lt.1 (mt (hUp hz.2.1).2 hU')) (hne hz.2.1).symm
        have := before_same_edge hF hz.2.2 (P.card_fst hz.2.1) hlt.ne'
        rw [if_neg hlt.not_gt, zero_add,
          show (z.1, (σ z).2) = σ z from Prod.ext (hedge hz.2.1).symm rfl] at this
        simpa [pick, g, hU'] using this
    have hother : before F (pick x) y + before F (pick y) x = 1 := by
      rw [before_congr (x₁ := x) (z₁ := y) hF (hpick hx).2.1.2.2 (P.card_fst (hpick hx).2.1.2.1)
          hy.2.2 (P.card_fst hy.2.1) ((hpick hx).2.2.2.symm ▸ hne'.symm) (hpick hx).2.2.2 rfl,
        before_congr (x₁ := y) (z₁ := x) hF (hpick hy).2.1.2.2 (P.card_fst (hpick hy).2.1.2.1)
          hx.2.2 (P.card_fst hx.2.1) ((hpick hy).2.2.2.symm ▸ hne') (hpick hy).2.2.2 rfl]
      exact before_add_before hF hx.2.2 (P.card_fst hx.2.1) hy.2.2 (P.card_fst hy.2.1)
        hx.partner_ne.symm
    simp only [h_def, Finset.sum_add_distrib, hrim hx, hrim hy, hown hx, hown hy] at hsum
    simp only [φ]
    revert hsum hother hsides
    clear_value h
    generalize lowValue f F = A, lowValue f x.1 = B, lowValue f y.1 = B', L x = M, L y = M',
      g x = G, g y = G', descent F x.1 = D, descent F y.1 = D', before F (pick x) y = N,
      before F (pick y) x = N'
    grind
  obtain ⟨x₀, hx₀⟩ := hc.1
  have := hc.2 φ harc x₀ hx₀ _ (hmem hx₀)
  rw [hswap hx₀] at this
  exact one_ne_zero (left_eq_add.1 this)

end EquivariantSphere

end
