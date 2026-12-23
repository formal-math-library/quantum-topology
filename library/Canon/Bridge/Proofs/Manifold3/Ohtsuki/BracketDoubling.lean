import Canon.Bridge.Proofs.Manifold3.Ohtsuki.ForgetMoves

/-!
# Doubling a bracket of bands

A bracket of `r + 1` bands on `r + 2` positions uses each position at the ends once. So modulo the
term `r + 1` of the lower central series, doubling the strand at such a position gives the product
of the two brackets that use one of the copies.

## Main results

* `Canon.BraidGroup.pureDoubleLast_bracket_mem`.
-/

noncomputable section

open scoped commutatorElement

namespace Canon.BraidGroup

open OhtsukiBrunnian

variable {m n r : ℕ}

/-- The bands of the pure braid group with their positions. -/
def BandIndex (n : ℕ) : Type :=
  {p : Fin n × Fin n × pureBraidGroup n // IsBand p.1 p.2.1 p.2.2}

/-- The band of an index. -/
def bandValue (p : BandIndex n) : pureBraidGroup n :=
  p.1.2.2

/-- The positions of an index. -/
def bandSupport (p : BandIndex n) : Finset (Fin n) :=
  {p.1.1, p.1.2.1}

/-- An iterated commutator of bands with the positions that it uses. -/
def IsBandBracket (r : ℕ) (F : Finset (Fin n)) (x : pureBraidGroup n) : Prop :=
  IsBracket bandValue bandSupport r F x

/-- The bands generate the pure braid group. -/
theorem closure_range_bandValue :
    Subgroup.closure (Set.range (bandValue (n := n))) = ⊤ := by
  rw [eq_top_iff, ← closure_bands n]
  refine Subgroup.closure_mono ?_
  rintro g ⟨a, b, h⟩
  exact ⟨⟨(a, b, g), h⟩, rfl⟩

/-- The commutator of bands on disjoint positions lies in the second term of the lower central
series. -/
theorem commutator_bandValue_mem (p q : BandIndex n)
    (h : Disjoint (bandSupport p) (bandSupport q)) :
    ⁅bandValue p, bandValue q⁆ ∈
      Subgroup.lowerCentralSeries (⊤ : Subgroup (pureBraidGroup n)) 2 :=
  commutator_band_mem p.2 q.2 h

/-- A band has two positions. -/
theorem card_bandSupport (p : BandIndex n) : (bandSupport p).card = 2 :=
  Finset.card_pair p.2.ne

/-- A homomorphism that carries bands to bands carries brackets to brackets. -/
theorem IsBandBracket.map (f : pureBraidGroup n →* pureBraidGroup m) (π : Fin n ↪ Fin m)
    (hf : ∀ a b g, IsBand a b g → IsBand (π a) (π b) (f g))
    {F : Finset (Fin n)} {x : pureBraidGroup n} (h : IsBandBracket r F x) :
    IsBandBracket r (F.map π) (f x) := by
  have hs : ∀ p : BandIndex n, ∃ q : BandIndex m,
      bandValue q = f (bandValue p) ∧ bandSupport q = (bandSupport p).map π := fun p =>
    ⟨⟨(π p.1.1, π p.1.2.1, f p.1.2.2), hf _ _ _ p.2⟩, rfl, by
      simp [bandSupport, Finset.map_insert]⟩
  induction h with
  | of p =>
    obtain ⟨q, h₁, h₂⟩ := hs p
    exact h₁ ▸ h₂ ▸ IsBracket.of q
  | @comm p r F y _ hp ih =>
    obtain ⟨q, h₁, h₂⟩ := hs p
    rw [map_commutatorElement, Finset.map_union, ← h₁, ← h₂]
    refine IsBracket.comm q ih ?_
    rw [h₂, Finset.disjoint_map]
    exact hp

/-- Conjugating a band gives a band at the permuted positions. -/
theorem isBand_conjPure (g : BraidGroup n) {a b : Fin n} {x : pureBraidGroup n}
    (h : IsBand a b x) : IsBand (toPerm g a) (toPerm g b) (conjPureHom g x) :=
  h.conj_of_eq g _ (coe_conjPure g x)

/-- The last generator exchanges the last two positions. -/
theorem toPerm_natGen_swap (n : ℕ) :
    toPerm (natGen (n + 2) n) = Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) :=
  toPerm_natGen (n + 1) n.lt_succ_self

/-- The new positions of the strands when one is added before the last. -/
def outerPosition (n : ℕ) : Fin (n + 1) ↪ Fin (n + 2) :=
  Fin.castSuccEmb.trans (toPerm (natGen (n + 2) n)).toEmbedding

/-- The last position is moved to the new last one. -/
theorem outerPosition_last : outerPosition n (Fin.last n) = Fin.last (n + 1) := by
  simp [outerPosition, toPerm_natGen_swap]

/-- The earlier positions keep their numbers. -/
theorem outerPosition_castSucc (i : Fin n) :
    outerPosition n i.castSucc = i.castSucc.castSucc := by
  simp only [outerPosition, Function.Embedding.trans_apply, Fin.castSuccEmb_apply,
    Equiv.toEmbedding_apply, toPerm_natGen_swap]
  exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (Fin.castSucc_ne_last _)

/-- A position other than the last keeps its number. -/
theorem outerPosition_of_ne {i : Fin (n + 1)} (h : i ≠ Fin.last n) :
    outerPosition n i = i.castSucc := by
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 h
  exact outerPosition_castSucc i

/-- Adding a strand before the last carries bands to bands at the new positions. -/
theorem isBand_outerInclusion {a b : Fin (n + 1)} {g : pureBraidGroup (n + 1)}
    (h : IsBand a b g) :
    IsBand (outerPosition n a) (outerPosition n b) (outerInclusion n g) :=
  isBand_conjPure _ h.pureInclusion

/-- Two elements have one class modulo a normal subgroup when their quotient lies in it. -/
theorem mk'_eq_iff {G : Type*} [Group G] (K : Subgroup G) [K.Normal] {a b : G} :
    QuotientGroup.mk' K a = QuotientGroup.mk' K b ↔ a * b⁻¹ ∈ K := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

variable {G : Type*} [Group G]

/-- The projection modulo the term `k` of the lower central series. -/
abbrev modTerm (G : Type*) [Group G] (k : ℕ) :
    G →* G ⧸ Subgroup.lowerCentralSeries (⊤ : Subgroup G) k :=
  QuotientGroup.mk' _

/-- A commutator depends on its entries only modulo the term after theirs. -/
theorem mk'_commutator_congr {a a' b b' : G} (hb : b ∈ Subgroup.lowerCentralSeries ⊤ r)
    (haa : modTerm G 1 a' = modTerm G 1 a) (hbb : modTerm G (r + 1) b' = modTerm G (r + 1) b) :
    modTerm G (r + 2) ⁅a', b'⁆ = modTerm G (r + 2) ⁅a, b⁆ := by
  rw [mk'_eq_iff] at haa hbb ⊢
  have := commutatorElement_congr_lowerCentralSeries (Subgroup.mem_top a) hb (i := 0) haa hbb
  rwa [zero_add] at this

/-- A term of the lower central series is central modulo the next. -/
theorem mk'_mul_comm {x : G} (hx : x ∈ Subgroup.lowerCentralSeries ⊤ (r + 1)) (y : G) :
    Commute (modTerm G (r + 2) x) (modTerm G (r + 2) y) := by
  rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff]
  exact commutator_mem_lowerCentralSeries hx (Subgroup.mem_top y) (j := 0) le_rfl

/-- The commutator is additive in the first entry modulo the next term. -/
theorem mk'_commutator_mul_left {a a' b : G} (hb : b ∈ Subgroup.lowerCentralSeries ⊤ r) :
    modTerm G (r + 2) ⁅a * a', b⁆ = modTerm G (r + 2) ⁅a, b⁆ * modTerm G (r + 2) ⁅a', b⁆ := by
  have h := commutator_mem_lowerCentralSeries (Subgroup.mem_top a') hb (i := 0) (k := r + 1)
    (by omega)
  rw [show ⁅a * a', b⁆ = a * ⁅a', b⁆ * a⁻¹ * ⁅a, b⁆ by simp [commutatorElement_def]; group,
    map_mul, map_mul, map_mul, ← (mk'_mul_comm h a).eq, mul_assoc (modTerm G (r + 2) ⁅a', b⁆),
    ← map_mul, mul_inv_cancel, map_one, mul_one, (mk'_mul_comm h ⁅a, b⁆).eq]

/-- The commutator is additive in the second entry modulo the next term. -/
theorem mk'_commutator_mul_right {a b b' : G} (hb' : b' ∈ Subgroup.lowerCentralSeries ⊤ r) :
    modTerm G (r + 2) ⁅a, b * b'⁆ = modTerm G (r + 2) ⁅a, b⁆ * modTerm G (r + 2) ⁅a, b'⁆ := by
  have h := commutator_mem_lowerCentralSeries (Subgroup.mem_top a) hb' (i := 0) (k := r + 1)
    (by omega)
  rw [show ⁅a, b * b'⁆ = ⁅a, b⁆ * (b * ⁅a, b'⁆ * b⁻¹) by simp [commutatorElement_def]; group]
  simp only [map_mul]
  rw [← (mk'_mul_comm h b).eq, mul_assoc (modTerm G (r + 2) ⁅a, b'⁆), ← map_mul, mul_inv_cancel,
    map_one,
    mul_one]

/-- The two doubles of a loop around one strand. -/
theorem pureDoubleLast_band_last {a : Fin (n + 1)} {g : pureBraidGroup (n + 1)}
    (h : IsBand a (Fin.last n) g) :
    pureDoubleLast n g * (pureInclusion (n + 1) g * outerInclusion n g)⁻¹ ∈
      Subgroup.lowerCentralSeries (⊤ : Subgroup (pureBraidGroup (n + 2))) 1 := by
  obtain ⟨k, rfl⟩ : ∃ k : Fin n, k.castSucc = a := Fin.exists_castSucc_eq.2 h.ne
  obtain ⟨p, rfl⟩ := (isBand_pureLoop_of k).exists_conj h
  have hab : ∀ (f : pureBraidGroup (n + 1) →* pureBraidGroup (n + 2)),
      QuotientGroup.mk' (Subgroup.lowerCentralSeries (⊤ : Subgroup (pureBraidGroup (n + 2))) 1)
          (f (p * pureLoop n (FreeGroup.of k) * p⁻¹)) =
        QuotientGroup.mk' (Subgroup.lowerCentralSeries (⊤ : Subgroup (pureBraidGroup (n + 2))) 1)
          (f (pureLoop n (FreeGroup.of k))) := fun f => by
    rw [mk'_eq_iff, map_mul, map_mul, map_inv]
    exact commutator_mem_lowerCentralSeries (Subgroup.mem_top (f p))
      (Subgroup.mem_top (f (pureLoop n (FreeGroup.of k)))) (i := 0) (j := 0) le_rfl
  rw [← mk'_eq_iff, map_mul (QuotientGroup.mk' _), hab, hab, hab,
    ← map_mul (QuotientGroup.mk' _), pureDoubleLast_pureLoop_of,
    outerInclusion_pureLoop, FreeGroup.map.of]

/-- A band away from the last strand is doubled to itself, and does not see the new strand. -/
theorem pureDoubleLast_band {a b : Fin (n + 1)} {g : pureBraidGroup (n + 1)} (h : IsBand a b g)
    (ha : a ≠ Fin.last n) (hb : b ≠ Fin.last n) :
    pureDoubleLast n g * (pureInclusion (n + 1) g)⁻¹ ∈
        Subgroup.lowerCentralSeries (⊤ : Subgroup (pureBraidGroup (n + 2))) 1 ∧
      outerInclusion n g * (pureInclusion (n + 1) g)⁻¹ ∈
        Subgroup.lowerCentralSeries (⊤ : Subgroup (pureBraidGroup (n + 2))) 1 := by
  have h₂ : IsBand a.castSucc b.castSucc (outerInclusion n g) := by
    simpa only [outerPosition_of_ne ha, outerPosition_of_ne hb] using isBand_outerInclusion h
  refine ⟨?_, band_mul_inv_mem h.pureInclusion h₂⟩
  obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 ha
  obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.2 hb
  obtain ⟨g₀, hg₀⟩ := exists_isBand (show a ≠ b from fun e => h.ne (by rw [e]))
  obtain ⟨p, rfl⟩ := hg₀.pureInclusion.exists_conj h
  rw [map_mul, map_mul, map_inv, pureDoubleLast_pureInclusion, map_mul, map_mul, map_inv]
  set x := pureInclusion (n + 1) (pureInclusion n g₀)
  rw [show pureDoubleLast n p * x * (pureDoubleLast n p)⁻¹ *
      (pureInclusion (n + 1) p * x * (pureInclusion (n + 1) p)⁻¹)⁻¹ =
      ⁅pureDoubleLast n p, x⁆ * ⁅pureInclusion (n + 1) p, x⁆⁻¹ by
    simp only [commutatorElement_def]; group]
  exact mul_mem
    (commutator_mem_lowerCentralSeries (Subgroup.mem_top _) (Subgroup.mem_top _)
      (i := 0) (j := 0) le_rfl)
    (inv_mem (commutator_mem_lowerCentralSeries (Subgroup.mem_top _) (Subgroup.mem_top _)
      (i := 0) (j := 0) le_rfl))

/-- Doubling the last strand of a bracket of bands. -/
theorem pureDoubleLast_bracket_mem {F : Finset (Fin (n + 1))} {x : pureBraidGroup (n + 1)}
    (hx : IsBandBracket r F x) :
    let K := QuotientGroup.mk'
      (Subgroup.lowerCentralSeries (⊤ : Subgroup (pureBraidGroup (n + 2))) (r + 1))
    (Fin.last n ∉ F → K (pureDoubleLast n x) = K (pureInclusion (n + 1) x) ∧
        K (outerInclusion n x) = K (pureInclusion (n + 1) x)) ∧
      (Fin.last n ∈ F → F.card = r + 2 →
        K (pureDoubleLast n x) = K (pureInclusion (n + 1) x * outerInclusion n x)) := by
  intro K
  induction hx with
  | of p =>
    obtain ⟨⟨a, b, g⟩, h⟩ := p
    simp only [bandSupport, bandValue, K, Finset.mem_insert, Finset.mem_singleton, mk'_eq_iff]
    refine ⟨fun hl => ?_, fun hl _ => ?_⟩
    · obtain ⟨ha, hb⟩ := not_or.1 hl
      exact pureDoubleLast_band h (Ne.symm ha) (Ne.symm hb)
    · rcases hl with rfl | rfl
      · exact pureDoubleLast_band_last h.symm
      · exact pureDoubleLast_band_last h
  | @comm p r F y hy hp ih =>
    obtain ⟨⟨a, b, g⟩, h⟩ := p
    simp only [bandSupport, bandValue] at hp ⊢
    set Δ := pureDoubleLast n
    set α := pureInclusion (n + 1)
    set β := outerInclusion n
    set π₁ := QuotientGroup.mk'
      (Subgroup.lowerCentralSeries (⊤ : Subgroup (pureBraidGroup (n + 2))) 1)
    have hy' : ∀ f : pureBraidGroup (n + 1) →* pureBraidGroup (n + 2),
        f y ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (pureBraidGroup (n + 2))) r :=
      fun f => map_mem_series f hy.mem_series
    have hy2 : α y * β y ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (pureBraidGroup (n + 2))) r :=
      mul_mem (hy' α) (hy' β)
    obtain ⟨ih₀, ih₁⟩ := ih
    have hband₀ : a ≠ Fin.last n → b ≠ Fin.last n → π₁ (Δ g) = π₁ (α g) ∧ π₁ (β g) = π₁ (α g) :=
      fun ha hb => by simpa only [π₁, mk'_eq_iff] using pureDoubleLast_band h ha hb
    have hband₁ : a = Fin.last n ∨ b = Fin.last n → π₁ (Δ g) = π₁ (α g * β g) := fun hl => by
      simp only [π₁, mk'_eq_iff]
      rcases hl with rfl | rfl
      · exact pureDoubleLast_band_last h.symm
      · exact pureDoubleLast_band_last h
    simp only [map_commutatorElement Δ g y, map_commutatorElement α g y,
      map_commutatorElement β g y, map_mul K, K, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hl => ?_, fun hl hcard => ?_⟩
    · obtain ⟨⟨ha, hb⟩, hlF⟩ : (Fin.last n ≠ a ∧ Fin.last n ≠ b) ∧ Fin.last n ∉ F := by
        simpa [not_or] using hl
      obtain ⟨hb₁, hb₂⟩ := hband₀ (Ne.symm ha) (Ne.symm hb)
      obtain ⟨hy₁, hy₂⟩ := ih₀ hlF
      exact ⟨mk'_commutator_congr (hy' α) hb₁ hy₁, mk'_commutator_congr (hy' α) hb₂ hy₂⟩
    · -- the bracket before has all its positions, and exactly one is shared with the new band
      have hF := IsBracket.card_le (s := bandSupport) (fun q => (card_bandSupport q).le) hy
      have hi := Finset.card_union_add_card_inter ({a, b} : Finset (Fin (n + 1))) F
      have hpos : 0 < (({a, b} : Finset (Fin (n + 1))) ∩ F).card :=
        Finset.card_pos.2 (Finset.not_disjoint_iff_nonempty_inter.1 hp)
      rw [Finset.card_pair h.ne] at hi
      have hF2 : F.card = r + 2 := by omega
      have hone : (({a, b} : Finset (Fin (n + 1))) ∩ F).card = 1 := by omega
      by_cases hlab : a = Fin.last n ∨ b = Fin.last n
      · by_cases hlF : Fin.last n ∈ F
        · -- both the band and the rest are doubled
          rw [mk'_commutator_congr (a := α g * β g) hy2 (hband₁ hlab) (ih₁ hlF hF2),
            mk'_commutator_mul_left hy2, mk'_commutator_mul_right (hy' β),
            mk'_commutator_mul_right (hy' β)]
          have hcross : ∀ c : Fin (n + 1), c ≠ Fin.last n → c ∉ F →
              IsBand c (Fin.last n) g →
              QuotientGroup.mk' (Subgroup.lowerCentralSeries
                  (⊤ : Subgroup (pureBraidGroup (n + 2))) (r + 2)) ⁅α g, β y⁆ = 1 ∧
                QuotientGroup.mk' (Subgroup.lowerCentralSeries
                  (⊤ : Subgroup (pureBraidGroup (n + 2))) (r + 2)) ⁅β g, α y⁆ = 1 := by
            intro c hc hcF hband
            simp only [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
            have hyα : IsBandBracket r (F.map Fin.castSuccEmb) (α y) :=
              IsBandBracket.map α Fin.castSuccEmb (fun _ _ _ h => h.pureInclusion) hy
            have hyβ : IsBandBracket r (F.map (outerPosition n)) (β y) :=
              IsBandBracket.map β _ (fun _ _ _ h => isBand_outerInclusion h) hy
            refine ⟨hyβ.commutator_mem_of_disjoint commutator_bandValue_mem
              ⟨(c.castSucc, (Fin.last n).castSucc, α g), hband.pureInclusion⟩ ?_,
              hyα.commutator_mem_of_disjoint commutator_bandValue_mem
              ⟨(outerPosition n c, outerPosition n (Fin.last n), β g),
                isBand_outerInclusion hband⟩ ?_⟩
            · simp only [bandSupport, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
                Finset.mem_map, not_exists, not_and]
              refine ⟨fun i hi e => ?_, fun i hi e => ?_⟩
              · rw [← outerPosition_of_ne hc] at e
                exact hcF ((outerPosition n).injective e ▸ hi)
              · induction i using Fin.lastCases with
                | last => simp [outerPosition_last, Fin.ext_iff] at e
                | cast i => simp [outerPosition_castSucc, Fin.ext_iff] at e; omega
            · simp only [bandSupport, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
                Finset.mem_map, not_exists, not_and, outerPosition_of_ne hc, outerPosition_last,
                Fin.castSuccEmb_apply]
              refine ⟨fun i hi e => ?_, fun i hi e => Fin.castSucc_ne_last i e⟩
              exact hcF (Fin.castSucc_injective _ e ▸ hi)
          obtain ⟨h₁, h₂⟩ : _ ∧ _ := by
            rcases hlab with rfl | rfl
            · refine hcross b (Ne.symm h.ne) (fun hbF => ?_) h.symm
              rw [Finset.inter_eq_left.2 (Finset.insert_subset hlF
                (Finset.singleton_subset_iff.2 hbF)), Finset.card_pair h.ne] at hone
              omega
            · refine hcross a h.ne (fun haF => ?_) h
              rw [Finset.inter_eq_left.2 (Finset.insert_subset haF
                (Finset.singleton_subset_iff.2 hlF)), Finset.card_pair h.ne] at hone
              omega
          rw [h₁, h₂, mul_one, one_mul]
        · -- only the band is doubled
          obtain ⟨hy₁, hy₂⟩ := ih₀ hlF
          rw [mk'_commutator_congr (a := α g * β g) (hy' α) (hband₁ hlab) hy₁,
            mk'_commutator_mul_left (hy' α),
            mk'_commutator_congr (hy' α) (a := β g) (a' := β g) rfl hy₂]
      · -- only the rest is doubled
        obtain ⟨hb₁, hb₂⟩ := hband₀ (fun e => hlab (.inl e)) (fun e => hlab (.inr e))
        have hlF : Fin.last n ∈ F := hl.resolve_left fun e => hlab (e.imp Eq.symm Eq.symm)
        rw [mk'_commutator_congr (a := α g) hy2 hb₁ (ih₁ hlF hF2),
          mk'_commutator_mul_right (hy' β),
          mk'_commutator_congr (hy' β) (a := α g) (a' := β g) hb₂ rfl]

end Canon.BraidGroup

end
