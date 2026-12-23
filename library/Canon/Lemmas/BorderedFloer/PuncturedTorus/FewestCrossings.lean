import Canon.Lemmas.BorderedFloer.PuncturedTorus.WordCurve
import Canon.Lemmas.GroupTheory.FreeGroup.CyclicLength

/-!
# Curves in minimal position with respect to the two axes of the torus

A closed curve in the punctured torus meets the curves `α` and `β` at least as often as its free
homotopy class, a conjugacy class of the free group on two generators, has letters: between two
crossings a sheet along the curve is constant, and at a crossing it changes by at most one letter.
The curve of a cyclic word of unit steps meets them once in every step.  So the reduced words are
those whose curves have minimal intersection with `α` and `β`, and the type D structure of a
collection of decorated curves is read from curves in this position.

## Main definitions

* `BorderedFloer.PuncturedTorus.axisCrossings`: the crossings of a curve with `α` and `β`.

## Main results

* `BorderedFloer.PuncturedTorus.cyclicLength_le_encard`: the bound.
* `BorderedFloer.PuncturedTorus.isReducedWord_iff_encard_le`: reduced words.
* `BorderedFloer.PuncturedTorus.isTypeDOfCurves_iff_encard_le`: type D structures of curves.
-/

open Set Filter Topology

noncomputable section

namespace BorderedFloer.PuncturedTorus

/-- The lifts of `α` and `β` to the plane: the lines of the grid of the lattice. -/
def axes : Set (ℝ × ℝ) :=
  {x | (∃ n : ℤ, x.1 = n) ∨ ∃ n : ℤ, x.2 = n}

/-- The parameters in one period at which the curve meets `α` or `β`. -/
def axisCrossings (γ : ℝ → ℝ × ℝ) : Set ℝ :=
  {t ∈ Ico 0 1 | γ t ∈ axes}

variable {γ : ℝ → ℝ × ℝ} {v : ℝ → FreeGroup (Fin 2)}

/-- A point of an open square is not on the axes, and its chart is the square. -/
theorem notMem_axes_of_mem_square {x : ℝ × ℝ} {p : ℤ × ℤ} (h : x ∈ (Chart.square p).domain) :
    x ∉ axes ∧ chartAt x = .square p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : ⌊x.1⌋ = p.1 := Int.floor_eq_iff.2 ⟨h1.le, h2⟩
  have e2 : ⌊x.2⌋ = p.2 := Int.floor_eq_iff.2 ⟨h3.le, h4⟩
  have n1 : x.1 ≠ ⌊x.1⌋ := by rw [e1]; exact h1.ne'
  have n2 : x.2 ≠ ⌊x.2⌋ := by rw [e2]; exact h3.ne'
  refine ⟨?_, by rw [chartAt, if_neg n1, if_neg n2, e1, e2]⟩
  rintro (⟨n, hn⟩ | ⟨n, hn⟩)
  · exact n1 (by rw [hn, Int.floor_intCast])
  · exact n2 (by rw [hn, Int.floor_intCast])

/-- A point off the axes lies in an open square. -/
theorem exists_mem_square {x : ℝ × ℝ} (h : x ∉ axes) : ∃ p, x ∈ (Chart.square p).domain := by
  have n1 : x.1 ≠ ⌊x.1⌋ := fun e => h (Or.inl ⟨_, e⟩)
  have n2 : x.2 ≠ ⌊x.2⌋ := fun e => h (Or.inr ⟨_, e⟩)
  exact ⟨(⌊x.1⌋, ⌊x.2⌋), lt_of_le_of_ne (Int.floor_le _) n1.symm, Int.lt_floor_add_one _,
    lt_of_le_of_ne (Int.floor_le _) n2.symm, Int.lt_floor_add_one _⟩

/-- A translation of the lattice keeps the axes. -/
theorem add_mem_axes {x : ℝ × ℝ} (q : ℤ × ℤ) (h : x ∈ axes) : x + latticePoint q ∈ axes := by
  rcases h with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact Or.inl ⟨n + q.1, by simp [latticePoint, hn]⟩
  · exact Or.inr ⟨n + q.2, by simp [latticePoint, hn]⟩

/-- Off the axes a sheet is constant. -/
theorem IsSheet.eq_of_forall_notMem (hv : IsSheet γ v) (hc : Continuous γ) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, γ t ∉ axes) : v a = v b := by
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have hloc : IsLocallyConstant fun t : Icc a b => v t := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    obtain ⟨p, hp⟩ := exists_mem_square (h t t.2)
    have h1 := hv t _ hp
    have h2 : ∀ᶠ s in 𝓝 (t : ℝ), γ s ∈ (Chart.square p).domain :=
      hc.continuousAt.eventually_mem ((Chart.isOpen_domain _).mem_nhds hp)
    filter_upwards [(continuous_subtype_val.tendsto t).eventually (h1.and h2)] with s hs
    have := hs.1
    rwa [(notMem_axes_of_mem_square hs.2).2, (notMem_axes_of_mem_square hp).2, transition_self,
      mul_one, mul_one] at this
  exact hloc.apply_eq_of_preconnectedSpace ⟨a, left_mem_Icc.2 hab⟩ ⟨b, right_mem_Icc.2 hab⟩

/-- The two sides of an edge differ by at most one letter. -/
theorem norm_transition_le {i : Chart} (hi : i.isSquare = false) (p q : ℤ × ℤ) :
    FreeGroup.norm (transition (.square p) i * (transition (.square q) i)⁻¹) ≤ 1 := by
  have h1 : ∀ k : Fin 2, FreeGroup.norm (FreeGroup.of k : FreeGroup (Fin 2)) = 1 :=
    fun k => FreeGroup.norm_of k
  cases i with
  | square r => simp [Chart.isSquare] at hi
  | horiz r =>
    simp only [transition, forward]
    split_ifs <;> simp [h1]
  | vert r =>
    simp only [transition, forward]
    split_ifs <;> simp [h1]

/-- Between two points off the axes a sheet changes by at most one letter for each crossing. -/
theorem IsSheet.norm_le_card (hv : IsSheet γ v) (hγ : IsClosedCurve γ) {b : ℝ} (hb : γ b ∉ axes)
    (s : Finset ℝ) {a : ℝ} (hab : a ≤ b) (ha : γ a ∉ axes)
    (hs : ∀ t, t ∈ s ↔ t ∈ Icc a b ∧ γ t ∈ axes) :
    FreeGroup.norm ((v a)⁻¹ * v b) ≤ s.card := by
  induction hn : s.card generalizing s a with
  | zero =>
    rw [Finset.card_eq_zero] at hn
    subst hn
    rw [hv.eq_of_forall_notMem hγ.1 hab fun t ht h => by simpa using (hs t).2 ⟨ht, h⟩]
    simp
  | succ n ih =>
    have hne : s.Nonempty := Finset.card_pos.1 (by omega)
    set c := s.min' hne with hcdef
    have hcs : c ∈ s := s.min'_mem hne
    obtain ⟨⟨hac, hcb⟩, hcγ⟩ := (hs c).1 hcs
    have hac' : a < c := lt_of_le_of_ne hac fun e => ha (e ▸ hcγ)
    have hcb' : c < b := lt_of_le_of_ne hcb fun e => hb (e ▸ hcγ)
    have hi := mem_chartAt_domain (hγ.2.2 c)
    have hsq : (chartAt (γ c)).isSquare = false := by
      by_contra hne
      rw [Bool.not_eq_false] at hne
      cases hch : chartAt (γ c) with
      | square p => exact (notMem_axes_of_mem_square (hch ▸ hi)).1 hcγ
      | horiz p => simp [hch, Chart.isSquare] at hne
      | vert p => simp [hch, Chart.isSquare] at hne
    have h1 := (hv c _ hi).and
      ((s.erase c).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp))
    obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
    obtain ⟨x, hx1, hx2⟩ := exists_between (max_lt hac' hl)
    obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hcb' hu)
    rw [max_lt_iff] at hx1
    rw [lt_min_iff] at hy2
    have hx := hlu ⟨hx1.2, hx2.trans hu⟩
    have hy := hlu ⟨hl.trans hy1, hy2.2⟩
    have hleft : ∀ t ∈ Icc a x, γ t ∉ axes := fun t ht h =>
      absurd (s.min'_le t ((hs t).2 ⟨⟨ht.1, by linarith [ht.2]⟩, h⟩)) (not_le.2 (ht.2.trans_lt hx2))
    have hyγ : γ y ∉ axes := fun h => hy.2 (by
      rw [Finset.mem_coe, Finset.mem_erase]
      exact ⟨hy1.ne', (hs y).2 ⟨⟨by linarith, hy2.1.le⟩, h⟩⟩)
    have hright := ih (s.erase c) hy2.1.le hyγ (fun t => by
      rw [Finset.mem_erase, hs t]
      constructor
      · rintro ⟨hne', ⟨hat, htb⟩, ht⟩
        have hct : c < t := lt_of_le_of_ne (s.min'_le t ((hs t).2 ⟨⟨hat, htb⟩, ht⟩)) (Ne.symm hne')
        refine ⟨⟨?_, htb⟩, ht⟩
        by_contra hlt
        rw [not_le] at hlt
        refine (hlu ⟨hl.trans hct, hlt.trans hy2.2⟩).2 ?_
        rw [Finset.mem_coe, Finset.mem_erase]
        exact ⟨hne', (hs t).2 ⟨⟨hat, htb⟩, ht⟩⟩
      · rintro ⟨⟨hyt, htb⟩, ht⟩
        exact ⟨(hy1.trans_le hyt).ne', ⟨by linarith, htb⟩, ht⟩)
      (by rw [Finset.card_erase_of_mem hcs, hn]; rfl)
    have hstep : FreeGroup.norm ((v x)⁻¹ * v y) ≤ 1 := by
      obtain ⟨p, hp⟩ := exists_mem_square (hleft x ⟨hx1.1.le, le_rfl⟩)
      obtain ⟨q, hq⟩ := exists_mem_square hyγ
      have e := hx.1.trans hy.1.symm
      rw [(notMem_axes_of_mem_square hp).2, (notMem_axes_of_mem_square hq).2] at e
      have e' : (v x)⁻¹ * v y = transition (.square p) (chartAt (γ c)) *
          (transition (.square q) (chartAt (γ c)))⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, e, mul_inv_cancel_right]
      rw [e']
      exact norm_transition_le hsq p q
    calc FreeGroup.norm ((v a)⁻¹ * v b)
        = FreeGroup.norm (((v x)⁻¹ * v y) * ((v y)⁻¹ * v b)) := by
          rw [hv.eq_of_forall_notMem hγ.1 hx1.1.le hleft]
          group
      _ ≤ FreeGroup.norm ((v x)⁻¹ * v y) + FreeGroup.norm ((v y)⁻¹ * v b) :=
          FreeGroup.norm_mul_le _ _
      _ ≤ n + 1 := by omega

/-- **A closed curve meets the axes at least as often as its class has letters.** -/
theorem cyclicLength_le_encard (hγ : IsClosedCurve γ) {g : FreeGroup (Fin 2)}
    (hg : holonomy γ = ConjClasses.mk g) :
    (FreeGroup.cyclicLength g : ℕ∞) ≤ (axisCrossings γ).encard := by
  rcases (axisCrossings γ).finite_or_infinite with hfin | hinf
  swap
  · rw [hinf.encard_eq]
    exact le_top
  obtain ⟨v, hv⟩ := exists_isSheet_of_isClosedCurve hγ
  obtain ⟨a, ha, haγ⟩ : ∃ a ∈ Ico (0 : ℝ) 1, γ a ∉ axes := by
    by_contra h
    push Not at h
    exact (Ico_infinite (zero_lt_one' ℝ)) (hfin.subset fun t ht => ⟨ht, h t ht⟩)
  obtain ⟨p, hp⟩ := hγ.2.1
  have hinv : ∀ (t : ℝ) (n : ℤ), γ (t + n) ∈ axes ↔ γ t ∈ axes := by
    have h1 : ∀ (t : ℝ) (n : ℤ), γ t ∈ axes → γ (t + n) ∈ axes := fun t n h => by
      rw [apply_add_intCast hp, ← latticePoint_zsmul]
      exact add_mem_axes _ h
    refine fun t n => ⟨fun h => ?_, h1 t n⟩
    have := h1 _ (-n) h
    simpa using this
  set T := {t | t ∈ Icc a (a + 1) ∧ γ t ∈ axes} with hT
  have haγ' : γ (a + 1) ∉ axes := fun h => haγ ((hinv a 1).1 (by simpa using h))
  have hIoo : ∀ t ∈ T, a < t ∧ t < a + 1 := fun t ht =>
    ⟨lt_of_le_of_ne ht.1.1 fun e => haγ (e ▸ ht.2), lt_of_le_of_ne ht.1.2 fun e => haγ' (e ▸ ht.2)⟩
  have hmaps : MapsTo Int.fract T (axisCrossings γ) := fun t ht =>
    ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, by
      rw [← hinv _ ⌊t⌋, Int.fract_add_floor]
      exact ht.2⟩
  have hinj : InjOn (Int.fract : ℝ → ℝ) T := fun s hs t ht e => by
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 e
    have h1 := hIoo s hs
    have h2 := hIoo t ht
    have h3 : (z : ℝ) < 1 := by rw [← hz]; linarith
    have h4 : (-1 : ℝ) < z := by rw [← hz]; linarith
    have h3' : z < 1 := by exact_mod_cast h3
    have h4' : -1 < z := by exact_mod_cast h4
    obtain rfl : z = 0 := by omega
    simpa [sub_eq_zero] using hz
  have hle : T.encard ≤ (axisCrossings γ).encard := encard_le_encard_of_injOn hmaps hinj
  have hTfin : T.Finite := Finite.of_injOn hmaps hinj hfin
  have key := hv.norm_le_card hγ haγ' hTfin.toFinset (by linarith) haγ fun t => by
    rw [Finite.mem_toFinset, hT, mem_ofPred_eq]
  have hconj : FreeGroup.cyclicLength g = FreeGroup.cyclicLength ((v a)⁻¹ * v (a + 1)) := by
    refine FreeGroup.cyclicLength_eq_of_isConj ?_
    rw [← ConjClasses.mk_eq_mk_iff_isConj, ← hg, holonomy_eq hv hγ,
      ConjClasses.mk_eq_mk_iff_isConj]
    exact isConj_iff.2 ⟨(v a)⁻¹, by rw [hv.apply_add_one hγ]; group⟩
  refine le_trans ?_ hle
  rw [hconj, hTfin.encard_eq_coe_toFinset_card]
  exact_mod_cast (FreeGroup.cyclicLength_le_norm _).trans key

/-- A polygon through the centres of squares meets the axes in the middle of every step. -/
theorem polygon_mem_axes_iff {L : List (Fin 2 × Bool)} (hL : L ≠ []) (t : ℝ) :
    polygon (L.map some) t ∈ axes ↔ Int.fract ((L.length : ℝ) * t) = 1 / 2 := by
  have hl : L.map some ≠ ([] : List (Option (Fin 2 × Bool))) := by simpa using hL
  set n := ⌊(L.length : ℝ) * t⌋ with hn
  obtain ⟨x, hx⟩ : ∃ x, stepAt hl n = some x := by simp [stepAt]
  have e : polygon (L.map some) t = centre (corner (L.map some) n) +
      Int.fract ((L.length : ℝ) * t) • latticePoint (stepOf (some x)) := by
    rw [polygon, List.length_map, interp_eq (Int.floor_le _) (Int.lt_floor_add_one _).le, ← hn,
      corner_succ hl, hx, centre_add, add_sub_cancel_left]
    rfl
  have f0 := Int.fract_nonneg ((L.length : ℝ) * t)
  have f1 := Int.fract_lt_one ((L.length : ℝ) * t)
  rw [e]
  generalize Int.fract ((L.length : ℝ) * t) = f at f0 f1
  generalize corner (L.map some) n = p
  have key : ∀ (m z : ℤ) (r : ℝ), (m : ℝ) + r = z → -1 < r → r < 2 → r = 0 ∨ r = 1 := by
    intro m z r h h1 h2
    have e1 : r = ((z - m : ℤ) : ℝ) := by push_cast; linarith
    have h1' : -1 < z - m := by rw [e1] at h1; exact_mod_cast h1
    have h2' : z - m < 2 := by rw [e1] at h2; exact_mod_cast h2
    rcases (by omega : z - m = 0 ∨ z - m = 1) with h | h <;> rw [h] at e1 <;> simp [e1]
  constructor
  · rintro (⟨z, hz⟩ | ⟨z, hz⟩) <;> obtain ⟨i, b⟩ := x <;> fin_cases i <;> cases b <;>
      simp only [stepOf, centre, latticePoint] at hz <;> norm_num at hz
    all_goals first
      | rcases key _ _ _ ((add_assoc _ _ _).symm.trans hz) (by linarith) (by linarith)
          with h | h <;> linarith
      | rcases key _ _ _ hz (by norm_num) (by norm_num) with h | h <;> norm_num at h
  · rintro rfl
    obtain ⟨i, b⟩ := x
    fin_cases i <;> cases b <;> simp [stepOf, centre, latticePoint, axes]
    · exact Or.inl ⟨p.1 + 1, by push_cast; ring⟩
    · exact Or.inr ⟨p.2 + 1, by push_cast; ring⟩

/-- The curve of a cyclic word of steps meets the axes once in every step. -/
theorem encard_axisCrossings_wordCurve {k : ℕ} (w : Fin (k + 1) → ZMod 4) :
    (axisCrossings (wordCurve w)).encard = k + 1 := by
  have hL : wordLetters w ≠ [] := by simp [wordLetters]
  have hlen : ((wordLetters w).length : ℝ) = k + 1 := by simp [wordLetters]
  have hk : (0 : ℝ) < k + 1 := by positivity
  have e : axisCrossings (wordCurve w) =
      (fun j : ℕ => ((j : ℝ) + 1 / 2) / (k + 1)) '' (Finset.range (k + 1) : Finset ℕ) := by
    ext t
    simp only [axisCrossings, wordCurve_eq_polygon, polygon_mem_axes_iff hL, hlen, mem_ofPred_eq,
      mem_image, Finset.coe_range, mem_Iio]
    constructor
    · rintro ⟨⟨h0, h1⟩, hf⟩
      have hn : 0 ≤ ⌊(k + 1) * t⌋ := Int.floor_nonneg.2 (by positivity)
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hn
      have hj' : (⌊(k + 1) * t⌋ : ℝ) = j := by rw [hj]; rfl
      have h2 := Int.floor_add_fract ((k + 1) * t)
      rw [hf, hj'] at h2
      refine ⟨j, ?_, by rw [h2]; field_simp⟩
      have : (j : ℝ) < k + 1 := by nlinarith
      exact_mod_cast this
    · rintro ⟨j, hj, rfl⟩
      have hj' : (j : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 hj
      refine ⟨⟨by positivity, by rw [div_lt_one hk]; linarith⟩, ?_⟩
      rw [mul_div_cancel₀ _ hk.ne', Int.fract_natCast_add]
      norm_num [Int.fract_eq_self]
  rw [e, InjOn.encard_image, encard_coe_eq_coe_finsetCard, Finset.card_range]
  · push_cast
    rfl
  · intro i _ j _ h
    have := (div_left_inj' hk.ne').1 h
    exact_mod_cast add_right_cancel this

/-- **Reduced words are those in minimal position**: a cyclic word of steps is reduced exactly
when its curve meets `α` and `β` no more often than any closed curve freely homotopic to it. -/
theorem isReducedWord_iff_encard_le {k : ℕ} (w : Fin (k + 1) → ZMod 4) :
    IsReducedWord w ↔ ∀ γ, IsFreelyHomotopic (wordCurve w) γ →
      (axisCrossings (wordCurve w)).encard ≤ (axisCrossings γ).encard := by
  have hlen : (wordLetters w).length = k + 1 := by simp [wordLetters]
  rw [isReducedWord_iff, encard_axisCrossings_wordCurve]
  constructor
  · intro hw γ hγ
    refine le_of_eq_of_le ?_ (cyclicLength_le_encard (isClosedCurve_of_isFreelyHomotopic hγ).2
      ((holonomy_eq_of_isFreelyHomotopic hγ).symm.trans (holonomy_wordCurve w)))
    rw [FreeGroup.cyclicLength_eq_length hw (IsConj.refl _), hlen]
    push_cast
    rfl
  · intro h
    set g := FreeGroup.mk (wordLetters w) with hg
    -- a curve with as many crossings as the class has letters
    obtain ⟨γ, hγ, hγn⟩ : ∃ γ, IsFreelyHomotopic (wordCurve w) γ ∧
        (axisCrossings γ).encard = FreeGroup.cyclicLength g := by
      rcases eq_or_ne (FreeGroup.cyclicWord g) [] with h0 | h0
      · have hsq : centre 0 ∈ (Chart.square 0).domain := by
          simp [centre, Chart.domain]
          norm_num
        have hc : IsClosedCurve fun _ : ℝ => centre 0 :=
          ⟨continuous_const, ⟨0, fun _ => by simp⟩, fun _ q =>
            Chart.ne_latticePoint_of_mem_hull (Chart.domain_subset_hull _ hsq) q⟩
        have hg1 : g = 1 := FreeGroup.cyclicLength_eq_zero.1 (by simp [FreeGroup.cyclicLength, h0])
        refine ⟨_, (isFreelyHomotopic_iff_holonomy_eq (isClosedCurve_wordCurve w) hc).2 ?_, ?_⟩
        · rw [holonomy_wordCurve, holonomy_const, ← hg, hg1]
          exact hc
        · rw [FreeGroup.cyclicLength, h0, encard_eq_zero.2]
          · rfl
          · exact eq_empty_of_forall_notMem fun t ht => (notMem_axes_of_mem_square hsq).1 ht.2
      · obtain ⟨l, u, hu, hul⟩ :=
          exists_wordLetters_eq (FreeGroup.isCyclicallyReduced_cyclicWord g) h0
        refine ⟨wordCurve u, (isFreelyHomotopic_iff_holonomy_eq (isClosedCurve_wordCurve w)
          (isClosedCurve_wordCurve u)).2 ?_, ?_⟩
        · rw [holonomy_wordCurve, holonomy_wordCurve, hul, ConjClasses.mk_eq_mk_iff_isConj]
          exact (FreeGroup.isConj_mk_cyclicWord g).symm
        · rw [encard_axisCrossings_wordCurve, FreeGroup.cyclicLength, ← hul]
          simp [wordLetters]
    have h1 := h γ hγ
    rw [hγn] at h1
    have h2 : k + 1 ≤ FreeGroup.cyclicLength g := by exact_mod_cast h1
    have h3 := congrArg List.length
      (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically g.toWord)
    have h4 : g.toWord.length ≤ k + 1 := hlen ▸ FreeGroup.norm_mk_le
    simp only [List.length_append, FreeGroup.invRev_length] at h3
    rw [FreeGroup.cyclicLength, FreeGroup.cyclicWord] at h2
    have h5 : g.toWord = wordLetters w :=
      (FreeGroup.reduce.red (L := wordLetters w)).sublist.eq_of_length (by
        change g.toWord.length = _
        omega)
    have h6 := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically g.toWord
    rw [List.length_eq_zero_iff.1 (show
      (FreeGroup.reduceCyclically.conjugator g.toWord).length = 0 by omega)] at h6
    rw [← h5, ← h6]
    simpa using FreeGroup.reduceCyclically.isCyclicallyReduced (FreeGroup.isReduced_toWord (x := g))

/-- **The type D structure of a collection of curves, read in minimal position**: every component,
in the given parametrisation, is homotoped to the curve of a cyclic word of steps that meets `α` and
`β` as rarely as any closed curve freely homotopic to the component; the crossings and the arcs
between them give the type D structure. -/
theorem isTypeDOfCurves_iff_encard_le {G : Type*} [Fintype G] [DecidableEq G] (N : TypeD G) {r : ℕ}
    (C : Fin r → DecoratedCurve) (H : ℝ × ℝ ≃ₜ ℝ × ℝ) :
    IsTypeDOfCurves N C H ↔ IsTorusChange H ∧
      ∃ (k : Fin r → ℕ) (w : ∀ c, Fin (k c + 1) → ZMod 4)
        (N' : TypeD ((c : Fin r) × (Fin (k c + 1) × Fin (C c).rank))),
        (∀ c, IsFreelyHomotopic (fun t => H.symm ((C c).curve t)) (wordCurve (w c)) ∧
          ∀ γ, IsFreelyHomotopic (fun t => H.symm ((C c).curve t)) γ →
            (axisCrossings (wordCurve (w c))).encard ≤ (axisCrossings γ).encard) ∧
        (∀ x, N'.idem x = ((w x.1 x.2.1).val : ZMod 2) + 1) ∧
        N'.δ = Matrix.blockDiagonal' (fun c => wordArrows (w c) (C c).monodromy) ∧
        N.IsHomotopyEquivalent N' := by
  have key : ∀ {k : ℕ} (w : Fin (k + 1) → ZMod 4) (α : ℝ → ℝ × ℝ),
      (IsReducedWord w ∧ IsFreelyHomotopic α (wordCurve w)) ↔
        IsFreelyHomotopic α (wordCurve w) ∧ ∀ γ, IsFreelyHomotopic α γ →
          (axisCrossings (wordCurve w)).encard ≤ (axisCrossings γ).encard := fun w α => by
    rw [isReducedWord_iff_encard_le, and_comm]
    refine and_congr_right fun h => forall_congr' fun γ => ?_
    exact ⟨fun h' hγ => h' (isFreelyHomotopic_trans (isFreelyHomotopic_symm h) hγ),
      fun h' hγ => h' (isFreelyHomotopic_trans h hγ)⟩
  simp only [IsTypeDOfCurves, key]

end BorderedFloer.PuncturedTorus
