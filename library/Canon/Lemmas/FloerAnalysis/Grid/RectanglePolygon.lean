/-
The domain of an empty rectangle of the grid is an empty embedded square.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.Grid.CellDomain
import Canon.Lemmas.FloerAnalysis.Grid.ClassDomain
import Canon.Lemmas.FloerAnalysis.Grid.DomainIndexOne
import Canon.Lemmas.FloerAnalysis.Grid.RectangleClass
import Canon.Lemmas.Grid.CountOp

/-!
# Empty rectangles are empty squares

The squares on which the chain of an empty rectangle is one have as closure the image of a closed
rectangle of the plane, which is embedded in the torus.  Its four corners are the only lattice
points with one adjacent square in it, none has three, and no point of its two states has all
four.  So the domain of the class of an empty rectangle is an empty embedded square (Manolescu,
Ozsváth and Sarkar, proof of Theorem 1.1).

## Main results

* `FloerAnalysis.Grid.range_rectPoint_eq`: the rectangle as the image of the closed disc.
* `FloerAnalysis.Grid.closure_setOf_eq_one`: it is the closure of the squares of the chain.
* `FloerAnalysis.Grid.isEmptyPolygon_of_cellValue_eq_chain`: the square.
-/

noncomputable section

namespace FloerAnalysis.Grid

open Set HeegaardFloer Metric
open _root_.Grid (EmptyRectB InArc State arcInd)

variable {n : ℕ}

/-- A cell of an arc lies on the walk along it. -/
theorem exists_mem_Icc_of_inArc (hn : n ≠ 0) {a b i : Fin n} (h : InArc a b i) {x : ℝ}
    (hx : x ∈ Icc ((i : ℕ) : ℝ) ((i : ℕ) + 1)) :
    ∃ t ∈ Icc ((a : ℕ) : ℝ) ((a : ℕ) + (stepCount a b : ℝ)), gridAngle n t = gridAngle n x := by
  have hi := i.2
  have key : ∃ m : ℕ, (a : ℕ) ≤ i + m * n ∧ (i : ℕ) + m * n + 1 ≤ a + stepCount a b := by
    unfold stepCount
    simp only [InArc, Fin.le_def, Fin.lt_def] at h ⊢
    by_cases hai : (a : ℕ) ≤ i
    · exact ⟨0, by split_ifs <;> omega⟩
    · exact ⟨1, by split_ifs <;> omega⟩
  obtain ⟨m, h1, h2⟩ := key
  have h1' : ((a : ℕ) : ℝ) ≤ (i : ℕ) + (m : ℝ) * n := by exact_mod_cast h1
  have h2' : ((i : ℕ) : ℝ) + (m : ℝ) * n + 1 ≤ (a : ℕ) + (stepCount a b : ℝ) := by
    exact_mod_cast h2
  refine ⟨x + m * n, ⟨by linarith [hx.1], by linarith [hx.2]⟩, (gridAngle_eq_iff hn).2 ⟨m, ?_⟩⟩
  push_cast
  ring

/-- The number of steps between different circles is positive and less than the grid number. -/
theorem stepCount_pos_lt {a b : Fin n} (hab : a ≠ b) :
    0 < stepCount a b ∧ stepCount a b < n := by
  have ha := a.2
  have hb := b.2
  have hab' : (a : ℕ) ≠ b := fun e => hab (Fin.ext e)
  unfold stepCount
  simp only [Fin.lt_def]
  split_ifs <;> omega

/-- The angle is injective along a walk shorter than the whole circle. -/
theorem injOn_gridAngle_Icc (hn : n ≠ 0) {a s : ℝ} (hs : s < n) :
    InjOn (gridAngle n) (Icc a (a + s)) := by
  intro t ht t' ht' h
  obtain ⟨m, hm⟩ := (gridAngle_eq_iff hn).1 h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h2 : (m : ℝ) < 1 := by nlinarith [ht.1, ht.2, ht'.1, ht'.2]
  have h3 : (-1 : ℝ) < m := by nlinarith [ht.1, ht.2, ht'.1, ht'.2]
  have h2' : m < 1 := by exact_mod_cast h2
  have h3' : -1 < m := by exact_mod_cast h3
  obtain rfl : m = 0 := by omega
  simpa using hm

/-- The rectangle of the plane of an empty rectangle of the grid. -/
def rectBox (r : EmptyRectB n) : Set (ℝ × ℝ) :=
  Icc ((r.rect.left : ℕ) : ℝ) ((r.rect.left : ℕ) + (stepCount r.rect.left r.rect.right : ℝ)) ×ˢ
    Icc ((r.rect.bottom : ℕ) : ℝ)
      ((r.rect.bottom : ℕ) + (stepCount r.rect.bottom r.rect.top : ℝ))

/-- The map onto the square is injective. -/
theorem squareMap_injective : Function.Injective squareMap := by
  intro z w h
  have hnorm : ‖z‖ = ‖w‖ := by rw [← norm_squareMap, h, norm_squareMap]
  by_cases hz : z = 0
  · subst hz
    rw [norm_zero, eq_comm, norm_eq_zero] at hnorm
    exact hnorm.symm
  have hw : w ≠ 0 := fun h' => hz (norm_eq_zero.1 (by rw [hnorm, h', norm_zero]))
  have hpos : ∀ {v : ℂ}, v ≠ 0 → 0 < ‖v‖ / ‖((v.re, v.im) : ℝ × ℝ)‖ := fun hv =>
    div_pos (norm_pos_iff.2 hv) (norm_pos_iff.2 fun h' =>
      hv (Complex.ext (congrArg Prod.fst h') (congrArg Prod.snd h')))
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [squareMap, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  set p := ‖z‖ / ‖((z.re, z.im) : ℝ × ℝ)‖
  set q := ‖w‖ / ‖((w.re, w.im) : ℝ × ℝ)‖
  have hp : 0 < p := hpos hz
  have hq : 0 < q := hpos hw
  have he : z = ((q / p : ℝ) : ℂ) * w := by
    refine Complex.ext ?_ ?_ <;> simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;>
      field_simp <;> linarith
  have h3 : q / p = 1 := by
    have h4 := congrArg (fun v : ℂ => ‖v‖) he
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hq hp)] at h4
    rw [hnorm] at h4
    exact (mul_eq_right₀ (norm_ne_zero_iff.2 hw)).1 h4.symm
  rw [he, h3, Complex.ofReal_one, one_mul]

/-- The map onto the square takes the disc onto it. -/
theorem exists_squareMap_eq {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ squareMap z = v := by
  by_cases h0 : v = 0
  · exact ⟨0, by simp, by simp [squareMap, h0]⟩
  have hw : (⟨v.1, v.2⟩ : ℂ) ≠ 0 := fun h =>
    h0 (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
  set c := ‖v‖ / ‖(⟨v.1, v.2⟩ : ℂ)‖ with hc
  have hcpos : 0 < c := div_pos (norm_pos_iff.2 h0) (norm_pos_iff.2 hw)
  refine ⟨(c : ℂ) * ⟨v.1, v.2⟩, ?_, ?_⟩
  · rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos, hc,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]
  · have hvec : (((c : ℂ) * ⟨v.1, v.2⟩).re, ((c : ℂ) * ⟨v.1, v.2⟩).im) = c • v := by
      ext <;> simp
    rw [squareMap, hvec, norm_mul, Complex.norm_real, norm_smul, Real.norm_eq_abs,
      abs_of_pos hcpos, smul_smul]
    conv_rhs => rw [← one_smul ℝ v]
    congr 1
    rw [hc]
    have := norm_ne_zero_iff.2 h0
    field_simp

/-- The point of the rectangle of a point of the disc is a point of the image of the box. -/
theorem range_rectPoint_eq (r : EmptyRectB n) :
    rectPoint r '' closedBall 0 1 = gridPoint n '' rectBox r := by
  have hs := (stepCount_pos_lt r.rect.left_ne_right).1
  have ht := (stepCount_pos_lt r.rect.bottom_ne_top).1
  have hs' : (0 : ℝ) < stepCount r.rect.left r.rect.right := Nat.cast_pos.2 hs
  have ht' : (0 : ℝ) < stepCount r.rect.bottom r.rect.top := Nat.cast_pos.2 ht
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨ζ, hζ, rfl⟩
    obtain ⟨h1, h2⟩ := abs_squareMap_le (mem_closedBall_zero_iff.1 hζ)
    rw [abs_le] at h1 h2
    refine ⟨_, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩ <;> nlinarith
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    set u := 2 * (x - (r.rect.left : ℕ)) / (stepCount r.rect.left r.rect.right : ℝ) - 1 with hu
    set v := 2 * (y - (r.rect.bottom : ℕ)) / (stepCount r.rect.bottom r.rect.top : ℝ) - 1
      with hv
    have hnorm : ‖((u, v) : ℝ × ℝ)‖ ≤ 1 := by
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le]
      simp only [hu, hv]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · have := div_nonneg (by linarith [hx.1] : (0 : ℝ) ≤ 2 * (x - (r.rect.left : ℕ))) hs'.le
        linarith
      · have : 2 * (x - (r.rect.left : ℕ)) / (stepCount r.rect.left r.rect.right : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hs']
          linarith [hx.2]
        linarith
      · have := div_nonneg (by linarith [hy.1] : (0 : ℝ) ≤ 2 * (y - (r.rect.bottom : ℕ))) ht'.le
        linarith
      · have : 2 * (y - (r.rect.bottom : ℕ)) / (stepCount r.rect.bottom r.rect.top : ℝ) ≤ 2 := by
          rw [div_le_iff₀ ht']
          linarith [hy.2]
        linarith
    obtain ⟨z, hz, hzv⟩ := exists_squareMap_eq hnorm
    refine ⟨z, mem_closedBall_zero_iff.2 hz, congrArg (gridPoint n) ?_⟩
    rw [hzv, hu, hv]
    ext <;> field_simp <;> ring

/-- The rectangle is homeomorphic to the closed disc. -/
theorem nonempty_rectPoint_image_homeomorph (r : EmptyRectB n) :
    Nonempty (↥(rectPoint r '' closedBall 0 1) ≃ₜ closedBall (0 : ℂ) 1) := by
  have hn : n ≠ 0 := fun e => (e ▸ r.rect.left).elim0
  obtain ⟨hs, hs'⟩ := stepCount_pos_lt r.rect.left_ne_right
  obtain ⟨ht, ht'⟩ := stepCount_pos_lt r.rect.bottom_ne_top
  have hcont : Continuous fun ζ : closedBall (0 : ℂ) 1 => rectPoint r ζ :=
    ((continuous_apply (A := fun _ : Fin n => AngleTorus) r.rect.left).comp
      ((continuous_rectTuple r).comp continuous_subtype_val)).congr fun _ => if_pos rfl
  have hinj : Function.Injective fun ζ : closedBall (0 : ℂ) 1 => rectPoint r ζ := by
    intro ζ ξ h
    have hmem : ∀ z : closedBall (0 : ℂ) 1,
        (1 + (squareMap z).1) / 2 ∈ Icc (0 : ℝ) 1 ∧
          (1 + (squareMap z).2) / 2 ∈ Icc (0 : ℝ) 1 := fun z => by
      obtain ⟨h1, h2⟩ := abs_squareMap_le (mem_closedBall_zero_iff.1 z.2)
      rw [abs_le] at h1 h2
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have key : ∀ {s : ℕ} (a : ℝ), 0 < s → s < n → ∀ {u v : ℝ}, u ∈ Icc (0 : ℝ) 1 →
        v ∈ Icc (0 : ℝ) 1 → gridAngle n (a + s * u) = gridAngle n (a + s * v) → u = v := by
      intro s a h0 hlt u v hu hv he
      have hs0 : (0 : ℝ) < s := Nat.cast_pos.2 h0
      have := injOn_gridAngle_Icc hn (a := a) (s := s) (Nat.cast_lt.2 hlt)
        ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩ ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩ he
      exact mul_left_cancel₀ hs0.ne' (add_left_cancel this)
    have e1 := key _ hs hs' (hmem ζ).1 (hmem ξ).1 (congrArg Prod.fst h)
    have e2 := key _ ht ht' (hmem ζ).2 (hmem ξ).2 (congrArg Prod.snd h)
    exact Subtype.ext (squareMap_injective (Prod.ext (by linarith) (by linarith)))
  have he := (hcont.isClosedEmbedding hinj).isEmbedding.toHomeomorph
  exact ⟨((Homeomorph.setCongr (by rw [← image_eq_range])).trans he.symm)⟩

/-- The squares of the chain are the squares whose points lie in the rectangle. -/
theorem apply_eq_one_iff (r : EmptyRectB n) {f : AngleTorus → ℤ}
    (hf : ∀ a b, ∀ q ∈ openSquare n a b, f q = r.rect.chain (a, b)) {q : AngleTorus}
    (hq : q ∈ offCurves (range ∘ horizontal n) (range ∘ vertical n)) :
    f q = 1 ↔ q ∈ rectPoint r '' closedBall 0 1 := by
  have hn : n ≠ 0 := fun e => (e ▸ r.rect.left).elim0
  obtain ⟨i, j, hij⟩ := exists_mem_openSquare hn hq
  rw [hf i j q hij, range_rectPoint_eq]
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hij
  have hchain : r.rect.chain (i, j) = 1 ↔
      InArc r.rect.left r.rect.right i ∧ InArc r.rect.bottom r.rect.top j := by
    rw [_root_.Grid.RectB.chain]
    split_ifs with h <;> simp [h]
  rw [hchain]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨t, ht, hte⟩ := exists_mem_Icc_of_inArc hn h1 (Ioo_subset_Icc_self hx)
    obtain ⟨t', ht', hte'⟩ := exists_mem_Icc_of_inArc hn h2 (Ioo_subset_Icc_self hy)
    exact ⟨(t, t'), ⟨ht, ht'⟩, Prod.ext hte hte'⟩
  · rintro ⟨⟨t, t'⟩, ⟨ht, ht'⟩, he⟩
    exact ⟨inArc_of_gridAngle_eq hn r.rect.left_ne_right hx ht (congrArg Prod.fst he).symm,
      inArc_of_gridAngle_eq hn r.rect.bottom_ne_top hy ht' (congrArg Prod.snd he).symm⟩

/-- An interval is the closure of its points off the integers. -/
theorem Icc_subset_closure_sdiff_int {a b : ℝ} (hab : a < b) :
    Icc a b ⊆ closure (Icc a b \ range ((↑) : ℤ → ℝ)) := by
  have hd : Dense (range ((↑) : ℤ → ℝ))ᶜ := (countable_range _).dense_compl ℝ
  have h : Ioo a b ⊆ closure (Icc a b \ range ((↑) : ℤ → ℝ)) :=
    (hd.open_subset_closure_inter isOpen_Ioo).trans (closure_mono fun t ht =>
      ⟨Ioo_subset_Icc_self ht.1, ht.2⟩)
  exact (closure_Ioo hab.ne).symm.trans_subset (closure_minimal h isClosed_closure)

/-- **The closure of the squares of the chain is the rectangle.** -/
theorem closure_setOf_eq_one (r : EmptyRectB n) {f : AngleTorus → ℤ}
    (hf : ∀ a b, ∀ q ∈ openSquare n a b, f q = r.rect.chain (a, b)) :
    closure {q ∈ offCurves (range ∘ horizontal n) (range ∘ vertical n) | f q = 1} =
      rectPoint r '' closedBall 0 1 := by
  have hn : n ≠ 0 := fun e => (e ▸ r.rect.left).elim0
  have hs := (stepCount_pos_lt r.rect.left_ne_right).1
  have ht := (stepCount_pos_lt r.rect.bottom_ne_top).1
  refine subset_antisymm (closure_minimal (fun q hq => (apply_eq_one_iff r hf hq.1).1 hq.2) ?_) ?_
  · rw [range_rectPoint_eq]
    exact ((isCompact_Icc.prod isCompact_Icc).image continuous_gridPoint).isClosed
  · rw [range_rectPoint_eq]
    refine (image_mono (prod_mono
      (Icc_subset_closure_sdiff_int (lt_add_of_pos_right _ (Nat.cast_pos.2 hs)))
      (Icc_subset_closure_sdiff_int (lt_add_of_pos_right _ (Nat.cast_pos.2 ht))))).trans ?_
    rw [← closure_prod_eq]
    refine (image_closure_subset_closure_image continuous_gridPoint).trans (closure_mono ?_)
    rintro _ ⟨⟨x, y⟩, ⟨⟨hx, hx'⟩, hy, hy'⟩, rfl⟩
    have hne : ∀ {u : ℝ}, u ∉ range ((↑) : ℤ → ℝ) → ∀ k : Fin n,
        gridAngle n u ≠ gridAngle n ((k : ℕ) : ℝ) := by
      intro u hu k h
      obtain ⟨m, hm⟩ := (gridAngle_eq_iff hn).1 h
      exact hu ⟨(k : ℕ) + m * n, by push_cast; linarith⟩
    have hoff : gridPoint n (x, y) ∈ offCurves (range ∘ horizontal n) (range ∘ vertical n) := by
      rintro (h | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
      · exact hne hy' k (mem_range_horizontal.1 hk)
      · exact hne hx' k (mem_range_vertical.1 hk)
    exact ⟨hoff, (apply_eq_one_iff r hf hoff).2
      (range_rectPoint_eq r ▸ ⟨(x, y), ⟨hx, hy⟩, rfl⟩)⟩

/-- The cell sum of the chain of a rectangle at a lattice point is a product over the two
coordinates. -/
theorem cellSum_chain (r : EmptyRectB n) (i j : Fin n) :
    cellSum r.rect.chain i j =
      (arcInd r.rect.left r.rect.right i + arcInd r.rect.left r.rect.right (prevCircle i)) *
        (arcInd r.rect.bottom r.rect.top j + arcInd r.rect.bottom r.rect.top (prevCircle j)) := by
  simp only [cellSum, _root_.Grid.RectB.chain_apply]
  ring

/-- The cell sum of the chain of a rectangle is one exactly at its four corners and is never
three. -/
theorem cellSum_chain_eq_one_iff (r : EmptyRectB n) (i j : Fin n) :
    (cellSum r.rect.chain i j = 1 ↔
      (i = r.rect.left ∨ i = r.rect.right) ∧ (j = r.rect.bottom ∨ j = r.rect.top)) ∧
      cellSum r.rect.chain i j ≠ 3 := by
  have key : ∀ {a b : Fin n}, a ≠ b → ∀ k,
      ((k = a ∨ k = b) ∧ arcInd a b k + arcInd a b (prevCircle k) = 1) ∨
        (¬ (k = a ∨ k = b) ∧ (arcInd a b k + arcInd a b (prevCircle k) = 0 ∨
          arcInd a b k + arcInd a b (prevCircle k) = 2)) := by
    intro a b hab k
    by_cases hk : k = a ∨ k = b
    · exact Or.inl ⟨hk, arcInd_add_arcInd_prevCircle_end hab hk⟩
    · have hk' := hk
      push Not at hk'
      refine Or.inr ⟨hk, ?_⟩
      rw [arcInd_add_arcInd_prevCircle hk'.1 hk'.2]
      split_ifs <;> simp
  rw [cellSum_chain]
  rcases key r.rect.left_ne_right i with ⟨hi, e⟩ | ⟨hi, e | e⟩ <;>
    rcases key r.rect.bottom_ne_top j with ⟨hj, e'⟩ | ⟨hj, e' | e'⟩ <;>
    simp [hi, hj, e, e']

/-- No point of the two states of an empty rectangle has all four squares around it in the
rectangle. -/
theorem cellSum_chain_ne_four (r : EmptyRectB n) (i : Fin n) :
    cellSum r.rect.chain i (r.src i) ≠ 4 ∧ cellSum r.rect.chain i (r.tgt i) ≠ 4 := by
  have hsum := pointSum_chain r
  have hnn : ∀ k j, 0 ≤ cellSum r.rect.chain k j := fun k j => by
    rcases _root_.Grid.RectB.chain_eq_zero_or_eq_one r.rect (k, j) with h1 | h1 <;>
    rcases _root_.Grid.RectB.chain_eq_zero_or_eq_one r.rect (prevCircle k, j) with h2 | h2 <;>
    rcases _root_.Grid.RectB.chain_eq_zero_or_eq_one r.rect (k, prevCircle j) with h3 | h3 <;>
    rcases _root_.Grid.RectB.chain_eq_zero_or_eq_one r.rect (prevCircle k, prevCircle j) with
      h4 | h4 <;>
    simp [cellSum, h1, h2, h3, h4]
  have hle : ∀ x : State n, cellSum r.rect.chain i (x i) ≤ pointSum r.rect.chain x := fun x =>
    Finset.single_le_sum (f := fun k => cellSum r.rect.chain k (x k)) (fun k _ => hnn k (x k))
      (Finset.mem_univ i)
  have hs : 1 ≤ pointSum r.rect.chain r.src := by
    refine le_of_eq_of_le ?_ (Finset.single_le_sum
      (f := fun k => cellSum r.rect.chain k (r.src k)) (fun k _ => hnn k (r.src k))
      (Finset.mem_univ r.rect.left))
    exact ((cellSum_chain_eq_one_iff r _ _).1.2 ⟨Or.inl rfl, Or.inl r.src_left⟩).symm
  have ht : 1 ≤ pointSum r.rect.chain r.tgt := by
    refine le_of_eq_of_le ?_ (Finset.single_le_sum
      (f := fun k => cellSum r.rect.chain k (r.tgt k)) (fun k _ => hnn k (r.tgt k))
      (Finset.mem_univ r.rect.left))
    exact ((cellSum_chain_eq_one_iff r _ _).1.2 ⟨Or.inl rfl, Or.inr r.tgt_left⟩).symm
  have := hle r.src
  have := hle r.tgt
  omega

/-- **The domain of an empty rectangle is an empty embedded square.** -/
theorem isEmptyPolygon_of_cellValue_eq_chain (r : EmptyRectB n)
    {φ : WhitneyClass (torus (range ∘ horizontal n)) (torus (range ∘ vertical n))
      (SymmetricProductSpace.mk (stateTuple n r.src))
      (SymmetricProductSpace.mk (stateTuple n r.tgt))}
    {f : AngleTorus → ℤ} (hf : IsDomain (range ∘ horizontal n) (range ∘ vertical n) φ f)
    (hval : cellValue n f = r.rect.chain) :
    IsPolygonDomain (range ∘ horizontal n) (range ∘ vertical n) 2
      (SymmetricProductSpace.mk (stateTuple n r.src))
      (SymmetricProductSpace.mk (stateTuple n r.tgt)) f := by
  have hn : n ≠ 0 := fun e => (e ▸ r.rect.left).elim0
  have hn2 : 2 ≤ n := by
    have := stepCount_pos_lt r.rect.left_ne_right
    omega
  have hsq : ∀ a b, ∀ q ∈ openSquare n a b, f q = r.rect.chain (a, b) := fun a b q hq =>
    hval ▸ eq_cellValue_of_isDomain hf a b q hq
  have hK := closure_setOf_eq_one r hsq
  have hmeas : ∀ i j : Fin n, pointMeasureAt (range ∘ horizontal n) (range ∘ vertical n) f
      (gridPoint n ((i : ℝ), (j : ℝ))) = (cellSum r.rect.chain i j : ℚ) / 4 := fun i j =>
    hval ▸ pointMeasureAt_gridPoint hn2 (eq_cellValue_of_isDomain hf) i j
  refine ⟨⟨φ, hf⟩, fun q hq => ?_, ?_, ?_, fun p hp => ?_, fun p hp hint => ?_⟩
  · obtain ⟨i, j, hij⟩ := exists_mem_openSquare hn hq
    rw [hsq i j q hij]
    exact _root_.Grid.RectB.chain_eq_zero_or_eq_one r.rect (i, j)
  · rw [hK]
    exact nonempty_rectPoint_image_homeomorph r
  · have hset : {p | IsCrossing (range ∘ horizontal n) (range ∘ vertical n) p ∧
        pointMeasureAt (range ∘ horizontal n) (range ∘ vertical n) f p = 1 / 4} =
        (fun a : Fin n × Fin n => gridPoint n ((a.1 : ℝ), (a.2 : ℝ))) ''
          ↑(({r.rect.left, r.rect.right} : Finset (Fin n)) ×ˢ
            ({r.rect.bottom, r.rect.top} : Finset (Fin n))) := by
      ext p
      constructor
      · rintro ⟨hc, hm⟩
        obtain ⟨i, j, rfl⟩ := isCrossing_iff.1 hc
        rw [hmeas, div_eq_div_iff (by norm_num) (by norm_num), one_mul] at hm
        refine ⟨(i, j), ?_, rfl⟩
        have := (cellSum_chain_eq_one_iff r i j).1.1
          (by exact_mod_cast (by linarith : (cellSum r.rect.chain i j : ℚ) = 1))
        simpa using this
      · rintro ⟨⟨i, j⟩, ha, rfl⟩
        refine ⟨isCrossing_iff.2 ⟨i, j, rfl⟩, ?_⟩
        rw [hmeas, (cellSum_chain_eq_one_iff r i j).1.2 (by simpa using ha)]
        norm_num
    rw [hset, InjOn.encard_image, encard_coe_eq_coe_finsetCard, Finset.card_product,
      Finset.card_pair r.rect.left_ne_right, Finset.card_pair r.rect.bottom_ne_top]
    intro a _ b _ h
    exact Prod.ext (gridPoint_natCast_inj h).1 (gridPoint_natCast_inj h).2
  · obtain ⟨i, j, rfl⟩ := isCrossing_iff.1 hp
    rw [hmeas]
    intro h
    have h3 : (cellSum r.rect.chain i j : ℚ) = 3 := by linarith
    exact (cellSum_chain_eq_one_iff r i j).2 (by exact_mod_cast h3)
  · have key : ∀ x : State n, (∀ i, cellSum r.rect.chain i (x i) ≠ 4) →
        p ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk (stateTuple n x)) → False := by
      intro x hx hmem
      rw [SymmetricProductSpace.points_mk] at hmem
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 hmem)
      refine hx i ?_
      have hone : ∀ e, r.rect.chain (sideSquare i (x i) e) = 1 := by
        intro e
        set Q := openSquare n (sideSquare i (x i) e).1 (sideSquare i (x i) e).2 with hQ
        obtain ⟨q, hqi, hqQ⟩ := mem_closure_iff.1
          (gridPoint_mem_closure_sideSquare hn i (x i) e) _ isOpen_interior hint
        obtain ⟨q', hq'Q, hq'⟩ := mem_closure_iff.1 (interior_subset hqi) Q
          (isOpen_openSquare hn _ _) hqQ
        rw [← hsq _ _ q' hq'Q]
        exact hq'.2
      rw [← sum_sideSquare, Finset.sum_congr rfl fun e _ => hone e]
      rfl
    rcases hp with hp | hp
    · exact key r.src (fun i => (cellSum_chain_ne_four r i).1) hp
    · exact key r.tgt (fun i => (cellSum_chain_ne_four r i).2) hp

end FloerAnalysis.Grid
