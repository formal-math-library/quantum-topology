import Canon.Lemmas.DefectTQFT.Gray.Cells.Cell
import Canon.Lemmas.DefectTQFT.Gray.Cells.SquareMap
import Canon.Lemmas.DefectTQFT.Gray.Frame.Keeps
import Canon.Lemmas.DefectTQFT.Gray.Frame.Movie

/-!
# Movies with a sphere on the boundary

A movie of lanes with the sphere of two diagrams on the boundary, whose height is steady on the
two walls of the middle axis, is the product on the lower diagram with the top turned by a map of
diagrams: a frame map carries it to the movie that stands still.

## Main results

* `DefectTQFT.exists_turn_of_movie`.
* `DefectTQFT.DualPresentation.isCell_of_movie`.
-/

open Set CategoryTheory

noncomputable section

universe u

namespace DefectTQFT

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  {f g : SurfaceWord A.data a b} {X X' : FoldedSequence f g}

/-- An increasing change of heights that puts the lanes between two further ones, with the walls
on these. -/
theorem exists_laneShift (n : ℕ) :
    ∃ φ : ℝ → ℝ, IsPiecewiseAffine φ ∧ StrictMono φ ∧ Function.Surjective φ ∧ φ (-(1 / 2)) = 1 ∧
      φ (2 * n + 3 / 2) = 2 * ((n + 2 : ℕ) : ℝ) ∧
      ∀ u ∈ Icc (0 : ℝ) (2 * n + 1), φ u = u + 2 := by
  refine ⟨fun u => u + 2 + max (-(1 / 2)) (min 0 u) + max 0 (min (1 / 2) (u - (2 * n + 1))),
    ((IsPiecewiseAffine.id.add (IsPiecewiseAffine.const 2)).add ((IsPiecewiseAffine.const _).max
      ((IsPiecewiseAffine.const 0).min IsPiecewiseAffine.id))).add ((IsPiecewiseAffine.const 0).max
      ((IsPiecewiseAffine.const _).min (IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const _)))),
    fun u v h => ?_, fun w => ?_, ?_, ?_, fun u hu => ?_⟩
  · exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le (by linarith)
      (max_le_max le_rfl (min_le_min le_rfl h.le))) (max_le_max le_rfl (min_le_min le_rfl
        (by linarith)))
  · refine mem_range_of_exists_le_of_exists_ge (by fun_prop) ⟨w - 5 / 2, ?_⟩ ⟨w - 3 / 2, ?_⟩
    · have h₁ : max (-(1 / 2) : ℝ) (min 0 (w - 5 / 2)) ≤ 0 :=
        max_le (by norm_num) (min_le_left _ _)
      have h₂ : max (0 : ℝ) (min (1 / 2) (w - 5 / 2 - (2 * n + 1))) ≤ 1 / 2 :=
        max_le (by norm_num) (min_le_left _ _)
      linarith
    · have h₁ : -(1 / 2) ≤ max (-(1 / 2) : ℝ) (min 0 (w - 3 / 2)) := le_max_left _ _
      have h₂ : 0 ≤ max (0 : ℝ) (min (1 / 2) (w - 3 / 2 - (2 * n + 1))) := le_max_left _ _
      linarith
  · have : (0 : ℝ) ≤ n := n.cast_nonneg
    norm_num
    linarith
  · have : (0 : ℝ) ≤ n := n.cast_nonneg
    show (_ : ℝ) + max (-(1 / 2)) _ + max 0 _ = _
    rw [min_eq_left (by linarith), max_eq_right (by norm_num), min_eq_left (by linarith),
      max_eq_right (by norm_num)]
    push_cast
    ring
  · show (_ : ℝ) + max (-(1 / 2)) _ + max 0 _ = _
    rw [min_eq_left hu.1, max_eq_right (by norm_num : (-(1 / 2) : ℝ) ≤ 0),
      max_eq_left ((min_le_right _ _).trans (by linarith [hu.2]))]
    ring

variable {n : ℕ} {h : ℝ × ℝ × ℝ → ℝ} {E : ℕ → ℝ × ℝ → ℝ} {P : ℕ → (Fin 3 → ℝ) → Mark D.Label}
  {ω : ℕ → ℝ → ℝ}

/-- A movie with the sphere of two diagrams on the boundary, with a height steady on the walls of
the middle axis, is the product on the lower diagram with the top turned. -/
theorem exists_turn_of_movie (hM : IsMovie n h E)
    (hP : ∀ l ≤ n, ∀ x v w, x ≤ 0 ∨ 1 ≤ x → (P l ![x, v, w]).stratum.1 = 3)
    (hends : ∀ l ≤ n, ∀ x v v' w, x ≤ 0 ∨ 1 ≤ x → P l ![x, v, w] = P l ![x, v', w])
    (hwall : ∀ x y z z', y = 0 ∨ y = 1 → h (x, y, z) = h (x, y, z'))
    (hν : EqOn (movieMark n P ω h E) (sphereMark FoldedLabel.glyph X X') cubeBoundary)
    (hX : IsTame univ (productMark FoldedLabel.glyph X) (fun _ => []) 0)
    (hX' : IsTame univ (productMark FoldedLabel.glyph X') (fun _ => []) 0) :
    ∃ (T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) (τ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), IsDiagramMap τ X' X ∧
      KeepsMarks T (Icc 0 1) (movieMark n P ω h E) (productMark FoldedLabel.glyph X) ∧
      T '' Icc 0 1 = Icc 0 1 ∧
      ∀ p ∈ cubeBoundary, T p = turnFace true τ (turnFace false (Homeomorph.refl (ℝ × ℝ)) p) := by
  -- the lanes between two further ones
  obtain ⟨φ, hφ, hφm, hφs, φ0, φ1, φlane⟩ := exists_laneShift n
  let c : ℕ → ℝ × ℝ → ℝ := fun l p => fibreInverse (fun w => E l (w.1, 0)) (E l p, p.2)
  let e : ℕ → ℝ × ℝ → ℝ := fun l => if l = 0 ∨ l = n + 2 then Prod.fst else c (l - 1)
  have hcE : ∀ l ≤ n, ∀ y z, E l (c l (y, z), 0) = E l (y, z) := fun l hl y z =>
    apply_fibreInverse (f := fun w : ℝ × ℝ => E l (w.1, 0))
      (fun _ => hM.clock_surjective hl 0) _ _
  have hc : ∀ l ≤ n, IsPiecewiseAffine (c l) ∧ (∀ z, StrictMono fun y => c l (y, z)) ∧
      (∀ z y, y ≤ 0 ∨ 1 ≤ y → c l (y, z) = y) ∧ ∀ y, c l (y, 0) = y := fun l hl => by
    have hinj := (hM.clock_mono l hl 0).injective
    refine ⟨(isPiecewiseAffine_fibreInverse ((hM.clock l hl).comp (IsPiecewiseAffine.fst.prodMk
      (IsPiecewiseAffine.const 0))) (fun _ => hM.clock_mono l hl 0)
      fun _ => hM.clock_surjective hl 0).comp ((hM.clock l hl).prodMk IsPiecewiseAffine.snd),
      fun z y y' hy => ?_, fun z y hy => hinj ?_, fun y => hinj ?_⟩
    · refine ((hM.clock_mono l hl 0).lt_iff_lt).1 ?_
      show E l (c l (y, z), 0) < E l (c l (y', z), 0)
      rw [hcE l hl, hcE l hl]
      exact hM.clock_mono l hl z hy
    · show E l (c l (y, z), 0) = E l (y, 0)
      rcases hy with hy | hy
      · rw [hcE l hl, hM.clock_le l hl z y hy, hM.clock_le l hl 0 y hy]
      · rw [hcE l hl, hM.clock_ge l hl z y hy, hM.clock_ge l hl 0 y hy]
    · exact hcE l hl y 0
  have he : ∀ l ≤ n + 2, IsPiecewiseAffine (e l) ∧ (∀ z, StrictMono fun y => e l (y, z)) ∧
      (∀ z y, y ≤ 0 ∨ 1 ≤ y → e l (y, z) = y) ∧ ∀ y, e l (y, 0) = y := fun l hl => by
    by_cases hl' : l = 0 ∨ l = n + 2
    · simp only [e, if_pos hl']
      exact ⟨IsPiecewiseAffine.fst, fun _ => strictMono_id, fun _ _ _ => trivial, fun _ => trivial⟩
    · simp only [e, if_neg hl']
      exact hc (l - 1) (by omega)
  set α : ℝ × ℝ × ℝ → ℝ := fun p => φ (h p) with hαdef
  set α₀ : ℝ × ℝ × ℝ → ℝ := fun p => φ (h (p.1, p.2.1, 0)) with hα₀def
  have hαm : ∀ y z, StrictMono fun x => α (x, y, z) := fun y z => hφm.comp (hM.height_mono y z)
  have hα₀m : ∀ y z, StrictMono fun x => α₀ (x, y, z) := fun y z =>
    hφm.comp (hM.height_mono y 0)
  obtain ⟨T, B, hT, hT', hTq, hBm, hB₀, hB₁, hBl, hBc, -⟩ := exists_frameMap.{0} (a := α) (a' := α₀)
    (hφ.comp hM.height) (hφ.comp (hM.height.comp (IsPiecewiseAffine.fst.prodMk
      ((IsPiecewiseAffine.fst.comp IsPiecewiseAffine.snd).prodMk (IsPiecewiseAffine.const 0)))))
    hαm hα₀m (fun y z => hφs.comp (hM.height_surjective y z))
    (fun y z => hφs.comp (hM.height_surjective y 0)) (c := id) IsPiecewiseAffine.id strictMono_id
    Function.surjective_id zero_le_one (d₀ := 0) (d₁ := 0) (fun l hl => (he l hl).1)
    (fun l hl => (he l hl).2.1) (fun l hl z y hy => by rw [(he l hl).2.2.1 z y (.inl hy), add_zero])
    fun l hl z y hy => by rw [(he l hl).2.2.1 z y (.inr hy), add_zero]
  have hlev : ∀ q, T q 2 = q 2 := fun q => (hTq q).2.2
  have hh : ∀ q, h (T q 0, T q 1, 0) = h (q 0, q 1, q 2) := fun q => hφm.injective (hTq q).1
  -- the points that stay
  have stay₁ : ∀ q : Fin 3 → ℝ, q 2 = 0 → T q = q := fun q hq => by
    have h1 : T q 1 = q 1 := by
      rw [(hTq q).2.1, hq]
      exact hBc _ _ _ (fun l hl => (he l hl).2.2.2 _) _
    have h0 : T q 0 = q 0 := (hM.height_mono (q 1) 0).injective (by
      simpa [h1, hq] using hh q)
    funext i
    fin_cases i
    exacts [h0, h1, hlev q]
  have stay₂ : ∀ q : Fin 3 → ℝ, (q 0 = 0 ∨ q 0 = 1) ∨ q 1 = 0 ∨ q 1 = 1 → T q = q := fun q hq => by
    have h1 : T q 1 = q 1 := by
      rw [(hTq q).2.1]
      rcases hq with (hq | hq) | hq | hq
      · rw [hBl 0 (Nat.zero_le _) _ (by
          simp only [hαdef, hq, hM.height_le _ _ 0 le_rfl, zero_sub, φ0]; norm_num)]
        simp [e]
      · rw [hBl (n + 2) le_rfl _ (by
          simp only [hαdef, hq, hM.height_ge _ _ 1 le_rfl]
          rw [show (1 : ℝ) + (2 * n + 1 / 2) = 2 * n + 3 / 2 by ring, φ1]
          constructor <;> linarith)]
        simp [e]
      · rw [hq, hB₀ _ _ _ le_rfl, add_zero]
      · rw [hq, hB₁ _ _ _ le_rfl, add_zero]
    have h0 : T q 0 = q 0 := (hM.height_mono (q 1) 0).injective (by
      show h (T q 0, q 1, 0) = h (q 0, q 1, 0)
      conv_lhs => rw [← h1]
      rw [hh q]
      rcases hq with (hq | hq) | hq
      · rw [hq, hM.height_le _ _ 0 le_rfl, hM.height_le _ _ 0 le_rfl]
      · rw [hq, hM.height_ge _ _ 1 le_rfl, hM.height_ge _ _ 1 le_rfl]
      · exact hwall _ _ _ _ hq)
    funext i
    fin_cases i
    exacts [h0, h1, hlev q]
  have hbox : T '' Icc 0 1 = Icc 0 1 := by
    have := image_box_of_frameMap (y₀ := 0) (y₁ := 1) (d₀ := 0) (d₁ := 0) (z₀ := 0) (z₁ := 1)
      hαm hα₀m strictMono_id hTq hBm (fun u z => hB₀ u z 0 le_rfl)
      (fun u z => hB₁ u z 1 le_rfl) (x₀ := 0) (x₁ := 1) (x₀' := 0) (x₁' := 1)
      (U₀ := φ (-(1 / 2))) (U₁ := φ (2 * n + 3 / 2))
      (fun y z => ⟨congrArg φ (by rw [hM.height_le y z 0 le_rfl]; ring),
        congrArg φ (by rw [hM.height_le y 0 0 le_rfl]; ring)⟩)
      (fun y z => ⟨congrArg φ (by rw [hM.height_ge y z 1 le_rfl]; ring),
        congrArg φ (by rw [hM.height_ge y 0 1 le_rfl]; ring)⟩)
    have e₀ : (![0, 0, 0] : Fin 3 → ℝ) = 0 := funext fun i => by fin_cases i <;> rfl
    have e₁ : (![1, 1, 1] : Fin 3 → ℝ) = 1 := funext fun i => by fin_cases i <;> rfl
    simpa [e₀, e₁] using this
  have hmem : ∀ q, T q ∈ Icc (0 : Fin 3 → ℝ) 1 ↔ q ∈ Icc (0 : Fin 3 → ℝ) 1 := fun q => by
    conv_lhs => rw [← hbox]
    exact T.injective.mem_set_image
  -- the marks
  have bottom : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      movieMark n P ω h E ![x, y, 0] = X.drawing FoldedLabel.glyph x y ∧
        movieMark n P ω h E ![x, y, 1] = X'.drawing FoldedLabel.glyph x y := fun x y hx hy => by
    have hb : ∀ z : ℝ, z = 0 ∨ z = 1 → (![x, y, z] : Fin 3 → ℝ) ∈ cubeBoundary := fun z hz =>
      ⟨fun i => by fin_cases i <;> rcases hz with rfl | rfl <;> simp [hx.1, hx.2, hy.1, hy.2],
        2, by simpa using hz⟩
    rw [hν (hb 0 (.inl rfl)), hν (hb 1 (.inr rfl))]
    simp [sphereMark]
  have keep : ∀ q ∈ Icc (0 : Fin 3 → ℝ) 1,
      productMark FoldedLabel.glyph X (T q) = movieMark n P ω h E q := fun q hq => by
    have hm := (hmem q).2 hq
    show X.drawing FoldedLabel.glyph (T q 0) (T q 1) = _
    rw [← (bottom _ _ ⟨hm.1 0, hm.2 0⟩ ⟨hm.1 1, hm.2 1⟩).1]
    simp only [movieMark, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show h (T q 0, T q 1, (![T q 0, T q 1, 0] : Fin 3 → ℝ) 2) = h (q 0, q 1, q 2) from hh q]
    refine isSlice_laneMark hends _ _ _ _ fun l hl hu => congrArg (ω l) ?_
    show E l (T q 1, 0) = E l (q 1, q 2)
    have h1 : T q 1 = c l (q 1, q 2) := by
      rw [(hTq q).2.1, hBl (l + 1) (by omega) _ (by
        simp only [hαdef]
        rw [φlane _ ⟨le_trans (by positivity) hu.1, le_trans hu.2 (by
          have : (l : ℝ) ≤ n := Nat.cast_le.2 hl
          linarith)⟩]
        push_cast
        constructor <;> linarith [hu.1, hu.2])]
      simp only [e]
      rw [if_neg (by omega), Nat.add_sub_cancel]
    rw [h1, hcE l hl]
  have lanes : ∀ q, (movieMark n P ω h E q).stratum.1 = 2 →
      ∃ l ≤ n + 2, α (q 0, q 1, q 2) ∈ Icc (2 * (l : ℝ)) (2 * l + 1) := fun q hq => by
    obtain ⟨l, hl, hu⟩ : ∃ l ≤ n, h (q 0, q 1, q 2) ∈ Icc (2 * (l : ℝ)) (2 * l + 1) := by
      by_contra hn
      simp only [not_exists, not_and] at hn
      rw [show (movieMark n P ω h E q).stratum.1 = 3 from stratum_laneMark_of_gap hP hn _ _] at hq
      exact absurd hq (by decide)
    refine ⟨l + 1, by omega, ?_⟩
    simp only [hαdef]
    rw [φlane _ ⟨le_trans (by positivity) hu.1, le_trans hu.2 (by
      have : (l : ℝ) ≤ n := Nat.cast_le.2 hl
      linarith)⟩]
    push_cast
    constructor <;> linarith [hu.1, hu.2]
  have kT : KeepsMarks T (Icc 0 1) (movieMark n P ω h E) (productMark FoldedLabel.glyph X) :=
    keepsMarks_frameMap hT hT' (hφ.comp hM.height).continuous hαm hα₀m strictMono_id hTq hB₁ hBl
      (fun l hl => (he l hl).2.1) keep fun q _ hq => lanes q hq
  -- the map at the top
  have hlev' : ∀ q, T.symm q 2 = q 2 := fun q => by
    conv_rhs => rw [← T.apply_symm_apply q, hlev]
  have top : ∀ (S : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) (q : Fin 3 → ℝ), (∀ r, S r 2 = r 2) →
      q 2 = 1 → S.symm ![S q 0, S q 1, 1] = q := fun S q hS hq => by
    rw [show (![S q 0, S q 1, 1] : Fin 3 → ℝ) = S q from funext fun i => by
      fin_cases i <;> simp [hS q, hq], S.symm_apply_apply]
  let ψ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun p => (T ![p.1, p.2, 1] 0, T ![p.1, p.2, 1] 1)
      invFun := fun p => (T.symm ![p.1, p.2, 1] 0, T.symm ![p.1, p.2, 1] 1)
      left_inv := fun p => by simp [top T ![p.1, p.2, 1] hlev rfl]
      right_inv := fun p => by
        have := top T.symm ![p.1, p.2, 1] hlev' rfl
        simp only [Homeomorph.symm_symm] at this
        simp [this]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have paTop : IsPiecewiseAffine fun p : ℝ × ℝ => ![p.1, p.2, 1] :=
    IsPiecewiseAffine.pi fun i => by
      fin_cases i
      exacts [IsPiecewiseAffine.fst, IsPiecewiseAffine.snd, IsPiecewiseAffine.const 1]
  have hψ : IsPiecewiseAffine ψ := ((hT.comp paTop).apply 0).prodMk ((hT.comp paTop).apply 1)
  have hψ' : IsPiecewiseAffine ψ.symm :=
    ((hT'.comp paTop).apply 0).prodMk ((hT'.comp paTop).apply 1)
  have hψq : ∀ p : ℝ × ℝ, T ![p.1, p.2, 1] = ![(ψ p).1, (ψ p).2, 1] := fun p => funext fun i => by
    fin_cases i
    exacts [rfl, rfl, hlev _]
  obtain ⟨τ, hτ, hin⟩ := exists_isDiagramMap_of_square (ψ := ψ)
    (fun p => by
      have := hmem ![p.1, p.2, 1]
      rw [hψq] at this
      simp [Pi.le_def, Fin.forall_fin_succ] at this
      simp only [mem_Icc]
      tauto)
    (fun p h₁ h₂ hp => by
      have := stay₂ ![p.1, p.2, 1] (by
        simp only [mem_Ioo, not_and_or, not_lt] at hp
        rcases hp with (hp | hp) | (hp | hp)
        exacts [.inl (.inl (le_antisymm hp h₁.1)), .inl (.inr (le_antisymm h₁.2 hp)),
          .inr (.inl (le_antisymm hp h₂.1)), .inr (.inr (le_antisymm h₂.2 hp))])
      rw [hψq] at this
      exact Prod.ext (congrFun this 0) (congrFun this 1))
    (by
      -- the top map carries the upper diagram to the lower one
      refine keepsMarks_frameMap (a := fun r => α (r.1, r.2.1, 1)) (a' := α₀)
        (B := fun r => B (r.1, r.2.1, 1)) (c := id) (n := n + 2) (b := fun l r => e l (r.1, 1))
        (isPiecewiseAffine_prismMap hψ)
        (by rw [← prismMap_symm]; exact isPiecewiseAffine_prismMap hψ')
        ((hφ.comp hM.height).continuous.comp (by fun_prop)) (fun y _ => hαm y 1) hα₀m strictMono_id
        (fun q => ?_) (fun u _ y hy => hB₁ u 1 y hy) (fun l hl u hu y _ => hBl l hl u hu y 1)
        (fun l hl _ => (he l hl).2.1 1) (fun q hq => ?_) fun q hq hs => ?_
      · have := hTq ![q 0, q 1, 1]
        exact ⟨this.1, this.2.1, rfl⟩
      · have hm : (![q 0, q 1, 1] : Fin 3 → ℝ) ∈ Icc 0 1 := by
          constructor <;> intro i <;> fin_cases i <;> simp [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
        show productMark FoldedLabel.glyph X (T ![q 0, q 1, 1]) = productMark FoldedLabel.glyph X' q
        rw [keep _ hm, (bottom _ _ hq.1 hq.2).2]
        rfl
      · refine lanes ![q 0, q 1, 1] ?_
        rwa [(bottom _ _ hq.1 hq.2).2]) hX hX'
  refine ⟨T, τ, hτ, kT, hbox, fun p hp => ?_⟩
  -- the places on the boundary
  rcases eq_or_ne (p 2) 1 with h1 | h1
  · have e2 : p = ![p 0, p 1, 1] := funext fun i => by fin_cases i <;> simp [h1]
    conv_lhs => rw [e2, hψq (p 0, p 1)]
    rw [← hin (p 0, p 1) (hp.1 0) (hp.1 1)]
    simp [turnFace, h1]
  rcases eq_or_ne (p 2) 0 with h0 | h0
  · rw [stay₁ p h0]
    simp [turnFace, h0]
    funext i; fin_cases i <;> simp [h0]
  rw [stay₂ p (by
    obtain ⟨i, hi⟩ := hp.2
    fin_cases i
    exacts [.inl hi, .inr hi, absurd hi (not_or.2 ⟨h0, h1⟩)])]
  simp [turnFace, h0, h1]

/-- A closed ball pictured by a movie with its sphere on the boundary, with a height steady on
the walls of the middle axis, is a cell. -/
theorem DualPresentation.isCell_of_movie {P' : DualPresentation A}
    {s : DefectObj.empty D ⟶ P'.sphere X X'} (hM : IsMovie n h E)
    (hP : ∀ l ≤ n, ∀ x v w, x ≤ 0 ∨ 1 ≤ x → (P l ![x, v, w]).stratum.1 = 3)
    (hends : ∀ l ≤ n, ∀ x v v' w, x ≤ 0 ∨ 1 ≤ x → P l ![x, v, w] = P l ![x, v', w])
    (hwall : ∀ x y z z', y = 0 ∨ y = 1 → h (x, y, z) = h (x, y, z'))
    (hν : EqOn (movieMark n P ω h E) (sphereMark FoldedLabel.glyph X X') cubeBoundary)
    (hX : IsTame univ (productMark FoldedLabel.glyph X) (fun _ => []) 0)
    (hX' : IsTame univ (productMark FoldedLabel.glyph X') (fun _ => []) 0)
    (hs : IsPicturedHom s (Icc 0 1) (movieMark n P ω h E) (fun _ => 0)
      fun x => ((P'.sphereChart X X').toHomeomorph x).1) : P'.IsCell s := by
  obtain ⟨T, τ, hτ, kT, hbox, hplace⟩ := exists_turn_of_movie hM hP hends hwall hν hX hX'
  obtain ⟨V, hV, hVp⟩ := hs
  refine ⟨τ, IsDiagramMap.refl fun _ _ => rfl, hτ, V, hV, ?_⟩
  rw [show {q : Fin 3 → ℝ | ∀ i, q i ∈ Icc (0 : ℝ) 1} = Icc 0 1 from
    Set.ext fun q => ⟨fun hq => ⟨fun i => (hq i).1, fun i => (hq i).2⟩,
      fun hq i => ⟨hq.1 i, hq.2 i⟩⟩]
  exact (hVp.push kT hbox (IsVolume.mono hX.isVolume (subset_univ _))).congr_places
    (fun x => isEmpty_empty.elim x) fun x => hplace _ ((P'.sphereChart X X').toHomeomorph x).2

end DefectTQFT

end
