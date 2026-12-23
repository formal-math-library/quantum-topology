import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.SaddleEvent

/-!
# The saddle of a handle window over its disc

From any drawing of the first slice of the handle window of a saddle there is a drawing of the
last that shows a saddle of the code over the disc of the window itself.

## Main results

* `Canon.LinkCobordism.IsHandleWindow.exists_isSplice`;
* `Canon.LinkCobordism.IsHandleWindow.exists_isSaddleOver`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism.IsHandleWindow

open LinkHomology

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {L₀ L₁ L K : Link} {T : LinkCobordism L₀ L₁} {t ε r : ℝ} {w : ℝ → ℝ} {h : ℝ × ℝ → ℝ}

/-- The end slices of the handle window of a saddle are a splice over its disc. -/
theorem exists_isSplice (hwin : T.IsHandleWindow t ε r 1 (-1) w h) (hL : T.IsSliceAt (t - ε) L)
    (hK : T.IsSliceAt (t + ε) K) {D E : LinkDiagram} (V : D.Drawing L) (U : E.Drawing K) :
    ∃ e₁ x₁ e₂ x₂ A₁ A₂ B₁ B₂, Link.IsSplice L K (0, 0) r e₁ x₁ e₂ x₂ A₁ A₂ B₁ B₂ := by
  have hε := hwin.eps_pos
  have hεr := hwin.eps_le
  have hr := hwin.radius_pos
  have hlt : t - ε < t + ε := lt_add_of_lt_of_nonneg (sub_lt_self _ hε) hε.le
  have habs : ∀ τ ∈ Icc (t - ε) (t + ε), |τ - t| ≤ ε := fun τ hτ =>
    abs_le.2 ⟨le_sub_iff_add_le'.2 hτ.1, sub_le_iff_le_add'.2 hτ.2⟩
  set O : Set (ℝ × ℝ) := {z | r ^ 2 / 2 < z.1 ^ 2 + z.2 ^ 2}
  have hrest : ∀ τ ∈ Icc (t - ε) (t + ε), ∀ y : R3, (y 0, y 1) ∈ O →
      ((y, τ) ∈ T.carrier ↔ (y, t - ε) ∈ T.carrier) := fun τ hτ y hy =>
    hwin.rest τ (habs τ hτ) y (le_of_lt (show r ^ 2 / 2 < _ from hy))
  have hO : IsOpen O := isOpen_lt continuous_const (by fun_prop)
  have hoff : ∀ z : ℝ × ℝ, z ∉ openRoundDisc (0, 0) r → z ∈ O := fun z hz => by
    simp only [openRoundDisc, mem_ofPred_eq, sub_zero, not_lt] at hz
    show r ^ 2 / 2 < z.1 ^ 2 + z.2 ^ 2
    linarith [sq_pos_of_pos hr]
  -- the slices have the same points and directions outside the disc
  have hdir : ∀ i u k v, L.shadow i u ∉ openRoundDisc (0, 0) r → K.curve k v = L.curve i u →
      ∃ c : ℝ, 0 < c ∧ deriv (L.curve i) u = c • deriv (K.curve k) v := fun i u k v hu he =>
    hL.exists_pos_smul_of_resting hK hlt hO hrest (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le)
      (hoff _ hu) he
  have hdir' : ∀ k v i u, K.shadow k v ∉ openRoundDisc (0, 0) r → L.curve i u = K.curve k v →
      ∃ c : ℝ, 0 < c ∧ deriv (K.curve k) v = c • deriv (L.curve i) u := fun k v i u hu he =>
    hK.exists_pos_smul_of_resting hL hlt hO hrest (right_mem_Icc.2 hlt.le) (left_mem_Icc.2 hlt.le)
      (hoff _ hu) he
  have hsame : L.image \ cylinderOver (openRoundDisc (0, 0) r) =
      K.image \ cylinderOver (openRoundDisc (0, 0) r) := by
    rw [← hL.1, ← hK.1]
    exact (hwin.slice_diff_eq (habs _ (right_mem_Icc.2 hlt.le))).symm
  obtain ⟨A, A', hA, hA', hinA, hdA, hiA, hiA'⟩ := hwin.exists_arcs_before hL
  obtain ⟨B, B', hB, hB', hinB, hdB, hiB, hiB'⟩ := hwin.exists_arcs_after hK
  have hcl : ∀ {M : Link} {p q : R3} {X : Set R3}, M.IsArc p q X → IsClosed X := by
    rintro M p q X ⟨i, s, u, -, -, -, -, rfl, -⟩
    exact (isCompact_Icc.image (M.smooth i).continuous).isClosed
  have hrim : ∀ α β : ℝ, (α = 1 ∨ α = -1) → (β = 1 ∨ β = -1) →
      corner ε r h α β ∉ cylinderOver (openRoundDisc (0, 0) r) := fun α β hα hβ => by
    have h1 : ∀ x : ℝ, x = 1 ∨ x = -1 → x ^ 2 = 1 := by rintro x (rfl | rfl) <;> norm_num
    simp only [cylinderOver, openRoundDisc, corner, mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero, mul_pow, h1 α hα, h1 β hβ, one_mul]
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]
    linarith
  -- no arc of one ends where one of the other begins
  have hno : ∀ {p q e : R3} {X X' Y : Set R3}, L.IsArc e p X → L.image ∩
        cylinderOver (roundDisc (0, 0) r) = X ∪ X' → Disjoint X X' → IsClosed X' →
      K.IsArc p q Y → p ∉ cylinderOver (openRoundDisc (0, 0) r) →
      (∀ y ∈ Y, y ∈ cylinderOver (openRoundDisc (0, 0) r) ∨ y = p ∨ y = q) → False :=
    fun hX hin hd hc hY hp hinY => hX.not_isArc_of_finish V hsame hdir hin.le hc
      (fun hm => Set.disjoint_left.1 hd hX.isRun.left_mem.2 hm) hp hinY hY
  have hno' : ∀ {p q e : R3} {X X' Y : Set R3}, K.IsArc e p X → K.image ∩
        cylinderOver (roundDisc (0, 0) r) = X ∪ X' → Disjoint X X' → IsClosed X' →
      L.IsArc p q Y → p ∉ cylinderOver (openRoundDisc (0, 0) r) →
      (∀ y ∈ Y, y ∈ cylinderOver (openRoundDisc (0, 0) r) ∨ y = p ∨ y = q) → False :=
    fun hX hin hd hc hY hp hinY => hX.not_isArc_of_finish U hsame.symm hdir' hin.le hc
      (fun hm => Set.disjoint_left.1 hd hX.isRun.left_mem.2 hm) hp hinY hY
  have hinA' := hinA.trans (union_comm A A')
  have hinB' := hinB.trans (union_comm B B')
  have swap : ∀ {Y : Set R3} {p q : R3},
      (∀ y ∈ Y, y ∈ cylinderOver (openRoundDisc (0, 0) r) ∨ y = p ∨ y = q) →
      ∀ y ∈ Y, y ∈ cylinderOver (openRoundDisc (0, 0) r) ∨ y = q ∨ y = p :=
    fun h y hy => (h y hy).imp_right Or.symm
  have oP := hrim 1 1 (.inl rfl) (.inl rfl)
  have oP' := hrim (-1) 1 (.inr rfl) (.inl rfl)
  have oQ := hrim 1 (-1) (.inl rfl) (.inr rfl)
  have oQ' := hrim (-1) (-1) (.inr rfl) (.inr rfl)
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · rcases hB' with hB' | hB'
    · exact (hno' hB' hinB' hdB.symm (hcl hB) hA oP' hiA).elim
    rcases hA' with hA' | hA'
    · exact (hno hA' hinA' hdA.symm (hcl hA) hB oQ hiB).elim
    exact ⟨_, _, _, _, A, A', B', B, hsame, hdir, hA, hA', hB', hB, hinA, hinB', hdA, hdB.symm,
      hiA, swap hiA', swap hiB', hiB, ⟨oP', oQ⟩, ⟨oP, oQ'⟩⟩
  · exact (hno hA hinA hdA (hA'.elim hcl hcl) hB oP (swap hiB)).elim
  · exact (hno' hB hinB hdB (hB'.elim hcl hcl) hA oP (swap hiA)).elim
  · rcases hB' with hB' | hB'
    swap
    · exact (hno hA hinA hdA (hA'.elim hcl hcl) hB' oP' (swap hiB')).elim
    rcases hA' with hA' | hA'
    swap
    · exact (hno hA' hinA' hdA.symm (hcl hA) hB' oQ' hiB').elim
    exact ⟨_, _, _, _, A, A', B, B', hsame, hdir, hA, hA', hB, hB', hinA, hinB, hdA, hdB,
      swap hiA, hiA', swap hiB, hiB', ⟨oP, oQ'⟩, ⟨oP', oQ⟩⟩

/-- From any drawing of the first slice of the handle window of a saddle some drawing of the last
shows a saddle over the disc of the window, and the window is swept out by it. -/
theorem exists_isSaddleOver (hwin : T.IsHandleWindow t ε r 1 (-1) w h)
    (hL : T.IsSliceAt (t - ε) L) (hK : T.IsSliceAt (t + ε) K) {D E : LinkDiagram}
    (V : D.Drawing L) (U : E.Drawing K) :
    ∃ (b : D.SaddleBand) (W : (D.saddle b).Drawing K), V.IsSaddleOver W (0, 0) r ∧
      (MovieStep.saddle D b).IsSweptOut T (t - ε) (t + ε) V W := by
  obtain ⟨_, _, _, _, _, _, _, _, hS⟩ := hwin.exists_isSplice hL hK V U
  obtain ⟨b, W, hW⟩ := hS.exists_saddle U.generic V
  obtain ⟨hcr, hag, hold, hnew⟩ := hW
  exact ⟨b, W, ⟨hcr, hag, hold, hnew⟩, (show T.IsSaddlePiece _ _ b V W from
    ⟨⟨hL, hK⟩, (0, 0), r,
      hwin.isHandlePiece one_ne_zero (neg_ne_zero.2 one_ne_zero) L (congrArg (· \ _) hL.1.symm),
      hcr, hag, hold, hnew, fun _ => hwin.not_isLocalExtrOn⟩)⟩

end Canon.LinkCobordism.IsHandleWindow

end
