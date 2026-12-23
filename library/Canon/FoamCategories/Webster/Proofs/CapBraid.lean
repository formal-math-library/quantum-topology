import Canon.FoamCategories.Webster.Proofs.CapRelations

/-!
# The braid relations of crossings above a cap

The diagrams below a cap of crossings above it satisfy the braid relations of Stendhal diagrams
with the red strands of the row above, modulo what is killed below the box. The cases with the red
strand of the gap among the three strands use that strands slide across the box, and for the red
strand in the middle also that a loop under the box is a scalar.

## Main definitions

* `FloerLinks.Webster.Stendhal.braidLeft`, `FloerLinks.Webster.Stendhal.braidRight`: the two
  sides of the relation.

## Main statements

* `FloerLinks.Webster.Stendhal.braid_black_mem`,
  `FloerLinks.Webster.Stendhal.braid_red_middle_mem`,
  `FloerLinks.Webster.Stendhal.braid_red_outer_mem`: the three braid relations.
-/

noncomputable section

namespace FloerLinks.Webster.Stendhal

open Canon Canon.Stendhal

universe u v

open StendhalAlgebra (e x tau)
open FoamCat.Webster (gapSkip gapSkip_val)

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] {P : KLRParameters D k}
  {l : ℕ} {Λ : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {g ν : I →₀ ℕ}
  {R : Set (StendhalAlgebra P (boxLabels Λ j) g)} {s : I → kˣ}
  {w w' w'' : Triple ν l} {a p p' p'' : ℕ} {l₁ l₂ : List (Option I)}

/-- A place with as many red strands on its left as the gap is a place of the box. -/
lemma isGap_of_append {A B : List (Option I)} (hw : w.1 = A ++ B) (hA : redCount A = j)
    (hp : p = A.length) : w.IsGap j p := by
  subst hp
  refine ⟨?_, by rw [hw]; simpa using hA⟩
  have := w.length_eq
  rw [hw] at this
  simp at this
  omega

/-- The gap is the place of its red strand. -/
lemma gapPos_of_append {A B : List (Option I)} (hw : w.1 = A ++ none :: B) (hA : redCount A = j) :
    gapPos j w.1 = A.length :=
  gapPos_eq_of (by rw [hw]; simp) (by rw [hw]; simpa using hA) (.inr (by rw [hw]; simp))

/-- What is killed depends only on the frame. -/
lemma mem_frameKilled_congr {h : w.IsGap j p} {h' : w'.IsGap j p'} (ew : w = w') (ep : p = p')
    {y : StendhalAlgebra P Λ (ν + g)} (hy : y ∈ frameKilled P Λ R h) :
    y ∈ frameKilled P Λ R h' := by
  subst ew ep
  exact hy

/-- Carrying depends only on the frames. -/
lemma Carries.congr_right {h : w.IsGap j p} {h' : w'.IsGap j p'} {h'' : w''.IsGap j p''}
    {f : StendhalAlgebra P Λ (ν + g)} (hf : Carries P Λ R h h' f) (ew : w' = w'') (ep : p' = p'') :
    Carries P Λ R h h'' f := fun y hy => mem_frameKilled_congr ew ep (hf y hy)

/-- The triples after the two sides of a braid relation agree. -/
lemma swap_braid_triple {o₁ o₂ o₃ : Option I} (hw : w.1 = l₁ ++ o₁ :: o₂ :: o₃ :: l₂)
    (ha : a = l₁.length) :
    (w.swap a).1 = l₁ ++ o₂ :: o₁ :: o₃ :: l₂ ∧
      (w.swap (a + 1)).1 = l₁ ++ o₁ :: o₃ :: o₂ :: l₂ ∧
      ((w.swap a).swap (a + 1)).1 = l₁ ++ o₂ :: o₃ :: o₁ :: l₂ ∧
      ((w.swap (a + 1)).swap a).1 = l₁ ++ o₃ :: o₁ :: o₂ :: l₂ ∧
      (((w.swap a).swap (a + 1)).swap a).1 = l₁ ++ o₃ :: o₂ :: o₁ :: l₂ ∧
      (((w.swap (a + 1)).swap a).swap (a + 1)).1 = l₁ ++ o₃ :: o₂ :: o₁ :: l₂ := by
  have h1 : (w.swap a).1 = l₁ ++ o₂ :: o₁ :: o₃ :: l₂ := Triple.swap_val_append hw ha
  have h2 : (w.swap (a + 1)).1 = l₁ ++ o₁ :: o₃ :: o₂ :: l₂ := by
    rw [Triple.swap_val_append (l₁ := l₁ ++ [o₁]) (by simpa using hw) (by simp [ha])]
    simp
  have h3 : ((w.swap a).swap (a + 1)).1 = l₁ ++ o₂ :: o₃ :: o₁ :: l₂ := by
    rw [Triple.swap_val_append (l₁ := l₁ ++ [o₂]) (by simpa using h1) (by simp [ha])]
    simp
  have h4 : ((w.swap (a + 1)).swap a).1 = l₁ ++ o₃ :: o₁ :: o₂ :: l₂ :=
    Triple.swap_val_append h2 ha
  refine ⟨h1, h2, h3, h4, Triple.swap_val_append h3 ha, ?_⟩
  rw [Triple.swap_val_append (l₁ := l₁ ++ [o₃]) (by simpa using h4) (by simp [ha])]
  simp

variable (P Λ g) in
/-- The crossings at `a`, `a + 1`, `a` below the cap. -/
def braidLeft (j : Fin (l + 1)) (s : I → kˣ) (a : ℕ) (w : Triple ν l) :
    StendhalAlgebra P Λ (ν + g) :=
  crossOp P Λ g j s a ((w.swap a).swap (a + 1)) * crossOp P Λ g j s (a + 1) (w.swap a) *
    crossOp P Λ g j s a w

variable (P Λ g) in
/-- The crossings at `a + 1`, `a`, `a + 1` below the cap. -/
def braidRight (j : Fin (l + 1)) (s : I → kˣ) (a : ℕ) (w : Triple ν l) :
    StendhalAlgebra P Λ (ν + g) :=
  crossOp P Λ g j s (a + 1) ((w.swap (a + 1)).swap a) * crossOp P Λ g j s a (w.swap (a + 1)) *
    crossOp P Λ g j s (a + 1) w

/-- The sum of the products of two powers of dots below the cap carries. -/
lemma carries_dot_sum (c c' : ℕ → ℕ) (S : Finset ℕ) (b b' : ℕ) (w : Triple ν l) :
    Carries P Λ R (isGap_gapPos j w) (isGap_gapPos j w)
      (∑ q ∈ S, dotOp P Λ g j b w ^ c q * dotOp P Λ g j b' w ^ c' q) :=
  carries_sum _ fun _ _ => (carries_dotOp_pow b w _).mul (carries_dotOp_pow b' w _)

/-- Three strands on one side of the box satisfy the relation that those below satisfy. -/
theorem braid_side_sub_mem (hR : HasBlackEdges R) {o₁ o₂ o₃ : Option I}
    (hw : w.1 = l₁ ++ o₁ :: o₂ :: o₃ :: l₂) (ha : a = l₁.length) {c : ℕ}
    (hc : (a + 2 < gapPos j w.1 ∧ c = a) ∨
      (gapPos j w.1 < a ∧ c = a + (KLR.size g + 2)))
    {C : StendhalAlgebra P Λ (ν + g)}
    (hC : Carries P Λ R (isGap_gapPos j w)
      (isGap_gapPos j (((w.swap a).swap (a + 1)).swap a)) C)
    (H : ∀ z, (tau P Λ (ν + g) c * tau P Λ (ν + g) (c + 1) * tau P Λ (ν + g) c -
        tau P Λ (ν + g) (c + 1) * tau P Λ (ν + g) c * tau P Λ (ν + g) (c + 1)) *
          e P Λ (insertBox w (gapPos j w.1) z) = C * e P Λ (insertBox w (gapPos j w.1) z)) :
    braidLeft P Λ g j s a w - braidRight P Λ g j s a w - C ∈
      capKilled P Λ R (((w.swap a).swap (a + 1)).swap a) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := swap_braid_triple hw ha
  have et : ((w.swap (a + 1)).swap a).swap (a + 1) = ((w.swap a).swap (a + 1)).swap a :=
    Triple.ext (h6.trans h5.symm)
  have cL : Carries P Λ R (isGap_gapPos j w) (isGap_gapPos j (((w.swap a).swap (a + 1)).swap a))
      (braidLeft P Λ g j s a w) :=
    ((carries_crossOp hR a _).mul (carries_crossOp hR (a + 1) _)).mul (carries_crossOp hR a w)
  have cR : Carries P Λ R (isGap_gapPos j w) (isGap_gapPos j (((w.swap a).swap (a + 1)).swap a))
      (braidRight P Λ g j s a w) :=
    (((carries_crossOp hR (a + 1) _).mul (carries_crossOp hR a _)).mul
      (carries_crossOp hR (a + 1) w)).congr_right et (by rw [et])
  rw [sub_sub]
  refine cL.sub_mem (cR.add hC) fun z => ?_
  suffices h : braidLeft P Λ g j s a w - braidRight P Λ g j s a w =
      tau P Λ (ν + g) c * tau P Λ (ν + g) (c + 1) * tau P Λ (ν + g) c -
        tau P Λ (ν + g) (c + 1) * tau P Λ (ν + g) c * tau P Λ (ν + g) (c + 1) by
    rw [← sub_sub, idem_frame, sub_mul, h, H, sub_self]
    exact zero_mem _
  have g1 : gapPos j (w.swap a).1 = gapPos j w.1 := gapPos_swap w (by omega) (by omega)
  have g2 : gapPos j (w.swap (a + 1)).1 = gapPos j w.1 := gapPos_swap w (by omega) (by omega)
  have g3 : gapPos j ((w.swap a).swap (a + 1)).1 = gapPos j w.1 :=
    (gapPos_swap _ (by omega) (by omega)).trans g1
  have g4 : gapPos j ((w.swap (a + 1)).swap a).1 = gapPos j w.1 :=
    (gapPos_swap _ (by omega) (by omega)).trans g2
  rcases hc with ⟨hlt, rfl⟩ | ⟨hgt, rfl⟩
  · simp only [braidLeft, braidRight]
    repeat rw [crossOp_of_lt P Λ j g s (by omega)]
  · simp only [braidLeft, braidRight]
    repeat rw [crossOp_of_gt P Λ j g s (by omega)]
    rw [Nat.add_right_comm a 1]

open scoped Classical in
/-- The braid relation of three black strands below the cap. -/
theorem braid_black_mem (hR : HasBlackEdges R) {i i' i'' : I}
    (hw : w.1 = l₁ ++ some i :: some i' :: some i'' :: l₂) (ha : a = l₁.length) :
    braidLeft P Λ g j s a w - braidRight P Λ g j s a w -
        (if i = i'' then KLR.dividedDiff (P.Q i i') (dotOp P Λ g j a w)
          (dotOp P Λ g j (a + 1) w) (dotOp P Λ g j (a + 2) w) else 0) ∈
      capKilled P Λ R (((w.swap a).swap (a + 1)).swap a) := by
  obtain ⟨-, -, -, -, h5, -⟩ := swap_braid_triple hw ha
  have hlen : a + 2 < KLR.size ν + l := by
    have := w.length_eq; rw [hw] at this; simp at this; omega
  have hg : a + 2 < gapPos j w.1 ∨ gapPos j w.1 < a := by
    rcases gapPos_cases (j : ℕ) w.1 with hg | hg
    · left; rw [hg, w.length_eq]; omega
    · by_contra hc
      obtain ⟨d, hd, hd'⟩ : ∃ d, gapPos j w.1 = a + d ∧ d ≤ 2 :=
        ⟨gapPos j w.1 - a, by omega, by omega⟩
      rw [hd, hw, ha, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hg
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl <;> simp at hg
  have hC : Carries P Λ R (isGap_gapPos j w) (isGap_gapPos j (((w.swap a).swap (a + 1)).swap a))
      (if i = i'' then KLR.dividedDiff (P.Q i i') (dotOp P Λ g j a w)
        (dotOp P Λ g j (a + 1) w) (dotOp P Λ g j (a + 2) w) else 0) := by
    split_ifs with hi
    · have et : w = ((w.swap a).swap (a + 1)).swap a :=
        Triple.ext (by rw [h5, hw, hi])
      exact (carries_sum _ fun _ _ =>
        ((carries_dot_sum (fun q => q) _ _ a (a + 2) w).mul
          (carries_dotOp_pow (a + 1) w _)).smul _).congr_right et (by rw [← et])
    · exact carries_zero
  rcases hg with h | h
  · refine braid_side_sub_mem hR hw ha (.inl ⟨h, rfl⟩) hC fun z => ?_
    rw [StendhalAlgebra.braid_black P Λ
      ((insertBox_val_left (M := [some i, some i', some i'']) (by simpa using hw)
        (by simp; omega) z).trans (List.append_assoc _ _ _)) ha,
      dotOp_of_lt P Λ j g (by omega), dotOp_of_lt P Λ j g (by omega),
      dotOp_of_lt P Λ j g (by omega), ite_mul, zero_mul]
  · refine braid_side_sub_mem hR hw ha (.inr ⟨h, rfl⟩) hC fun z => ?_
    rw [StendhalAlgebra.braid_black P Λ
      ((insertBox_val_right (M := [some i, some i', some i'']) (l₂ := l₂) (by simpa using hw)
        (by omega) z).trans (List.append_assoc _ _ _)) (by simp; omega),
      dotOp_of_ge P Λ j g (by omega), dotOp_of_ge P Λ j g (by omega),
      dotOp_of_ge P Λ j g (by omega), Nat.add_right_comm a 1, Nat.add_right_comm a 2,
      ite_mul, zero_mul]

/-- A dot passes a slide as a power. -/
lemma slide_mul_x_pow_sub_mem (hR : HasBlackEdges R) {b : ℕ} (h : w.IsGap j (b + 1)) :
    ∀ n : ℕ, slide P Λ (ν + g) b (KLR.size g + 2) *
        x P Λ (ν + g) (b + (KLR.size g + 2)) ^ n -
      x P Λ (ν + g) b ^ n * slide P Λ (ν + g) b (KLR.size g + 2) ∈ frameKilled P Λ R h
  | 0 => by simp
  | n + 1 => by
    have e1 := mul_mem_frameKilled_right (slide_mul_x_pow_sub_mem hR h n)
      (x P Λ (ν + g) (b + (KLR.size g + 2)))
    have e2 := carries_x_pow h (c := b) (.inl (by omega)) n _
      (mem_frameKilled_of_badSpan hR h (.inr (by omega))
        (slide_mul_x_last (P := P) (lam := Λ) (ν := ν + g) (a := b) (n := KLR.size g + 2)))
    convert add_mem e1 e2 using 1
    rw [pow_succ, pow_succ]
    simp only [sub_mul, mul_sub, mul_assoc]
    abel

open scoped Classical in
/-- The braid relation below the cap of two black strands with a red one between them. -/
theorem braid_red_middle_mem (hR : HasBlackEdges R) (hs : HasFrameLoops P Λ R s ν) {i i' : I}
    {m : Fin l} (hw : w.1 = l₁ ++ some i :: none :: some i' :: l₂) (hm : redCount l₁ = m)
    (ha : a = l₁.length) :
    braidLeft P Λ g j s a w - braidRight P Λ g j s a w -
        (if i = i' then ∑ q ∈ Finset.range (Λ (gapSkip j m) i), dotOp P Λ g j a w ^ q *
          dotOp P Λ g j (a + 2) w ^ (Λ (gapSkip j m) i - 1 - q) else 0) ∈
      capKilled P Λ R (((w.swap a).swap (a + 1)).swap a) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := swap_braid_triple hw ha
  have hlen : a + 2 < KLR.size ν + l := by
    have := w.length_eq; rw [hw] at this; simp at this; omega
  have hg : a + 2 < gapPos j w.1 ∨ gapPos j w.1 < a ∨ gapPos j w.1 = a + 1 := by
    rcases gapPos_cases (j : ℕ) w.1 with hg | hg
    · left; rw [hg, w.length_eq]; omega
    · by_contra hc
      obtain ⟨d, hd, hd'⟩ : ∃ d, gapPos j w.1 = a + d ∧ (d = 0 ∨ d = 2) :=
        ⟨gapPos j w.1 - a, by omega, by omega⟩
      rw [hd, hw, ha, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hg
      rcases hd' with rfl | rfl <;> simp at hg
  set n := Λ (gapSkip j m) i with hn
  have hC : Carries P Λ R (isGap_gapPos j w) (isGap_gapPos j (((w.swap a).swap (a + 1)).swap a))
      (if i = i' then ∑ q ∈ Finset.range n, dotOp P Λ g j a w ^ q *
          dotOp P Λ g j (a + 2) w ^ (n - 1 - q) else 0) := by
    split_ifs with hi
    · have et : w = ((w.swap a).swap (a + 1)).swap a :=
        Triple.ext (by rw [h5, hw, hi])
      exact (carries_dot_sum _ _ _ a (a + 2) w).congr_right et (by rw [← et])
    · exact carries_zero
  rcases hg with h | h | h
  · refine braid_side_sub_mem hR hw ha (.inl ⟨h, rfl⟩) hC fun z => ?_
    have := redCount_left_lt (isGap_gapPos j w) (M := [some i, none, some i']) (l₂ := l₂)
      (by simpa using hw) (by simp; omega)
    simp [redCount] at this
    rw [StendhalAlgebra.braid_red_middle P Λ
      ((insertBox_val_left (M := [some i, none, some i']) (by simpa using hw)
        (by simp; omega) z).trans (List.append_assoc _ _ _))
      (m := gapSkip j m) (by rw [hm, gapSkip_of_left (by omega)]) ha,
      dotOp_of_lt P Λ j g (by omega), dotOp_of_lt P Λ j g (by omega), ite_mul, zero_mul]
  · refine braid_side_sub_mem hR hw ha (.inr ⟨h, rfl⟩) hC fun z => ?_
    have := le_redCount_right (isGap_gapPos j w) hw (by omega)
    rw [StendhalAlgebra.braid_red_middle P Λ
      ((insertBox_val_right (M := [some i, none, some i']) (l₂ := l₂) (by simpa using hw)
        (by omega) z).trans (List.append_assoc _ _ _))
      (m := gapSkip j m) (by rw [redCount_insert_right, hm, gapSkip_of_right (by omega)])
      (by simp; omega),
      dotOp_of_ge P Λ j g (by omega), dotOp_of_ge P Λ j g (by omega), Nat.add_right_comm a 2,
      ite_mul, zero_mul]
  -- the red strand is the one of the gap
  have hj : (m : ℕ) = j := by
    have := (isGap_gapPos j w).2
    rw [h, hw, ha, List.take_length_add_append] at this
    simp [redCount] at this
    omega
  have hr : redCount l₁ = j := hm.trans hj
  have hr' : ∀ o : I, redCount (l₁ ++ [some o]) = j := fun o => by simp [redCount, hr]
  set N := KLR.size g + 2 with hN
  set wa := w.swap a with hwa
  set wb := (w.swap a).swap (a + 1) with hwb
  set va := w.swap (a + 1) with hva
  set vb := (w.swap (a + 1)).swap a with hvb
  set wt := ((w.swap a).swap (a + 1)).swap a with hwt
  have hga : gapPos j wa.1 = a := ha ▸ gapPos_of_append h1 hr
  have hgb : gapPos j wb.1 = a := ha ▸ gapPos_of_append h3 hr
  have hgv : gapPos j va.1 = a + 2 := by
    rw [gapPos_of_append (A := l₁ ++ [some i, some i']) (B := l₂) (by simpa using h2)
      (by simp [redCount, hr])]
    simp [ha]
  have hgv' : gapPos j vb.1 = a + 2 := by
    rw [gapPos_of_append (A := l₁ ++ [some i', some i]) (B := l₂) (by simpa using h4)
      (by simp [redCount, hr])]
    simp [ha]
  have hgt : gapPos j wt.1 = a + 1 := by
    rw [gapPos_of_append (A := l₁ ++ [some i']) (by simpa using h5) (hr' _)]
    simp [ha]
  have w0 : w.IsGap j a := isGap_of_append hw hr ha
  have w1 : w.IsGap j (a + 1) := h ▸ isGap_gapPos j w
  have t0 : wt.IsGap j a := isGap_of_append h5 hr ha
  have t1 : wt.IsGap j (a + 1) := hgt ▸ isGap_gapPos j wt
  have va0 : va.IsGap j a := isGap_of_append h2 hr ha
  have va1 : va.IsGap j (a + 1) :=
    isGap_of_append (A := l₁ ++ [some i]) (by simpa using h2) (hr' i) (by simp [ha])
  have vb1 : vb.IsGap j (a + 1) :=
    isGap_of_append (A := l₁ ++ [some i']) (by simpa using h4) (hr' i') (by simp [ha])
  have a0 : wa.IsGap j a := hga ▸ isGap_gapPos j wa
  have b0 : wb.IsGap j a := hgb ▸ isGap_gapPos j wb
  have et : vb.swap (a + 1) = wt := Triple.ext (h6.trans h5.symm)
  have hwtl : wt.1[a]? = some (some i') := by rw [h5, ha]; simp
  rw [capKilled_eq t1 hgt]
  have e1 : crossOp P Λ g j s a w = tau P Λ (ν + g) (a + N) * slideBack P Λ (ν + g) a N :=
    crossOp_before P Λ j g s h (i := i) (by rw [hw, ha]; simp)
  have e2 : crossOp P Λ g j s (a + 1) wa = tau P Λ (ν + g) (a + 1 + N) :=
    crossOp_of_gt P Λ j g s (by omega)
  have e3 : crossOp P Λ g j s a wb = ((s i')⁻¹ : kˣ).val •
      (slide P Λ (ν + g) a N * tau P Λ (ν + g) (a + N)) :=
    crossOp_at P Λ j g s hgb (by rw [h3, ha]; simp)
  have e4 : crossOp P Λ g j s (a + 1) w = ((s i')⁻¹ : kˣ).val •
      (slide P Λ (ν + g) (a + 1) N * tau P Λ (ν + g) (a + 1 + N)) :=
    crossOp_at P Λ j g s h (by
      rw [hw, ha, List.getElem?_append_right (by omega)]
      simp [Nat.add_assoc])
  have e5 : crossOp P Λ g j s a va = tau P Λ (ν + g) a := crossOp_of_lt P Λ j g s (by omega)
  have e6 : crossOp P Λ g j s (a + 1) vb =
      tau P Λ (ν + g) (a + 1 + N) * slideBack P Λ (ν + g) (a + 1) N :=
    crossOp_before P Λ j g s hgv' (i := i) (by rw [h4, ha]; simp)
  rw [braidLeft, braidRight, e1, e2, e3, e4, e5, e6,
    dotOp_of_lt P Λ j g (by omega : a < gapPos j w.1), dotOp_of_ge P Λ j g (by omega)]
  set S := slide P Λ (ν + g) a N with hS
  set B := slideBack P Λ (ν + g) a N with hB
  set S' := slide P Λ (ν + g) (a + 1) N with hS'
  set B' := slideBack P Λ (ν + g) (a + 1) N with hB'
  set t := tau P Λ (ν + g) (a + N) with ht
  set T := tau P Λ (ν + g) (a + 1 + N) with hT
  set t₀ := tau P Λ (ν + g) a with ht₀
  set X := x P Λ (ν + g) (a + N) with hX
  set Y := x P Λ (ν + g) (a + 2 + N) with hY
  have hTS : T * S = S * T :=
    commute_windowAlg (c := a + 1 + N) (m := 2) (a := a) (n := N + 1) (by omega)
      (tau_mem_windowAlg le_rfl (by omega)) (slide_mem_windowAlg le_rfl _ (by omega))
  have hTB : T * B = B * T :=
    commute_windowAlg (c := a + 1 + N) (m := 2) (a := a) (n := N + 1) (by omega)
      (tau_mem_windowAlg le_rfl (by omega)) (slideBack_mem_windowAlg le_rfl _ (by omega))
  have hYB : ∀ r, Y ^ r * B = B * Y ^ r := fun r =>
    (commute_windowAlg (c := a + 2 + N) (m := 1) (a := a) (n := N + 1) (by omega)
      (x_mem_windowAlg le_rfl (by omega)) (slideBack_mem_windowAlg le_rfl _ (by omega))).pow_left r
  -- the braid relation on the right of the box
  have ct : Carries P Λ R w0 a0 t := carries_tau_right w0 a0 le_rfl
  have cT : Carries P Λ R a0 b0 T := carries_tau_right a0 b0 (by omega)
  have ct' : Carries P Λ R b0 t0 t := carries_tau_right b0 t0 le_rfl
  have cT1 : Carries P Λ R w0 va0 T := carries_tau_right w0 va0 (by omega)
  have ct1 : Carries P Λ R va0 (isGap_of_append h4 hr ha) t :=
    carries_tau_right va0 (isGap_of_append h4 hr ha) le_rfl
  have cT1' : Carries P Λ R (isGap_of_append h4 hr ha) t0 T :=
    (carries_tau_right (isGap_of_append h4 hr ha)
      (isGap_of_append h6 hr ha) (by omega)).congr_right et rfl
  have cF : Carries P Λ R w0 t0
      (if i = i' then ∑ q ∈ Finset.range n, X ^ q * Y ^ (n - 1 - q) else 0) := by
    split_ifs with hi
    · refine (carries_sum (h' := w0) _ fun q _ =>
        (carries_x_pow w0 (.inr le_rfl) q).mul (carries_x_pow w0 (.inr (by omega)) _)).congr_right
          (Triple.ext ?_) rfl
      rw [h5, hw, hi]
    · exact carries_zero
  have inner : t * T * t - T * t * T -
      (if i = i' then ∑ q ∈ Finset.range n, X ^ q * Y ^ (n - 1 - q) else 0) ∈
        frameKilled P Λ R t0 := by
    rw [sub_sub]
    refine ((ct'.mul cT).mul ct).sub_mem (((cT1'.mul ct1).mul cT1).add cF) fun z => ?_
    rw [← sub_sub, idem_frame, sub_mul, ht, hT, Nat.add_right_comm a 1 N,
      StendhalAlgebra.braid_red_middle P Λ
      ((insertBox_val_right (M := [some i, none, some i']) (l₂ := l₂) (by simpa using hw)
        ha.le z).trans (List.append_assoc _ _ _))
      (m := gapSkip j m) (by rw [redCount_insert_right, hm, gapSkip_of_right (by omega)])
      (by simp; omega), ite_mul, zero_mul, ← hn, hX, hY, Nat.add_right_comm a 2 N, sub_self]
    exact zero_mem _
  have cS := carries_slide (R := R) (P := P) (Λ := Λ) hR t0 t1 hwtl
  have A1 := mul_mem_frameKilled_right (cS _ inner) B
  -- the two strands from opposite sides
  have evb : va.swap a = vb := rfl
  have K := slide_tau_slideBack_sub_mem (R := R) hR hs (w := va) (i := i) (i' := i')
    (by rw [h2, ha]; simp) (by rw [h2, ha]; simp) va0 va1 (evb ▸ vb1)
  have cTm : Carries P Λ R vb1 t1 T :=
    (carries_tau_right vb1 (et.symm ▸ t1) le_rfl).congr_right et rfl
  have A2 := mul_mem_frameKilled_right (cTm _ (mem_frameKilled_congr evb rfl K)) T
  -- the correction
  have A3 : S * (if i = i' then ∑ q ∈ Finset.range n, X ^ q * Y ^ (n - 1 - q) else 0) * B -
      (s i' : k) • (if i = i' then ∑ q ∈ Finset.range n,
        x P Λ (ν + g) a ^ q * Y ^ (n - 1 - q) else 0) ∈ frameKilled P Λ R t1 := by
    split_ifs with hi
    swap
    · simp
    have ew : w = wt := Triple.ext (by rw [h5, hw, hi])
    rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun q _ => ?_
    have b1 := mul_mem_frameKilled_right (slide_mul_x_pow_sub_mem (P := P) (Λ := Λ) hR t1 q)
      (B * Y ^ (n - 1 - q))
    have b2 := carries_x_pow t1 (c := a) (.inl (by omega)) q _ (mem_frameKilled_congr ew rfl
      (mul_mem_frameKilled_right (hs w a i' w0 w1 (by rw [hw, ha, hi]; simp)).1
        (Y ^ (n - 1 - q))))
    convert add_mem b1 b2 using 1
    simp only [mul_sub, sub_mul, mul_assoc, hYB, smul_mul_assoc, mul_smul_comm, one_mul]
    abel
  convert Submodule.smul_mem _ ((s i')⁻¹ : kˣ).val (add_mem (add_mem A1 A2) A3) using 1
  simp only [smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul,
    Units.inv_mul, one_smul, mul_assoc, mul_sub, sub_mul]
  have hTS' : ∀ z, T * (S * z) = S * (T * z) := fun z => by rw [← mul_assoc, hTS, mul_assoc]
  simp only [← hN, ← hS, ← hB, ← hS', ← hB', ← ht, ← ht₀, hTS', hTB]
  abel

/-- A product with two red strands crossed in it is killed, the crossing being the last. -/
lemma crossOp_red_mul_mem (hR : HasBlackEdges R) (hw : w.1 = l₁ ++ none :: none :: l₂)
    (ha : a = l₁.length) (f : StendhalAlgebra P Λ (ν + g)) :
    crossOp P Λ g j s a w * f ∈ capKilled P Λ R (w.swap a) :=
  mul_mem_frameKilled_right (crossOp_red_mem hR hw ha) f

/-- The braid relation below the cap with a red strand on the left of the two black ones, at the
gap. -/
theorem braid_gap_left_mem (hR : HasBlackEdges R) {i i' : I}
    (hw : w.1 = l₁ ++ none :: some i :: some i' :: l₂) (ha : a = l₁.length)
    (h : gapPos j w.1 = a) :
    braidLeft P Λ g j s a w - braidRight P Λ g j s a w ∈
      capKilled P Λ R (((w.swap a).swap (a + 1)).swap a) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := swap_braid_triple hw ha
  have hr : redCount l₁ = j := by
    have := (isGap_gapPos j w).2
    rw [h, hw, ha] at this
    simpa using this
  set N := KLR.size g + 2 with hN
  set wt := ((w.swap a).swap (a + 1)).swap a with hwt
  have et : ((w.swap (a + 1)).swap a).swap (a + 1) = wt := Triple.ext (h6.trans h5.symm)
  have hga : gapPos j (w.swap a).1 = a + 1 := by
    rw [gapPos_of_append (A := l₁ ++ [some i]) (by simpa using h1) (by simp [redCount, hr])]
    simp [ha]
  have hgb : gapPos j ((w.swap a).swap (a + 1)).1 = a + 2 := by
    rw [gapPos_of_append (A := l₁ ++ [some i, some i']) (B := l₂) (by simpa using h3)
      (by simp [redCount, hr])]
    simp [ha]
  have hgv : gapPos j (w.swap (a + 1)).1 = a :=
    (gapPos_of_append h2 hr).trans ha.symm
  have hgv' : gapPos j ((w.swap (a + 1)).swap a).1 = a + 1 := by
    rw [gapPos_of_append (A := l₁ ++ [some i']) (by simpa using h4) (by simp [redCount, hr])]
    simp [ha]
  have hgt : gapPos j wt.1 = a + 2 := by
    rw [gapPos_of_append (A := l₁ ++ [some i', some i]) (B := l₂) (by simpa using h5)
      (by simp [redCount, hr])]
    simp [ha]
  have w0 : w.IsGap j a := isGap_of_append hw hr ha
  have a0 : (w.swap a).IsGap j a := isGap_of_append h1 hr ha
  have b0 : ((w.swap a).swap (a + 1)).IsGap j a := isGap_of_append h3 hr ha
  have v0 : (w.swap (a + 1)).IsGap j a := isGap_of_append h2 hr ha
  have v1 : ((w.swap (a + 1)).swap a).IsGap j a := isGap_of_append h4 hr ha
  have t0 : wt.IsGap j a := isGap_of_append h5 hr ha
  have t1 : wt.IsGap j (a + 1) := isGap_of_append (A := l₁ ++ [some i'])
    (by simpa using h5) (by simp [redCount, hr]) (by simp [ha])
  have t2 : wt.IsGap j (a + 2) := hgt ▸ isGap_gapPos j wt
  have hl0 : wt.1[a]? = some (some i') := by rw [h5, ha]; simp
  have hl1 : wt.1[a + 1]? = some (some i) := by rw [h5, ha]; simp
  have e1 : crossOp P Λ g j s a w = ((s i)⁻¹ : kˣ).val •
      (slide P Λ (ν + g) a N * tau P Λ (ν + g) (a + N)) :=
    crossOp_at P Λ j g s h (by rw [hw, ha]; simp)
  have e2 : crossOp P Λ g j s (a + 1) (w.swap a) = ((s i')⁻¹ : kˣ).val •
      (slide P Λ (ν + g) (a + 1) N * tau P Λ (ν + g) (a + 1 + N)) :=
    crossOp_at P Λ j g s hga (by
      rw [h1, ha, List.getElem?_append_right (by omega)]
      simp [Nat.add_assoc])
  have e3 : crossOp P Λ g j s a ((w.swap a).swap (a + 1)) = tau P Λ (ν + g) a :=
    crossOp_of_lt P Λ j g s (by omega)
  have e4 : crossOp P Λ g j s (a + 1) w = tau P Λ (ν + g) (a + 1 + N) :=
    crossOp_of_gt P Λ j g s (by omega)
  have e5 : crossOp P Λ g j s a (w.swap (a + 1)) = ((s i')⁻¹ : kˣ).val •
      (slide P Λ (ν + g) a N * tau P Λ (ν + g) (a + N)) :=
    crossOp_at P Λ j g s hgv (by rw [h2, ha]; simp)
  have e6 : crossOp P Λ g j s (a + 1) ((w.swap (a + 1)).swap a) = ((s i)⁻¹ : kˣ).val •
      (slide P Λ (ν + g) (a + 1) N * tau P Λ (ν + g) (a + 1 + N)) :=
    crossOp_at P Λ j g s hgv' (by
      rw [h4, ha, List.getElem?_append_right (by omega)]
      simp [Nat.add_assoc])
  rw [braidLeft, braidRight, e1, e2, e3, e4, e5, e6, capKilled_eq t2 hgt]
  set S := slide P Λ (ν + g) a N with hS
  set S' := slide P Λ (ν + g) (a + 1) N with hS'
  set t := tau P Λ (ν + g) (a + N) with ht
  set T := tau P Λ (ν + g) (a + 1 + N) with hT
  set t₀ := tau P Λ (ν + g) a with ht₀
  have hTS : T * S = S * T :=
    commute_windowAlg (c := a + 1 + N) (m := 2) (a := a) (n := N + 1) (by omega)
      (tau_mem_windowAlg le_rfl (by omega)) (slide_mem_windowAlg le_rfl _ (by omega))
  have ct : Carries P Λ R w0 a0 t := carries_tau_right w0 a0 le_rfl
  have cT : Carries P Λ R a0 b0 T := carries_tau_right a0 b0 (by omega)
  have ct' : Carries P Λ R b0 t0 t := carries_tau_right b0 t0 le_rfl
  have cv : Carries P Λ R w0 v0 T := carries_tau_right w0 v0 (by omega)
  have cv' : Carries P Λ R v0 v1 t := carries_tau_right v0 v1 le_rfl
  have cv'' : Carries P Λ R v1 t0 T :=
    (carries_tau_right v1 (isGap_of_append h6 hr ha) (by omega)).congr_right et rfl
  have inner : t * T * t - T * t * T ∈ frameKilled P Λ R t0 := by
    refine ((ct'.mul cT).mul ct).sub_mem ((cv''.mul cv').mul cv) fun z => ?_
    rw [idem_frame, ht, hT, Nat.add_right_comm a 1 N, StendhalAlgebra.braid_red_outer P Λ
      ((insertBox_val_right (M := [none, some i, some i']) (l₂ := l₂) (by simpa using hw)
        ha.le z).trans (List.append_assoc _ _ _)) (.inl rfl) (by simp; omega)]
    exact zero_mem _
  have A1 := ((carries_slide hR t1 t2 hl1).mul (carries_slide hR t0 t1 hl0)) _ inner
  have A2 : S' * S * t - t₀ * (S' * S) ∈ frameKilled P Λ R t2 :=
    mem_frameKilled_of_badSpan hR t2 (.inr (by omega)) slide_slide_mul_tau
  convert Submodule.smul_mem _ (((s i)⁻¹ : kˣ).val * ((s i')⁻¹ : kˣ).val)
    (sub_mem A1 (mul_mem_frameKilled_right A2 (T * t))) using 1
  have hTS' : ∀ z, T * (S * z) = S * (T * z) := fun z => by rw [← mul_assoc, hTS, mul_assoc]
  simp only [smul_mul_assoc, mul_smul_comm, smul_sub, mul_sub, sub_mul, smul_smul, mul_assoc,
    ← hN, ← hS, ← hS', hTS']
  rw [mul_comm ((s i)⁻¹ : kˣ).val]
  abel

/-- The braid relation below the cap with a red strand on the right of the two black ones, at the
gap. -/
theorem braid_gap_right_mem (hR : HasBlackEdges R) {i i' : I}
    (hw : w.1 = l₁ ++ some i :: some i' :: none :: l₂) (ha : a = l₁.length)
    (h : gapPos j w.1 = a + 2) :
    braidLeft P Λ g j s a w - braidRight P Λ g j s a w ∈
      capKilled P Λ R (((w.swap a).swap (a + 1)).swap a) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := swap_braid_triple hw ha
  have hr : redCount l₁ = j := by
    have := (isGap_gapPos j w).2
    rw [h, hw, ha, List.take_length_add_append] at this
    simpa [redCount] using this
  set N := KLR.size g + 2 with hN
  set wt := ((w.swap a).swap (a + 1)).swap a with hwt
  have et : ((w.swap (a + 1)).swap a).swap (a + 1) = wt := Triple.ext (h6.trans h5.symm)
  have hga : gapPos j (w.swap a).1 = a + 2 := by
    rw [gapPos_of_append (A := l₁ ++ [some i', some i]) (B := l₂) (by simpa using h1)
      (by simp [redCount, hr])]
    simp [ha]
  have hgb : gapPos j ((w.swap a).swap (a + 1)).1 = a + 1 := by
    rw [gapPos_of_append (A := l₁ ++ [some i']) (by simpa using h3) (by simp [redCount, hr])]
    simp [ha]
  have hgv : gapPos j (w.swap (a + 1)).1 = a + 1 := by
    rw [gapPos_of_append (A := l₁ ++ [some i]) (by simpa using h2) (by simp [redCount, hr])]
    simp [ha]
  have hgv' : gapPos j ((w.swap (a + 1)).swap a).1 = a :=
    (gapPos_of_append h4 hr).trans ha.symm
  have hgt : gapPos j wt.1 = a :=
    (gapPos_of_append h5 hr).trans ha.symm
  have w0 : w.IsGap j a := isGap_of_append hw hr ha
  have a0 : (w.swap a).IsGap j a := isGap_of_append h1 hr ha
  have b0 : ((w.swap a).swap (a + 1)).IsGap j a := isGap_of_append h3 hr ha
  have v0 : (w.swap (a + 1)).IsGap j a := isGap_of_append h2 hr ha
  have v1 : ((w.swap (a + 1)).swap a).IsGap j a := isGap_of_append h4 hr ha
  have t0 : wt.IsGap j a := isGap_of_append h5 hr ha
  have e1 : crossOp P Λ g j s a w = tau P Λ (ν + g) a := crossOp_of_lt P Λ j g s (by omega)
  have e2 : crossOp P Λ g j s (a + 1) (w.swap a) =
      tau P Λ (ν + g) (a + 1 + N) * slideBack P Λ (ν + g) (a + 1) N :=
    crossOp_before P Λ j g s hga (i := i) (by rw [h1, ha]; simp)
  have e3 : crossOp P Λ g j s a ((w.swap a).swap (a + 1)) =
      tau P Λ (ν + g) (a + N) * slideBack P Λ (ν + g) a N :=
    crossOp_before P Λ j g s hgb (i := i') (by rw [h3, ha]; simp)
  have e4 : crossOp P Λ g j s (a + 1) w =
      tau P Λ (ν + g) (a + 1 + N) * slideBack P Λ (ν + g) (a + 1) N :=
    crossOp_before P Λ j g s h (i := i') (by rw [hw, ha]; simp)
  have e5 : crossOp P Λ g j s a (w.swap (a + 1)) =
      tau P Λ (ν + g) (a + N) * slideBack P Λ (ν + g) a N :=
    crossOp_before P Λ j g s hgv (i := i) (by rw [h2, ha]; simp)
  have e6 : crossOp P Λ g j s (a + 1) ((w.swap (a + 1)).swap a) =
      tau P Λ (ν + g) (a + 1 + N) := crossOp_of_gt P Λ j g s (by omega)
  rw [braidLeft, braidRight, e1, e2, e3, e4, e5, e6, capKilled_eq t0 hgt]
  set B := slideBack P Λ (ν + g) a N with hB
  set B' := slideBack P Λ (ν + g) (a + 1) N with hB'
  set t := tau P Λ (ν + g) (a + N) with ht
  set T := tau P Λ (ν + g) (a + 1 + N) with hT
  set t₀ := tau P Λ (ν + g) a with ht₀
  have hTB : T * B = B * T :=
    commute_windowAlg (c := a + 1 + N) (m := 2) (a := a) (n := N + 1) (by omega)
      (tau_mem_windowAlg le_rfl (by omega)) (slideBack_mem_windowAlg le_rfl _ (by omega))
  have ct : Carries P Λ R w0 a0 t := carries_tau_right w0 a0 le_rfl
  have cT : Carries P Λ R a0 b0 T := carries_tau_right a0 b0 (by omega)
  have ct' : Carries P Λ R b0 t0 t := carries_tau_right b0 t0 le_rfl
  have cv : Carries P Λ R w0 v0 T := carries_tau_right w0 v0 (by omega)
  have cv' : Carries P Λ R v0 v1 t := carries_tau_right v0 v1 le_rfl
  have cv'' : Carries P Λ R v1 t0 T :=
    (carries_tau_right v1 (isGap_of_append h6 hr ha) (by omega)).congr_right et rfl
  have inner : t * T * t - T * t * T ∈ frameKilled P Λ R t0 := by
    refine ((ct'.mul cT).mul ct).sub_mem ((cv''.mul cv').mul cv) fun z => ?_
    rw [idem_frame, ht, hT, Nat.add_right_comm a 1 N, StendhalAlgebra.braid_red_outer P Λ
      ((insertBox_val_right (M := [some i, some i', none]) (l₂ := l₂) (by simpa using hw)
        ha.le z).trans (List.append_assoc _ _ _)) (.inr rfl) (by simp; omega)]
    exact zero_mem _
  have A1 := (ct'.mul cT) _ (mem_frameKilled_of_badSpan hR a0 (.inl rfl)
    (slideBack_slideBack_mul_tau (P := P) (lam := Λ) (ν := ν + g) (a := a) (n := N)))
  convert add_mem A1 (mul_mem_frameKilled_right inner (B * B')) using 1
  have hTB' : ∀ z, B * (T * z) = T * (B * z) := fun z => by rw [← mul_assoc, ← hTB, mul_assoc]
  simp only [mul_sub, sub_mul, mul_assoc, ← hB, ← hB', ← ht, ← ht₀, hTB']
  abel

/-- The braid relation below the cap with a red strand at an end. -/
theorem braid_red_outer_mem (hR : HasBlackEdges R) {o₁ o₂ o₃ : Option I}
    (hw : w.1 = l₁ ++ o₁ :: o₂ :: o₃ :: l₂) (ho : o₁ = none ∨ o₃ = none) (ha : a = l₁.length) :
    braidLeft P Λ g j s a w - braidRight P Λ g j s a w ∈
      capKilled P Λ R (((w.swap a).swap (a + 1)).swap a) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := swap_braid_triple hw ha
  have et : ((w.swap (a + 1)).swap a).swap (a + 1) = ((w.swap a).swap (a + 1)).swap a :=
    Triple.ext (h6.trans h5.symm)
  have hlen : a + 2 < KLR.size ν + l := by
    have := w.length_eq; rw [hw] at this; simp at this; omega
  have L1 : o₁ = none → o₂ = none →
      braidLeft P Λ g j s a w ∈ capKilled P Λ R (((w.swap a).swap (a + 1)).swap a) := by
    rintro rfl rfl
    rw [braidLeft, mul_assoc]
    exact carries_crossOp hR a _ _ (carries_crossOp hR (a + 1) _ _ (crossOp_red_mem hR hw ha))
  have L2 : o₁ = none → o₃ = none →
      braidLeft P Λ g j s a w ∈ capKilled P Λ R (((w.swap a).swap (a + 1)).swap a) := by
    rintro rfl rfl
    rw [braidLeft, mul_assoc]
    exact carries_crossOp hR a _ _ (crossOp_red_mul_mem hR (l₁ := l₁ ++ [o₂])
      (by simpa using h1) (by simp [ha]) _)
  have L3 : o₂ = none → o₃ = none →
      braidLeft P Λ g j s a w ∈ capKilled P Λ R (((w.swap a).swap (a + 1)).swap a) := by
    rintro rfl rfl
    rw [braidLeft, mul_assoc]
    exact crossOp_red_mul_mem hR h3 ha _
  have R1 : o₂ = none → o₃ = none →
      braidRight P Λ g j s a w ∈ capKilled P Λ R (((w.swap a).swap (a + 1)).swap a) := by
    rintro rfl rfl
    rw [braidRight, mul_assoc]
    exact mem_frameKilled_congr et (by rw [et]) (carries_crossOp hR (a + 1) _ _
      (carries_crossOp hR a _ _ (crossOp_red_mem hR (l₁ := l₁ ++ [o₁]) (by simpa using hw)
        (by simp [ha]))))
  have R2 : o₁ = none → o₃ = none →
      braidRight P Λ g j s a w ∈ capKilled P Λ R (((w.swap a).swap (a + 1)).swap a) := by
    rintro rfl rfl
    rw [braidRight, mul_assoc]
    exact mem_frameKilled_congr et (by rw [et]) (carries_crossOp hR (a + 1) _ _
      (crossOp_red_mul_mem hR h2 ha _))
  have R3 : o₁ = none → o₂ = none →
      braidRight P Λ g j s a w ∈ capKilled P Λ R (((w.swap a).swap (a + 1)).swap a) := by
    rintro rfl rfl
    rw [braidRight, mul_assoc]
    exact mem_frameKilled_congr et (by rw [et]) (crossOp_red_mul_mem hR (l₁ := l₁ ++ [o₃])
      (by simpa using h4) (by simp [ha]) _)
  have hside : (a + 2 < gapPos j w.1 ∨ gapPos j w.1 < a) →
      braidLeft P Λ g j s a w - braidRight P Λ g j s a w ∈
        capKilled P Λ R (((w.swap a).swap (a + 1)).swap a) := by
    rintro (h | h)
    · have := braid_side_sub_mem (R := R) (P := P) (Λ := Λ) (g := g) (s := s) hR hw ha
        (.inl ⟨h, rfl⟩) carries_zero (fun z => by
          rw [StendhalAlgebra.braid_red_outer P Λ
            ((insertBox_val_left (M := [o₁, o₂, o₃]) (by simpa using hw)
              (by simp; omega) z).trans (List.append_assoc _ _ _)) ho ha, zero_mul])
      simpa using this
    · have := braid_side_sub_mem (R := R) (P := P) (Λ := Λ) (g := g) (s := s) hR hw ha
        (.inr ⟨h, rfl⟩) carries_zero (fun z => by
          rw [StendhalAlgebra.braid_red_outer P Λ
            ((insertBox_val_right (M := [o₁, o₂, o₃]) (l₂ := l₂) (by simpa using hw)
              (by omega) z).trans (List.append_assoc _ _ _)) ho (by simp; omega), zero_mul])
      simpa using this
  rcases gapPos_cases (j : ℕ) w.1 with hg | hg
  · exact hside (.inl (by rw [hg, w.length_eq]; omega))
  by_cases hs' : a + 2 < gapPos j w.1 ∨ gapPos j w.1 < a
  · exact hside hs'
  obtain ⟨d, hd, hd'⟩ : ∃ d, gapPos j w.1 = a + d ∧ (d = 0 ∨ d = 1 ∨ d = 2) :=
    ⟨gapPos j w.1 - a, by omega, by omega⟩
  rw [hd, hw, ha, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hg
  rcases hd' with rfl | rfl | rfl <;> simp at hg <;> subst hg
  · rcases o₂ with _ | i
    · exact sub_mem (L1 rfl rfl) (R3 rfl rfl)
    rcases o₃ with _ | i'
    · exact sub_mem (L2 rfl rfl) (R2 rfl rfl)
    exact braid_gap_left_mem hR hw ha hd
  · rcases ho with rfl | rfl
    · exact sub_mem (L1 rfl rfl) (R3 rfl rfl)
    · exact sub_mem (L3 rfl rfl) (R1 rfl rfl)
  · rcases o₁ with _ | i
    · exact sub_mem (L2 rfl rfl) (R2 rfl rfl)
    rcases o₂ with _ | i'
    · exact sub_mem (L3 rfl rfl) (R1 rfl rfl)
    exact braid_gap_right_mem hR hw ha hd

end FloerLinks.Webster.Stendhal

end
