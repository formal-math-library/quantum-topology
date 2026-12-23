/-
Weiss descent from a reduction.
-/
import Canon.Lemmas.FieldTheory.WeissDescentCriterion

/-!
# Weiss descent of deformations

A chain map of complexes with a shift, separated and complete for it, is a quasi-isomorphism when
its reduction modulo the shift is one: a cocycle of the cone is bounded step by step, and the
primitives add up by completeness.  Completed Čech complexes of series inherit shift, reduction
and completeness from the series.

## Main results

* `IsQuasiIsoOn.of_reduction`: quasi-isomorphisms from their reductions.
* `satisfiesSeriesDescent_of_reduction`: descent from the reduction.
-/

open TopologicalSpace
open WeissDescent (CechFamily)

noncomputable section

universe u u' v v' w

namespace IsComplexOn

variable {A : Type*} [AddCommGroup A] {C : ℤ → Set A} {d : ℤ → A → A}

/-- The differential of zero is zero. -/
theorem map_zero (h : IsComplexOn C d) (m : ℤ) : d m 0 = 0 := by
  simpa using h.d_sub m 0 (h.zero_mem m) 0 (h.zero_mem m)

/-- The pieces are closed under negatives. -/
theorem neg_mem (h : IsComplexOn C d) {m : ℤ} {a : A} (ha : a ∈ C m) : -a ∈ C m := by
  simpa using h.sub_mem m 0 (h.zero_mem m) a ha

/-- The pieces are closed under sums. -/
theorem add_mem (h : IsComplexOn C d) {m : ℤ} {a b : A} (ha : a ∈ C m) (hb : b ∈ C m) :
    a + b ∈ C m := by
  simpa using h.sub_mem m a ha (-b) (h.neg_mem hb)

/-- The differential commutes with negatives. -/
theorem map_neg (h : IsComplexOn C d) {m : ℤ} {a : A} (ha : a ∈ C m) : d m (-a) = -d m a := by
  simpa [h.map_zero m] using h.d_sub m 0 (h.zero_mem m) a ha

/-- The differential is additive. -/
theorem map_add (h : IsComplexOn C d) {m : ℤ} {a b : A} (ha : a ∈ C m) (hb : b ∈ C m) :
    d m (a + b) = d m a + d m b := by
  simpa [h.map_neg hb] using h.d_sub m a ha (-b) (h.neg_mem hb)

/-- The pieces are closed under signs. -/
theorem units_smul_mem (h : IsComplexOn C d) {m : ℤ} {a : A} (u : ℤˣ) (ha : a ∈ C m) :
    u • a ∈ C m := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.smul_def, ha, h.neg_mem ha]

/-- The differential commutes with signs. -/
theorem map_units_smul (h : IsComplexOn C d) {m : ℤ} {a : A} (u : ℤˣ) (ha : a ∈ C m) :
    d m (u • a) = u • d m a := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.smul_def, h.map_neg ha]

/-- The differential of the previous degree has values in the piece. -/
theorem d_pred_mem (h : IsComplexOn C d) {m : ℤ} {a : A} (ha : a ∈ C (m - 1)) :
    d (m - 1) a ∈ C m := by
  simpa using h.d_mem (m - 1) a ha

/-- The differential squares to zero, starting one degree lower. -/
theorem d_d_pred (h : IsComplexOn C d) {m : ℤ} {a : A} (ha : a ∈ C (m - 1)) :
    d m (d (m - 1) a) = 0 := by
  simpa using h.d_d (m - 1) a ha

/-- A complex with a **reduction**: an injective endomorphism, for which it is separated and
complete, and an additive map onto a second complex whose kernel is the image of the
endomorphism. -/
structure IsReduction {A₀ : Type*} [AddCommGroup A₀] (C : ℤ → Set A) (d : ℤ → A → A)
    (C₀ : ℤ → Set A₀) (d₀ : ℤ → A₀ → A₀) (s : A →+ A) (π : A → A₀) : Prop where
  /-- The pieces form a complex. -/
  complex : IsComplexOn C d
  /-- The endomorphism keeps the degree. -/
  shift_mem : ∀ m, ∀ a ∈ C m, s a ∈ C m
  /-- The endomorphism commutes with the differential. -/
  shift_d : ∀ m, ∀ a ∈ C m, d m (s a) = s (d m a)
  /-- The endomorphism is injective. -/
  shift_injective : Function.Injective s
  /-- The map keeps the degree. -/
  map_mem : ∀ m, ∀ a ∈ C m, π a ∈ C₀ m
  /-- The map is additive. -/
  reduce_add : ∀ m, ∀ a ∈ C m, ∀ b ∈ C m, π (a + b) = π a + π b
  /-- The map commutes with the differentials. -/
  reduce_d : ∀ m, ∀ a ∈ C m, π (d m a) = d₀ m (π a)
  /-- The kernel is the image of the endomorphism. -/
  eq_zero_iff : ∀ m, ∀ a ∈ C m, π a = 0 ↔ ∃ b ∈ C m, a = s b
  /-- The map is onto. -/
  exists_lift : ∀ m, ∀ y ∈ C₀ m, ∃ a ∈ C m, π a = y
  /-- The complex is complete. -/
  exists_limit : ∀ m, ∀ c : ℕ → A, (∀ i, c i ∈ C m) → ∃ L ∈ C m, ∀ k, ∃ r ∈ C m,
    L = (∑ i ∈ Finset.range k, s^[i] (c i)) + s^[k] r
  /-- The complex is separated. -/
  separated : ∀ m, ∀ a ∈ C m, (∀ k, ∃ r ∈ C m, a = s^[k] r) → a = 0

namespace IsReduction

variable {A₀ : Type*} [AddCommGroup A₀] {C₀ : ℤ → Set A₀} {d₀ : ℤ → A₀ → A₀} {s : A →+ A}
  {π : A → A₀} (h : IsReduction C d C₀ d₀ s π)
include h

/-- The reduction of zero is zero. -/
theorem reduce_zero : π 0 = 0 := by
  simpa using h.reduce_add 0 0 (h.complex.zero_mem 0) 0 (h.complex.zero_mem 0)

/-- The reduction of a difference. -/
theorem reduce_sub {m : ℤ} {a b : A} (ha : a ∈ C m) (hb : b ∈ C m) : π (a - b) = π a - π b := by
  have := h.reduce_add m (a - b) (h.complex.sub_mem m a ha b hb) b hb
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

/-- The iterates of the endomorphism keep the degree and commute with the differential. -/
theorem iterate_shift (k : ℕ) {m : ℤ} {a : A} (ha : a ∈ C m) :
    s^[k] a ∈ C m ∧ d m (s^[k] a) = s^[k] (d m a) := by
  induction k with
  | zero => exact ⟨ha, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih.2]
    exact ⟨h.shift_mem m _ ih.1, h.shift_d m _ ih.1⟩

end IsReduction

end IsComplexOn

/-- **Quasi-isomorphisms from their reductions.**  A chain map of separated complete complexes
that commutes with the endomorphisms is a quasi-isomorphism if its reduction is one. -/
theorem IsQuasiIsoOn.of_reduction {A B A₀ B₀ : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup A₀] [AddCommGroup B₀] {C : ℤ → Set A} {dC : ℤ → A → A} {D : ℤ → Set B}
    {dD : ℤ → B → B} {f : A → B} {C₀ : ℤ → Set A₀} {dC₀ : ℤ → A₀ → A₀} {D₀ : ℤ → Set B₀}
    {dD₀ : ℤ → B₀ → B₀} {f₀ : A₀ → B₀} {sA : A →+ A} {sB : B →+ B} {πA : A → A₀} {πB : B → B₀}
    (hC : IsComplexOn.IsReduction C dC C₀ dC₀ sA πA)
    (hD : IsComplexOn.IsReduction D dD D₀ dD₀ sB πB)
    (hf : ∀ m, ∀ c ∈ C m, f c ∈ D m) (hfsub : ∀ m, ∀ a ∈ C m, ∀ b ∈ C m, f (a - b) = f a - f b)
    (hfd : ∀ m, ∀ c ∈ C m, f (dC m c) = dD m (f c))
    (hfs : ∀ m, ∀ c ∈ C m, f (sA c) = sB (f c)) (hfπ : ∀ m, ∀ c ∈ C m, πB (f c) = f₀ (πA c))
    (h₀ : IsQuasiIsoOn C₀ dC₀ D₀ dD₀ f₀) : IsQuasiIsoOn C dC D dD f := by
  have f_zero : f 0 = 0 := by
    simpa using hfsub 0 0 (hC.complex.zero_mem 0) 0 (hC.complex.zero_mem 0)
  have f_neg : ∀ {m : ℤ} {a : A}, a ∈ C m → f (-a) = -f a := fun {m a} ha => by
    simpa [f_zero] using hfsub m 0 (hC.complex.zero_mem m) a ha
  have f_add : ∀ {m : ℤ} {a b : A}, a ∈ C m → b ∈ C m → f (a + b) = f a + f b :=
    fun {m a b} ha hb => by
      simpa [f_neg hb] using hfsub m a ha (-b) (hC.complex.neg_mem hb)
  -- the cone of the reduced map is acyclic
  have key₀ : ∀ m, ∀ c ∈ C₀ (m + 1), ∀ y ∈ D₀ m, dC₀ (m + 1) c = 0 →
      f₀ c + dD₀ m y = 0 → ∃ b ∈ C₀ m, ∃ z ∈ D₀ (m - 1),
        -dC₀ m b = c ∧ f₀ b + dD₀ (m - 1) z = y := by
    intro m c hc y hy hdc hcy
    have hy' : -y ∈ D₀ (m + 1 - 1) := by simpa using h₀.target.neg_mem hy
    obtain ⟨b, hb, hbc⟩ := h₀.exists_primitive (m + 1) c hc hdc (-y) hy' (by
      rw [show m + 1 - 1 = m by ring, h₀.target.map_neg hy, ← add_eq_zero_iff_eq_neg]
      exact hcy)
    rw [show m + 1 - 1 = m by ring] at hb hbc
    have hfb : f₀ b ∈ D₀ m := h₀.map_mem m b hb
    obtain ⟨c', hc', hdc', w, hw, hcw⟩ := h₀.exists_cocycle m (y + f₀ b)
      (h₀.target.add_mem hy hfb) (by
        rw [h₀.target.map_add hy hfb, ← h₀.map_d m b hb, hbc, add_comm, hcy])
    refine ⟨c' - b, h₀.source.sub_mem m c' hc' b hb, -w, h₀.target.neg_mem hw, ?_, ?_⟩
    · rw [h₀.source.d_sub m c' hc' b hb, hdc', hbc, zero_sub, neg_neg]
    · rw [h₀.map_sub m c' hc' b hb, h₀.target.map_neg hw, ← hcw]
      abel
  -- one step in the cone of the map
  have step : ∀ m, ∀ k : A × B, k.1 ∈ C (m + 1) ∧ k.2 ∈ D m ∧ dC (m + 1) k.1 = 0 ∧
      f k.1 + dD m k.2 = 0 → ∃ (l k' : A × B), l.1 ∈ C m ∧ l.2 ∈ D (m - 1) ∧
        (k'.1 ∈ C (m + 1) ∧ k'.2 ∈ D m ∧ dC (m + 1) k'.1 = 0 ∧ f k'.1 + dD m k'.2 = 0) ∧
          k.1 = -dC m l.1 + sA k'.1 ∧ k.2 = f l.1 + dD (m - 1) l.2 + sB k'.2 := by
    rintro m ⟨c, y⟩ ⟨hc, hy, hdc, hcy⟩
    dsimp only at hc hy hdc hcy ⊢
    obtain ⟨b₀, hb₀, z₀, hz₀, hbc₀, hby₀⟩ := key₀ m (πA c) (hC.map_mem _ c hc) (πB y)
      (hD.map_mem _ y hy) (by rw [← hC.reduce_d _ c hc, hdc, hC.reduce_zero]) (by
        rw [← hD.reduce_d m y hy, ← hfπ _ c hc,
          ← hD.reduce_add (m + 1) _ (hf _ c hc) _ (hD.complex.d_mem m y hy), hcy, hD.reduce_zero])
    obtain ⟨b, hb, rfl⟩ := hC.exists_lift m b₀ hb₀
    obtain ⟨z, hz, rfl⟩ := hD.exists_lift (m - 1) z₀ hz₀
    have hdb := hC.complex.d_mem m b hb
    have hdz := hD.complex.d_pred_mem hz
    have hfb := hf m b hb
    obtain ⟨c', hc', ec⟩ := (hC.eq_zero_iff (m + 1) (c + dC m b)
      (hC.complex.add_mem hc hdb)).1 (by
        rw [hC.reduce_add (m + 1) c hc _ hdb, hC.reduce_d m b hb, ← hbc₀, neg_add_cancel])
    obtain ⟨y', hy', ey⟩ := (hD.eq_zero_iff m (y - (f b + dD (m - 1) z))
      (hD.complex.sub_mem m y hy _ (hD.complex.add_mem hfb hdz))).1 (by
        rw [hD.reduce_sub hy (hD.complex.add_mem hfb hdz), hD.reduce_add m _ hfb _ hdz,
          hfπ m b hb, hD.reduce_d _ z hz, hby₀, sub_self])
    refine ⟨(b, z), (c', y'), hb, hz, ⟨hc', hy', ?_, ?_⟩, ?_, ?_⟩
    · refine hC.shift_injective ?_
      rw [← hC.shift_d _ c' hc', ← ec, hC.complex.map_add hc hdb, hdc,
        hC.complex.d_d m b hb, add_zero, map_zero]
    · refine hD.shift_injective ?_
      rw [map_add, ← hfs _ c' hc', ← hD.shift_d m y' hy', ← ec, ← ey, f_add hc hdb, hfd m b hb,
        hD.complex.d_sub m y hy _ (hD.complex.add_mem hfb hdz), hD.complex.map_add hfb hdz,
        hD.complex.d_d_pred hz, add_zero, map_zero, ← hcy]
      abel
    · rw [← ec]; abel
    · rw [← ey]; abel
  -- the cone of the map is acyclic
  have key : ∀ m, ∀ c ∈ C (m + 1), ∀ y ∈ D m, dC (m + 1) c = 0 →
      f c + dD m y = 0 → ∃ b ∈ C m, ∃ z ∈ D (m - 1), -dC m b = c ∧ f b + dD (m - 1) z = y := by
    intro m c hc y hy hdc hcy
    choose! l nxt hl₁ hl₂ hnxt hstep₁ hstep₂ using step m
    let k : ℕ → A × B := fun i => nxt^[i] (c, y)
    have hk : ∀ i, (k i).1 ∈ C (m + 1) ∧ (k i).2 ∈ D m ∧ dC (m + 1) (k i).1 = 0 ∧
        f (k i).1 + dD m (k i).2 = 0 := fun i => by
      induction i with
      | zero => exact ⟨hc, hy, hdc, hcy⟩
      | succ i ih =>
        simp only [k, Function.iterate_succ_apply']
        exact hnxt _ ih
    obtain ⟨L, hL, hLk⟩ := hC.exists_limit m (fun i => (l (k i)).1) fun i => hl₁ _ (hk i)
    obtain ⟨Z, hZ, hZk⟩ := hD.exists_limit (m - 1) (fun i => (l (k i)).2) fun i => hl₂ _ (hk i)
    -- the partial sums
    have part : ∀ i, ∃ bs ∈ C m, ∃ zs ∈ D (m - 1),
        bs = ∑ j ∈ Finset.range i, sA^[j] (l (k j)).1 ∧
        zs = ∑ j ∈ Finset.range i, sB^[j] (l (k j)).2 ∧
        c = -dC m bs + sA^[i] (k i).1 ∧ y = f bs + dD (m - 1) zs + sB^[i] (k i).2 := fun i => by
      induction i with
      | zero =>
        exact ⟨0, hC.complex.zero_mem m, 0, hD.complex.zero_mem _, by simp, by simp,
          by simp [k, hC.complex.map_zero], by simp [k, f_zero, hD.complex.map_zero]⟩
      | succ i ih =>
        obtain ⟨bs, hbs, zs, hzs, ebs, ezs, ec, ey⟩ := ih
        obtain ⟨hb, hbd⟩ := hC.iterate_shift i (hl₁ _ (hk i))
        obtain ⟨hz, hzd⟩ := hD.iterate_shift i (hl₂ _ (hk i))
        have hfit : f (sA^[i] (l (k i)).1) = sB^[i] (f (l (k i)).1) := by
          clear hb hbd hz hzd ebs ezs ec ey
          suffices ∀ j, f (sA^[j] (l (k i)).1) = sB^[j] (f (l (k i)).1) from this i
          intro j
          induction j with
          | zero => rfl
          | succ j ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              hfs m _ (hC.iterate_shift j (hl₁ _ (hk i))).1, ih]
        refine ⟨_, hC.complex.add_mem hbs hb, _, hD.complex.add_mem hzs hz,
          by rw [Finset.sum_range_succ, ebs], by rw [Finset.sum_range_succ, ezs], ?_, ?_⟩
        · have e := congrArg sA^[i] (hstep₁ _ (hk i))
          rw [iterate_map_add, iterate_map_neg, ← hbd] at e
          rw [hC.complex.map_add hbs hb, show k (i + 1) = nxt (k i) from
            Function.iterate_succ_apply' nxt i (c, y), Function.iterate_succ_apply, ec, e]
          abel
        · have e := congrArg sB^[i] (hstep₂ _ (hk i))
          rw [iterate_map_add, iterate_map_add, ← hfit, ← hzd] at e
          rw [f_add hbs hb, hD.complex.map_add hzs hz, show k (i + 1) = nxt (k i) from
            Function.iterate_succ_apply' nxt i (c, y), Function.iterate_succ_apply, ey, e]
          abel
    refine ⟨L, hL, Z, hZ, sub_eq_zero.1 (hC.separated (m + 1) _
      (hC.complex.sub_mem _ _ (hC.complex.neg_mem (hC.complex.d_mem m L hL)) c hc) fun i => ?_),
      sub_eq_zero.1 (hD.separated m _ (hD.complex.sub_mem m _
        (hD.complex.add_mem (hf m L hL) (hD.complex.d_pred_mem hZ)) y hy) fun i => ?_)⟩
    · obtain ⟨bs, hbs, zs, hzs, ebs, ezs, ec, ey⟩ := part i
      obtain ⟨r, hr, er⟩ := hLk i
      obtain ⟨hri, hrd⟩ := hC.iterate_shift i hr
      refine ⟨-dC m r - (k i).1, hC.complex.sub_mem _ _
        (hC.complex.neg_mem (hC.complex.d_mem m r hr)) _ (hk i).1, ?_⟩
      rw [er, ← ebs, hC.complex.map_add hbs hri, hrd, iterate_map_sub, iterate_map_neg]
      nth_rw 1 [ec]
      abel
    · obtain ⟨bs, hbs, zs, hzs, ebs, ezs, ec, ey⟩ := part i
      obtain ⟨r, hr, er⟩ := hLk i
      obtain ⟨t, ht, et⟩ := hZk i
      obtain ⟨hti, htd⟩ := hD.iterate_shift i ht
      have hfit : ∀ j, f (sA^[j] r) = sB^[j] (f r) := fun j => by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            hfs m _ (hC.iterate_shift j hr).1, ih]
      refine ⟨f r + dD (m - 1) t - (k i).2, hD.complex.sub_mem m _
        (hD.complex.add_mem (hf m r hr) (hD.complex.d_pred_mem ht)) _ (hk i).2.1, ?_⟩
      rw [er, et, ← ebs, ← ezs, f_add hbs (hC.iterate_shift i hr).1,
        hD.complex.map_add hzs hti, htd, hfit, iterate_map_sub, iterate_map_add]
      nth_rw 1 [ey]
      abel
  refine ⟨hC.complex, hD.complex, hf, hfsub, hfd, fun m x hx hdx => ?_,
    fun m c hc hdc y hy hcy => ?_⟩
  · obtain ⟨b, hb, z, hz, hdb, hbz⟩ := key m 0 (hC.complex.zero_mem _) x hx
      (hC.complex.map_zero _) (by rw [f_zero, hdx, add_zero])
    refine ⟨b, hb, by simpa using hdb, -z, hD.complex.neg_mem hz, ?_⟩
    rw [hD.complex.map_neg hz, ← hbz]
    abel
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by ring⟩
    rw [show n + 1 - 1 = n by ring] at hy hcy ⊢
    obtain ⟨b, hb, -, -, hdb, -⟩ := key n c hc (-y) (hD.complex.neg_mem hy) hdc (by
      rw [hD.complex.map_neg hy, hcy, add_neg_cancel])
    exact ⟨-b, hC.complex.neg_mem hb, by rw [hC.complex.map_neg hb, hdb]⟩

namespace SeriesDescent

/-- An additive map each of whose coefficients depends on finitely many commutes with sums that
are finite index by index. -/
theorem map_finsum_apply {α β J : Type*} {P : α → Type*} {Q : β → Type*}
    [∀ a, AddCommGroup (P a)] [∀ b, AddCommGroup (Q b)] {T : Set (∀ a, P a)}
    (h0 : 0 ∈ T) (hadd : ∀ x ∈ T, ∀ y ∈ T, x + y ∈ T)
    (hsum : ∀ x : J → ∀ a, P a, (∀ j, x j ∈ T) → (∀ a, {j | x j a ≠ 0}.Finite) →
      (fun a => ∑ᶠ j, x j a) ∈ T)
    {G : (∀ a, P a) → ∀ b, Q b} (hG : ∀ x ∈ T, ∀ y ∈ T, G (x + y) = G x + G y)
    {dep : β → Finset α} (hdep : ∀ x ∈ T, ∀ b, (∀ a ∈ dep b, x a = 0) → G x b = 0)
    {x : J → ∀ a, P a} (hx : ∀ j, x j ∈ T) (hfin : ∀ a, {j | x j a ≠ 0}.Finite) (b : β) :
    G (fun a => ∑ᶠ j, x j a) b = ∑ᶠ j, G (x j) b := by
  classical
  have hG0 : G 0 = 0 := by simpa using hG 0 h0 0 h0
  have hF : (⋃ a ∈ dep b, {j | x j a ≠ 0}).Finite :=
    (dep b).finite_toSet.biUnion fun a _ => hfin a
  set F := hF.toFinset with hFdef
  let rest : J → ∀ a, P a := fun j => if j ∈ F then 0 else x j
  have hrest : ∀ j, rest j ∈ T := fun j => by dsimp only [rest]; split_ifs; exacts [h0, hx j]
  have hrfin : ∀ a, {j | rest j a ≠ 0}.Finite := fun a =>
    (hfin a).subset fun j hj => by
      simp only [Set.mem_ofPred_eq, rest] at hj ⊢
      split_ifs at hj
      · exact absurd rfl hj
      · exact hj
  have hzero : ∀ a ∈ dep b, (∑ᶠ j, rest j a) = 0 := fun a ha => finsum_eq_zero_of_forall_eq_zero
    fun j => by
      dsimp only [rest]
      split_ifs with h
      · rfl
      · by_contra hne
        exact h (hF.mem_toFinset.2 (Set.mem_biUnion ha hne))
  have hsumF : ∀ s : Finset J, ∑ j ∈ s, x j ∈ T ∧ G (∑ j ∈ s, x j) = ∑ j ∈ s, G (x j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [h0, hG0]
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      exact ⟨hadd _ (hx j) _ ih.1, by rw [hG _ (hx j) _ ih.1, ih.2]⟩
  have hsplit : (fun a => ∑ᶠ j, x j a) = ∑ j ∈ F, x j + fun a => ∑ᶠ j, rest j a := by
    funext a
    rw [Pi.add_apply, Finset.sum_apply]
    have e : ∀ j, x j a = (if j ∈ F then x j a else 0) + rest j a := fun j => by
      dsimp only [rest]; split_ifs <;> simp
    have hfF : (Function.support fun j => if j ∈ F then x j a else 0).Finite :=
      F.finite_toSet.subset fun j hj => by
        by_contra h
        exact hj (if_neg fun hjF => h (Finset.mem_coe.2 hjF))
    rw [finsum_congr e, finsum_add_distrib hfF (hrfin a)]
    congr 1
    rw [finsum_eq_sum_of_support_subset _ (s := F) fun j hj => by
      by_contra h
      exact hj (if_neg fun hjF => h (Finset.mem_coe.2 hjF))]
    exact Finset.sum_congr rfl fun j hj => if_pos hj
  rw [hsplit, hG _ (hsumF F).1 _ (hsum rest hrest hrfin), Pi.add_apply, (hsumF F).2,
    hdep _ (hsum rest hrest hrfin) b hzero, add_zero, Finset.sum_apply,
    finsum_eq_sum_of_support_subset _ (s := F) fun j hj => ?_]
  by_contra h
  exact hj (hdep _ (hx j) b fun a ha => by
    by_contra hne
    exact h (hF.mem_toFinset.2 (Set.mem_biUnion ha hne)))

variable {X : Type w} [TopologicalSpace X] {α : Type u} {P : α → Type v} [∀ a, AddCommGroup (P a)]

/-- Complexes of series that grow with the open set, have sums that are finite index by index, and
whose differential commutes with these sums, each coefficient depending on finitely many. -/
structure IsSummableComplex (S : Opens X → ℤ → Set (∀ a, P a)) (d : (∀ a, P a) → ∀ a, P a)
    (dep : α → Finset α) : Prop where
  /-- Each open set has a complex. -/
  complex : ∀ U, IsComplexOn (S U) fun _ => d
  /-- The pieces grow with the open set. -/
  mono : ∀ {U V}, U ≤ V → ∀ q, S U q ⊆ S V q
  /-- Each coefficient of the differential depends on finitely many. -/
  d_dep : ∀ U q, ∀ x ∈ S U q, ∀ a, (∀ b ∈ dep a, x b = 0) → d x a = 0
  /-- The pieces have sums that are finite index by index. -/
  sum_mem : ∀ U q (J : Type w) (x : J → ∀ a, P a), (∀ j, x j ∈ S U q) →
    (∀ a, {j | x j a ≠ 0}.Finite) → (fun a => ∑ᶠ j, x j a) ∈ S U q
  /-- The differential commutes with these sums. -/
  d_sum : ∀ U q (J : Type w) (x : J → ∀ a, P a), (∀ j, x j ∈ S U q) →
    (∀ a, {j | x j a ≠ 0}.Finite) → ∀ a, d (fun a => ∑ᶠ j, x j a) a = ∑ᶠ j, d (x j) a

variable {ι : Type w} {S : Opens X → ℤ → Set (∀ a, P a)} {d : (∀ a, P a) → ∀ a, P a}
  {dep : α → Finset α} {V : ι → Opens X} {m : ℤ} {c : CechFamily (∀ a, P a) ι}

/-- The terms of the horizontal part of the differential at a tuple. -/
def faceTerm (c : CechFamily (∀ a, P a) ι) (p : ℕ) (i : Fin (p + 1) → ι) (t : Fin (p + 2) × ι) :
    ∀ a, P a :=
  ((t.1 : ℕ) : ℤ).negOnePow • c (p + 1) (Fin.insertNth t.1 t.2 i)

/-- Finitely many of these terms are nonzero at each index. -/
theorem finite_faceTerm (hc : IsCechCochain S V m c) (p : ℕ) (i : Fin (p + 1) → ι) (a : α) :
    {t | faceTerm c p i t a ≠ 0}.Finite := by
  have hJ : {J : Fin (p + 1 + 1) → ι | c (p + 1) J a ≠ 0}.Finite :=
    (hc.2 a).preimage (f := fun J => (⟨p + 1, J⟩ : Σ p : ℕ, Fin (p + 1) → ι))
      fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2
  refine ((Set.finite_univ.prod hJ).image
    fun qJ : Fin (p + 2) × (Fin (p + 2) → ι) => (qJ.1, qJ.2 qJ.1)).subset fun t ht =>
      ⟨(t.1, Fin.insertNth t.1 t.2 i), ⟨Set.mem_univ _, fun h => ht ?_⟩, ?_⟩
  · simp only [faceTerm, Pi.smul_apply]
    rw [h, smul_zero]
  · simp

/-- The differential at a tuple, as one sum. -/
theorem cechDifferential_eq (hc : IsCechCochain S V m c) (d : (∀ a, P a) → ∀ a, P a) (p : ℕ)
    (i : Fin (p + 1) → ι) : cechDifferential d m c p i =
      d (c p i) + m.negOnePow • fun a => ∑ᶠ t, faceTerm c p i t a := by
  funext a
  simp only [cechDifferential, Pi.add_apply, Pi.smul_apply]
  rw [finsum_curry _ (finite_faceTerm hc p i a), finsum_eq_sum_of_fintype]
  rfl

/-- The sum of the signs of faces, as the boundary of a chain. -/
theorem finsum_faceTerm (hc : IsCechCochain S V m c) (p : ℕ) (i : Fin (p + 1) → ι) (a : α) :
    ∑ᶠ t, faceTerm c p i t a = Cech.boundary ℤ p (toFamily c hc.2 (p + 1) a) i := by
  rw [Cech.boundary_apply_eq_finsum, finsum_curry _ (finite_faceTerm hc p i a),
    finsum_eq_sum_of_fintype]
  rfl

/-- Finitely many tuples of a cochain are nonzero at some index of a finite set. -/
theorem finite_exists_mem (hc : IsCechCochain S V m c) (s : Finset α) :
    {σ : Σ p : ℕ, Fin (p + 1) → ι | ∃ a ∈ s, c σ.1 σ.2 a ≠ 0}.Finite :=
  (s.finite_toSet.biUnion fun a _ => hc.2 a).subset fun _ ⟨_, ha, h⟩ => Set.mem_biUnion ha h

variable (hS : IsSummableComplex S d dep)
include hS

/-- The terms lie in the piece of the tuple. -/
theorem faceTerm_mem (hc : IsCechCochain S V m c) (p : ℕ) (i : Fin (p + 1) → ι)
    (t : Fin (p + 2) × ι) : faceTerm c p i t ∈ S (⨅ j, V (i j)) (m + p + 1) := by
  have hle : ⨅ j, V ((Fin.insertNth t.1 t.2 i : Fin (p + 2) → ι) j) ≤ ⨅ j, V (i j) :=
    le_iInf fun k => (iInf_le _ (Fin.succAbove t.1 k)).trans (by simp)
  refine (hS.complex _).units_smul_mem _ (hS.mono hle _ ?_)
  rw [show m + p + 1 = m + ((p + 1 : ℕ) : ℤ) by push_cast; ring]
  exact hc.1 (p + 1) _

/-- The differential takes cochains to cochains. -/
theorem isCechCochain_cechDifferential (hc : IsCechCochain S V m c) :
    IsCechCochain S V (m + 1) (cechDifferential d m c) := by
  refine ⟨fun p i => ?_, fun a => ?_⟩
  · rw [cechDifferential_eq hc, show m + 1 + (p : ℤ) = m + p + 1 by ring]
    exact (hS.complex _).add_mem ((hS.complex _).d_mem _ _ (hc.1 p i))
      ((hS.complex _).units_smul_mem _ (hS.sum_mem _ _ _ _ (faceTerm_mem hS hc p i)
        (finite_faceTerm hc p i)))
  · have hface : ∀ σ' : Σ p : ℕ, Fin (p + 1) → ι, {σ : Σ p : ℕ, Fin (p + 1) → ι |
        ∃ t : Fin (σ.1 + 2) × ι, σ' = ⟨σ.1 + 1, Fin.insertNth t.1 t.2 σ.2⟩}.Finite := by
      rintro ⟨n, J⟩
      rcases n with _ | p
      · refine Set.finite_empty.subset ?_
        rintro σ ⟨t, h⟩
        exact absurd (congrArg Sigma.fst h) (Nat.succ_ne_zero _).symm
      · refine (Set.finite_range fun q : Fin (p + 2) =>
          (⟨p, J ∘ q.succAbove⟩ : Σ p : ℕ, Fin (p + 1) → ι)).subset ?_
        rintro ⟨p', i⟩ ⟨t, h⟩
        obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
        obtain rfl : p = p' := Nat.succ_injective h₁
        exact ⟨t.1, by rw [eq_of_heq h₂]; simp [Function.comp_def]⟩
    refine ((finite_exists_mem hc (dep a)).union
      ((hc.2 a).biUnion fun σ' _ => hface σ')).subset fun σ hσ => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists] at h
    refine hσ ?_
    rw [cechDifferential_eq hc, Pi.add_apply,
      hS.d_dep _ _ _ (hc.1 σ.1 σ.2) a fun b hb => not_not.1 fun hne => h.1 b ⟨hb, hne⟩,
      Pi.smul_apply, finsum_eq_zero_of_forall_eq_zero fun t => not_not.1 fun hne => ?_]
    · simp
    · exact h.2 ⟨σ.1 + 1, Fin.insertNth t.1 t.2 σ.2⟩ (fun hz => hne (by
        simp only [faceTerm, Pi.smul_apply]
        rw [hz, smul_zero])) t rfl

/-- **The completed Čech complex is a complex.** -/
theorem isComplexOn_cech : IsComplexOn (fun m => {c | IsCechCochain S V m c})
    (fun m => cechDifferential d m) := by
  have hsub : ∀ {m c c'}, IsCechCochain S V m c → IsCechCochain S V m c' →
      IsCechCochain S V m (c - c') := fun {m c c'} hc hc' =>
    ⟨fun p i => (hS.complex _).sub_mem _ _ (hc.1 p i) _ (hc'.1 p i),
      fun a => ((hc.2 a).union (hc'.2 a)).subset fun σ hσ => by
        by_contra h
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
        exact hσ (by simp [h.1, h.2])⟩
  refine ⟨fun m => ⟨fun p i => (hS.complex _).zero_mem _, fun a => by simp⟩,
    fun m c hc c' hc' => hsub hc hc', fun m c hc => isCechCochain_cechDifferential hS hc,
    fun m c hc c' hc' => ?_, fun m c hc => ?_⟩
  · funext p i
    show cechDifferential d m (c - c') p i =
      cechDifferential d m c p i - cechDifferential d m c' p i
    rw [cechDifferential_eq (hsub hc hc'), cechDifferential_eq hc, cechDifferential_eq hc',
      show (c - c') p i = c p i - c' p i from rfl,
      (hS.complex _).d_sub (m + p) _ (hc.1 p i) _ (hc'.1 p i)]
    have e : (fun a => ∑ᶠ t, faceTerm (c - c') p i t a) =
        (fun a => ∑ᶠ t, faceTerm c p i t a) - fun a => ∑ᶠ t, faceTerm c' p i t a := by
      funext a
      rw [Pi.sub_apply, ← finsum_sub_distrib (finite_faceTerm hc p i a)
        (finite_faceTerm hc' p i a)]
      exact finsum_congr fun t => by simp [faceTerm, smul_sub]
    rw [e, smul_sub]
    abel
  · funext p i
    show cechDifferential d (m + 1) (cechDifferential d m c) p i = 0
    have hc₁ := isCechCochain_cechDifferential hS hc
    set B := fun a => ∑ᶠ t, faceTerm c p i t a with hBdef
    have hB : B ∈ S (⨅ j, V (i j)) (m + p + 1) :=
      hS.sum_mem _ _ _ _ (faceTerm_mem hS hc p i) (finite_faceTerm hc p i)
    -- the two parts of the faces of the differential
    have hface : ∀ t, faceTerm (cechDifferential d m c) p i t = d (faceTerm c p i t) +
        m.negOnePow • fun a => ((t.1 : ℕ) : ℤ).negOnePow •
          ∑ᶠ t', faceTerm c (p + 1) (Fin.insertNth t.1 t.2 i) t' a := fun t => by
      rw [faceTerm, cechDifferential_eq hc, smul_add]
      refine congrArg₂ (· + ·) ?_ (funext fun a => ?_)
      swap
      · simp only [Pi.smul_apply]
        rcases Int.units_eq_one_or m.negOnePow with h | h <;>
          rcases Int.units_eq_one_or ((t.1 : ℕ) : ℤ).negOnePow with h' | h' <;>
            simp [h, h', Units.smul_def]
      exact ((hS.complex _).map_units_smul (m := m + ((p + 1 : ℕ) : ℤ)) _ (hc.1 (p + 1) _)).symm
    funext a
    have hfin₁ : (Function.support fun t => d (faceTerm c p i t) a).Finite :=
      ((dep a).finite_toSet.biUnion fun b _ => finite_faceTerm hc p i b).subset fun t ht => by
        by_contra h
        simp only [Set.mem_iUnion, not_exists] at h
        exact ht (hS.d_dep _ _ _ (faceTerm_mem hS hc p i t) a fun b hb =>
          not_not.1 (h b hb))
    have hfin₂ : (Function.support fun t : Fin (p + 2) × ι => ((t.1 : ℕ) : ℤ).negOnePow •
        ∑ᶠ t', faceTerm c (p + 1) (Fin.insertNth t.1 t.2 i) t' a).Finite := by
      refine ((finite_faceTerm hc₁ p i a).union hfin₁).subset fun t ht => ?_
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, Function.mem_support, not_or, not_not,
        hface] at h
      rw [Pi.add_apply, h.2, zero_add, Pi.smul_apply, smul_eq_zero_iff_eq] at h
      exact ht h.1
    have hfaceSum : ∑ᶠ t, faceTerm (cechDifferential d m c) p i t a = d B a := by
      rw [hS.d_sum _ _ _ _ (faceTerm_mem hS hc p i) (finite_faceTerm hc p i) a,
        finsum_congr fun t => congrFun (hface t) a]
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [finsum_add_distrib hfin₁ (hfin₂.subset fun t ht h => ht (by simp only [h, smul_zero]))]
      have hBB : ∑ᶠ t : Fin (p + 2) × ι, ((t.1 : ℕ) : ℤ).negOnePow •
          ∑ᶠ t', faceTerm c (p + 1) (Fin.insertNth t.1 t.2 i) t' a = 0 := by
        rw [finsum_congr fun t : Fin (p + 2) × ι => congrArg _
          (finsum_faceTerm hc (p + 1) (Fin.insertNth t.1 t.2 i) a), finsum_curry _ (by
            refine hfin₂.subset fun t ht => ?_
            simp only [Function.mem_support] at ht ⊢
            rwa [finsum_faceTerm hc]), finsum_eq_sum_of_fintype,
          ← Cech.boundary_apply_eq_finsum, Cech.boundary_boundary]
        rfl
      rw [← smul_finsum' m.negOnePow hfin₂, hBB, smul_zero, add_zero]
    rw [cechDifferential_eq hc₁, cechDifferential_eq hc, ← hBdef,
      (hS.complex _).map_add (m := m + p + 1) ((hS.complex _).d_mem _ _ (hc.1 p i))
        ((hS.complex _).units_smul_mem _ hB), (hS.complex _).map_units_smul _ hB,
      (hS.complex _).d_d (m + p) _ (hc.1 p i), zero_add]
    simp only [Pi.add_apply, Pi.smul_apply, hfaceSum, Int.negOnePow_succ, Pi.zero_apply]
    simp [Units.smul_def]

omit hS in
/-- The tuples of length one of a cochain, finitely many for each index. -/
theorem finite_single (hc : IsCechCochain S V m c) (a : α) :
    {j | c 0 (fun _ => j) a ≠ 0}.Finite :=
  (hc.2 a).preimage (f := fun j => (⟨0, fun _ => j⟩ : Σ p : ℕ, Fin (p + 1) → ι))
    fun _ _ _ _ h => congrFun (eq_of_heq (Sigma.mk.inj h).2) 0

/-- The tuples of length one lie in the complex of the whole. -/
theorem single_mem {U : Opens X} (hV : ∀ j, V j ≤ U) (hc : IsCechCochain S V m c) (j : ι) :
    c 0 (fun _ => j) ∈ S U m := by
  simpa using hS.mono ((iInf_le _ (0 : Fin 1)).trans (hV j)) _ (hc.1 0 fun _ => j)

/-- **The augmentation is a chain map** to the complex of the whole. -/
theorem cechAugmentation_map {U : Opens X} (hV : ∀ j, V j ≤ U) (hc : IsCechCochain S V m c) :
    cechAugmentation c ∈ S U m ∧
      cechAugmentation (cechDifferential d m c) = d (cechAugmentation c) ∧
      ∀ c', IsCechCochain S V m c' →
        cechAugmentation (c - c') = cechAugmentation c - cechAugmentation c' := by
  refine ⟨hS.sum_mem U m ι _ (single_mem hS hV hc) (finite_single hc), funext fun a => ?_,
    fun c' hc' => funext fun a =>
      finsum_sub_distrib (finite_single hc a) (finite_single hc' a)⟩
  show ∑ᶠ j, cechDifferential d m c 0 (fun _ => j) a = d (fun a => ∑ᶠ j, c 0 (fun _ => j) a) a
  rw [hS.d_sum U m ι _ (single_mem hS hV hc) (finite_single hc) a]
  have hfin₁ : (Function.support fun j => d (c 0 fun _ => j) a).Finite :=
    ((dep a).finite_toSet.biUnion fun b _ => finite_single hc b).subset fun j hj => by
      by_contra h
      simp only [Set.mem_iUnion, not_exists] at h
      exact hj (hS.d_dep U m _ (single_mem hS hV hc j) a fun b hb => not_not.1 (h b hb))
  have hfin₂ : (Function.support fun j =>
      Cech.boundary ℤ 0 (toFamily c hc.2 1 a) (fun _ => j)).Finite :=
    (Cech.boundary ℤ 0 (toFamily c hc.2 1 a)).hasFiniteSupport.preimage
      fun _ _ _ _ h => congrFun h 0
  rw [finsum_congr fun j => congrFun (cechDifferential_eq hc d 0 fun _ => j) a]
  simp only [Pi.add_apply, Pi.smul_apply, finsum_faceTerm hc]
  rw [finsum_add_distrib hfin₁ (hfin₂.subset fun j hj h => hj (by simp only [h, smul_zero])),
    ← smul_finsum' m.negOnePow hfin₂, ← Cech.augmentation_eq_finsum, Cech.augmentation_boundary,
    smul_zero, add_zero]

/-- An additive map between complexes of series that commutes with the differentials, each
coefficient depending on finitely many, is a map of completed Čech complexes. -/
theorem isCechCochain_map {β : Type u'} {Q : β → Type v'} [∀ b, AddCommGroup (Q b)]
    {S' : Opens X → ℤ → Set (∀ b, Q b)} {d' : (∀ b, Q b) → ∀ b, Q b}
    {G : (∀ a, P a) → ∀ b, Q b} {dep' : β → Finset α}
    (hG : ∀ U q, ∀ x ∈ S U q, G x ∈ S' U q ∧ G (d x) = d' (G x) ∧
      ∀ y ∈ S U q, G (x + y) = G x + G y)
    (hdep : ∀ U q, ∀ x ∈ S U q, ∀ b, (∀ a ∈ dep' b, x a = 0) → G x b = 0)
    (hc : IsCechCochain S V m c) :
    IsCechCochain S' V m (fun p i => G (c p i)) ∧
      (fun p i => G (cechDifferential d m c p i)) =
        cechDifferential d' m (fun p i => G (c p i)) := by
  have hc' : IsCechCochain S' V m (fun p i => G (c p i)) :=
    ⟨fun p i => (hG _ _ _ (hc.1 p i)).1, fun b => (finite_exists_mem hc (dep' b)).subset
      fun σ hσ => by
        by_contra h
        simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at h
        exact hσ (hdep _ _ _ (hc.1 σ.1 σ.2) b h)⟩
  refine ⟨hc', funext fun p => funext fun i => ?_⟩
  have hF := hS.complex (⨅ j, V (i j))
  have hGz : ∀ U q, G 0 = 0 := fun U q => by
    simpa using (hG U q 0 ((hS.complex U).zero_mem q)).2.2 0 ((hS.complex U).zero_mem q)
  have hGu : ∀ U q (u : ℤˣ), ∀ x ∈ S U q, G (u • x) = u • G x := fun U q u x hx => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · have e := (hG U q x hx).2.2 (-x) ((hS.complex U).neg_mem hx)
      rw [add_neg_cancel, hGz U q] at e
      rw [Units.smul_def, Units.smul_def]
      simpa using eq_neg_of_add_eq_zero_right e.symm
  have hsum := hS.sum_mem _ _ _ _ (faceTerm_mem hS hc p i) (finite_faceTerm hc p i)
  rw [cechDifferential_eq hc, cechDifferential_eq hc',
    (hG _ _ _ (hF.d_mem _ _ (hc.1 p i))).2.2 _ (hF.units_smul_mem _ hsum),
    (hG _ _ _ (hc.1 p i)).2.1, hGu _ _ _ _ hsum]
  congr 2
  funext b
  rw [map_finsum_apply (T := S (⨅ j, V (i j)) (m + p + 1)) (hF.zero_mem _)
    (fun x hx y hy => hF.add_mem hx hy) (hS.sum_mem _ _ _)
    (fun x hx => (hG _ _ x hx).2.2) (hdep _ _) (faceTerm_mem hS hc p i) (finite_faceTerm hc p i) b]
  refine finsum_congr fun t => ?_
  rw [faceTerm, faceTerm, hGu _ _ _ _ (hc.1 (p + 1) _)]

end SeriesDescent

open SeriesDescent

/-- **Descent from the reduction.**  Complexes of series with an injective shift, complete for it,
and a map onto complexes that satisfy descent whose kernel is the image of the shift, satisfy
descent, when all these maps and the lifts are finite index by index. -/
theorem satisfiesSeriesDescent_of_reduction {X : Type w} [TopologicalSpace X] {α : Type u}
    {β : Type u'} {P : α → Type v} {P₀ : β → Type v'} [∀ a, AddCommGroup (P a)]
    [∀ b, AddCommGroup (P₀ b)] {S : Opens X → ℤ → Set (∀ a, P a)}
    {S₀ : Opens X → ℤ → Set (∀ b, P₀ b)} {d : (∀ a, P a) → ∀ a, P a}
    {d₀ : (∀ b, P₀ b) → ∀ b, P₀ b} {shift : (∀ a, P a) →+ ∀ a, P a}
    {π : (∀ a, P a) → ∀ b, P₀ b} {dep : α → Finset α} {dep₀ : β → Finset α}
    {depShift depUnshift : α → Finset α} {depLift : α → Finset β} {level : α → ℕ}
    (hS : ∀ U, IsComplexOn (S U) fun _ => d) (hmono : ∀ {U V}, U ≤ V → ∀ q, S U q ⊆ S V q)
    (hd : ∀ U q, ∀ x ∈ S U q, ∀ a, (∀ b ∈ dep a, x b = 0) → d x a = 0)
    (hsum : ∀ U q (J : Type w) (x : J → ∀ a, P a), (∀ j, x j ∈ S U q) →
      (∀ a, {j | x j a ≠ 0}.Finite) → (fun a => ∑ᶠ j, x j a) ∈ S U q)
    (hdsum : ∀ U q (J : Type w) (x : J → ∀ a, P a), (∀ j, x j ∈ S U q) →
      (∀ a, {j | x j a ≠ 0}.Finite) →
        ∀ a, d (fun a => ∑ᶠ j, x j a) a = ∑ᶠ j, d (x j) a)
    (hπ : ∀ U q, ∀ x ∈ S U q, π x ∈ S₀ U q ∧ π (d x) = d₀ (π x) ∧
      ∀ y ∈ S U q, π (x + y) = π x + π y)
    (hπ₀ : ∀ U q, ∀ x ∈ S U q, ∀ b, (∀ a ∈ dep₀ b, x a = 0) → π x b = 0)
    (hshift : ∀ U q, ∀ x ∈ S U q, shift x ∈ S U q ∧ d (shift x) = shift (d x))
    (hunshift : ∀ x a, (∀ b ∈ depUnshift a, shift x b = 0) → x a = 0)
    (hker : ∀ U q, ∀ x ∈ S U q, π x = 0 ↔ ∃ y ∈ S U q, x = shift y)
    (hdepShift : ∀ x a, (∀ b ∈ depShift a, x b = 0) → shift x a = 0)
    (hlevel : ∀ x a i, level a < i → (shift^[i]) x a = 0)
    (hlift : ∀ U q, ∀ y ∈ S₀ U q, ∃ x ∈ S U q, π x = y ∧
      ∀ a, (∀ b ∈ depLift a, y b = 0) → x a = 0)
    (h₀ : SatisfiesSeriesDescent S₀ d₀) : SatisfiesSeriesDescent S d := by
  intro U ι V hV
  have hsc : IsSummableComplex S d dep := ⟨hS, hmono, hd, hsum, hdsum⟩
  have hinj : Function.Injective shift := fun x y h => funext fun a =>
    sub_eq_zero.1 (hunshift (x - y) a fun b _ => by rw [map_sub, h, sub_self]; rfl)
  -- sums of shifted sequences
  let series : (ℕ → ∀ a, P a) → ∀ a, P a := fun c a =>
    ∑ i ∈ Finset.range (level a + 1), shift^[i] (c i) a
  have hseries : ∀ c : ℕ → ∀ a, P a, series c = fun a => ∑ᶠ i : ULift.{w} ℕ,
      shift^[i.down] (c i.down) a := fun c => funext fun a => by
    rw [show (∑ᶠ i : ULift.{w} ℕ, shift^[i.down] (c i.down) a) = ∑ᶠ i : ℕ, shift^[i] (c i) a
        from finsum_comp_equiv Equiv.ulift (f := fun i : ℕ => shift^[i] (c i) a),
      finsum_eq_sum_of_support_subset _ (s := Finset.range (level a + 1)) fun i hi =>
        Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun h => hi (hlevel (c i) a i h)))]
  have hfinlvl : ∀ (c : ℕ → ∀ a, P a) a,
      {i : ULift.{w} ℕ | shift^[i.down] (c i.down) a ≠ 0}.Finite := fun c a =>
    ((Set.finite_Iic (level a)).preimage ULift.down_injective.injOn).subset fun i hi =>
      not_lt.1 fun h => hi (hlevel _ a _ h)
  have hshiftsum : ∀ k, ∀ (J : Type w) (x : J → ∀ a, P a), (∀ a, {j | x j a ≠ 0}.Finite) →
      (∀ a, {j | shift^[k] (x j) a ≠ 0}.Finite) ∧
        ∀ a, shift^[k] (fun a => ∑ᶠ j, x j a) a = ∑ᶠ j, shift^[k] (x j) a := fun k J x hx => by
    induction k with
    | zero => exact ⟨hx, fun a => rfl⟩
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      refine ⟨fun a => ((depShift a).finite_toSet.biUnion fun b _ => ih.1 b).subset
        fun j hj => ?_, fun a => ?_⟩
      · by_contra h
        simp only [Set.mem_iUnion, not_exists] at h
        exact hj (hdepShift _ a fun b hb => not_not.1 (h b hb))
      · rw [show shift^[k] (fun a => ∑ᶠ j, x j a) = fun a => ∑ᶠ j, shift^[k] (x j) a from
          funext ih.2]
        exact map_finsum_apply (T := Set.univ) trivial (fun _ _ _ _ => trivial)
          (fun _ _ _ => trivial) (fun _ _ _ _ => map_add shift _ _)
          (fun y _ => hdepShift y) (fun _ => trivial) ih.1 a
  have hiter : ∀ k U q, ∀ x ∈ S U q, shift^[k] x ∈ S U q := fun k U q x hx => by
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hshift U q _ ih).1
  have series_mem : ∀ {U q} {c : ℕ → ∀ a, P a}, (∀ i, c i ∈ S U q) → series c ∈ S U q :=
    fun {U q c} hc => by
      rw [hseries]
      exact hsum U q _ _ (fun i => hiter _ U q _ (hc _)) (hfinlvl c)
  have series_split : ∀ (c : ℕ → ∀ a, P a) k, series c = ∑ i ∈ Finset.range k, shift^[i] (c i) +
      shift^[k] (series fun i => c (i + k)) := fun c k => funext fun a => by
    rw [Pi.add_apply, Finset.sum_apply, hseries fun i => c (i + k),
      (hshiftsum k _ _ (hfinlvl fun i => c (i + k))).2 a,
      show (∑ᶠ i : ULift.{w} ℕ, shift^[k] (shift^[i.down] (c (i.down + k))) a) =
        ∑ᶠ i : ℕ, shift^[k] (shift^[i] (c (i + k))) a from finsum_comp_equiv Equiv.ulift
          (f := fun i : ℕ => shift^[k] (shift^[i] (c (i + k))) a),
      finsum_eq_sum_of_support_subset _ (s := Finset.range (level a + 1)) fun i hi =>
        Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun h => hi (by
          show shift^[k] (shift^[i] (c (i + k))) a = 0
          rw [← Function.iterate_add_apply]; exact hlevel _ a _ (by omega))))]
    rw [show series c a = ∑ i ∈ Finset.range (k + (level a + 1)), shift^[i] (c i) a from
      Finset.sum_subset (by simp) fun i _ hi => hlevel _ a i
        (by simpa [Finset.mem_range] using hi), Finset.sum_range_add]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [← Function.iterate_add_apply, add_comm i k]
  have separated : ∀ x : ∀ a, P a, (∀ k, ∃ r, x = shift^[k] r) → x = 0 := fun x h =>
    funext fun a => by
      obtain ⟨r, rfl⟩ := h (level a + 1)
      exact hlevel r a _ (Nat.lt_succ_self _)
  -- the complex of the whole
  have hD : IsComplexOn.IsReduction (S U) (fun _ => d) (S₀ U) (fun _ => d₀) shift π :=
    { complex := hS U
      shift_mem := fun q x hx => (hshift U q x hx).1
      shift_d := fun q x hx => (hshift U q x hx).2
      shift_injective := hinj
      map_mem := fun q x hx => (hπ U q x hx).1
      reduce_add := fun q x hx => (hπ U q x hx).2.2
      reduce_d := fun q x hx => (hπ U q x hx).2.1
      eq_zero_iff := hker U
      exists_lift := fun q y hy => (hlift U q y hy).imp fun x h => ⟨h.1, h.2.1⟩
      exists_limit := fun q c hc =>
        ⟨series c, series_mem hc, fun k => ⟨_, series_mem fun i => hc (i + k), series_split c k⟩⟩
      separated := fun q x _ h => separated x fun k => (h k).imp fun r hr => hr.2 }
  -- the Čech complex
  let shiftC : CechFamily (∀ a, P a) ι →+ CechFamily (∀ a, P a) ι :=
    AddMonoidHom.mk' (fun c p i => shift (c p i)) fun c c' =>
      funext fun p => funext fun i => map_add shift _ _
  have shiftC_iter : ∀ k (c : CechFamily (∀ a, P a) ι) p i,
      shiftC^[k] c p i = shift^[k] (c p i) := by
    intro k c p i
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      rfl
  have hshiftC : ∀ {m} {c : CechFamily (∀ a, P a) ι}, IsCechCochain S V m c →
      IsCechCochain S V m (shiftC c) ∧
        shiftC (cechDifferential d m c) = cechDifferential d m (shiftC c) := fun {m c} hc =>
    isCechCochain_map hsc (G := shift) (S' := S) (d' := d)
      (fun U q x hx => ⟨(hshift U q x hx).1, (hshift U q x hx).2.symm,
        fun y _ => map_add shift x y⟩) (fun _ _ x _ => hdepShift x) hc
  have hπC := fun {m} {c : CechFamily (∀ a, P a) ι} (hc : IsCechCochain S V m c) =>
    isCechCochain_map hsc (G := π) (S' := S₀) (d' := d₀) hπ hπ₀ hc
  have iterC : ∀ k {m} {c : CechFamily (∀ a, P a) ι}, IsCechCochain S V m c →
      IsCechCochain S V m (shiftC^[k] c) := fun k {m c} hc => by
    induction k with
    | zero => exact hc
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hshiftC ih).1
  have seriesC_mem : ∀ {m} {c : ℕ → CechFamily (∀ a, P a) ι}, (∀ i, IsCechCochain S V m (c i)) →
      IsCechCochain S V m (fun p J => series fun i => c i p J) := fun {m c} hc =>
    ⟨fun p J => series_mem fun i => (hc i).1 p J, fun a =>
      ((Finset.range (level a + 1)).finite_toSet.biUnion fun i _ => (iterC i (hc i)).2 a).subset
        fun σ hσ => by
          by_contra h
          simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_not] at h
          exact hσ (Finset.sum_eq_zero fun i hi => by
            rw [← shiftC_iter]; exact h i (Finset.mem_coe.2 hi))⟩
  have hC : IsComplexOn.IsReduction (fun m => {c | IsCechCochain S V m c})
      (fun m => cechDifferential d m) (fun m => {c | IsCechCochain S₀ V m c})
      (fun m => cechDifferential d₀ m) shiftC (fun c p i => π (c p i)) :=
    { complex := isComplexOn_cech hsc
      shift_mem := fun m c hc => (hshiftC hc).1
      shift_d := fun m c hc => (hshiftC hc).2.symm
      shift_injective := fun c c' h => funext fun p => funext fun i =>
        hinj (congrFun (congrFun h p) i)
      map_mem := fun m c hc => (hπC hc).1
      reduce_add := fun m c hc c' hc' => funext fun p => funext fun i =>
        (hπ _ _ _ (hc.1 p i)).2.2 _ (hc'.1 p i)
      reduce_d := fun m c hc => (hπC hc).2
      eq_zero_iff := fun m c hc => by
        refine ⟨fun h => ?_, ?_⟩
        · choose e he hce using fun p i =>
            (hker _ _ _ (hc.1 p i)).1 (congrFun (congrFun h p) i)
          refine ⟨e, ⟨he, fun a => (finite_exists_mem hc (depUnshift a)).subset fun σ hσ => ?_⟩,
            funext fun p => funext fun i => hce p i⟩
          by_contra hne
          simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not, hce] at hne
          exact hσ (hunshift _ a hne)
        · rintro ⟨e, he, rfl⟩
          exact funext fun p => funext fun i =>
            (hker _ _ _ ((hshiftC he).1.1 p i)).2 ⟨_, he.1 p i, rfl⟩
      exists_lift := fun m c hc => by
        choose e he hec hev using fun p i => hlift _ _ _ (hc.1 p i)
        refine ⟨e, ⟨he, fun a => ?_⟩, funext fun p => funext fun i => hec p i⟩
        refine ((depLift a).finite_toSet.biUnion fun b _ => hc.2 b).subset fun σ hσ => ?_
        by_contra h
        simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_not] at h
        exact hσ (hev σ.1 σ.2 a fun b hb => h b (Finset.mem_coe.2 hb))
      exists_limit := fun m c hc => ⟨fun p J => series fun i => c i p J, seriesC_mem hc,
        fun k => ⟨fun p J => series fun i => c (i + k) p J, seriesC_mem fun i => hc (i + k),
          funext fun p => funext fun J => by
            rw [series_split (fun i => c i p J) k]
            simp only [Pi.add_apply, Finset.sum_apply, shiftC_iter]⟩⟩
      separated := fun m c _ h => funext fun p => funext fun i => separated _ fun k => by
        obtain ⟨r, -, hr⟩ := h k
        exact ⟨r p i, by rw [hr, shiftC_iter]⟩ }
  have haug := fun {m} {c : CechFamily (∀ a, P a) ι} (hc : IsCechCochain S V m c) =>
    cechAugmentation_map hsc hV.1 hc
  refine IsQuasiIsoOn.of_reduction hC hD (fun m c hc => (haug hc).1)
    (fun m c hc c' hc' => (haug hc).2.2 c' hc') (fun m c hc => (haug hc).2.1)
    (fun m c hc => funext fun a => ?_) (fun m c hc => funext fun b => ?_) (h₀ U ι V hV)
  · exact ((hshiftsum 1 ι _ (finite_single hc)).2 a).symm
  · exact map_finsum_apply ((hS U).zero_mem m) (fun x hx y hy => (hS U).add_mem hx hy)
      (hsum U m ι) (fun x hx => (hπ U m x hx).2.2) (hπ₀ U m) (single_mem hsc hV.1 hc)
      (finite_single hc) b
