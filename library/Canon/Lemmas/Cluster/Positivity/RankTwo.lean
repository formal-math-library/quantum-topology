/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Positivity.Sorting
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.LinearCombination

/-!
# Positivity of the expansion of two wrong elementary maps

The pentagon identity for two degrees with pairing one and sorting by slope show, by induction on
the weight, that the product of two elementary maps in the wrong order is the product of the
swapped pair with maps of intermediate slope with non-negative numbers.  Pulling the identity back
along two degrees of any skew form gives the rewriting step that sorting requires.

## Main definitions

* `Cluster.Positivity.RankTwo.form`, `Cluster.Positivity.RankTwo.slope`;
* `Cluster.Positivity.Slope.Good`: non-negative numbers with integer exponents on a lattice.

## Main statements

* `Cluster.Positivity.RankTwo.pentagon`;
* `Cluster.Positivity.Slope.exists_pair`;
* `Cluster.Positivity.Slope.exists_sorted_good`.
-/

namespace Cluster.Positivity

open Finset

namespace RankTwo

/-- The skew form of two degrees with pairing one. -/
noncomputable def form : SkewForm (Fin 2) (ℚ × ℚ) where
  expo :=
    { toFun := fun u => ((u 1 : ℚ), -(u 0 : ℚ))
      map_zero' := by simp
      map_add' := fun u v => by simp [add_comm] }
  normal :=
    { toFun := fun u =>
        { toFun := fun m => (u 0 : ℚ) * m.1 + (u 1 : ℚ) * m.2
          map_zero' := by simp
          map_add' := fun a b => by
            simp only [Prod.fst_add, Prod.snd_add]
            ring }
      map_zero' := by
        refine AddMonoidHom.ext fun m => ?_
        simp
      map_add' := fun u v => by
        refine AddMonoidHom.ext fun m => ?_
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply, Finsupp.add_apply,
          Nat.cast_add]
        ring }
  normal_expo u v := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    ring

/-- The exponent of a degree. -/
theorem form_expo (u : Fin 2 →₀ ℕ) : form.expo u = ((u 1 : ℚ), -(u 0 : ℚ)) := rfl

/-- The linear form of a degree. -/
theorem form_normal (u : Fin 2 →₀ ℕ) (m : ℚ × ℚ) :
    form.normal u m = (u 0 : ℚ) * m.1 + (u 1 : ℚ) * m.2 := rfl

/-- The slope `u 1 / (u 0 + u 1)`. -/
noncomputable def slope : Slope form where
  carrier := ⊤
  height :=
    { toFun := fun u => (u 1 : ℚ)
      map_zero' := by simp
      map_add' := fun u v => by simp }
  weight :=
    { toFun := fun u => u 0 + u 1
      map_zero' := by simp
      map_add' := fun u v => by
        simp only [Finsupp.add_apply]
        omega }
  weight_pos v hv := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hv
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
    fin_cases i <;> simp_all <;> omega
  factor := 1
  factor_pos := one_pos
  height_mul_sub a _ b _ := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, form_normal, form_expo]
    push_cast
    ring

/-- The weight of a degree. -/
theorem slope_weight (u : Fin 2 →₀ ℕ) : slope.weight u = u 0 + u 1 := rfl

/-- The first degree. -/
noncomputable abbrev fst : Fin 2 →₀ ℕ := Finsupp.single 0 1

/-- The second degree. -/
noncomputable abbrev snd : Fin 2 →₀ ℕ := Finsupp.single 1 1

/-- Monomial maps of two degrees are determined at two exponents. -/
theorem ext_basis {F G : MonomialMap form} (h₁ : F.toFun (1, 0) = G.toFun (1, 0))
    (h₂ : F.toFun (0, 1) = G.toFun (0, 1)) : F = G := by
  have hinv : ∀ (H : MonomialMap form) m, H.toFun m * H.toFun (-m) = 1 := fun H m => by
    rw [← H.map_add', add_neg_cancel, H.map_zero']
  let E : AddSubgroup (ℚ × ℚ) :=
    { carrier := {m | F.toFun m = G.toFun m}
      zero_mem' := F.map_zero'.trans G.map_zero'.symm
      add_mem' := fun {a b} (ha : F.toFun a = G.toFun a) (hb : F.toFun b = G.toFun b) => by
        show F.toFun (a + b) = G.toFun (a + b)
        rw [F.map_add', G.map_add', ha, hb]
      neg_mem' := fun {a} (ha : F.toFun a = G.toFun a) => by
        show F.toFun (-a) = G.toFun (-a)
        exact left_inv_eq_right_inv (by rw [mul_comm]; exact hinv F a) (ha ▸ hinv G a) }
  have hnat : ∀ (H : MonomialMap form) m (n : ℕ), H.toFun (n • m) = H.toFun m ^ n := fun H m n => by
    induction n with
    | zero => rw [zero_smul, H.map_zero', pow_zero]
    | succ n ih => rw [add_smul, one_smul, H.map_add', ih, pow_succ]
  refine MonomialMap.ext fun m => ?_
  set L := m.1.den * m.2.den
  have hL : L ≠ 0 := mul_ne_zero m.1.den_ne_zero m.2.den_ne_zero
  have hmem : L • m ∈ E := by
    have : L • m = (m.1.num * (m.2.den : ℤ)) • ((1 : ℚ), (0 : ℚ)) +
        (m.2.num * (m.1.den : ℤ)) • ((0 : ℚ), (1 : ℚ)) := by
      have h₁' := Rat.mul_den_eq_num m.1
      have h₂' := Rat.mul_den_eq_num m.2
      refine Prod.ext ?_ ?_ <;>
        simp [L, nsmul_eq_mul, zsmul_eq_mul]
      · linear_combination (m.2.den : ℚ) * h₁'
      · linear_combination (m.1.den : ℚ) * h₂'
    rw [this]
    exact E.add_mem (E.zsmul_mem h₁ _) (E.zsmul_mem h₂ _)
  have h : F.toFun (L • m) = G.toFun (L • m) := hmem
  rw [hnat, hnat] at h
  exact eq_of_pow_eq_pow (F.constantCoeff' m) (G.constantCoeff' m) hL h

/-- An elementary map with exponent one. -/
theorem elem_toFun_one {v : Fin 2 →₀ ℕ} (hv : v ≠ 0) {m : ℚ × ℚ} (h : form.normal v m = 1) :
    (form.elem (v, 1)).toFun m = 1 + MvPowerSeries.monomial v 1 := by
  classical
  ext ν
  by_cases hj : ∃ j : ℕ, ν = j • v
  · obtain ⟨j, rfl⟩ := hj
    rw [form.coeff_elem_nsmul hv, h, mul_one, map_add, MvPowerSeries.coeff_one,
      MvPowerSeries.coeff_monomial]
    have hinj : ∀ i, j • v = i • v ↔ j = i := fun i => by
      obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hv
      refine ⟨fun he => ?_, fun he => by rw [he]⟩
      have := congrArg (fun w : Fin 2 →₀ ℕ => w l) he
      simp only [Finsupp.smul_apply, smul_eq_mul] at this
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (by simpa using hl)) this
    have h0 : j • v = 0 ↔ j = 0 := by simpa using hinj 0
    have h1 : j • v = v ↔ j = 1 := by simpa using hinj 1
    simp only [h0, h1]
    rw [show (1 : ℚ) = ((1 : ℕ) : ℚ) by simp, Ring.choose_natCast]
    rcases j with - | - | j <;> simp [Nat.choose_eq_zero_of_lt]
  · push Not at hj
    rw [form.elem_toFun hv, coeff_rayHom_of_forall_ne hv _ hj, map_add, MvPowerSeries.coeff_one,
      MvPowerSeries.coeff_monomial, if_neg (by simpa using hj 0), if_neg (by simpa using hj 1),
      add_zero]

/-- An elementary map with exponent zero. -/
theorem elem_toFun_zero (v : Fin 2 →₀ ℕ) {m : ℚ × ℚ} (h : form.normal v m = 0) :
    (form.elem (v, 1)).toFun m = 1 := by
  by_cases hv : v = 0
  · rw [hv, form.elem_zero_left, MonomialMap.one_toFun]
  · rw [form.elem_toFun hv, h, mul_zero, PowerSeries.binomialSeries_zero, map_one]

/-- An elementary map with exponent minus one. -/
theorem elem_toFun_neg_one {v : Fin 2 →₀ ℕ} (hv : v ≠ 0) {m : ℚ × ℚ}
    (h : form.normal v m = -1) :
    (1 + MvPowerSeries.monomial v 1) * (form.elem (v, 1)).toFun m = 1 := by
  rw [← elem_toFun_one hv (m := -m) (by rw [map_neg, h, neg_neg]), ← (form.elem (v, 1)).map_add',
    neg_add_cancel, MonomialMap.map_zero']

/-- The pentagon identity. -/
theorem pentagon : form.prodMap [(snd, 1), (fst, 1)] =
    form.prodMap [(fst, 1), (fst + snd, 1), (snd, 1)] := by
  have hs : (fst + snd : Fin 2 →₀ ℕ) ≠ 0 := fun h => by
    have := congrArg (fun w : Fin 2 →₀ ℕ => w 0) h
    simp at this
  have hf : (fst : Fin 2 →₀ ℕ) ≠ 0 := by simp
  have hn : (snd : Fin 2 →₀ ℕ) ≠ 0 := by simp
  set x := MvPowerSeries.monomial (R := ℚ) fst 1
  set y := MvPowerSeries.monomial (R := ℚ) snd 1
  have hxy : MvPowerSeries.monomial (R := ℚ) (fst + snd) 1 = x * y := by
    rw [MvPowerSeries.monomial_mul_monomial, one_mul]
  simp only [SkewForm.prodMap_cons, SkewForm.prodMap_nil, mul_one]
  set F := form.elem (fst, 1)
  set G := form.elem (fst + snd, 1)
  set H := form.elem (snd, 1)
  set w := H.toFun (form.expo fst)
  set u := G.toFun (form.expo fst)
  have hw : (1 + y) * w = 1 := elem_toFun_neg_one hn (by simp [form_normal, form_expo])
  have hu : (1 + x * y) * u = 1 :=
    hxy ▸ elem_toFun_neg_one hs (by simp [form_normal, form_expo])
  have hHy : H.act y = y := by
    rw [MonomialMap.act_monomial, elem_toFun_zero _ (by simp [form_normal, form_expo]), mul_one]
  have hHx : H.act x = x * w := MonomialMap.act_monomial H fst 1
  have hFy : F.act y = y * (1 + x) := by
    rw [MonomialMap.act_monomial, elem_toFun_one hf (by simp [form_normal, form_expo])]
  have hGx : G.act x = x * u := MonomialMap.act_monomial G fst 1
  refine ext_basis ?_ ?_ <;> simp only [MonomialMap.mul_toFun, MonomialMap.act_mul]
  · rw [show H.toFun (1, 0) = 1 from elem_toFun_zero _ (by simp [form_normal]),
      show F.toFun (1, 0) = 1 + x from elem_toFun_one hf (by simp [form_normal]),
      show G.toFun (1, 0) = 1 + x * y from (elem_toFun_one hs (by simp [form_normal])).trans
        (by rw [hxy])]
    have hu' := congrArg H.act hu
    simp only [map_mul, map_add, map_one, hHx, hHy, hGx] at hu' ⊢
    linear_combination -(x * w) * hu' - x * hw
  · rw [show H.toFun (0, 1) = 1 + y from elem_toFun_one hn (by simp [form_normal]),
      show F.toFun (0, 1) = 1 from elem_toFun_zero _ (by simp [form_normal]),
      show G.toFun (0, 1) = 1 + x * y from (elem_toFun_one hs (by simp [form_normal])).trans
        (by rw [hxy])]
    simp only [map_add, map_one, map_mul, hFy, hHx, hHy]
    linear_combination -(x * y) * hw

/-- The degrees of weight at most `N` and the multiples of the two basic degrees. -/
def domain (N : ℕ) : Set (Fin 2 →₀ ℕ) := {u | u 0 + u 1 ≤ N ∨ u 0 = 0 ∨ u 1 = 0}

/-- Two basic maps in the wrong order are, up to the weight `N`, the sorted product with
non-negative mixed maps between them. -/
def Expands (N : ℕ) : Prop :=
  ∀ p q : ℕ, ∃ mids : List ((Fin 2 →₀ ℕ) × ℚ),
    (∀ e ∈ mids, e.1 0 ≠ 0 ∧ e.1 1 ≠ 0 ∧ 0 ≤ e.2) ∧ slope.Sorted mids ∧
      (mids.map Prod.fst).Nodup ∧
      MonomialMap.Agree (domain N) (form.prodMap [(snd, (q : ℚ)), (fst, (p : ℚ))])
        (form.prodMap ((fst, (p : ℚ)) :: mids ++ [(snd, (q : ℚ))]))

end RankTwo

namespace Slope

variable {σ V : Type*} [AddCommGroup V] {S : SkewForm σ V} (Z : Slope S)

/-- The order of slopes is given by the sign of the pairing. -/
theorem le_iff {a b : σ →₀ ℕ} (ha : a ∈ Z.carrier) (hb : b ∈ Z.carrier) :
    Z.LE a b ↔ S.normal b (S.expo a) ≤ 0 := by
  have e := Z.height_mul_sub a ha b hb
  unfold LE
  rw [← mul_le_mul_iff_of_pos_left Z.factor_pos (b := S.normal b (S.expo a)), mul_zero]
  constructor <;> intro h <;> linarith

/-- Equal degrees of a sorted list can be merged. -/
theorem exists_nodup {P : (σ →₀ ℕ) × ℚ → Prop}
    (hadd : ∀ v c c', P (v, c) → P (v, c') → P (v, c + c'))
    {l : List ((σ →₀ ℕ) × ℚ)} (hmem : ∀ e ∈ l, e.1 ∈ Z.carrier) (hl : Z.Sorted l)
    (hP : ∀ e ∈ l, P e) :
    ∃ l', (∀ e ∈ l', P e ∧ e.1 ∈ l.map Prod.fst) ∧ Z.Sorted l' ∧ (l'.map Prod.fst).Nodup ∧
      S.prodMap l = S.prodMap l' := by
  induction l with
  | nil => exact ⟨[], by simp, List.Pairwise.nil, List.nodup_nil, rfl⟩
  | cons a t ih =>
    obtain ⟨hat, ht⟩ := List.pairwise_cons.1 hl
    obtain ⟨t', h1, h2, h3, h4⟩ := ih (fun e he => hmem e (List.mem_cons_of_mem a he)) ht
      fun e he => hP e (List.mem_cons_of_mem a he)
    have hat' : ∀ y ∈ t', Z.LE a.1 y.1 := fun y hy => by
      obtain ⟨z, hz, hzy⟩ := List.mem_map.1 (h1 y hy).2
      exact hzy ▸ hat z hz
    by_cases hx : a.1 ∈ t'.map Prod.fst
    · obtain ⟨x, hx, hxa⟩ := List.mem_map.1 hx
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hx
      obtain ⟨v, c⟩ := a
      obtain ⟨w, c'⟩ := x
      simp only at hxa
      subst w
      refine ⟨pre ++ (v, c + c') :: post, fun e he => ?_, ?_, ?_, ?_⟩
      · simp only [List.mem_append, List.mem_cons] at he
        rcases he with he | rfl | he
        · exact ⟨(h1 e (by simp [he])).1, List.mem_cons_of_mem _ (h1 e (by simp [he])).2⟩
        · exact ⟨hadd _ _ _ (hP _ List.mem_cons_self) (h1 (v, c') (by simp)).1, by simp⟩
        · exact ⟨(h1 e (by simp [he])).1, List.mem_cons_of_mem _ (h1 e (by simp [he])).2⟩
      · simpa [Sorted, List.pairwise_append, List.pairwise_cons] using h2
      · simpa using h3
      · rw [SkewForm.prodMap_cons, h4, ← SkewForm.prodMap_cons,
          Z.prodMap_eq_of_perm (l' := pre ++ (v, c) :: (v, c') :: post) (fun e he => ?_)
            List.perm_middle.symm (List.pairwise_cons.2 ⟨hat', h2⟩) ?_]
        · simp only [SkewForm.prodMap_append, SkewForm.prodMap_cons, ← mul_assoc]
          rw [mul_assoc (S.prodMap pre) (S.elem (v, c)), S.elem_mul_elem]
        · simp only [Sorted, List.pairwise_append, List.pairwise_cons, List.mem_cons] at h2 ⊢
          obtain ⟨p1, ⟨p2, p3⟩, p4⟩ := h2
          refine ⟨p1, ⟨?_, p2, p3⟩, fun y hy z hz => ?_⟩
          · rintro z (rfl | hz)
            · exact le_refl _
            · exact p2 z hz
          · rcases hz with rfl | hz
            · exact p4 y hy (v, c') (Or.inl rfl)
            · exact p4 y hy z hz
        · rcases List.mem_cons.1 he with rfl | he
          · exact hmem _ List.mem_cons_self
          · obtain ⟨z, hz, hze⟩ := List.mem_map.1 (h1 e he).2
            rw [← hze]
            exact hmem z (List.mem_cons_of_mem _ hz)
    · refine ⟨a :: t', fun e he => ?_, List.pairwise_cons.2 ⟨hat', h2⟩, ?_, ?_⟩
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨hP _ List.mem_cons_self, by simp⟩
        · exact ⟨(h1 e he).1, List.mem_cons_of_mem _ (h1 e he).2⟩
      · rw [List.map_cons, List.nodup_cons]
        exact ⟨hx, h3⟩
      · rw [SkewForm.prodMap_cons, SkewForm.prodMap_cons, h4]

/-- A non-negative number whose exponents on `L` are integers. -/
def Good (L : AddSubgroup V) (e : (σ →₀ ℕ) × ℚ) : Prop :=
  e.1 ∈ Z.carrier ∧ e.1 ≠ 0 ∧ 0 ≤ e.2 ∧ ∀ m ∈ L, ∃ k : ℤ, e.2 * S.normal e.1 m = k

/-- Good numbers of one degree add. -/
theorem Good.add {L : AddSubgroup V} {v : σ →₀ ℕ} {c c' : ℚ} (h : Z.Good L (v, c))
    (h' : Z.Good L (v, c')) : Z.Good L (v, c + c') := by
  refine ⟨h.1, h.2.1, add_nonneg h.2.2.1 h'.2.2.1, fun m hm => ?_⟩
  obtain ⟨k, hk⟩ := h.2.2.2 m hm
  obtain ⟨k', hk'⟩ := h'.2.2.2 m hm
  exact ⟨k + k', by simp only at hk hk' ⊢; push_cast; rw [add_mul, hk, hk']⟩

/-- A wrong pair is the swapped pair with good maps of intermediate slope between. -/
theorem exists_pair {L : AddSubgroup V} (hL : ∀ u, S.expo u ∈ L) {N N' : ℕ}
    (hmodel : RankTwo.Expands N') {a b : (σ →₀ ℕ) × ℚ} (ha : Z.Good L a) (hb : Z.Good L b)
    (hab : ¬ Z.LE a.1 b.1) (hw : Z.weight a.1 + Z.weight b.1 ≤ N)
    (hN : N + 2 ≤ N' + (Z.weight a.1 + Z.weight b.1)) :
    ∃ mids, (∀ e ∈ mids, Z.Good L e ∧ (∃ i j : ℕ, i ≠ 0 ∧ j ≠ 0 ∧ e.1 = i • b.1 + j • a.1) ∧
        Z.weight a.1 + Z.weight b.1 ≤ Z.weight e.1 ∧ Z.LE b.1 e.1 ∧ Z.LE e.1 a.1) ∧
      Z.Sorted mids ∧
      MonomialMap.Agree (Z.level N) (S.prodMap [a, b]) (S.prodMap (b :: mids ++ [a])) := by
  classical
  obtain ⟨va, ca⟩ := a
  obtain ⟨vb, cb⟩ := b
  obtain ⟨haC, ha0, hca, haI⟩ := ha
  obtain ⟨hbC, hb0, hcb, hbI⟩ := hb
  simp only at haC ha0 hca haI hbC hb0 hcb hbI hab hw hN ⊢
  set ω := S.normal vb (S.expo va) with hω
  have hωpos : 0 < ω := Z.normal_expo_pos haC hbC hab
  have hω' : S.normal va (S.expo vb) = -ω := S.normal_expo va vb
  let π : (Fin 2 →₀ ℕ) →+ (σ →₀ ℕ) :=
    { toFun := fun u => u 0 • vb + u 1 • va
      map_zero' := by simp
      map_add' := fun u v => by
        simp only [Finsupp.add_apply, add_smul]
        abel }
  have hπa : ∀ u, π u = u 0 • vb + u 1 • va := fun u => rfl
  have hπinj : Function.Injective π := fun u v h => by
    have h1 := congrArg (fun w => S.normal vb (S.expo w)) h
    have h2 := congrArg (fun w => S.normal va (S.expo w)) h
    simp only [hπa, map_add, map_nsmul, S.normal_expo_self, hω', smul_zero, zero_add, add_zero,
      nsmul_eq_mul, ← hω, mul_neg, neg_inj, mul_eq_mul_right_iff, hωpos.ne', or_false,
      Nat.cast_inj] at h1 h2
    exact Finsupp.ext fun i => by fin_cases i <;> assumption
  let Λ : V →+ ℚ × ℚ := ((AddMonoidHom.mulRight ω⁻¹).comp (S.normal vb)).prod
    ((AddMonoidHom.mulRight ω⁻¹).comp (S.normal va))
  have hΛa : ∀ m, Λ m = (S.normal vb m * ω⁻¹, S.normal va m * ω⁻¹) := fun m => rfl
  have hΛ : ∀ u, Λ (S.expo (π u)) = RankTwo.form.expo u := fun u => by
    rw [hΛa, RankTwo.form_expo, hπa]
    simp only [map_add, map_nsmul, S.normal_expo_self, hω', smul_zero, zero_add, add_zero,
      nsmul_eq_mul, ← hω]
    field_simp
  have hnormal : ∀ u m, RankTwo.form.normal u (Λ m) = S.normal (π u) m * ω⁻¹ := fun u m => by
    rw [hΛa, RankTwo.form_normal, hπa]
    simp only [map_add, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, nsmul_eq_mul]
    ring
  have hpull : ∀ l : List ((Fin 2 →₀ ℕ) × ℚ),
      (RankTwo.form.prodMap l).pull (S := S) hπinj Λ =
        S.prodMap (l.map fun e => (π e.1, e.2 * ω⁻¹)) := fun l => by
    unfold SkewForm.prodMap
    rw [MonomialMap.pull_list_prod hπinj Λ hΛ, List.map_map]
    refine congrArg _ (List.map_congr_left fun e _ => ?_)
    exact S.pull_elem hπinj Λ e.1 fun m => by rw [hnormal]; ring
  obtain ⟨kb, hkb⟩ := hbI _ (hL va)
  obtain ⟨ka, hka⟩ := haI _ (hL vb)
  rw [← hω] at hkb
  rw [hω'] at hka
  lift kb to ℕ using by exact_mod_cast hkb ▸ mul_nonneg hcb hωpos.le
  obtain ⟨ka, rfl⟩ : ∃ n : ℕ, ka = -(n : ℤ) := ⟨(-ka).toNat, by
    have h0 : (ka : ℚ) ≤ 0 := hka ▸ by nlinarith
    have : ka ≤ 0 := by exact_mod_cast h0
    omega⟩
  push_cast at hka hkb
  obtain ⟨mids₀, hm1, hm2, hm3, hm4⟩ := hmodel kb ka
  set φ : (Fin 2 →₀ ℕ) × ℚ → (σ →₀ ℕ) × ℚ := fun e => (π e.1, e.2 * ω⁻¹) with hφ
  have hφb : φ (RankTwo.fst, (kb : ℚ)) = (vb, cb) := by
    refine Prod.ext (by simp [hφ, hπa]) ?_
    simp only [hφ, ← hkb]
    field_simp
  have hφa : φ (RankTwo.snd, (ka : ℚ)) = (va, ca) := by
    refine Prod.ext (by simp [hφ, hπa]) ?_
    simp only [hφ]
    field_simp
    linarith
  have hpre : π ⁻¹' Z.level N ⊆ RankTwo.domain N' := fun u (hu : Z.weight (π u) ≤ N) => by
    rw [hπa, map_add, map_nsmul, map_nsmul, smul_eq_mul, smul_eq_mul] at hu
    by_cases h0 : u 0 = 0
    · exact Or.inr (Or.inl h0)
    by_cases h1 : u 1 = 0
    · exact Or.inr (Or.inr h1)
    refine Or.inl ?_
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h1
    have h2 : i ≤ i * Z.weight vb := Nat.le_mul_of_pos_right i (Z.weight_pos _ hb0)
    have h3 : j ≤ j * Z.weight va := Nat.le_mul_of_pos_right j (Z.weight_pos _ ha0)
    rw [hi, hj, Nat.succ_mul, Nat.succ_mul] at hu
    omega
  have hagree : MonomialMap.Agree (Z.level N) (S.prodMap [(va, ca), (vb, cb)])
      (S.prodMap ((vb, cb) :: mids₀.map φ ++ [(va, ca)])) := by
    have h := MonomialMap.Agree.pull (S := S) hπinj Λ (hm4.mono hpre)
    rw [hpull, hpull] at h
    simpa only [List.map_cons, List.map_nil, List.map_append, ← hφ, hφa, hφb] using h
  set mids := (mids₀.map φ).filter fun e => e.1 ∈ Z.level N with hmids
  have hagree' : MonomialMap.Agree (Z.level N) (S.prodMap [(va, ca), (vb, cb)])
      (S.prodMap ((vb, cb) :: mids ++ [(va, ca)])) := by
    refine hagree.trans ?_
    simp only [List.cons_append, SkewForm.prodMap_cons, SkewForm.prodMap_append]
    exact (MonomialMap.Agree.refl _).mul (Z.isLowerSet_level N)
      ((S.agree_prodMap_filter (Z.isLowerSet_level N) _).mul (Z.isLowerSet_level N)
        (MonomialMap.Agree.refl _))
  have hshape : ∀ e ∈ mids, ∃ u : Fin 2 →₀ ℕ, ∃ c : ℚ, u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ 0 ≤ c ∧
      e = (π u, c * ω⁻¹) := fun e he => by
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 (List.mem_filter.1 he).1
    obtain ⟨h1, h2, h3⟩ := hm1 e₀ he₀
    exact ⟨e₀.1, e₀.2, h1, h2, h3, rfl⟩
  have hπC : ∀ u, π u ∈ Z.carrier := fun u =>
    Z.carrier.add_mem (Z.carrier.nsmul_mem hbC _) (Z.carrier.nsmul_mem haC _)
  have hnd : ((((vb, cb) :: mids ++ [(va, ca)]).map Prod.fst)).Nodup := by
    have h : (((RankTwo.fst, (kb : ℚ)) :: mids₀ ++ [(RankTwo.snd, (ka : ℚ))]).map
        Prod.fst).Nodup := by
      simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil, List.nodup_cons,
        List.nodup_append, List.mem_append, List.mem_singleton, List.mem_map, List.not_mem_nil,
        not_or, not_exists, not_and, forall_eq, List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨fun e he h => ?_, by simp [Finsupp.single_eq_single_iff]⟩, hm3, trivial, ?_⟩
      · have := (hm1 e he).2.1
        simp [h] at this
      · rintro x ⟨e, he, rfl⟩ h
        have := (hm1 e he).1
        simp [h] at this
    have h' := h.map hπinj
    rw [List.map_map] at h'
    have h'' : (((vb, cb) :: mids₀.map φ ++ [(va, ca)]).map Prod.fst).Nodup := by
      simpa [List.map_cons, List.map_append, List.map_map, hπa, Function.comp_def, hφ] using h'
    refine List.Nodup.sublist (List.Sublist.map _ ?_) h''
    exact List.Sublist.cons_cons _ ((List.filter_sublist).append (List.Sublist.refl _))
  have hint : ∀ m ∈ L, ∀ ν ∈ Z.level N, ∃ k : ℤ, MvPowerSeries.coeff ν
      ((S.prodMap ((vb, cb) :: mids ++ [(va, ca)])).toFun m) = k := fun m hm ν hν => by
    rw [← hagree' m ν hν]
    refine SkewForm.mem_intSeries.1 (S.prodMap_mem_intSeries (L := (L : Set V)) hL (fun e he => ?_) hm) ν
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact haI
    · exact hbI
  refine ⟨mids, fun e he => ?_, ?_, hagree'⟩
  · obtain ⟨u, c, hu0, hu1, hc, rfl⟩ := hshape e he
    simp only
    refine ⟨⟨hπC u, fun h => hu0 ?_, mul_nonneg hc (inv_nonneg.2 hωpos.le), fun m hm => ?_⟩,
      ⟨u 0, u 1, hu0, hu1, rfl⟩, ?_, ?_, ?_⟩
    · rw [hπinj (h.trans (map_zero π).symm), Finsupp.zero_apply]
    · exact S.exists_int_of_prodMap_integral (Z.isLowerSet_level N) (L := (L : Set V)) hL hnd
        hint (e := (π u, c * ω⁻¹))
        (List.mem_append_left _ (List.mem_cons_of_mem _ he))
        (by simpa using (List.mem_filter.1 he).2) hm
    · rw [hπa, map_add, map_nsmul, map_nsmul, smul_eq_mul, smul_eq_mul, add_comm]
      exact add_le_add (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hu0))
        (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hu1))
    · rw [Z.le_iff hbC (hπC u), S.normal_expo, hπa]
      simp only [map_add, map_nsmul, S.normal_expo_self, smul_zero, zero_add, nsmul_eq_mul,
        ← hω, neg_nonpos]
      positivity
    · rw [Z.le_iff (hπC u) haC, hπa]
      simp only [map_add, map_nsmul, S.normal_expo_self, smul_zero, add_zero, hω', nsmul_eq_mul,
        mul_neg, neg_nonpos]
      positivity
  · have hle : ∀ u v : Fin 2 →₀ ℕ, RankTwo.slope.LE u v → Z.LE (π u) (π v) := fun u v h => by
      rw [Z.le_iff (hπC u) (hπC v)]
      have h' := (RankTwo.slope.le_iff (AddSubmonoid.mem_top u) (AddSubmonoid.mem_top v)).1 h
      rw [← hΛ, hnormal] at h'
      exact nonpos_of_mul_nonpos_left h' (inv_pos.2 hωpos)
    refine List.Pairwise.sublist List.filter_sublist ?_
    exact List.pairwise_map.2 (hm2.imp fun h => hle _ _ h)

end Slope

namespace RankTwo

/-- The integer points. -/
noncomputable def lattice : AddSubgroup (ℚ × ℚ) :=
  (Int.castAddHom ℚ).range.prod (Int.castAddHom ℚ).range

/-- The exponents of degrees are integer points. -/
theorem expo_mem_lattice (u : Fin 2 →₀ ℕ) : form.expo u ∈ lattice :=
  ⟨⟨u 1, by simp [form_expo]⟩, ⟨-(u 0 : ℤ), by simp [form_expo]⟩⟩

/-- The number one is good at a non-zero degree. -/
theorem good_one {v : Fin 2 →₀ ℕ} (hv : v ≠ 0) : slope.Good lattice (v, 1) := by
  refine ⟨AddSubmonoid.mem_top v, hv, zero_le_one, ?_⟩
  rintro ⟨x, y⟩ ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
  simp only [Int.coe_castAddHom] at hk hl
  exact ⟨v 0 * k + v 1 * l, by simp [form_normal, ← hk, ← hl]⟩

/-- The coefficient of a product in a basic degree. -/
theorem coeff_prodMap_single (i : Fin 2) (l : List ((Fin 2 →₀ ℕ) × ℚ))
    (hl : ∀ e ∈ l, e.1 ≠ 0) (m : ℚ × ℚ) :
    MvPowerSeries.coeff (Finsupp.single i 1) ((form.prodMap l).toFun m) =
      ((l.filter fun e => e.1 = Finsupp.single i 1).map Prod.snd).sum *
        form.normal (Finsupp.single i 1) m := by
  classical
  have key : ∀ L : List ((Fin 2 →₀ ℕ) × ℚ),
      (∀ e ∈ L, e ∈ l ∧ e.1 ≤ Finsupp.single i 1 ∧ e.1 ≠ Finsupp.single i 1) → L = [] :=
    fun L hL => List.eq_nil_iff_forall_not_mem.2 fun e he => by
      obtain ⟨hel, hle, hne⟩ := hL e he
      have hoff : ∀ j, j ≠ i → e.1 j = 0 := fun j hj => by
        simpa [Finsupp.single_eq_of_ne hj] using hle j
      have hi : e.1 i = 0 := by
        have h1 : e.1 i ≤ 1 := by simpa using hle i
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h | h
        · exact h
        · exact absurd (Finsupp.ext fun j => by
            rcases eq_or_ne j i with rfl | hj
            · simp [h]
            · simp [hoff j hj, Finsupp.single_eq_of_ne hj]) hne
      exact hl e hel (Finsupp.ext fun j => by
        rcases eq_or_ne j i with rfl | hj
        · exact hi
        · exact hoff j hj)
  rw [form.coeff_prodMap (by simp),
    form.agree_prodMap_filter (isLowerSet_Iic (Finsupp.single i 1)) _ m _ Set.self_mem_Iic]
  rw [key (List.filter _ (List.filter _ l)) fun e he => by
    simpa [List.mem_filter, and_assoc] using he]
  simp [SkewForm.prodMap_nil, MonomialMap.one_toFun, MvPowerSeries.coeff_one]
  refine Or.inl ?_
  congr
  funext e
  simp

/-- The expansion of two basic maps in every weight. -/
theorem expands (N : ℕ) : Expands N := by
  classical
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro p q
  have haxes : ∀ mids : List ((Fin 2 →₀ ℕ) × ℚ), (∀ e ∈ mids, e.1 0 ≠ 0 ∧ e.1 1 ≠ 0) →
      MonomialMap.Agree {u : Fin 2 →₀ ℕ | u 0 = 0 ∨ u 1 = 0}
        (form.prodMap [(snd, (q : ℚ)), (fst, (p : ℚ))])
        (form.prodMap ((fst, (p : ℚ)) :: mids ++ [(snd, (q : ℚ))])) := fun mids hmids => by
    have hD : IsLowerSet {u : Fin 2 →₀ ℕ | u 0 = 0 ∨ u 1 = 0} := fun u v hvu (hu : _ ∨ _) =>
      hu.imp (fun h => Nat.le_zero.1 ((hvu 0).trans_eq h))
        (fun h => Nat.le_zero.1 ((hvu 1).trans_eq h))
    simp only [List.cons_append, SkewForm.prodMap_cons, SkewForm.prodMap_append,
      SkewForm.prodMap_nil, mul_one]
    refine (form.agree_elem_comm hD _ _ ?_).trans ((MonomialMap.Agree.refl _).mul hD ?_)
    · simp
    refine MonomialMap.Agree.symm ((MonomialMap.Agree.mul hD
      (form.agree_prodMap_filter hD mids) (MonomialMap.Agree.refl _)).trans ?_)
    rw [List.filter_eq_nil_iff.2 fun e he => by simpa using hmids e he, SkewForm.prodMap_nil,
      one_mul]
    exact MonomialMap.Agree.refl _
  rcases le_or_gt N 1 with hN | hN
  · refine ⟨[], by simp, List.Pairwise.nil, List.nodup_nil, ?_⟩
    refine (haxes [] (by simp)).mono fun u (hu : _ ∨ _) => ?_
    rcases hu with hu | hu
    · show u 0 = 0 ∨ u 1 = 0
      omega
    · exact hu
  set P : (Fin 2 →₀ ℕ) × ℚ → Prop := fun e => slope.Good lattice e ∧
    (e.1 0 ≠ 0 ∧ e.1 1 ≠ 0 ∨ (e.1 = fst ∨ e.1 = snd) ∧ e.2 = 1)
  have hbasic : P (fst, 1) ∧ P (snd, 1) :=
    ⟨⟨good_one (by simp), Or.inr ⟨Or.inl rfl, rfl⟩⟩, ⟨good_one (by simp), Or.inr ⟨Or.inr rfl, rfl⟩⟩⟩
  have hpair : ∀ a b, P a → P b → ¬ slope.LE a.1 b.1 → slope.weight a.1 + slope.weight b.1 ≤ N →
      ∃ mids, (∀ e ∈ mids, P e ∧ slope.weight a.1 + slope.weight b.1 ≤ slope.weight e.1 ∧
        slope.LE b.1 e.1 ∧ slope.LE e.1 a.1) ∧ slope.Sorted mids ∧
        MonomialMap.Agree (slope.level N) (form.prodMap [a, b])
          (form.prodMap (b :: mids ++ [a])) := by
    intro a b ha hb hab hw
    by_cases h2 : slope.weight a.1 + slope.weight b.1 = 2
    · have hone : ∀ e, P e → slope.weight e.1 = 1 → e = (fst, 1) ∨ e = (snd, 1) := by
        rintro e ⟨-, h | ⟨h | h, hc⟩⟩ he
        · rw [slope_weight] at he
          omega
        · exact Or.inl (Prod.ext h hc)
        · exact Or.inr (Prod.ext h hc)
      have h1a := slope.weight_pos _ ha.1.2.1
      have h1b := slope.weight_pos _ hb.1.2.1
      rcases hone a ha (by omega) with rfl | rfl <;> rcases hone b hb (by omega) with rfl | rfl
      · exact absurd (le_refl _) hab
      · exact absurd ((slope.le_iff (AddSubmonoid.mem_top _) (AddSubmonoid.mem_top _)).2
          (by simp [form_normal, form_expo])) hab
      · refine ⟨[(fst + snd, 1)], ?_, List.pairwise_singleton _ _, ?_⟩
        · intro e he
          rw [List.mem_singleton] at he
          subst he
          refine ⟨⟨good_one fun h => ?_, Or.inl (by simp)⟩, by simp [slope_weight],
            (slope.le_iff (AddSubmonoid.mem_top _) (AddSubmonoid.mem_top _)).2
              (by simp [form_normal, form_expo]),
            (slope.le_iff (AddSubmonoid.mem_top _) (AddSubmonoid.mem_top _)).2
              (by simp [form_normal, form_expo])⟩
          have := congrArg (fun w : Fin 2 →₀ ℕ => w 0) h
          simp at this
        · rw [pentagon]
          exact MonomialMap.Agree.refl _
      · exact absurd (le_refl _) hab
    · have h1a := slope.weight_pos _ ha.1.2.1
      have h1b := slope.weight_pos _ hb.1.2.1
      obtain ⟨mids, h1, hs, hag⟩ := slope.exists_pair expo_mem_lattice
        (ih (N + 2 - (slope.weight a.1 + slope.weight b.1)) (by omega)) ha.1 hb.1 hab hw
        (by omega)
      refine ⟨mids, fun e he => ?_, hs, hag⟩
      obtain ⟨hg, ⟨i, j, hi, hj, hij⟩, hrest⟩ := h1 e he
      refine ⟨⟨hg, Or.inl ?_⟩, hrest⟩
      have hω := slope.normal_expo_pos (AddSubmonoid.mem_top _) (AddSubmonoid.mem_top _) hab
      simp only [form_normal, form_expo] at hω
      constructor <;> intro h <;>
        simp only [hij, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.add_eq_zero_iff,
          mul_eq_zero, hi, hj, false_or] at h <;> simp [h.1, h.2] at hω
  obtain ⟨l, hl, hls, hlag⟩ := slope.exists_sorted N P (fun e he => ⟨he.1.1, he.1.2.1⟩) hpair
    (List.replicate q (snd, 1) ++ List.replicate p (fst, 1)) fun e he => by
      rcases List.mem_append.1 he with he | he <;> rw [List.eq_of_mem_replicate he]
      exacts [hbasic.2, hbasic.1]
  rw [SkewForm.prodMap_append, SkewForm.prodMap_replicate, SkewForm.prodMap_replicate, mul_one,
    mul_one] at hlag
  set A := l.filter fun e => decide (e.1 = fst)
  set R := l.filter fun e => !decide (e.1 = fst)
  set M := R.filter fun e => decide (e.1 0 ≠ 0 ∧ e.1 1 ≠ 0)
  set B := R.filter fun e => !decide (e.1 0 ≠ 0 ∧ e.1 1 ≠ 0)
  have hperm : l.Perm (A ++ (M ++ B)) :=
    ((List.filter_append_perm _ R).append_left A |>.trans (List.filter_append_perm _ l)).symm
  have hA : A = List.replicate A.length (fst, 1) := List.eq_replicate_iff.2 ⟨rfl, fun e he => by
    simp only [A, List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨-, h | ⟨-, hc⟩⟩ := hl e he.1
    · simp [he.2] at h
    · exact Prod.ext he.2 hc⟩
  have hB : B = List.replicate B.length (snd, 1) := List.eq_replicate_iff.2 ⟨rfl, fun e he => by
    simp only [B, R, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at he
    obtain ⟨-, h | ⟨h | h, hc⟩⟩ := hl e he.1.1
    · exact absurd h he.2
    · exact absurd h he.1.2
    · exact Prod.ext h hc⟩
  have hfirst : ∀ u, slope.LE fst u := fun u =>
    (slope.le_iff (AddSubmonoid.mem_top _) (AddSubmonoid.mem_top _)).2
      (by simp [form_normal, form_expo])
  have hlast : ∀ u, slope.LE u snd := fun u =>
    (slope.le_iff (AddSubmonoid.mem_top _) (AddSubmonoid.mem_top _)).2
      (by simp [form_normal, form_expo])
  have hAB : slope.Sorted (A ++ (M ++ B)) := by
    refine List.pairwise_append.2 ⟨?_, List.pairwise_append.2 ⟨?_, ?_, fun x _ y hy => ?_⟩,
      fun x hx y _ => ?_⟩
    · exact hA ▸ List.pairwise_replicate.2 (Or.inr (le_refl _))
    · exact List.Pairwise.sublist (List.filter_sublist.trans List.filter_sublist) hls
    · exact hB ▸ List.pairwise_replicate.2 (Or.inr (le_refl _))
    · rw [hB] at hy
      rw [List.eq_of_mem_replicate hy]
      exact hlast x.1
    · rw [hA] at hx
      rw [List.eq_of_mem_replicate hx]
      exact hfirst y.1
  obtain ⟨mids, hm1, hm2, hm3, hm4⟩ := slope.exists_nodup
    (P := fun e => e.1 0 ≠ 0 ∧ e.1 1 ≠ 0 ∧ 0 ≤ e.2)
    (fun v c c' h h' => ⟨h.1, h.2.1, add_nonneg h.2.2 h'.2.2⟩) (l := M)
    (fun e _ => AddSubmonoid.mem_top _)
    (List.Pairwise.sublist (List.filter_sublist.trans List.filter_sublist) hls) (fun e he => by
      simp only [M, R, List.mem_filter, decide_eq_true_eq] at he
      exact ⟨he.2.1, he.2.2, (hl e he.1.1).1.2.2.1⟩)
  have hprod : form.prodMap l = form.prodMap
      ((fst, (A.length : ℚ)) :: mids ++ [(snd, (B.length : ℚ))]) := by
    rw [slope.prodMap_eq_of_perm (fun e _ => AddSubmonoid.mem_top _) hperm hls hAB,
      SkewForm.prodMap_append, SkewForm.prodMap_append, hA, hB, SkewForm.prodMap_replicate,
      SkewForm.prodMap_replicate, hm4]
    simp [SkewForm.prodMap_cons, SkewForm.prodMap_append, SkewForm.prodMap_nil]
  rw [hprod] at hlag
  have hne : ∀ (c c' : ℚ) (e : (Fin 2 →₀ ℕ) × ℚ),
      e ∈ (fst, c) :: mids ++ [(snd, c')] → e.1 ≠ 0 := fun c c' e he h => by
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
    rcases he with rfl | he | rfl
    · simp at h
    · exact (hm1 e he).1.1 (by simp [h])
    · simp at h
  have hmid : ∀ i : Fin 2, mids.filter (fun e => decide (e.1 = Finsupp.single i 1)) = [] :=
    fun i => List.filter_eq_nil_iff.2 fun e he h => by
      simp only [decide_eq_true_eq] at h
      obtain ⟨h0, h1, -⟩ := (hm1 e he).1
      fin_cases i <;> simp [h] at h0 h1
  have hlhs : form.elem (snd, (q : ℚ)) * form.elem (fst, (p : ℚ)) =
      form.prodMap [(snd, (q : ℚ)), (fst, (p : ℚ))] := by
    simp [SkewForm.prodMap_cons, SkewForm.prodMap_nil]
  rw [hlhs] at hlag
  have hcount : (A.length : ℚ) = p ∧ (B.length : ℚ) = q := by
    have h0 := hlag (1, 0) fst (by simp [Slope.level, slope_weight]; omega)
    have h1 := hlag (0, 1) snd (by simp [Slope.level, slope_weight]; omega)
    rw [coeff_prodMap_single _ _ (by simp), coeff_prodMap_single _ _ (hne _ _)] at h0 h1
    simp only [List.cons_append, List.filter_cons, List.filter_append, hmid] at h0 h1
    simp [form_normal, Finsupp.single_eq_single_iff] at h0 h1
    exact ⟨by exact_mod_cast h0.symm, by exact_mod_cast h1.symm⟩
  rw [hcount.1, hcount.2] at hlag
  refine ⟨mids, fun e he => (hm1 e he).1, hm2, hm3, ?_⟩
  intro m u hu
  rcases hu with hu | hu
  · exact hlag m u hu
  · exact haxes mids (fun e he => ⟨(hm1 e he).1.1, (hm1 e he).1.2.1⟩) m u hu

end RankTwo

namespace Slope

variable {σ V : Type*} [AddCommGroup V] {S : SkewForm σ V} (Z : Slope S)

/-- Products of good maps can be sorted into products of good maps. -/
theorem exists_sorted_good {L : AddSubgroup V} (hL : ∀ u, S.expo u ∈ L) (N : ℕ)
    (l : List ((σ →₀ ℕ) × ℚ)) (hl : ∀ e ∈ l, Z.Good L e) :
    ∃ l', (∀ e ∈ l', Z.Good L e) ∧ Z.Sorted l' ∧
      MonomialMap.Agree (Z.level N) (S.prodMap l) (S.prodMap l') :=
  Z.exists_sorted N (Z.Good L) (fun _ he => ⟨he.1, he.2.1⟩) (fun a b ha hb hab hw => by
    obtain ⟨mids, h1, h2, h3⟩ := Z.exists_pair hL
      (RankTwo.expands (N + 2 - (Z.weight a.1 + Z.weight b.1))) ha hb hab hw (by omega)
    exact ⟨mids, fun e he => ⟨(h1 e he).1, (h1 e he).2.2⟩, h2, h3⟩) l hl

end Slope

end Cluster.Positivity
