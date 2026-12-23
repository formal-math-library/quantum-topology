import Canon.Lemmas.BMW.MarkovModel.Hecke

/-!
# The corners of the Hecke part

The corner of the level of `m + 2` strands between two spectral idempotents of the Hecke part is
zero if their vertices differ, and otherwise a line, so that the two idempotents are equivalent.
For walks which differ only in their vertex at `m + 1` the equivalence is given by the crossing;
that it is invertible between them is where the diamond axiom of the walk graph enters.

## Main results

* `BMW.MarkovModel.IdealFrame.upper_corner_ne`: different vertices give zero.
* `BMW.MarkovModel.IdealFrame.upper_corner_eq`: equal vertices give equivalent idempotents.
-/

open Polynomial

namespace BMW

namespace MarkovModel

variable {r q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B]
  {M : MarkovModel r q B} {Γ : WalkGraph r q} {m : ℕ} {S : M.System Γ (m + 1)}
  (F : M.IdealFrame S)

/-- The degrees along two ascending steps that end outside the level `m`. -/
theorem deg_step {ν a b : Γ.V} (s : Γ.Walk m ν) (h : a ∈ Γ.nbr ν) (hb : b ∈ upNbr Γ m a) :
    b ∈ Γ.nbr a ∧ Γ.deg a = Γ.deg ν + 1 ∧ Γ.deg b = Γ.deg a + 1 := by
  obtain ⟨h1, h2, h3⟩ := deg_of_mem_upNbr (.cons s a h) hb
  have := s.reach.1
  refine ⟨h1, ?_, by omega⟩
  rcases Γ.deg_nbr h with h' | h' <;> omega

namespace IdealFrame

/-- The projections on the other side of the last Jucys–Murphy element. -/
theorem upper_mul_L (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a : Γ.V} (t : Γ.Walk (m + 1) a)
    {b : Γ.V} (hb : b ∈ upNbr Γ m a) :
    F.upper t b * (M.L (m + 1) : B) = Γ.val a b • F.upper t b := by
  rw [← F.L_mul_upper hx hη t hb, upper, spectral_apply]
  exact (((Algebra.commute_of_mem_adjoin_self
      (aeval_mem_subalgebra (Algebra.self_mem_adjoin_singleton ℂ _) _)).mul_right
      ((F.commute_hecke hx (M.L_mem (m + 1)).1).symm.mul_right
        (M.commute_L hη (S.mem t le_rfl)))).eq.symm)

/-- The Hecke part is absorbed on the right. -/
theorem upper_mul_hecke (hx : loop r q ≠ 0) {a : Γ.V} (t : Γ.Walk (m + 1) a) (b : Γ.V) :
    F.upper t b * F.hecke = F.upper t b := by
  rw [← (F.commute_hecke hx (F.upper_mem hx t b)).eq, F.hecke_mul_upper hx]

/-- What leads from one walk to another with the same end point exchanges their projections. -/
theorem upper_mul_corner (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a : Γ.V}
    (t t' : Γ.Walk (m + 1) a) {c : B} (hc : c ∈ M.level (m + 1)) (b : Γ.V) :
    F.upper t b * (S.P t * c * S.P t') = S.P t * c * S.P t' * F.upper t' b :=
  F.spectral_mul_corner hx hη (mul_mem (mul_mem (S.mem t le_rfl) hc) (S.mem t' le_rfl))
    (by rw [← mul_assoc, ← mul_assoc, S.mul_self t le_rfl])
    (by rw [mul_assoc _ _ (S.P t'), S.mul_self t' le_rfl]) _

/-- Spectral idempotents of different walks or vertices are orthogonal. -/
theorem upper_mul_upper_ne (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a a' b b' : Γ.V}
    (t : Γ.Walk (m + 1) a) (t' : Γ.Walk (m + 1) a') (hb' : b' ∈ upNbr Γ m a')
    (h : a ≠ a' ∨ (⟨a, t⟩ : Σ a, Γ.Walk (m + 1) a) = ⟨a', t'⟩ ∧ b ≠ b') :
    F.upper t b * F.upper t' b' = 0 := by
  classical
  rcases h with h | ⟨h, hbb⟩
  · exact F.spectral_mul_ne hx hη t t' (fun e => h (congrArg Sigma.fst e)) _ _
  · cases h
    rw [F.upper_mul_upper hx hη t hb', if_neg hbb]

/-! ### The crossing between two spectral idempotents -/

/-- The crossing between walks with different walks of length `m` is zero. -/
theorem upper_G_upper_prefix {ν ν' a a' : Γ.V} (s : Γ.Walk m ν) (s' : Γ.Walk m ν')
    (h : a ∈ Γ.nbr ν) (h' : a' ∈ Γ.nbr ν') (hx : loop r q ≠ 0) (hη : eta q ≠ 0) (b b' : Γ.V)
    (hne : (⟨ν, s⟩ : Σ a, Γ.Walk m a) ≠ ⟨ν', s'⟩) :
    F.upper (.cons s a h) b * M.G m * F.upper (.cons s' a' h') b' = 0 := by
  have hm : m < m + 1 := Nat.lt_succ_self m
  rw [← F.upper_mul_P (.cons s a h), ← F.P_mul_upper hx hη (.cons s' a' h'),
    ← S.cons_mul s a h hm, ← S.mul_cons s' a' h' hm]
  simp only [← mul_assoc]
  rw [mul_assoc _ (S.P s) (M.G m : B), (M.commute_G_of_mem le_rfl (S.mem s hm.le)).eq, ← mul_assoc,
    mul_assoc _ (S.P s) (S.P s'), S.orth s s' hm.le hne]
  simp

/-- The two exchange relations between two spectral idempotents. -/
theorem upper_G_upper_eqs (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {ν a a' b b' : Γ.V}
    (s : Γ.Walk m ν) (h : a ∈ Γ.nbr ν) (h' : a' ∈ Γ.nbr ν) (hb : b ∈ upNbr Γ m a)
    (hb' : b' ∈ upNbr Γ m a') :
    (Γ.val a' b' - Γ.val ν a) • (F.upper (.cons s a h) b * M.G m * F.upper (.cons s a' h') b') =
        (eta q * Γ.val a' b') • (F.upper (.cons s a h) b * F.upper (.cons s a' h') b') ∧
      (Γ.val a b - Γ.val ν a') • (F.upper (.cons s a h) b * M.G m * F.upper (.cons s a' h') b') =
        (eta q * Γ.val a b) • (F.upper (.cons s a h) b * F.upper (.cons s a' h') b') := by
  set p := F.upper (.cons s a h) b with hp
  set p' := F.upper (.cons s a' h') b' with hp'
  have hm : m < m + 1 := Nat.lt_succ_self m
  have hy : p * (M.L m : B) = Γ.val ν a • p := by
    rw [hp, ← F.upper_mul_P (.cons s a h), mul_assoc, S.cons_mul_L s a h hm, mul_smul_comm]
  have hy' : (M.L m : B) * p' = Γ.val ν a' • p' := by
    rw [hp', ← F.P_mul_upper hx hη (.cons s a' h'), ← mul_assoc, S.L_cons s a' h' hm,
      smul_mul_assoc]
  have hz : ∀ c, p * c * p' = p * (F.hecke * c) * p' := fun c => by
    rw [← mul_assoc, hp, F.upper_mul_hecke hx]
  have e1 : p * ((M.L m : B) * M.G m) * p' =
      p * ((M.G m : B) * M.L (m + 1) - eta q • (M.L (m + 1) : B)) * p' := by
    rw [hz, F.hecke_mul_L_mul_G hx hη, ← hz]
  have e2 : p * ((M.G m : B) * M.L m) * p' =
      p * ((M.L (m + 1) : B) * M.G m - eta q • (M.L (m + 1) : B)) * p' := by
    rw [hz, F.hecke_mul_G_mul_L hx hη, ← hz]
  have hLu : (M.L (m + 1) : B) * p' = Γ.val a' b' • p' := F.L_mul_upper hx hη _ hb'
  have hpu : p * (M.L (m + 1) : B) = Γ.val a b • p := F.upper_mul_L hx hη _ hb
  constructor
  · rw [← mul_assoc p (M.L m : B), hy, smul_mul_assoc, smul_mul_assoc, mul_sub, sub_mul,
      mul_smul_comm, smul_mul_assoc, ← mul_assoc p (M.G m : B), mul_assoc _ (M.L (m + 1) : B) p',
      mul_assoc p (M.L (m + 1) : B) p', hLu, mul_smul_comm, mul_smul_comm, smul_smul] at e1
    rw [sub_smul, e1]
    abel
  · rw [← mul_assoc p (M.G m : B) (M.L m : B), mul_assoc _ (M.L m : B) p', hy', mul_smul_comm,
      mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc p (M.L (m + 1) : B), hpu] at e2
    simp only [smul_mul_assoc, smul_smul] at e2
    rw [sub_smul, e2]
    abel

/-- A nonzero crossing between different spectral idempotents exchanges the eigenvalues. -/
theorem eq_of_upper_G_upper_ne_zero (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {ν a a' b b' : Γ.V}
    (s : Γ.Walk m ν) (h : a ∈ Γ.nbr ν) (h' : a' ∈ Γ.nbr ν) (hb : b ∈ upNbr Γ m a)
    (hb' : b' ∈ upNbr Γ m a') (hne : a ≠ a' ∨ b ≠ b')
    (hK : F.upper (.cons s a h) b * M.G m * F.upper (.cons s a' h') b' ≠ 0) :
    Γ.val a' b' = Γ.val ν a ∧ Γ.val a b = Γ.val ν a' := by
  have h0 : F.upper (.cons s a h) b * F.upper (.cons s a' h') b' = 0 := by
    rcases eq_or_ne a a' with rfl | haa
    · exact F.upper_mul_upper_ne hx hη _ _ hb' (Or.inr ⟨rfl, hne.resolve_left fun e => e rfl⟩)
    · exact F.upper_mul_upper_ne hx hη _ _ hb' (Or.inl haa)
  obtain ⟨e1, e2⟩ := F.upper_G_upper_eqs hx hη s h h' hb hb'
  rw [h0, smul_zero, smul_eq_zero] at e1 e2
  exact ⟨sub_eq_zero.mp (e1.resolve_right hK), sub_eq_zero.mp (e2.resolve_right hK)⟩

/-- Between two vertices of one walk the crossing is zero. -/
theorem upper_G_upper_same (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {ν a b b' : Γ.V}
    (s : Γ.Walk m ν) (h : a ∈ Γ.nbr ν) (hb : b ∈ upNbr Γ m a) (hb' : b' ∈ upNbr Γ m a)
    (hne : b ≠ b') :
    F.upper (.cons s a h) b * M.G m * F.upper (.cons s a h) b' = 0 := by
  by_contra hK
  obtain ⟨e, -⟩ := F.eq_of_upper_G_upper_ne_zero hx hη s h h hb hb' (Or.inr hne) hK
  obtain ⟨h1, h2, h3⟩ := deg_step s h hb'
  exact Γ.step h h1 h2 h3 e.symm

/-- The diagonal entry of the crossing. -/
theorem upper_G_upper_self (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {ν a b : Γ.V}
    (s : Γ.Walk m ν) (h : a ∈ Γ.nbr ν) (hb : b ∈ upNbr Γ m a) :
    F.upper (.cons s a h) b * M.G m * F.upper (.cons s a h) b =
      (eta q * Γ.val a b / (Γ.val a b - Γ.val ν a)) • F.upper (.cons s a h) b := by
  obtain ⟨h1, h2, h3⟩ := deg_step s h hb
  have hne : Γ.val a b - Γ.val ν a ≠ 0 := sub_ne_zero.mpr (Γ.step h h1 h2 h3).symm
  have e := (F.upper_G_upper_eqs hx hη s h h hb hb).1
  rw [F.upper_mul_self hx hη _ hb, ← eq_inv_smul_iff₀ hne, smul_smul] at e
  rw [e, div_eq_inv_mul]

open Classical in
/-- The crossing there and back between two exchanged walks. -/
theorem upper_G_upper_mul (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {ν a a' b b' : Γ.V}
    (s : Γ.Walk m ν) (h : a ∈ Γ.nbr ν) (h' : a' ∈ Γ.nbr ν) (hb : b ∈ upNbr Γ m a)
    (hb' : b' ∈ upNbr Γ m a') (haa : a ≠ a') (hu : Γ.val ν a' = Γ.val a b)
    (hv : Γ.val a' b' = Γ.val ν a) :
    F.upper (.cons s a h) b * M.G m * F.upper (.cons s a' h') b' *
        (F.upper (.cons s a' h') b' * M.G m * F.upper (.cons s a h) b) =
      crossWeight q (Γ.val ν a) (Γ.val a b) • F.upper (.cons s a h) b := by
  set α := eta q * Γ.val a b / (Γ.val a b - Γ.val ν a) with hα
  set p := F.upper (.cons s a h) b with hp
  let X : (Σ _ : (Σ c, Γ.Walk (m + 1) c), Γ.V) → B := fun w => p * M.G m * F.upper w.1.2 w.2
  let X' : (Σ _ : (Σ c, Γ.Walk (m + 1) c), Γ.V) → B := fun w =>
    F.upper w.1.2 w.2 * M.G m * p
  have hpp : p * p = p := F.upper_mul_self hx hη _ hb
  have hph : p * F.hecke = p := F.upper_mul_hecke hx _ b
  have hG : (M.G m : B) ∈ M.level (m + 2) := M.G_mem (by omega)
  have hsum : F.hecke = ∑ w ∈ (Γ.walks (m + 1)).sigma fun w => upNbr Γ m w.1,
      F.upper w.1.2 w.2 := by
    rw [Finset.sum_sigma, Finset.sum_congr rfl fun w _ => F.sum_upper hx hη w.2, ← Finset.mul_sum,
      S.sum_P _ le_rfl, mul_one]
  have hpE : p * M.E m = 0 := by rw [← hph, mul_assoc, F.hecke_mul_E, mul_zero]
  have hpGp : p * (M.G m : B) * p = α • p := F.upper_G_upper_self hx hη s h hb
  have hsplit : ∑ w ∈ (Γ.walks (m + 1)).sigma (fun w => upNbr Γ m w.1), X w * X' w =
      (1 + eta q * α) • p := by
    have e : ∀ w ∈ (Γ.walks (m + 1)).sigma fun w => upNbr Γ m w.1, X w * X' w =
        p * M.G m * F.upper w.1.2 w.2 * ((M.G m : B) * p) := by
      intro w hw
      have hw' := (Finset.mem_sigma.mp hw).2
      simp only [X, X']
      rw [mul_assoc (F.upper w.1.2 w.2), mul_assoc (p * _) _ (_ * _),
        ← mul_assoc (F.upper w.1.2 w.2) (F.upper w.1.2 w.2), F.upper_mul_self hx hη _ hw',
        ← mul_assoc]
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, ← Finset.mul_sum, ← hsum, mul_assoc p,
      ← (F.commute_hecke hx hG).eq, ← mul_assoc p, hph, ← mul_assoc, mul_assoc p, M.G_mul_self,
      mul_sub, mul_add, mul_one, mul_smul_comm, mul_smul_comm, hpE, smul_zero, sub_zero, add_mul,
      smul_mul_assoc, hpGp, hpp, add_smul, one_smul, smul_smul]
  have hothers : ∀ w ∈ (Γ.walks (m + 1)).sigma fun w => upNbr Γ m w.1,
      w ≠ ⟨⟨a, .cons s a h⟩, b⟩ ∧ w ≠ ⟨⟨a', .cons s a' h'⟩, b'⟩ → X w * X' w = 0 := by
    rintro ⟨⟨a'', w⟩, c⟩ hw ⟨hw1, hw2⟩
    have hc : c ∈ upNbr Γ m a'' := (Finset.mem_sigma.mp hw).2
    suffices hX : X ⟨⟨a'', w⟩, c⟩ = 0 by rw [hX, zero_mul]
    cases w with
    | @cons _ ν' s' _ h'' =>
    show p * M.G m * F.upper (.cons s' a'' h'') c = 0
    by_cases hss : (⟨ν, s⟩ : Σ a, Γ.Walk m a) = ⟨ν', s'⟩
    swap
    · exact F.upper_G_upper_prefix s s' h h'' hx hη b c hss
    cases hss
    by_contra hK
    rcases eq_or_ne a a'' with rfl | hne
    · refine hK (F.upper_G_upper_same hx hη s h hb hc fun e => hw1 ?_)
      subst e
      rfl
    obtain ⟨e1, e2⟩ := F.eq_of_upper_G_upper_ne_zero hx hη s h h'' hb hc (Or.inl hne) hK
    obtain ⟨-, d1, -⟩ := deg_step s h' hb'
    obtain ⟨c1, d2, d3⟩ := deg_step s h'' hc
    obtain rfl : a'' = a' := Γ.val_injOn h'' h' d2 d1 (by rw [hu, e2])
    obtain rfl : c = b' := val_injOn_upNbr (.cons s a'' h'') hc hb' (by rw [e1, hv])
    exact hw2 rfl
  have e := Finset.sum_eq_add (s := (Γ.walks (m + 1)).sigma fun w => upNbr Γ m w.1)
    (f := fun w => X w * X' w) ⟨⟨a, .cons s a h⟩, b⟩ ⟨⟨a', .cons s a' h'⟩, b'⟩
    (fun e => haa (congrArg (fun w => w.1.1) e)) hothers
    (fun hn => absurd (Finset.mem_sigma.mpr ⟨Γ.mem_walks _, hb⟩) hn)
    (fun hn => absurd (Finset.mem_sigma.mpr ⟨Γ.mem_walks _, hb'⟩) hn)
  rw [hsplit] at e
  have hself : X ⟨⟨a, .cons s a h⟩, b⟩ * X' ⟨⟨a, .cons s a h⟩, b⟩ = (α * α) • p := by
    rw [show X ⟨⟨a, .cons s a h⟩, b⟩ = α • p from hpGp,
      show X' ⟨⟨a, .cons s a h⟩, b⟩ = α • p from hpGp, smul_mul_smul_comm, hpp]
  rw [hself] at e
  obtain ⟨c1, c2, c3⟩ := deg_step s h hb
  have hne : Γ.val a b - Γ.val ν a ≠ 0 := sub_ne_zero.mpr (Γ.step h c1 c2 c3).symm
  have hweight : crossWeight q (Γ.val ν a) (Γ.val a b) = 1 + eta q * α - α * α := by
    simp only [crossWeight, hα, eta]
    field_simp
    ring
  rw [hweight, sub_smul]
  exact (sub_eq_iff_eq_add'.mpr e).symm

/-! ### Reduction of a corner to the crossing -/

/-- A corner between spectral idempotents is generated by the level below and the crossing. -/
theorem upper_corner_mem (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a a' b b' : Γ.V}
    (t : Γ.Walk (m + 1) a) (t' : Γ.Walk (m + 1) a') (hb : b ∈ upNbr Γ m a)
    (hb' : b' ∈ upNbr Γ m a') {N : Submodule ℂ B}
    (h1 : ∀ d ∈ M.level (m + 1), F.upper t b * d * F.upper t' b' ∈ N)
    (h2 : ∀ {ν : Γ.V} (s : Γ.Walk m ν) (h : a ∈ Γ.nbr ν) (h' : a' ∈ Γ.nbr ν),
      ∀ d ∈ M.level (m + 1), ∀ d' ∈ M.level (m + 1),
      F.upper t b * d * (F.upper (.cons s a h) b * M.G m * F.upper (.cons s a' h') b') * d' *
        F.upper t' b' ∈ N)
    {c : B} (hc : c ∈ M.level (m + 2)) : F.upper t b * c * F.upper t' b' ∈ N := by
  refine M.level_induction_last (p := fun c => F.upper t b * c * F.upper t' b' ∈ N)
    ?_ ?_ ?_ ?_ ?_ hc
  · exact fun u hu v hv => h1 _ (mul_mem hu hv)
  · intro u hu v hv
    have e : F.upper t b * (u * M.G m * v) * F.upper t' b' =
        ∑ w ∈ Γ.walks (m + 1), ∑ w' ∈ Γ.walks (m + 1),
          F.upper t b * u * (S.P w.2 * M.G m * S.P w'.2) * v * F.upper t' b' := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, S.sum_P _ le_rfl, one_mul,
        mul_assoc]
    rw [e]
    refine Submodule.sum_mem _ fun w _ => Submodule.sum_mem _ fun w' _ => ?_
    obtain ⟨a₁, w⟩ := w
    obtain ⟨a₂, w'⟩ := w'
    simp only
    have hlr : F.upper t b * u * (S.P w * M.G m * S.P w') * v * F.upper t' b' =
        F.upper t b * (S.P t * u * S.P w) * M.G m *
          ((S.P w' * v * S.P t') * F.upper t' b') := by
      simp only [← mul_assoc]
      rw [F.upper_mul_P, mul_assoc _ (S.P t') (F.upper t' b'), F.P_mul_upper hx hη]
    rw [hlr]
    rcases eq_or_ne a a₁ with rfl | h1'
    swap
    · rw [S.corner_ne t w le_rfl h1' u hu, mul_zero, zero_mul, zero_mul]
      exact zero_mem _
    rcases eq_or_ne a' a₂ with rfl | h2'
    swap
    · rw [S.corner_ne w' t' le_rfl h2'.symm v hv, zero_mul, mul_zero]
      exact zero_mem _
    have hd : S.P t * u * S.P w ∈ M.level (m + 1) :=
      mul_mem (mul_mem (S.mem t le_rfl) hu) (S.mem w le_rfl)
    have hd' : S.P w' * v * S.P t' ∈ M.level (m + 1) :=
      mul_mem (mul_mem (S.mem w' le_rfl) hv) (S.mem t' le_rfl)
    set d := S.P t * u * S.P w with hd_def
    set d' := S.P w' * v * S.P t' with hd'_def
    have c1 : F.upper t b * d = F.upper t b * d * F.upper w b := by
      conv_rhs => rw [mul_assoc, hd_def, ← F.upper_mul_corner hx hη t w hu b, ← hd_def,
        ← mul_assoc, F.upper_mul_self hx hη t hb]
    have c2 : d' * F.upper t' b' = F.upper w' b' * (d' * F.upper t' b') := by
      conv_rhs => rw [← mul_assoc, hd'_def, F.upper_mul_corner hx hη w' t' hv b', ← hd'_def,
        mul_assoc, F.upper_mul_self hx hη t' hb']
    rw [c1, c2]
    cases w with
    | @cons _ ν s _ h =>
    cases w' with
    | @cons _ ν' s' _ h' =>
    have e2 : F.upper t b * d * F.upper (.cons s a h) b * M.G m *
        (F.upper (.cons s' a' h') b' * (d' * F.upper t' b')) =
        F.upper t b * d * (F.upper (.cons s a h) b * M.G m * F.upper (.cons s' a' h') b') * d' *
          F.upper t' b' := by
      simp only [mul_assoc]
    rw [e2]
    by_cases hss : (⟨ν, s⟩ : Σ a, Γ.Walk m a) = ⟨ν', s'⟩
    swap
    · rw [F.upper_G_upper_prefix s s' h h' hx hη b b' hss, mul_zero, zero_mul, zero_mul]
      exact zero_mem _
    cases hss
    exact h2 s h h' d hd d' hd'
  · intro u hu v hv
    rw [← F.upper_mul_hecke hx t b, mul_assoc _ F.hecke,
      F.hecke_mul_of_mem (M.mul_E_mul_mem_sandwich hu hv), mul_zero, zero_mul]
    exact zero_mem _
  · exact fun c d hc hd => by rw [mul_add, add_mul]; exact add_mem hc hd
  · exact fun l c hc => by rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ l hc

/-- For one end point only the level below matters. -/
theorem upper_corner_mem_same (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a b b' : Γ.V}
    (t t' : Γ.Walk (m + 1) a) (hb : b ∈ upNbr Γ m a) (hb' : b' ∈ upNbr Γ m a)
    {N : Submodule ℂ B} (h1 : ∀ d ∈ M.level (m + 1), F.upper t b * d * F.upper t' b' ∈ N)
    {c : B} (hc : c ∈ M.level (m + 2)) : F.upper t b * c * F.upper t' b' ∈ N := by
  refine F.upper_corner_mem hx hη t t' hb hb' h1 (fun {ν} s h h' d hd d' hd' => ?_) hc
  rcases eq_or_ne b b' with rfl | hne
  swap
  · rw [F.upper_G_upper_same hx hη s h hb hb' hne, mul_zero, zero_mul, zero_mul]
    exact zero_mem _
  rw [F.upper_G_upper_self hx hη s h hb, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
  refine Submodule.smul_mem _ _ ?_
  set w : Γ.Walk (m + 1) a := .cons s a h
  have e : F.upper t b * d * F.upper w b = F.upper t b * (S.P t * d * S.P w) := by
    rw [← F.upper_mul_P t b, mul_assoc (F.upper t b) (S.P t) d, mul_assoc,
      ← F.P_mul_upper hx hη w b, ← mul_assoc (S.P t * d), ← F.upper_mul_corner hx hη t w hd b,
      ← mul_assoc, F.upper_mul_self hx hη t hb, F.upper_mul_P]
  rw [e, mul_assoc _ _ d']
  exact h1 _ (mul_mem (mul_mem (mul_mem (S.mem t le_rfl) hd) (S.mem w le_rfl)) hd')

/-- A spectral idempotent is minimal. -/
theorem exists_eq_smul_upper (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a b : Γ.V}
    (t : Γ.Walk (m + 1) a) (hb : b ∈ upNbr Γ m a) {c : B} (hc : c ∈ M.level (m + 2)) :
    ∃ l : ℂ, F.upper t b * c * F.upper t b = l • F.upper t b := by
  refine (Submodule.mem_span_singleton.mp
    (F.upper_corner_mem_same hx hη t t hb hb (fun d hd => ?_) hc)).imp fun _ e => e.symm
  refine Submodule.mem_span_singleton.mpr ?_
  obtain ⟨l, hl⟩ := S.exists_eq_smul_P t le_rfl _ hd
  refine ⟨l, ?_⟩
  calc l • F.upper t b = F.upper t b * (l • S.P t) * F.upper t b := by
        rw [mul_smul_comm, F.upper_mul_P, smul_mul_assoc, F.upper_mul_self hx hη t hb]
    _ = F.upper t b * (S.P t * d * S.P t) * F.upper t b := by rw [hl]
    _ = F.upper t b * d * F.upper t b := by
        rw [← mul_assoc, ← mul_assoc, F.upper_mul_P, mul_assoc _ (S.P t), F.P_mul_upper hx hη]

/-- An element between two walks of length `m` with one end point carries the spectral idempotents
of their prolongations to one another. -/
theorem upper_mul_lift (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {ν a : Γ.V} {s s' : Γ.Walk m ν}
    {V : B} (hV : V ∈ M.level m) (hsV : S.P s * V = V) (hVs : V * S.P s' = V)
    (h : a ∈ Γ.nbr ν) (b : Γ.V) :
    F.upper (.cons s a h) b * V = V * F.upper (.cons s' a h) b := by
  have hVP := S.mul_cons_eq hV hsV hVs a h (Nat.lt_succ_self m)
  have e := F.upper_mul_corner hx hη (.cons s a h) (.cons s' a h)
    (M.mem_level_of_le (Nat.le_succ m) hV) b
  rw [← hVP, mul_assoc V, S.mul_self _ le_rfl, hVP, ← mul_assoc, F.upper_mul_P, ← hVP,
    mul_assoc, F.P_mul_upper hx hη] at e
  exact e

/-- Between different vertices the crossing is zero. -/
theorem upper_G_upper_ne (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {ν a a' b b' : Γ.V}
    (s : Γ.Walk m ν) (h : a ∈ Γ.nbr ν) (h' : a' ∈ Γ.nbr ν) (hb : b ∈ upNbr Γ m a)
    (hb' : b' ∈ upNbr Γ m a') (hne : b ≠ b') :
    F.upper (.cons s a h) b * M.G m * F.upper (.cons s a' h') b' = 0 := by
  rcases eq_or_ne a a' with rfl | haa
  · exact F.upper_G_upper_same hx hη s h hb hb' hne
  by_contra hK
  obtain ⟨e1, e2⟩ := F.eq_of_upper_G_upper_ne_zero hx hη s h h' hb hb' (Or.inl haa) hK
  obtain ⟨b1, b2, b3⟩ := deg_step s h hb
  obtain ⟨c1, c2, c3⟩ := deg_step s h' hb'
  by_cases hw : crossWeight q (Γ.val ν a) (Γ.val a b) = 0
  swap
  · obtain ⟨a'', h1, h2, h3, h4, h5⟩ := Γ.swap h b1 b2 b3 hw
    obtain rfl : a'' = a' := Γ.val_injOn h1 h' h3 c2 (by rw [h4, e2])
    exact hne (Γ.val_injOn h2 c1 (by omega) (by omega) (by rw [h5, e1]))
  set p := F.upper (.cons s a h) b with hp
  set p' := F.upper (.cons s a' h') b' with hp'
  have hpp : p * p = p := F.upper_mul_self hx hη _ hb
  have hpp' : p' * p' = p' := F.upper_mul_self hx hη _ hb'
  have hKK : p' * M.G m * p * (p * M.G m * p') = 0 := by
    rw [hp, hp', F.upper_G_upper_mul hx hη s h' h hb' hb haa.symm e1.symm e2, e1, ← e2,
      crossWeight_comm, hw, zero_smul]
  refine hK (M.nondegenerate (m + 2) _ (mul_mem (mul_mem (F.upper_mem hx _ _)
    (M.G_mem (by omega))) (F.upper_mem hx _ _)) fun c hc => ?_)
  obtain ⟨K, hKdef⟩ : ∃ K : B, K = p * M.G m * p' := ⟨_, rfl⟩
  rw [← hKdef] at hKK ⊢
  have hpK : p * K = K := by rw [hKdef, ← mul_assoc, ← mul_assoc, hpp]
  have hKp : K * p' = K := by rw [hKdef, mul_assoc, hpp']
  suffices hzero : p' * c * p * K = 0 by
    calc M.tr (c * K) = M.tr (c * p * K * p') := by
          rw [mul_assoc (c * p), hKp, mul_assoc, hpK]
      _ = M.tr (p' * c * p * K) := by rw [M.tr_mul_comm]; simp only [mul_assoc]
      _ = 0 := by rw [hzero, map_zero]
  have hm : m < m + 1 := Nat.lt_succ_self m
  refine LinearMap.mem_ker.mp (F.upper_corner_mem hx hη (.cons s a' h') (.cons s a h) hb' hb
    (N := LinearMap.ker (LinearMap.mulRight ℂ K)) (fun d hd => ?_)
    (fun {ν₁} s₁ k' k d hd d' hd' => ?_) hc)
  · rw [← hp, ← hp', LinearMap.mem_ker, LinearMap.mulRight_apply]
    have e : p' * d * p = p' * (S.P (.cons s a' h') * d * S.P (.cons s a h)) * p := by
      rw [hp, hp', ← mul_assoc, ← mul_assoc, F.upper_mul_P, mul_assoc _ (S.P _) (F.upper _ _),
        F.P_mul_upper hx hη]
    rw [e, S.corner_ne _ _ le_rfl haa.symm d hd]
    simp
  rw [← hp, ← hp', LinearMap.mem_ker, LinearMap.mulRight_apply]
  by_cases hK₁ : F.upper (.cons s₁ a' k') b' * M.G m * F.upper (.cons s₁ a k) b = 0
  · rw [hK₁]
    simp
  obtain ⟨f1, -⟩ := F.eq_of_upper_G_upper_ne_zero hx hη s₁ k' k hb' hb (Or.inl haa.symm) hK₁
  obtain ⟨-, d1, -⟩ := deg_step s₁ k' hb'
  obtain rfl : ν = ν₁ := Γ.val_injOn_lower h' k' c2 d1 (by rw [← f1, e2])
  obtain ⟨V, hVm, V', hV'm, hVV, -, hsV, hVs, hsV', hV's⟩ :=
    S.corner_eq s s₁ (Nat.le_succ m)
  have hswap := S.mul_cons_eq hV'm hsV' hV's a h hm
  have hswap' := S.mul_cons_eq hVm hsV hVs a k hm
  obtain ⟨l, hl⟩ := S.exists_eq_smul_corner (t := .cons s₁ a k) (s := .cons s a h)
    (U := V' * S.P (.cons s a h)) (U' := S.P (.cons s a h) * V) le_rfl
    (mul_mem (S.mem _ le_rfl) (M.mem_level_of_le (Nat.le_succ m) hVm))
    (by rw [mul_assoc, ← mul_assoc V, hVV, S.mul_cons _ _ _ hm, S.mul_self _ le_rfl])
    (by rw [hswap, ← mul_assoc, S.mul_self _ le_rfl])
    (by rw [← hswap', mul_assoc, S.mul_self _ le_rfl]) hd'
  have hT : F.upper (.cons s₁ a k) b * d' * p = l • (V' * p) := by
    calc F.upper (.cons s₁ a k) b * d' * p
        = F.upper (.cons s₁ a k) b * (S.P (.cons s₁ a k) * d' * S.P (.cons s a h)) * p := by
          rw [hp, ← mul_assoc, ← mul_assoc, F.upper_mul_P, mul_assoc _ (S.P _) (F.upper _ _),
            F.P_mul_upper hx hη]
      _ = l • (F.upper (.cons s₁ a k) b * V' * p) := by
          rw [hl, mul_smul_comm, smul_mul_assoc, hp, mul_assoc _ (V' * _), mul_assoc V',
            F.P_mul_upper hx hη, ← mul_assoc]
      _ = l • (V' * p) := by
          rw [F.upper_mul_lift hx hη hV'm hsV' hV's k b, mul_assoc, ← hp, hpp]
  have hV'G : (M.G m : B) * V' = V' * M.G m := (M.commute_G_of_mem le_rfl hV'm).eq.symm
  calc p' * d * (F.upper (.cons s₁ a' k') b' * M.G m * F.upper (.cons s₁ a k) b) * d' * p * K
      = p' * d * (F.upper (.cons s₁ a' k') b' * M.G m *
          (F.upper (.cons s₁ a k) b * d' * p) * K) := by
        simp only [mul_assoc]
    _ = l • (p' * d * (F.upper (.cons s₁ a' k') b' * V' * ((M.G m : B) * p * K))) := by
        rw [hT]
        simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
        rw [← mul_assoc (M.G m : B) V', hV'G, mul_assoc V']
    _ = l • (p' * d * (V' * (p' * M.G m * p * K))) := by
        rw [F.upper_mul_lift hx hη hV'm hsV' hV's k' b', ← hp', mul_assoc V']
        simp only [mul_assoc]
    _ = 0 := by rw [hKK, mul_zero, mul_zero, smul_zero]

/-- **The corner between different vertices is zero.** -/
theorem upper_corner_ne (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a a' b b' : Γ.V}
    (t : Γ.Walk (m + 1) a) (t' : Γ.Walk (m + 1) a') (hb : b ∈ upNbr Γ m a)
    (hb' : b' ∈ upNbr Γ m a') (hne : b ≠ b') {c : B} (hc : c ∈ M.level (m + 2)) :
    F.upper t b * c * F.upper t' b' = 0 := by
  refine (Submodule.mem_bot ℂ).mp (F.upper_corner_mem hx hη t t' hb hb' (fun d hd => ?_)
    (fun s h h' d _ d' _ => ?_) hc)
  · rw [← F.upper_mul_P t, ← F.P_mul_upper hx hη t', Submodule.mem_bot]
    have e : F.upper t b * S.P t * d * (S.P t' * F.upper t' b') =
        F.upper t b * (S.P t * d * S.P t') * F.upper t' b' := by simp only [mul_assoc]
    rw [e]
    rcases eq_or_ne a a' with rfl | haa
    · rw [mul_assoc, ← F.upper_mul_corner hx hη t t' hd b', ← mul_assoc,
        F.upper_mul_upper_ne hx hη t t hb' (Or.inr ⟨rfl, hne⟩), zero_mul]
    · rw [S.corner_ne t t' le_rfl haa d hd, mul_zero, zero_mul]
  · rw [F.upper_G_upper_ne hx hη s h h' hb hb' hne]
    simp

/-! ### The equivalences -/

omit [Algebra ℂ B] in
/-- Equivalences of idempotents compose. -/
theorem pair_comp {A A' C C' o p e : B} (h1 : A * A' = o) (h2 : A' * A = p)
    (h3 : C * C' = p) (h4 : C' * C = e) (hA : A * p = A) (hC : p * C = C) :
    A * C * (C' * A') = o ∧ C' * A' * (A * C) = e := by
  constructor
  · rw [mul_assoc, ← mul_assoc C, h3, ← mul_assoc, hA, h1]
  · rw [mul_assoc, ← mul_assoc A', h2, hC, h4]

/-- The equivalence between two walks with one end point. -/
theorem exists_upper_pair_same (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a b : Γ.V}
    (t t' : Γ.Walk (m + 1) a) (hb : b ∈ upNbr Γ m a) :
    ∃ U ∈ M.level (m + 2), ∃ U' ∈ M.level (m + 2), U * U' = F.upper t b ∧
      U' * U = F.upper t' b ∧ F.upper t b * U = U ∧ U * F.upper t' b = U ∧
      F.upper t' b * U' = U' ∧ U' * F.upper t b = U' := by
  obtain ⟨U, hU, U', hU', hUU, hU'U, htU, hUt, htU', hU't⟩ := S.corner_eq t t' le_rfl
  have hcomm : F.upper t b * U = U * F.upper t' b := by
    have e := F.upper_mul_corner hx hη t t' hU b
    rwa [htU, hUt] at e
  have hcomm' : F.upper t' b * U' = U' * F.upper t b := by
    have e := F.upper_mul_corner hx hη t' t hU' b
    rwa [htU', hU't] at e
  have hself := F.upper_mul_self hx hη t hb
  have hself' := F.upper_mul_self hx hη t' hb
  refine ⟨F.upper t b * U, mul_mem (F.upper_mem hx t b) (M.mem_level_of_le (Nat.le_succ _) hU),
    F.upper t' b * U', mul_mem (F.upper_mem hx t' b) (M.mem_level_of_le (Nat.le_succ _) hU'),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcomm, mul_assoc U, ← mul_assoc (F.upper t' b), hself', ← mul_assoc U, ← hcomm,
      mul_assoc, hUU, F.upper_mul_P]
  · rw [hcomm', mul_assoc U', ← mul_assoc (F.upper t b), hself, ← mul_assoc U', ← hcomm',
      mul_assoc, hU'U, F.upper_mul_P]
  · rw [← mul_assoc, hself]
  · rw [hcomm, mul_assoc, hself']
  · rw [← mul_assoc, hself']
  · rw [hcomm', mul_assoc, hself]

/-- The equivalence between two exchanged walks: the crossing, normalised. -/
theorem exists_upper_pair_swap (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {ν a a' b : Γ.V}
    (s : Γ.Walk m ν) (h : a ∈ Γ.nbr ν) (h' : a' ∈ Γ.nbr ν) (hb : b ∈ upNbr Γ m a)
    (hb' : b ∈ upNbr Γ m a') (haa : a ≠ a') (hu : Γ.val ν a' = Γ.val a b)
    (hv : Γ.val a' b = Γ.val ν a)
    (hβ : crossWeight q (Γ.val ν a) (Γ.val a b) ≠ 0) :
    ∃ U ∈ M.level (m + 2), ∃ U' ∈ M.level (m + 2), U * U' = F.upper (.cons s a h) b ∧
      U' * U = F.upper (.cons s a' h') b ∧ F.upper (.cons s a h) b * U = U ∧
      U * F.upper (.cons s a' h') b = U ∧ F.upper (.cons s a' h') b * U' = U' ∧
      U' * F.upper (.cons s a h) b = U' := by
  set p := F.upper (.cons s a h) b with hp
  set p' := F.upper (.cons s a' h') b with hp'
  have hpp : p * p = p := F.upper_mul_self hx hη _ hb
  have hpp' : p' * p' = p' := F.upper_mul_self hx hη _ hb'
  have hG : (M.G m : B) ∈ M.level (m + 2) := M.G_mem (by omega)
  have hpm : p ∈ M.level (m + 2) := F.upper_mem hx _ _
  have hpm' : p' ∈ M.level (m + 2) := F.upper_mem hx _ _
  refine ⟨p * M.G m * p', mul_mem (mul_mem hpm hG) hpm',
    (crossWeight q (Γ.val ν a) (Γ.val a b))⁻¹ • (p' * M.G m * p),
    Subalgebra.smul_mem _ (mul_mem (mul_mem hpm' hG) hpm) _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_smul_comm, hp, hp', F.upper_G_upper_mul hx hη s h h' hb hb' haa hu hv, smul_smul,
      inv_mul_cancel₀ hβ, one_smul]
  · rw [smul_mul_assoc, hp, hp', F.upper_G_upper_mul hx hη s h' h hb' hb haa.symm hv.symm hu.symm,
      smul_smul, hu, hv, crossWeight_comm q (Γ.val a b), inv_mul_cancel₀ hβ, one_smul]
  · rw [← mul_assoc, ← mul_assoc, hpp]
  · rw [mul_assoc, hpp']
  · rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, hpp']
  · rw [smul_mul_assoc, mul_assoc, hpp]

/-- **The idempotents of equal vertices are equivalent.** -/
theorem upper_corner_eq (hx : loop r q ≠ 0) (hη : eta q ≠ 0) {a a' b : Γ.V}
    (t : Γ.Walk (m + 1) a) (t' : Γ.Walk (m + 1) a') (hb : b ∈ upNbr Γ m a)
    (hb' : b ∈ upNbr Γ m a') :
    ∃ U ∈ M.level (m + 2), ∃ U' ∈ M.level (m + 2), U * U' = F.upper t b ∧
      U' * U = F.upper t' b ∧ F.upper t b * U = U ∧ U * F.upper t' b = U ∧
      F.upper t' b * U' = U' ∧ U' * F.upper t b = U' := by
  rcases eq_or_ne a a' with rfl | haa
  · exact F.exists_upper_pair_same hx hη t t' hb
  obtain ⟨b1, b2, b3⟩ := deg_of_mem_upNbr t hb
  obtain ⟨c1, c2, c3⟩ := deg_of_mem_upNbr t' hb'
  obtain ⟨ν, n1, n2, n3, n4, n5, n6⟩ := Γ.diamond b1 c1 (by omega) (by omega) haa
  obtain ⟨s⟩ : Nonempty (Γ.Walk m ν) := Γ.exists_walk hx ⟨by omega, by omega⟩
  obtain ⟨A, hA, A', hA', A1, A2, A3, A4, A5, A6⟩ :=
    F.exists_upper_pair_same hx hη t (.cons s a n1) hb
  obtain ⟨K, hK, K', hK', K1, K2, K3, K4, K5, K6⟩ :=
    F.exists_upper_pair_swap hx hη s n1 n2 hb hb' haa n4 n5.symm n6
  obtain ⟨C, hC, C', hC', C1, C2, C3, C4, C5, C6⟩ :=
    F.exists_upper_pair_same hx hη (.cons s a' n2) t' hb'
  obtain ⟨u1, u2⟩ := pair_comp A1 A2 K1 K2 A4 K3
  obtain ⟨w1, w2⟩ := pair_comp u1 u2 C1 C2 (by rw [mul_assoc, K4]) C3
  exact ⟨A * K * C, mul_mem (mul_mem hA hK) hC, C' * (K' * A'), mul_mem hC' (mul_mem hK' hA'),
    w1, w2, by rw [← mul_assoc, ← mul_assoc, A3], by rw [mul_assoc, C4],
    by rw [← mul_assoc, C5], by rw [mul_assoc, mul_assoc, A6]⟩

end IdealFrame

end MarkovModel

end BMW
