import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Defs

noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction

namespace Rotation

/-- weights a, b, c, d on the points p₁, p₂, p₃, p₄ -/
def w4 {V : Type} (p₁ p₂ p₃ p₄ : V) (a b c d : ℝ) (v : V) : ℝ :=
  (if v = p₁ then a else 0) + (if v = p₂ then b else 0) + (if v = p₃ then c else 0) +
    (if v = p₄ then d else 0)

theorem w4_sum {V E : Type} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (p₁ p₂ p₃ p₄ : V) (a b c d : ℝ) (F : V → E) :
    ∑ v, w4 p₁ p₂ p₃ p₄ a b c d v • F v = a • F p₁ + b • F p₂ + c • F p₃ + d • F p₄ := by
  simp only [w4, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem w4_total {V : Type} [Fintype V] (p₁ p₂ p₃ p₄ : V) (a b c d : ℝ) :
    ∑ v, w4 p₁ p₂ p₃ p₄ a b c d v = a + b + c + d := by
  simp only [w4, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem w4_nonneg {V : Type} (p₁ p₂ p₃ p₄ : V) {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (v : V) : 0 ≤ w4 p₁ p₂ p₃ p₄ a b c d v := by
  unfold w4; split_ifs <;> positivity

theorem w4_comp_symm {V : Type} (e : V ≃ V) (p₁ p₂ p₃ p₄ : V) (a b c d : ℝ) :
    w4 p₁ p₂ p₃ p₄ a b c d ∘ e.symm = w4 (e p₁) (e p₂) (e p₃) (e p₄) a b c d := by
  funext v; simp only [Function.comp, w4, Equiv.symm_apply_eq]

theorem w4_comp {V : Type} (e : V ≃ V) (p₁ p₂ p₃ p₄ : V) (a b c d : ℝ) :
    w4 (e p₁) (e p₂) (e p₃) (e p₄) a b c d ∘ e = w4 p₁ p₂ p₃ p₄ a b c d := by
  funext v; simp only [Function.comp, w4, EmbeddingLike.apply_eq_iff_eq]

theorem pol_periodic (n : ℕ) (j : Fin n) (θ s : ℝ) (q : ℤ) :
    Pol n j (θ + 4 * q) s = Pol n j θ s := by
  have h1 : Circle.exp (π / 2 * (θ + 4 * q + s)) = Circle.exp (π / 2 * (θ + s)) := by
    rw [show π / 2 * (θ + 4 * q + s) = π / 2 * (θ + s) + q * (2 * π) by ring,
      Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  have h2 : Circle.exp (π / 2 * (θ + 4 * q - s)) = Circle.exp (π / 2 * (θ - s)) := by
    rw [show π / 2 * (θ + 4 * q - s) = π / 2 * (θ - s) + q * (2 * π) by ring,
      Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  unfold Pol; rw [h1, h2]

theorem finRotate_iter_self (n : ℕ) (j : Fin n) : (finRotate n)^[n] j = j := by
  cases n with
  | zero => exact j.elim0
  | succ m =>
    have h := congrFun (finCycle_eq_finRotate_iterate (n := m + 1) (k := Fin.last m)) j
    simp only [finCycle_apply, Fin.val_last] at h
    rw [Function.iterate_succ_apply', ← h, finRotate_apply, add_assoc, Fin.last_add_one,
      add_zero]

theorem rotV_iter (n k : ℕ) (v : Vx n) : (rotV n)^[k] v = match v with
    | Sum.inl (j, m) => Sum.inl ((finRotate n)^[k] j, m)
    | Sum.inr (Sum.inl (j, m)) => Sum.inr (Sum.inl ((finRotate n)^[k] j, m))
    | Sum.inr (Sum.inr (Sum.inl j)) => Sum.inr (Sum.inr (Sum.inl ((finRotate n)^[k] j)))
    | Sum.inr (Sum.inr (Sum.inr b)) => Sum.inr (Sum.inr (Sum.inr b)) := by
  induction k with
  | zero => rcases v with ⟨j, m⟩ | ⟨j, m⟩ | j | b <;> rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases v with ⟨j, m⟩ | ⟨j, m⟩ | j | b <;>
      simp [rotV, Function.iterate_succ_apply']

theorem rotV_iter_self (n : ℕ) (v : Vx n) : (rotV n)^[n] v = v := by
  rw [rotV_iter]; rcases v with ⟨j, m⟩ | ⟨j, m⟩ | j | b <;> simp [finRotate_iter_self]

theorem rotV_symm_iter_self (n : ℕ) (v : Vx n) : (⇑(rotV n).symm)^[n] v = v := by
  have h := ((rotV n).left_inv).iterate n v
  have h2 : (rotV n)^[n] v = v := rotV_iter_self n v
  exact (congrArg _ h2.symm).trans h

theorem isPt_w4 {V ι : Type} [Fintype V] {K : Tri V ι} {Y : ExtendedSurface} (R : Rz K Y)
    (x : Y.carrier) (p₁ p₂ p₃ p₄ : V) {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hs : a + b + c + d = 1)
    (hx : (Y.pl.homeo.symm x : EuclideanSpace ℝ (Fin Y.pl.N)) =
      a • R.vtx p₁ + b • R.vtx p₂ + c • R.vtx p₃ + d • R.vtx p₄) :
    R.IsPt x (w4 p₁ p₂ p₃ p₄ a b c d) :=
  ⟨w4_nonneg p₁ p₂ p₃ p₄ ha hb hc hd, by rw [w4_total]; exact hs, by rw [w4_sum]; exact hx⟩

theorem pl_of_isPt {V ι : Type} [Fintype V] {K : Tri V ι} {Y : ExtendedSurface} {R : Rz K Y}
    {x : Y.carrier} {p₁ p₂ p₃ p₄ : V} {a b c d : ℝ} (h : R.IsPt x (w4 p₁ p₂ p₃ p₄ a b c d)) :
    (Y.pl.homeo.symm x : EuclideanSpace ℝ (Fin Y.pl.N)) =
      a • R.vtx p₁ + b • R.vtx p₂ + c • R.vtx p₃ + d • R.vtx p₄ :=
  h.2.2.trans (w4_sum _ _ _ _ _ _ _ _ _)

/-- the weight law of a rotation -/
def Law {n : ℕ} (S : StdS n) (ρ : Auto S) : Prop :=
  ∀ x w, S.real.IsPt x w → S.real.IsPt (ρ.toHomeomorph x) (w ∘ (rotV n).symm)

theorem rot_w4 {n : ℕ} {S : StdS n} {ρ : Auto S} (hρ : Law S ρ) {x : S.Q.carrier}
    {p₁ p₂ p₃ p₄ : Vx n} {a b c d : ℝ} (h : S.real.IsPt x (w4 p₁ p₂ p₃ p₄ a b c d)) :
    S.real.IsPt (ρ.toHomeomorph x)
      (w4 (rotV n p₁) (rotV n p₂) (rotV n p₃) (rotV n p₄) a b c d) := by
  have h' := hρ x _ h
  rwa [w4_comp_symm] at h'

theorem rot_inv (RF : RealFacts) {n : ℕ} {S : StdS n} (hK : (Kn n).Good) {ρ : Auto S}
    (hρ : Law S ρ) (y : S.Q.carrier) (w : Vx n → ℝ) (h : S.real.IsPt y w) :
    S.real.IsPt (ρ.toHomeomorph.symm y) (w ∘ rotV n) := by
  have F := RF _ _ (Kn n) _ S.real hK
  obtain ⟨w₀, f, h₀, -, -⟩ := F.1 (ρ.toHomeomorph.symm y)
  have h₁ := hρ _ _ h₀
  rw [Homeomorph.apply_symm_apply] at h₁
  have e := F.2.2.2.1 y _ _ h₁ h
  subst e
  convert h₀ using 1
  funext v; simp

theorem rot_inv_w4 (RF : RealFacts) {n : ℕ} {S : StdS n} (hK : (Kn n).Good) {ρ : Auto S}
    (hρ : Law S ρ) {y : S.Q.carrier} {p₁ p₂ p₃ p₄ : Vx n} {a b c d : ℝ}
    (h : S.real.IsPt y (w4 (rotV n p₁) (rotV n p₂) (rotV n p₃) (rotV n p₄) a b c d)) :
    S.real.IsPt (ρ.toHomeomorph.symm y) (w4 p₁ p₂ p₃ p₄ a b c d) := by
  have h' := rot_inv RF hK hρ y _ h
  rwa [w4_comp] at h'

/-- the four edges of seam j -/
def Edge {n : ℕ} (j : Fin n) (p q : Vx n) : Prop :=
  (p, q) = (vB j 1, vI j 1) ∨ (p, q) = (vI j 1, vS j) ∨
    (p, q) = (vS j, vI (finRotate n j) 3) ∨
    (p, q) = (vI (finRotate n j) 3, vB (finRotate n j) 3)

theorem edge_fwd {n : ℕ} {j : Fin n} {p q : Vx n} (h : Edge j p q) :
    Edge (finRotate n j) (rotV n p) (rotV n q) := by
  rcases h with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem edge_bwd {n : ℕ} {j : Fin n} {p q : Vx n} (h : Edge (finRotate n j) p q) :
    ∃ p₀ q₀, Edge j p₀ q₀ ∧ p = rotV n p₀ ∧ q = rotV n q₀ := by
  rcases h with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact ⟨_, _, Or.inl rfl, rfl, rfl⟩
  · exact ⟨_, _, Or.inr (Or.inl rfl), rfl, rfl⟩
  · exact ⟨_, _, Or.inr (Or.inr (Or.inl rfl)), rfl, rfl⟩
  · exact ⟨_, _, Or.inr (Or.inr (Or.inr rfl)), rfl, rfl⟩

theorem seam_image (RF : RealFacts) {n : ℕ} {S : StdS n} (hK : (Kn n).Good) {ρ : Auto S}
    (hρ : Law S ρ) (j : Fin n) :
    ρ.toHomeomorph '' seamSet S j = seamSet S (finRotate n j) := by
  ext y
  constructor
  · rintro ⟨x, ⟨u, p, q, hu, hE, hx⟩, rfl⟩
    have hp := isPt_w4 S.real x p q p q (sub_nonneg.2 hu.2) hu.1 le_rfl le_rfl (by ring)
      (by rw [hx]; simp)
    refine ⟨u, rotV n p, rotV n q, hu, edge_fwd hE, ?_⟩
    rw [pl_of_isPt (rot_w4 hρ hp)]; simp
  · rintro ⟨u, p', q', hu, hE, hy⟩
    obtain ⟨p, q, hE', rfl, rfl⟩ := edge_bwd hE
    have hp := isPt_w4 S.real y (rotV n p) (rotV n q) (rotV n p) (rotV n q) (sub_nonneg.2 hu.2)
      hu.1 le_rfl le_rfl (by ring) (by rw [hy]; simp)
    refine ⟨ρ.toHomeomorph.symm y, ⟨u, p, q, hu, hE', ?_⟩, by simp⟩
    rw [pl_of_isPt (rot_inv_w4 RF hK hρ hp)]; simp

theorem iter_law {n : ℕ} {S : StdS n} {ρ : Auto S} (hρ : Law S ρ) (x : S.Q.carrier)
    (w : Vx n → ℝ) (h : S.real.IsPt x w) (k : ℕ) :
    S.real.IsPt ((fun y => ρ.toHomeomorph y)^[k] x) (w ∘ (⇑(rotV n).symm)^[k]) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ]
    exact hρ _ _ ih

theorem iter_self (RF : RealFacts) {n : ℕ} {S : StdS n} (hK : (Kn n).Good) {ρ : Auto S}
    (hρ : Law S ρ) (x : S.Q.carrier) : (fun y => ρ.toHomeomorph y)^[n] x = x := by
  have F := RF _ _ (Kn n) _ S.real hK
  obtain ⟨w, f, hw, -, -⟩ := F.1 x
  have h := iter_law hρ x w hw n
  have e : w ∘ (⇑(rotV n).symm)^[n] = w := by
    funext v; simp only [Function.comp, rotV_symm_iter_self]
  rw [e] at h
  exact F.2.2.1 _ _ _ h hw

theorem ex_pt (RF : RealFacts) {n : ℕ} (S : StdS n) (hK : (Kn n).Good) (p₁ p₂ p₃ p₄ : Vx n)
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : a + b + c + d = 1)
    (f : Fin 3 → Vx n) (hf : (Kn n).pos f)
    (hsupp : ∀ v, v ∉ range f → w4 p₁ p₂ p₃ p₄ a b c d v = 0) :
    ∃ x, S.real.IsPt x (w4 p₁ p₂ p₃ p₄ a b c d) :=
  (RF _ _ (Kn n) _ S.real hK).2.1 _ f (w4_nonneg p₁ p₂ p₃ p₄ ha hb hc hd)
    (by rw [w4_total]; exact hs) hf hsupp

/-- every (u, s) of the unit square is the collar coordinate of a point of square m -/
theorem sq_pt (RF : RealFacts) {n : ℕ} (S : StdS n) (hK : (Kn n).Good) (j : Fin n) (m : Fin 4)
    {u s : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ a b c d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a + b + c + d = 1 ∧ b + d = u ∧
      c + d = s ∧
        ∃ x, S.real.IsPt x (w4 (vB j m) (vB j (m + 1)) (vI j m) (vI j (m + 1)) a b c d) := by
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨hs0, hs1⟩ := hs
  by_cases hm : (m : ℕ) < 2
  · by_cases hus : u ≤ s
    · refine ⟨1 - s, 0, s - u, u, by linarith, le_rfl, by linarith, hu0, by ring, by ring, by ring,
        ex_pt RF S hK _ _ _ _ (by linarith) le_rfl (by linarith) hu0 (by ring)
          ![vB j m, vI j (m + 1), vI j m] (Or.inl (Gen.c2 j m hm)) ?_⟩
      intro v hv
      have h0 : v ≠ vB j m := fun h => hv ⟨0, h.symm⟩
      have h1 : v ≠ vI j (m + 1) := fun h => hv ⟨1, h.symm⟩
      have h2 : v ≠ vI j m := fun h => hv ⟨2, h.symm⟩
      simp [w4, h0, h1, h2]
    · refine ⟨1 - u, u - s, 0, s, by linarith, by linarith, le_rfl, hs0, by ring, by ring, by ring,
        ex_pt RF S hK _ _ _ _ (by linarith) (by linarith) le_rfl hs0 (by ring)
          ![vB j m, vB j (m + 1), vI j (m + 1)] (Or.inl (Gen.c1 j m hm)) ?_⟩
      intro v hv
      have h0 : v ≠ vB j m := fun h => hv ⟨0, h.symm⟩
      have h1 : v ≠ vB j (m + 1) := fun h => hv ⟨1, h.symm⟩
      have h2 : v ≠ vI j (m + 1) := fun h => hv ⟨2, h.symm⟩
      simp [w4, h0, h1, h2]
  · have hm' : 2 ≤ (m : ℕ) := by omega
    by_cases hus : u + s ≤ 1
    · refine ⟨1 - u - s, u, s, 0, by linarith, hu0, hs0, le_rfl, by ring, by ring, by ring,
        ex_pt RF S hK _ _ _ _ (by linarith) hu0 hs0 le_rfl (by ring)
          ![vB j m, vB j (m + 1), vI j m] (Or.inl (Gen.c3 j m hm')) ?_⟩
      intro v hv
      have h0 : v ≠ vB j m := fun h => hv ⟨0, h.symm⟩
      have h1 : v ≠ vB j (m + 1) := fun h => hv ⟨1, h.symm⟩
      have h2 : v ≠ vI j m := fun h => hv ⟨2, h.symm⟩
      simp [w4, h0, h1, h2]
    · refine ⟨0, 1 - s, 1 - u, u + s - 1, le_rfl, by linarith, by linarith, by linarith, by ring,
        by ring, by ring,
        ex_pt RF S hK _ _ _ _ le_rfl (by linarith) (by linarith) (by linarith) (by ring)
          ![vB j (m + 1), vI j (m + 1), vI j m] (Or.inl (Gen.c4 j m hm')) ?_⟩
      intro v hv
      have h0 : v ≠ vB j (m + 1) := fun h => hv ⟨0, h.symm⟩
      have h1 : v ≠ vI j (m + 1) := fun h => hv ⟨1, h.symm⟩
      have h2 : v ≠ vI j m := fun h => hv ⟨2, h.symm⟩
      simp [w4, h0, h1, h2]

/-- θ = m + u + 4 q with m a quarter and u ∈ [0, 1) -/
theorem decomp (θ : ℝ) : ∃ (m : Fin 4) (u : ℝ) (q : ℤ), u ∈ Icc (0 : ℝ) 1 ∧
    θ = ((m : ℕ) : ℝ) + u + 4 * q := by
  set q := ⌊θ / 4⌋
  have hq1 : (q : ℝ) ≤ θ / 4 := Int.floor_le _
  have hq2 : θ / 4 < q + 1 := Int.lt_floor_add_one _
  set r := θ - 4 * q
  have hr0 : 0 ≤ r := by simp only [r]; linarith
  have hr4 : r < 4 := by simp only [r]; linarith
  have hk : ⌊r⌋₊ < 4 := (Nat.floor_lt hr0).2 (by exact_mod_cast hr4)
  refine ⟨⟨⌊r⌋₊, hk⟩, r - ⌊r⌋₊, q, ⟨sub_nonneg.2 (Nat.floor_le hr0), ?_⟩, ?_⟩
  · have := Nat.lt_floor_add_one r; linarith
  · simp only [r]; ring

theorem polar_fwd (RF : RealFacts) {n : ℕ} {S : StdS n} (hK : (Kn n).Good) {ρ : Auto S}
    (hρ : Law S ρ) (j : Fin n) (θ s : ℝ) (x : S.Q.carrier) (hs : s ∈ Icc (0 : ℝ) 1)
    (hx : (S.Q.chart x : ℂ) = Pol n j θ s) :
    (S.Q.chart (ρ.toHomeomorph x) : ℂ) = Pol n (finRotate n j) θ s := by
  obtain ⟨m, u, q, hu, hθ⟩ := decomp θ
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hsum, hbd, hcd, x', hx'⟩ := sq_pt RF S hK j m hu hs
  have e1 := S.polar j m a b c d x' ha hb hc hd hsum (pl_of_isPt hx')
  have hmu : ((m : ℕ) : ℝ) + b + d = (m : ℕ) + u := by rw [← hbd]; ring
  rw [hmu, hcd, ← pol_periodic n j _ s q, ← hθ, ← hx] at e1
  have e : x' = x := S.Q.chart.injective (Subtype.ext e1)
  subst e
  have h2 := rot_w4 hρ hx'
  have e2 := S.polar (finRotate n j) m a b c d _ ha hb hc hd hsum (pl_of_isPt h2)
  rw [e2, hmu, hcd, hθ, pol_periodic]

theorem polar_iff (RF : RealFacts) (MC : ModelCover) {n : ℕ} (hn : 0 < n) {S : StdS n}
    (hK : (Kn n).Good) {ρ : Auto S} (hρ : Law S ρ) (j : Fin n) (θ s : ℝ) (x : S.Q.carrier)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (S.Q.chart x : ℂ) = Pol n j θ s ↔
      (S.Q.chart (ρ.toHomeomorph x) : ℂ) = Pol n (finRotate n j) θ s := by
  refine ⟨polar_fwd RF hK hρ j θ s x hs, fun h => ?_⟩
  have hmem : Pol n j θ s ∈ modelSurface n :=
    ((MC n hn).1 _).2 (Or.inr (Or.inr ⟨j, θ, s, hs, rfl⟩))
  set x'' := S.Q.chart.symm ⟨_, hmem⟩
  have hx'' : (S.Q.chart x'' : ℂ) = Pol n j θ s := by simp [x'']
  have h' := polar_fwd RF hK hρ j θ s x'' hs hx''
  have e : x'' = x := ρ.toHomeomorph.injective (S.Q.chart.injective (Subtype.ext (h'.trans h.symm)))
  rw [← e, hx'']

end Rotation

theorem rotEx : SimpPos → RealFacts → KnGood → ModelCover → RotEx := by
  intro SP RF KG MC n S hn
  obtain ⟨hK, -, hpos⟩ := KG n hn
  obtain ⟨ρ, hρ, hpar⟩ := SP (Vx n) (Fin n) (Vx n) (Fin n) (Kn n) (Kn n) _ _ S.real S.real
    (rotV n) (finRotate n) hK hK hpos (fun _ _ => rfl) S.Q.form_eq_zero S.Q.form_eq_zero
  refine ⟨ρ, hρ, ?_, Rotation.seam_image RF hK hρ, Rotation.iter_self RF hK hρ,
    fun j θ s x hs => Rotation.polar_iff RF MC hn hK hρ j θ s x hs⟩
  intro j t
  rw [S.numbering_eq, S.numbering_eq]
  exact hpar j t

theorem rotTwist : ModelCover → ProfFacts → RotTwist := by
  intro _ PF n S ρ h h' j hρ hh hh' x
  set j' := finRotate n j
  apply S.Q.chart.injective
  apply Subtype.ext
  by_cases hc : ∃ θ s : ℝ, s ∈ Icc (0 : ℝ) 1 ∧ (S.Q.chart x : ℂ) = Pol n j θ s
  · obtain ⟨θ, s, hs, hx⟩ := hc
    have e1 : (S.Q.chart (h.toHomeomorph x) : ℂ) = Pol n j (θ - 4 * s) s := by
      rw [hh x, hx]; exact (PF n j).2.2.2.2.1 θ s hs
    have e2 : (S.Q.chart (ρ.toHomeomorph x) : ℂ) = Pol n j' θ s := (hρ.collar j θ s x hs).1 hx
    rw [(hρ.collar j (θ - 4 * s) s _ hs).1 e1, hh', e2]
    exact ((PF n j').2.2.2.2.1 θ s hs).symm
  · simp only [not_exists, not_and] at hc
    have e1 : h.toHomeomorph x = x := by
      apply S.Q.chart.injective; apply Subtype.ext
      rw [hh x]
      exact (PF n j).2.2.2.2.2 _ (S.Q.chart x).2 fun θ s hs => hc θ s hs
    have e2 : h'.toHomeomorph (ρ.toHomeomorph x) = ρ.toHomeomorph x := by
      apply S.Q.chart.injective; apply Subtype.ext
      rw [hh']
      refine (PF n j').2.2.2.2.2 _ (S.Q.chart _).2 fun θ s hs he => hc θ s hs ?_
      exact (hρ.collar j θ s x hs).2 he
    rw [e1, e2]

end StandardSurfaceConstruction

end
