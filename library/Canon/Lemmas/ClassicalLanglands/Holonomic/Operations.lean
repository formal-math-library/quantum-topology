import Canon.Lemmas.ClassicalLanglands.Holonomic.Inequality

/-!
# Operations preserving holonomic Weyl modules

Holonomicity is transported along equivariant injections and surjections, polynomial changes of
generators, localisation at a polynomial and one-coordinate Fourier transforms; the polynomial
ring is holonomic; and for a coordinate `t` the kernel and the cokernel of `X t`, as well as
those of `D t`, are holonomic in the remaining coordinates. The last four facts are restriction
to a hyperplane and integration along a coordinate line.
-/

noncomputable section

open MvPolynomial

variable {k : Type*} [Field k] {n : ℕ} {M : Type*} [AddCommGroup M] [Module k M]

namespace WeylAction

section Transport

variable {W : WeylAction k n M}

/-- Operators moving a filtration a bounded number of steps define a holonomic action as soon as
the filtration has holonomic growth. This covers changes of coordinates. -/
theorem IsHolonomic.of_bounded {W' : WeylAction k n M} {F : ℕ → Submodule k M} {c : ℕ} (e : ℕ)
    (hF : W.IsFiltration F) (hc : ∀ j, Module.finrank k (F j) ≤ c * (j + 1) ^ n)
    (hX : ∀ i j, ∀ m ∈ F j, W'.X i m ∈ F (j + e)) (hD : ∀ i j, ∀ m ∈ F j, W'.D i m ∈ F (j + e)) :
    W'.IsHolonomic := by
  refine ⟨fun j => F ((e + 1) * j), c * (e + 1) ^ n, ⟨fun a b h => hF.mono (Nat.mul_le_mul_left _ h),
    fun j => hF.finite _, fun i j m hm => hF.mono ?_ (hX i _ m hm),
    fun i j m hm => hF.mono ?_ (hD i _ m hm), fun m => ?_⟩, fun j => (hc _).trans ?_⟩
  · nlinarith
  · nlinarith
  · exact (hF.exhaustive m).imp fun j hj => hF.mono (Nat.le_mul_of_pos_left j (by omega)) hj
  · rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) n)

variable {M' : Type*} [AddCommGroup M'] [Module k M'] {W' : WeylAction k n M'} (ι : M →ₗ[k] M')

/-- An equivariant image of a holonomic module is holonomic. -/
theorem IsHolonomic.of_surjective (h : W.IsHolonomic) (hι : Function.Surjective ι)
    (hX : ∀ i m, ι (W.X i m) = W'.X i (ι m)) (hD : ∀ i m, ι (W.D i m) = W'.D i (ι m)) :
    W'.IsHolonomic := by
  obtain ⟨F, c, hF, hc⟩ := h
  refine ⟨fun j => (F j).map ι, c, ⟨fun _ _ h => Submodule.map_mono (hF.mono h),
    fun j => have := hF.finite j; inferInstance, fun i j => ?_, fun i j => ?_, fun m => ?_⟩,
    fun j => ?_⟩
  · rintro _ ⟨m, hm, rfl⟩; exact ⟨_, hF.X_mem i j m hm, hX i m⟩
  · rintro _ ⟨m, hm, rfl⟩; exact ⟨_, hF.D_mem i j m hm, hD i m⟩
  · obtain ⟨m, rfl⟩ := hι m
    exact (hF.exhaustive m).imp fun j hj => ⟨m, hj, rfl⟩
  · have := hF.finite j
    exact (Submodule.finrank_map_le _ _).trans (hc j)

/-- A module with an equivariant injection into a holonomic one is holonomic. -/
theorem IsHolonomic.of_injective (h : W'.IsHolonomic) (hι : Function.Injective ι)
    (hX : ∀ i m, ι (W.X i m) = W'.X i (ι m)) (hD : ∀ i m, ι (W.D i m) = W'.D i (ι m)) :
    W.IsHolonomic := by
  obtain ⟨F, c, hF, hc⟩ := h
  have hinj : ∀ j, Function.Injective (ι.restrict (p := (F j).comap ι) (q := F j) fun _ h => h) :=
    fun j a b h => Subtype.ext (hι (congrArg Subtype.val h :))
  refine ⟨fun j => (F j).comap ι, c, ⟨fun _ _ h => Submodule.comap_mono (hF.mono h),
    fun j => have := hF.finite j; Module.Finite.of_injective _ (hinj j), fun i j m hm => ?_,
    fun i j m hm => ?_, fun m => hF.exhaustive _⟩, fun j => ?_⟩
  · rw [Submodule.mem_comap, hX]; exact hF.X_mem i j _ hm
  · rw [Submodule.mem_comap, hD]; exact hF.D_mem i j _ hm
  · have := hF.finite j
    exact (LinearMap.finrank_le_finrank_of_injective (hinj j)).trans (hc j)

/-- The operator of a polynomial in the coordinates has at most its degree. -/
theorem IsFiltration.xPoly_mem {F : ℕ → Submodule k M} (hF : W.IsFiltration F)
    {f : MvPolynomial (Fin n) k} {d j : ℕ} (hd : f.totalDegree ≤ d) {m : M} (hm : m ∈ F j) :
    W.xPoly f m ∈ F (j + d) := by
  rw [f.as_sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [← mul_one (coeff _ f), ← smul_eq_mul, ← smul_monomial, map_smul, LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ <| hF.mono
    (Nat.add_le_add_left ((le_totalDegree hs).trans hd) j)
    (commutingEval_monomial_mem W.commute_X hF.X_mem s j m hm)

/-- An equivariant map intertwines polynomials in the coordinates. -/
theorem intertwine_xPoly (hX : ∀ i m, ι (W.X i m) = W'.X i (ι m)) (f : MvPolynomial (Fin n) k)
    (m : M) : ι (W.xPoly f m) = W'.xPoly f (ι m) := by
  induction f using MvPolynomial.induction_on generalizing m with
  | C a => simp [← MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hX]

/-- Localisation at a polynomial preserves holonomicity: if a polynomial `f` acts injectively on
`M'`, is surjective there, and every element of `M'` becomes an image of `M` after multiplication
by a power of `f`, then `M'` is holonomic with `M`. -/
theorem IsHolonomic.of_localization (h : W.IsHolonomic) (f : MvPolynomial (Fin n) k)
    (hX : ∀ i m, ι (W.X i m) = W'.X i (ι m)) (hD : ∀ i m, ι (W.D i m) = W'.D i (ι m))
    (hinj : Function.Injective (W'.xPoly f))
    (hgen : ∀ m', ∃ (p : ℕ) (m : M), W'.xPoly (f ^ p) m' = ι m) :
    W'.IsHolonomic := by
  classical
  obtain ⟨F, c, hF, hc⟩ := h
  set d := f.totalDegree
  let G : ℕ → Submodule k M' := fun j => ((F ((d + 1) * j)).map ι).comap (W'.xPoly (f ^ j))
  have hpowinj : ∀ j, Function.Injective (W'.xPoly (f ^ j)) := fun j => by
    rw [map_pow, Module.End.coe_pow]; exact hinj.iterate j
  have hsucc : ∀ j m', W'.xPoly (f ^ (j + 1)) m' = W'.xPoly f (W'.xPoly (f ^ j) m') := by
    intro j m'; rw [pow_succ', map_mul, Module.End.mul_apply]
  have hshift : ∀ j, ∀ m' ∈ G j, m' ∈ G (j + 1) := by
    rintro j m' ⟨m, hm, hmm⟩
    refine ⟨W.xPoly f m, hF.mono ?_ (hF.xPoly_mem le_rfl hm), ?_⟩
    · rw [mul_add, mul_one]; omega
    · rw [intertwine_xPoly ι hX, hmm, ← hsucc]
  have hres : ∀ j, Function.Injective ((W'.xPoly (f ^ j)).restrict (p := G j)
      (q := (F ((d + 1) * j)).map ι) fun _ h => h) :=
    fun j a b h => Subtype.ext (hpowinj j (congrArg Subtype.val h :))
  refine ⟨G, c * (d + 1) ^ n, ⟨monotone_nat_of_le_succ hshift, fun j => ?_, fun i j => ?_,
    fun i j => ?_, fun m' => ?_⟩, fun j => ?_⟩
  · have := hF.finite ((d + 1) * j)
    exact Module.Finite.of_injective _ (hres j)
  · rintro m' ⟨m, hm, hmm⟩
    refine ⟨W.xPoly (f * MvPolynomial.X i) m,
      hF.mono (le_of_eq (by rw [mul_add, mul_one])) (hF.xPoly_mem (d := d + 1) ?_ hm), ?_⟩
    · exact (totalDegree_mul _ _).trans (by simp [d])
    · rw [intertwine_xPoly ι hX, hmm, ← W'.xPoly_X i, ← Module.End.mul_apply,
        ← Module.End.mul_apply, ← map_mul, ← map_mul]
      exact congrArg (fun g => W'.xPoly g m') (by ring)
  · rintro m' ⟨m, hm, hmm⟩
    refine ⟨W.xPoly f (W.D i m) - (j : ℕ) • W.xPoly (pderiv i f) m, ?_, ?_⟩
    · refine sub_mem (hF.mono (le_of_eq (by rw [mul_add, mul_one]; omega))
        (hF.xPoly_mem le_rfl (hF.D_mem i _ m hm))) (nsmul_mem (hF.mono ?_
        (hF.xPoly_mem (d := d) ?_ hm)) _)
      · rw [mul_add, mul_one]; omega
      · exact Finset.sup_le fun s hs => sum_le_of_mem_support_pderiv (d := d)
          (fun t ht => (le_totalDegree ht).trans (Nat.le_succ _)) s hs
    · have hcomm : ∀ (g : MvPolynomial (Fin n) k) (u : M'), W'.xPoly g (W'.D i u) =
          W'.D i (W'.xPoly g u) - W'.xPoly (pderiv i g) u := fun g u => by
        rw [← W'.D_commutator_xPoly]; simp
      have hder : pderiv i (f ^ (j + 1)) = (j + 1 : ℕ) • (pderiv i f * f ^ j) := by
        rw [pderiv_pow, Nat.add_sub_cancel, nsmul_eq_mul]; ring
      rw [map_sub, map_nsmul, intertwine_xPoly ι hX, intertwine_xPoly ι hX, hD, hmm, hcomm f,
        hcomm (f ^ (j + 1)), hder, map_nsmul, LinearMap.smul_apply, succ_nsmul, map_mul,
        Module.End.mul_apply, ← hsucc]
      abel
  · obtain ⟨p, m, hm⟩ := hgen m'
    obtain ⟨l, hl⟩ := hF.exhaustive m
    refine ⟨p + l, W.xPoly (f ^ l) m, hF.mono ?_ (hF.xPoly_mem (totalDegree_pow f l) hl), ?_⟩
    · nlinarith
    · rw [intertwine_xPoly ι hX, ← hm, ← Module.End.mul_apply, ← map_mul, ← pow_add, add_comm]
  · have := hF.finite ((d + 1) * j)
    refine (LinearMap.finrank_le_finrank_of_injective (hres j)).trans
      ((Submodule.finrank_map_le _ _).trans ((hc _).trans ?_))
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) n)

end Transport

/-- The action on the polynomial ring by multiplication and partial differentiation. -/
def polynomial (k : Type*) [Field k] (n : ℕ) : WeylAction k n (MvPolynomial (Fin n) k) where
  X i := LinearMap.mulLeft k (MvPolynomial.X i)
  D i := (pderiv i).toLinearMap
  commute_X i j := LinearMap.ext fun p => by
    simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, mul_left_comm]
  commute_D i j := LinearMap.ext fun p => by
    ext s
    simp only [Module.End.mul_apply, Derivation.coeFn_coe, coeff_pderiv, Finsupp.add_apply,
      Nat.cast_add]
    classical
    rw [add_right_comm]
    rcases eq_or_ne i j with rfl | h
    · rfl
    · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h.symm]
      push_cast
      ring
  commutator i j := LinearMap.ext fun p => by
    classical
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Derivation.coeFn_coe,
      LinearMap.mulLeft_apply, pderiv_mul, pderiv_X, Pi.single_apply]
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h, h.symm]

/-- The polynomial ring is holonomic. -/
theorem isHolonomic_polynomial : (polynomial k n).IsHolonomic := by
  refine ⟨restrictTotalDegree (Fin n) k, 1, ⟨fun a b h p hp => ?_, fun j => inferInstance,
    fun i j p hp => ?_, fun i j p hp => ?_, fun p => ⟨p.totalDegree, ?_⟩⟩, fun j => ?_⟩
  · rw [mem_restrictTotalDegree] at hp ⊢; omega
  · rw [mem_restrictTotalDegree] at hp ⊢
    exact (totalDegree_mul _ _).trans (by simp; omega)
  · rw [mem_restrictTotalDegree] at hp ⊢
    exact Finset.sup_le fun s hs => (sum_le_of_mem_support_pderiv
      (fun t ht => (le_totalDegree ht).trans (hp.trans j.le_succ)) s hs).trans j.le_succ
  · rw [mem_restrictTotalDegree]
  · have e : {s : Fin n →₀ ℕ | ∀ a, s a ≤ j} ≃ (Fin n → Fin (j + 1)) :=
      { toFun := fun s a => ⟨s.1 a, Nat.lt_succ_of_le (s.2 a)⟩
        invFun := fun f => ⟨Finsupp.equivFunOnFinite.symm fun a => (f a : ℕ),
          fun a => Nat.le_of_lt_succ (f a).2⟩
        left_inv := fun s => Subtype.ext <| Finsupp.ext fun a => rfl
        right_inv := fun f => rfl }
    have hP : Module.finrank k (restrictDegree (Fin n) k j) = (j + 1) ^ n := by
      change Module.finrank k (restrictSupport k {s : Fin n →₀ ℕ | ∀ a, s a ≤ j}) = _
      rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport k _), Nat.card_congr e]
      simp [Nat.card_eq_fintype_card]
    rw [one_mul, ← hP]
    exact Submodule.finrank_mono (restrictTotalDegree_le_restrictDegree _ _ _)

section Coordinate

variable (W : WeylAction k (n + 1) M) (t : Fin (n + 1))

/-- The action of the coordinates other than `t`. -/
def forget : WeylAction k n M where
  X i := W.X (t.succAbove i)
  D i := W.D (t.succAbove i)
  commute_X _ _ := W.commute_X _ _
  commute_D _ _ := W.commute_D _ _
  commutator i j := by
    simp only [W.commutator, Fin.succAbove_right_inj]

/-- The partial Fourier transform in the coordinate `t`: `x_t ↦ ∂_t`, `∂_t ↦ -x_t`. -/
def fourier : WeylAction k (n + 1) M where
  X := Function.update W.X t (W.D t)
  D := Function.update W.D t (-W.X t)
  commute_X i j := by
    have h : ∀ a, a ≠ t → Commute (W.D t) (W.X a) := fun a ha =>
      sub_eq_zero.1 ((W.commutator t a).trans (if_neg ha.symm))
    simp only [Function.update_apply]
    split_ifs with hi hj hj
    exacts [Commute.refl _, h j hj, (h i hi).symm, W.commute_X i j]
  commute_D i j := by
    have h : ∀ a, a ≠ t → Commute (W.D a) (W.X t) := fun a ha =>
      sub_eq_zero.1 ((W.commutator a t).trans (if_neg ha))
    simp only [Function.update_apply]
    split_ifs with hi hj hj
    exacts [Commute.refl _, (h j hj).symm.neg_left, (h i hi).neg_right, W.commute_D i j]
  commutator i j := by
    simp only [Function.update_apply]
    rcases eq_or_ne i t with hi | hi <;> rcases eq_or_ne j t with hj | hj
    · simp only [hi, hj, ↓reduceIte]
      rw [← show W.D t * W.X t - W.X t * W.D t = 1 from (W.commutator t t).trans (if_pos rfl)]
      noncomm_ring
    · simp only [hi, hj, hj.symm, ↓reduceIte]
      rw [neg_mul, mul_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, (W.commute_X j t).eq,
        sub_self]
    · simp only [hi, hj, ↓reduceIte]
      rw [(W.commute_D i t).eq, sub_self]
    · simp only [hi, hj, ↓reduceIte]
      exact W.commutator i j

theorem fourier_X_self : (W.fourier t).X t = W.D t := by simp [fourier]

theorem forget_fourier : (W.fourier t).forget t = W.forget t := by
  simp only [forget, fourier, Function.update_of_ne (Fin.succAbove_ne t _)]

theorem isInvariant_forget_ker : (W.forget t).IsInvariant (LinearMap.ker (W.X t)) := by
  constructor <;> intro i m hm <;> rw [LinearMap.mem_ker] at hm ⊢ <;>
    rw [← Module.End.mul_apply]
  · simp only [forget, (W.commute_X t _).eq, Module.End.mul_apply, hm, map_zero]
  · have h : W.D (t.succAbove i) * W.X t = W.X t * W.D (t.succAbove i) :=
      sub_eq_zero.1 ((W.commutator _ t).trans (if_neg (Fin.succAbove_ne t i)))
    simp only [forget, ← h, Module.End.mul_apply, hm, map_zero]

theorem isInvariant_forget_range : (W.forget t).IsInvariant (LinearMap.range (W.X t)) := by
  constructor <;> rintro i _ ⟨m, rfl⟩
  · exact ⟨W.X (t.succAbove i) m, LinearMap.congr_fun (W.commute_X t _).eq m⟩
  · have h : W.D (t.succAbove i) * W.X t = W.X t * W.D (t.succAbove i) :=
      sub_eq_zero.1 ((W.commutator _ t).trans (if_neg (Fin.succAbove_ne t i)))
    exact ⟨W.D (t.succAbove i) m, (LinearMap.congr_fun h m).symm⟩

theorem X_D_pow_of_X_eq_zero {m : M} (hm : W.X t m = 0) :
    ∀ i, W.X t ((W.D t ^ (i + 1)) m) = -(((i + 1 : ℕ) : k) • (W.D t ^ i) m) := by
  have hDX : ∀ u, W.D t (W.X t u) = W.X t (W.D t u) + u := fun u => by
    have h := LinearMap.congr_fun ((W.commutator t t).trans (if_pos rfl)) u
    rw [LinearMap.sub_apply, sub_eq_iff_eq_add, Module.End.one_apply] at h
    exact h.trans (add_comm _ _)
  intro i
  induction i with
  | zero =>
    have h := hDX m
    rw [hm, map_zero, eq_comm, add_eq_zero_iff_eq_neg] at h
    simpa using h
  | succ i ih =>
    have h := hDX ((W.D t ^ (i + 1)) m)
    have e : ∀ l, W.D t ((W.D t ^ l) m) = (W.D t ^ (l + 1)) m := fun l => by
      rw [pow_succ', Module.End.mul_apply]
    rw [e, ih, map_neg, map_smul, e] at h
    rw [eq_sub_of_add_eq h.symm, Nat.cast_succ (i + 1), add_smul, one_smul]
    abel

/-- Sums `∑ ∂_t ^ i m_i` with the `m_i` killed by `x_t` are independent. -/
theorem eq_zero_of_sum_D_pow [CharZero k] : ∀ (q : ℕ) (m : ℕ → M), (∀ i, W.X t (m i) = 0) →
    ∑ i ∈ Finset.range (q + 1), (W.D t ^ i) (m i) = 0 → ∀ i ≤ q, m i = 0 := by
  intro q
  induction q with
  | zero => intro m _ h i hi; obtain rfl := Nat.le_zero.1 hi; simpa using h
  | succ q ih =>
    intro m hm h
    have hX := congrArg (W.X t) h
    rw [Finset.sum_range_succ', map_add, map_sum, pow_zero, Module.End.one_apply, hm, add_zero,
      map_zero] at hX
    have h' := ih (fun i => -(((i + 1 : ℕ) : k) • m (i + 1))) (fun i => by simp [hm])
      (hX ▸ Finset.sum_congr rfl fun i _ => by
        rw [W.X_D_pow_of_X_eq_zero t (hm (i + 1)), map_neg, map_smul])
    have hzero : ∀ i ≤ q, m (i + 1) = 0 := fun i hi =>
      (smul_eq_zero.1 (neg_eq_zero.1 (h' i hi))).resolve_left (Nat.cast_ne_zero.2 i.succ_ne_zero)
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun i hi =>
      by rw [hzero i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), map_zero], zero_add] at h
    rintro (_ | i) hi
    · simpa using h
    · exact hzero i (by omega)

/-- In characteristic zero an element killed by a power of `x_t` is divisible by `x_t`. -/
theorem mem_range_of_X_pow_eq_zero [CharZero k] : ∀ (p : ℕ) {m : M},
    (W.X t ^ p) m = 0 → m ∈ LinearMap.range (W.X t) := by
  intro p
  induction p with
  | zero => intro m h; exact ⟨0, by simpa using h.symm⟩
  | succ p ih =>
    intro m h
    have hc := LinearMap.congr_fun (W.D_commutator_xPoly t (MvPolynomial.X t ^ (p + 1))) m
    rw [pderiv_pow, pderiv_X_self, mul_one, Nat.add_sub_cancel, map_mul, map_natCast, map_pow,
      map_pow, xPoly_X, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, h,
      map_zero, zero_sub, Module.End.mul_apply, Module.End.natCast_apply, pow_succ,
      Module.End.mul_apply] at hc
    have hmem := ih (m := W.X t (W.D t m) + ((p + 1 : ℕ) : k) • m) (by
      rw [map_add, map_smul, Nat.cast_smul_eq_nsmul, ← hc, add_neg_cancel])
    have hm : ((p + 1 : ℕ) : k) • m ∈ LinearMap.range (W.X t) := by
      simpa using sub_mem hmem (LinearMap.mem_range_self (W.X t) (W.D t m))
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 p.succ_ne_zero)).1 hm

/-- Sums `∑ x_t ^ i m_i` with the `m_i` in a complement of the multiples of `x_t` are
independent, even modulo the torsion of `x_t`. -/
theorem eq_zero_of_sum_X_pow [CharZero k] {C : Submodule k M}
    (hC : Disjoint C (LinearMap.range (W.X t))) : ∀ (q p : ℕ) (m : ℕ → M), (∀ i, m i ∈ C) →
    (W.X t ^ p) (∑ i ∈ Finset.range (q + 1), (W.X t ^ i) (m i)) = 0 → ∀ i ≤ q, m i = 0 := by
  intro q
  induction q with
  | zero =>
    intro p m hm h i hi
    obtain rfl := Nat.le_zero.1 hi
    exact Submodule.disjoint_def.1 hC _ (hm 0)
      (W.mem_range_of_X_pow_eq_zero t p (by simpa using h))
  | succ q ih =>
    intro p m hm h
    have hsum : ∑ i ∈ Finset.range (q + 1 + 1), (W.X t ^ i) (m i) =
        W.X t (∑ i ∈ Finset.range (q + 1), (W.X t ^ i) (m (i + 1))) + m 0 := by
      rw [Finset.sum_range_succ', pow_zero, Module.End.one_apply, map_sum]
      simp only [pow_succ', Module.End.mul_apply]
    rw [hsum] at h
    have h0 : m 0 = 0 := Submodule.disjoint_def.1 hC _ (hm 0) <| by
      have h' := sub_mem (W.mem_range_of_X_pow_eq_zero t p h)
        (LinearMap.mem_range_self (W.X t) (∑ i ∈ Finset.range (q + 1), (W.X t ^ i) (m (i + 1))))
      rwa [add_sub_cancel_left] at h'
    rw [h0, add_zero, ← Module.End.mul_apply, ← pow_succ] at h
    rintro (_ | i) hi
    · exact h0
    · exact ih (p + 1) (fun i => m (i + 1)) (fun i => hm _) h i (by omega)

/-- A family of subspaces injected `j + 1` times into step `2 j` grows one power slower. -/
theorem finrank_le_of_sum_injective {F : ℕ → Submodule k M} {c e : ℕ}
    (hfin : ∀ j, Module.Finite k (F j)) (hc : ∀ j, Module.finrank k (F j) ≤ c * (j + 1) ^ (e + 1))
    (T : Module.End k M) (j : ℕ) (hT : ∀ a, ∀ m ∈ F a, T m ∈ F (a + 1))
    (hmono : Monotone F) (S : Submodule k M) (hS : S ≤ F j)
    (hinj : ∀ m : ℕ → M, (∀ i, m i ∈ S) →
      ∑ i ∈ Finset.range (j + 1), (T ^ i) (m i) = 0 → ∀ i ≤ j, m i = 0) :
    Module.finrank k S ≤ c * 2 ^ (e + 1) * (j + 1) ^ e := by
  classical
  have hmem : ∀ (i a : ℕ), ∀ m ∈ F a, (T ^ i) m ∈ F (a + i) := by
    intro i
    induction i with
    | zero => intro a m hm; simpa using hm
    | succ i ih => intro a m hm; rw [pow_succ', Module.End.mul_apply]; exact hT _ _ (ih a m hm)
  have := hfin j
  have := hfin (2 * j)
  have : Module.Finite k S := Module.Finite.of_injective _ (Submodule.inclusion_injective hS)
  let Φ : (Fin (j + 1) → S) →ₗ[k] F (2 * j) := LinearMap.codRestrict _
    (∑ i : Fin (j + 1), ((T ^ (i : ℕ)).comp S.subtype).comp (LinearMap.proj i)) fun m => by
      rw [LinearMap.sum_apply]
      exact Submodule.sum_mem _ fun i _ => hmono (by omega) (hmem i j _ (hS (m i).2))
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    let m' : ℕ → M := fun i => if h : i < j + 1 then m ⟨i, h⟩ else 0
    have h := hinj m' (fun i => by unfold m'; split_ifs; exacts [(m _).2, S.zero_mem]) <| by
      rw [← Fin.sum_univ_eq_sum_range fun i => (T ^ i) (m' i)]
      simpa [Φ, m', Fin.is_le] using congrArg Subtype.val hm
    funext i
    exact Subtype.ext (by simpa [m', Fin.is_le] using h i (Nat.le_of_lt_succ i.2))
  have h := (LinearMap.finrank_le_finrank_of_injective hΦ).trans (hc _)
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  refine Nat.le_of_mul_le_mul_left (h.trans ?_) j.succ_pos
  calc c * (2 * j + 1) ^ (e + 1) ≤ c * (2 * (j + 1)) ^ (e + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (j + 1) * (c * 2 ^ (e + 1) * (j + 1) ^ e) := by rw [mul_pow, pow_succ (j + 1)]; ring

/-- In a filtration of polynomial growth, subspaces killed by `x_t` grow one power slower. -/
theorem IsFiltration.finrank_comap_le [CharZero k] {M' : Type*} [AddCommGroup M'] [Module k M']
    {W : WeylAction k (n + 1) M}
    {F : ℕ → Submodule k M} {c e : ℕ} (hF : W.IsFiltration F)
    (hc : ∀ j, Module.finrank k (F j) ≤ c * (j + 1) ^ (e + 1)) (t : Fin (n + 1)) {ι : M' →ₗ[k] M}
    (hι : Function.Injective ι) (h : ∀ m, W.X t (ι m) = 0) (j : ℕ) :
    Module.finrank k ((F j).comap ι) ≤ c * 2 ^ (e + 1) * (j + 1) ^ e := by
  rw [(Submodule.equivMapOfInjective ι hι _).finrank_eq, Submodule.map_comap_eq]
  exact finrank_le_of_sum_injective hF.finite hc (W.D t) j (hF.D_mem t) hF.mono _ inf_le_right
    fun m hm h' => W.eq_zero_of_sum_D_pow t j m
      (fun i => by obtain ⟨a, ha⟩ := (hm i).1; rw [← ha, h]) h'

/-- In a filtration of polynomial growth, quotients killing the multiples of `x_t` grow one power
slower. -/
theorem IsFiltration.finrank_map_le [CharZero k] {M' : Type*} [AddCommGroup M'] [Module k M']
    {W : WeylAction k (n + 1) M}
    {F : ℕ → Submodule k M} {c e : ℕ} (hF : W.IsFiltration F)
    (hc : ∀ j, Module.finrank k (F j) ≤ c * (j + 1) ^ (e + 1)) (t : Fin (n + 1)) {π : M →ₗ[k] M'}
    (h : ∀ m, π (W.X t m) = 0) (j : ℕ) :
    Module.finrank k ((F j).map π) ≤ c * 2 ^ (e + 1) * (j + 1) ^ e := by
  set N := LinearMap.range (W.X t)
  have := hF.finite j
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (N.comap (F j).subtype)
  set C' := C.map (F j).subtype
  have hle : C' ≤ F j := Submodule.map_subtype_le _ _
  have hdisj : Disjoint C' N := Submodule.disjoint_def.2 fun x hx hxN => by
    obtain ⟨y, hy, rfl⟩ := hx
    exact congrArg Subtype.val (Submodule.disjoint_def.1 hC.disjoint y hxN hy)
  have hmap : (F j).map π = C'.map π := by
    refine le_antisymm ?_ (Submodule.map_mono hle)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
      (hC.sup_eq_top ▸ Submodule.mem_top (R := k) (x := (⟨x, hx⟩ : F j)))
    refine ⟨b, ⟨b, hb, rfl⟩, ?_⟩
    obtain ⟨a', ha' : W.X t a' = (a : M)⟩ := ha
    rw [show x = (a : M) + b from (congrArg Subtype.val hab).symm, map_add, ← ha', h, zero_add]
  have := Module.Finite.of_injective _ (Submodule.inclusion_injective hle)
  rw [hmap]
  exact (Submodule.finrank_map_le _ _).trans <| finrank_le_of_sum_injective hF.finite hc (W.X t) j
    (hF.X_mem t) hF.mono C' hle fun m hm h => W.eq_zero_of_sum_X_pow t hdisj j 0 m hm (by simpa using h)

/-- A filtration is one for the Fourier transform as well. -/
theorem IsFiltration.fourier {W : WeylAction k (n + 1) M} {F : ℕ → Submodule k M}
    (hF : W.IsFiltration F) (t : Fin (n + 1)) : (W.fourier t).IsFiltration F := by
  refine ⟨hF.mono, hF.finite, fun i j m hm => ?_, fun i j m hm => ?_, hF.exhaustive⟩
  · simp only [WeylAction.fourier, Function.update_apply]
    split_ifs
    exacts [hF.D_mem t j m hm, hF.X_mem i j m hm]
  · simp only [WeylAction.fourier, Function.update_apply]
    split_ifs
    exacts [neg_mem (hF.X_mem t j m hm), hF.D_mem i j m hm]

/-- The Fourier transform preserves holonomicity. -/
theorem IsHolonomic.fourier {W : WeylAction k (n + 1) M} (h : W.IsHolonomic) (t : Fin (n + 1)) :
    (W.fourier t).IsHolonomic := by
  obtain ⟨F, c, hF, hc⟩ := h
  exact ⟨F, c, hF.fourier t, hc⟩

/-- The kernel of `x_t` is holonomic in the other coordinates. -/
theorem IsHolonomic.ker_X [CharZero k] {W : WeylAction k (n + 1) M} (h : W.IsHolonomic)
    (t : Fin (n + 1)) :
    ((W.forget t).restrict _ (W.isInvariant_forget_ker t)).IsHolonomic := by
  obtain ⟨F, c, hF, hc⟩ := h
  have hF' : (W.forget t).IsFiltration F :=
    ⟨hF.mono, hF.finite, fun i => hF.X_mem _, fun i => hF.D_mem _, hF.exhaustive⟩
  exact ⟨_, c * 2 ^ (n + 1), hF'.restrict _, fun j =>
    hF.finrank_comap_le hc t (Submodule.injective_subtype _) (fun m => m.2) j⟩

/-- The cokernel of `x_t` is holonomic in the other coordinates. -/
theorem IsHolonomic.coker_X [CharZero k] {W : WeylAction k (n + 1) M} (h : W.IsHolonomic)
    (t : Fin (n + 1)) :
    ((W.forget t).quotient _ (W.isInvariant_forget_range t)).IsHolonomic := by
  obtain ⟨F, c, hF, hc⟩ := h
  have hF' : (W.forget t).IsFiltration F :=
    ⟨hF.mono, hF.finite, fun i => hF.X_mem _, fun i => hF.D_mem _, hF.exhaustive⟩
  exact ⟨_, c * 2 ^ (n + 1), hF'.quotient _, fun j => hF.finrank_map_le hc t
    (fun m => (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ m)) j⟩

theorem isInvariant_forget_ker_D : (W.forget t).IsInvariant (LinearMap.ker (W.D t)) := by
  simpa only [forget_fourier, fourier_X_self] using (W.fourier t).isInvariant_forget_ker t

theorem isInvariant_forget_range_D : (W.forget t).IsInvariant (LinearMap.range (W.D t)) := by
  simpa only [forget_fourier, fourier_X_self] using (W.fourier t).isInvariant_forget_range t

/-- The kernel of `∂_t` is holonomic in the other coordinates. -/
theorem IsHolonomic.ker_D [CharZero k] {W : WeylAction k (n + 1) M} (h : W.IsHolonomic)
    (t : Fin (n + 1)) :
    ((W.forget t).restrict _ (W.isInvariant_forget_ker_D t)).IsHolonomic := by
  have e : LinearMap.ker ((W.fourier t).X t) = LinearMap.ker (W.D t) := by rw [fourier_X_self]
  refine ((h.fourier t).ker_X t).of_surjective (LinearEquiv.ofEq _ _ e).toLinearMap
    (LinearEquiv.ofEq _ _ e).surjective (fun i m => Subtype.ext ?_) fun i m => Subtype.ext ?_ <;>
    simp [forget_fourier]

/-- The cokernel of `∂_t` is holonomic in the other coordinates. -/
theorem IsHolonomic.coker_D [CharZero k] {W : WeylAction k (n + 1) M} (h : W.IsHolonomic)
    (t : Fin (n + 1)) :
    ((W.forget t).quotient _ (W.isInvariant_forget_range_D t)).IsHolonomic := by
  have e : LinearMap.range ((W.fourier t).X t) = LinearMap.range (W.D t) := by
    rw [fourier_X_self]
  refine ((h.fourier t).coker_X t).of_surjective (Submodule.quotEquivOfEq _ _ e).toLinearMap
    (Submodule.quotEquivOfEq _ _ e).surjective (fun i m => ?_) fun i m => ?_ <;>
    (induction m using Submodule.Quotient.induction_on; simp [forget_fourier])

end Coordinate

end WeylAction
