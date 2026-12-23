import Canon.AlgebraicTopology.Spectrum.Symmetric.Multimorphism
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.RingPlaces

/-!
# The multiplication of a symmetric ring spectrum as a multimorphism

The products `x₁ ⋯ xᵣ` of a symmetric ring spectrum form a multimorphism, since the unit map is
central.

## Main definitions

* `ComplementaryLemmas.iterMulMultimorphism`: this multimorphism.
-/

open OnePoint SymmetricRingSpectrum

universe u

noncomputable section

namespace ComplementaryLemmas.RingPlaces

variable {R : SymmetricRingSpectrum.{u}} {a b c k : ℕ}

/-- The unit is central. -/
theorem central_one : Central (R.ι₀ ((0 : Fin 0 → ℝ) : sphere 0)) := fun a k h h' x => by
  obtain rfl : a = k := h
  refine same_of_eq (fun i => Fin.ext ?_) ((R.μ_unit_right a x).trans (R.μ_unit_left a x).symm)
  rcases i with i | i
  · exact (Nat.zero_add _).symm
  · exact i.elim0

/-- The values of the unit map in level `1` are central. -/
theorem central_ι₁ (t : sphere 1) : Central (R.ι₁ t) := fun a k h h' x => by
  subst h
  refine Eq.trans ?_ (R.μ_central a x t)
  rw [move_perm]
  refine congrArg (fun γ => R.act (a + 1) γ _) (Equiv.ext fun i => ?_)
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
    simp [sumLabel, Equiv.Perm.blockShuffle, finAddFlip]

/-- The values of the unit map are central. -/
theorem central_higherUnit : ∀ (m : ℕ) (v : Fin m → ℝ), Central (R.higherUnit m (v : sphere m))
  | 0, v => by
    rw [Subsingleton.elim v 0]
    exact central_one
  | m + 1, v => (central_higherUnit m (Fin.init v)).mul (central_ι₁ _) rfl

/-- The unit map is multiplicative. -/
theorem mul_higherUnit (v : Fin a → ℝ) : ∀ {b : ℕ} (w : Fin b → ℝ),
    R.μ a b (a + b) rfl (R.higherUnit a (v : sphere a)) (R.higherUnit b (w : sphere b)) =
      R.higherUnit (a + b) ((Fin.append v w : Fin (a + b) → ℝ) : sphere (a + b))
  | 0, w => by
    rw [Subsingleton.elim w 0]
    refine (R.μ_unit_right a _).trans ?_
    congr 2
    exact (Fin.append_right_nil v 0 rfl).symm
  | b + 1, w => by
    refine (mul_assoc rfl rfl rfl (Nat.add_assoc a b 1).symm _ _ _).symm.trans ?_
    rw [mul_higherUnit v (Fin.init w)]
    have h₁ : (Fin.append v (Fin.init w) : Fin (a + b) → ℝ) =
        Fin.init (n := a + b) (α := fun _ => ℝ) (Fin.append v w : Fin (a + (b + 1)) → ℝ) :=
      funext fun i => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · rw [Fin.append_left]
          exact (Fin.append_left v w i).symm
        · rw [Fin.append_right]
          exact (Fin.append_right v w i.castSucc).symm
    have h₂ : w (Fin.last b) = (Fin.append v w : Fin (a + (b + 1)) → ℝ) (Fin.last (a + b)) :=
      (Fin.append_right v w (Fin.last b)).symm
    rw [h₁, h₂]
    rfl

/-- The unit map is multiplicative, with the coordinates read off the places of the product. -/
theorem mul_higherUnit' (h : a + b = k) (v : Fin k → ℝ) :
    R.μ a b k h
      (R.higherUnit a ((fun i => v (sumLabel h (Equiv.refl _) (Equiv.refl _) (.inl i)) :
        Fin a → ℝ) : sphere a))
      (R.higherUnit b ((fun i => v (sumLabel h (Equiv.refl _) (Equiv.refl _) (.inr i)) :
        Fin b → ℝ) : sphere b)) = R.higherUnit k (v : sphere k) := by
  subst h
  refine (mul_higherUnit _ _).trans ?_
  congr 2
  exact Fin.append_castAdd_natAdd

/-- The iterated structure maps multiply with the values of the unit map. -/
theorem iterStructureMap_eq (x : R.R a) : ∀ (m : ℕ) (v : Fin m → ℝ),
    SymmetricSpectrum.iterStructureMap (forgetToSpectrum.obj R).base
        (SymmetricRingSpectrum.forgetToSpectrum.obj R).σ a m x (v : sphere m) =
      R.μ a m (a + m) rfl x (R.higherUnit m (v : sphere m))
  | 0, v => by
    rw [Subsingleton.elim v 0]
    exact (R.μ_unit_right a x).symm
  | m + 1, v => (congrArg (fun y => R.μ (a + m) 1 (a + m + 1) rfl y (R.ι₁ _))
      (iterStructureMap_eq x m (Fin.init v))).trans
        (mul_assoc rfl rfl rfl (Nat.add_assoc a m 1).symm _ _ _)

/-- A disjoint union over `r + 1` indices. -/
def sigmaFinSucc {r : ℕ} (A : Fin (r + 1) → Type*) :
    A 0 ⊕ (Σ i : Fin r, A i.succ) ≃ Σ i, A i where
  toFun := Sum.elim (fun a => ⟨0, a⟩) fun p => ⟨p.1.succ, p.2⟩
  invFun p := Fin.cases (motive := fun i => A i → A 0 ⊕ Σ i : Fin r, A i.succ) Sum.inl
    (fun i a => Sum.inr ⟨i, a⟩) p.1 p.2
  left_inv := by rintro (a | ⟨i, a⟩) <;> rfl
  right_inv := by
    rintro ⟨i, a⟩
    induction i using Fin.cases <;> rfl

/-- The first block starts at the first place. -/
theorem blocks_zero {r : ℕ} {d : Fin (r + 1) → ℕ} (h : ∑ i, d i = k) (i : Fin (d 0)) :
    (blocks d h ⟨0, i⟩ : ℕ) = i := by
  simp [blocks]

/-- The other blocks come behind the first one. -/
theorem blocks_succ {r : ℕ} {d : Fin (r + 1) → ℕ} (h : ∑ i, d i = k)
    (h' : ∑ i : Fin r, d i.succ = b) (i : Fin r) (j : Fin (d i.succ)) :
    (blocks d h ⟨i.succ, j⟩ : ℕ) = d 0 + blocks (fun i => d i.succ) h' ⟨i, j⟩ := by
  simp only [blocks, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  rw [← Nat.add_assoc]
  congr 1
  exact Fin.sum_univ_succ _

/-- The two ways to add up the levels agree. -/
theorem degSum_eq : ∀ {r : ℕ} (d : Fin r → ℕ), degSum d = ∑ i, d i
  | 0, _ => rfl
  | _ + 1, d => (congrArg (d 0 + ·) (degSum_eq fun i => d i.succ)).trans (Fin.sum_univ_succ d).symm

/-- The product `x₁ ⋯ xᵣ`. -/
def prodAll {r : ℕ} (d : Fin r → ℕ) (n : ℕ) (h : ∑ i, d i = n) (x : ∀ i, R.R (d i)) : R.R n :=
  R.iterMul d n ((degSum_eq d).trans h) x

/-- The product of `r + 1` elements is that of the first one with the product of the others. -/
theorem prodAll_succ {r : ℕ} (d : Fin (r + 1) → ℕ) (h : ∑ i, d i = k)
    (hb : ∑ i : Fin r, d i.succ = b) (hk : d 0 + b = k) (x : ∀ i, R.R (d i)) :
    prodAll d k h x = R.μ (d 0) b k hk (x 0) (prodAll _ b hb fun i => x i.succ) := by
  obtain rfl := (degSum_eq _).trans hb
  rfl

/-- Products of equal labelled elements are equal. -/
theorem same_prodAll : ∀ {r : ℕ} {A : Fin r → Type*} {d d' : Fin r → ℕ} {n n' : ℕ}
    (h : ∑ i, d i = n) (h' : ∑ i, d' i = n') {e : ∀ i, A i ≃ Fin (d i)} {e' : ∀ i, A i ≃ Fin (d' i)}
    {x : ∀ i, R.R (d i)} {x' : ∀ i, R.R (d' i)}, (∀ i, Same R (e i) (x i) (e' i) (x' i)) →
    Same R ((Equiv.sigmaCongrRight e).trans (blocks d h)) (prodAll d n h x)
      ((Equiv.sigmaCongrRight e').trans (blocks d' h')) (prodAll d' n' h' x')
  | 0, _, _, _, _, _, h, h', _, _, _, _, _ => by
    obtain rfl := h
    obtain rfl := h'
    exact same_of_eq (fun i => i.1.elim0) rfl
  | r + 1, A, d, d', n, n', h, h', e, e', x, x', hx => by
    have hn := (Fin.sum_univ_succ d).symm.trans h
    have hn' := (Fin.sum_univ_succ d').symm.trans h'
    rw [prodAll_succ d h rfl hn, prodAll_succ d' h' rfl hn']
    refine Same.of_relabel (sigmaFinSucc A) ((hx 0).mul (same_prodAll rfl rfl fun i => hx i.succ)
      hn hn') (fun i => ?_) fun i => ?_
    · rcases i with i | ⟨i, j⟩
      · exact Fin.ext (blocks_zero h (e 0 i)).symm
      · exact Fin.ext (blocks_succ h rfl i (e i.succ j)).symm
    · rcases i with i | ⟨i, j⟩
      · exact Fin.ext (blocks_zero h' (e' 0 i)).symm
      · exact Fin.ext (blocks_succ h' rfl i (e' i.succ j)).symm

/-- The product of the unit values of the blocks of `v` is the unit value of `v`. -/
theorem prodAll_higherUnit : ∀ {r : ℕ} (m : Fin r → ℕ) (k : ℕ) (h : ∑ i, m i = k) (v : Fin k → ℝ),
    prodAll (R := R) m k h (fun i => R.higherUnit (m i)
      ((fun a => v (blocks m h ⟨i, a⟩) : Fin (m i) → ℝ) : sphere (m i))) =
        R.higherUnit k (v : sphere k)
  | 0, _, k, h, v => by
    obtain rfl : 0 = k := h
    rw [Subsingleton.elim v 0]
    rfl
  | r + 1, m, k, h, v => by
    have hk := (Fin.sum_univ_succ m).symm.trans h
    rw [prodAll_succ m h rfl hk, ← mul_higherUnit' hk v]
    congr 1
    · congr 2
      exact funext fun i => congrArg v (Fin.ext (blocks_zero h i))
    · rw [← prodAll_higherUnit _ _ rfl]
      refine congrArg _ (funext fun i => ?_)
      congr 2
      exact funext fun j => congrArg v (Fin.ext (blocks_succ h rfl i j))

/-- The product of the elements `xᵢyᵢ`, for central `yᵢ`, is the product of `x₁ ⋯ xᵣ` with
`y₁ ⋯ yᵣ`. -/
theorem same_prodAll_mul : ∀ {r : ℕ} {d m : Fin r → ℕ} {n k l : ℕ} (h : ∑ i, d i = n)
    (h' : ∑ i, m i = k) (hl : n + k = l) (hl' : ∑ i, (d i + m i) = l) (x : ∀ i, R.R (d i))
    {y : ∀ i, R.R (m i)}, (∀ i, Central (y i)) →
    Same R ((Equiv.sigmaCongrRight fun _ => finSumFinEquiv).trans (blocks (fun i => d i + m i) hl'))
      (prodAll (fun i => d i + m i) l hl' fun i => R.μ (d i) (m i) _ rfl (x i) (y i))
      ((Equiv.sigmaSumDistrib _ _).trans (sumLabel hl (blocks d h) (blocks m h')))
      (R.μ n k l hl (prodAll d n h x) (prodAll m k h' y))
  | 0, _, _, _, _, _, h, h', hl, hl', _, _, _ => by
    obtain rfl := h
    obtain rfl := h'
    obtain rfl := hl
    exact same_of_eq (fun i => i.1.elim0) (R.μ_unit_right 0 _).symm
  | r + 1, d, m, n, k, l, h, h', hl, hl', x, y, hy => by
    have hn := (Fin.sum_univ_succ d).symm.trans h
    have hk := (Fin.sum_univ_succ m).symm.trans h'
    have hs := (Fin.sum_univ_succ fun i => d i + m i).symm.trans hl'
    have ht : ∑ i : Fin r, d i.succ + ∑ i : Fin r, m i.succ = ∑ i : Fin r, (d i.succ + m i.succ) :=
      Finset.sum_add_distrib.symm
    rw [prodAll_succ _ hl' rfl hs, prodAll_succ d h rfl hn, prodAll_succ m h' rfl hk]
    have s₁ := (same_refl finSumFinEquiv (R.μ (d 0) (m 0) _ rfl (x 0) (y 0))).mul
      (same_prodAll_mul rfl rfl ht rfl (fun i => x i.succ) fun i => hy i.succ) hs hs
    have s₂ := ((hy 0).mul_mul_mul_comm rfl ht hs hn hk hl (Equiv.refl _)
      (Equiv.refl _) (blocks (fun i => d i.succ) rfl) (blocks (fun i => m i.succ) rfl) (x 0)
      (prodAll _ _ rfl fun i => x i.succ) (prodAll _ _ rfl fun i => y i.succ)).relabel
        ((Equiv.refl (Fin (d 0) ⊕ Fin (m 0))).sumCongr (Equiv.sigmaSumDistrib _ _))
    refine Same.of_relabel (sigmaFinSucc _) (s₁.trans' s₂ ?_) ?_ ?_
    · rintro ((i | i) | ⟨i, (j | j)⟩) <;> rfl
    · rintro (i | ⟨i, j⟩)
      · exact Fin.ext (blocks_zero hl' _).symm
      · exact Fin.ext (blocks_succ hl' rfl i _).symm
    · rintro ((i | i) | ⟨i, (j | j)⟩)
      · exact Fin.ext (blocks_zero h i).symm
      · exact Fin.ext (congrArg (n + ·) (blocks_zero h' i)).symm
      · exact Fin.ext (blocks_succ h rfl i j).symm
      · exact Fin.ext (congrArg (n + ·) (blocks_succ h' rfl i j)).symm

/-- The product is the base point when a factor is. -/
theorem prodAll_base : ∀ {r : ℕ} (d : Fin r → ℕ) (n : ℕ) (h : ∑ i, d i = n) (x : ∀ i, R.R (d i))
    (i : Fin r), x i = R.base (d i) → prodAll d n h x = R.base n
  | r + 1, d, n, h, x, i, hi => by
    rw [prodAll_succ d h rfl ((Fin.sum_univ_succ d).symm.trans h)]
    induction i using Fin.cases with
    | zero => rw [hi, R.μ_base_left]
    | succ i => rw [prodAll_base _ _ rfl _ i hi, R.μ_base_right]

/-- The product is continuous on compact Hausdorff spaces. -/
theorem kContinuous_prodAll : ∀ {r : ℕ} (d : Fin r → ℕ) (n : ℕ) (h : ∑ i, d i = n),
    Topology.KContinuous.{u} (prodAll (R := R) d n h)
  | 0, _, _, h => by
    obtain rfl := h
    exact fun _ _ => continuous_const
  | r + 1, d, n, h => fun K f => by
    have hn := (Fin.sum_univ_succ d).symm.trans h
    have hc : ∀ i, Continuous fun q => f q i := fun i => (continuous_apply i).comp f.continuous
    refine Continuous.congr (R.kcont_μ (d 0) _ n hn (i := K) ⟨fun q => (f q 0,
      prodAll _ _ rfl fun i => f q i.succ), (hc 0).prodMk (kContinuous_prodAll _ _ rfl (i := K)
        ⟨fun q i => f q i.succ, continuous_pi fun i => hc i.succ⟩)⟩) fun q => ?_
    exact (prodAll_succ d h rfl hn (f q)).symm

end ComplementaryLemmas.RingPlaces

namespace ComplementaryLemmas

open RingPlaces

/-- **The multiplication of a symmetric ring spectrum** `(x₁, …, xᵣ) ↦ x₁ ⋯ xᵣ` as a multimorphism
of the underlying symmetric spectra. -/
def iterMulMultimorphism (R : SymmetricRingSpectrum.{u}) (r : ℕ) :
    Multimorphism (fun _ : Fin r => forgetToSpectrum.obj R) (forgetToSpectrum.obj R) where
  map d n h x := prodAll (R := R) d n h x
  kcont_map d n h := kContinuous_prodAll d n h
  map_base d n h x i hi := prodAll_base d n h x i hi
  map_act d n h x γ := by
    exact Eq.symm (same_prodAll (R := R) h h (e := fun i => Equiv.refl _) (e' := γ) (x := x)
      (x' := fun i => R.act (d i) (γ i) (x i)) fun i => rfl)
  map_σ d m n k h h' x v := by
    have key := (same_prodAll_mul (R := R) h h' rfl (Finset.sum_add_distrib.trans
      (congrArg₂ _ h h')) x fun i => central_higherUnit (m i) fun a => v (blocks m h' ⟨i, a⟩)).symm
    rw [prodAll_higherUnit, ← iterStructureMap_eq] at key
    refine Eq.trans ?_ (Eq.symm key)
    exact congrArg (prodAll (R := R) _ _ _) (funext fun i => iterStructureMap_eq (x i) (m i) _)

end ComplementaryLemmas
