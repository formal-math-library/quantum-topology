import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.Shift

/-!
# Products in the smash product of two ring spectra

Let `E` and `Y` be orthogonal ring spectra. The expressions `C · i(x, y)`, of which `E ∧ Y`
consists, have the products `C · i(x, y) · C' · i(x', y') = (C ⊕ C') · i(xx', yy')`, up to the order
of the coordinates. The class of a product depends on the classes of the factors only.

## Main definitions

* `mulLeft E x`, `mulRight E x`: the multiplications of `E` by an element.
* `mulWord`: the product of two expressions.
* `mulLevel`: the product on `E ∧ Y`.

## Main statements

* `mulWord_congr`: the product of expressions is well defined on classes.
* `kContinuous_mulLevel`: the product on `E ∧ Y` is continuous.
-/

open KTop Matrix OrthogonalSpectrum FurtherNotions Topology

namespace ComplementaryLemmas.OrthogonalSmash

section Multiplication

variable (E : OrthogonalRing)

/-- The left multiplication by `x ∈ E_a`. -/
def mulLeft {a : ℕ} (x : E.X a) : ShiftMap E.toMatrixGroupSpectrum E.toMatrixGroupSpectrum a where
  f n y := E.μ a n (a + n) rfl x y
  kContinuous_f n K φ := E.continuous_mul rfl continuous_const φ.continuous
  f_base n := (E.μ_base _ _ _ _ x (E.base n)).2
  f_act n A y := by
    have := E.μ_equivariant a n (a + n) rfl 1 A (blockSum rfl 1 A) rfl x y
    rwa [E.act_one] at this
  f_σ n m k h y v := by
    subst h
    rw [E.σ_eq_μ, E.σ_eq_μ (a + n), E.μ_assoc]

/-- The right multiplication by `x ∈ E_a`, with the coordinates of `x` in front. -/
def mulRight {a : ℕ} (x : E.X a) : ShiftMap E.toMatrixGroupSpectrum E.toMatrixGroupSpectrum a where
  f n y := E.act (a + n) (exchange 0 n a (by omega)) (E.μ n a (a + n) (by omega) y x)
  kContinuous_f n K φ := by
    have := E.continuous_mul (Nat.add_comm n a) φ.continuous (continuous_const (y := x))
    exact (E.continuous_act (a + n)).comp (continuous_const.prodMk this)
  f_base n := by rw [(E.μ_base n a (a + n) _ (E.base n) x).1, E.act_base]
  f_act n A y := by
    have := E.μ_equivariant n a (a + n) (by omega) A 1 (blockSum (by omega) A 1) rfl y x
    rw [E.act_one] at this
    rw [this, ← E.act_mul, ← E.act_mul, exchange_zero_mul_blockSum]
  f_σ n m k h y v := by
    have h₂ : k + a = a + k := Nat.add_comm k a
    have h₃ : n + a = a + n := Nat.add_comm n a
    have h₄ : a + n + m = a + k := by omega
    rw [σ_act, mul_unit_mul h h₂ h₃ h₄, permutationMatrix_swapBehind, ← E.act_mul]
    refine congrArg (fun C => E.act (a + k) C _) (orthogonal_ext fun w => ?_)
    obtain ⟨u, w, rfl⟩ := exists_join h₂ w
    obtain ⟨u, v, rfl⟩ := exists_join h u
    rw [mul_mulVec, exchange_join h h₂ h₃ h₄, extend, blockSum_join, exchange_zero_join h₃ rfl,
      exchange_zero_join h₂ rfl, OneMemClass.coe_one, one_mulVec, join_join rfl h₄ h rfl]

end Multiplication

variable {E Y : OrthogonalRing} {Z : OrthogonalSpectrum.{0}} {k k' l : ℕ}

/-- The product `(C ⊕ C') · i(xx', yy')` of the expressions `C · i(x, y)` and `C' · i(x', y')`, up
to the order of the coordinates. -/
def mulWord (h : k + k' = l) (w : Word E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum k)
    (w' : Word E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum k') :
    Word E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum l :=
  ⟨⟨(w.1.1.1 + w'.1.1.1, w.1.1.2 + w'.1.1.2), by have := w.1.2; have := w'.1.2; omega⟩,
    blockSum h w.2.1 w'.2.1 * exchange w.1.1.1 w'.1.1.1 w.1.1.2
      (by have := w.1.2; have := w'.1.2; omega),
    toK (E.μ _ _ _ rfl (fromK w.2.2).1 (fromK w'.2.2).1,
      Y.μ _ _ _ rfl (fromK w.2.2).2 (fromK w'.2.2).2)⟩

section WellDefined

variable (b : Bimorphism E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum Z)

theorem eval_mulWord (h : k + k' = l) (w : Word E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum k)
    (w' : Word E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum k') {q q' : ℕ}
    (hq : w.1.1.1 + w'.1.1.1 = q) (hq' : w.1.1.2 + w'.1.1.2 = q') (hl : q + q' = l) :
    eval b (mulWord h w w') = Z.act l (blockSum h w.2.1 w'.2.1 *
      exchange w.1.1.1 w'.1.1.1 w.1.1.2 (by omega))
        (b.map q q' l hl (E.μ _ _ q hq (fromK w.2.2).1 (fromK w'.2.2).1)
          (Y.μ _ _ q' hq' (fromK w.2.2).2 (fromK w'.2.2).2)) := by
  subst hq hq'
  rfl

/-- The value of a product as the value of its second factor under a bimorphism. -/
theorem eval_mulWord_left (w : Word E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum k)
    (w' : Word E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum k') :
    eval b (mulWord rfl w w') = Z.act (k + k') (blockSum rfl w.2.1 1) (eval
      (shiftPairing b w.1.2 (mulLeft E (fromK w.2.2).1) (mulLeft Y (fromK w.2.2).2)) w') := by
  change Z.act _ _ _ = Z.act _ _ (Z.act _ (blockSum rfl 1 w'.2.1) (Z.act _ _ _))
  rw [← Z.act_mul, ← Z.act_mul, ← blockSum_mul, mul_one, one_mul]
  rfl

/-- The value of a product as the value of its first factor under a bimorphism. -/
theorem eval_mulWord_right (h : k + k' = k' + k)
    (w : Word E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum k)
    (w' : Word E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum k') :
    eval b (mulWord h w w') = Z.act (k' + k) (blockSum h 1 w'.2.1 * exchange 0 k' k (by omega))
      (eval (shiftPairing b w'.1.2 (mulRight E (fromK w'.2.2).1) (mulRight Y (fromK w'.2.2).2))
        w) := by
  obtain ⟨⟨⟨n, m⟩, hk⟩, C, z⟩ := w
  obtain ⟨⟨⟨n', m'⟩, hk'⟩, C', z'⟩ := w'
  have e₁ : n + n' = n' + n := Nat.add_comm n n'
  have e₂ : m + m' = m' + m := Nat.add_comm m m'
  have e₃ : n' + n + (m' + m) = k' + k := by dsimp only at hk hk'; omega
  rw [eval_mulWord b h _ _ e₁ e₂ e₃]
  change _ = Z.act _ _ (Z.act _ (blockSum rfl 1 C) (Z.act _ (exchange n' n m' _)
    (b.map (n' + n) (m' + m) _ _ (E.act _ (exchange 0 n n' _) _) (Y.act _ (exchange 0 m m' _) _))))
  rw [b.map_equivariant _ _ _ _ _ _ (blockSum e₃ _ _) rfl, ← Z.act_mul, ← Z.act_mul, ← Z.act_mul]
  refine congrArg (fun C => Z.act (k' + k) C _) (orthogonal_ext fun w => ?_)
  obtain ⟨u, v, rfl⟩ := exists_join e₃ w
  obtain ⟨u, u', rfl⟩ := exists_join e₁ u
  obtain ⟨v, v', rfl⟩ := exists_join e₂ v
  simp only [mul_mulVec, blockSum_join, exchange_join_join e₁ e₂ e₃ hk hk' h,
    exchange_zero_join e₁ rfl, exchange_zero_join e₂ rfl, exchange_join_join rfl rfl e₃ hk' hk rfl,
    exchange_zero_join rfl h, OneMemClass.coe_one, one_mulVec]

/-- The class of a product depends on the classes of the factors only. -/
theorem mulWord_congr (h : k + k' = l)
    {w₁ w₂ : Word E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum k}
    {w₁' w₂' : Word E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum k'}
    (hw : wordSetoid _ _ k w₁ w₂) (hw' : wordSetoid _ _ k' w₁' w₂') :
    wordSetoid _ _ l (mulWord h w₁ w₁') (mulWord h w₂ w₂') := fun Z hZ b => by
  have h₁ : eval b (mulWord h w₁ w₁') = eval b (mulWord h w₂ w₁') := by
    obtain rfl : l = k' + k := by omega
    rw [eval_mulWord_right, hw _ (hasConvenientLevels_leftShift hZ k'), ← eval_mulWord_right]
  refine h₁.trans ?_
  subst h
  rw [eval_mulWord_left, hw' _ (hasConvenientLevels_leftShift hZ k), ← eval_mulWord_left]

end WellDefined

/-- The product on `E ∧ Y`. -/
def mulLevel (h : k + k' = l) : Level E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum k →
    Level E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum k' →
      Level E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum l :=
  Quotient.map₂ (mulWord h) fun _ _ hw _ _ hw' => mulWord_congr h hw hw'

section Continuity

/-- A function on `(⨿ᵢ Sᵢ) × (⨿ⱼ Tⱼ)` is continuous along maps from compact Hausdorff spaces if its
restrictions to the `Sᵢ × Tⱼ` are so. -/
theorem kContinuous_sigma_prod {ι κ W : Type*} {S : ι → Type*} {T : κ → Type*}
    [∀ i, TopologicalSpace (S i)] [∀ j, TopologicalSpace (T j)] [TopologicalSpace W]
    {F : (Σ i, S i) × (Σ j, T j) → W}
    (h : ∀ i j, KContinuous.{0} fun p : S i × T j => F (⟨i, p.1⟩, ⟨j, p.2⟩)) :
    KContinuous.{0} F := fun K φ => continuous_iff_continuousAt.2 fun t =>
  (continuousOn_of_kContinuous (IsClosedEmbedding.sigmaMk.prodMap IsClosedEmbedding.sigmaMk)
    (h (φ t).1.1 (φ t).2.1) K φ).continuousAt
      (((IsOpenEmbedding.sigmaMk.prodMap IsOpenEmbedding.sigmaMk).isOpen_range.preimage
        φ.continuous).mem_nhds ⟨((φ t).1.2, (φ t).2.2), rfl⟩)

theorem kContinuous_mulWord (h : k + k' = l) :
    KContinuous.{0} fun p : Word E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum k ×
      Word E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum k' => mulWord h p.1 p.2 :=
  kContinuous_sigma_prod fun d d' K φ => by
    have hf : ∀ {A : Type} [TopologicalSpace A] {g : K → WithGeneratedByTopology KTest.{0} A},
      Continuous g → Continuous fun t => fromK (g t) := fun hg =>
        WithGeneratedByTopology.continuous_equiv.comp hg
    have h₁ := hf φ.continuous.fst.snd
    have h₂ := hf φ.continuous.snd.snd
    have h₃ := (E.continuous_mul rfl h₁.fst h₂.fst).prodMk (Y.continuous_mul rfl h₁.snd h₂.snd)
    have hd : d.1.1 + d'.1.1 + (d.1.2 + d'.1.2) = l := by have := d.2; have := d'.2; omega
    have h₄ : Continuous fun t => blockSum h (φ t).1.1 (φ t).2.1 *
        exchange d.1.1 d'.1.1 d.1.2 (l := l) (by omega) :=
      ((continuous_blockSum h).comp (φ.continuous.fst.fst.prodMk φ.continuous.snd.fst)).mul
        continuous_const
    exact (continuous_sigmaMk (σ := fun d : {d : ℕ × ℕ // d.1 + d.2 = l} =>
      orthogonalGroup (Fin l) ℝ × WithGeneratedByTopology KTest.{0} (E.X d.1.1 × Y.X d.1.2))
        (i := ⟨(d.1.1 + d'.1.1, d.1.2 + d'.1.2), hd⟩)).comp (h₄.prodMk
          ((IsGeneratedBy.equiv_symm_comp_continuous_iff (X := KTest.{0}) _).2 h₃))

theorem kContinuous_mulLevel (h : k + k' = l) :
    KContinuous.{0} fun p : Level E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum k ×
      Level E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum k' => mulLevel h p.1 p.2 := by
  have := isGeneratedBy_word E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum k
  have := isGeneratedBy_word E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum k'
  exact kContinuous_quot_prod (continuous_quotient_mk'.continuousGeneratedBy.comp
    (kContinuous_mulWord h))

end Continuity

end ComplementaryLemmas.OrthogonalSmash
