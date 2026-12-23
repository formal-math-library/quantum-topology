/-
Splitting the steps of a flexible basis.
-/
import Canon.Lemmas.BorderedFloer.CurveClassification.Adapt

/-!
# Refinement of the steps

An adapted step is cut in two, together with the step matched to it, and the basis stays flexible:
a change of basis that breaks the symmetry between the two new steps is undone by a change made
on both sides of the handle.  Repeating this ends with a basis in which no step can be cut.

## Main statements

* `BorderedFloer.CurveClassification.IsFlexible.split`: cutting keeps a basis flexible.
* `BorderedFloer.CurveClassification.exists_stable`: a flexible basis can be refined until no
  step splits.
-/

namespace BorderedFloer.CurveClassification

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] (F : Frame I) (κ : I → ℕ)

open Classical in
/-- The labelling that raises the corners with the property `p`, and their partners, by half a
step. -/
noncomputable def splitLabel (p : I → Prop) (i : I) : ℕ :=
  2 * κ i + if p i ∨ p (F.partner i) then 1 else 0

omit [Fintype I] [DecidableEq I] in
/-- Splitting gives a labelling. -/
theorem isLabelling_splitLabel {p : I → Prop} (hκ : IsLabelling F κ) :
    IsLabelling F (splitLabel F κ p) := by
  have key : ∀ i j, splitLabel F κ p i = splitLabel F κ p j →
      κ i = κ j ∧ ((p i ∨ p (F.partner i)) ↔ (p j ∨ p (F.partner j))) := by
    intro i j h
    simp only [splitLabel] at h
    split_ifs at h <;> exact ⟨by omega, by first | omega | simp_all⟩
  refine ⟨fun i j h => hκ.side_eq i j (key i j h).1, fun i j h => ?_⟩
  obtain ⟨h1, h2⟩ := key i j h
  simp only [splitLabel, hκ.partner_eq i j h1, F.partner_partner]
  have h3 : (p (F.partner i) ∨ p i) ↔ (p (F.partner j) ∨ p j) := by
    rw [or_comm, h2, or_comm]
  split_ifs with ha hb hb
  · rfl
  · rw [F.partner_partner] at ha hb; exact absurd (h3.1 ha) hb
  · rw [F.partner_partner] at ha hb; exact absurd (h3.2 hb) ha
  · rfl

/-- A projection onto the lifts of a step with prescribed values on its complementary corners,
killing the vectors that the handle sends above the threshold. -/
theorem exists_shear {R : Matrix I I (ZMod 2)} {a : Fin 4} {c q : ℕ} {p : I → Prop}
    (hR : R * R = 1) (hside : ∀ i j, F.side j ≠ F.side i + 2 → R i j = 0)
    (ha : ∀ i, κ i = c → F.side i = a)
    (hp : IsAdapted F κ R a c q p) (σ : I → I → ZMod 2) :
    ∃ T : Matrix I I (ZMod 2),
      (∀ i j, ¬ (F.side i = a ∧ F.side j = a) → T i j = 0) ∧
      (∀ i j, κ j < κ i → T i j = 0) ∧
      (∀ i j, κ i = κ j → ¬ (κ i = c ∧ ¬ p i ∧ p j) → T i j = 0) ∧
      (∀ i j, κ i = c → ¬ p i → p j → T i j = σ i j) ∧
      T * T = 0 ∧
      (∀ i j, κ j ≤ κ i → (R * T * R) i j = 0) := by
  classical
  let N₀ : Submodule (ZMod 2) (I → ZMod 2) :=
    { carrier := {x | ∃ g o : I → ZMod 2, x = g + o ∧
        ((∀ i, F.side i ≠ a → g i = 0) ∧ ∀ j, κ j < q → (g ᵥ* R) j = 0) ∧
        ∀ i, F.side i = a → κ i ≤ c → o i = 0}
      add_mem' := by
        rintro _ _ ⟨g, o, rfl, hg, ho⟩ ⟨g', o', rfl, hg', ho'⟩
        exact ⟨g + g', o + o', by abel, ⟨fun i h => by simp [hg.1 i h, hg'.1 i h],
          fun j h => by simp [Matrix.add_vecMul, hg.2 j h, hg'.2 j h]⟩,
          fun i h h' => by simp [ho i h h', ho' i h h']⟩
      zero_mem' := ⟨0, 0, by simp, ⟨fun _ _ => rfl, fun j _ => by simp⟩, fun _ _ _ => rfl⟩
      smul_mem' := by
        rintro r _ ⟨g, o, rfl, hg, ho⟩
        exact ⟨r • g, r • o, smul_add _ _ _, ⟨fun i h => by simp [hg.1 i h],
          fun j h => by simp [Matrix.smul_vecMul, hg.2 j h]⟩, fun i h h' => by simp [ho i h h']⟩ }
  let C := {i : I // κ i = c ∧ ¬ p i}
  let S := {i : I // p i}
  choose b hb hbv using fun j : S => hp.exists_lift j.1 j.2
  let Φ : (C → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2) ⧸ N₀ :=
    N₀.mkQ ∘ₗ Fintype.linearCombination (ZMod 2) (fun i : C => (Pi.single i.1 1 : I → ZMod 2))
  have hΦ : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv
    obtain ⟨g, o, e, hg, ho⟩ := hv
    have hv' : ∀ i : I, (Fintype.linearCombination (ZMod 2)
        (fun i : C => (Pi.single i.1 1 : I → ZMod 2)) v) i =
        if h : κ i = c ∧ ¬ p i then v ⟨i, h⟩ else 0 := by
      intro i
      rw [Fintype.linearCombination_apply, Finset.sum_apply]
      split_ifs with h
      · rw [Finset.sum_eq_single (⟨i, h⟩ : C)]
        · simp
        · intro l _ hl
          simp [show i ≠ l.1 from fun e => hl (Subtype.ext e.symm)]
        · simp
      · refine Finset.sum_eq_zero fun l _ => ?_
        simp [show i ≠ l.1 from fun e => h (e ▸ l.2)]
    have hgv : ∀ i, F.side i = a → κ i ≤ c →
        g i = if h : κ i = c ∧ ¬ p i then v ⟨i, h⟩ else 0 := by
      intro i h1 h2
      rw [← hv', e, Pi.add_apply, ho i h1 h2, add_zero]
    have hg' : g ∈ lifts F κ R a c q := ⟨hg.1, fun i h => by
      by_cases h1 : F.side i = a
      · rw [hgv i h1 h.le, dif_neg fun h' => h.ne h'.1]
      · exact hg.1 i h1, hg.2⟩
    funext l
    have h1 := hp.apply_eq_zero g hg' l.1 l.2.1 l.2.2
    rw [hgv l.1 (ha _ l.2.1) l.2.1.le, dif_pos l.2] at h1
    exact h1
  obtain ⟨L, hL⟩ := Φ.exists_leftInverse_of_injective hΦ
  let f : (I → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2) :=
    Fintype.linearCombination (ZMod 2) (fun l : C => ∑ j : S, σ l.1 j.1 • b j) ∘ₗ L ∘ₗ N₀.mkQ
  have hf0 : ∀ x ∈ N₀, f x = 0 := fun x hx => by
    simp [f, (Submodule.Quotient.mk_eq_zero N₀).2 hx]
  have hfmem : ∀ x, f x ∈ lifts F κ R a c q := by
    intro x
    simp only [f, LinearMap.comp_apply, Fintype.linearCombination_apply]
    exact sum_mem fun l _ => Submodule.smul_mem _ _
      (sum_mem fun j _ => Submodule.smul_mem _ _ (hb j))
  have hfC : ∀ l : C, f (Pi.single l.1 1) = ∑ j : S, σ l.1 j.1 • b j := by
    intro l
    have : N₀.mkQ (Pi.single l.1 1) = Φ (Pi.single l 1) := by simp [Φ]
    simp only [f, LinearMap.comp_apply, this]
    rw [← LinearMap.comp_apply L Φ, hL, LinearMap.id_apply]
    rw [Fintype.linearCombination_apply, Finset.sum_eq_single l]
    · simp
    · intro m _ hm
      simp [hm]
    · simp
  let T : Matrix I I (ZMod 2) := Matrix.of fun i j => f (Pi.single i 1) j
  have hTf : ∀ x, x ᵥ* T = f x := by
    intro x
    have hTrow : ∀ i, (Pi.single i (1 : ZMod 2)) ᵥ* T = f (Pi.single i 1) := fun i => by
      rw [Matrix.single_one_vecMul]
      rfl
    conv_rhs => rw [pi_eq_sum_univ' x]
    rw [map_sum]
    funext j
    simp [Matrix.vecMul, dotProduct, T, Finset.sum_apply]
  have hside0 : ∀ i, F.side i ≠ a → f (Pi.single i 1) = 0 := fun i hi =>
    hf0 _ ⟨0, Pi.single i 1, by simp, ⟨fun _ _ => rfl, fun j _ => by simp⟩,
      fun l hl _ => Pi.single_eq_of_ne (fun e => hi (by rw [← e]; exact hl)) _⟩
  have hhigh : ∀ i, c < κ i → f (Pi.single i 1) = 0 := fun i hi =>
    hf0 _ ⟨0, Pi.single i 1, by simp, ⟨fun _ _ => rfl, fun j _ => by simp⟩,
      fun l _ hl => Pi.single_eq_of_ne (fun e => by rw [e] at hl; omega) _⟩
  have hS0 : ∀ i, p i → f (Pi.single i 1) = 0 := fun i hi => by
    refine hf0 _ ⟨b ⟨i, hi⟩, Pi.single i 1 - b ⟨i, hi⟩, by abel, ⟨(hb ⟨i, hi⟩).1, (hb ⟨i, hi⟩).2.2⟩,
      fun l hl hlc => ?_⟩
    rcases hlc.lt_or_eq with h | h
    · have : l ≠ i := fun e => by rw [e, hp.eq_step i hi] at h; omega
      simp [(hb ⟨i, hi⟩).2.1 l h, this]
    · simp [hbv ⟨i, hi⟩ l h, Pi.single_apply, Matrix.one_apply, eq_comm]
  have hTzero : ∀ i j, F.side i ≠ a → T i j = 0 := fun i j hi => by simp [T, hside0 i hi]
  refine ⟨T, fun i j h => ?_, fun i j h => ?_, fun i j h hne => ?_, fun i j h1 h2 h3 => ?_, ?_,
    fun i j h => ?_⟩
  · by_cases hi : F.side i = a
    · exact (hfmem _).1 j fun hj => h ⟨hi, hj⟩
    · exact hTzero i j hi
  · rcases lt_trichotomy (κ i) c with hi | hi | hi
    · exact (hfmem _).2.1 j (h.trans hi)
    · exact (hfmem _).2.1 j (hi ▸ h)
    · simp [T, hhigh i hi]
  · rcases lt_trichotomy (κ i) c with hi | hi | hi
    · exact (hfmem _).2.1 j (h ▸ hi)
    · by_cases hpi : p i
      · simp [T, hS0 i hpi]
      · exact hp.apply_eq_zero _ (hfmem _) j (h ▸ hi) fun hpj => hne ⟨hi, hpi, hpj⟩
    · simp [T, hhigh i hi]
  · simp only [T, Matrix.of_apply]
    rw [hfC ⟨i, h1, h2⟩, Finset.sum_apply, Finset.sum_eq_single ⟨j, h3⟩]
    · simp [hbv ⟨j, h3⟩ j (hp.eq_step j h3)]
    · intro l _ hl
      have : l.1 ≠ j := fun e => hl (Subtype.ext e)
      simp [hbv l j (hp.eq_step j h3), this]
    · simp
  · refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply_eq_vecMul, show T i = f (Pi.single i 1) from rfl, hTf,
      hf0 _ ⟨f (Pi.single i 1), 0, by simp, ⟨(hfmem _).1, (hfmem _).2.2⟩, fun _ _ _ => rfl⟩]
    rfl
  · have hrow : (R * T * R) i = f (R i) ᵥ* R := by
      rw [Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul, hTf]
    rcases lt_or_ge (κ i) q with hi | hi
    · rw [hrow]
      exact (hfmem _).2.2 j (lt_of_le_of_lt h hi)
    · by_cases hs : F.side i = a + 2
      · rw [hrow, hf0 (R i) ⟨R i, 0, by simp, ⟨fun l hl => hside i l fun e => hl ?_, fun l hl => ?_⟩,
          fun _ _ _ => rfl⟩, Matrix.zero_vecMul]
        · rfl
        · rw [e, hs]
          clear * -
          revert a; decide
        · rw [← Matrix.mul_apply_eq_vecMul, hR, Matrix.one_apply_ne fun e => by rw [e] at hi; omega]
      · rw [hrow, hf0 (R i) ⟨0, R i, by simp, ⟨fun _ _ => rfl, fun l _ => by simp⟩,
          fun l hl _ => hside i l fun e => hs ?_⟩, Matrix.zero_vecMul]
        · rfl
        · rw [← hl, e]
          clear * -
          generalize F.side i = z
          revert z; decide

open Classical in
/-- The coordinates of the shear that makes a change of basis graded again. -/
noncomputable def shearEntry (p : I → Prop) (c : ℕ) (U : (Matrix I I (ZMod 2))ˣ) (l j : I) :
    ZMod 2 :=
  ∑ m ∈ Finset.univ.filter (fun m => κ m = c ∧ ¬ p m),
    (↑(U⁻¹) : Matrix I I (ZMod 2)) l m * (U.val (F.partner m) (F.partner j) + U.val m j)

/-- An involutive change of basis, equal to one apart from a prescribed block, that commutes with
the handle. -/
theorem exists_shearUnit {R : Matrix I I (ZMod 2)} {a : Fin 4} {c q : ℕ} {p : I → Prop}
    (hRR : R * R = 1) (hR0 : ∀ i j, F.side j ≠ F.side i + 2 → R i j = 0)
    (ha : ∀ i, κ i = c → F.side i = a) (hp : IsAdapted F κ R a c q p) (σ : I → I → ZMod 2) :
    ∃ E : (Matrix I I (ZMod 2))ˣ, E * E = 1 ∧ IsSideDiagonal F E.val ∧
      E.val.BlockTriangular κ ∧ R * E.val = E.val * R ∧
      (∀ i j, κ i = κ j → ¬ (κ i = c ∧ ¬ p i ∧ p j) →
        E.val i j = (1 : Matrix I I (ZMod 2)) i j) ∧
      ∀ i j, κ i = c → ¬ p i → p j → E.val i j = σ i j := by
  classical
  obtain ⟨T, hT1, hT2, hT3, hT4, hT5, hT6⟩ := exists_shear F κ hRR hR0 ha hp σ
  have ha2 : a ≠ a + 2 := by clear * -; revert a; decide
  let T' := R * T * R
  have hTT' : T * T' = 0 := Matrix.ext fun i j => by
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : F.side i = a ∧ F.side l = a
    · have h2 : T' l j = 0 := by
        show ((R * T) * R) l j = 0
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_eq_zero fun n _ => ?_
        by_cases hn : F.side n = a
        · rw [hR0 l n (by rw [hn, hl.2]; exact ha2), zero_mul, zero_mul]
        · rw [hT1 n m (fun h => hn h.1), mul_zero, zero_mul]
      rw [h2, mul_zero]
    · rw [hT1 i l hl, zero_mul]
  have hT'T : T' * T = 0 := Matrix.ext fun i j => by
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : F.side l = a ∧ F.side j = a
    · have h2 : T' i l = 0 := by
        show ((R * T) * R) i l = 0
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases hm : F.side m = a
        · rw [hR0 m l (by rw [hm, hl.1]; exact ha2), mul_zero]
        · rw [Matrix.mul_apply, Finset.sum_eq_zero fun n _ => by
            rw [hT1 n m (fun h => hm h.2), mul_zero], zero_mul]
      rw [h2, zero_mul]
    · rw [hT1 l j hl, mul_zero]
  have hT'T' : T' * T' = 0 := by
    show R * T * R * (R * T * R) = 0
    calc R * T * R * (R * T * R) = R * T * (R * R) * (T * R) := by simp only [Matrix.mul_assoc]
      _ = R * (T * T) * R := by rw [hRR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hT5, Matrix.mul_zero, Matrix.zero_mul]
  let Em : Matrix I I (ZMod 2) := 1 + T + T'
  have hEE : Em * Em = 1 := by
    simp only [Em, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hT5, hTT', hT'T,
      hT'T', add_zero]
    ext i j
    simp only [Matrix.add_apply]
    generalize (1 : Matrix I I (ZMod 2)) i j = u
    generalize T i j = v
    generalize T' i j = w
    revert u v w; decide
  let E : (Matrix I I (ZMod 2))ˣ := ⟨Em, Em, hEE, hEE⟩
  have hT'side : IsSideDiagonal F T' := fun i j h => by
    show ((R * T) * R) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun n _ => ?_
    by_cases h1 : F.side n = F.side i + 2
    · by_cases h2 : F.side j = F.side m + 2
      · by_cases h3 : F.side n = a ∧ F.side m = a
        · exact absurd (by
            rw [h2, h3.2, ← h3.1, h1]
            generalize F.side i = z
            revert z; decide) h
        · rw [hT1 n m h3, mul_zero, zero_mul]
      · rw [hR0 _ _ h2, mul_zero]
    · rw [hR0 _ _ h1, zero_mul, zero_mul]
  have hTside : IsSideDiagonal F T := fun i j h => hT1 i j fun h' => h (h'.1.trans h'.2.symm)
  have hEside : IsSideDiagonal F Em := fun i j h => by
    simp [Em, hTside i j h, hT'side i j h, Matrix.one_apply_ne (fun e => h (congrArg F.side e))]
  have hEκ : Em.BlockTriangular κ := fun i j h => by
    simp [Em, hT2 i j h, show T' i j = 0 from hT6 i j h.le,
      Matrix.one_apply_ne (fun e => h.ne' (congrArg κ e))]
  have hEblock : ∀ i j, κ i = κ j → ¬ (κ i = c ∧ ¬ p i ∧ p j) →
      Em i j = (1 : Matrix I I (ZMod 2)) i j := fun i j h h' => by
    simp [Em, hT3 i j h h', show T' i j = 0 from hT6 i j h.ge]
  have hconj : R * Em = Em * R := by
    simp only [Em, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one]
    have e1 : T' * R = R * T := by
      show R * T * R * R = R * T
      rw [Matrix.mul_assoc, hRR, Matrix.mul_one]
    have e2 : R * T' = T * R := by
      show R * (R * T * R) = T * R
      simp only [← Matrix.mul_assoc, hRR, Matrix.one_mul]
    rw [e1, e2]
    abel
  refine ⟨E, Units.ext hEE, hEside, hEκ, hconj, hEblock, fun i j h1 h2 h3 => ?_⟩
  have e : i ≠ j := fun e => h2 (e ▸ h3)
  simp [E, Em, hT4 i j h1 h2 h3, Matrix.one_apply_ne e,
    show T' i j = 0 from hT6 i j (by rw [h1, hp.eq_step j h3])]

/-- After the shear, a change of basis graded for the split labelling is graded for the old one. -/
theorem isGraded_mul_shear {R : Matrix I I (ZMod 2)} {a : Fin 4} {c q : ℕ} {p : I → Prop}
    (hκ : IsLabelling F κ) (hp : IsAdapted F κ R a c q p) {U E : (Matrix I I (ZMod 2))ˣ}
    (hU : IsGraded F (splitLabel F κ p) U.val) (hEside : IsSideDiagonal F E.val)
    (hEκ : E.val.BlockTriangular κ)
    (hEblock : ∀ i j, κ i = κ j → ¬ (κ i = c ∧ ¬ p i ∧ p j) →
      E.val i j = (1 : Matrix I I (ZMod 2)) i j)
    (hEσ : ∀ i j, κ i = c → ¬ p i → p j → E.val i j = shearEntry F κ p c U i j) :
    IsGraded F κ (U * E).val := by
  classical
  have htri : ∀ {M : Matrix I I (ZMod 2)}, M.BlockTriangular (splitLabel F κ p) →
      M.BlockTriangular κ := fun hM i j h => hM (by simp only [splitLabel]; split_ifs <;> omega)
  have hpp : ∀ i, κ i = c → ¬ p (F.partner i) := fun i hi h => F.side_partner i
    (hκ.side_eq _ _ ((hp.eq_step _ h).trans hi.symm))
  let Ui : Matrix I I (ZMod 2) := ↑(U⁻¹)
  have hUi : Ui.BlockTriangular (splitLabel F κ p) := blockTriangular_unit_inv hU.blockTriangular
  let V : (Matrix I I (ZMod 2))ˣ := U * E
  have hVeq : ∀ i j, κ i = κ j → ¬ (κ i = c ∧ p j) → V.val i j = U.val i j := by
    intro i j h h'
    show (U.val * E.val) i j = _
    rw [mul_apply_of_eq (htri hU.blockTriangular) hEκ h]
    rw [Finset.sum_eq_single j]
    · rw [hEblock j j rfl (fun h'' => h''.2.1 h''.2.2), Matrix.one_apply_eq, mul_one]
    · intro l hl hlj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      rw [hEblock l j (hl.trans h) (fun h'' => h' ⟨hl ▸ h''.1, h''.2.2⟩),
        Matrix.one_apply_ne hlj, mul_zero]
    · simp [h]
  refine ⟨hU.sideDiagonal.mul F hEside, (htri hU.blockTriangular).mul hEκ, fun i j h => ?_⟩
  have hneq : ∀ u v, κ u = κ v → ((p u ∨ p (F.partner u)) ↔ (p v ∨ p (F.partner v))) →
      U.val (F.partner u) (F.partner v) = U.val u v := fun u v huv hiff =>
    hU.partner_apply u v (by simp only [splitLabel, huv, hiff])
  have hlow : ∀ u v, κ u = κ v → (p u ∨ p (F.partner u)) → ¬ (p v ∨ p (F.partner v)) →
      U.val u v = 0 := fun u v huv hu hv =>
    hU.blockTriangular (by simp [splitLabel, huv, hu, hv])
  -- the one block which needs the shear
  have hmain : ∀ u v, κ u = c → ¬ p u → p v →
      V.val u v = U.val (F.partner u) (F.partner v) := by
    intro u v hu hpu hpv
    have hv := hp.eq_step v hpv
    show (U.val * E.val) u v = _
    rw [mul_apply_of_eq (htri hU.blockTriangular) hEκ (hu.trans hv.symm)]
    have hsplit : ∀ l ∈ Finset.univ.filter (fun l => κ l = κ u), U.val u l * E.val l v =
        (if l = v then U.val u v else 0) +
          (if ¬ p l then U.val u l * shearEntry F κ p c U l v else 0) := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      by_cases hpl : p l
      · rw [hEblock l v (hl.trans (hu.trans hv.symm)) (fun h'' => h''.2.1 hpl)]
        by_cases e : l = v
        · subst e; simp [hpl]
        · simp [e, hpl]
      · have e : l ≠ v := fun e => hpl (e ▸ hpv)
        have : E.val l v = shearEntry F κ p c U l v := hEσ l v (hl.trans hu) hpl hpv
        simp [this, e, hpl]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (by simp [hu, hv]), ← Finset.sum_filter, Finset.filter_filter]
    have key : ∀ m, κ m = c ∧ ¬ p m →
        ∑ l ∈ Finset.univ.filter (fun l => κ l = κ u ∧ ¬ p l), U.val u l * Ui l m =
          (1 : Matrix I I (ZMod 2)) u m := by
      intro m hm
      have e : splitLabel F κ p u = splitLabel F κ p m := by
        simp [splitLabel, hu, hm.1, hm.2, hpu, hpp u hu, hpp m hm.1]
      rw [← Units.mul_inv U, mul_apply_of_eq hU.blockTriangular hUi e]
      refine Finset.sum_congr (Finset.filter_congr fun l _ => ?_) fun _ _ => rfl
      constructor
      · intro hl
        simp [splitLabel, hl.1, hu, hl.2, hpu, hpp u hu, hpp l (hl.1.trans hu)]
      · intro hl
        simp only [splitLabel, hpu, hpp u hu, or_self, if_false, add_zero] at hl
        split_ifs at hl with hh
        · omega
        · exact ⟨by omega, fun h'' => hh (Or.inl h'')⟩
    simp only [shearEntry, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    rw [Finset.sum_congr rfl fun m hm => by rw [key m (by simpa using hm)]]
    rw [Finset.sum_eq_single u]
    · rw [Matrix.one_apply_eq, one_mul, ← add_assoc, add_comm (U.val u v), add_assoc,
        CharTwo.add_self_eq_zero, add_zero]
    · intro m _ hm
      rw [Matrix.one_apply_ne (Ne.symm hm), zero_mul]
    · simp [hu, hpu]
  have hiff : ∀ u, (p (F.partner u) ∨ p u) ↔ (p u ∨ p (F.partner u)) := fun u => or_comm
  by_cases hc : κ i = c
  · have hjc : κ j = c := h ▸ hc
    rw [hVeq _ _ (hκ.partner_eq i j h)
      (fun h' => F.side_partner i (hκ.side_eq _ _ (h'.1.trans hc.symm)))]
    by_cases hj : p j
    · by_cases hi : p i
      · rw [hneq i j h (by simp [hi, hj])]
        show _ = (U.val * E.val) i j
        rw [mul_apply_of_eq (htri hU.blockTriangular) hEκ h, Finset.sum_eq_single j]
        · rw [hEblock j j rfl (fun h'' => h''.2.1 h''.2.2), Matrix.one_apply_eq, mul_one]
        · intro l hl hlj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
          by_cases hpl : p l
          · rw [hEblock l j (hl.trans h) (fun h'' => h''.2.1 hpl), Matrix.one_apply_ne hlj,
              mul_zero]
          · rw [hlow i l hl.symm (Or.inl hi)
              (fun h'' => h''.elim hpl (hpp l (hl.trans hc))), zero_mul]
        · simp [h]
      · exact (hmain i j hc hi hj).symm
    · rw [hVeq i j h (fun h' => hj h'.2)]
      by_cases hi : p i
      · have hjn : ¬ (p j ∨ p (F.partner j)) := fun h'' => h''.elim hj (hpp j hjc)
        rw [hlow i j h (Or.inl hi) hjn,
          hlow _ _ (hκ.partner_eq i j h) (by rw [F.partner_partner]; exact Or.inr hi)
            (by rw [F.partner_partner, hiff]; exact hjn)]
      · exact hneq i j h (by simp [hi, hj, hpp i hc, hpp j hjc])
  · have hjc : κ j ≠ c := fun e => hc (h.trans e)
    rw [hVeq i j h (fun h' => hc h'.1)]
    by_cases hc' : κ (F.partner i) = c
    · have hj' : κ (F.partner j) = c := (hκ.partner_eq i j h) ▸ hc'
      have hni : ¬ p i := fun h' => hc (hp.eq_step i h')
      have hnj : ¬ p j := fun h' => hjc (hp.eq_step j h')
      by_cases hj : p (F.partner j)
      · by_cases hi : p (F.partner i)
        · rw [← hneq i j h (by simp [hi, hj])]
          show (U.val * E.val) _ _ = _
          rw [mul_apply_of_eq (htri hU.blockTriangular) hEκ (hκ.partner_eq i j h),
            Finset.sum_eq_single (F.partner j)]
          · rw [hEblock _ _ rfl (fun h'' => h''.2.1 h''.2.2), Matrix.one_apply_eq, mul_one]
          · intro l hl hlj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
            by_cases hpl : p l
            · rw [hEblock l _ (hl.trans (hκ.partner_eq i j h)) (fun h'' => h''.2.1 hpl),
                Matrix.one_apply_ne hlj, mul_zero]
            · rw [hlow _ l hl.symm (Or.inl hi)
                (fun h'' => h''.elim hpl (hpp l (hl.trans hc'))), zero_mul]
          · simp [hκ.partner_eq i j h]
        · rw [hmain _ _ hc' hi hj, F.partner_partner, F.partner_partner]
      · rw [hVeq _ _ (hκ.partner_eq i j h) (fun h' => hj h'.2)]
        by_cases hi : p (F.partner i)
        · have hjn : ¬ (p j ∨ p (F.partner j)) := fun h'' => h''.elim hnj hj
          rw [hlow i j h (Or.inr hi) hjn,
            hlow _ _ (hκ.partner_eq i j h) (Or.inl hi) (by rw [F.partner_partner, hiff]; exact hjn)]
        · exact hneq i j h (by simp [hni, hnj, hi, hj])
    · have hni : ¬ p i := fun h' => hc (hp.eq_step i h')
      have hnj : ¬ p j := fun h' => hjc (hp.eq_step j h')
      have hi : ¬ p (F.partner i) := fun h' => hc' (hp.eq_step _ h')
      have hj : ¬ p (F.partner j) := fun h' =>
        hc' ((hκ.partner_eq i j h).trans (hp.eq_step _ h'))
      rw [hVeq _ _ (hκ.partner_eq i j h) (fun h' => hc' h'.1)]
      exact hneq i j h (by simp [hni, hnj, hi, hj])

/-- Cutting an adapted step keeps a basis flexible. -/
theorem IsFlexible.split {d : Matrix I I (ZMod 2)} {B : (Matrix I I (ZMod 2))ˣ}
    (hB : IsFlexible F d κ B) {a : Fin 4} {c q : ℕ} {p : I → Prop}
    (ha : ∀ i, κ i = c → F.side i = a) (hp : IsAdapted F κ (gluing F B) a c q p) :
    IsFlexible F d (splitLabel F κ p) B := by
  refine ⟨isLabelling_splitLabel F κ hB.1, hB.2.1, fun U hU => ?_⟩
  obtain ⟨E, hEE, hEside, hEκ, hconj, hEblock, hEσ⟩ := exists_shearUnit F κ (gluing_mul_self F B)
    (fun i j h => gluing_eq_zero F hB.2.1 h) ha hp (shearEntry F κ p c U)
  let V : (Matrix I I (ZMod 2))ˣ := U * E
  have hV : IsGraded F κ V.val := isGraded_mul_shear F κ hB.1 hp hU hEside hEκ hEblock hEσ
  -- the change made on both sides of the handle
  let g : (Matrix I I (ZMod 2))ˣ := B⁻¹ * E * B
  have hgP : g.val * F.handle.permMatrix (ZMod 2) = F.handle.permMatrix (ZMod 2) * g.val := by
    set R := gluing F B with hR
    set P := F.handle.permMatrix (ZMod 2)
    set Bi : Matrix I I (ZMod 2) := ↑(B⁻¹)
    have h1 : B.val * P = R * B.val := by
      simp [hR, gluing, P, Matrix.mul_assoc]
    have h2 : Bi * R = P * Bi := by
      simp only [hR, gluing, Bi, P, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    show Bi * E.val * B.val * P = P * (Bi * E.val * B.val)
    calc Bi * E.val * B.val * P = Bi * (E.val * R) * B.val := by
          rw [Matrix.mul_assoc _ B.val P, h1]; simp only [Matrix.mul_assoc]
      _ = Bi * R * E.val * B.val := by rw [← hconj]; simp only [Matrix.mul_assoc]
      _ = P * (Bi * E.val * B.val) := by rw [h2]; simp only [Matrix.mul_assoc]
  have hg : HandleTriangular F g.val := by
    have hs : IsSideDiagonal F g.val := ((hB.2.1.inv F).mul F hEside).mul F hB.2.1
    refine ⟨((isSideDiagonal_iff F).1 hs).1, fun i j _ => ?_⟩
    have := congrFun (congrFun hgP i) (F.handle.symm.symm j)
    simp only [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul,
      Matrix.submatrix_apply, id, Equiv.symm_symm, Equiv.symm_apply_apply] at this
    exact this.symm
  refine (hB.2.2 V hV).trans F ⟨g, hg, ?_⟩
  have e : U * B = V * B * g := by
    calc U * B = U * (E * E) * B := by rw [hEE, mul_one]
      _ = V * B * g := by simp only [V, g, mul_assoc, mul_inv_cancel_left]
  rw [e]
  simp [matchingMap, _root_.mul_inv_rev, Matrix.mul_assoc]

/-- No threshold cuts a step of the labelling `κ` properly. This is meant for labellings only: all
corners of a step then lie on one side, and at the threshold zero `inducedStep` is the whole step.
For other `κ` a step with corners on two sides makes the condition false. -/
def IsStable (B : (Matrix I I (ZMod 2))ˣ) : Prop :=
  ∀ i q, inducedStep F κ (gluing F B) (F.side i) (κ i) q = ⊥ ∨
    inducedStep F κ (gluing F B) (F.side i) (κ i) q = ⊤

/-- Refinement ends: a flexible basis can be changed until no step splits. -/
theorem exists_stable {d : Matrix I I (ZMod 2)} {B : (Matrix I I (ZMod 2))ˣ}
    (hB : IsFlexible F d κ B) :
    ∃ (κ' : I → ℕ) (B' : (Matrix I I (ZMod 2))ˣ), IsFlexible F d κ' B' ∧ IsStable F κ' B' := by
  induction h : Fintype.card I - (Finset.univ.image κ).card using Nat.strong_induction_on
    generalizing κ B with
  | _ n ih =>
    by_cases hs : IsStable F κ B
    · exact ⟨κ, B, hB, hs⟩
    · simp only [IsStable, not_forall, not_or] at hs
      obtain ⟨i₀, q, hbot, htop⟩ := hs
      obtain ⟨B', p, hB', hp, ⟨u, hu, hpu⟩, ⟨v, hv, hpv⟩⟩ := exists_isAdapted F κ hB hbot htop
      have hB'' := hB'.split F κ (fun i hi => hB.1.side_eq i i₀ hi) hp
      refine ih _ ?_ (splitLabel F κ p) hB'' rfl
      have hhalf : ∀ i, splitLabel F κ p i / 2 = κ i := fun i => by
        simp only [splitLabel]; split_ifs <;> omega
      have himg : (Finset.univ.image (splitLabel F κ p)).image (· / 2) = Finset.univ.image κ := by
        rw [Finset.image_image]
        exact Finset.image_congr fun i _ => hhalf i
      have hle : (Finset.univ.image (splitLabel F κ p)).card ≤ Fintype.card I := Finset.card_image_le
      have hlt : (Finset.univ.image κ).card < (Finset.univ.image (splitLabel F κ p)).card := by
        refine lt_of_le_of_ne (himg ▸ Finset.card_image_le) fun e => ?_
        have hinj : Set.InjOn (· / 2) ((Finset.univ.image (splitLabel F κ p)) : Set ℕ) :=
          Finset.card_image_iff.1 (by rw [himg, e])
        have he : splitLabel F κ p u = splitLabel F κ p v := hinj (by simp) (by simp)
          (by simp only [hhalf, hu, hv])
        have hv' : ¬ p (F.partner v) := fun h' => F.side_partner v
          (hB.1.side_eq _ _ ((hp.eq_step _ h').trans hv.symm))
        simp [splitLabel, hu, hv, hpu, hpv, hv'] at he
      omega

end BorderedFloer.CurveClassification
