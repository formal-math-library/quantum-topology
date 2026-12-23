/-
Blends of perturbations of almost complex structures.
-/
import Canon.Lemmas.BareCurves.Chain.Move
import Canon.Lemmas.BareCurves.MapTopology

/-!
# Blends of perturbations

Almost complex structures near `J` have means: those of their coefficients.  So a perturbation may
be replaced, step by step, by almost complex structures that depend on the map only.

## Main definitions

* `BareCurves.blended`: the mean of almost complex structures.
* `BareCurves.IsMapField`: almost complex structures that depend on the map.
* `BareCurves.Family.IsWeight`: weights of the branches of a perturbation.
* `BareCurves.Family.blend`: the blended perturbation.

## Main results

* `BareCurves.isWithin_blended`: means are near `J`.
* `BareCurves.blended_eq`: the mean of one structure.
-/

open Bundle Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
  {p : Seminorm ℝ E} {C C' : ι → E →L[ℝ] E} {w w' : ι → ℝ} {c d : ℝ}

/-- Means of small maps are small. -/
private theorem sum_smul_apply_le (h0 : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1) {v : E}
    (hC : ∀ a, p (C a v) ≤ c) : p ((∑ a, w a • C a) v) ≤ c := by
  rw [sum_apply]
  refine (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans
    ((Finset.sum_le_sum fun a _ => ?_).trans_eq (by rw [← Finset.sum_mul, h1, one_mul]))
  rw [smul_apply, map_smul_eq_mul, Real.norm_of_nonneg (h0 a)]
  exact mul_le_mul_of_nonneg_left (hC a) (h0 a)

/-- Means depend continuously on the maps and the weights. -/
private theorem sum_smul_sub_apply_le (h0 : ∀ a, 0 ≤ w' a) (h1 : ∑ a, w' a = 1) {v : E}
    (hC : ∀ a, p (C a v) ≤ c) (hC' : ∀ a, p ((C' a - C a) v) ≤ d) {η : ℝ}
    (hw : ∀ a, |w' a - w a| ≤ η) :
    p ((∑ a, w' a • C' a - ∑ a, w a • C a) v) ≤ d + Fintype.card ι * (η * c) := by
  have h2 : ∑ a, w' a • C' a - ∑ a, w a • C a =
      ∑ a, w' a • (C' a - C a) + ∑ a, (w' a - w a) • C a := by
    simp only [smul_sub, sub_smul, Finset.sum_sub_distrib]
    abel
  rw [h2, add_apply]
  refine (map_add_le_add p _ _).trans (add_le_add (sum_smul_apply_le h0 h1 hC') ?_)
  rw [sum_apply]
  refine (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun a _ => ?_).trans_eq (nsmul_eq_mul _ _))
  rw [smul_apply, map_smul_eq_mul, Real.norm_eq_abs]
  exact mul_le_mul (hw a) (hC a) (apply_nonneg _ _) ((abs_nonneg _).trans (hw a))

end Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {ι : Type*} [Fintype ι]

/-- The coefficient of **the blend** of the structure `A` with the structures `B a`. -/
def blendCoefficient (J A : EndoField E X) (B : ι → EndoField E X) (w : ι → ℝ) : EndoField E X :=
  fun x => (1 - ∑ a, w a) • coefficient (E := E) (J x) (A x) +
    ∑ a, w a • coefficient (E := E) (J x) (B a x)

/-- **The blend** of the structure `A` with the structures `B a`, which have the weights `w a`. -/
def blended (J A : EndoField E X) (B : ι → EndoField E X) (w : ι → ℝ) : EndoField E X :=
  fun x => conjugateStructure (E := E) (J x) (blendCoefficient J A B w x)

/-- The coefficient of a blend is a mean. -/
private theorem blendCoefficient_eq (J A : EndoField E X) (B : ι → EndoField E X) (w : ι → ℝ)
    (x : X) : blendCoefficient J A B w x = ∑ b : Option ι, b.elim (1 - ∑ a, w a) w •
      coefficient (E := E) (J x) (b.elim (A x) (B · x)) := by
  rw [Fintype.sum_option]
  rfl

variable [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J A C : EndoField E X} {B : ι → EndoField E X} {w : ι → ℝ} {x : X} {δ : ℝ}

section Within

variable (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 4)
  (h0 : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a ≤ 1)
  (hA : IsWithin σ J δ x (A x) (J x)) (hB : ∀ a, IsWithin σ J δ x (B a x) (J x))
include hJ hδ hδ' h0 h1 hA hB

private theorem blendCoefficient_apply_le (v : E) :
    structureNorm hσ x (blendCoefficient J A B w x v) ≤ δ / (2 - δ) * structureNorm hσ x v := by
  rw [blendCoefficient_eq]
  refine sum_smul_apply_le (p := structureNorm hσ x) ?_ ?_ ?_
  · rintro (_ | a)
    exacts [sub_nonneg.2 h1, h0 a]
  · rw [Fintype.sum_option]
    exact sub_add_cancel _ _
  · intro b
    have h2 (v : E) : structureNorm hσ x ((b.elim (A x) (B · x) - J x) v) ≤
        δ * structureNorm hσ x v := by
      obtain _ | a := b
      exacts [(isWithin_iff_structureNorm hσ hδ).1 hA v,
        (isWithin_iff_structureNorm hσ hδ).1 (hB a) v]
    rw [div_mul_eq_mul_div, le_div_iff₀' (by linarith)]
    exact mul_coefficient_le (structureNorm_apply hσ hJ)
      (fun _ => eq_zero_of_structureNorm_eq_zero hσ) (by linarith) h2 v

/-- The sum of the identity and the coefficient of a blend is invertible. -/
private theorem isUnit_one_add_blendCoefficient (hσ : σ.IsTamed J) :
    IsUnit (1 + structureAt (blendCoefficient J A B w) x) :=
  isUnit_one_add_of_le (fun _ => eq_zero_of_structureNorm_eq_zero hσ)
    ((div_lt_one (by linarith)).2 (by linarith))
    (blendCoefficient_apply_le hJ hσ hδ hδ' h0 h1 hA hB)

/-- **Blends** of structures near `J` are near `J`. -/
theorem isWithin_blended (hσ : σ.IsTamed J) : IsWithin σ J (2 * δ) x (blended J A B w x) (J x) := by
  refine (isWithin_iff_structureNorm hσ (by linarith)).2 fun v => ?_
  have hη : δ / (2 - δ) * (2 - δ) = δ := div_mul_cancel₀ _ (by linarith)
  have h2 := mul_conjugateStructure_sub_le (A := structureAt J x)
    (isUnit_one_add_blendCoefficient hJ hδ hδ' h0 h1 hA hB hσ) zero_le_one
    (div_nonneg hδ (by linarith)) ((div_le_one (by linarith)).2 (by linarith))
    (fun v => (structureNorm_apply hσ hJ v).trans_le (one_mul _).ge)
    (blendCoefficient_apply_le hJ hσ hδ hδ' h0 h1 hA hB) v
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 2 - δ)
  have h4 := apply_nonneg (structureNorm hσ x) ((blended J A B w x - J x) v)
  have h5 := mul_nonneg hδ (apply_nonneg (structureNorm hσ x) v)
  change (2 - δ) * ((1 - δ / (2 - δ)) * structureNorm hσ x ((blended J A B w x - J x) v)) ≤ _ at h3
  have h6 : (2 - 2 * δ) * structureNorm hσ x ((blended J A B w x - J x) v) ≤
      2 * δ * structureNorm hσ x v := by
    linear_combination h3 + (structureNorm hσ x ((blended J A B w x - J x) v) +
      2 * structureNorm hσ x v) * hη
  nlinarith

end Within

/-- The blend of one structure. -/
theorem blended_eq (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 1 / 4) (hC : IsWithin σ J δ x (C x) (J x)) (hC' : C x ∘L C x = -.id ℝ _)
    (hA : A x = C x ∨ ∑ a, w a = 1) (hB : ∀ a, B a x = C x ∨ w a = 0) :
    blended J A B w x = C x := by
  have h1 : blendCoefficient J A B w x = coefficient (E := E) (J x) (C x) := by
    have h2 : (1 - ∑ a, w a) • coefficient (E := E) (J x) (A x) =
        (1 - ∑ a, w a) • coefficient (E := E) (J x) (C x) := by
      obtain h | h := hA
      · rw [h]
      · rw [h, sub_self, zero_smul, zero_smul]
    have h3 (a) : w a • coefficient (E := E) (J x) (B a x) =
        w a • coefficient (E := E) (J x) (C x) := by
      obtain h | h := hB a
      · rw [h]
      · rw [h, zero_smul, zero_smul]
    rw [blendCoefficient, h2, Finset.sum_congr rfl fun a _ => h3 a, ← Finset.sum_smul, ← add_smul,
      sub_add_cancel, one_smul]
  rw [blended, h1]
  exact conjugateStructure_coefficient (E := E) (hJ.comp_self x) hC' (isUnit_add (a := 0)
    (A := structureAt J x) (B := structureAt C x) (J := structureAt J x) (structureNorm_apply hσ hJ)
    (fun _ => eq_zero_of_structureNorm_eq_zero hσ) (by linarith) (fun v => by simp)
    ((isWithin_iff_structureNorm hσ hδ).1 hC))

/-- The sum of structures near `J` is invertible. -/
private theorem isUnit_structureAt_add (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 4) (hC : IsWithin σ J δ x (C x) (J x)) :
    IsUnit (structureAt J x + structureAt C x) :=
  isUnit_add (a := 0) (J := structureAt J x) (structureNorm_apply hσ hJ)
    (fun _ => eq_zero_of_structureNorm_eq_zero hσ) (by linarith) (fun v => by simp)
    ((isWithin_iff_structureNorm hσ hδ).1 hC)

/-- The coefficients of blends depend smoothly on the structures. -/
private theorem contMDiffAt_blendCoefficient {F H Y : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace Y]
    [ChartedSpace H Y] {A : Y → EndoField E X} {q : Y × X} (hJ : IsAlmostComplexStructure J)
    (hA : ContMDiffAt (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Y × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (A q.1 q.2)) q)
    (hA' : IsUnit (structureAt J q.2 + structureAt (A q.1) q.2))
    (hB : ∀ a, IsAlmostComplexStructure (B a))
    (hB' : ∀ a, IsUnit (structureAt J q.2 + structureAt (B a) q.2)) (w : ι → ℝ) :
    ContMDiffAt (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : Y × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (blendCoefficient J (A q.1) B w q.2)) q := by
  classical
  let P (D : Y → EndoField E X) : Prop :=
    ContMDiffAt (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun q : Y × X => TotalSpace.mk'
      (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
      (D q.1 q.2)) q
  have h1 {C : EndoField E X} (hC : IsAlmostComplexStructure C) : P fun _ => C :=
    (hC.contMDiff q.2).comp q contMDiffAt_snd
  let K (C : Y → EndoField E X) : Y → EndoField E X := fun y x =>
    coefficient (E := E) (J x) (C y x)
  have h2 (c : ℝ) (D D' : Y → EndoField E X) (hD : P D) (hD' : P D') :
      P fun y x => c • structureAt (D y) x + structureAt (D' y) x :=
    StatementNotions.OpenModuli.contMDiffAt_of_conj (Φ := fun a b => c • a + b)
      (fun T a b => by ext; simp) (fun T => by fun_prop) hD hD'
  have hKA : P (K A) := contMDiffAt_coefficient (A := fun _ => J) (h1 hJ) hA hA'
  let S (s : Finset ι) : Y → EndoField E X := fun y x =>
    ∑ a ∈ s, w a • structureAt (K (fun _ => B a) y) x + (1 - ∑ a, w a) • structureAt (K A y) x
  have h3 (s : Finset ι) : P (S s) := by
    induction s using Finset.induction_on with
    | empty =>
      have h4 : S ∅ = fun y x => (-∑ a, w a) • structureAt (K A y) x + structureAt (K A y) x := by
        funext y x
        simp only [S]
        rw [Finset.sum_empty, zero_add, sub_smul, one_smul, neg_smul, neg_add_eq_sub]
      exact h4 ▸ h2 (-∑ a, w a) (K A) (K A) hKA hKA
    | insert a s ha ih =>
      have h4 : S (insert a s) = fun y x => w a • structureAt (K (fun _ => B a) y) x +
          structureAt (S s y) x := by
        funext y x
        simp only [S]
        rw [Finset.sum_insert ha, add_assoc]
        rfl
      exact h4 ▸ h2 (w a) (K fun _ => B a) (S s) (contMDiffAt_coefficient (A := fun _ => J)
        (B := fun _ => B a) (h1 hJ) (h1 (hB a)) (hB' a)) ih
  have h4 : (fun y => blendCoefficient J (A y) B w) = S Finset.univ :=
    funext₂ fun y x => add_comm _ _
  show P fun y => blendCoefficient J (A y) B w
  exact h4 ▸ h3 Finset.univ

/-- The coefficients of blends depend continuously on the structures and the weights. -/
private theorem isWithin_blendCoefficient (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    {J' A' : EndoField E X} {B' : ι → EndoField E X} {w' : ι → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hη' : η ≤ 1 / 4) (h0 : ∀ a, 0 ≤ w' a) (h1 : ∑ a, w' a ≤ 1) (hw : ∀ a, |w' a - w a| ≤ η)
    (hA : IsWithin σ J (1 / 4) x (A x) (J x)) (hB : ∀ a, IsWithin σ J (1 / 4) x (B a x) (J x))
    (hJ' : IsWithin σ J η x (J' x) (J x)) (hA' : IsWithin σ J η x (A' x) (A x))
    (hB' : ∀ a, IsWithin σ J η x (B' a x) (B a x)) :
    IsWithin σ J ((2 + (Fintype.card ι + 1) ^ 2) * η) x (blendCoefficient J' A' B' w' x)
      (blendCoefficient J A B w x) := by
  refine (isWithin_iff_structureNorm hσ (by positivity)).2 fun v => ?_
  have h2 (b : Option ι) (v : E) : structureNorm hσ x ((b.elim (A x) (B · x) - J x) v) ≤
      1 / 4 * structureNorm hσ x v := by
    obtain _ | a := b
    exacts [(isWithin_iff_structureNorm hσ (by norm_num)).1 hA v,
      (isWithin_iff_structureNorm hσ (by norm_num)).1 (hB a) v]
  have h3 (b : Option ι) (v : E) : structureNorm hσ x ((b.elim (A' x) (B' · x) -
      b.elim (A x) (B · x)) v) ≤ η * structureNorm hσ x v := by
    obtain _ | a := b
    exacts [(isWithin_iff_structureNorm hσ hη).1 hA' v,
      (isWithin_iff_structureNorm hσ hη).1 (hB' a) v]
  have hp (v : E) := eq_zero_of_structureNorm_eq_zero hσ (x := x) (v := v)
  rw [blendCoefficient_eq, blendCoefficient_eq]
  refine (sum_smul_sub_apply_le (p := structureNorm hσ x) (c := structureNorm hσ x v)
    (d := 2 * η * structureNorm hσ x v) (η := (Fintype.card ι + 1) * η) ?_ ?_ (fun b => ?_)
    (fun b => coefficient_sub_le (structureNorm_apply hσ hJ) hp hη hη' (h2 b)
      ((isWithin_iff_structureNorm hσ hη).1 hJ') (h3 b) v) ?_).trans_eq ?_
  · rintro (_ | a)
    exacts [sub_nonneg.2 h1, h0 a]
  · rw [Fintype.sum_option]
    exact sub_add_cancel _ _
  · have h4 := mul_coefficient_le (structureNorm_apply hσ hJ) hp (by norm_num) (h2 b) v
    have h5 := apply_nonneg (structureNorm hσ x) v
    linarith
  · rintro (_ | a)
    · have h4 : (1 - ∑ a, w' a) - (1 - ∑ a, w a) = -∑ a, (w' a - w a) := by
        rw [Finset.sum_sub_distrib]
        ring
      show |(1 - ∑ a, w' a) - (1 - ∑ a, w a)| ≤ _
      rw [h4, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _
        fun a _ => hw a).trans ?_)
      rw [nsmul_eq_mul, Finset.card_univ]
      nlinarith
    · exact (hw a).trans (le_mul_of_one_le_left hη (by simp))
  · rw [Fintype.card_option]
    push_cast
    ring

/-! ### Families -/

variable {T : Type} [TopologicalSpace T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : T → EndoField E X} {L : Set X}

variable (σ J J₀ L) in
/-- **Structures that depend on the map**: almost complex structures `F t v` of `X`, within `ε` of
`J t`, and equal to `J₀ t` near `L` and outside of `O`. -/
structure IsMapField (O : Set X) (ε : ℝ) (F : T → BareMap L → EndoField E X) : Prop where
  isAlmostComplexStructure : ∀ t v, IsAlmostComplexStructure (F t v)
  exists_support : ∃ K, IsClosed K ∧ Disjoint K L ∧ ∀ t v, ∀ x ∉ K, F t v x = J₀ t x
  eq_of_notMem : ∀ t v, ∀ x ∉ O, F t v x = J₀ t x
  isWithin : ∀ t v x, IsWithin (σ t) (J t) ε x (F t v x) (J t x)
  continuity : ∀ t (v : BareMap L) P K, IsCompact K → ∀ ε > 0,
    ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) v P, ∀ x ∈ K,
      IsWithin (σ t) (J t) ε x (F q.1 q.2.1 x) (F t v x)

/-- **Weights** `χ` of the branches of `Λ` that depend continuously on the map, in the same order as
the branches. -/
def Family.IsWeight (Λ : Family σ J J₀ L) (χ : ι → T → BareMap L → Fin Λ.number → ℝ) : Prop :=
  ∀ t (v : BareMap L) (P : Finset v.carrier) O, IsOpen O → ↑P ⊆ O → ∀ K, IsCompact K → ∀ ε > 0,
    ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) v P, ∃ τ : Equiv.Perm (Fin Λ.number), ∀ k,
      (∀ a, |χ a q.1 q.2.1 (τ k) - χ a t v k| ≤ ε) ∧ ∀ p ∉ O, ∀ x ∈ K,
        IsWithin (σ t) (J t) ε x (Λ.branch q.1 q.2.1 (τ k) (q.2.2 p) x) (Λ.branch t v k p x)

/-- **The family** `Λ`, blended with the structures `F a` with the weights `χ a`. -/
def Family.blend (Λ : Family σ J J₀ L) (hJ : ∀ t, IsAlmostComplexStructure (J t))
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hJ' : ∀ t, ∀ K, IsCompact K → ∀ ε > 0, ∀ᶠ s in 𝓝 t, ∀ x ∈ K,
      IsWithin (σ t) (J t) ε x (J s x) (J t x)) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 4)
    (hΛ : Λ.IsSmall δ) {O : Set X} {F : ι → T → BareMap L → EndoField E X}
    (hF : ∀ a, IsMapField σ J J₀ L O δ (F a)) {χ : ι → T → BareMap L → Fin Λ.number → ℝ}
    (hχ : Λ.IsWeight χ) (h0 : ∀ a t v k, 0 ≤ χ a t v k) (h1 : ∀ t v k, ∑ a, χ a t v k ≤ 1) :
    Family σ J J₀ L where
  number := Λ.number
  number_pos := Λ.number_pos
  branch t v k p := blended (J t) (Λ.branch t v k p) (fun a => F a t v) fun a => χ a t v k
  comp_self t v k p x := conjugateStructure_mul_self (E := E)
    (isUnit_one_add_blendCoefficient (hJ t) hδ hδ' (h0 · t v k) (h1 t v k) (hΛ t v k p x)
      (fun a => (hF a).isWithin t v x) (hσ t)) ((hJ t).comp_self x)
  contMDiff t v k q := by
    have := FiniteDimensional.complete ℝ E
    have h2 {C : EndoField E X} (hC : IsWithin (σ t) (J t) δ q.2 (C q.2) (J t q.2)) :=
      isUnit_structureAt_add (hJ t) (hσ t) hδ hδ' hC
    refine StatementNotions.OpenModuli.contMDiffAt_of_conj (Φ := conjugateStructure)
      conjugateStructure_conj (fun T => contDiffAt_conjugateStructure ?_)
      (((hJ t).contMDiff q.2).comp q contMDiffAt_snd)
      (contMDiffAt_blendCoefficient (hJ t) (Λ.contMDiff t v k q) (h2 (hΛ t v k q.1 q.2))
        (fun a => (hF a).isAlmostComplexStructure t v) (fun a => h2 ((hF a).isWithin t v q.2))
        fun a => χ a t v k)
    have h3 := (MulEquiv.isUnit_map T.conjContinuousAlgEquiv).2
      (isUnit_one_add_blendCoefficient (hJ t) hδ hδ' (h0 · t v k) (h1 t v k) (hΛ t v k q.1 q.2)
        (fun a => (hF a).isWithin t v q.2) (hσ t))
    rwa [map_add, map_one] at h3
  exists_support := by
    obtain ⟨K, hK, hKL, h⟩ := Λ.exists_support
    choose K' hK' hKL' h' using fun a => (hF a).exists_support
    refine ⟨K ∪ ⋃ a, K' a, hK.union (isClosed_iUnion_of_finite hK'), disjoint_union_left.2 ⟨hKL,
      disjoint_iUnion_left.2 hKL'⟩, fun t v k p x hx => ?_⟩
    rw [mem_union, mem_iUnion, not_or, not_exists] at hx
    have h2 := h t v k p x hx.1
    exact blended_eq (hJ t) (hσ t) hδ hδ' (h2 ▸ hΛ t v k p x) (h2 ▸ Λ.comp_self t v k p x) (.inl h2)
      fun a => .inl (h' a t v x (hx.2 a))
  continuity t v P O hO hPO K hK ε hε := by
    have h2 {x : X} {C : EndoField E X} (hC : IsWithin (σ t) (J t) δ x (C x) (J t x)) :=
      isUnit_structureAt_add (hJ t) (hσ t) hδ hδ' hC
    have h3 := eventually_all.2 fun k => eventually_forall_isWithin_conjugateStructure (hJ t) (hσ t)
      (A := fun _ => J t) (B := fun p => blendCoefficient (J t) (Λ.branch t v k p)
        (fun a => F a t v) fun a => χ a t v k) (hO.isClosed_compl.isCompact.prod hK)
      (fun q _ => ((hJ t).contMDiff q.2).comp q contMDiffAt_snd)
      (fun q _ => contMDiffAt_blendCoefficient (hJ t) (Λ.contMDiff t v k q) (h2 (hΛ t v k q.1 q.2))
        (fun a => (hF a).isAlmostComplexStructure t v) (fun a => h2 ((hF a).isWithin t v q.2))
        fun a => χ a t v k)
      (fun q _ => isUnit_one_add_blendCoefficient (hJ t) hδ hδ' (h0 · t v k) (h1 t v k)
        (hΛ t v k q.1 q.2) (fun a => (hF a).isWithin t v q.2) (hσ t)) hε
    obtain ⟨ε', h3, hε'⟩ := (h3.and self_mem_nhdsWithin).exists
    obtain ⟨η, hη, hη', hηε⟩ : ∃ η > 0, η ≤ 1 / 4 ∧ (2 + (Fintype.card ι + 1) ^ 2) * η ≤ ε' := by
      have h4 : 0 < (2 + (Fintype.card ι + 1) ^ 2 : ℝ) := by positivity
      exact ⟨min (1 / 4) (ε' / (2 + (Fintype.card ι + 1) ^ 2)),
        lt_min (by norm_num) (div_pos hε' h4), min_le_left _ _,
        (le_div_iff₀' h4).1 (min_le_right _ _)⟩
    filter_upwards [hχ t v P O hO hPO K hK η hη, eventually_all.2 fun a => (hF a).continuity t v P K
      hK η hη, tendsto_fst.eventually (hJ' t K hK η hη)] with q ⟨τ, hτ⟩ hFq hJq
    have h4 (k p x) := isUnit_one_add_blendCoefficient (hJ q.1) hδ hδ' (h0 · q.1 q.2.1 k)
      (h1 _ _ k) (hΛ q.1 q.2.1 k p x) (fun a => (hF a).isWithin q.1 q.2.1 x) (hσ q.1)
    refine ⟨τ, fun k p hp x hx => h3 k (p, x) ⟨hp, hx⟩ _ _ (h4 (τ k) (q.2.2 p) x)
      (isWithin_mono (hσ t) hη.le (hηε.trans' ?_) (hJq x hx))
      (isWithin_mono (hσ t) (by positivity) hηε (isWithin_blendCoefficient (hJ t) (hσ t) hη.le hη'
        (h0 · _ _ _) (h1 _ _ _) (hτ k).1 (isWithin_mono (hσ t) hδ hδ' (hΛ t v k p x))
        (fun a => isWithin_mono (hσ t) hδ hδ' ((hF a).isWithin t v x)) (hJq x hx)
        ((hτ k).2 p hp x hx) fun a => hFq a x hx))⟩
    nlinarith [sq_nonneg (Fintype.card ι + 1 : ℝ)]

/-- Blends of small families are small. -/
theorem Family.isSmall_blend (Λ : Family σ J J₀ L) (hJ : ∀ t, IsAlmostComplexStructure (J t))
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hJ' : ∀ t, ∀ K, IsCompact K → ∀ ε > 0, ∀ᶠ s in 𝓝 t, ∀ x ∈ K,
      IsWithin (σ t) (J t) ε x (J s x) (J t x)) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 4)
    (hΛ : Λ.IsSmall δ) {O : Set X} {F : ι → T → BareMap L → EndoField E X}
    (hF : ∀ a, IsMapField σ J J₀ L O δ (F a)) {χ : ι → T → BareMap L → Fin Λ.number → ℝ}
    (hχ : Λ.IsWeight χ) (h0 : ∀ a t v k, 0 ≤ χ a t v k) (h1 : ∀ t v k, ∑ a, χ a t v k ≤ 1) :
    (Λ.blend hJ hσ hJ' hδ hδ' hΛ hF hχ h0 h1).IsSmall (2 * δ) := fun t v k p x =>
  isWithin_blended (hJ t) hδ hδ' (h0 · t v k) (h1 t v k) (hΛ t v k p x)
    (fun a => (hF a).isWithin t v x) (hσ t)

end BareCurves
