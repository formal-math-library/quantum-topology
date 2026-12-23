/-
Operators patched from two pieces that live in spaces of their own, with their borders.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GluingFraming
import Canon.Lemmas.InstantonFloer.TransportCompose

/-!
# Bordered operators patched from two pieces

Two pieces in spaces of their own are inserted in and cut out of the spaces of a whole by
partitions of unity.  When these almost commute with the operators and the border of each piece
almost is a block of a border of the whole that the other piece does not see, the bordered whole
is invertible, with a bound that depends only on the pieces, and the border of the whole is a
framing.

## Main definitions

* `FarFloer.Signs.Patching`: the insertions and restrictions.
* `FarFloer.Signs.Patching.IsPatched`: they almost commute with the operators.
* `FarFloer.Signs.Patching.IsBlock`: the border of the first piece almost is a block of the whole.

## Main results

* `FarFloer.Signs.Patching.exists_inverse`: the patched inverse.
* `FarFloer.Signs.Patching.isFraming_append`: the patched framing.
-/

open Set SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open scoped Matrix

noncomputable section

namespace FarFloer.Signs

variable {X X' W Y Y' E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (X X' W Y Y' E) in
/-- Insertions of two pieces in the spaces of a whole and restrictions to them, adding up to the
identity. -/
structure Patching where
  /-- The insertion of the sections of the first piece. -/
  cutW : X →L[ℝ] W
  /-- The insertion of the sections of the second piece. -/
  cutW' : X' →L[ℝ] W
  /-- The restriction to the sections of the first piece. -/
  resW : W →L[ℝ] X
  /-- The restriction to the sections of the second piece. -/
  resW' : W →L[ℝ] X'
  /-- The insertion of the right-hand sides of the first piece. -/
  cutE : Y →L[ℝ] E
  /-- The insertion of the right-hand sides of the second piece. -/
  cutE' : Y' →L[ℝ] E
  /-- The restriction to the right-hand sides of the first piece. -/
  resE : E →L[ℝ] Y
  /-- The restriction to the right-hand sides of the second piece. -/
  resE' : E →L[ℝ] Y'
  sum_W : ∀ w, cutW (resW w) + cutW' (resW' w) = w
  sum_E : ∀ y, cutE (resE y) + cutE' (resE' y) = y

namespace Patching

variable (P : Patching X X' W Y Y' E)

/-- The two pieces exchanged. -/
def swap : Patching X' X W Y' Y E where
  cutW := P.cutW'
  cutW' := P.cutW
  resW := P.resW'
  resW' := P.resW
  cutE := P.cutE'
  cutE' := P.cutE
  resE := P.resE'
  resE' := P.resE
  sum_W w := by rw [add_comm, P.sum_W]
  sum_E y := by rw [add_comm, P.sum_E]

/-- The maps have the bound `c` and commute with the operators up to `η`. -/
structure IsPatched (L : W →L[ℝ] E) (L₁ : X →L[ℝ] Y) (L₂ : X' →L[ℝ] Y') (c η : ℝ) : Prop where
  one_le : 1 ≤ c
  cutW_le : ‖P.cutW‖ ≤ c ∧ ‖P.cutW'‖ ≤ c
  resW_le : ‖P.resW‖ ≤ c ∧ ‖P.resW'‖ ≤ c
  resE_le : ‖P.resE‖ ≤ c ∧ ‖P.resE'‖ ≤ c
  ins : ∀ x, ‖L (P.cutW x) - P.cutE (L₁ x)‖ ≤ η * ‖x‖
  ins' : ∀ x, ‖L (P.cutW' x) - P.cutE' (L₂ x)‖ ≤ η * ‖x‖
  res : ∀ w, ‖P.resE (L w) - L₁ (P.resW w)‖ ≤ η * ‖w‖
  res' : ∀ w, ‖P.resE' (L w) - L₂ (P.resW' w)‖ ≤ η * ‖w‖

/-- Exchanging the pieces keeps this. -/
theorem IsPatched.swap {P : Patching X X' W Y Y' E} {L : W →L[ℝ] E} {L₁ : X →L[ℝ] Y}
    {L₂ : X' →L[ℝ] Y'} {c η : ℝ} (h : P.IsPatched L L₁ L₂ c η) :
    P.swap.IsPatched L L₂ L₁ c η :=
  ⟨h.one_le, h.cutW_le.symm, h.resW_le.symm, h.resE_le.symm, h.ins', h.ins, h.res', h.res⟩

/-- The vectors `eG` and the forms `ℓG` of the whole are those of the first piece up to `δ`, and
the second piece does not see them. -/
structure IsBlock {m n : ℕ} (e : Fin m → Y) (ℓ : Fin n → X →L[ℝ] ℝ) (eG : Fin m → E)
    (ℓG : Fin n → W →L[ℝ] ℝ) (δ : ℝ) : Prop where
  vec_cut : ∀ j, ‖eG j - P.cutE (e j)‖ ≤ δ
  vec_res : ∀ j, ‖P.resE (eG j) - e j‖ ≤ δ
  vec_other : ∀ j, ‖P.resE' (eG j)‖ ≤ δ
  form_cut : ∀ j x, ℓG j (P.cutW x) = ℓ j x
  form_other : ∀ j x, ℓG j (P.cutW' x) = 0
  form_res : ∀ j w, ℓG j w = ℓ j (P.resW w)

/-- A combination of short vectors is short. -/
theorem norm_sum_smul_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
    (p : Fin m → ℝ) (v : Fin m → V) {δ : ℝ} (hv : ∀ j, ‖v j‖ ≤ δ) :
    ‖∑ j, p j • v j‖ ≤ m * δ * ‖p‖ :=
  (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun _ => ‖p‖ * δ) fun j _ => by
    rw [norm_smul]
    exact mul_le_mul (norm_le_pi_norm p j) (hv j) (norm_nonneg _) (norm_nonneg _)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

variable {P} {m m' n n' : ℕ} {e : Fin m → Y} {e' : Fin m' → Y'} {ℓ : Fin n → X →L[ℝ] ℝ}
  {ℓ' : Fin n' → X' →L[ℝ] ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {M' : Matrix (Fin n') (Fin m') ℝ}
  {eG : Fin m → E} {eG' : Fin m' → E} {ℓG : Fin n → W →L[ℝ] ℝ} {ℓG' : Fin n' → W →L[ℝ] ℝ}
  {MG : Matrix (Fin (n + n')) (Fin (m + m')) ℝ} {L : W →L[ℝ] E} {L₁ : X →L[ℝ] Y}
  {L₂ : X' →L[ℝ] Y'} {c η δ : ℝ}

/-- The bordered whole on two blocks of unknowns. -/
theorem bordered_append (hM : ∀ p p', MG *ᵥ Fin.append p p' = Fin.append (M *ᵥ p) (M' *ᵥ p'))
    (w : W) (p : Fin m → ℝ) (p' : Fin m' → ℝ) :
    bordered L (Fin.append eG eG') (Fin.append ℓG ℓG') MG (w, Fin.append p p') =
      (L w + (∑ j, p j • eG j + ∑ j, p' j • eG' j),
        Fin.append (fun i => ℓG i w + (M *ᵥ p) i) fun i => ℓG' i w + (M' *ᵥ p') i) := by
  rw [bordered_apply, hM, Fin.sum_univ_add]
  refine Prod.ext (by simp) (funext fun i => ?_)
  induction i using Fin.addCases <;> simp

/-- On a vector of the first piece the bordered whole is almost the inserted value of the piece. -/
theorem norm_bordered_cut_sub_le (hP : P.IsPatched L L₁ L₂ c η)
    (hb : P.IsBlock e ℓ eG ℓG δ) (hb' : P.swap.IsBlock e' ℓ' eG' ℓG' δ)
    (hM : ∀ p p', MG *ᵥ Fin.append p p' = Fin.append (M *ᵥ p) (M' *ᵥ p'))
    (x : X × (Fin m → ℝ)) :
    ‖bordered L (Fin.append eG eG') (Fin.append ℓG ℓG') MG (P.cutW x.1, Fin.append x.2 0) -
        (P.cutE (bordered L₁ e ℓ M x).1, Fin.append (bordered L₁ e ℓ M x).2 0)‖ ≤
      η * ‖x.1‖ + m * δ * ‖x.2‖ := by
  rw [bordered_append hM, bordered_apply, Prod.mk_sub_mk, Prod.norm_def]
  refine max_le ?_ (le_of_eq_of_le (norm_eq_zero.2 (funext fun i => ?_)) ?_)
  · refine le_of_eq_of_le (congrArg norm (show _ = (L (P.cutW x.1) - P.cutE (L₁ x.1)) +
      ∑ j, x.2 j • (eG j - P.cutE (e j)) by
        simp [map_sum, smul_sub, Finset.sum_sub_distrib]; abel)) ?_
    exact (norm_add_le _ _).trans (add_le_add (hP.ins x.1) (norm_sum_smul_le x.2 _ hb.vec_cut))
  · induction i using Fin.addCases with
    | left i => simp [hb.form_cut]
    | right i => simpa [swap] using hb'.form_other i x.1
  · exact (norm_nonneg _).trans ((norm_add_le _ _).trans
      (add_le_add (hP.ins x.1) (norm_sum_smul_le x.2 _ hb.vec_cut)))

/-- The restriction of the bordered whole to the first piece is almost the bordered piece of the
restriction. -/
theorem norm_res_bordered_sub_le (hP : P.IsPatched L L₁ L₂ c η)
    (hb : P.IsBlock e ℓ eG ℓG δ) (hb' : P.swap.IsBlock e' ℓ' eG' ℓG' δ)
    (hM : ∀ p p', MG *ᵥ Fin.append p p' = Fin.append (M *ᵥ p) (M' *ᵥ p'))
    (w : W) (p : Fin m → ℝ) (p' : Fin m' → ℝ) :
    ‖(P.resE (bordered L (Fin.append eG eG') (Fin.append ℓG ℓG') MG (w, Fin.append p p')).1,
        fun i => (bordered L (Fin.append eG eG') (Fin.append ℓG ℓG') MG
          (w, Fin.append p p')).2 (Fin.castAdd n' i)) -
        bordered L₁ e ℓ M (P.resW w, p)‖ ≤ η * ‖w‖ + (m * δ * ‖p‖ + m' * δ * ‖p'‖) := by
  rw [bordered_append hM, bordered_apply, Prod.mk_sub_mk, Prod.norm_def]
  refine max_le ?_ (le_of_eq_of_le (norm_eq_zero.2 (funext fun i => ?_)) ?_)
  · refine le_of_eq_of_le (congrArg norm (show _ = (P.resE (L w) - L₁ (P.resW w)) +
      (∑ j, p j • (P.resE (eG j) - e j) + ∑ j, p' j • P.resE (eG' j)) by
        simp [map_sum, smul_sub, Finset.sum_sub_distrib]; abel)) ?_
    exact (norm_add_le _ _).trans (add_le_add (hP.res w) ((norm_add_le _ _).trans
      (add_le_add (norm_sum_smul_le p _ hb.vec_res) (norm_sum_smul_le p' _ hb'.vec_other))))
  · simp [← hb.form_res]
  · exact (norm_nonneg _).trans ((norm_add_le _ _).trans (add_le_add (hP.res w)
      ((norm_add_le _ _).trans (add_le_add (norm_sum_smul_le p _ hb.vec_res)
        (norm_sum_smul_le p' _ hb'.vec_other)))))

/-- Two short blocks form a short vector. -/
theorem norm_append_le (p : Fin m → ℝ) (p' : Fin m' → ℝ) {r : ℝ} (hr : 0 ≤ r) (hp : ‖p‖ ≤ r)
    (hp' : ‖p'‖ ≤ r) : ‖Fin.append p p'‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).2 fun i => by
    induction i using Fin.addCases with
    | left i => simpa using (norm_le_pi_norm p i).trans hp
    | right i => simpa using (norm_le_pi_norm p' i).trans hp'

/-- **The patched inverse.** -/
theorem exists_inverse [CompleteSpace W] [CompleteSpace E] (hP : P.IsPatched L L₁ L₂ c η)
    (hb : P.IsBlock e ℓ eG ℓG δ) (hb' : P.swap.IsBlock e' ℓ' eG' ℓG' δ)
    (hM : ∀ p p', MG *ᵥ Fin.append p p' = Fin.append (M *ᵥ p) (M' *ᵥ p'))
    (a : (X × (Fin m → ℝ)) ≃L[ℝ] Y × (Fin n → ℝ))
    (a' : (X' × (Fin m' → ℝ)) ≃L[ℝ] Y' × (Fin n' → ℝ))
    (ha : ∀ x, a x = bordered L₁ e ℓ M x) (ha' : ∀ x, a' x = bordered L₂ e' ℓ' M' x)
    {M₀ : ℝ} (haM : ‖(a.symm : Y × (Fin n → ℝ) →L[ℝ] X × (Fin m → ℝ))‖ ≤ M₀)
    (haM' : ‖(a'.symm : Y' × (Fin n' → ℝ) →L[ℝ] X' × (Fin m' → ℝ))‖ ≤ M₀)
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hsmall : 2 * c * M₀ * (η + (m + m') * δ) ≤ 1 / 2) :
    ∃ A : (W × (Fin (m + m') → ℝ)) ≃L[ℝ] E × (Fin (n + n') → ℝ),
      (∀ x, A x = bordered L (Fin.append eG eG') (Fin.append ℓG ℓG') MG x) ∧
      ‖(A.symm : E × (Fin (n + n') → ℝ) →L[ℝ] W × (Fin (m + m') → ℝ))‖ ≤ 4 * c * c * M₀ := by
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans haM
  have hc : 0 ≤ c := zero_le_one.trans hP.one_le
  set B := bordered L (Fin.append eG eG') (Fin.append ℓG ℓG') MG
  let insW : X × (Fin m → ℝ) →L[ℝ] W × (Fin (m + m') → ℝ) :=
    (P.cutW).prodMap (LinearMap.toContinuousLinearMap
      { toFun := fun p => Fin.append p (0 : Fin m' → ℝ)
        map_add' := fun p q => funext fun i => by induction i using Fin.addCases <;> simp
        map_smul' := fun r p => funext fun i => by induction i using Fin.addCases <;> simp })
  let insW' : X' × (Fin m' → ℝ) →L[ℝ] W × (Fin (m + m') → ℝ) :=
    (P.cutW').prodMap (LinearMap.toContinuousLinearMap
      { toFun := fun p => Fin.append (0 : Fin m → ℝ) p
        map_add' := fun p q => funext fun i => by induction i using Fin.addCases <;> simp
        map_smul' := fun r p => funext fun i => by induction i using Fin.addCases <;> simp })
  let rE : E × (Fin (n + n') → ℝ) →L[ℝ] Y × (Fin n → ℝ) :=
    (P.resE).prodMap (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd n' i))
  let rE' : E × (Fin (n + n') → ℝ) →L[ℝ] Y' × (Fin n' → ℝ) :=
    (P.resE').prodMap (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd n i))
  have hinsW : ‖insW‖ ≤ c ∧ ‖insW'‖ ≤ c := by
    refine ⟨ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_,
      ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_⟩ <;>
      refine (Prod.norm_def _).trans_le (max_le ?_ ?_)
    · exact (P.cutW.le_of_opNorm_le hP.cutW_le.1 _).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le x) hc)
    · exact norm_append_le _ _ (by positivity)
        ((norm_snd_le x).trans (le_mul_of_one_le_left (norm_nonneg _) hP.one_le))
        (by simpa using mul_nonneg hc (norm_nonneg x))
    · exact (P.cutW'.le_of_opNorm_le hP.cutW_le.2 _).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le x) hc)
    · exact norm_append_le _ _ (by positivity) (by simpa using mul_nonneg hc (norm_nonneg x))
        ((norm_snd_le x).trans (le_mul_of_one_le_left (norm_nonneg _) hP.one_le))
  have hrE : ‖rE‖ ≤ c ∧ ‖rE'‖ ≤ c := by
    refine ⟨ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_,
      ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_⟩ <;>
      refine (Prod.norm_def _).trans_le (max_le ?_ ((pi_norm_le_iff_of_nonneg
        (mul_nonneg hc (norm_nonneg _))).2 fun i => ?_))
    · exact (P.resE.le_of_opNorm_le hP.resE_le.1 _).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le x) hc)
    · exact ((norm_le_pi_norm x.2 (Fin.castAdd n' i)).trans (norm_snd_le x)).trans
        (le_mul_of_one_le_left (norm_nonneg _) hP.one_le)
    · exact (P.resE'.le_of_opNorm_le hP.resE_le.2 _).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le x) hc)
    · exact ((norm_le_pi_norm x.2 (Fin.natAdd n i)).trans (norm_snd_le x)).trans
        (le_mul_of_one_le_left (norm_nonneg _) hP.one_le)
  set ε := η + (m + m') * δ with hε
  have hins : ∀ x, ‖B (insW x) - (P.cutE (a x).1, Fin.append (a x).2 0)‖ ≤ ε * ‖x‖ := fun x => by
    rw [ha]
    refine (norm_bordered_cut_sub_le hP hb hb' hM x).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (norm_fst_le x) hη
    have h2 := mul_le_mul_of_nonneg_left (norm_snd_le x) (show 0 ≤ (m : ℝ) * δ by positivity)
    have h3 : 0 ≤ (m' : ℝ) * δ * ‖x‖ := by positivity
    rw [hε]; linarith
  have hins' : ∀ x, ‖B (insW' x) - (P.cutE' (a' x).1, Fin.append 0 (a' x).2)‖ ≤ ε * ‖x‖ := by
    intro x
    have hbound : ‖L (P.cutW' x.1) - P.cutE' (L₂ x.1) +
        ∑ j, x.2 j • (eG' j - P.cutE' (e' j))‖ ≤ ε * ‖x‖ := by
      refine (norm_add_le _ _).trans ((add_le_add (hP.ins' x.1)
        (norm_sum_smul_le x.2 _ hb'.vec_cut)).trans ?_)
      have h1 := mul_le_mul_of_nonneg_left (norm_fst_le x) hη
      have h2 := mul_le_mul_of_nonneg_left (norm_snd_le x) (show 0 ≤ (m' : ℝ) * δ by positivity)
      have h3 : 0 ≤ (m : ℝ) * δ * ‖x‖ := by positivity
      rw [hε]; linarith
    show ‖bordered L _ _ MG (P.cutW' x.1, Fin.append 0 x.2) - _‖ ≤ _
    rw [bordered_append hM, ha', bordered_apply, Prod.mk_sub_mk, Prod.norm_def]
    refine max_le (le_of_eq_of_le (congrArg norm ?_) hbound) (le_of_eq_of_le
      (norm_eq_zero.2 (funext fun i => ?_)) ((norm_nonneg _).trans hbound))
    · simp [map_sum, smul_sub, Finset.sum_sub_distrib]; abel
    · induction i using Fin.addCases with
      | left i => simpa using hb.form_other i x.1
      | right i => simpa [swap] using sub_eq_zero.2 (hb'.form_cut i x.1)
  have hres : ∀ x, ‖rE (B x) - a (P.resW x.1, fun j => x.2 (Fin.castAdd m' j))‖ ≤ ε * ‖x‖ := by
    rintro ⟨w, q⟩
    obtain ⟨p, p', rfl⟩ : ∃ p p', q = Fin.append p p' :=
      ⟨_, _, (Fin.append_castAdd_natAdd (f := q)).symm⟩
    simp only [Fin.append_left]
    rw [ha]
    refine (norm_res_bordered_sub_le hP hb hb' hM w p p').trans ?_
    have hw := norm_fst_le (w, Fin.append p p')
    have hp : ‖p‖ ≤ ‖(w, Fin.append p p')‖ :=
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
        simpa using norm_le_pi_norm (Fin.append p p') (Fin.castAdd m' i)).trans
        (norm_snd_le (w, Fin.append p p'))
    have hp' : ‖p'‖ ≤ ‖(w, Fin.append p p')‖ :=
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
        simpa using norm_le_pi_norm (Fin.append p p') (Fin.natAdd m i)).trans
        (norm_snd_le (w, Fin.append p p'))
    have h1 := mul_le_mul_of_nonneg_left hw hη
    have h2 := mul_le_mul_of_nonneg_left hp (show 0 ≤ (m : ℝ) * δ by positivity)
    have h3 := mul_le_mul_of_nonneg_left hp' (show 0 ≤ (m' : ℝ) * δ by positivity)
    rw [hε]; linarith
  have hres' : ∀ x, ‖rE' (B x) - a' (P.resW' x.1, fun j => x.2 (Fin.natAdd m j))‖ ≤ ε * ‖x‖ := by
    rintro ⟨w, q⟩
    obtain ⟨p, p', rfl⟩ : ∃ p p', q = Fin.append p p' :=
      ⟨_, _, (Fin.append_castAdd_natAdd (f := q)).symm⟩
    simp only [Fin.append_right]
    have hbound : ‖P.resE' (L w) - L₂ (P.resW' w) +
        (∑ j, p' j • (P.resE' (eG' j) - e' j) + ∑ j, p j • P.resE' (eG j))‖ ≤
          ε * ‖(w, Fin.append p p')‖ := by
      refine (norm_add_le _ _).trans ((add_le_add (hP.res' w) ((norm_add_le _ _).trans
        (add_le_add (norm_sum_smul_le p' _ hb'.vec_res)
          (norm_sum_smul_le p _ hb.vec_other)))).trans ?_)
      have hp : ‖p‖ ≤ ‖Fin.append p p'‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
        simpa using norm_le_pi_norm (Fin.append p p') (Fin.castAdd m' i)
      have hp' : ‖p'‖ ≤ ‖Fin.append p p'‖ := (pi_norm_le_iff_of_nonneg
        (norm_nonneg _)).2 fun i => by
        simpa using norm_le_pi_norm (Fin.append p p') (Fin.natAdd m i)
      have h1 := mul_le_mul_of_nonneg_left (norm_fst_le (w, Fin.append p p')) hη
      have h2 := mul_le_mul_of_nonneg_left (hp.trans (norm_snd_le (w, Fin.append p p')))
        (show 0 ≤ (m : ℝ) * δ by positivity)
      have h3 := mul_le_mul_of_nonneg_left (hp'.trans (norm_snd_le (w, Fin.append p p')))
        (show 0 ≤ (m' : ℝ) * δ by positivity)
      rw [hε]; linarith
    show ‖(P.resE' (bordered L (Fin.append eG eG') (Fin.append ℓG ℓG') MG (w, Fin.append p p')).1,
      fun i =>
        (bordered L (Fin.append eG eG') (Fin.append ℓG ℓG') MG (w, Fin.append p p')).2
          (Fin.natAdd n i)) - _‖ ≤ _
    rw [bordered_append hM, ha', bordered_apply, Prod.mk_sub_mk, Prod.norm_def]
    refine max_le (le_of_eq_of_le (congrArg norm ?_) hbound) (le_of_eq_of_le
      (norm_eq_zero.2 (funext fun i => ?_)) ((norm_nonneg _).trans hbound))
    · simp [map_sum, smul_sub, Finset.sum_sub_distrib]; abel
    · simp [hb'.form_res, swap]
  -- the approximate inverse
  set Q : E × (Fin (n + n') → ℝ) →L[ℝ] W × (Fin (m + m') → ℝ) :=
    insW.comp ((a.symm : _ →L[ℝ] _).comp rE) + insW'.comp ((a'.symm : _ →L[ℝ] _).comp rE')
  have hsplit : ∀ x, insW (P.resW x.1, fun j => x.2 (Fin.castAdd m' j)) +
      insW' (P.resW' x.1, fun j => x.2 (Fin.natAdd m j)) = x := fun x =>
    Prod.ext (P.sum_W x.1) (funext fun i => by
      induction i using Fin.addCases <;> simp [insW, insW'])
  have hsplitE : ∀ (u : Y × (Fin n → ℝ)) (v : Y' × (Fin n' → ℝ)) (y : E × (Fin (n + n') → ℝ)),
      u = rE y → v = rE' y → (P.cutE u.1, Fin.append u.2 0) +
        (P.cutE' v.1, Fin.append (0 : Fin n → ℝ) v.2) = y := fun u v y hu hv => by
    subst hu hv
    exact Prod.ext (P.sum_E y.1) (funext fun i => by
      induction i using Fin.addCases <;> simp [rE, rE'])
  have hQn : ‖Q‖ ≤ 2 * c * c * M₀ := by
    refine (norm_add_le _ _).trans (le_of_le_of_eq (add_le_add
      ((insW.opNorm_comp_le _).trans (mul_le_mul hinsW.1
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul haM hrE.1 (norm_nonneg _) hM₀)) (norm_nonneg _) hc))
      ((insW'.opNorm_comp_le _).trans (mul_le_mul hinsW.2
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul haM' hrE.2 (norm_nonneg _) hM₀)) (norm_nonneg _) hc))) (by ring))
  have hsym : ∀ y, ‖a.symm y‖ ≤ M₀ * ‖y‖ := fun y =>
    ContinuousLinearMap.le_of_opNorm_le _ haM y
  have hsym' : ∀ y, ‖a'.symm y‖ ≤ M₀ * ‖y‖ := fun y =>
    ContinuousLinearMap.le_of_opNorm_le _ haM' y
  have hε0 : 0 ≤ ε := by positivity
  obtain ⟨A, hA, hAn⟩ := GLUB.exists_inverse_of_norm_comp_sub_id B Q
    (by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
      have e1 : (Q.comp B - ContinuousLinearMap.id ℝ (W × (Fin (m + m') → ℝ))) x =
          insW (a.symm (rE (B x) - a (P.resW x.1, fun j => x.2 (Fin.castAdd m' j)))) +
            insW' (a'.symm (rE' (B x) - a' (P.resW' x.1, fun j => x.2 (Fin.natAdd m j)))) := by
        simp only [map_sub, ContinuousLinearEquiv.symm_apply_apply]
        conv_lhs => simp only [sub_apply, ContinuousLinearMap.id_apply]
        conv_rhs => rw [sub_add_sub_comm, hsplit x]
        rfl
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      have k1 := (insW.le_of_opNorm_le hinsW.1 _).trans (mul_le_mul_of_nonneg_left
        ((hsym _).trans (mul_le_mul_of_nonneg_left (hres x) hM₀)) hc)
      have k2 := (insW'.le_of_opNorm_le hinsW.2 _).trans (mul_le_mul_of_nonneg_left
        ((hsym' _).trans (mul_le_mul_of_nonneg_left (hres' x) hM₀)) hc)
      have := mul_le_mul_of_nonneg_right hsmall (norm_nonneg x)
      nlinarith)
    (by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
      set u := a.symm (rE y)
      set v := a'.symm (rE' y)
      have e1 : (B.comp Q - ContinuousLinearMap.id ℝ (E × (Fin (n + n') → ℝ))) y =
          (B (insW u) - (P.cutE (a u).1, Fin.append (a u).2 0)) +
            (B (insW' v) - (P.cutE' (a' v).1, Fin.append 0 (a' v).2)) := by
        conv_rhs => rw [sub_add_sub_comm, hsplitE (a u) (a' v) y (a.apply_symm_apply _)
          (a'.apply_symm_apply _)]
        show B (insW u + insW' v) - y = _
        rw [map_add]
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      have k1 := (hins u).trans (mul_le_mul_of_nonneg_left ((hsym _).trans
        (mul_le_mul_of_nonneg_left (rE.le_of_opNorm_le hrE.1 y) hM₀)) hε0)
      have k2 := (hins' v).trans (mul_le_mul_of_nonneg_left ((hsym' _).trans
        (mul_le_mul_of_nonneg_left (rE'.le_of_opNorm_le hrE.2 y) hM₀)) hε0)
      have := mul_le_mul_of_nonneg_right hsmall (norm_nonneg y)
      nlinarith)
  exact ⟨A, fun x => congrArg (fun f => f x) hA, hAn.trans (by linarith [hQn])⟩

end Patching

/-- The matrix of an appended border is block diagonal. -/
theorem append_mulVec {U T : Type*} (b b' : Border U T) (p : Fin b.m → ℝ) (p' : Fin b'.m → ℝ) :
    ∃ (hm : (b.append b').m = b.m + b'.m) (hn : (b.append b').n = b.n + b'.n),
      (b.append b').M *ᵥ (fun j => Fin.append p p' (Fin.cast hm j)) =
        fun i => Fin.append (b.M *ᵥ p) (b'.M *ᵥ p') (Fin.cast hn i) := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', ψ', Q', M'⟩ := b'
  refine ⟨rfl, rfl, ?_⟩
  show (Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j)
    (fun i₂ => Fin.addCases 0 (M' i₂) j) i : Matrix (Fin (n + n')) (Fin (m + m')) ℝ) *ᵥ
      Fin.append p p' = Fin.append (M *ᵥ p) (M' *ᵥ p')
  funext i
  induction i using Fin.addCases <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add]

namespace Patching

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {P : Patching X X' W Y Y' E}
  {L : W →L[ℝ] E} {L₁ : X →L[ℝ] Y} {L₂ : X' →L[ℝ] Y'} {c η δ : ℝ}

/-- **The patched framing.** A border of two blocks that almost are framed borders of the pieces
frames the whole, and the bordered whole is invertible with a bound from the pieces. -/
theorem isFraming_append [CompleteSpace W] [CompleteSpace E] (R : Realisation U0 T0 Q0 W E)
    {D : U → T} (hR : R.Realises D L) (hL : L.IsFredholm) (hP : P.IsPatched L L₁ L₂ c η)
    (g g' : Border U T) (hψ : ∀ j, g.ψ j ∈ T0) (hψ' : ∀ j, g'.ψ j ∈ T0)
    (hQ : ∀ i, (fun u => g.Q u i) ∈ Q0) (hQ' : ∀ i, (fun u => g'.Q u i) ∈ Q0)
    {ℓG : Fin g.n → W →L[ℝ] ℝ} {ℓG' : Fin g'.n → W →L[ℝ] ℝ}
    (hℓ : ∀ i, ∀ u : U0, g.Q u i = ℓG i (R.emb u))
    (hℓ' : ∀ i, ∀ u : U0, g'.Q u i = ℓG' i (R.emb u))
    {e : Fin g.m → Y} {ℓ : Fin g.n → X →L[ℝ] ℝ} {e' : Fin g'.m → Y'}
    {ℓ' : Fin g'.n → X' →L[ℝ] ℝ}
    (hb : P.IsBlock e ℓ (fun j => R.tgt ⟨g.ψ j, hψ j⟩) ℓG δ)
    (hb' : P.swap.IsBlock e' ℓ' (fun j => R.tgt ⟨g'.ψ j, hψ' j⟩) ℓG' δ)
    (a : (X × (Fin g.m → ℝ)) ≃L[ℝ] Y × (Fin g.n → ℝ))
    (a' : (X' × (Fin g'.m → ℝ)) ≃L[ℝ] Y' × (Fin g'.n → ℝ))
    (ha : ∀ x, a x = bordered L₁ e ℓ g.M x) (ha' : ∀ x, a' x = bordered L₂ e' ℓ' g'.M x)
    {M₀ : ℝ} (haM : ‖(a.symm : Y × (Fin g.n → ℝ) →L[ℝ] X × (Fin g.m → ℝ))‖ ≤ M₀)
    (haM' : ‖(a'.symm : Y' × (Fin g'.n → ℝ) →L[ℝ] X' × (Fin g'.m → ℝ))‖ ≤ M₀)
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hsmall : 2 * c * M₀ * (η + (g.m + g'.m) * δ) ≤ 1 / 2) :
    (g.append g').IsFraming D U0 T0 Q0 := by
  obtain ⟨m, n, ψ, Q, M⟩ := g
  obtain ⟨m', n', ψ', Q', M'⟩ := g'
  set G : Border U T := Border.append ⟨m, n, ψ, Q, M⟩ ⟨m', n', ψ', Q', M'⟩ with hG
  obtain ⟨A, hA, -⟩ := exists_inverse (MG := G.M) hP hb hb' (fun p p' => by
    obtain ⟨_, _, h⟩ := append_mulVec (⟨m, n, ψ, Q, M⟩ : Border U T) ⟨m', n', ψ', Q', M'⟩ p p'
    exact h) a a' ha ha' haM haM' hη hδ hsmall
  have hψG : ∀ j : Fin (m + m'), Fin.append ψ ψ' j ∈ T0 := fun j => by
    induction j using Fin.addCases with
    | left j => simpa [Border.ψ, Border.Q] using hψ j
    | right j => simpa [Border.ψ, Border.Q] using hψ' j
  have hQG : ∀ i : Fin (n + n'), (fun u => Fin.append (Q u) (Q' u) i) ∈ Q0 := fun i => by
    induction i using Fin.addCases with
    | left i => simpa [Border.ψ, Border.Q] using hQ i
    | right i => simpa [Border.ψ, Border.Q] using hQ' i
  refine (R.isFraming_iff hR hL G hψG hQG (Fin.append ℓG ℓG') fun i u => ?_).2 ?_
  · show Fin.append (Q (u : U)) (Q' (u : U)) i = _
    induction i using Fin.addCases with
    | left i => simpa [Border.ψ, Border.Q] using hℓ i u
    | right i => simpa [Border.ψ, Border.Q] using hℓ' i u
  · have e : (fun j : Fin (m + m') => R.tgt ⟨Fin.append ψ ψ' j, hψG j⟩) =
        Fin.append (fun j => R.tgt ⟨ψ j, hψ j⟩) fun j => R.tgt ⟨ψ' j, hψ' j⟩ := funext fun j => by
      induction j using Fin.addCases with
      | left j => simp
      | right j => simp
    have hfun : (⇑A : W × (Fin (m + m') → ℝ) → E × (Fin (n + n') → ℝ)) =
        bordered L (fun j => R.tgt ⟨Fin.append ψ ψ' j, hψG j⟩) (Fin.append ℓG ℓG') G.M :=
      funext fun x => by rw [e]; exact hA x
    exact hfun ▸ A.bijective

end Patching

end FarFloer.Signs
