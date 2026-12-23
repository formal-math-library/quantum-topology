import Canon.CobordismGeneral.FramedFunctions.Proofs.Adapted
import Canon.Lemmas.CobordismGeneral.FramedFunctions.TieCalculus

/-!
# Two ways into position

If the first level is in position and, as long as the first coordinate vector stays in the kernel
of the blocks, the other coordinates of these are positive, then the blocks are in position up to
the first nondegenerate one, or all of them.  And adapted data become data in position when the
cubic term gains a large multiple of the label times the squared length of the Hessian on the
vector, as it does in coordinates bent by a second order term; one multiple serves a compact set
of data.

## Main definitions

* `CobordismGeneral.FramedFunctions.HasPositiveComplement`: the hypothesis on the other
  coordinates.

## Main results

* `CobordismGeneral.FramedFunctions.IsFlagStep.isInPosition_or_exists_regular`: the first.
* `CobordismGeneral.FramedFunctions.exists_tie_isInPosition`: the second.
-/

open Set Metric

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n : ℕ} {H : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ}
  {T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ} {ω : (Fin n → ℝ) →L[ℝ] ℝ}

/-- While the vector `e` stays in the kernel of a block, the vectors of the block with the `i`-th
coordinate zero have positive squares. -/
def HasPositiveComplement (H : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (e : Fin n → ℝ)
    (i : Fin n) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ n → (∀ v ∈ flag n j, H e v = 0) →
    ∀ u ∈ flag n j, u i = 0 → u ≠ 0 → 0 < H u u

set_option maxSynthPendingDepth 3 in
/-- **The first nondegenerate block.** With the first level in position and positive complements of
the first coordinate vector while it is in the kernel, all levels are in position, or those up to
some nondegenerate block. -/
theorem IsFlagStep.isInPosition_or_exists_regular (hn : 0 < n) (hsymm : ∀ v z, H v z = H z v)
    (h0 : IsFlagStep H T ω 0) (hpos : HasPositiveComplement H (Pi.single ⟨0, hn⟩ 1) ⟨0, hn⟩) :
    IsInPosition H T ω n ∨ ∃ m, 1 ≤ m ∧ m ≤ n ∧ IsInPosition H T ω m ∧
      ∀ y ∈ flag n m, (∀ v ∈ flag n m, H y v = 0) → y = 0 := by
  set e : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1 with he
  have he1 : e ∈ flag n 1 := fun i hi ↦ Pi.single_eq_of_ne (fun h ↦ by simp [h] at hi) _
  have hene : e ≠ 0 := fun h ↦ by simpa [he] using congrFun h ⟨0, hn⟩
  have he00 : e ⟨0, hn⟩ = 1 := by simp [he]
  have key : ∀ j, j ≤ n → (∃ m, 1 ≤ m ∧ m ≤ n ∧ IsInPosition H T ω m ∧
      ∀ y ∈ flag n m, (∀ v ∈ flag n m, H y v = 0) → y = 0) ∨
        (IsInPosition H T ω j ∧ ∀ v ∈ flag n j, H e v = 0) := by
    intro j
    induction j with
    | zero => exact fun _ ↦ .inr ⟨isInPosition_zero, fun v hv ↦ by
        simp [eq_zero_of_mem_flag_zero hv]⟩
    | succ j ih =>
      intro hj
      refine (ih (by omega)).elim .inl fun ⟨hp, hk⟩ ↦ ?_
      by_cases hk' : ∀ v ∈ flag n (j + 1), H e v = 0
      · refine .inr ⟨isInPosition_succ.2 ⟨hp, ?_⟩, hk'⟩
        have hej : e ∈ flag n (j + 1) := flag_mono (Nat.le_add_left 1 j) he1
        have key : ∀ u, IsPivot H j u → H u u ≤ 0 → u = u ⟨0, hn⟩ • e := by
          intro u hu hle
          by_contra hne
          have hu' : u - u ⟨0, hn⟩ • e ∈ flag n (j + 1) :=
            (flag n (j + 1)).sub_mem hu.1 ((flag n (j + 1)).smul_mem _ hej)
          have := hpos (j + 1) (by omega) hj hk' _ hu' (by simp [he00]) (sub_ne_zero.2 hne)
          simp [hk' u hu.1, hsymm u e, hk' e hej] at this
          linarith
        refine ⟨fun u hu hp' hle ↦ ?_, fun u hu hp' hku ↦ ?_⟩
        · obtain ⟨r, rfl⟩ : ∃ r : ℝ, u = r • e := ⟨_, key u hp' hle⟩
          have hee : H e e ≤ 0 := (hk' e hej).le
          simpa using mul_ne_zero (left_ne_zero_of_smul hu) (h0.1 e hene
            ⟨he1, fun v hv ↦ by simp [eq_zero_of_mem_flag_zero hv]⟩ hee)
        · obtain ⟨r, rfl⟩ : ∃ r : ℝ, u = r • e := ⟨_, key u hp' (hku u hp'.1).le⟩
          refine h0.2 _ hu ⟨(flag n 1).smul_mem r he1, fun v hv ↦ by
            simp [eq_zero_of_mem_flag_zero hv]⟩ fun v hv ↦ ?_
          simp [hk' v (flag_mono (Nat.le_add_left 1 j) hv)]
      · obtain ⟨v, hv, hev⟩ := by simpa only [not_forall] using hk'
        have hvj : v ⟨j, hj⟩ ≠ 0 := fun hv0 ↦ hev (hk v fun i hi ↦ by
          rcases hi.eq_or_lt with h | h
          · rwa [show i = ⟨j, hj⟩ from Fin.ext h.symm]
          · exact hv i h)
        refine .inl ⟨j + 1, by omega, hj, isInPosition_succ.2 ⟨hp, ?_⟩, ?_⟩
        · rcases Nat.eq_zero_or_pos j with rfl | hj0
          · exact h0
          · exact hp.isFlagStep_of_coupled (j := ⟨j, hj⟩) hsymm (w := e)
              (e := (v ⟨j, hj⟩)⁻¹ • v) (flag_mono hj0 he1) hk
              ((flag n (j + 1)).smul_mem _ hv) (by simp [hvj]) (by simpa [hvj] using hev)
        · intro y hy hky
          rcases Nat.eq_zero_or_pos j with rfl | hj0
          · have hy0 : y = y ⟨0, hn⟩ • e := funext fun i ↦ by
              rcases eq_or_ne i ⟨0, hn⟩ with rfl | hi
              · simp [he00]
              · simp [hy i (Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)), he,
                  Pi.single_eq_of_ne hi]
            have := hky v hv
            rw [hy0] at this ⊢
            simp [hev] at this
            simp [this]
          · set f := (v ⟨j, hj⟩)⁻¹ • v
            have hf : f ∈ flag n (j + 1) := (flag n (j + 1)).smul_mem _ hv
            have hef : H e f ≠ 0 := by simpa [f, hvj] using hev
            have hyj := sub_smul_mem_flag (j := ⟨j, hj⟩) hy hf (by simp [f, hvj])
            have h1 : H e (y - y ⟨j, hj⟩ • f) + y ⟨j, hj⟩ * H e f = 0 := by
              rw [← smul_eq_mul, ← map_smul, ← map_add, sub_add_cancel, hsymm e y,
                hky e (flag_mono (Nat.le_add_left 1 j) he1)]
            rw [hk _ hyj, zero_add] at h1
            have hyj0 := (mul_eq_zero.1 h1).resolve_right hef
            have hy' : y ∈ flag n j := by simpa [hyj0] using hyj
            obtain ⟨r, rfl⟩ := hp.exists_smul_eq (flag_mono hj0 he1) hk hene hy'
              fun z hz ↦ hky z (flag_mono j.le_succ hz)
            have hr : r = 0 := by simpa [hef] using hky f hf
            simp [hr]
  exact (key n le_rfl).elim .inr fun h ↦ .inl h.1

set_option maxSynthPendingDepth 3 in
/-- **Ties.** For a compact set of adapted data there is a constant such that with a cubic term
increased by a larger multiple of the label times the squared length of the Hessian the data are
in position. -/
theorem exists_tie_isInPosition {K : Set (FlagJet n)} (hK : IsCompact K)
    (hA : ∀ z ∈ K, IsAdapted z.1 z.2.1 z.2.2) :
    ∃ C₀, 0 ≤ C₀ ∧ ∀ C, C₀ ≤ C → ∀ z ∈ K,
      ∀ T' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ,
        (∀ u, T' u u u = z.2.1 u u u + 3 * C * z.2.2 u * ∑ l, z.1 u (Pi.single l 1) ^ 2) →
          IsInPosition z.1 T' z.2.2 n := by
  let S : Set (FlagJet n × (Fin n → ℝ)) := ⋃ j ∈ Iio n,
    {q | IsPivot q.1.1 j q.2} ∩ {q | ∀ v ∈ flag n (j + 1), q.1.1 q.2 v = 0}
  have hS : IsClosed S := (finite_Iio n).isClosed_biUnion fun j _ ↦
    (isClosed_setOf_isPivot j).inter (by
      simp only [ofPred_forall]
      exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
        isClosed_eq (by fun_prop) continuous_const)
  have hne : ∀ q ∈ (K ×ˢ sphere (0 : Fin n → ℝ) 1) ∩ S, q.1.2.2 q.2 ≠ 0 := by
    rintro ⟨z, u⟩ ⟨⟨hz, hu⟩, hq⟩
    obtain ⟨j, hj, hp, hk⟩ := mem_iUnion₂.1 hq
    exact (hA z hz).1 j hj u (fun h ↦ by simp [h] at hu) hp (hk u hp.1).le
  obtain ⟨C₀, hC₀, hC⟩ := exists_tieConstant (K := (K ×ˢ sphere (0 : Fin n → ℝ) 1) ∩ S)
    ((hK.prod (isCompact_sphere 0 1)).inter_right hS) (w := fun q ↦ q.1.2.2 q.2)
    (T := fun q ↦ q.1.2.1 q.2 q.2 q.2) (s := fun q ↦ ∑ l, q.1.1 q.2 (Pi.single l 1) ^ 2)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun q _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg _) hne fun q hq h0 ↦ by
      rw [mul_comm]
      exact (hA q.1 hq.1.1).2 q.2 (fun h ↦ by simp [h] at hq) (eq_zero_of_sum_sq_eq_zero h0)
  refine ⟨C₀, hC₀, fun C hCC z hz T' hT' j hj ↦ ⟨(hA z hz).1 j hj, fun u hu hp hk ↦ ?_⟩⟩
  have hr : ‖u‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hu)
  have hmem : (z, ‖u‖⁻¹ • u) ∈ (K ×ˢ sphere (0 : Fin n → ℝ) 1) ∩ S :=
    ⟨⟨hz, by simp [norm_smul, hu]⟩, mem_iUnion₂.2 ⟨j, hj, (isPivot_smul_iff hr).2 hp,
      fun v hv ↦ by simp [hk v hv]⟩⟩
  have h := hC C hCC _ hmem
  rw [← hT'] at h
  have e : 0 < (‖u‖⁻¹ ^ 2) ^ 2 * (T' u u u * z.2.2 u) := by
    calc (0 : ℝ) < _ := h
      _ = _ := by simp; ring
  exact (pos_iff_pos_of_mul_pos e).1 (by positivity)

end CobordismGeneral.FramedFunctions
