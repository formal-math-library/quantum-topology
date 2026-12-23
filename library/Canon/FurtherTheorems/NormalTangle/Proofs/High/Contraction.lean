/-
Contractible loops of matrices of positive determinant.
-/
import Canon.Bridge.Proofs.Spin.PlaneRotation
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.RotationClass
import Canon.Lemmas.FieldTheoryResults.FramedCurves.SpinLift

/-!
# Contractible loops of matrices

The fundamental group of the matrices of positive determinant of size at least three has at most two
elements, the full turn and its square.  So a loop is contractible as soon as multiplication with it
does not change the turning of a curve of matrices of the next size.

## Main results

* `FieldTheoryResults.FramedCurves.eq_one_or_eq_rotationClass`
* `FieldTheoryResults.FramedCurves.exists_contraction`
-/

open Set Matrix InnerProductSpace FurtherNotions.SpinReduction

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {n : ℕ}

/-- A loop of matrices of size at least three is contractible or homotopic to a full turn. -/
theorem eq_one_or_eq_rotationClass {i j : Fin n} (hij : i ≠ j) (hn : 3 ≤ n)
    (g : FundamentalGroup ↥(DetPos (Fin n)) 1) : g = 1 ∨ g = rotationClass i j hij := by
  set r := rotationClass i j hij
  have hall : ∀ (a b : Fin n) (h : a ≠ b), rotationClass a b h = r := fun a b h => by
    obtain ⟨g, hg, hconj⟩ := Matrix.exists_detPos_planeRotation_mul hn h
    obtain ⟨g', hg', hconj'⟩ := Matrix.exists_detPos_planeRotation_mul hn hij
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    exact (HandleCalculus.Wall.rotationClass_eq_of_conj h hne hg hconj).trans
      (HandleCalculus.Wall.rotationClass_eq_of_conj hij hne hg' hconj').symm
  have hrr : r * r = 1 := mul_eq_one_iff_eq_inv.2
    ((hall j i hij.symm).symm.trans (HandleCalculus.Wall.rotationClass_swap hij))
  have hg : g ∈ Subgroup.closure (Set.range fun q : {q : Fin n × Fin n // q.1 ≠ q.2} =>
      rotationClass q.1.1 q.1.2 q.2) := by
    rw [Matrix.DetPos.closure_rotationClass]
    exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx => obtain ⟨q, rfl⟩ := hx; exact Or.inr (hall _ _ q.2)
  | one => exact Or.inl rfl
  | mul x y _ _ hx hy =>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [Or.inl (one_mul 1), Or.inr (one_mul r), Or.inr (mul_one r), Or.inl hrr]
  | inv x _ hx =>
    rcases hx with rfl | rfl
    exacts [Or.inl inv_one, Or.inr (inv_eq_of_mul_eq_one_right hrr)]

/-- **Contractible loops.**  A loop of matrices of size at least three is contractible if the
corresponding block matrices do not change the turning of a curve. -/
theorem exists_contraction (hn : 3 ≤ n) {W : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hW : Continuous W) (hWp : ∀ t, W t ∈ DetPos (Fin (n + 1)))
    {L : ℝ → Matrix (Fin n) (Fin n) ℝ} (hL : Continuous L) (hLp : ∀ t, L t ∈ DetPos (Fin n))
    (h0 : L 0 = 1) (h1 : L 1 = 1) {r : spin (EuclideanSpace ℝ (Fin (n + 1)))}
    (hr : HasTurning W r) (hr' : HasTurning (fun t => W t * succBlock (L t)) r) :
    ∃ H : ℝ × ℝ → Matrix (Fin n) (Fin n) ℝ, Continuous H ∧ (∀ x, H x ∈ DetPos (Fin n)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = L t) ∧ (∀ t, H (1, t) = 1) ∧
        ∀ s, H (s, 0) = 1 ∧ H (s, 1) = 1 := by
  let q : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hq : Continuous q := continuous_projIcc
  have hq0 : q 0 = 0 := projIcc_left _
  have hq1 : q 1 = 1 := projIcc_right _
  let P : Path (1 : ↥(DetPos (Fin n))) 1 := {
    toFun := fun t => ⟨L t, hLp t⟩
    continuous_toFun := (hL.comp continuous_subtype_val).subtype_mk _
    source' := Subtype.ext h0
    target' := Subtype.ext h1 }
  -- a homotopy, extended to the plane
  have key : ∀ {Q : Path (1 : ↥(DetPos (Fin n))) 1} (F : P.Homotopy Q),
      Continuous (fun x : ℝ × ℝ => (F (q x.1, q x.2)).1) ∧
        (∀ t, (F (q 0, q t)).1 = L (q t)) ∧ (∀ t, F (q 1, q t) = Q (q t)) ∧
          ∀ s, F (q s, q 0) = 1 ∧ F (q s, q 1) = 1 := fun {Q} F => by
    refine ⟨continuous_subtype_val.comp (F.continuous.comp (by fun_prop)), fun t => ?_, fun t => ?_,
      fun s => ?_⟩
    · rw [hq0, F.apply_zero]
      rfl
    · rw [hq1, F.apply_one]
      rfl
    · rw [hq0, hq1]
      exact ⟨F.source _, F.target _⟩
  have hij : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  rcases eq_one_or_eq_rotationClass hij hn
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk P)) with h | h
  · obtain ⟨F⟩ : P.Homotopic (Path.refl 1) := Path.Homotopic.Quotient.eq.1
      (congrArg FundamentalGroup.toPath h)
    obtain ⟨hF, hF0, hF1, hFe⟩ := key F
    refine ⟨_, hF, fun x => (F _).2, fun t ht => (hF0 t).trans ?_, fun t => ?_, fun s => ?_⟩
    · exact congrArg (fun u : unitInterval => L u) (projIcc_of_mem _ ht)
    · exact congrArg Subtype.val (hF1 t)
    · exact ⟨congrArg Subtype.val (hFe s).1, congrArg Subtype.val (hFe s).2⟩
  · exfalso
    obtain ⟨F⟩ := Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath h)
    obtain ⟨hF, hF0, hF1, hFe⟩ := key F
    have hclip : ∀ {γ : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}, HasTurning γ r →
        HasTurning (fun t => γ (q t)) r := fun {γ} ⟨δ, hδ, h2, h3⟩ =>
      ⟨fun t => δ (q t), by fun_prop, fun t => h2 _, by simpa [hq0, hq1] using h3⟩
    have h2 : HasTurning (fun t => W (q t) * succBlock (F (q 1, q t)).1) r := by
      have hO : (polar (W (q 0)))ᵀ * polar (W (q 0)) = 1 := (mem_orthogonalGroup_iff' _ ℝ).1
        (mem_specialOrthogonalGroup_iff.1 (polar_mem (hWp _))).1
      refine HasTurning.of_homotopy (H := fun x => W (q x.2) * succBlock (F (q x.1, q x.2)).1)
        (c := polar (W (q 1)) * (polar (W (q 0)))ᵀ)
        ((hW.comp (continuous_subtype_val.comp (hq.comp continuous_snd))).matrix_mul
          (continuous_succBlock.comp hF))
        (fun x => mul_mem_detPos (hWp _) (DetPos.succBlock (F _)).2) (fun s => ?_) (s := 0) ?_ 1
      · simp only [hFe, DetPos.coe_one, Matrix.succBlock_one, Matrix.mul_one, Matrix.mul_assoc, hO]
      · simpa only [hF0] using hclip hr'
    have h3 := (hclip hr).mul_planeRotation (fun t => hWp _)
      (i := (⟨0, by omega⟩ : Fin n).succ) (j := (⟨1, by omega⟩ : Fin n).succ)
        fun h => hij (Fin.succ_injective _ h)
    have h5 := HasTurning.unique ((funext fun t => ?_ : (fun t => W (q t) *
      succBlock (F (q 1, q t)).1) = _) ▸ h2) h3
    · rw [hF1]
      exact congrArg (W (q t) * ·) (DetPos.succBlock_planeRotation _ _ _)
    rw [eq_comm, mul_eq_right, ← map_one (spinSign _)] at h5
    exact absurd (spinSign_injective _ h5) (by decide)

theorem succBlock_mul (A B : Matrix (Fin n) (Fin n) ℝ) :
    succBlock (A * B) = succBlock A * succBlock B := by
  ext r c
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun r => ?_) r <;> refine Fin.cases ?_ (fun c => ?_) c <;>
    simp [Matrix.mul_apply]

/-- A closed curve of matrices of size at least three that does not change the turning of a curve of
the next size can be deformed to the identity matrix, through closed curves, and with the same ends
if it begins there. -/
theorem exists_deformation (hn : 3 ≤ n) {Φ : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hΦ : Continuous Φ) (hΦp : ∀ t, Φ t ∈ DetPos (Fin (n + 1))) {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK : Continuous K) (hKp : ∀ t, K t ∈ DetPos (Fin n)) (h1 : K 1 = K 0)
    (h0 : K 0 = 1 ∨ Φ 1 = Φ 0) {r : spin (EuclideanSpace ℝ (Fin (n + 1)))} (hr : HasTurning Φ r)
    (hr' : HasTurning (fun t => Φ t * succBlock (K t)) r) :
    ∃ J : ℝ × ℝ → Matrix (Fin n) (Fin n) ℝ, Continuous J ∧ (∀ x, J x ∈ DetPos (Fin n)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, J (0, t) = K t) ∧ (∀ t, J (1, t) = 1) ∧
        ∀ s, J (s, 1) = J (s, 0) ∧ (K 0 = 1 → J (s, 0) = 1) := by
  -- the matrices at the beginning can be moved to the identity matrix
  obtain ⟨η, hη, hηp, hη0, hη1, hηc⟩ : ∃ η : ℝ → Matrix (Fin n) (Fin n) ℝ, Continuous η ∧
      (∀ s, η s ∈ DetPos (Fin n)) ∧ η 0 = K 0 ∧ η 1 = 1 ∧ (K 0 = 1 → ∀ s, η s = 1) := by
    by_cases h : K 0 = 1
    · exact ⟨fun _ => 1, continuous_const, fun _ => one_mem_detPos, h.symm, rfl, fun _ _ => rfl⟩
    · obtain ⟨γ, hγ⟩ := joinedIn_detPos_one (hKp 0)
      exact ⟨fun s => γ (projIcc 0 1 zero_le_one s), γ.continuous.comp continuous_projIcc,
        fun s => hγ _, (congrArg γ (projIcc_left _)).trans γ.source,
        (congrArg γ (projIcc_right _)).trans γ.target, fun h' => absurd h' h⟩
  have hu : IsUnit (K 0).det := (ne_of_gt (hKp 0)).isUnit
  have hi : (K 0)⁻¹ ∈ DetPos (Fin n) := by
    show 0 < ((K 0)⁻¹).det
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.2 (hKp 0)
  have hp : ∀ t s, Φ t * succBlock (η s) ∈ DetPos (Fin (n + 1)) := fun t s =>
    mul_mem_detPos (hΦp t) (DetPos.succBlock ⟨η s, hηp s⟩).2
  have h2 : HasTurning (fun t => Φ t * succBlock (K 0)) r := by
    rcases h0 with h0 | h0
    · simpa only [h0, Matrix.succBlock_one, Matrix.mul_one] using hr
    · rw [← hη0]
      refine HasTurning.of_homotopy (H := fun x => Φ x.2 * succBlock (η x.1)) (c := 1)
        ((hΦ.comp continuous_snd).matrix_mul (continuous_succBlock.comp (hη.comp continuous_fst)))
        (fun x => hp x.2 x.1) (fun s => by rw [h0, Matrix.one_mul]) (s := 1) ?_ 0
      simpa only [hη1, Matrix.succBlock_one, Matrix.mul_one] using hr
  obtain ⟨H, hH, hHp, hH0, hH1, hHe⟩ := exists_contraction hn
    (W := fun t => Φ t * succBlock (K 0)) (L := fun t => (K 0)⁻¹ * K t)
    (hΦ.matrix_mul continuous_const) (fun t => hη0 ▸ hp t 0) (continuous_const.matrix_mul hK)
    (fun t => mul_mem_detPos hi (hKp t)) (Matrix.nonsing_inv_mul _ hu)
    (by rw [h1]; exact Matrix.nonsing_inv_mul _ hu) h2 (by
      simpa only [Matrix.mul_assoc, ← succBlock_mul, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
        using hr')
  refine ⟨fun x => η x.1 * H x, (hη.comp continuous_fst).matrix_mul hH,
    fun x => mul_mem_detPos (hηp _) (hHp x), fun t ht => ?_, fun t => ?_,
    fun s => ⟨?_, fun h => ?_⟩⟩
  · show η 0 * H (0, t) = K t
    rw [hη0, hH0 t ht, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
  · show η 1 * H (1, t) = 1
    rw [hη1, hH1, Matrix.one_mul]
  · show η s * H (s, 1) = η s * H (s, 0)
    rw [(hHe s).1, (hHe s).2]
  · show η s * H (s, 0) = 1
    rw [(hHe s).1, hηc h, Matrix.one_mul]

end FieldTheoryResults.FramedCurves
