/-
A diffeomorphism that pushes a compact side above a small height.
-/
import Canon.Lemmas.Port.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageChain
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ScaffoldOver

/-!
# Pushing a side above a small height

The flow of a field along which the height increases at unit speed near the edge pushes a compact
side strictly above any small height and never out of the side.  So a chain of stages in the side
is moved to one above the height, and a map to the circle with a lift on the first stage keeps
one.

## Main definitions

* `Canon.Chartwise.HasPush`

## Main results

* `Canon.Chartwise.IsCompactSide.exists_push`
* `Canon.Chartwise.HasPush.exists_chain`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A diffeomorphism carries the side of `h` strictly above the height `ε`, by a homotopy of the
identity that does not leave the side. -/
def HasPush (h : N → ℝ) (ε : ℝ) : Prop :=
  ∃ (Φ : N ≃ N) (F : ℝ × N → N), ContMDiff (𝓡 3) (𝓡 3) ∞ Φ ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ Φ.symm ∧
    Continuous F ∧ (∀ x, F (0, x) = x) ∧ (∀ x, F (1, x) = Φ x) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 ≤ h x → 0 ≤ h (F (t, x))) ∧ ∀ x, 0 ≤ h x → ε < h (Φ x)

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- A function that increases at unit speed while its value is in `[0, δ]` and starts at a value
that is not negative has passed `c * t` at time `t`, if `c < 1` and `c * t ≤ δ`. -/
private theorem mul_le_of_hasDerivAt_one {u u' : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (u' t) t) {δ : ℝ}
    (hu' : ∀ t, u t ∈ Icc (0 : ℝ) δ → u' t = 1) (h0 : 0 ≤ u 0) {c T : ℝ} (hc0 : 0 ≤ c)
    (hc : c < 1) (hT : 0 ≤ T) (hcT : c * T ≤ δ) : c * T ≤ u T := by
  have hd : ∀ t, HasDerivAt (fun s => -u s) (-u' t) t := fun t => (hu t).neg
  have := image_le_of_deriv_right_lt_deriv_boundary' (f := fun s => -u s) (f' := fun s => -u' s)
    (a := 0) (b := T) (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt) (B := fun s => -(c * s)) (B' := fun _ => -c)
    (by simpa using h0) (by fun_prop)
    (fun t _ => by simpa using (((hasDerivAt_id' t).const_mul c).fun_neg).hasDerivWithinAt)
    (fun t ht he => by
      have he' : u t = c * t := by linarith [show -u t = -(c * t) from he]
      rw [hu' t ⟨he' ▸ mul_nonneg hc0 ht.1,
        he' ▸ (mul_le_mul_of_nonneg_left ht.2.le hc0).trans hcT⟩]
      linarith) (right_mem_Icc.2 hT)
  linarith [show -u T ≤ -(c * T) from this]

/-- A compact side is pushed above every small height. -/
theorem IsCompactSide.exists_push (hh : IsCompactSide h) :
    ∃ δ > (0 : ℝ), ∀ ε, 0 ≤ ε → ε ≤ δ → HasPush h ε := by
  obtain ⟨X, K, V, hX, hK, hX0, hV, hzV, -, hXh⟩ := Port.exists_field_mfderiv_eq_one isOpen_univ
    hh.contMDiff.contMDiffOn hh.isCompact_zeros (subset_univ _) fun x hx => hh.regular x hx
  obtain ⟨δ, hδ, hside⟩ := hh.exists_pos_sub hV hzV
  have hnear : {x | 0 ≤ h x ∧ h x ≤ δ} ⊆ V := (hside δ hδ.le le_rfl).2
  obtain ⟨Θ, hΘ0, hadd, hint, -⟩ := Port.exists_flow_of_eq_zero hX hK hX0
  have hΘ := Port.contMDiff_flow_of_eq_zero hX hΘ0 hint hK hX0
  -- along the flow the height increases at unit speed where it is small
  have hspeed : ∀ x, ∃ u' : ℝ → ℝ, (∀ t, HasDerivAt (fun s => h (Θ s x)) (u' t) t) ∧
      ∀ t, h (Θ t x) ∈ Icc (0 : ℝ) δ → u' t = 1 := fun x => by
    let L : ℝ → ℝ →L[ℝ] ℝ := fun t => (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (Θ t x)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Θ t x)))
    refine ⟨fun t => L t 1, fun t => ?_, fun t ht => ?_⟩
    · have h1 : HasFDerivAt (fun s => h (Θ s x)) (L t) t :=
        ((hh.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp t (hint x t)).hasFDerivAt
      exact h1.hasDerivAt
    · exact (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (Θ t x)) (one_smul ℝ (X (Θ t x)))).trans
        (hXh _ (hnear ⟨ht.1, ht.2⟩))
  refine ⟨δ / 2, half_pos hδ, fun ε hε hεδ => ?_⟩
  set T := 2 * ε + δ / 4
  have hT : 0 ≤ T := by positivity
  have hTs : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ (Θ s) := fun s =>
    hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  let Φ : N ≃ N :=
    ⟨Θ T, Θ (-T), fun x => by rw [← hadd, neg_add_cancel, hΘ0],
      fun x => by rw [← hadd, add_neg_cancel, hΘ0]⟩
  refine ⟨Φ, fun p => Θ (p.1 * T) p.2, hTs T, hTs (-T),
    hΘ.continuous.comp ((continuous_fst.mul continuous_const).prodMk continuous_snd),
    fun x => by simp [hΘ0], fun x => by simp [Φ], fun t ht x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨u', hu, hu'⟩ := hspeed x
    have := mul_le_of_hasDerivAt_one hu hu' (by rw [hΘ0]; exact hx) le_rfl zero_lt_one
      (mul_nonneg ht.1 hT) (by simpa using hδ.le)
    simpa using this
  · obtain ⟨u', hu, hu'⟩ := hspeed x
    have hT' : T ≤ 5 / 4 * δ := by
      simp only [T]
      linarith
    have := mul_le_of_hasDerivAt_one hu hu' (by rw [hΘ0]; exact hx) (c := 3 / 4) (by norm_num)
      (by norm_num) hT (by linarith)
    show ε < h (Θ T x)
    simp only [T] at this ⊢
    linarith

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A chain in a side that can be pushed is moved above the height, a map to the circle with a lift
on the first stage keeping one. -/
theorem HasPush.exists_chain {ε : ℝ} (hp : HasPush h ε) {s : ℕ → N → ℝ} {g : ℕ → N → Circle}
    {n : ℕ} (hc : IsStageChain univ s g n) (hs : {x | 0 ≤ s 0 x} ⊆ {x | 0 ≤ h x})
    {φ : N → Circle} (hφ : ContinuousOn φ {x | 0 ≤ h x})
    (hl : Sutured.HasLiftOn φ {x | 0 ≤ s 0 x}) :
    ∃ s' g', IsStageChain univ s' g' n ∧ {x | 0 ≤ s' 0 x} ⊆ {x | ε < h x} ∧
      Sutured.HasLiftOn φ {x | 0 ≤ s' 0 x} := by
  obtain ⟨Φ, F, hΦ, hΦ', hF, h0, h1, hkeep, hup⟩ := hp
  refine ⟨_, _, hc.comp (Φ := Φ.symm) hΦ' (by simpa using hΦ) (fun x => by simp),
    fun x hx => by simpa using hup _ (hs (show Φ.symm x ∈ {y | 0 ≤ s 0 y} from hx)), ?_⟩
  have hd := Sutured.hasLiftOn_div_of_homotopy (g := φ) (H := F) hφ hF.continuousOn
    (S := {x | 0 ≤ s 0 x}) (fun p hp => hkeep _ hp.1 _ (hs hp.2)) fun x _ => h0 x
  have hl' : Sutured.HasLiftOn (φ ∘ Φ) {x | 0 ≤ s 0 x} :=
    (hl.mul hd).congr fun x _ => by simp [h1]
  refine ((Sutured.HasLiftOn.comp_mapsTo hl' (e := Φ.symm) hΦ'.continuous.continuousOn
    (A := {x | 0 ≤ s 0 (Φ.symm x)}) fun x hx => hx).congr fun x _ => by simp)

end Canon.Chartwise
