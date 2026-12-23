import Canon.Lemmas.CobordismLow.Generic.Cone
import Canon.Lemmas.CobordismLow.Generic.NullProjection

/-!
# Affine families without zeros

Systems of equations on the points of a compact set over a simplex depend affinely on further
parameters, which move the equations independently at every point.  If the equations outnumber
the coordinates of the point and of the simplex by at least two, and have no zero over the
boundary, then small values of the parameters, zero over the boundary, leave no zero at all.

## Main results

* `CobordismLow.exists_forall_add_apply_ne_zero`.
-/

open Set Filter Topology Module
open scoped unitInterval

namespace CobordismLow

variable {E W A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

/-- **Affine families without zeros.** Small values of the parameters, zero over the boundary,
remove all zeros over a compact set of an affine family that moves the equations independently
there, when there are enough equations and no zeros over the boundary. -/
theorem exists_forall_add_apply_ne_zero {l : ℕ}
    {U : Set (E × stdSimplex ℝ (Fin (l + 1)))} (hU : IsOpen U)
    {d : E × stdSimplex ℝ (Fin (l + 1)) → W} {L : E × stdSimplex ℝ (Fin (l + 1)) → A →L[ℝ] W}
    (hdc : ContinuousOn d U) (hLc : ContinuousOn L U)
    (hd : ∀ q ∈ U, ContDiffAt ℝ 1 (fun e => d (e, q.2)) q.1)
    (hL : ∀ q ∈ U, ContDiffAt ℝ 1 (fun e => L (e, q.2)) q.1)
    {C : Set (E × stdSimplex ℝ (Fin (l + 1)))} (hC : IsCompact C) (hCU : C ⊆ U)
    (hsurj : ∀ q ∈ C, Function.Surjective (L q))
    (hdim : finrank ℝ E + l + 1 < finrank ℝ W) {ε : ℝ} (hε : 0 < ε)
    (hbd : ∀ q ∈ C, (∃ i, q.2 i = 0) → d q ≠ 0) :
    ∃ c : C(stdSimplex ℝ (Fin (l + 1)), A), (∀ s, (∃ i, s i = 0) → c s = 0) ∧
      (∀ s, ‖c s‖ < ε) ∧ ∀ q ∈ C, d q + L q (c q.2) ≠ 0 := by
  let G : Set (stdSimplex ℝ (Fin (l + 1)) × A) :=
    {y | ‖y.2‖ < ε ∧ ∀ q ∈ C, q.2 = y.1 → d q + L q y.2 ≠ 0}
  have hG : IsOpen G := (isOpen_lt continuous_snd.norm continuous_const).inter
    (isOpen_iff_mem_nhds.2 fun y hy => hC.eventually_forall_of_forall_eventually fun q hq => by
      by_cases hs : q.2 = y.1
      · have hq' : U ∈ 𝓝 q := hU.mem_nhds (hCU hq)
        have hc : ContinuousAt (fun z : (stdSimplex ℝ (Fin (l + 1)) × A) ×
            (E × stdSimplex ℝ (Fin (l + 1))) => d z.2 + L z.2 z.1.2) (y, q) :=
          ((hdc.continuousAt hq').comp (x := (y, q)) continuousAt_snd).add
            (((hLc.continuousAt hq').comp (x := (y, q)) continuousAt_snd).clm_apply
              (continuousAt_fst.snd))
        exact (hc.eventually_ne (hy q hq hs)).mono fun z hz _ => hz
      · exact ((isOpen_ne_fun (f := fun z : (stdSimplex ℝ (Fin (l + 1)) × A) ×
          (E × stdSimplex ℝ (Fin (l + 1))) => z.2.2) (g := fun z => z.1.1) (by fun_prop)
          (by fun_prop)).eventually_mem (x := (y, q)) hs).mono fun z hz he => absurd he hz)
  have hconst : ∀ (s : stdSimplex ℝ (Fin (l + 1))) (N : Type) [Fintype N], Fintype.card N ≤ l →
      CubeExtends G (ContinuousMap.const _ s) := fun s N _ hN => by
    refine cubeExtends_const_of_dense hG hε (fun a ha => ha.1)
      (T := {a | ∀ q ∈ C, q.2 = s → d q + L q a ≠ 0}) (fun a ha hε' => ⟨hε', ha⟩) N fun g hg => ?_
    -- the unknowns: the point of the cube, the height and the point
    refine (dense_setOf_forall_ne_zero (ι := Unit) (Z := fun _ => (N → ℝ) × ℝ × E)
      (W := fun _ => W) (fun _ y => d (y.2.2.2, s) +
        L (y.2.2.2, s) (y.2.2.1 • y.1 + (1 - y.2.2.1) • g y.2.1))
      (fun _ => {y | (y.2.2.2, s) ∈ C ∧ 0 < y.2.2.1})
      (fun _ => by simp; omega) fun _ y hy _ => ?_).mono ?_
    · have hLy := (hL _ (hCU hy.1)).comp y (contDiffAt_snd.snd.snd)
      have hC' : ContDiffAt ℝ 1 (fun y : A × ((N → ℝ) × ℝ × E) => d (y.2.2.2, s) +
          L (y.2.2.2, s) (y.2.2.1 • y.1 + (1 - y.2.2.1) • g y.2.1)) y :=
        (ContDiffAt.comp (g := fun e => d (e, s)) y (hd _ (hCU hy.1)) contDiffAt_snd.snd.snd).add
          (hLy.clm_apply
          ((contDiffAt_snd.snd.fst.smul contDiffAt_fst).add
            (((contDiffAt_const (c := (1 : ℝ))).sub contDiffAt_snd.snd.fst).smul
              (ContDiffAt.comp (g := g) y hg.contDiffAt contDiffAt_snd.fst))))
      refine ⟨hC', fun v => ?_⟩
      have h1 : HasFDerivAt (fun a : A => d (y.2.2.2, s) +
          L (y.2.2.2, s) (y.2.2.1 • a + (1 - y.2.2.1) • g y.2.1))
          (y.2.2.1 • L (y.2.2.2, s)) y.1 := by
        have h := (L (y.2.2.2, s)).hasFDerivAt.comp y.1
          (HasFDerivAt.add_const ((1 - y.2.2.1) • g y.2.1)
            (HasFDerivAt.const_smul (hasFDerivAt_id (𝕜 := ℝ) y.1) y.2.2.1))
        refine (HasFDerivAt.const_add (d (y.2.2.2, s)) h).congr_fderiv ?_
        ext a
        simp
      have h2 := (hC'.differentiableAt one_ne_zero).hasFDerivAt.comp (f := fun a : A => (a, y.2))
        y.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) y.1 y.2)
      obtain ⟨a, ha⟩ := hsurj _ hy.1 (y.2.2.1⁻¹ • v)
      refine ⟨a, ?_⟩
      rw [← h1.unique h2]
      simp [ha, smul_smul, hy.2.ne']
    · intro x hx w θ hθ q hq hs
      obtain ⟨e, s'⟩ := q
      obtain rfl : s' = s := hs
      exact hx () (w, θ, e) ⟨hq, hθ.1⟩
  obtain ⟨c, hc0, hc⟩ := exists_extension_stdSimplex hG hconst fun s hs =>
    ⟨by simpa using hε, fun q hq he => by simpa using hbd q hq (he ▸ hs)⟩
  exact ⟨c, hc0, fun s => (hc s).1, fun q hq => (hc q.2).2 q hq rfl⟩

end CobordismLow
