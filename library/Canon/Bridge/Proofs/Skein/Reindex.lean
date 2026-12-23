/-
Germs renumbered and run backwards.
-/
import Canon.Bridge.Proofs.Skein.Interpolation

/-!
# Renumbered germs

Renumbering a germ and running some of its bands backwards keeps it a germ, with the same thin
band sets, hence the same class.

## Main results

* `Skein.OtherBridge.reindexGerm`, `Skein.OtherBridge.germClass_reindexGerm`
* `Skein.OtherBridge.coreWidth_reindexGerm`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The sign of a band which is run backwards or not. -/
def runSign (r : Bool) : ℝ := if r then -1 else 1

theorem runSign_mul_self (r : Bool) : runSign r * runSign r = 1 := by
  cases r <;> simp [runSign]

theorem runSign_ne_zero (r : Bool) : runSign r ≠ 0 := by
  cases r <;> simp [runSign]

theorem runSign_mul (r : Bool) (t : ℝ) : runSign r * t = if r then -t else t := by
  cases r <;> simp [runSign]

/-- A germ renumbered by `e`, with the bands `i` for which `r i` holds run backwards. -/
def reindexGerm {m n : ℕ} (e : Fin m ≃ Fin n) (r : Fin m → Bool) (b : Fin n → ℝ × ℝ → M)
    (i : Fin m) (q : ℝ × ℝ) : M :=
  b (e i) (runSign (r i) * q.1, q.2)

/-- The differential of a renumbered germ on the core. -/
theorem mfderiv_reindexGerm {m n : ℕ} (e : Fin m ≃ Fin n) (r : Fin m → Bool)
    {b : Fin n → ℝ × ℝ → M} (i : Fin m) (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b (e i))) (s : ℝ)
    (z : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (reindexGerm e r b i) (s, 0) z =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (b (e i)) (runSign (r i) * s, 0) (runSign (r i) * z.1, z.2) := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (runSign (r i) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have h := ((show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (b (e i)) (L (s, 0)) from
    hb.mdifferentiableAt (by simp)).hasMFDerivAt.comp ((s, 0) : ℝ × ℝ)
      L.hasFDerivAt.hasMFDerivAt).mfderiv
  exact DFunLike.congr_fun h z

/-- The width of a renumbered germ. -/
theorem coreWidth_reindexGerm {m n : ℕ} (e : Fin m ≃ Fin n) (r : Fin m → Bool)
    {b : Fin n → ℝ × ℝ → M} (i : Fin m) (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b (e i))) (s : ℝ) :
    coreWidth (I := I) (reindexGerm e r b) i s =
      coreWidth (I := I) b (e i) (runSign (r i) * s) := by
  refine (mfderiv_reindexGerm e r i hb s ((0 : ℝ), (1 : ℝ))).trans ?_
  simp only [mul_zero]
  rfl

/-- A renumbered germ is a germ. -/
theorem isBandGerm_reindexGerm {m n : ℕ} (e : Fin m ≃ Fin n) (r : Fin m → Bool)
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b) : IsBandGerm I (reindexGerm e r b) := by
  refine ⟨fun i => (hb.1 (e i)).comp (ContDiff.contMDiff (by fun_prop)), fun i s t => ?_,
    fun i s => ?_, fun i j s s' h => ?_, fun i s => hb.2.2.2.2 _ _⟩
  · show b (e i) (runSign (r i) * (s + 1), t) = b (e i) (runSign (r i) * s, t)
    rcases Bool.eq_false_or_eq_true (r i) with h | h <;> rw [h]
    · show b (e i) (-1 * (s + 1), t) = b (e i) (-1 * s, t)
      rw [← hb.2.1 (e i) (-1 * (s + 1)) t]
      congr 2
      ring
    · show b (e i) (1 * (s + 1), t) = b (e i) (1 * s, t)
      rw [mul_add, mul_one, hb.2.1 (e i) (1 * s) t]
  · intro z z' h
    have h' := (mfderiv_reindexGerm e r i (hb.1 (e i)) s z).symm.trans
      (h.trans (mfderiv_reindexGerm e r i (hb.1 (e i)) s z'))
    have h'' := hb.2.2.1 (e i) (runSign (r i) * s) h'
    have e1 := congrArg (Prod.fst : ℝ × ℝ → ℝ) h''
    have e2 := congrArg (Prod.snd : ℝ × ℝ → ℝ) h''
    exact Prod.ext (mul_left_cancel₀ (runSign_ne_zero (r i)) e1) e2
  · obtain ⟨hij, k, hk⟩ := hb.2.2.2.1 (e i) (e j) _ _ h
    obtain rfl := e.injective hij
    refine ⟨rfl, ?_⟩
    rcases Bool.eq_false_or_eq_true (r i) with h | h <;> simp only [h, runSign] at hk
    · exact ⟨-k, by push_cast; simp at hk; linarith⟩
    · exact ⟨k, by simpa using hk⟩

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- Renumbering keeps the thin band sets. -/
theorem bandSet_thinBand_reindexGerm {m n : ℕ} (e : Fin m ≃ Fin n) (r : Fin m → Bool)
    (b : Fin n → ℝ × ℝ → M) (w : ℝ) :
    bandSet (thinBand w (reindexGerm e r b)) = bandSet (thinBand w b) := by
  ext x
  simp only [bandSet, mem_ofPred_eq, thinBand_apply, reindexGerm]
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨e i, runSign (r i) * s, t, ht, rfl⟩
  · rintro ⟨j, s, t, ht, rfl⟩
    refine ⟨e.symm j, runSign (r (e.symm j)) * s, t, ht, ?_⟩
    rw [e.apply_symm_apply, ← mul_assoc, runSign_mul_self, one_mul]

/-- Renumbering keeps the class. -/
theorem germClass_reindexGerm [IsManifold I ∞ M] [T2Space M] {m n : ℕ} (e : Fin m ≃ Fin n)
    (r : Fin m → Bool) {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b) :
    germClass (I := I) (reindexGerm e r b) = germClass b :=
  germClass_eq_of_bandSet (isBandGerm_reindexGerm e r hb) hb
    fun w _ => bandSet_thinBand_reindexGerm e r b w

end Skein.OtherBridge
