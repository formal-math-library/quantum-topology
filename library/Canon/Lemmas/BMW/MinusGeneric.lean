import Canon.Lemmas.BMW.MinusNormalWords
import Canon.Lemmas.BMW.MinusPlus
import Canon.Lemmas.BMW.TowerInjective

/-!
# Normal words under a change to the algebra with `g + g⁻¹ = z (1 + e)`

Let `f` carry the parameters `lam`, `δ`, `z` of Goodman and Hauschild's algebra to `j⁻¹ a`,
`-delta a z₀`, `j⁻¹ z₀`, with `j` a unit of square `-1`.  The normal words then go to unit
multiples of the normal words of `BMWAlgebraB`.

## Main results

* `BWMAlgebra.exists_ringHom_plus`: the map to the algebra with `g + g⁻¹ = z (1 + e)`.
* `BWMAlgebra.exists_map_normalWord`: the images of the normal words.
-/

namespace BWMAlgebra

variable {R : Type*} [CommRing R] {lam : Rˣ} {δ z : R} (n : ℕ)
variable {K : Type*} [CommRing K] (f : R →+* K) (a z₀ j : Kˣ)

/-- A change of parameters `lam ↦ j⁻¹ a`, `δ ↦ -delta a z₀`, `z ↦ j⁻¹ z₀` with `j` of square `-1`
gives a ring map to the algebra of Birman and Wenzl with `g i ↦ j g i`, `e i ↦ -e i`. -/
theorem exists_ringHom_plus (hj : (j : K) * j = -1) (hlam : Units.map (f : R →* K) lam = j⁻¹ * a)
    (hδ : f δ = -BMWAlgebraB.delta a z₀) (hz : f z = ((j⁻¹ * z₀ : Kˣ) : K)) :
    ∃ φ : BWMAlgebra R lam δ z n →+* BMWAlgebraB K a z₀ n,
      (∀ r, φ (algebraMap R _ r) = algebraMap K _ (f r)) ∧
      (∀ i : Fin (n - 1), φ (g lam δ z i : BWMAlgebra R lam δ z n) =
        (j : K) • (BMWAlgebraB.g a z₀ i : BMWAlgebraB K a z₀ n)) ∧
      ∀ i : Fin (n - 1), φ (e lam δ z i) = -BMWAlgebraB.e a z₀ i := by
  let _ : Algebra R (BMWAlgebraB K a z₀ n) :=
    ((algebraMap K (BMWAlgebraB K a z₀ n)).comp f).toAlgebra'
      fun r x => Algebra.commutes (f r) x
  have hs : ∀ (r : R) (x : BMWAlgebraB K a z₀ n), r • x = f r • x := fun r x => by
    rw [Algebra.smul_def, Algebra.smul_def]; rfl
  have hl : f (lam : R) = ((j⁻¹ * a : Kˣ) : K) := congrArg Units.val hlam
  have hl' : f ((lam⁻¹ : Rˣ) : R) = (((j⁻¹ * a)⁻¹ : Kˣ) : K) := by
    rw [← hlam, ← map_inv]; rfl
  have hr := relations_plus a z₀ j hj (n := n)
  have hR : Relations lam δ z (fun i : Fin (n - 1) => j • BMWAlgebraB.g a z₀ i)
      (fun i => -BMWAlgebraB.e a z₀ i) :=
    { e_mul_e := fun i => by rw [hs, hδ]; exact hr.e_mul_e i
      braid := hr.braid
      g_comm := hr.g_comm
      g_e_comm := hr.g_e_comm
      e_comm := hr.e_comm
      e_e_e := hr.e_e_e
      g_g_e := hr.g_g_e
      e_g_g := hr.e_g_g
      skein := fun i => by rw [hs, hz]; exact hr.skein i
      g_mul_e := fun i => by rw [hs, hl']; exact hr.g_mul_e i
      e_mul_g := fun i => by rw [hs, hl']; exact hr.e_mul_g i
      e_g_e := fun i k h => by rw [hs, hl]; exact hr.e_g_e i k h }
  refine ⟨(lift hR).toRingHom, fun r => (lift hR).commutes r, fun i => ?_, fun i => lift_e hR i⟩
  exact (lift_g hR i).trans (by rw [Units.val_smul, Units.smul_def])

variable {f a z₀ j} (φ : BWMAlgebra R lam δ z n →+* BMWAlgebraB K a z₀ n)

/-- The map to the algebra of Birman and Wenzl sends every normal word to a unit multiple of the
normal word of the same index. -/
theorem exists_map_normalWord (hj : (j : K) * j = -1)
    (hg : ∀ i : Fin (n - 1), φ (g lam δ z i : BWMAlgebra R lam δ z n) =
      (j : K) • (BMWAlgebraB.g a z₀ i : BMWAlgebraB K a z₀ n))
    (he : ∀ i : Fin (n - 1), φ (e lam δ z i) = -BMWAlgebraB.e a z₀ i)
    (i : BMWAlgebraB.NormalIndex (n - 1)) :
    ∃ c : Kˣ, φ (BMWAlgebraB.normalWord (gSeq lam δ z n) (gInvSeq lam δ z n) (eSeq lam δ z n)
        (n - 1) i) =
      (c : K) • BMWAlgebraB.normalWord (BMWAlgebraB.gSeq a z₀ n) (BMWAlgebraB.gInvSeq a z₀ n)
        (BMWAlgebraB.eSeq a z₀ n) (n - 1) i := by
  obtain ⟨c, hc⟩ := BMWAlgebraB.exists_smul_normalWord j (-j) (-1) (BMWAlgebraB.gSeq a z₀ n)
    (BMWAlgebraB.gInvSeq a z₀ n) (BMWAlgebraB.eSeq a z₀ n) (n - 1) i
  refine ⟨c, ?_⟩
  rw [← hc, BMWAlgebraB.map_normalWord]
  refine BMWAlgebraB.normalWord_congr _ (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) i
  · simp only [gSeq, BMWAlgebraB.gSeq, dif_pos hs, hg]
  · simp only [gInvSeq, BMWAlgebraB.gInvSeq, dif_pos hs, Units.val_neg]
    refine (left_inv_eq_right_inv (a := φ (g lam δ z ⟨s, hs⟩ : BWMAlgebra R lam δ z n)) ?_ ?_)
    · rw [← map_mul, Units.inv_mul, map_one]
    · rw [hg, smul_mul_smul_comm, Units.mul_inv, mul_neg, hj, neg_neg, one_smul]
  · simp only [eSeq, BMWAlgebraB.eSeq, dif_pos hs, he, Units.val_neg, Units.val_one, neg_smul,
      one_smul]

end BWMAlgebra
