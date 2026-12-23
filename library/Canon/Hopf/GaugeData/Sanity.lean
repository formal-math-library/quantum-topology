import Canon.Hopf.GaugeData
import Canon.Lemmas.Hopf.GaugeData.Basic
import Canon.Lemmas.Hopf.GaugeData.GroupData
import Canon.Lemmas.Hopf.GaugeData.GaugeGroup
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for the local data of a lattice gauge theory

Local data exist for the tensor powers of a representation of a group and for the characters of
`ℤ/2 × ℤ/2` with an R-matrix different from `1 ⊗ 1`; the dimensions of the representations obey
the fusion rules, which excludes wrong multiplicities; the R-matrix has counit `1`. The
Clebsch–Gordan maps cannot be rescaled and are orthonormal co-isometries for a trivial R-matrix,
and two labels that agree at one vertex agree at every vertex.
-/

noncomputable section

namespace GaugeDataSanity

open TensorProduct Coalgebra Hopf Hopf.LatticeAlgebra

/-- The tensor powers of a representation of a group are local data, with `ρ` as the label `1`. -/
theorem exists_gaugeData_group {d : ℕ} {K : Type} [Group K] (ρ : K →* Matrix (Fin d) (Fin d) ℂ) :
    ∃ D : GaugeData (fun _ : Bool => MonoidAlgebra ℂ K) (fun I => Fin I → Fin d),
      ∀ (x : Bool) (g : K) (a b : Fin 1 → Fin d),
        D.rep x 1 (MonoidAlgebra.single g 1) a b = ρ g (a 0) (b 0) :=
  ⟨groupData ρ Bool, fun x g a b => by simp [groupData, powerRep_single]⟩

/-- Local data with an R-matrix different from `1`. -/
theorem exists_gaugeData_rMatrix_ne_one :
    ∃ D : GaugeData (fun _ : Unit => AddMonoidAlgebra ℂ (ZMod 2 × ZMod 2))
      (fun _ : ZMod 2 × ZMod 2 => Unit), D.rMatrix () ≠ 1 := by
  refine ⟨signData Unit, fun h => ?_⟩
  have h' : charPair (zsignChar (pairingHom (1, 0))) (zsignChar (pairingHom (0, 1))) signR.1 = 1 :=
    (congrArg (charPair _ _) h).trans (map_one _)
  rw [charPair_signR] at h'
  norm_num [pairingHom] at h'

/-- One label of dimension `1` occurs exactly once in its square. -/
theorem mult_eq_one (D : GaugeData (fun _ : Unit => ℂ) (fun _ : Unit => Unit)) :
    D.mult () () () = 1 := by
  let f : (Unit × Unit → ℂ) →ₗ[ℂ] ((Σ K, Fin (D.mult () () K) × Unit) → ℂ) :=
    { toFun := fun v q => (D.cg () () () q.1 q.2.1).mulVec v q.2.2
      map_add' := fun v w => funext fun q => by simp [Matrix.mulVec_add]
      map_smul' := fun c v => funext fun q => by simp [Matrix.mulVec_smul] }
  have h := (LinearEquiv.ofBijective f (D.cg_decompose () () ())).finrank_eq
  simpa [Fintype.card_sigma] using h.symm

/-- The counit applied to the first factor of the R-matrix of a vertex gives `1`. -/
theorem counit_rMatrix (D : GaugeData (fun _ : Unit => ℂ) (fun _ : Unit => Unit)) :
    TensorProduct.lid ℂ ℂ ((counit (R := ℂ) (A := ℂ)).rTensor ℂ (D.rMatrix ())) = 1 :=
  (D.isUniversal ()).counitLeft_eq_one

/-- The Clebsch–Gordan maps are normalised: for one label of dimension `1` over the gauge algebra
`ℂ` the single coefficient has absolute value `1`, so that doubling it gives no local data. -/
theorem norm_cg_eq_one (D : GaugeData (fun _ : Unit => ℂ) (fun _ : Unit => Unit))
    (a : Fin (D.mult () () ())) : ‖D.cg () () () () a () ((), ())‖ = 1 := by
  have hR : D.rMatrix () = 1 := (Algebra.TensorProduct.lid ℂ ℂ).injective (by
    rw [map_one, ← counit_rMatrix D]
    generalize D.rMatrix () = u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v => simp)
  have h := congrArg norm
    ((D.cg_normalised () () () ⟨(), a, ()⟩ ⟨(), a, ()⟩).1 rfl)
  simp only [Circle.norm_coe, hR, Algebra.TensorProduct.one_def, TensorProduct.comm_tmul] at h
  simp only [← Algebra.TensorProduct.one_def, map_one, Matrix.mul_one] at h
  simp [Matrix.mul_apply, Fintype.sum_subsingleton _ ((), ())] at h
  nlinarith [norm_nonneg (D.cg () () () () a () ((), ()))]

/-- For a trivial R-matrix the normalised maps are orthonormal co-isometries, `C Cᴴ = 1` on each
summand and `0` between different summands. -/
theorem cg_orthonormal_of_rMatrix_eq_one {S ι : Type} {G : S → Type} [∀ x, Ring (G x)]
    [∀ x, HopfAlgebra ℂ (G x)] {n : ι → Type} [∀ I, Fintype (n I)] [∀ I, DecidableEq (n I)]
    (D : GaugeData G n) (x : S) (hR : D.rMatrix x = 1) (I J : ι)
    (q r : Σ K, Fin (D.mult I J K) × n K) :
    (q = r → (D.cg x I J q.1 q.2.1 * (D.cg x I J r.1 r.2.1).conjTranspose) q.2.2 r.2.2 = 1) ∧
      (q ≠ r →
        (D.cg x I J q.1 q.2.1 * (D.cg x I J r.1 r.2.1).conjTranspose) q.2.2 r.2.2 = 0) := by
  have h := D.cg_normalised x I J q r
  simp only [hR, Algebra.TensorProduct.one_def, TensorProduct.comm_tmul] at h
  simp only [← Algebra.TensorProduct.one_def, map_one, Matrix.mul_one] at h
  refine ⟨?_, h.2⟩
  rintro rfl
  have h1 := h.1 rfl
  -- a diagonal entry is a sum of squared absolute values, hence real and non-negative
  obtain ⟨t, ht, hsum⟩ : ∃ t : ℝ, 0 ≤ t ∧
      (D.cg x I J q.1 q.2.1 * (D.cg x I J q.1 q.2.1).conjTranspose) q.2.2 q.2.2 = (t : ℂ) :=
    ⟨∑ y, Complex.normSq (D.cg x I J q.1 q.2.1 q.2.2 y),
      Finset.sum_nonneg fun y _ => Complex.normSq_nonneg _, by
        rw [Matrix.mul_apply, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun y _ => by
          rw [Matrix.conjTranspose_apply, Complex.normSq_eq_conj_mul_self, mul_comm]
          rfl⟩
  rw [hsum] at h1 ⊢
  have h2 := congrArg norm h1
  rw [Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg ht] at h2
  rw [h2, Complex.ofReal_one]

/-- The vertices come from one algebra: two labels with the same representation at one vertex
have the same representation at every vertex. -/
theorem rep_eq_of_rep_eq
    (D : GaugeData (fun _ : Bool => AddMonoidAlgebra ℂ (ZMod 2 × ZMod 2))
      (fun _ : ZMod 2 × ZMod 2 => Unit)) (I J : ZMod 2 × ZMod 2)
    (h : D.rep false I = D.rep false J) : D.rep true I = D.rep true J := by
  obtain ⟨e, -, -, hrep, -⟩ := D.twist true false
  rw [hrep I, hrep J, h]

end GaugeDataSanity

end
