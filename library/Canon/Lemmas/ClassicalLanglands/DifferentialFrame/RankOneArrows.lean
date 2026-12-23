import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.FlatFrame
import Canon.Lemmas.ClassicalLanglands.Koszul.FreeComplex
import Canon.Lemmas.ClassicalLanglands.Koszul.TotalArrows

/-!
# Arrows from a module of rank one

Let a module over the operators have rank one over the functions.  The operators which annihilate
its generator have a Koszul complex on each complex over the operators.  The total complex computes
the arrows from the module to the translates of the complex.

## Main results

* `DifferentialFrame.forall_eq_zero_iff_total`,
  `DifferentialFrame.forall_eq_zero_iff_isTotallyExactAt`: the arrows of one degree.
* `DifferentialFrame.isTotallyExact_of_forall_eq_zero`: complexes without arrows from the module.
-/

noncomputable section

universe w u

open CategoryTheory DerivedCategory
open SatakeTheory.CoarseFunctor.Detect (sumObj sumDiff sumι)

namespace DifferentialFrame

variable {R D : Type u} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)
  {E : ModuleCat.{u} D} {g : E} (hg : ∀ x : E, ∃! r : R, Φ.coeff r • g = x)

include hg

/-- Operators that annihilate a generator generate its annihilator. -/
theorem exists_eq_sum_of_smul_eq_zero (hv : ∀ i, Φ.op i • g = 0) {P : D} (hP : P • g = 0) :
    ∃ b : Fin n → D, P = ∑ i, b i * Φ.op i := by
  obtain ⟨r, b, rfl⟩ := Φ.exists_eq_coeff_add_sum P
  refine ⟨b, ?_⟩
  have h : Φ.coeff r • g = 0 := by simpa [add_smul, Finset.sum_smul, mul_smul, hv] using hP
  rw [(hg 0).unique h (by rw [map_zero, zero_smul]), map_zero, zero_add]

variable {a : Fin n → R} (ha : ∀ i, Φ.op i • g = Φ.coeff (a i) • g)

include ha

/-- The operators of another frame annihilate the generator. -/
theorem exists_frame_smul_eq_zero : ∃ Ψ : DifferentialFrame R D n, Ψ.coeff = Φ.coeff ∧
    (∀ i, Ψ.op i = Φ.op i - Φ.coeff (a i)) ∧ ∀ i, Ψ.op i • g = 0 := by
  have h (i j : Fin n) : Φ.op i • Φ.op j • g = Φ.coeff (a j * a i + Φ.der i (a j)) • g := by
    rw [ha, smul_smul, Φ.op_coeff, add_smul, mul_smul, ha, smul_smul, ← map_mul, ← add_smul,
      ← map_add]
  obtain ⟨Ψ, hc, ho⟩ := Φ.exists_frame_of_flat (a := a) fun i j => by
    have h1 := (hg _).unique ((h i j).symm.trans
      (by rw [smul_smul, (Φ.op_commute i j).eq, ← smul_smul])) (h j i).symm
    rwa [mul_comm, add_right_inj] at h1
  exact ⟨Ψ, hc, ho, fun i => by rw [ho, sub_smul, ha, sub_self]⟩

variable [HasDerivedCategory.{w} (ModuleCat.{u} D)]

/-- **Arrows of one degree from a module of rank one to a complex** vanish exactly if the total
complex of the annihilators of the generator is exact in this degree. -/
theorem forall_eq_zero_iff_total (K : CochainComplex (ModuleCat.{u} D) ℤ) (m : ℤ) :
    (∀ φ : (singleFunctor (ModuleCat.{u} D) 0).obj E ⟶ (Q.obj K)⟦m⟧, φ = 0) ↔
      ∀ b : Finset (Fin n) → sumObj K, (∀ t, b t ∈ LinearMap.range (sumι K (m - t.card)).hom) →
        (∀ t, Koszul.total (sumDiff K).hom.toAddMonoidHom.toIntLinearMap
          (fun i => Module.toModuleEnd ℤ (sumObj K) (Φ.op i - Φ.coeff (a i))) b t = 0) →
        ∃ c : Finset (Fin n) → sumObj K,
          (∀ t, c t ∈ LinearMap.range (sumι K (m - 1 - t.card)).hom) ∧
          ∀ t, Koszul.total (sumDiff K).hom.toAddMonoidHom.toIntLinearMap
            (fun i => Module.toModuleEnd ℤ (sumObj K) (Φ.op i - Φ.coeff (a i))) c t = b t := by
  obtain ⟨Ψ, hc, ho, hv⟩ := Φ.exists_frame_smul_eq_zero hg ha
  rw [← hc] at hg
  obtain ⟨q, hq, hq'⟩ := Ψ.exists_leftInverse
  simpa only [ho] using Koszul.forall_eq_zero_iff_total Ψ.op Ψ.op_commute hq hq'
    (fun x => (hg x).exists.imp' Ψ.coeff fun _ h => h) hv
    (fun _ => Ψ.exists_eq_sum_of_smul_eq_zero hg hv) (K := K) m

/-- **Arrows of one degree from a module of rank one**, with exactness in one total degree. -/
theorem forall_eq_zero_iff_isTotallyExactAt (K : CochainComplex (ModuleCat.{u} D) ℤ) (m : ℤ) :
    (∀ φ : (singleFunctor (ModuleCat.{u} D) 0).obj E ⟶ (Q.obj K)⟦m⟧, φ = 0) ↔
      Koszul.IsTotallyExactAt (Koszul.sumDelta K)
        (Koszul.sumOp K fun i => Φ.op i - Φ.coeff (a i)) (Koszul.sumProj K) Finset.univ m :=
  (Φ.forall_eq_zero_iff_total hg ha K m).trans
    (Koszul.isTotallyExactAt_iff_forall_mem_range K _ m).symm

/-- **The Koszul complex of the annihilators of a generator.** -/
theorem isTotallyExact_of_forall_eq_zero {K : CochainComplex (ModuleCat.{u} D) ℤ}
    (hK : ∀ (m : ℤ) (φ : (singleFunctor (ModuleCat.{u} D) 0).obj E ⟶ (Q.obj K)⟦m⟧), φ = 0) :
    Koszul.IsTotallyExact (sumDiff K).hom.toAddMonoidHom.toIntLinearMap
      (fun i => Module.toModuleEnd ℤ (sumObj K) (Φ.op i - Φ.coeff (a i))) Finset.univ := by
  obtain ⟨Ψ, hc, ho, hv⟩ := Φ.exists_frame_smul_eq_zero hg ha
  rw [← hc] at hg
  obtain ⟨q, hq, hq'⟩ := Ψ.exists_leftInverse
  simpa only [ho] using Koszul.isTotallyExact_of_forall_eq_zero Ψ.op Ψ.op_commute hq hq'
    (fun x => (hg x).exists.imp' Ψ.coeff fun _ h => h) hv
    (fun _ => Ψ.exists_eq_sum_of_smul_eq_zero hg hv) hK

end DifferentialFrame

end
