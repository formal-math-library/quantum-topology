/-
Two kinds of relations in the skein module of the figure-eight complement.
-/
import Canon.Bridge.Proofs.FigureEightSkein.SequencePairing
import Canon.Lemmas.DAHA.NonsymmetricLift.FigureEightDegree
import Canon.Lemmas.DAHA.NonsymmetricLift.FigureEightRelation

/-!
# Relations in the skein module of the figure-eight complement

An explicit element of the boundary torus kills the empty skein, and a polynomial of degree at
most five in the meridian moves every one of three generators into the translates of the empty
skein.

## Main results

* `Skein.peripheralAction_relationElement_empty`
* `Skein.exists_meridian_relations`
-/

open scoped Manifold LaurentPolynomial
open Metric Polynomial

noncomputable section

namespace Skein

open DAHA.RankOne QuantumTorus

/-- A threaded curve acts on sequences as a power of the parameter times a symmetrised
monomial. -/
theorem apply_threaded_of_intertwines {R : Type*} [CommRing R] {F : Type*} [Field F] [Algebra R F]
    {A : Rˣ} {V : Type*} [AddCommGroup V] [Module R V]
    {ρ : symmetricSubalgebra A detForm →ₐ[R] Module.End R V} {Ψ : V →ₗ[R] (ℤ → F)}
    (hw : ∀ w v, Ψ (ρ w v) =
      (seqRep F A).crossedHom (ofTorus A (w : QuantumTorus R A detForm)) (Ψ v))
    (u : ℤ × ℤ) (v : V) :
    Ψ (ρ (threaded A detForm u) v) =
      ((A ^ (-(u.1 * u.2)) : Rˣ) : R) • (seqRep F A).symm u.1 u.2 (Ψ v) := by
  rw [hw, TorusRep.crossedHom_threaded, LinearMap.smul_apply]

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  (hK : K.IsotopicB Knot.figureEight.toSphere) {A : (ℂ[T;T⁻¹])ˣ}
  (hA : (A : ℂ[T;T⁻¹]) = LaurentPolynomial.T 1)
  {ρ : symmetricSubalgebra A detForm →ₐ[ℂ[T;T⁻¹]]
    Module.End ℂ[T;T⁻¹] (KnotSkeinModule K ℂ[T;T⁻¹] A)}
  (hρ : IsKnotPeripheralAction K A ρ)

include hK hA hρ

omit hA in
/-- The range of a pairing which sends the empty skein to the coloured Jones function is a
lattice, spanned by the images of three elements which span over the meridian. -/
theorem exists_isLattice_range {F : Type*} [Field F] [Algebra ℂ[T;T⁻¹] F]
    [IsFractionRing ℂ[T;T⁻¹] F] {Ψ : KnotSkeinModule K ℂ[T;T⁻¹] A →ₗ[ℂ[T;T⁻¹]] (ℤ → F)}
    (hs : ∀ v, (seqRep F A).s (Ψ v) = Ψ v)
    (hw : ∀ w v, Ψ (ρ w v) =
      (seqRep F A).crossedHom (ofTorus A (w : QuantumTorus ℂ[T;T⁻¹] A detForm)) (Ψ v))
    (h0 : Ψ (KnotSkeinModule.empty K ℂ[T;T⁻¹] A) = FigureEight.empty (FigureEight.param F A)) :
    ∃ S : Fin 3 → KnotSkeinModule K ℂ[T;T⁻¹] A,
      (∀ v, ∃ d : Fin 3 → Polynomial ℂ[T;T⁻¹],
        v = ∑ j, aeval (ρ (threaded A detForm (1, 0))) (d j) (S j)) ∧
      (∀ (P : Polynomial ℂ[T;T⁻¹]) v, Ψ (aeval (ρ (threaded A detForm (1, 0))) P v) =
        seqEval F A (FigureEight.inX P) * Ψ v) ∧
      FigureEight.IsLattice A (LinearMap.range Ψ) fun j => Ψ (S j) := by
  obtain ⟨S, hS⟩ := exists_span_three_peripheralAction hK A hρ
  set μ := ρ (threaded A detForm (1, 0))
  have hμ : ∀ v, Ψ (μ v) = (seqRep F A).symm 1 0 (Ψ v) := fun v => by
    rw [apply_threaded_of_intertwines hw]
    simp
  have hpoly := FigureEight.apply_aeval F A μ Ψ hμ
  have hspan : ∀ v, ∃ c : Fin 3 → Polynomial ℂ[T;T⁻¹], v = ∑ j, aeval μ (c j) (S j) := fun v => by
    have hv : Module.AEval'.of μ v ∈ Submodule.span (Polynomial ℂ[T;T⁻¹])
        (Set.range fun j => Module.AEval'.of μ (S j)) := by rw [hS]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hv
    refine ⟨c, (Module.AEval'.of μ).injective ?_⟩
    rw [← hc, map_sum]
    exact Finset.sum_congr rfl fun j _ => (Module.AEval.of_aeval_smul _ (c j) (S j)).symm
  refine ⟨S, hspan, hpoly,
    { fixed := by rintro _ ⟨v, rfl⟩; exact hs v
      symm_mem := by
        rintro i k _ ⟨v, rfl⟩
        refine ⟨((A ^ (i * k) : _ˣ) : ℂ[T;T⁻¹]) • ρ (threaded A detForm (i, k)) v, ?_⟩
        rw [map_smul, apply_threaded_of_intertwines hw, smul_smul, ← Units.val_mul, ← zpow_add,
          add_neg_cancel, zpow_zero, Units.val_one, one_smul]
      empty_mem := ⟨_, h0⟩
      gen_mem := fun j => ⟨S j, rfl⟩
      span := by
        rintro _ ⟨v, rfl⟩
        obtain ⟨c, rfl⟩ := hspan v
        exact ⟨c, by simp only [map_sum, hpoly]⟩ }⟩

/-- The pairing sends the empty skein to the coloured Jones function. -/
theorem exists_injective_pairing :
    ∃ (Ψ : KnotSkeinModule K ℂ[T;T⁻¹] A →ₗ[ℂ[T;T⁻¹]] (ℤ → FractionRing ℂ[T;T⁻¹])),
      Function.Injective Ψ ∧
      Ψ (KnotSkeinModule.empty K ℂ[T;T⁻¹] A) =
        FigureEight.empty (FigureEight.param (FractionRing ℂ[T;T⁻¹]) A) ∧
      (∀ v, (seqRep (FractionRing ℂ[T;T⁻¹]) A).s (Ψ v) = Ψ v) ∧
      ∀ w v, Ψ (ρ w v) = (seqRep (FractionRing ℂ[T;T⁻¹]) A).crossedHom
        (ofTorus A (w : QuantumTorus ℂ[T;T⁻¹] A detForm)) (Ψ v) := by
  let _ : Invertible (2 : ℂ[T;T⁻¹]) :=
    ((Invertible.map (LaurentPolynomial.C : ℂ →+* ℂ[T;T⁻¹]) (2 : ℂ))).copy _ (map_ofNat _ 2).symm
  have hq : (A : ℂ[T;T⁻¹]) ^ 4 - 1 ≠ 0 := fun h => by
    have h0 := congrArg (fun f : ℂ[T;T⁻¹] => f.coeff 0) h
    simp [hA, LaurentPolynomial.T_pow] at h0
  obtain ⟨Ψ, hs, hw, h0⟩ := exists_pairing_sequences (F := FractionRing ℂ[T;T⁻¹]) hK hρ hq
  obtain ⟨S, hspan, hpoly, hL⟩ := exists_isLattice_range hK hρ hs hw h0
  refine ⟨Ψ, (injective_iff_map_eq_zero Ψ).2 fun v hv => ?_, h0, hs, hw⟩
  obtain ⟨c, rfl⟩ := hspan v
  rw [map_sum] at hv
  simp only [hpoly] at hv
  have hc := (hL.exists_det hA).2 _ hv
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [FigureEight.eq_zero_of_inX (FractionRing ℂ[T;T⁻¹]) A hA (congrFun hc j), map_zero,
    LinearMap.zero_apply]

/-- **The relation of the empty skein.** -/
theorem peripheralAction_relationElement_empty :
    ρ (FigureEight.relationElement A) (KnotSkeinModule.empty K ℂ[T;T⁻¹] A) = 0 := by
  obtain ⟨Ψ, hinj, h0, -, hw⟩ := exists_injective_pairing hK hA hρ
  refine hinj ?_
  rw [hw, h0, map_zero, FigureEight.crossedHom_relationElement
    (FigureEight.param_zpow_ne_one A hA)]

/-- **The relations of three generators over the meridian.** The matrix `c` expresses three
translates of the empty skein by generators, and its determinant has degree at most five. -/
theorem exists_meridian_relations :
    ∃ (S : Fin 3 → KnotSkeinModule K ℂ[T;T⁻¹] A)
      (c : Matrix (Fin 3) (Fin 3) (Polynomial ℂ[T;T⁻¹])),
      (∀ v, ∃ d : Fin 3 → Polynomial ℂ[T;T⁻¹],
        v = ∑ j, aeval (ρ (threaded A detForm (1, 0))) (d j) (S j)) ∧
      (∀ i, ρ (![1, threaded A detForm (0, 1), threaded A detForm (1, 1)] i)
          (KnotSkeinModule.empty K ℂ[T;T⁻¹] A) =
        ∑ j, aeval (ρ (threaded A detForm (1, 0))) (c i j) (S j)) ∧
      c.det ≠ 0 ∧ c.det.natDegree ≤ 5 := by
  obtain ⟨Ψ, hinj, h0, hs, hw⟩ := exists_injective_pairing hK hA hρ
  obtain ⟨S, hspan, hpoly, hL⟩ := exists_isLattice_range hK hρ hs hw h0
  choose c hc using fun i => hspan
    (ρ (![1, threaded A detForm (0, 1), threaded A detForm (1, 1)] i)
      (KnotSkeinModule.empty K ℂ[T;T⁻¹] A))
  -- the last translate differs from the symmetrised monomial by a power of `A`
  let k : Fin 3 → (ℂ[T;T⁻¹])ˣ := ![1, 1, A]
  have hk : ∀ i, ![FigureEight.empty (FigureEight.param (FractionRing ℂ[T;T⁻¹]) A),
      (seqRep (FractionRing ℂ[T;T⁻¹]) A).symm 0 1 (FigureEight.empty (FigureEight.param (FractionRing ℂ[T;T⁻¹]) A)),
      (seqRep (FractionRing ℂ[T;T⁻¹]) A).symm 1 1 (FigureEight.empty (FigureEight.param (FractionRing ℂ[T;T⁻¹]) A))] i =
      (k i : ℂ[T;T⁻¹]) • Ψ (ρ (![1, threaded A detForm (0, 1), threaded A detForm (1, 1)] i)
        (KnotSkeinModule.empty K ℂ[T;T⁻¹] A)) := by
    intro i
    fin_cases i <;> simp [k, h0, apply_threaded_of_intertwines hw, smul_smul]
  have hdeg := hL.natDegree_det_le_five hA
    (Matrix.of fun i j => Polynomial.C (k i : ℂ[T;T⁻¹]) * c i j) fun i => by
      rw [hk, hc, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpoly, ← smul_mul_assoc, ← FigureEight.seqEval_C_mul, ← map_mul]
      congr 1
      simp [FigureEight.inX, LaurentPolynomial.algebraMap_apply]
  have e : (Matrix.of fun i j => Polynomial.C (k i : ℂ[T;T⁻¹]) * c i j).det =
      Polynomial.C (A : ℂ[T;T⁻¹]) * (Matrix.of c).det := by
    rw [show (Matrix.of fun i j => Polynomial.C (k i : ℂ[T;T⁻¹]) * c i j) =
      Matrix.of (fun i j => Polynomial.C (k i : ℂ[T;T⁻¹]) * Matrix.of c i j) from rfl,
      Matrix.det_mul_column, Fin.prod_univ_three]
    simp [k]
  rw [e] at hdeg
  refine ⟨S, Matrix.of c, hspan, hc, right_ne_zero_of_mul hdeg.1, ?_⟩
  rw [← Polynomial.natDegree_C_mul (A.ne_zero)]
  exact hdeg.2

end Skein

end
