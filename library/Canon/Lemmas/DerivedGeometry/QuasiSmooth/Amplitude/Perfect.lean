import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Amplitude.Existence
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.Amplitude
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Split pairs from perfect differentials

If the differentials of a semifree algebra with Noetherian `H₀` are perfect of Tor amplitude
`[0, 1]`, the linear complex is exact above degree one after every tensor product and its
homology in degree one is finitely generated, so there are split pairs near every prime.

* `DerivedGeometry.Amplitude.isExactAfterTensor_of_isPerfectOfTorAmplitude`,
  `DerivedGeometry.Amplitude.isFiniteDegreeOne_of_isPerfectOfTorAmplitude`: the two conditions;
* `DerivedGeometry.Amplitude.exists_splitPairs_of_isPerfectOfTorAmplitude`: the split pairs.
-/

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.Amplitude

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)

/-- The identification of the tensored chains with chains with coefficients. -/
noncomputable def coefficientsEquiv (N : Type u) [AddCommGroup N] [Module A.zeroHomology N] :
    N ⊗[A.zeroHomology] G.LinearModule ≃ₗ[A.zeroHomology] (G.Index →₀ N) :=
  haveI := Classical.decEq G.Index
  TensorProduct.finsuppScalarRight A.zeroHomology A.zeroHomology N G.Index

theorem coefficientsEquiv_lTensor (N : Type u) [AddCommGroup N] [Module A.zeroHomology N]
    (t : N ⊗[A.zeroHomology] G.LinearModule) :
    coefficientsEquiv G N (G.linearD.lTensor N t) =
      G.linearDWith N (coefficientsEquiv G N t) := by
  suffices (coefficientsEquiv G N).toLinearMap ∘ₗ G.linearD.lTensor N =
      G.linearDWith N ∘ₗ (coefficientsEquiv G N).toLinearMap from LinearMap.congr_fun this t
  refine TensorProduct.ext' fun y z => ?_
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
  | single i c =>
    have h : coefficientsEquiv G N (y ⊗ₜ Finsupp.single i c) = Finsupp.single i (c • y) := by
      ext j
      classical
      by_cases hj : i = j
      · subst hj; simp [coefficientsEquiv]
      · simp [coefficientsEquiv, Finsupp.single_eq_of_ne (Ne.symm hj)]
    refine Finsupp.ext fun j => ?_
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, h,
      FreeGenerators.linearDWith_single, FreeGenerators.linearD_single]
    simp [coefficientsEquiv, smul_smul, mul_comm c]

/-- A tensored chain of one degree vanishes outside that degree. -/
theorem coefficientsEquiv_subtype_apply (N : Type u) [AddCommGroup N] [Module A.zeroHomology N]
    (d : ℕ) (c : N ⊗[A.zeroHomology] G.linearPiece d) (i : G.Index) (hi : G.degree i ≠ d) :
    coefficientsEquiv G N ((G.linearPiece d).subtype.lTensor N c) i = 0 := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul y z => simp [coefficientsEquiv, (G.mem_linearPiece).1 z.2 i hi]

/-- Tensoring keeps the pieces inside the complex. -/
theorem injective_lTensor_subtype (N : Type u) [AddCommGroup N] [Module A.zeroHomology N]
    (d : ℕ) : Function.Injective ((G.linearPiece d).subtype.lTensor N) := by
  classical
  let r : G.LinearModule →ₗ[A.zeroHomology] G.linearPiece d :=
    Finsupp.restrictDom A.zeroHomology A.zeroHomology {i | G.degree i = d}
  have hr : r.comp (G.linearPiece d).subtype = LinearMap.id :=
    Finsupp.restrictDom_comp_subtype {i | G.degree i = d}
  refine Function.LeftInverse.injective (g := r.lTensor N) fun c => ?_
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hr, LinearMap.lTensor_id,
    LinearMap.id_apply]

variable [Algebra ℚ k]

theorem linearDiff_subtype (d : ℕ) :
    (G.linearPiece d).subtype.comp (G.linearDiff d) =
      G.linearD.comp (G.linearPiece (d + 1)).subtype :=
  LinearMap.ext fun z => G.coe_linearDiff z

/-- Exactness of the complex with coefficients in every module gives exactness after tensoring. -/
theorem isExactAfterTensor
    (h : ∀ (N : Type u) [AddCommGroup N] [Module A.zeroHomology N] (d : ℕ), 2 ≤ d →
      ∀ z : G.Index →₀ N, (∀ i, G.degree i ≠ d → z i = 0) → G.linearDWith N z = 0 →
        ∃ w : G.Index →₀ N, (∀ i, G.degree i ≠ d + 1 → w i = 0) ∧ G.linearDWith N w = z) :
    IsExactAfterTensor G := by
  intro N _ _ d c
  have hD : ∀ e (q : N ⊗[A.zeroHomology] G.linearPiece (e + 1)),
      coefficientsEquiv G N ((G.linearPiece e).subtype.lTensor N ((G.linearDiff e).lTensor N q)) =
        G.linearDWith N (coefficientsEquiv G N ((G.linearPiece (e + 1)).subtype.lTensor N q)) :=
    fun e q => by
      rw [← coefficientsEquiv_lTensor, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
        linearDiff_subtype, LinearMap.lTensor_comp, LinearMap.comp_apply]
  refine ⟨fun hc => ?_, ?_⟩
  · obtain ⟨w, hw, hwz⟩ := h N (d + 2) (by omega) _
      (coefficientsEquiv_subtype_apply G N (d + 2) c)
      (by rw [← hD, hc, map_zero, map_zero])
    classical
    refine ⟨∑ i ∈ w.support.attach, w i.1 ⊗ₜ[A.zeroHomology]
      (⟨Finsupp.single i.1 1, (G.mem_linearPiece).2 fun j hj => Finsupp.single_eq_of_ne fun e =>
        Finsupp.mem_support_iff.1 i.2 (hw i.1 (e ▸ hj))⟩ : G.linearPiece (d + 3)), ?_⟩
    refine injective_lTensor_subtype G N (d + 2) ((coefficientsEquiv G N).injective ?_)
    rw [hD, ← hwz]
    refine congrArg (G.linearDWith N) ((coefficientsEquiv G N).symm.injective ?_)
    rw [LinearEquiv.symm_apply_apply, map_sum]
    conv_rhs => rw [← w.sum_single, Finsupp.sum, map_sum]
    simp only [LinearMap.lTensor_tmul, Submodule.subtype_apply]
    rw [Finset.sum_attach w.support fun i => w i ⊗ₜ[A.zeroHomology] Finsupp.single i
      (1 : A.zeroHomology)]
    exact Finset.sum_congr rfl fun i _ =>
      (TensorProduct.finsuppScalarRight_symm_apply_single i (w i)).symm
  · rintro ⟨e, rfl⟩
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      show (G.linearDiff (d + 1)).comp (G.linearDiff (d + 2)) = 0 from LinearMap.ext fun z =>
        Subtype.ext (by simp [FreeGenerators.coe_linearDiff, G.linearD_linearD]),
      LinearMap.lTensor_zero, LinearMap.zero_apply]

/-- Perfect differentials of amplitude `[0, 1]` make the linear complex exact above degree one
after every tensor product. -/
theorem isExactAfterTensor_of_isPerfectOfTorAmplitude
    (hA : DGModule.IsPerfectOfTorAmplitude (DG.differentials A) 0 1) :
    IsExactAfterTensor G := by
  obtain ⟨Q, hQ, -, hamp⟩ := hA
  exact isExactAfterTensor G fun N _ _ d hd z hz hzd =>
    G.exists_linearDWith_eq hQ hamp N hd z hz hzd

/-- Over a Noetherian `H₀`, perfect differentials make the homology of the linear complex finitely
generated in degree one. -/
theorem isFiniteDegreeOne_of_isPerfectOfTorAmplitude [IsNoetherianRing A.zeroHomology]
    (hA : DGModule.IsPerfectOfTorAmplitude (DG.differentials A) 0 1) :
    IsFiniteDegreeOne G := by
  classical
  obtain ⟨Q, hQ, hfin, -⟩ := hA
  obtain ⟨s, hs, hspan⟩ := G.exists_finset_linearD hQ hfin 1
  refine ⟨s.card, fun j => (s.equivFin.symm j).1, fun j =>
    ⟨(G.mem_linearPiece).2 (hs _ (s.equivFin.symm j).2).1, (hs _ (s.equivFin.symm j).2).2⟩,
    fun w hw hdw => ?_⟩
  obtain ⟨η, hη, hmem⟩ := hspan w ((G.mem_linearPiece).1 hw) hdw
  rw [show (s : Set G.LinearModule) = Set.range fun j => (s.equivFin.symm j).1 by
    refine Set.ext fun v => ⟨fun hv => ⟨s.equivFin ⟨v, hv⟩, by simp⟩, ?_⟩
    rintro ⟨j, rfl⟩
    exact (s.equivFin.symm j).2, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact ⟨c, η, (G.mem_linearPiece).2 hη, by rw [hc]; abel⟩

/-- **Split pairs of a quasi-smooth algebra.** If `H₀` is Noetherian and the differentials are
perfect of Tor amplitude `[0, 1]`, there are split pairs near every prime. -/
theorem exists_splitPairs_of_isPerfectOfTorAmplitude [IsNoetherianRing A.zeroHomology]
    (hA : DGModule.IsPerfectOfTorAmplitude (DG.differentials A) 0 1) {n : ℕ}
    (x : Fin n → A.zeroCycles) (hx : Function.Surjective (Presentation.classMap x))
    (p : Ideal A.zeroHomology) [p.IsPrime] :
    ∃ g ∉ p, Nonempty (SplitPairs G x g) :=
  exists_splitPairs G x hx (isExactAfterTensor_of_isPerfectOfTorAmplitude G hA)
    (isFiniteDegreeOne_of_isPerfectOfTorAmplitude G hA) p

end DerivedGeometry.Amplitude
