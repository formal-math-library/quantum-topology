import Canon.Lemmas.BandInsulator.SymbolOp

/-!
# Operators with Bloch symbols act fibre by fibre on Bloch transforms

A lattice operator with a Bloch symbol over a symmetry carries a lattice function with continuous
Bloch transform `F` to the one with Bloch transform `g χ ↦ U χ (F χ)`, and this characterises the
symbol.

## Main results

* `AltlandZirnbauer.LatticeSymmetry.hasBlochSymbol_iff_fourierCoefficient`: symbols by their action
  on continuous Bloch transforms.
-/

noncomputable section

open KTheory
open scoped Matrix

namespace AltlandZirnbauer.LatticeSymmetry

open FreeFermion (cjVec)

variable {d : ℕ} (σ : LatticeSymmetry d) {m m' : ℕ}

/-- The function supported at `n` with value `v` has the Bloch transform `χ ↦ χ(n) v`. -/
lemma point_apply_eq_fourierCoefficient (n l : σ.translations) (v : EuclideanSpace ℂ (Fin m)) :
    (σ.point n v : σ.translations → EuclideanSpace ℂ (Fin m)) l =
      σ.fourierCoefficient (fun χ => ((χ n : Circle) : ℂ) • v) l := by
  classical
  have hF : Continuous fun χ : σ.Torus => ((χ n : Circle) : ℂ) • v :=
    (σ.charFun n).continuous.smul continuous_const
  ext i
  refine Eq.trans ?_ (σ.fourierCoefficient_apply ⟨_, hF⟩ (v i • σ.charFun n) i
    (fun χ => by simp [charFun_apply, mul_comm]) l).symm
  rw [← component_apply, component_point, map_smul, coefficients_charFun]

/-- The components of a lattice function with continuous Bloch transform are the coefficients of
the components of the transform. -/
lemma component_eq_coefficients {f : σ.LatticeSpace m} {F : σ.Torus → EuclideanSpace ℂ (Fin m)}
    (hF : Continuous F)
    (hf : ∀ l, (f : σ.translations → EuclideanSpace ℂ (Fin m)) l = σ.fourierCoefficient F l)
    (j : Fin m) :
    σ.component j f =
      σ.coefficients ⟨fun χ => F χ j, (PiLp.continuous_apply 2 _ j).comp hF⟩ := by
  refine lp.ext (funext fun l => ?_)
  rw [component_apply, hf]
  exact σ.fourierCoefficient_apply ⟨F, hF⟩ _ j (fun _ => rfl) l

/-- The operator of a symbol acts on continuous Bloch transforms fibre by fibre. -/
lemma symbolOp_eq_fourierCoefficient (g : σ.sym) (K : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ))
    {f : σ.LatticeSpace m} {F : σ.Torus → EuclideanSpace ℂ (Fin m)} (hF : Continuous F)
    (hf : ∀ l, (f : σ.translations → EuclideanSpace ℂ (Fin m)) l = σ.fourierCoefficient F l)
    (l : σ.translations) :
    (σ.symbolOp g K f : σ.translations → EuclideanSpace ℂ (Fin m')) l =
      σ.fourierCoefficient (fun χ => symbolMap (K (σ.momentumAct g⁻¹ χ)) (σ.anti g)
        (F (σ.momentumAct g⁻¹ χ))) l := by
  have hG : Continuous fun χ => symbolMap (K (σ.momentumAct g⁻¹ χ)) (σ.anti g)
      (F (σ.momentumAct g⁻¹ χ)) :=
    (σ.continuous_symbolMap K.continuous (σ.anti g)).comp
      ((σ.momentumAct g⁻¹).continuous.prodMk (hF.comp (σ.momentumAct g⁻¹).continuous))
  have hj : ∀ j, σ.component j (σ.twistOp g f) = σ.coefficients (σ.twistFun g
      ⟨fun χ => F χ j, (PiLp.continuous_apply 2 _ j).comp hF⟩) := fun j =>
    lp.ext (funext fun l => by
      rw [component_twistOp, σ.component_eq_coefficients hF hf, coefficients_twistFun])
  ext i
  refine Eq.trans ?_ (σ.fourierCoefficient_apply ⟨_, hG⟩
    (∑ j, σ.entry (K.comp (σ.momentumAct g⁻¹)) i j * σ.twistFun g
      ⟨fun χ => F χ j, (PiLp.continuous_apply 2 _ j).comp hF⟩) i (fun χ => ?_) l).symm
  · rw [← component_apply, symbolOp, component_mulOp, map_sum]
    simp only [hj, scalarOp_coefficients]
  · simp only [ContinuousMap.sum_apply, ContinuousMap.mul_apply, entry_apply, twistFun_apply,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk, symbolMap, Matrix.mulVec, dotProduct,
      signConj_anti]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases σ.anti g <;> simp [cjVec]

/-- An operator has the Bloch symbol `U` over `g` exactly when it carries every lattice function
with a continuous Bloch transform `F` to the one with Bloch transform `g χ ↦ U χ (F χ)`; the
operator and the symbol are continuous and linear or conjugate-linear as `g` says. -/
theorem hasBlochSymbol_iff_fourierCoefficient (g : σ.sym)
    {A : σ.LatticeSpace m → σ.LatticeSpace m'}
    {U : σ.Torus → EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (Fin m')}
    (hA : Continuous A) (hadd : ∀ f f', A (f + f') = A f + A f')
    (hsmul : ∀ (z : ℂ) (f), A (z • f) = signConj (σ.antiunitary g) z • A f)
    (hU : Continuous fun p : σ.Torus × EuclideanSpace ℂ (Fin m) => U p.1 p.2)
    (hUadd : ∀ χ v w, U χ (v + w) = U χ v + U χ w)
    (hUsmul : ∀ χ (z : ℂ) (v), U χ (z • v) = signConj (σ.antiunitary g) z • U χ v) :
    σ.HasBlochSymbol g A U ↔
      ∀ (f : σ.LatticeSpace m) (F : σ.Torus → EuclideanSpace ℂ (Fin m)), Continuous F →
        (∀ l, (f : σ.translations → EuclideanSpace ℂ (Fin m)) l = σ.fourierCoefficient F l) →
        ∀ l, (A f : σ.translations → EuclideanSpace ℂ (Fin m')) l = σ.fourierCoefficient
          (fun χ => U (σ.momentumAct g⁻¹ χ) (F (σ.momentumAct g⁻¹ χ))) l := by
  refine ⟨fun h f F hF hf l => ?_, fun h => ⟨hU, fun n v l => ?_, hA, hadd, hsmul, hUadd, hUsmul⟩⟩
  · obtain ⟨K, rfl, hK⟩ := σ.exists_eq_symbolOp g hadd hsmul hA h
    rw [σ.symbolOp_eq_fourierCoefficient g K hF hf]
    simp only [hK]
  · exact h _ _ ((σ.charFun n).continuous.smul continuous_const)
      (fun l => σ.point_apply_eq_fourierCoefficient n l v) l

end AltlandZirnbauer.LatticeSymmetry

end
