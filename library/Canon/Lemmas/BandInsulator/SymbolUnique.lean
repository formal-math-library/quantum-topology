import Canon.Lemmas.BandInsulator.SymbolOp

/-!
# Bloch symbols are unique and compose

An operator has at most one Bloch symbol over a symmetry, and for semilinear continuous operators
the symbol of a composite is the composite of the symbols, the outer one at the moved momentum.

## Main results

* `AltlandZirnbauer.LatticeSymmetry.HasBlochSymbol.unique`: uniqueness.
* `AltlandZirnbauer.LatticeSymmetry.HasBlochSymbol.comp`: composition.
-/

noncomputable section

open KTheory
open scoped Matrix

namespace AltlandZirnbauer.LatticeSymmetry

open FreeFermion (cj cjVec)

variable {d : ℕ} {σ : LatticeSymmetry d} {m m' m'' : ℕ}

/-- Symbols over a symmetry are equal when the operators agree at the functions supported at the
unit. -/
theorem HasBlochSymbol.eq_of_eq_point_one {g : σ.sym}
    {A A' : σ.LatticeSpace m → σ.LatticeSpace m'}
    {U U' : σ.Torus → EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (Fin m')}
    (h : σ.HasBlochSymbol g A U) (h' : σ.HasBlochSymbol g A' U')
    (hA : ∀ v, A (σ.point 1 v) = A' (σ.point 1 v)) : U = U' := by
  funext χ v
  have one_eq : ∀ θ : σ.Torus, ((σ.momentumAct g⁻¹ θ (1 : σ.translations) : Circle) : ℂ) = 1 :=
    fun θ => by
      rw [show σ.momentumAct g⁻¹ θ (1 : σ.translations) = 1 from
        MonoidHom.map_one (σ.momentumAct g⁻¹ θ : σ.translations →* Circle), Circle.coe_one]
  have hl : ∀ l, σ.fourierCoefficient (fun θ => U (σ.momentumAct g⁻¹ θ) v) l =
      σ.fourierCoefficient (fun θ => U' (σ.momentumAct g⁻¹ θ) v) l := fun l => by
    have e := h.2 1 v l
    rw [hA, h'.2 1 v l] at e
    simpa only [one_eq, one_smul] using e.symm
  have e := σ.eq_of_fourierCoefficient_eq
    (h.1.comp ((σ.momentumAct g⁻¹).continuous.prodMk continuous_const))
    (h'.1.comp ((σ.momentumAct g⁻¹).continuous.prodMk continuous_const)) hl
    (σ.momentumAct g χ)
  simpa only [Function.comp_apply, ← σ.momentumAct_mul, inv_mul_cancel, σ.momentumAct_one] using e

/-- An operator has at most one symbol over a symmetry. -/
theorem HasBlochSymbol.unique {g : σ.sym} {A : σ.LatticeSpace m → σ.LatticeSpace m'}
    {U U' : σ.Torus → EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (Fin m')}
    (h : σ.HasBlochSymbol g A U) (h' : σ.HasBlochSymbol g A U') : U = U' :=
  h.eq_of_eq_point_one h' fun _ => rfl

/-- The symbol of a composite of semilinear continuous operators is the composite of their
symbols, the outer one at the moved momentum. -/
theorem HasBlochSymbol.comp {g h : σ.sym} {A : σ.LatticeSpace m' → σ.LatticeSpace m''}
    {B : σ.LatticeSpace m → σ.LatticeSpace m'}
    (hA : ∀ f f', A (f + f') = A f + A f')
    (hA' : ∀ (c : ℂ) f, A (c • f) = signConj (σ.antiunitary g) c • A f) (hAc : Continuous A)
    (hB : ∀ f f', B (f + f') = B f + B f')
    (hB' : ∀ (c : ℂ) f, B (c • f) = signConj (σ.antiunitary h) c • B f) (hBc : Continuous B)
    {U : σ.Torus → EuclideanSpace ℂ (Fin m') → EuclideanSpace ℂ (Fin m'')}
    {V : σ.Torus → EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (Fin m')}
    (hU : σ.HasBlochSymbol g A U) (hV : σ.HasBlochSymbol h B V) :
    σ.HasBlochSymbol (g * h) (fun f => A (B f))
      fun χ v => U (σ.momentumAct h χ) (V χ v) := by
  obtain ⟨K, rfl, hK⟩ := σ.exists_eq_symbolOp g hA hA' hAc hU
  obtain ⟨L, rfl, hL⟩ := σ.exists_eq_symbolOp h hB hB' hBc hV
  let M : C(σ.Torus, Matrix (Fin m'') (Fin m) ℂ) :=
    ⟨fun χ => K (σ.momentumAct h χ) * cj (σ.anti g) (L χ),
      (K.continuous.comp (σ.momentumAct h).continuous).matrix_mul
        ((FreeFermion.continuous_cj _).comp L.continuous)⟩
  have hflag : σ.anti (g * h) = (σ.anti g ^^ σ.anti h) := by
    rcases Int.units_eq_one_or (σ.antiunitary g) with e | e <;>
      rcases Int.units_eq_one_or (σ.antiunitary h) with e' | e' <;> simp [anti, map_mul, e, e']
  have hval : ∀ χ v, U (σ.momentumAct h χ) (V χ v) = symbolMap (M χ) (σ.anti (g * h)) v :=
    fun χ v => by
      rw [hK, hL]
      simp only [symbolMap, M, ContinuousMap.coe_mk, hflag]
      rw [← FreeFermion.cj_mulVec, Matrix.mulVec_mulVec]
      congr 2
      cases σ.anti g <;> cases σ.anti h <;> simp [cjVec]
  have hM : (fun f => σ.symbolOp g K (σ.symbolOp h L f)) = σ.symbolOp (g * h) M :=
    funext fun f => σ.symbolOp_comp g h K L M (fun _ => rfl) f
  rw [hM, show (fun χ v => U (σ.momentumAct h χ) (V χ v)) =
    fun χ v => symbolMap (M χ) (σ.anti (g * h)) v from funext fun χ => funext (hval χ)]
  exact σ.hasBlochSymbol_symbolOp (g * h) M

end AltlandZirnbauer.LatticeSymmetry

end
