/-
Diffeomorphic degree shifts of one decorated cobordism.
-/
import Canon.Lemmas.CGP.DegreeShift
import Canon.Lemmas.CGP.DiffeomorphicEquivalence

/-!
# Diffeomorphic degree shifts

A degree shift of a decorated cobordism with the zero class takes the difference of the values
of the function on every path between two base points of the outgoing end.  A diffeomorphism
fixes those base points, so diffeomorphic degree shifts have the same differences.

## Main results

* `CGP.DecoratedCobordism.sub_eq_sub_of_isDiffeomorphic_degreeShift`: the equality.
-/

open AlgebraicTopology Set

noncomputable section

namespace CGP.DecoratedCobordism

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r}

/-- If two degree shifts of a decorated cobordism with the zero class are diffeomorphic and a path
off the graph joins the `i`-th and `j`-th base points of the outgoing end, then the two functions
have the same difference at `j` and `i`. -/
theorem sub_eq_sub_of_isDiffeomorphic_degreeShift {M : DecoratedCobordism S S'}
    (hM : M.cohomologyClass = 0)
    {φ φ' : Fin S'.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {i j : Fin S'.numComponentsB} {x y : ↥(M.graph.support)ᶜ} (γ : Path x y)
    (hx : M.toBordismB.outEnd (S'.base i) = (x : M.toBordismB.carrier))
    (hy : M.toBordismB.outEnd (S'.base j) = (y : M.toBordismB.carrier))
    (h : (M.degreeShift φ).IsDiffeomorphic (M.degreeShift φ')) :
    φ j - φ i = φ' j - φ' i := by
  obtain ⟨ψ, hψ, -, ⟨ι, hι, hιψ, hc⟩, -⟩ := h
  have hmem : ∀ {z : ↥(M.graph.support)ᶜ} {k},
      M.toBordismB.outEnd (S'.base k) = (z : M.toBordismB.carrier) → z ∈ M.graph.basePoints :=
    fun {z k} hz => Or.inr ⟨_, mem_range_self k, hz⟩
  have hfix : ∀ {z : ↥(M.graph.support)ᶜ} {k},
      M.toBordismB.outEnd (S'.base k) = (z : M.toBordismB.carrier) →
        M.toBordismB.outEnd (S'.base k) = (ι z).1 :=
    fun {z k} hz => ((hιψ z).trans ((congrArg ψ hz.symm).trans (hψ.apply_outEnd _))).symm
  have key : ∀ (θ : Fin S'.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      {a b : ↥(M.graph.support)ᶜ} (ha : M.toBordismB.outEnd (S'.base i) = a.1)
      (hb : M.toBordismB.outEnd (S'.base j) = b.1) (δ : Path a b),
      relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) M.graph.basePoints
        (hmem ha) (hmem hb) δ (M.cohomologyClass + M.shiftClass θ) = θ j - θ i := by
    intro θ a b ha hb δ
    rw [hM, zero_add, shiftClass, relativeCohomology.evalPath_coboundaryClass,
      M.outFunction_outEnd θ ha, M.outFunction_outEnd θ hb, S'.componentIndex_base,
      S'.componentIndex_base]
  refine ((key φ hx hy γ).symm.trans ?_).trans (key φ' (hfix hx) (hfix hy) (γ.map ι.continuous))
  refine (congrArg (relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    M.graph.basePoints (hmem hx) (hmem hy) γ) hc.symm).trans ?_
  exact relativeCohomology.evalPath_map ι hι (hmem hx) (hmem hy) γ _

end CGP.DecoratedCobordism
