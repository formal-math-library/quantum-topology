import Canon.Bridge.Proofs.InfinityCat.CatLimits.RightFibrationKan
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.LinearTransform.RightAdjointValue
import Canon.Lemmas.InfinityCat.SupSquare

/-!
# Values of a right adjoint move along invertible edges

A right fibration over an infinity-category is conservative, so the comma category over an object
reflects invertibility along its projection.  Hence a pair joined to a value of a right adjoint by
an invertible edge and a square over that object is a value as well.

## Main results

* `InfinityCat.IsRightFibration.isConservative`
* `InfinityCat.IsRightAdjointValue.of_square`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

variable {C E : SSet.{u}}

/-- A right fibration over a quasicategory is conservative. -/
theorem IsRightFibration.isConservative {X B : SSet.{u}} [Quasicategory B] {q : X ⟶ B}
    (hq : IsRightFibration q) : IsConservative q := by
  have : Quasicategory B.op := SSet.JoyalHorn.quasicategory_op
  rw [← isConservative_opFunctor_map_iff]
  refine isConservative_of_leftFibrations (SSet.IsRightFibration_o.leftFibrations_op ?_)
  exact fun n i hi => ⟨fun {f g} sq => by
    obtain ⟨σ, h₁, h₂⟩ := hq n i hi f g sq.w
    exact ⟨⟨⟨σ, h₁, h₂⟩⟩⟩⟩

variable {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {hC : C ⟶ E} {h : hC ≫ qE = qC}

/-- A pair joined to a value of a right adjoint by an invertible edge, compatibly with the
counit edges by a square over their common end, is a value at that end. -/
theorem IsRightAdjointValue.of_square [InnerFibration qE] [InnerFibration qC]
    {c₀ c₁ : C _⦋0⦌} {e₀ e₁ : E _⦋1⦌} (hv₁ : IsRightAdjointValue hC h c₁ e₁) (d : Δ[1] ⟶ C)
    (S : Δ[1] ⊗ Δ[1] ⟶ E) (y₀ : E _⦋0⦌)
    (hd : d ≫ qC = SSet.const (NDelta.corolla 1)) (hS : S ≫ qE = SSet.const (NDelta.corolla 1))
    (hS₀ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ S = d ≫ hC)
    (hS₁ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ S = SSet.const y₀)
    (hd₀ : d.app _ (stdSimplex.obj₀Equiv.symm 0) = c₀)
    (hd₁ : d.app _ (stdSimplex.obj₀Equiv.symm 1) = c₁)
    (he₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ S = SSet.yonedaEquiv.symm e₀)
    (he₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ S = SSet.yonedaEquiv.symm e₁)
    (hdi : IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv d))) :
    IsRightAdjointValue hC h c₀ e₀ := by
  obtain ⟨y, z₁, hz₁, hc₁, hz₁e⟩ := hv₁
  have hy : y.1 = y₀ := (eq_end_of_pointsCylinder _
    ((SSet.yonedaEquiv.eq_symm_apply.2 hz₁e).trans he₁.symm)).trans (snd_const_one_app hS₁ 1)
  subst hy
  have : Quasicategory (deltaUnderlying 1 qE : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre qC (NDelta.corolla 1) : SSet.{u}) := quasicategory_fibre _ _
  have := quasicategory_comma (hC := hC) (h := h) y
  obtain ⟨p, hpd, hpe⟩ := exists_commaEdge (h := h) d S hd hS hS₀ hS₁
  let π := pullback.snd (altSliceOver.forget (SSet.const y : Δ[0] ⟶ _))
    (fibreMap hC h (NDelta.corolla 1))
  have hp₁ : p.app _ (stdSimplex.obj₀Equiv.symm 1) = z₁ := by
    refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) (altSliceOver_vertex_ext ?_)
      (Subtype.ext ?_)
    · rw [← cancel_mono (deltaUnderlying 1 qE).ι, Category.assoc, Category.assoc, hpe, he₁]
      exact (congrArg SSet.yonedaEquiv.symm hz₁e.symm).trans (Equiv.symm_apply_apply _ _)
    · refine Eq.trans ?_ hc₁.symm
      rw [← hd₁, ← hpd]
      rfl
  have hconv : IsConservative π :=
    ((liftsHomotopiesFromOne_forget_const y).of_isPullback
      (IsPullback.of_hasPullback _ _)).isRightFibration.isConservative
  obtain ⟨e, he, hei⟩ := exists_invertible_fibre_edge (q := qC) (s := NDelta.corolla 1) hdi (by
    rw [Edge.mk'_edge, ← SSet.yonedaEquiv_comp, hd]
    exact yonedaEquiv_const_edge _)
  let P : Edge (p.app _ (stdSimplex.obj₀Equiv.symm 0)) z₁ :=
    Edge.mk (SSet.yonedaEquiv p) (δ_one_yonedaEquiv p) ((δ_zero_yonedaEquiv p).trans hp₁)
  have hPi : IsInvertibleEdge P := by
    refine hconv P (isInvertibleEdge_of_edge_eq ?_ hei)
    refine Subtype.ext (he.trans ?_)
    rw [← hpd, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    rfl
  refine ⟨y, p.app _ (stdSimplex.obj₀Equiv.symm 0), (isStronglyFinal_iff_isHomTerminal _).1
    (((isStronglyFinal_iff_isHomTerminal z₁).2 hz₁).of_edge_to hPi), ?_, ?_⟩
  · rw [← hd₀, ← hpd]
    rfl
  · rw [← SSet.yonedaEquiv.eq_symm_apply]
    exact (hpe 0).trans he₀

end InfinityCat
