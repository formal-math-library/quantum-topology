/-
The cup form of a surface with a map of degree one to the torus.
-/
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.BordismPresentation.Signature.Model.CircleClass
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.RealFundamentalClass

/-!
# The value of two classes from one point

Two maps to the circle give a map of a closed oriented surface to the torus.  When some point is
the only one over its image and the map preserves orientation there, the cup product of the two
classes takes the value `1` on a fundamental cycle.

## Main results

* `BordismPresentation.SignatureLayer.cupValue_eq_one`.
-/

open Module AlgebraicTopology Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismPresentation.SignatureLayer

/-- Every point of the flat torus is interior. -/
theorem isInteriorPoint_flatTorus (y : FlatTorus 2) : (𝓡 2).IsInteriorPoint y :=
  BoundarylessManifold.isInteriorPoint

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]

/-- **The value of two classes from one point.** -/
theorem cupValue_eq_one {o : Manifold.Orientation I X} {σ : singularChain X 2}
    (hσ : IsFundamentalCycle o σ) (hc : singularChainBoundary X 2 σ = 0)
    {B : LinearMap.BilinForm ℝ (singularCohomologyB ℝ X ℝ 1)}
    (hB : ∀ φ ψ : singularCocyclesB ℝ X ℝ 1,
      B (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ)
    (a q : C(X, UnitAddCircle)) (x : X) (hx : I.IsInteriorPoint x)
    (hd : MDifferentiableAt I (𝓡 2) (FlatTorus.ofProd.comp (a.prodMk q)) x)
    (ho : o.PreservesAt (FlatTorus.orientation 2) (FlatTorus.ofProd.comp (a.prodMk q)) x)
    (huniq : ∀ y, a y = a x → q y = q x → y = x) :
    B (circleClass a) (circleClass q) = 1 := by
  let f : C(X, FlatTorus 2) := FlatTorus.ofProd.comp (a.prodMk q)
  have hn : finrank ℝ E = 2 := hσ.1
  have hinj : ∀ y, f y = f x → y = x := fun y h => huniq y
    (congrArg (fun t => FlatTorus.toProd t |>.1) h) (congrArg (fun t => FlatTorus.toProd t |>.2) h)
  have hloc : IsLocalCycleAt (FlatTorus.orientation 2) (singularChainPush 2 f σ) (f x) :=
    IsLocalCycleAt.push hn f hx (isInteriorPoint_flatTorus _) hd ho hinj
      ((isFundamentalCycle_iff.1 hσ).2.2 x hx)
  have hcf : singularChainBoundary (FlatTorus 2) 2 (singularChainPush 2 f σ) = 0 := by
    rw [singularChainBoundary_singularChainPush, hc, map_zero]
  have : ConnectedSpace (FlatTorus 2) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  obtain ⟨k, w, hw⟩ :=
    FlatTorus.isFundamentalCycle_fundamentalCycle.exists_boundary_eq_sub_zsmul (d := 1) hcf
  set z₀ := FlatTorus.fundamentalCycle
  have hz₀ : IsLocalCycleAt (FlatTorus.orientation 2) z₀ (f x) :=
    (isFundamentalCycle_iff.1 FlatTorus.isFundamentalCycle_fundamentalCycle).2.2 _
      (isInteriorPoint_flatTorus _)
  have hn₂ : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hk : k = 1 := by
    by_contra hk
    refine IsLocalCycleAt.zsmul_not_homologousRel_zero (d := 1) hn₂
      (isInteriorPoint_flatTorus _) hz₀ (sub_ne_zero.2 hk) ?_
    obtain ⟨e, u, hu, he⟩ := IsLocalCycleAt.homologousRel hn₂ (isInteriorPoint_flatTorus _)
      hz₀ hloc
    refine ⟨w - e, -u, Submodule.neg_mem _ hu, ?_⟩
    rw [map_sub, he, hw]
    module
  subst hk
  have key : ∀ v v', B (singularCohomologyB.map ℝ ℝ 1 f v) (singularCohomologyB.map ℝ ℝ 1 f v') =
      FlatTorus.periodForm ℝ v v' := by
    intro v v'
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ v'
    rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk, hB, coe_singularCocycleMap,
      coe_singularCocycleMap, cochainCup_eq_cochainCupAux, ← singularCochainMap_cochainCupAux,
      linearCombination_singularCochainMap_eq, FlatTorus.periodForm_mk_mk,
      cochainCup_eq_cochainCupAux]
    have h0 := linearCombination_cochainCupAux_boundary (R := ℝ) (LinearMap.mul ℝ ℝ)
      (p := 1) (q := 1) (N := 3) rfl φ.1 ψ.1 w
    rw [show singularCoboundary ℝ (FlatTorus 2) ℝ 1 φ.1 = 0 from LinearMap.mem_ker.1 φ.2,
      show singularCoboundary ℝ (FlatTorus 2) ℝ 1 ψ.1 = 0 from LinearMap.mem_ker.1 ψ.2, hw] at h0
    simp only [map_zero, Finsupp.linearCombination_zero, LinearMap.zero_apply, one_smul,
      smul_zero, add_zero, map_sub, sub_eq_zero] at h0
    exact h0
  have h₁ : circleClass a = singularCohomologyB.map ℝ ℝ 1 f (FlatTorus.windingClassOne ℝ) := by
    rw [show a = fstMap.comp (a.prodMk q) from rfl, circleClass_comp, circleClass_fst,
      show a.prodMk q = FlatTorus.toProd.comp f from rfl, singularCohomologyB.map_comp]
    rfl
  have h₂ : circleClass q = singularCohomologyB.map ℝ ℝ 1 f (FlatTorus.windingClassTwo ℝ) := by
    rw [show q = sndMap.comp (a.prodMk q) from rfl, circleClass_comp, circleClass_snd,
      show a.prodMk q = FlatTorus.toProd.comp f from rfl, singularCohomologyB.map_comp]
    rfl
  rw [h₁, h₂, key, FlatTorus.periodForm_windingClassOne_windingClassTwo]

end BordismPresentation.SignatureLayer
