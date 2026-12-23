/-
The universal class of the circle on the three-torus.
-/
import Canon.Lemmas.ChernSimons.UniversalClass.Cocycle
import Canon.Lemmas.ChernSimons.UniversalClass.Independence
import Canon.Lemmas.ChernSimons.CircleLevel.NormalisedForm
import Canon.Lemmas.FurtherTheory.ChernSimons.TorusTransgression

/-!
# The universal class of the circle on the three-torus

The base of the universal bundle of the circle has a smooth four-cycle with the period two.  For the
connections of the rotating potential on the three-torus there are maps to the universal bundle over a
constant map, and others that pull the universal connection back to the given one.

## Main results

* `ChernSimons.UniversalData.exists_cycle`: the four-cycle.
* `ChernSimons.UniversalData.exists_torusData`: the data over a constant map.
* `ChernSimons.UniversalData.exists_torusConnectionMap`: a map that pulls the connection back.
-/

open Bundle MulOpposite Manifold AlgebraicTopology
open scoped Manifold ContDiff Real
open ChernSimons.TrivialisedFields (product isSmooth_product)
open ChernSimons.CircleAction

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.UniversalData

variable {lam : singularCohomologyB ℤ (MilnorJoin.Base Circle) ℤ 4}
  (D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle) lam)

open CircleLevel.TorusBundle (circleLoop squareForm pullback_squareForm cubeChain
  toSingularChain_cubeChain model) in
/-- The base has a smooth four-cycle on which the form and the class have the value two. -/
theorem exists_cycle (hD : D.form = CircleLevel.levelForm) :
    ∃ V, chainBoundary 3 V = 0 ∧ chainIntegral D.IB D.chernWeilForm V = 2 ∧
      D.cocycle.1 V = 2 := by
  obtain ⟨K, hK, hKg, hKA⟩ := D.exists_connectionMap (𝓡 4) (by simp [HasDimensionAtMost]) model
    circleLoop.bundle circleLoop.isSmooth _ circleLoop.isConnection
  obtain ⟨f, hf, hfK⟩ := circleLoop.isSmooth.exists_baseMap D.isSmooth hK hKg
  have hz : IsFundamentalCycle (FlatTorus.orientation 4) (toSingularChain 4 cubeChain) := by
    rw [toSingularChain_cubeChain]
    exact FlatTorus.isFundamentalCycle_cubeCycle 3
  have hb : chainBoundary 3 (pushChain hf 4 cubeChain) = 0 := by
    rw [chainBoundary_pushChain, chainBoundary_eq_zero hz, map_zero]
  have h := FurtherTheory.Transgression.pullback_proj_pullback_base (k := 1) D.form D.isConnection
    D.pullback_chernWeilForm circleLoop.isSmooth hK hf hfK
  have e : pullback (𝓡 4) D.IB f D.chernWeilForm = squareForm := by
    refine sub_eq_zero.1 (eq_zero_of_pullback_eq_zero circleLoop.bundle.surjective_proj
      (fun p => circleLoop.isSmooth.surjective_mfderiv_proj p) (funext fun p =>
        ContinuousAlternatingMap.ext fun v => sub_eq_zero.2 (DFunLike.congr_fun (congrFun
          (h.trans (Eq.trans ?_ pullback_squareForm.symm)) p) v)))
    rw [← hD]
    exact congrArg _ (funext hKA)
  have h2 : chainIntegral D.IB D.chernWeilForm (pushChain hf 4 cubeChain) = 2 := by
    rw [chainIntegral_pushChain, e, CircleLevel.chainIntegral_squareForm hz]
  have h3 := D.cochain_boundary (pushChain hf 4 cubeChain)
  rw [hb, map_zero, h2] at h3
  exact ⟨_, hb, h2, by exact_mod_cast (sub_eq_zero.1 h3.symm).symm⟩

/-- For the amplitude `√(π / 2)` the number `c² / 2π` is a quarter; twice it is not an integer. -/
theorem coe_quarter_add_ne_zero : ((Real.sqrt (π / 2) ^ 2 / (2 * π) : ℝ) : AddCircle (1 : ℝ)) +
    ((Real.sqrt (π / 2) ^ 2 / (2 * π) : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
  have h : Real.sqrt (π / 2) ^ 2 / (2 * π) = 1 / 4 := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    norm_num
  rw [h, ← AddCircle.coe_add]
  intro h0
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h0
  rw [zsmul_one] at hn
  have : 2 * n = 1 := by exact_mod_cast (show (2 * n : ℝ) = 1 by linarith)
  omega

/-- For a constant map there is a chain `W` of the formula with every number `N` on which the form has
the value two; so has the class, modulo `N`. -/
theorem exists_chain (hD : D.form = CircleLevel.levelForm) (b : D.B)
    (z : SmoothSimplex (𝓡 3) (FlatTorus 3) 3 →₀ ℤ) (N : ℕ) :
    ∃ W, chainBoundary 3 W = N • pushChain (f := fun _ : FlatTorus 3 => b) contMDiff_const 3 z ∧
      chainIntegral D.IB D.chernWeilForm W = 2 ∧ ∃ m : ℤ, D.cocycle.1 W = N * m + 2 := by
  obtain ⟨W, hW, hW₀⟩ := exists_constantChain (k := 1) D.chernWeilForm b z
  obtain ⟨V, hV, hV₂, ha⟩ := D.exists_cycle hD
  refine ⟨N • W + V, ?_, ?_, D.cocycle.1 W, ?_⟩
  · rw [map_add, map_nsmul, hV, add_zero]
    exact congrArg _ hW
  · rw [map_add, map_nsmul, hV₂]
    exact (congrArg (fun t => N • t + 2) hW₀).trans (by simp)
  · rw [map_add, map_nsmul, ha, nsmul_eq_mul]

/-- A map to the universal bundle over a constant map, with the Chern–Simons form of the formula, for
the connection of amplitude `c`. -/
theorem exists_torusData (hD : D.form = CircleLevel.levelForm) (c : ℝ) :
    ∃ γ ∈ (product Circle (FlatTorus 3)).smoothMaps ((𝓡 3).prod (𝓡 1)) D.IP D.bundle,
      ∃ (b : D.B) (α : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ)
      (z : SmoothSimplex (𝓡 3) (FlatTorus 3) 3 →₀ ℤ),
      (∀ p, b = D.bundle.proj (γ p)) ∧
      pullback ((𝓡 3).prod (𝓡 1)) (𝓡 3) (product Circle (FlatTorus 3)).proj α =
        LieGroup.chernSimonsForm (k := 1) (𝒜 := ⊤) D.form
          ⟨fun p ↦ D.connection (γ p) ∘L mfderiv ((𝓡 3).prod (𝓡 1)) D.IP γ p,
            AffineSubspace.mem_top _ _ _⟩
          ⟨torusConnection c, AffineSubspace.mem_top _ _ _⟩ ∧
      IsFundamentalCycle (FlatTorus.orientation 3) (toSingularChain 3 z) ∧
      ((Manifold.integral (𝓡 3) (FlatTorus.orientation 3) α : ℝ) : AddCircle (1 : ℝ)) =
        ((c ^ 2 / (2 * π) : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨γ, b, α, -, hγ, hγg, hb, hα, -, x, -, -, hv⟩ :=
    FurtherTheory.Transgression.exists_constantMap_torus D hD c
  refine ⟨γ, ⟨hγ, hγg⟩, b, α, x.chain, hb, hα, x.isFundamentalCycle, ?_⟩
  rw [← hv, chainIntegral_eq_integral x.isFundamentalCycle
    (FurtherTheory.Transgression.isSmoothForm_form (k := 1)
      (PrincipalBundle.isConnection_comp_mfderiv (isSmooth_product (𝓡 1) Circle (𝓡 3)) hγ hγg
        D.isConnection) (isConnection_torusConnection c) D.form hα)]

/-- A map to the universal bundle that pulls the universal connection back to the connection of
amplitude `c`, with its map of bases; the Chern–Simons form of the two connections is zero. -/
theorem exists_torusConnectionMap (c : ℝ) :
    ∃ γ ∈ (product Circle (FlatTorus 3)).smoothMaps ((𝓡 3).prod (𝓡 1)) D.IP D.bundle,
      ∃ (f : FlatTorus 3 → D.B) (_ : ContMDiff (𝓡 3) D.IB ∞ f),
      (∀ p, f ((product Circle (FlatTorus 3)).proj p) = D.bundle.proj (γ p)) ∧
      pullback ((𝓡 3).prod (𝓡 1)) (𝓡 3) (product Circle (FlatTorus 3)).proj 0 =
        LieGroup.chernSimonsForm (k := 1) (𝒜 := ⊤) D.form
          ⟨fun p ↦ D.connection (γ p) ∘L mfderiv ((𝓡 3).prod (𝓡 1)) D.IP γ p,
            AffineSubspace.mem_top _ _ _⟩
          ⟨torusConnection c, AffineSubspace.mem_top _ _ _⟩ := by
  obtain ⟨γ, hγ, hγg, hγA⟩ := D.exists_connectionMap (𝓡 3) (by simp [HasDimensionAtMost])
    ((𝓡 3).prod (𝓡 1)) (product Circle (FlatTorus 3)) (isSmooth_product (𝓡 1) Circle (𝓡 3)) _
    (isConnection_torusConnection c)
  obtain ⟨f, hf, hfγ⟩ := (isSmooth_product (𝓡 1) Circle (𝓡 3)).exists_baseMap D.isSmooth hγ hγg
  refine ⟨γ, ⟨hγ, hγg⟩, f, hf, hfγ, (pullback_zero _).trans ?_⟩
  refine (FurtherTheory.Transgression.chernSimonsForm_self (isConnection_torusConnection c)
    D.form).symm.trans ?_
  congr 2
  exact (funext hγA).symm

end ChernSimons.UniversalData
