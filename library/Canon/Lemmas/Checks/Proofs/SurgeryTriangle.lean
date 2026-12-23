/-
Every framed knot in a closed oriented three-manifold has the surgery exact triangle.
-/
import Canon.Lemmas.Checks.Proofs.MorphismPairing
import Canon.Lemmas.Checks.SurgeryTriangleMaps
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Exterior
import Canon.Lemmas.FurtherProofs.GraphManifold.KnotExterior
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.SolidCurves

/-!
# The surgery exact triangle of a framed knot

The surgeries with coefficients `-1`, `0` and `∞` on a framed knot glue three solid tori to the
exterior of the knot.  So their hat Heegaard Floer homologies are the homologies of three complexes
of morphisms, from one type D structure of the exterior to those of the solid tori.

## Main results

* `Checks.SurgeryTriangle.isCFD_solidParam`: the type D structures of the solid tori.
* `Checks.SurgeryTriangle.isHatHomology_of_isCFD_exterior`: the homologies of the three surgeries.
* `Checks.SurgeryTriangle.exists_hasExactTriangle`: the surgery exact triangle.
-/

open scoped Manifold ContDiff Real
open Set Topology Manifold3 BorderedFloer.CurvePairing Published2.HatFloer
  FurtherProofs.GraphManifold
open BorderedFloer hiding torusPoint
open BorderedFloer.CurveExistence (isHomotopyEquivalent_symm isHomotopyEquivalent_trans)
open BorderedFloer.LoopExchange (isCFD_comp_swap)
open FurtherProofs.ImmersedCurves.FloerTheory.BorderedUniqueness (exists_isCFD
  isHomotopyEquivalent_twist)

noncomputable section

namespace Checks.SurgeryTriangle

/-! ### The solid tori -/

/-- A type D structure that is homotopy equivalent to the invariant is the invariant. -/
theorem isCFD_of_isHomotopyEquivalent {M : Type*} [TopologicalSpace M] [T2Space M] {bd : Set M}
    {φ : ℝ × ℝ → M} {G G' : Type*} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G']
    {N : TypeD G} {N' : TypeD G'} (h : IsCFD bd φ N) (hN : N'.IsHomotopyEquivalent N) :
    IsCFD bd φ N' := by
  obtain ⟨hb, g, C, U, a, b, l, m, p, edge, low, up, P, N'', h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  exact ⟨hb, g, C, U, a, b, l, m, p, edge, low, up, P, N'', h₁, h₂, h₃, h₄, h₅,
    isHomotopyEquivalent_trans hN h₆⟩

/-- The point of the torus with the coordinates `x` in the basis formed by the columns of `B`. -/
def basisPoint (B : Matrix (Fin 2) (Fin 2) ℤ) (x : ℝ × ℝ) : Circle × Circle :=
  Torus.monomialMap B (Circle.exp (2 * π * x.1), Circle.exp (2 * π * x.2))

/-- The basis of the boundary torus does not matter for a bordered manifold. -/
theorem isBorderedStructure_torusPoint {V : Type*} [TopologicalSpace V] {bd : Set V}
    {ψ : Circle × Circle → V} {g g' : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (h : IsBorderedStructure bd (ψ ∘ torusPoint g)) :
    IsBorderedStructure bd (ψ ∘ torusPoint g') := by
  obtain ⟨L, hL, hLg, -⟩ := exists_isTorusChange_torusPoint g g'
  have h' := FloerTheory.BorderedUniqueness.parametrisation_comp_torusChange hL
    ⟨h.continuous, h.range_eq, h.apply_eq_iff⟩
  rw [Function.comp_assoc, hLg] at h'
  exact { h with continuous := h'.1, range_eq := h'.2.1, apply_eq_iff := h'.2.2 }

/-- **The type D structures of the solid tori.**  In the three bases the meridian of the solid torus
is the diagonal, the horizontal and the vertical axis. -/
theorem exists_solidTorus :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : T2Space V)
      (_ : ChartedSpace (EuclideanHalfSpace 3) V) (_ : IsManifold (𝓡∂ 3) ∞ V)
      (ψ : Circle × Circle → V), Nonempty (Manifold.Orientation (𝓡∂ 3) V) ∧
        Code.solid.Realises V ψ ∧
        IsCFD ((𝓡∂ 3).boundary V) (ψ ∘ basisPoint !![1, 0; -1, 1]) minusOneTorus ∧
        IsCFD ((𝓡∂ 3).boundary V) (ψ ∘ basisPoint 1) zeroTorus ∧
        IsCFD ((𝓡∂ 3).boundary V) (ψ ∘ basisPoint !![0, 1; 1, 0]) infinityTorus := by
  obtain ⟨V, iV, iC, iM, iT, ψ, ho, hV, hψ⟩ := Code.exists_bordered .solid
  have h1 : (fun x : ℝ × ℝ => ψ (Circle.exp (2 * π * x.1), Circle.exp (2 * π * x.2))) =
      ψ ∘ torusPoint 1 := funext fun x => by
    simp [torusPoint, Torus.monomialMap_one]
  rw [h1] at hψ
  have hm := isCFD_solid hV (isBorderedStructure_torusPoint (g' := slopeBasis) hψ)
  rw [← minusOneTorus_eq] at hm
  obtain ⟨L, hL, hLg, hLx⟩ := exists_isTorusChange_torusPoint slopeBasis 1
  obtain ⟨n, N', hN⟩ := exists_isCFD ho hψ
  have hN' := isHomotopyEquivalent_twist ho (ψ ∘ torusPoint slopeBasis) L.symm
    (PuncturedTorus.isTorusChange_symm hL) (fun p => by
      rw [hLx, inv_one, one_mul]
      simp [slopeBasis, latticePoint]
      ring) _ _ _ N' hm (by
        rw [Homeomorph.symm_symm, Function.comp_assoc, hLg]
        exact hN)
  have hz : IsCFD ((𝓡∂ 3).boundary V) (ψ ∘ torusPoint 1) zeroTorus :=
    isCFD_of_isHomotopyEquivalent hN (isHomotopyEquivalent_symm
      (isHomotopyEquivalent_trans hN' isHomotopyEquivalent_twist_minusOneTorus))
  have hs : ψ ∘ basisPoint !![0, 1; 1, 0] = (ψ ∘ torusPoint 1) ∘ Prod.swap := funext fun x => by
    simp [basisPoint, torusPoint, Torus.monomialMap_apply]
  refine ⟨V, iV, iT, iC, iM, ψ, ho, hV, hm, hz, ?_⟩
  rw [hs]
  exact isCFD_of_isHomotopyEquivalent (isCFD_comp_swap hz) isHomotopyEquivalent_dual_zeroTorus

open BorderedFloer.SolidDiagram (solidParam isBorderedStructure_solid) in
/-- The type D structures of the solid torus `D² × S¹` with three parametrisations of its
boundary. -/
theorem isCFD_solidParam : IsCFD SolidTorus.edge solidParam minusOneTorus ∧
    IsCFD SolidTorus.edge (fun x => solidParam (x.1, x.1 + x.2)) zeroTorus ∧
      IsCFD SolidTorus.edge (fun x => solidParam (x.2, x.1 + x.2)) infinityTorus := by
  obtain ⟨V, _, _, _, _, ψ, -, ⟨e, he⟩, hm, hz, hi⟩ := exists_solidTorus
  have hb : ∀ z : ℂ, z ∈ Metric.closedBall (0 : ℂ) 1 ↔
      Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero z ∈ Metric.closedBall (0 : ℂ) 2 := fun z => by
    simp
  let s : V ≃ₜ SolidTorus.Space := e.symm.trans
    (((Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).subtype hb).prodCongr (.refl Circle))
  have hs (u v : Circle) : s (ψ (u, v)) = SolidTorus.polar ⟨2, zero_le_two, le_rfl⟩ u v := by
    rw [he]
    refine Prod.ext (Subtype.ext ?_) ?_ <;> simp [s, SolidTorus.polar]
  have hp : ∀ x : ℝ × ℝ, s (ψ (Circle.exp (2 * π * x.1), Circle.exp (2 * π * x.2))) =
      solidParam (x.1, x.1 + x.2) := fun x => by
    rw [hs, solidParam]
    simp
  have hbs : ∀ {L : ℝ × ℝ → ℝ × ℝ}, Continuous L → Function.Surjective L →
      (∀ x y, (∃ i j : ℤ, L x = L y + ((i : ℝ), (j : ℝ))) ↔ ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ))) →
      IsBorderedStructure SolidTorus.edge (solidParam ∘ L) := fun hc hL hi =>
    { isBorderedStructure_solid with
      continuous := isBorderedStructure_solid.continuous.comp hc
      range_eq := (hL.range_comp _).trans isBorderedStructure_solid.range_eq
      apply_eq_iff := fun x y => (isBorderedStructure_solid.apply_eq_iff _ _).trans (hi x y) }
  refine ⟨DiagramTransport.isCFD_of_homeomorph s isBorderedStructure_solid (fun x => ?_) hm,
    DiagramTransport.isCFD_of_homeomorph s (hbs (L := fun x => (x.1, x.1 + x.2)) (by fun_prop)
      (fun x => ⟨(x.1, x.2 - x.1), by simp⟩) fun x y => ⟨?_, ?_⟩) (fun x => ?_) hz,
    DiagramTransport.isCFD_of_homeomorph s (hbs (L := fun x => (x.2, x.1 + x.2)) (by fun_prop)
      (fun x => ⟨(x.2 - x.1, x.1), by simp⟩) fun x y => ⟨?_, ?_⟩) (fun x => ?_) hi⟩
  · rw [Function.comp_apply, basisPoint, Torus.monomialMap_apply, hs, solidParam]
    simp [mul_sub, Circle.exp_sub, div_eq_inv_mul]
  · rintro ⟨i, j, h⟩
    refine ⟨i, j - i, ?_⟩
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h ⊢
    push_cast
    exact ⟨h.1, by linarith⟩
  · rintro ⟨i, j, rfl⟩
    exact ⟨i, i + j, by simp; ring⟩
  · rw [Function.comp_apply, basisPoint, Torus.monomialMap_one]
    exact hp x
  · rintro ⟨i, j, h⟩
    refine ⟨j - i, i, ?_⟩
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h ⊢
    push_cast
    exact ⟨by linarith, h.1⟩
  · rintro ⟨i, j, rfl⟩
    exact ⟨j, i + j, by simp; ring⟩
  · rw [Function.comp_apply, basisPoint, Torus.monomialMap_apply]
    simpa [add_comm] using hp x.swap

/-! ### The surgeries -/

section exterior

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {K : Knot.Link (𝓡 3) M 1}

/-- **The exterior of a knot** in a closed oriented three-manifold is a bordered manifold, with the
boundary torus parametrised so that the horizontal axis runs backwards along the knot and the
vertical one is a meridian. -/
theorem exists_exterior (o : Manifold.Orientation (𝓡 3) M) (T : Knot.Tube K) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) T.exterior) (_ : IsManifold (𝓡∂ 3) ∞ T.exterior)
      (φ : ℝ × ℝ → T.exterior), Nonempty (Manifold.Orientation (𝓡∂ 3) T.exterior) ∧
        (∀ x, φ x = reversedBoundaryMap T x) ∧
        IsBorderedStructure ((𝓡∂ 3).boundary T.exterior) φ := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨_, _, φ, hφ, hb⟩ :=
    FurtherProofs.ContactClass.DualCore.exists_exterior (X := ⟨M, o, x₀⟩) T
  have hbd := hb.boundary_eq
  rw [← hbd] at hb
  clear hbd
  obtain ⟨cs, hM, hv, hd, -⟩ := Manifold.exists_manifold_superlevel (m := 2)
    (H := GaugeAnalysis.KnotExterior.levelFn T) (GaugeAnalysis.KnotExterior.contMDiff_levelFn T)
    (GaugeAnalysis.KnotExterior.mem_exterior_iff T)
    fun x => GaugeAnalysis.KnotExterior.surjective_mfderiv_levelFn T
  refine ⟨cs, hM, fun x => φ (-x.1, x.2), Manifold.IsOrientableB.of_bijective_mfderiv ⟨o⟩
    (hv.of_le (by simp)) hd, fun x => ?_, ?_⟩
  · rw [hφ, FurtherProofs.ContactClass.DualCore.tubeTorus, Circle.coe_exp, reversedBoundaryMap]
    simp
  · rw [← TopManifold.boundary_eq_modelBoundary]
    have hs : Function.Surjective fun x : ℝ × ℝ => (-x.1, x.2) := fun x => ⟨(-x.1, x.2), by simp⟩
    refine { hb with
      continuous := hb.continuous.comp (by fun_prop)
      range_eq := (hs.range_comp φ).trans hb.range_eq
      apply_eq_iff := fun x y => (hb.apply_eq_iff _ _).trans ?_ }
    constructor <;> rintro ⟨i, j, h⟩ <;> refine ⟨-i, j, ?_⟩ <;> simp only [Prod.ext_iff] at h ⊢ <;>
      simp at h ⊢ <;> exact ⟨by linarith, h.2⟩

end exterior

section filling

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}

/-- The torus of the coordinates is embedded in the exterior of a tube. -/
theorem isClosedEmbedding_exteriorTorus (T : Knot.Tube K) :
    IsClosedEmbedding (exteriorTorus T) := by
  have := K.t2Space
  have h : Continuous fun x : Circle × Circle => T 0 ((1 : ℤ) * Complex.arg (x.1 : ℂ), (x.2 : ℂ)) :=
    (T.continuous_apply_int_mul_arg 0 1).comp (continuous_fst.prodMk (by fun_prop))
  simp only [Int.cast_one, one_mul] at h
  refine (h.subtype_mk fun x => (exteriorTorus T x).2).isClosedEmbedding fun x y hxy => ?_
  have e : T 0 (Complex.arg x.1, (x.2 : ℂ)) = T 0 (Complex.arg y.1, (y.2 : ℂ)) :=
    congrArg Subtype.val hxy
  obtain ⟨m, hm⟩ := T.exists_int_of_apply_eq e
  refine Prod.ext ?_ (Circle.ext (T.disc_eq_of_apply_eq e))
  rw [← Circle.exp_arg x.1, ← Circle.exp_arg y.1]
  exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩

/-- **A surgery as a gluing** of the exterior and a solid torus, in which the parametrisations of
the boundaries match. -/
theorem exists_gluing {p q : ℤ} {W : Type*} [TopologicalSpace W]
    (h : IsDehnSurgery T (fun _ => p) (fun _ => q) W) {V : Type*} [TopologicalSpace V]
    {ψ : Circle × Circle → V} (hV : Code.solid.Realises V ψ) {B C : Matrix (Fin 2) (Fin 2) ℤ}
    (hC : IsUnit C.det) (hCB : C * B = !![-1, 0; 0, 1]) (hq : C 0 0 = q) (hp : C 1 0 = p)
    {φ : ℝ × ℝ → T.exterior} (hφr : range φ = Subtype.val ⁻¹' T.boundaryTorus 0)
    (hφ : ∀ x, φ x = reversedBoundaryMap T x) :
    ∃ (i : V → W) (j : T.exterior → W), IsEmbedding i ∧ IsEmbedding j ∧ range i ∪ range j = univ ∧
      ∀ x y, i x = j y ↔ ∃ u, x = (ψ ∘ basisPoint B) u ∧ y = φ u := by
  obtain ⟨c, hc, -, -, j, g, hj, hg, -, hcov, hint, hbd, hmer⟩ := h
  obtain ⟨e, he⟩ := hV
  let E := Torus.monomialHomeo (C.nonsingInvUnit hC)
  have hE : ∀ x, E x = Torus.monomialMap C x := fun x => rfl
  -- the parametrisation of the boundary
  have hφ' : ∀ u, φ u = exteriorTorus T (E (basisPoint B u)) := fun u => by
    refine Subtype.ext ?_
    have h : ∀ x, Torus.monomialMap (C * B) x = Torus.monomialMap C (Torus.monomialMap B x) :=
      fun x => DFunLike.congr_fun (Torus.monomialMap_mul C B) x
    rw [hφ, hE, basisPoint, ← h, hCB]
    have h' : Torus.monomialMap !![-1, 0; 0, 1]
        (Circle.exp (2 * π * u.1), Circle.exp (2 * π * u.2)) =
          (Circle.exp (-(2 * π * u.1)), Circle.exp (2 * π * u.2)) := by
      simp [Torus.monomialMap_apply]
    rw [h']
    refine Eq.trans ?_ (T.apply_arg_exp 0 _ _).symm
    simp [reversedBoundaryMap, Circle.coe_exp]
  have hr : range (exteriorTorus T) = Subtype.val ⁻¹' T.boundaryTorus 0 := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact T.apply_mem_boundaryTorus_iff.2 ⟨rfl, y.2.norm_coe⟩
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, hx⟩
      exact ⟨(Circle.exp t, ⟨w, hw⟩), Subtype.ext ((T.apply_arg_exp 0 t w).trans hx)⟩
  obtain ⟨g', hg', hgr, hgf⟩ := exists_solidTorus_coordinates (hg 0)
    (f := j ∘ exteriorTorus T ∘ E)
    ((hj.comp (isClosedEmbedding_exteriorTorus T)).comp E.isClosedEmbedding).isEmbedding
    (by rw [range_comp, E.surjective.range_comp, hr, hbd 0]) fun u => by
      rw [hmer]
      refine congrArg j (Subtype.ext ?_)
      have h1 : u ^ C 0 0 = Circle.exp (C 0 0 * Complex.arg u) := by
        conv_lhs => rw [← Circle.exp_arg u]
        rw [← Circle.exp_zsmul, zsmul_eq_mul]
      rw [hc, Function.comp_apply, hE, Torus.monomialMap_apply, one_zpow, one_zpow, mul_one,
        mul_one, h1]
      subst hq hp
      exact T.apply_arg_exp 0 _ _
  refine ⟨g' ∘ e.symm, j, (hg'.comp e.symm.isClosedEmbedding).isEmbedding, hj.isEmbedding, ?_,
    fun x y => ?_⟩
  · rw [e.symm.surjective.range_comp, hgr, union_comm, ← hcov]
    exact congrArg (range j ∪ ·) (iSup_unique (f := fun i => range (g i))).symm
  · have hij : ∀ u, (g' ∘ e.symm) (ψ (basisPoint B u)) = j (φ u) := fun u => by
      rw [hφ', Function.comp_apply, he, e.symm_apply_apply]
      exact hgf _
    constructor
    · intro hxy
      have h1 : j y ∈ range j ∩ range (g 0) := ⟨mem_range_self y, hgr ▸ ⟨_, hxy⟩⟩
      rw [hint 0] at h1
      obtain ⟨y', hy', hyy⟩ := h1
      obtain rfl := hj.injective hyy
      obtain ⟨u, rfl⟩ : y' ∈ range φ := hφr ▸ hy'
      exact ⟨u, (hg'.comp e.symm.isClosedEmbedding).injective (hxy.trans (hij u).symm), rfl⟩
    · rintro ⟨u, rfl, rfl⟩
      exact hij u

end filling

/-! ### The triangle -/

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {K : Knot.Link (𝓡 3) M 1}

/-- The exterior of a knot in a closed oriented three-manifold has a type D structure. -/
theorem exists_isCFD_exterior (o : Manifold.Orientation (𝓡 3) M) (T : Knot.Tube K) :
    ∃ (φ : ℝ × ℝ → T.exterior) (n : ℕ) (N : TypeD (Fin n)),
      (∀ x, φ x = reversedBoundaryMap T x) ∧ IsCFD (Subtype.val ⁻¹' T.boundaryTorus 0) φ N := by
  obtain ⟨_, _, φ, ho, hφ, hb⟩ := exists_exterior o T
  obtain ⟨n, N, hN⟩ := exists_isCFD ho hb
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  rw [← TopManifold.boundary_eq_modelBoundary, T.boundary_exterior_knot] at hN
  exact ⟨φ, n, N, hφ, hN⟩

/-- **The three surgeries on a framed knot.**  The complexes of morphisms from a type D structure of
the exterior to those of the three solid tori compute the hat Heegaard Floer homologies of the
surgeries with coefficients `-1`, `0` and `∞`. -/
theorem isHatHomology_of_isCFD_exterior (o : Manifold.Orientation (𝓡 3) M) {T : Knot.Tube K}
    {φ : ℝ × ℝ → T.exterior} {n : ℕ} {N : TypeD (Fin n)} (hφ : ∀ x, φ x = reversedBoundaryMap T x)
    (hN : IsCFD (Subtype.val ⁻¹' T.boundaryTorus 0) φ N) {M₁ M₀ : Type*} [TopologicalSpace M₁]
    [T2Space M₁] [TopologicalSpace M₀] [T2Space M₀]
    (hM₁ : IsDehnSurgery T (fun _ => -1) (fun _ => 1) M₁)
    (hM₀ : IsDehnSurgery T (fun _ => 0) (fun _ => 1) M₀) :
    HeegaardFloer.IsHatHomology M₁ (homology (morphismDiff N minusOneTorus)) ∧
      HeegaardFloer.IsHatHomology M₀ (homology (morphismDiff N zeroTorus)) ∧
      HeegaardFloer.IsHatHomology M (homology (morphismDiff N infinityTorus)) := by
  obtain ⟨_, _, φ', ho, hφ', -⟩ := exists_exterior o T
  obtain rfl : φ' = φ := funext fun x => Subtype.ext ((hφ' x).trans (hφ x).symm)
  obtain ⟨V, _, _, _, _, ψ, hoV, hV, hm, hz, hi⟩ := exists_solidTorus
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hr := hN.1.range_eq
  rw [← T.boundary_exterior_knot, TopManifold.boundary_eq_modelBoundary] at hN
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i, j, hi, hj, hc, hij⟩ := exists_gluing (p := 1) (q := -1)
      (hM₁.of_neg fun _ => Or.inr ⟨by simp, by simp⟩) hV (B := !![1, 0; -1, 1])
      (C := !![-1, 0; 1, 1]) (by simp) (by decide) rfl rfl hr hφ
    exact MorphismPairing.isHatHomology_morphismDiff hoV ho hi hj hc hij hm hN
  · obtain ⟨i, j, hi, hj, hc, hij⟩ := exists_gluing (p := 0) (q := -1)
      (hM₀.of_neg fun _ => Or.inr ⟨by simp, by simp⟩) hV (B := 1) (C := !![-1, 0; 0, 1])
      (by simp) (by decide) rfl rfl hr hφ
    exact MorphismPairing.isHatHomology_morphismDiff hoV ho hi hj hc hij hz hN
  · obtain ⟨i, j, hi', hj, hc, hij⟩ := exists_gluing (isDehnSurgery_one_zero T) hV
      (B := !![0, 1; 1, 0]) (C := !![0, -1; 1, 0]) (by simp) (by decide) rfl rfl hr hφ
    exact MorphismPairing.isHatHomology_morphismDiff hoV ho hi' hj hc hij hi hN

/-- **The surgery exact triangle**: every framed knot in a closed connected oriented three-manifold
has it, for all surgeries with coefficients `-1` and `0`. -/
theorem exists_hasExactTriangle (o : Manifold.Orientation (𝓡 3) M) {T : Knot.Tube K} {M₁ M₀ : Type*}
    [TopologicalSpace M₁] [T2Space M₁] [TopologicalSpace M₀] [T2Space M₀]
    (h₁ : IsDehnSurgery T (fun _ => -1) (fun _ => 1) M₁)
    (h₀ : IsDehnSurgery T (fun _ => 0) (fun _ => 1) M₀) :
    ∃ (n : ℕ) (N : TypeD (Fin n)), HasExactTriangle T M₁ M₀ (compose N projection)
      (compose N connection) (compose N inclusion) := by
  obtain ⟨φ, n, N, hφ, hN⟩ := exists_isCFD_exterior o T
  obtain ⟨hN₁, hN₀, hN'⟩ := isHatHomology_of_isCFD_exterior o hφ hN h₁ h₀
  exact ⟨n, N, h₁, h₀, hN₁, hN₀, hN', isExactTriangle_compose N, φ, n, N, .refl _ _, .refl _ _,
    .refl _ _, hφ, hN, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end Checks.SurgeryTriangle

end
