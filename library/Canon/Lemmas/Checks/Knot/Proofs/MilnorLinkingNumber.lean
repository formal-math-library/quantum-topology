import Canon.Knot.MilnorMu.Proofs.WellDefined
import Canon.Lemmas.Knot.MilnorFirstOrder
import Canon.Lemmas.Knot.MilnorWordOrder
import Canon.Lemmas.Knot.PeripheralLoops
import Canon.Lemmas.Knot.TameLink
import Canon.Lemmas.Knot.TubeClosedCircle
import Canon.Lemmas.Knot.TubeLoops

/-!
# Milnor's numbers of length two are the linking numbers

For a smooth link of the 3-sphere the number `μ(ij)` with `i ≠ j`, computed from any peripheral
system and any words of the longitudes, is the linking number of the components `i` and `j`. So the
numbers `Knot.milnorMu` have the value that every Milnor invariant of length two has to have, with
its sign.

## Main results

* `Checks.MilnorLinking.milnorMu_pair_eq_sphereLinkingNumber`
-/

open scoped Manifold unitInterval
open Metric Set FundamentalGroup Knot Knot.Tube

noncomputable section

namespace Checks.MilnorLinking

variable {m : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The meridians and parallels of a zero-framed tube that preserves orientation, carried to the
base point along one path for each component, form a peripheral system. -/
theorem isPeripheralSystem_tube (T : Tube L) (hz : T.IsZeroFramed)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (x : L.complement)
    (γ : ∀ i, Path (T.basePoint i) x) :
    IsPeripheralSystem (fun i => L i) (x := x)
      (fun i => fundamentalGroupMulEquivOfPath (γ i) (T.meridianClass i))
      (fun i => fundamentalGroupMulEquivOfPath (γ i) (T.parallelClass i)) := by
  intro i
  have h := T.isPositiveTube_closedCircleTube hT i
  have hd := T.disjoint_range_closedCircleTube i
  have hb : h.isTube.linkTorus (L := fun j => L j) hd (1, 1) = T.basePoint i := by
    apply Subtype.ext
    show T i (Complex.arg ((1 : Circle) : ℂ), ((1 : Circle) : ℂ)) = T i (0, 1)
    simp
  refine ⟨_, h, hd, OrderIso.refl ℝ, ((Path.refl (T.basePoint i)).cast hb rfl).trans (γ i),
    fun t => rfl, T.closedCircleTube_core i,
    T.abelianization_parallel_eq_one hz i h.isTube fun z => rfl,
    (fundamentalGroupMulEquivOfPath_trans _ _ _).trans (congrArg _ ?_),
    (fundamentalGroupMulEquivOfPath_trans _ _ _).trans (congrArg _ ?_)⟩
  · refine T.meridian_of_torusMap i (fun w => ?_) hb
    show T i (Complex.arg ((1 : Circle) : ℂ), (w : ℂ)) = T i (0, (w : ℂ))
    simp
  · exact T.parallel_of_torusMap i (fun z => rfl) hb

/-- A homomorphism that counts the turns around the `i`-th component takes the linking number as
its value on the parallel of another component, carried to the base point along any path. -/
theorem map_parallelClass (T : Tube L) (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {i j : Fin m} (hij : i ≠ j)
    (φ : FundamentalGroup ↥(range (L i))ᶜ (L.complementInclusion i (T.basePoint i)) →*
      Multiplicative ℤ)
    (hφ : φ (FundamentalGroup.map (L.complementInclusion i) (T.basePoint i) (T.meridianClass i)) =
      Multiplicative.ofAdd 1)
    (q : Path (T.basePoint j) (T.basePoint i)) :
    φ (FundamentalGroup.map (L.complementInclusion i) (T.basePoint i)
        (fundamentalGroupMulEquivOfPath q (T.parallelClass j))) =
      Multiplicative.ofAdd (L.sphereLinkingNumber i j) := by
  have hmem : ∀ (t : ℝ) (w : ℂ), T j (t, w) ∈ (range (L i))ᶜ := by
    rintro t w ⟨s, hs⟩
    rw [← T.core i s] at hs
    exact hij (T.injective hs).1
  -- the parallel slides onto the component in the complement of the other one
  let H : C(I × I, ↥(range (L i))ᶜ) :=
    ⟨fun p => ⟨T j (2 * Real.pi * p.2, ((1 - p.1 : ℝ) : ℂ)), hmem _ _⟩,
      Continuous.subtype_mk ((T.contMDiff j).continuous.comp (by fun_prop)) _⟩
  let x₀ : ↥(range (L i))ᶜ := ⟨T j (0, 0), hmem _ _⟩
  have hloop : T j (2 * Real.pi, 0) = T j (0, 0) := by simpa using T.periodic j 0 0
  let l : Path x₀ x₀ :=
    { toFun := fun s => ⟨T j (2 * Real.pi * s, 0), hmem _ _⟩
      continuous_toFun :=
        Continuous.subtype_mk ((T.contMDiff j).continuous.comp (by fun_prop)) _
      source' := by simp [x₀]
      target' := by
        apply Subtype.ext
        simpa [x₀] using hloop }
  let γ : Path (L.complementInclusion i (T.basePoint j)) x₀ :=
    { toFun := fun r => H (r, 0)
      continuous_toFun := H.continuous.comp (by fun_prop)
      source' := by apply Subtype.ext; simp [H, Link.complementInclusion, basePoint]
      target' := by apply Subtype.ext; simp [H, x₀] }
  have hl := transport_of_freeHomotopy H (fun r => by
      apply Subtype.ext
      simpa [H] using (T.periodic j 0 ((1 - r : ℝ) : ℂ)).symm)
    ((T.torusLoop j 0 1).map (L.complementInclusion i).continuous) l γ
    (fun s => by
      apply Subtype.ext
      rw [Path.map_coe, Function.comp_apply]
      show ((T.torusLoop j 0 1 s : L.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
      rw [coe_torusLoop_zero_one]
      simp [H])
    (fun s => by apply Subtype.ext; simp [H, l]) (fun r => rfl)
  have hl' : FundamentalGroup.map (L.complementInclusion i) (T.basePoint j) (T.parallelClass j) =
      fundamentalGroupMulEquivOfPath γ.symm (fromPath (Path.Homotopic.Quotient.mk l)) := by
    rw [← hl, fundamentalGroupMulEquivOfPath_symm_apply]
    rfl
  rw [map_fundamentalGroupMulEquivOfPath, hl', ← fundamentalGroupMulEquivOfPath_trans]
  exact T.monoidHom_component_eq_sphereLinkingNumber hij
    ((preservesOrientation_sphere_iff T).1 hT i (0, 0)) l _ _ (fun s => T.core j _)
    (T.coe_torusLoop_one_zero i) φ hφ

/-- **Milnor's numbers of length two are linking numbers**, whatever the base point, the paths, the
tubes and the words they are computed from. -/
theorem milnorMu_pair_eq_sphereLinkingNumber {i j : Fin m} (hij : i ≠ j) {q : ℕ} (hq : 2 ≤ q)
    {w : Fin m → FreeGroup (Fin m)} (hw : IsMilnorWords (fun i => L i) q w) :
    milnorMu w [i, j] = L.sphereLinkingNumber i j := by
  have := L.pathConnectedSpace_complement_sphere
  obtain ⟨T, hz, hT, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (Set.subset_univ _)
  let γ : ∀ k, Path (T.basePoint k) (T.basePoint i) := fun k => PathConnectedSpace.somePath _ _
  let mer := fun k => fundamentalGroupMulEquivOfPath (γ k) (T.meridianClass k)
  have hmer : ∀ k, L.IsMeridian k (mer k) := fun k => ⟨T, hT, γ k, rfl⟩
  choose v hv using fun k => Link.exists_unop_lift_inv_mul_mem_lowerCentralSeries mer hmer
    (fundamentalGroupMulEquivOfPath (γ k) (T.parallelClass k)) (2 - 1)
  have hvw := (milnorMu_well_defined_proved (fun i => L i) (isTameLink_link L) [i, j] le_rfl q 2 hq
    le_rfl w v hw ⟨_, mer, _, isPeripheralSystem_tube T hz hT _ γ, hv⟩).2
  rw [show milnorDelta w [i, j] = 0 from rfl, Nat.cast_zero, Int.modEq_zero_iff] at hvw
  rw [hvw, show milnorMu v [i, j] = _ from FreeGroup.wordCoeff_singleton_magnus i (v j)]
  -- the homomorphism that counts the turns around the `i`-th component
  obtain ⟨φ, -, -, hφ⟩ := T.exists_monoidHom_ker_eq_commutator_sphere i
    ((T.torusLoop i 1 0).map (L.complementInclusion i).continuous) (T.coe_torusLoop_one_zero i)
  let χ : FundamentalGroup L.complement (T.basePoint i) →* Multiplicative ℤ :=
    φ.comp (FundamentalGroup.map (L.complementInclusion i) (T.basePoint i))
  have hχ : ∀ k, χ (mer k) = Multiplicative.ofAdd ((Pi.single k 1 : Fin m → ℤ) i) := by
    intro k
    rcases eq_or_ne k i with rfl | hk
    · rw [Pi.single_eq_same, ← hφ]
      refine (map_mulEquivOfPath_eq χ (γ k) (Path.refl _) (T.meridianClass k)).trans ?_
      rw [fundamentalGroupMulEquivOfPath_refl]
      rfl
    · rw [Pi.single_eq_of_ne hk.symm, ofAdd_zero]
      show φ (FundamentalGroup.map _ _ (fundamentalGroupMulEquivOfPath _ _)) = 1
      rw [map_fundamentalGroupMulEquivOfPath,
        Link.map_complementInclusion_meridianClass_of_ne T hk, map_one, map_one]
  have hlift : ∀ u : FreeGroup (Fin m),
      χ (FreeGroup.lift (fun k => MulOpposite.op (mer k)) u).unop = Multiplicative.ofAdd
        (Multiplicative.toAdd (FreeGroup.lift (fun k : Fin m =>
          Multiplicative.ofAdd (Pi.single k (1 : ℤ) : Fin m → ℤ)) u) i) := by
    intro u
    induction u using FreeGroup.induction_on with
    | C1 =>
      rw [map_one, map_one, MulOpposite.unop_one, map_one]
      rfl
    | of k => simpa using hχ k
    | inv_of k ih => rw [map_inv, map_inv, MulOpposite.unop_inv, map_inv, ih]; simp
    | mul a b ha hb =>
      rw [map_mul, map_mul, MulOpposite.unop_mul, map_mul, ha, hb, toAdd_mul, Pi.add_apply,
        ofAdd_add, mul_comm]
  have h1 := Subgroup.map_eq_one_of_mem_lowerCentralSeries χ le_rfl (hv j)
  rw [map_mul, map_inv, hlift, inv_mul_eq_one] at h1
  exact Multiplicative.ofAdd.injective (h1.trans (map_parallelClass T hT hij φ hφ (γ j)))

end Checks.MilnorLinking

end
