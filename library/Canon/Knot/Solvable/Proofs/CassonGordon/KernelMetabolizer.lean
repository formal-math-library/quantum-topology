/-
Kernels of fillings with unimodular absolute classes are metabolizers.
-/
import Canon.Bridge.Proofs.CassonGordon.SliceMetabolizer.KernelPerp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Kernels of fillings with a unimodular intersection form

`Manifold3.isMetabolizer_ker_of_boundary` asks the 2-cycles of the filling to be torsion.  Here
they may be any: it is enough that every integral cocycle agrees on them with a cocycle vanishing
on the boundary, as it does when absolute classes with an invertible matrix of intersection
numbers span the second homology modulo torsion.

## Main results

* `FarTopology.CG.isMetabolizer_ker_of_relativeDual`.
* `FarTopology.CG.exists_relative_eval_eq`: the hypothesis from such a family of classes.
-/

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology Manifold3

noncomputable section

namespace FarTopology.CG

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
  {X : Type} [TopologicalSpace X]

/-- A class of `H₁` is the class of a finitely supported cycle. -/
private theorem exists_cycleClass_symm_eq {Y : Type} [TopologicalSpace Y]
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)) :
    ∃ c : singularChain Y 1, singularChainBoundary Y 1 c = 0 ∧
      cycleClass ℤ (singularChainComplexB ℤ Y) 1
        ((singularChainLinearEquivFinsupp ℤ Y 1).symm c) = y := by
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ (K := singularChainComplexB ℤ Y) 1 y
  refine ⟨singularChainLinearEquivFinsupp ℤ Y 1 x, ?_,
    by rw [LinearEquiv.symm_apply_apply]⟩
  refine (LinearMap.congr_fun
    (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := Y) 0) x).trans ?_
  exact (congrArg (singularChainLinearEquivFinsupp ℤ Y 0)
    (show ((singularChainComplexB ℤ Y).d 1 0).hom x = 0 from
      (isCycle_succ_iff ℤ (K := singularChainComplexB ℤ Y) 0 x).1 hx)).trans
      (map_zero _)

variable [T2Space X] [CompactSpace X] [PathConnectedSpace X]

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [T2Space X] [CompactSpace X]
  [PathConnectedSpace X] in
/-- The pairing with the Bockstein of a rational cochain of the filling. -/
private theorem exists_mem_ker_apply_eq (o : Manifold.Orientation (𝓡 3) M) (j : C(M, X))
    {μ : singularChain X 4} {zM : singularChain M 3} (hzM : Manifold.IsFundamentalCycle o zM)
    (hμ : singularChainBoundary X 4 μ = singularChainPush 3 j zM)
    {η : singularCochain X ℤ 2} (hη : singularCoboundary ℤ X ℤ 2 η = 0)
    {Γ : singularCochain X ℚ 1} (hΓ : ∀ σ, singularCoboundary ℤ X ℚ 1 Γ σ = (η σ : ℚ)) :
    ∃ (g : singularCocyclesB ℤ X (AddCircle (1 : ℚ)) 1)
      (b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)),
      (∀ σ, (g : singularCochain X (AddCircle (1 : ℚ)) 1) σ = ((Γ σ : ℚ) : AddCircle (1 : ℚ))) ∧
      b = cycleClass ℤ (singularChainComplexB ℤ M) 1
          ((singularChainLinearEquivFinsupp ℤ M 1).symm
            (capChain 1 2 3 (singularCochainMap ℤ ℤ 2 j η) zM)) ∧
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom j)).hom b = 0 ∧
      ∀ a q, Manifold.IsLinkingValue o b a q →
        q = singularCohomologyB.kronecker ℤ X (AddCircle (1 : ℚ)) 1 (Submodule.Quotient.mk g)
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom j)).hom a) := by
  have hzM0 : singularChainBoundary M (1 + 2) zM = 0 := hzM.boundary_eq_zero
  have hjη : singularCoboundary ℤ M ℤ 2 (singularCochainMap ℤ ℤ 2 j η) = 0 := by
    rw [← singularCochainMap_singularCoboundary, hη, map_zero]
  have hcap := singularChainBoundary_capChain_eq_zero 1 2 3 rfl _ hjη zM hzM0
  let g : singularCocyclesB ℤ X (AddCircle (1 : ℚ)) 1 :=
    ⟨fun σ => ((Γ σ : ℚ) : AddCircle (1 : ℚ)), mem_singularCocycles_iff.2 (funext fun σ => by
      rw [singularCoboundary_coe_addCircle, hΓ]
      exact (AddCircle.coe_eq_zero_iff _).2 ⟨η σ, by rw [zsmul_one]⟩)⟩
  obtain ⟨c, hc, hcl⟩ := exists_cycles_singularChainEval_eq_cochainCup (p := 1) _ hjη zM hzM0
  refine ⟨g, _, fun _ => rfl, rfl, ?_, fun a q hq => ?_⟩
  · refine (homologyMap_cycleClass_symm j _ hcap).trans ?_
    rw [← capChain_singularChainPush, ← hμ]
    refine ((cycleClass_symm_eq_iff _ (0 : singularChain X 1) ?_ (map_zero _)).2 ?_).trans ?_
    · rw [hμ, capChain_singularChainPush, singularChainBoundary_singularChainPush, hcap,
        map_zero]
    · refine ⟨capChain 2 2 4 η μ, ?_⟩
      rw [singularChainBoundary_capChain 1 2 4 rfl η μ, hη, capChain_zero_left, smul_zero,
        add_zero, sub_zero]
    · rw [map_zero]
      exact cycleClass_zero ℤ (K := singularChainComplexB ℤ X) 1
  · rw [Manifold.IsLinkingValue.eq_kronecker o _ a q hq zM (singularCochainMap ℤ ℤ 2 j η)
        (singularCochainMap ℤ ℚ 1 j Γ) (singularCocycleMap ℤ (AddCircle (1 : ℚ)) 1 j g) c hzM
        (fun σ => by rw [← singularCochainMap_singularCoboundary]; exact hΓ _)
        (fun _ => rfl) hc hcl]
    exact (congrArg (fun m => singularCohomologyB.kronecker ℤ M (AddCircle (1 : ℚ)) 1 m a)
      (singularCohomologyB.map_mk ℤ (AddCircle (1 : ℚ)) 1 j g).symm).trans
        (singularCohomologyB.kronecker_map (f := j) (a := Submodule.Quotient.mk g) (h := a))

/-- **The kernel of a filling with unimodular absolute classes is a metabolizer.**  Let `M` with
finite first homology bound a compact 4-manifold `X` in which every integral cocycle takes, on the
2-cycles, the values of a cocycle vanishing on the boundary.  The classes of `M` that die in `X`
form a metabolizer of the linking pairing. -/
theorem isMetabolizer_ker_of_relativeDual (o : Manifold.Orientation (𝓡 3) M)
    [Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))]
    {l : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ AddCommGroup.torsion
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ AddCircle (1 : ℚ)}
    (hl : IsLinkingPairing o l) (hX : Canon.IsTopologicalManifoldWithBoundary 4 X) {j : C(M, X)}
    (hj : Topology.IsEmbedding j) (hr : Set.range j = Canon.manifoldBoundary 4 X)
    {μ : singularChain X 4} (hgen : ∀ x, Canon.IsLocalGenerator (Canon.manifoldBoundary 4 X) x
      (Canon.scalarChain ℤ 4 (otherChainEquiv X 4 μ)))
    {zM : singularChain M 3} (hzM : Manifold.IsFundamentalCycle o zM)
    (hμ : singularChainBoundary X 4 μ = singularChainPush 3 j zM)
    (hrel : ∀ η : singularCochain X ℤ 2, singularCoboundary ℤ X ℤ 2 η = 0 →
      ∃ ζ : singularCochain X ℤ 2, singularCoboundary ℤ X ℤ 2 ζ = 0 ∧
        singularCochainMap ℤ ℤ 2 j ζ = 0 ∧
        ∀ z : singularChain X 2, singularChainBoundary X 2 z = 0 →
          Finsupp.linearCombination ℤ η z = Finsupp.linearCombination ℤ ζ z) :
    AddMonoidHom.IsMetabolizer l (AddMonoidHom.ker
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom j)).hom.toAddMonoidHom.comp
          (AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))).subtype)) := by
  obtain ⟨l₀, -, hsymm₀, hnd₀, hlv⟩ := exists_isLinkingPairing_of_closed o
  obtain rfl : l = l₀ := AddMonoidHom.ext fun a => AddMonoidHom.ext fun b =>
    hl.apply_eq (hlv a b)
  refine AddMonoidHom.isMetabolizer_of_forall_mem_iff l hnd₀ _ fun x => ?_
  constructor
  · intro hx y hy
    obtain ⟨c, hc, hcx⟩ := exists_cycleClass_symm_eq (x.1)
    have hjx := AddMonoidHom.mem_ker.1 hx
    replace hjx : cycleClass ℤ (singularChainComplexB ℤ X) 1
        ((singularChainLinearEquivFinsupp ℤ X 1).symm (singularChainPush 1 j c)) = 0 := by
      rw [← homologyMap_cycleClass_symm j c hc, hcx]
      exact hjx
    obtain ⟨B, hB⟩ := (cycleClass_symm_eq_iff (singularChainPush 1 j c) 0
      (by rw [singularChainBoundary_singularChainPush, hc, map_zero]) (map_zero _)).1
      (by rw [hjx, map_zero]; exact (cycleClass_zero ℤ (K := singularChainComplexB ℤ X) 1).symm)
    rw [sub_zero] at hB
    obtain ⟨η, hη, a, ha⟩ := exists_cocycle_capChain_sub_eq_boundary hX hj hr hgen
      hzM.boundary_eq_zero hμ hc hB
    obtain ⟨ζ, hζ, hjζ, hval₀⟩ := hrel η hη
    have hη' : singularCoboundary ℤ X ℤ 2 (η - ζ) = 0 := by rw [map_sub, hη, hζ, sub_zero]
    have ha' : singularCochainMap ℤ ℤ 2 j (η - ζ) = singularCochainMap ℤ ℤ 2 j η := by
      rw [map_sub, hjζ, sub_zero]
    rw [← ha'] at ha
    clear ha'
    obtain ⟨Γ, hΓ⟩ := exists_cochain_eq_coboundary_on (W := Set.univ) (k := 1)
      (fun σ => ((η - ζ) σ : ℚ)) fun z _ hz => by
        have h1 : Finsupp.linearCombination ℤ (fun σ => ((η - ζ) σ : ℚ)) z =
            ((Finsupp.linearCombination ℤ (η - ζ) z : ℤ) : ℚ) := by
          simp [Finsupp.linearCombination_apply, Finsupp.sum]
        rw [h1, Int.cast_eq_zero]
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.sub_apply, smul_sub,
          Finset.sum_sub_distrib]
        simpa [Finsupp.linearCombination_apply, Finsupp.sum, sub_eq_zero] using hval₀ z hz
    obtain ⟨g, b, -, hb, -, hval⟩ := exists_mem_ker_apply_eq o j hzM hμ hη' (Γ := Γ) fun σ =>
      (hΓ σ fun _ => Set.mem_univ _).symm
    have hbx : b = x.1 := by
      rw [hb, ← hcx]
      exact (cycleClass_symm_eq_iff _ c (singularChainBoundary_capChain_eq_zero 1 2 3 rfl _
        (by rw [← singularCochainMap_singularCoboundary, hη', map_zero]) zM
          hzM.boundary_eq_zero) hc).2 ⟨a, ha⟩
    rw [hval y.1 (l x y) (hbx ▸ hlv x y), show (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom j)).hom y.1 = 0 from
      AddMonoidHom.mem_ker.1 hy, map_zero]
  · intro hx
    by_contra hxL
    obtain ⟨ψ, hψ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
      (a := ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom j)).hom x.1))
      (fun h => hxL (AddMonoidHom.mem_ker.2 h))
    obtain ⟨g₀, hg₀⟩ := exists_cocycle_kronecker_eq (X := X) ψ
    choose lift hlift using fun a : AddCircle (1 : ℚ) => QuotientAddGroup.mk'_surjective _ a
    let Γ : singularCochain X ℚ 1 := fun σ => lift ((g₀ : singularCochain X _ 1) σ)
    have hΓg : (fun σ => ((Γ σ : ℚ) : AddCircle (1 : ℚ))) = (g₀ : singularCochain X _ 1) :=
      funext fun σ => hlift _
    have hint : ∀ σ, ∃ n : ℤ, singularCoboundary ℤ X ℚ 1 Γ σ = n := fun σ => by
      have h1 := singularCoboundary_coe_addCircle 1 Γ σ
      rw [hΓg, mem_singularCocycles_iff.1 g₀.2] at h1
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).1 h1.symm
      exact ⟨n, by rw [← hn, zsmul_eq_mul, mul_one]⟩
    choose η hη using hint
    have hη0 : singularCoboundary ℤ X ℤ 2 η = 0 := funext fun σ => by
      refine Int.cast_injective (α := ℚ) ?_
      rw [Pi.zero_apply, Int.cast_zero]
      refine (congrFun (singularCoboundary_comp_addMonoidHom ℤ (Int.castAddHom ℚ) 2 η) σ).symm.trans
        ?_
      rw [show (fun s => Int.castAddHom ℚ (η s)) = singularCoboundary ℤ X ℚ 1 Γ from
        funext fun s => (hη s).symm, singularCoboundary_singularCoboundary]
      rfl
    obtain ⟨g, b, hg, -, hjb, hval⟩ := exists_mem_ker_apply_eq o j hzM hμ hη0 hη
    obtain rfl : g = g₀ := Subtype.ext ((funext hg).trans hΓg)
    have hb : IsOfFinAddOrder b := isOfFinAddOrder_of_finite b
    have h0 := hx ⟨b, hb⟩ (AddMonoidHom.mem_ker.2 hjb)
    rw [hsymm₀, hval x.1 _ (hlv ⟨b, hb⟩ x), hg₀] at h0
    exact hψ h0


omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M] in
/-- If the classes of `z i` span the 2-cycles modulo torsion and relative cocycles `ζ i` take an
invertible matrix of values on them, every cocycle has the values of a relative one. -/
theorem exists_relative_eval_eq {Y : Type} [TopologicalSpace Y] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {j : C(M, Y)} (z : ι → singularChain Y 2)
    (ζ : ι → singularCochain Y ℤ 2)
    (hζ : ∀ i, singularCoboundary ℤ Y ℤ 2 (ζ i) = 0)
    (hj : ∀ i, singularCochainMap ℤ ℤ 2 j (ζ i) = 0)
    (hdet : IsUnit (Matrix.of fun a b => Finsupp.linearCombination ℤ (ζ b) (z a)).det)
    (hspan : ∀ c : singularChain Y 2, singularChainBoundary Y 2 c = 0 →
      ∃ (n : ℤ) (a : ι → ℤ) (B : singularChain Y 3), n ≠ 0 ∧
        singularChainBoundary Y 3 B = n • c - ∑ i, a i • z i)
    (η : singularCochain Y ℤ 2) (hη : singularCoboundary ℤ Y ℤ 2 η = 0) :
    ∃ θ : singularCochain Y ℤ 2, singularCoboundary ℤ Y ℤ 2 θ = 0 ∧
      singularCochainMap ℤ ℤ 2 j θ = 0 ∧
      ∀ c : singularChain Y 2, singularChainBoundary Y 2 c = 0 →
        Finsupp.linearCombination ℤ η c = Finsupp.linearCombination ℤ θ c := by
  let Q : Matrix ι ι ℤ := Matrix.of fun a b => Finsupp.linearCombination ℤ (ζ b) (z a)
  let v : ι → ℤ := Q⁻¹.mulVec fun a => Finsupp.linearCombination ℤ η (z a)
  have hlin : ∀ c : singularChain Y 2, Finsupp.linearCombination ℤ (∑ b, v b • ζ b) c =
      ∑ b, v b * Finsupp.linearCombination ℤ (ζ b) c := fun c => by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans
      (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => by ring)
  have hv : ∀ a, Finsupp.linearCombination ℤ (∑ b, v b • ζ b) (z a) =
      Finsupp.linearCombination ℤ η (z a) := fun a => by
    have h := congrFun (Matrix.mulVec_mulVec (fun a => Finsupp.linearCombination ℤ η (z a)) Q Q⁻¹) a
    rw [Matrix.mul_nonsing_inv Q hdet, Matrix.one_mulVec] at h
    rw [hlin, ← h]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hcocycle : singularCoboundary ℤ Y ℤ 2 (∑ b, v b • ζ b) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun b _ => by rw [map_zsmul, hζ, smul_zero]
  refine ⟨∑ b, v b • ζ b, hcocycle, ?_, fun c hc => ?_⟩
  · rw [map_sum]
    exact Finset.sum_eq_zero fun b _ => by rw [map_zsmul, hj, smul_zero]
  obtain ⟨n, a, B, hn, hB⟩ := hspan c hc
  have h0 : ∀ φ : singularCochain Y ℤ 2, singularCoboundary ℤ Y ℤ 2 φ = 0 →
      n * Finsupp.linearCombination ℤ φ c = ∑ i, a i * Finsupp.linearCombination ℤ φ (z i) := by
    intro φ hφ
    have h := linearCombination_singularCoboundary_eq (R := ℤ) 2 φ B
    rw [hφ, hB] at h
    simp only [map_sub, map_sum, map_zsmul, smul_eq_mul] at h
    simpa [sub_eq_zero] using h.symm
  refine mul_left_cancel₀ hn ?_
  rw [h0 η hη, h0 _ hcocycle]
  exact Finset.sum_congr rfl fun i _ => by rw [hv]

end FarTopology.CG

end
