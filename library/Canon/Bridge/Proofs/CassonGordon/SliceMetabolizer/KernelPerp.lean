/-
The classes of the boundary that die in a rationally acyclic filling form a metabolizer.
-/
import Canon.Bridge.Proofs.CassonGordon.RationalSphereLinking
import Canon.Bridge.Proofs.CassonGordon.SliceMetabolizer.RelativeCap
import Canon.Bridge.Proofs.Manifold.LinkingForm.Cochain
import Canon.GroupTheory.Metabolizer
import Canon.Lemmas.AlgebraicTopology.CapClass
import Canon.Lemmas.AlgebraicTopology.CapPush
import Canon.Lemmas.Duality.DirectedUnion

/-!
# Kernels of fillings are metabolizers

Let a closed connected oriented 3-manifold `M` with finite first homology be the boundary of a
compact 4-manifold `X` in which every 2-cycle has a multiple that bounds.  The classes of `M`
that vanish in `X` are orthogonal exactly to themselves for the linking pairing.  Two such
classes pair to zero, because by duality each of them is the cap product of the restriction of a
cocycle of `X`, which is rationally a coboundary; and a class which does not vanish in `X` pairs
nontrivially with the Bockstein of a character of `H₁(X)` that does not vanish on it.

## Main results

* `AddMonoidHom.isMetabolizer_of_forall_mem_iff`: a subgroup that is its own orthogonal is a
  metabolizer.
* `Manifold3.isMetabolizer_ker_of_boundary`: the kernel of a filling is a metabolizer.
-/

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology

noncomputable section

/-- A subgroup that is its own orthogonal for a pairing with trivial left radical is a
metabolizer. -/
theorem AddMonoidHom.isMetabolizer_of_forall_mem_iff {A : Type*} [AddCommGroup A] [Finite A]
    (l : A →+ A →+ AddCircle (1 : ℚ))
    (hnd : ∀ a, (∀ b, l a b = 0) → a = 0) (L : AddSubgroup A)
    (h : ∀ x, x ∈ L ↔ ∀ y ∈ L, l x y = 0) : IsMetabolizer l L := by
  refine ⟨inferInstance, fun x hx => (h x).1 hx, ?_⟩
  -- the quotient embeds into the dual of the subgroup
  let f : A ⧸ L →+ L →+ AddCircle (1 : ℚ) :=
    QuotientAddGroup.lift L (AddMonoidHom.mk' (fun a => (l a).comp L.subtype)
        fun a b => by rw [map_add, AddMonoidHom.add_comp])
      fun a ha => AddMonoidHom.ext fun y => (h a).1 ha y.1 y.2
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun q hq => by
    induction q using QuotientAddGroup.induction_on with
    | H a =>
      exact (QuotientAddGroup.eq_zero_iff a).2
        ((h a).2 fun y hy => DFunLike.congr_fun hq ⟨y, hy⟩)
  -- the subgroup embeds into the dual of the quotient
  let g : L →+ A ⧸ L →+ AddCircle (1 : ℚ) :=
    AddMonoidHom.mk' (fun y => QuotientAddGroup.lift L (l y.1) fun a ha => (h y.1).1 y.2 a ha)
      fun a b => by
        refine AddMonoidHom.ext fun q => ?_
        induction q using QuotientAddGroup.induction_on with
        | H c => exact DFunLike.congr_fun (map_add l a.1 b.1) c
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 fun y hy =>
    Subtype.ext (hnd y.1 fun b => DFunLike.congr_fun hy (b : A ⧸ L))
  obtain ⟨-, hL⟩ := AddMonoidHom.card_addCircle_rat_le L
  obtain ⟨-, hQ⟩ := AddMonoidHom.card_addCircle_rat_le (A ⧸ L)
  have := (AddMonoidHom.card_addCircle_rat_le L).1
  have := (AddMonoidHom.card_addCircle_rat_le (A ⧸ L)).1
  rw [pow_two, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup L,
    ((Nat.card_le_card_of_injective f hf).trans hL).antisymm
      ((Nat.card_le_card_of_injective g hg).trans hQ)]

namespace Manifold3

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
    (show ((singularChainComplexB ℤ Y).d 1 0).hom x = 0 from (isCycle_succ_iff ℤ (K := singularChainComplexB ℤ Y) 0 x).1 hx)).trans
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

/-- **The kernel of a filling is a metabolizer of the linking pairing.** -/
theorem isMetabolizer_ker_of_boundary (o : Manifold.Orientation (𝓡 3) M)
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
    (htor : ∀ z : singularChain X 2, singularChainBoundary X 2 z = 0 →
      ∃ (n : ℤ) (B : singularChain X 3), n ≠ 0 ∧ singularChainBoundary X 3 B = n • z) :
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
    obtain ⟨Γ, hΓ⟩ := exists_cochain_eq_coboundary_on (W := Set.univ) (k := 1)
      (fun σ => (η σ : ℚ)) fun z _ hz => by
        obtain ⟨n, B, hn, hB⟩ := htor z hz
        have h1 : Finsupp.linearCombination ℤ (fun σ => (η σ : ℚ)) (n • z) = 0 := by
          rw [← hB, ← linearCombination_singularCoboundary_eq (R := ℤ) 2,
            show singularCoboundary ℤ X ℚ 2 (fun σ => (η σ : ℚ)) = 0 from
              (singularCoboundary_comp_addMonoidHom ℤ (Int.castAddHom ℚ) 2 η).trans
                (by rw [hη]; funext σ; simp)]
          simp
        rw [map_zsmul, zsmul_eq_mul] at h1
        exact (mul_eq_zero.1 h1).resolve_left (Int.cast_ne_zero.2 hn)
    obtain ⟨g, b, -, hb, -, hval⟩ := exists_mem_ker_apply_eq o j hzM hμ hη (Γ := Γ) fun σ =>
      (hΓ σ fun _ => Set.mem_univ _).symm
    have hbx : b = x.1 := by
      rw [hb, ← hcx]
      exact (cycleClass_symm_eq_iff _ c (singularChainBoundary_capChain_eq_zero 1 2 3 rfl _
        (by rw [← singularCochainMap_singularCoboundary, hη, map_zero]) zM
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

end Manifold3

end
