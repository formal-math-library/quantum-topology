/-
A fibred subgroup of finite index with surface kernel.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Hyperbolic.VirtualProperties.Proofs.Lerf.AscendingSurface
import Canon.Hyperbolic.VirtualProperties.Proofs.Special
import Canon.Lemmas.LowDimensionalTopology.Lerf.FibreClass
import Canon.Lemmas.Hyperbolic.VirtualProperties.Assembly.VirtuallyFibred
import Canon.Lemmas.Hyperbolic.VirtualProperties.Covers.GroupFacts
import Canon.Lemmas.Manifold3.VirtualFibring.Cover
import Canon.Manifold3.VirtualFibringCriterion.Proofs
import Canon.Topology.SpecialCubeComplex.Proofs

/-!
# A fibred subgroup of finite index with surface kernel

The group of a closed hyperbolic 3-manifold has a subgroup of finite index which is the group of
a closed orientable hyperbolic manifold with an epimorphism onto `ℤ` whose kernel is the group of
a closed orientable surface of genus at least 2.

## Main results

* `LowDimensionalTopology.exists_orientableManifold_of_finiteIndex`
* `LowDimensionalTopology.two_le_genus_of_ker`
* `LowDimensionalTopology.exists_surfaceKernel_finiteIndex`
-/

noncomputable section

open scoped Manifold ContDiff commutatorElement
open Set Function Topology Hyperbolic
open Canon.SurfaceWord (orientableWord nonempty_addEquiv_abelianization_orientableWord)

namespace LowDimensionalTopology

/-- A closed oriented hyperbolic manifold is orientable and without boundary as a topological
manifold. -/
theorem isOrientableManifold_and_boundary_eq_empty {N : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (S : CompleteStructure N) (o : Manifold.Orientation (𝓡∂ 3) N) :
    Canon.IsOrientableManifold 3 N ∧ Canon.manifoldBoundary 3 N = ∅ := by
  have := S.t2Space_and_secondCountableTopology.2
  have := S.boundarylessManifold
  refine ⟨Bridge.isOrientableManifold_of_isOrientableB_halfSpace ⟨o⟩, ?_⟩
  rw [Canon.manifoldBoundary_eq_boundary]
  exact ModelWithCorners.Boundaryless.boundary_eq_empty

/-- Every subgroup of finite index of the group of a closed oriented hyperbolic manifold is the
group of a closed orientable 3-manifold. -/
theorem exists_orientableManifold_of_finiteIndex {N : Type} [TopologicalSpace N] [CompactSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] (S : CompleteStructure N)
    (o : Manifold.Orientation (𝓡∂ 3) N) (x : N) (J : Subgroup (FundamentalGroup N x))
    [J.FiniteIndex] :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (y : M),
      Canon.IsOrientableManifold 3 M ∧ Canon.manifoldBoundary 3 M = ∅ ∧
        Nonempty (J ≃* FundamentalGroup M y) := by
  obtain ⟨M, _, _, _, p, S', y, hconn, hcomp, -, -, -, -, hloc, -, -, -, he⟩ :=
    S.exists_smooth_covering x J
  have := S'.t2Space_and_secondCountableTopology.1
  obtain ⟨o'⟩ := Manifold.nonempty_orientation_of_isLocalDiffeomorph hloc o
  obtain ⟨hor, hbd⟩ := isOrientableManifold_and_boundary_eq_empty S' o'
  exact ⟨M, inferInstance, this, hcomp, hconn, inferInstance, inferInstance, y, hor, hbd, he⟩

/-- A surface kernel of an epimorphism onto `ℤ` of a closed hyperbolic 3-manifold group has genus
at least 2. -/
theorem two_le_genus_of_ker {N : Type*} [TopologicalSpace N] [CompactSpace N]
    (S : CompleteStructure N) {x : N} (φ : FundamentalGroup N x →* Multiplicative ℤ) {g : ℕ}
    (e : φ.ker ≃* PresentedGroup {orientableWord g}) : 2 ≤ g := by
  obtain ⟨ε⟩ := S.nonempty_mulEquiv_fundamentalGroup x
  by_contra hg
  rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl
  · have htop : (⊤ : Subgroup (PresentedGroup {orientableWord 0})) = ⊥ := by
      rw [← PresentedGroup.closure_range_of, Set.range_eq_empty, Subgroup.closure_empty]
    have hker : φ.ker = ⊥ := by
      refine φ.ker.eq_bot_iff_forall.2 fun k hk => ?_
      have h1 : e ⟨k, hk⟩ = 1 := Subgroup.mem_bot.1 (htop ▸ Subgroup.mem_top _)
      simpa using congrArg Subtype.val (e.map_eq_one_iff.1 h1)
    have : IsCyclic S.Γ := isCyclic_of_injective (φ.comp ε.symm.toMonoidHom)
      (((MonoidHom.ker_eq_bot_iff φ).1 hker).comp ε.symm.injective)
    exact S.not_isCyclic_of_finiteIndex ⊤
      (isCyclic_of_injective (⊤ : Subgroup S.Γ).subtype Subtype.val_injective)
  · set u : PresentedGroup {orientableWord 1} := PresentedGroup.of (0, 0)
    set v : PresentedGroup {orientableWord 1} := PresentedGroup.of (0, 1)
    have hw : orientableWord 1 =
        ⁅FreeGroup.of ((0 : Fin 1), (0 : Fin 2)), FreeGroup.of ((0 : Fin 1), (1 : Fin 2))⁆ := by
      simp [orientableWord]
    have huv : Commute u v := by
      refine commutatorElement_eq_one_iff_commute.1 ?_
      change ⁅PresentedGroup.mk {orientableWord 1} (FreeGroup.of ((0 : Fin 1), (0 : Fin 2))),
        PresentedGroup.mk {orientableWord 1} (FreeGroup.of ((0 : Fin 1), (1 : Fin 2)))⁆ = 1
      rw [← map_commutatorElement]
      exact (congrArg _ hw.symm).trans (PresentedGroup.one_of_mem rfl)
    have hgen : ∀ H : Subgroup (PresentedGroup {orientableWord 1}), u ∈ H → v ∈ H →
        ∀ y, y ∈ H := fun H hu hv => PresentedGroup.generated_by _ H fun p => by
      obtain ⟨i, j⟩ := p
      obtain rfl : i = 0 := Subsingleton.elim _ _
      fin_cases j
      exacts [hu, hv]
    let ι : PresentedGroup {orientableWord 1} →* S.Γ :=
      (ε.toMonoidHom.comp φ.ker.subtype).comp e.symm.toMonoidHom
    have hι : Injective ι :=
      (ε.injective.comp Subtype.val_injective).comp e.symm.injective
    have : IsCyclic (PresentedGroup {orientableWord 1}) := by
      by_cases hu : u = 1
      · exact ⟨⟨v, fun y => Subgroup.mem_zpowers_iff.1 <| hgen _
          (hu ▸ one_mem _) (Subgroup.mem_zpowers v) y⟩⟩
      · obtain ⟨p, hp⟩ := S.exists_centralizer_le_zpowers
          (fun h => hu (hι (h.trans ι.map_one.symm)))
        have hmem : ∀ y, ι y ∈ Subgroup.zpowers p := fun y => hp <|
          hgen ((Subgroup.centralizer {ι u}).comap ι)
            (Subgroup.mem_centralizer_singleton_iff.2 rfl)
            (Subgroup.mem_centralizer_singleton_iff.2 (by
              rw [← map_mul, ← map_mul, huv.eq])) y
        exact isCyclic_of_injective (ι.codRestrict _ hmem)
          fun a b h => hι (congrArg Subtype.val h)
    obtain ⟨a⟩ := nonempty_addEquiv_abelianization_orientableWord 1
    have : IsCyclic (Abelianization (PresentedGroup {orientableWord 1})) :=
      isCyclic_of_surjective Abelianization.of Quotient.mk_surjective
    obtain ⟨c, hc⟩ :=
      IsCyclic.exists_generator (α := Abelianization (PresentedGroup {orientableWord 1}))
    have hall : ∀ f, ∃ k : ℤ, k • a (Additive.ofMul c) = f := fun f => by
      obtain ⟨k, hk⟩ := hc (Additive.toMul (a.symm f))
      refine ⟨k, ?_⟩
      rw [← map_zsmul, ← ofMul_zpow]
      simpa using congrArg (fun z => a (Additive.ofMul z)) hk
    obtain ⟨k, hk⟩ := hall (Pi.single ((0 : Fin 1), (0 : Fin 2)) 1)
    obtain ⟨l, hl⟩ := hall (Pi.single ((0 : Fin 1), (1 : Fin 2)) 1)
    have h1 := congrFun hk ((0 : Fin 1), (0 : Fin 2))
    have h2 := congrFun hk ((0 : Fin 1), (1 : Fin 2))
    have h3 := congrFun hl ((0 : Fin 1), (1 : Fin 2))
    simp at h1 h2 h3
    rcases h2 with h2 | h2 <;> simp [h2] at h1 h3

/-- The group of a closed hyperbolic 3-manifold has a subgroup of finite index that is the group
of a closed orientable hyperbolic manifold fibred with a surface kernel of genus at least 2. -/
theorem exists_surfaceKernel_finiteIndex {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (S : CompleteStructure M) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ConnectedSpace N) (_ : ChartedSpace (EuclideanHalfSpace 3) N)
      (_ : IsManifold (𝓡∂ 3) ∞ N) (S' : CompleteStructure N) (x : N)
      (φ : FundamentalGroup N x →* Multiplicative ℤ) (g : ℕ),
      Nonempty (Manifold.Orientation (𝓡∂ 3) N) ∧ S'.Γ ≤ S.Γ ∧
        (S'.Γ.subgroupOf S.Γ).FiniteIndex ∧ Surjective φ ∧ φ.ker.FG ∧ 2 ≤ g ∧
        Nonempty (φ.ker ≃* PresentedGroup {orientableWord g}) := by
  let _ : ChartedSpace (EuclideanHalfSpace 3) M :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 3) S.Boundaryless)
  have : IsManifold (𝓡∂ 3) ∞ M := S.isManifold_boundaryless
  have := S.t2Space_and_secondCountableTopology.1
  obtain ⟨m⟩ : Nonempty M := inferInstance
  -- an orientable cover whose group embeds in a right-angled Artin group
  obtain ⟨X, _, K, x, hXc, hXfin, hK, H, hH, ⟨eX⟩⟩ :=
    exists_isSpecial_mulEquiv_fundamentalGroup_proved M ⟨S⟩ m
  have := K.compactSpace_of_finite_cells
  obtain ⟨⟨n, Γ, f, hf⟩, -⟩ :=
    CubeComplex.IsSpecial.exists_injective_toRightAngledArtinGroup_and_isVirtualRetract_proved hK x
  obtain ⟨M₁, _, _, _, p₁, S₁, x₁, L, hconn, hcomp, -, hp₁, -, hf₁, -, ⟨o⟩, hLH, -, ⟨eL⟩⟩ :=
    S.exists_orientable_covering m H
  obtain ⟨hT2, hSC⟩ := S₁.t2Space_and_secondCountableTopology
  have hbd : TopManifold.boundary 3 M₁ = ∅ :=
    S₁.manifoldStructure.isClosedManifold.boundary_eq_empty
  have : IsEmpty ↥(TopManifold.boundary 3 M₁) :=
    ⟨fun y => (hbd ▸ y.2 : (y : M₁) ∈ (∅ : Set M₁))⟩
  -- a fibred cover of it
  obtain ⟨⟨M₂, _, _, _, p₂, hconn₂, hp₂, -, hf₂, hloc, hfib⟩, -⟩ :=
    Manifold3.exists_finite_covering_isFibredOverCircle_and_isQuasiFibred_proved o
      S₁.isIrreducible (not_homeomorph_solidTorus_of_boundary_eq_empty hbd)
      ⟨0, ⟨Homeomorph.empty⟩⟩ x₁ (S₁.infinite_fundamentalGroup x₁)
      ⟨⊤, inferInstance, n, Γ,
        f.comp (eX.toMonoidHom.comp ((Subgroup.inclusion hLH).comp
          (eL.symm.toMonoidHom.comp (⊤ : Subgroup (FundamentalGroup M₁ x₁)).subtype))),
        hf.comp (eX.injective.comp ((Subgroup.inclusion_injective hLH).comp
          (eL.symm.injective.comp Subtype.val_injective)))⟩
  obtain ⟨S₂', hle₂, -, hind₂⟩ := S₁.exists_completeStructure_of_isCoveringMap hp₂
  have := S₁.compactSpace_restrict hle₂ (hind₂ hf₂)
  have : CompactSpace M₂ := S₂'.homeomorph.symm.compactSpace
  obtain ⟨hT2', hSC'⟩ := S₂'.t2Space_and_secondCountableTopology
  have hp : IsCoveringMap (p₁ ∘ p₂) :=
    isLocalHomeomorph_iff_isCoveringMap.1 (hp₁.isLocalHomeomorph.comp hp₂.isLocalHomeomorph)
  obtain ⟨S₂, hle, -, hind⟩ := S.exists_completeStructure_of_isCoveringMap hp
  have hfin : ∀ y, ((p₁ ∘ p₂) ⁻¹' {y}).Finite := fun y => by
    rw [preimage_comp, ← biUnion_preimage_singleton]
    exact (hf₁ y).biUnion fun w _ => hf₂ w
  obtain ⟨o₂⟩ := Manifold.nonempty_orientation_of_isLocalDiffeomorph hloc o
  obtain ⟨hor, hbd₂⟩ := isOrientableManifold_and_boundary_eq_empty S₂ o₂
  -- the class of the fibration and its kernel
  have : LocallyPathConnectedSpace M₂ :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M₂
  obtain ⟨x₂⟩ : Nonempty M₂ := inferInstance
  obtain ⟨φ, hφ, hfg⟩ :=
    LowDimensionalTopology.exists_surjective_fg_ker_of_isFibredOverCircle hfib x₂
  obtain ⟨t, ht⟩ := hφ (Multiplicative.ofAdd 1)
  obtain ⟨U, g, -, hWU, hUK, ⟨e⟩, -⟩ :=
    LowDimensionalTopology.exists_surfaceGroup_of_conj_le hor hbd₂ hfg le_rfl (t := t) (by rw [ht]; decide)
      (fun w hw => (MonoidHom.normal_ker φ).conj_mem w hw t)
      fun k hk => ⟨0, by rw [pow_zero, one_mul, inv_one, mul_one]; exact hk⟩
  obtain rfl := le_antisymm hUK hWU
  exact ⟨M₂, inferInstance, hT2', inferInstance, hconn₂, inferInstance, inferInstance, S₂, x₂, φ,
    g, ⟨o₂⟩, hle, hind hfin, hφ, hfg, two_le_genus_of_ker S₂ φ e, ⟨e⟩⟩

end LowDimensionalTopology
