/-
The topological action of a three-cocycle of a finite group.
-/
import Canon.FiniteGauge.TopologicalGaugeAction
import Canon.Lemmas.FiniteGauge.InvariantDegree
import Canon.Lemmas.Manifold.FundamentalCycleClosed

/-!
# The value of a three-cocycle on a field

For a `3`-cocycle `α` of `G` with values in the circle, the value of a field on a closed
component of a manifold is the phase of the pull-back of `α` on a fundamental cycle of that
component, and a component with boundary contributes zero.

## Main results

* `FiniteGauge.BasedThreeManifold.IsClosedPartCycle`: the cycles of the closed components.
* `FiniteGauge.BasedThreeManifold.toCircle_dwValue`: the value does not depend on the chosen
  transport and cycle.
-/

open AlgebraicTopology groupCohomology
open scoped Manifold ContDiff

noncomputable section

universe u

namespace PathTransport

variable {G : Type u} [Group G] {X : Type} [TopologicalSpace X]

/-- The holonomy at the end of a path is the conjugate, by the transport of the path, of the
holonomy at its source. -/
theorem holonomyHom_fundamentalGroupMulEquivOfPath (τ : PathTransport X G) {a b : X}
    (p : Path a b) (v : FundamentalGroup X a) :
    τ.holonomyHom b (FundamentalGroup.fundamentalGroupMulEquivOfPath p v) =
      (τ.toFun p)⁻¹ * τ.holonomyHom a v * τ.toFun p := by
  induction v using Quotient.inductionOn with
  | _ q =>
    change (τ.toFun (p.symm.trans (q.trans p)))⁻¹ = (τ.toFun p)⁻¹ * (τ.toFun q)⁻¹ * τ.toFun p
    rw [τ.map_trans, τ.map_trans, τ.toFun_symm]
    group

/-- The holonomy of a pulled back transport is the composite of the holonomy with the map of
fundamental groups. -/
theorem holonomyHom_comap_eq_comp_mapOfEq {Y : Type} [TopologicalSpace Y]
    (τ : PathTransport X G) (f : C(Y, X)) {y : Y} {x : X} (h : f y = x) :
    (τ.holonomyHom x).comp (FundamentalGroup.mapOfEq f h) = (τ.comap f).holonomyHom y := by
  subst h
  refine MonoidHom.ext fun v => ?_
  change τ.holonomyHom (f y) (FundamentalGroup.mapOfEq f rfl v) = _
  rw [FundamentalGroup.mapOfEq_apply]
  induction v using Quotient.inductionOn with
  | _ q => rfl

end PathTransport

namespace AlgebraicTopology

/-- A chain carried by a clopen set which is a boundary up to a chain off the set is a
boundary. -/
theorem exists_boundary_eq_of_isClopen {X : Type} [TopologicalSpace X] {K : Set X}
    (hK : IsClopen K) {n : ℕ} {d u : singularChain X n} (hd : d ∈ singularChainsIn X K n)
    (hu : u ∈ singularChainsIn X Kᶜ n) {e : singularChain X (n + 1)}
    (he : singularChainBoundary X (n + 1) e = (0 - d - u : singularChain X n)) :
    ∃ e' : singularChain X (n + 1), singularChainBoundary X (n + 1) e' = d := by
  obtain ⟨eK, heK, eB, heB, rfl⟩ := exists_add_of_mem_singularChainsIn_union_of_disjoint
    hK.isOpen hK.isClosed.isOpen_compl disjoint_compl_right
    (show e ∈ singularChainsIn X (K ∪ Kᶜ) (n + 1) by
      rw [Set.union_compl_self]; exact mem_singularChainsIn_univ e)
  obtain ⟨bK, hbK⟩ : ∃ b : singularChain X n, singularChainBoundary X (n + 1) eK = b := ⟨_, rfl⟩
  obtain ⟨bB, hbB⟩ : ∃ b : singularChain X n, singularChainBoundary X (n + 1) eB = b := ⟨_, rfl⟩
  have hK' : bK ∈ singularChainsIn X K n := by
    have h := singularChainBoundary_mem_singularChainsIn heK
    subst hbK
    exact h
  have hB' : bB ∈ singularChainsIn X Kᶜ n := by
    have h := singularChainBoundary_mem_singularChainsIn heB
    subst hbB
    exact h
  have hsum : bK + bB = 0 - d - u := by
    rw [← he, ← hbK, ← hbB]
    exact (map_add (singularChainBoundary X (n + 1)) eK eB).symm
  have h0 : bK + d = 0 := by
    refine eq_zero_of_mem_singularChainsIn_of_disjoint disjoint_compl_right
      (Submodule.add_mem _ hK' hd) ?_
    rw [show bK + d = -u - bB by rw [eq_sub_of_add_eq hsum]; abel]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ hu) hB'
  refine ⟨-eK, ?_⟩
  refine (map_neg (singularChainBoundary X (n + 1)) eK).trans ?_
  rw [hbK]
  exact neg_eq_of_add_eq_zero_right h0

end AlgebraicTopology

namespace FiniteGauge.BasedThreeManifold

variable {G : Type u} [Group G] (D : BasedThreeManifold)

instance : LocallyPathConnectedSpace D.carrier :=
  ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) D.carrier

/-- The union of the components without boundary. -/
def closedPart : Set D.carrier :=
  {x | Disjoint (connectedComponent x) ((𝓡∂ 3).boundary D.carrier)}

variable {D}

theorem connectedComponent_subset_closedPart {x : D.carrier} (hx : x ∈ D.closedPart) :
    connectedComponent x ⊆ D.closedPart := fun y hy => by
  change Disjoint _ _
  rw [← connectedComponent_eq hy]
  exact hx

theorem isInteriorPoint_of_mem_closedPart {x : D.carrier} (hx : x ∈ D.closedPart) :
    (𝓡∂ 3).IsInteriorPoint x :=
  ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).2 fun h =>
    Set.disjoint_left.1 hx mem_connectedComponent h

variable (D)

theorem isClopen_closedPart : IsClopen D.closedPart := by
  refine ⟨⟨isOpen_iff_forall_mem_open.2 fun x hx => ⟨connectedComponent x, fun y hy hK => hx ?_,
    isOpen_connectedComponent, mem_connectedComponent⟩⟩,
    isOpen_iff_forall_mem_open.2 fun x hx => ⟨connectedComponent x,
      connectedComponent_subset_closedPart hx, isOpen_connectedComponent, mem_connectedComponent⟩⟩
  exact connectedComponent_subset_closedPart hK
    (by rw [← connectedComponent_eq hy]; exact mem_connectedComponent)

/-- A cycle of the closed components representing the orientation at each of their points. -/
def IsClosedPartCycle (z : singularChain D.carrier 3) : Prop :=
  z ∈ singularChainsIn D.carrier D.closedPart 3 ∧ singularChainBoundary D.carrier 3 z = 0 ∧
    ∀ x ∈ D.closedPart, Manifold.IsLocalCycleAt D.orientation z x

theorem exists_add_of_closedPart {n : ℕ} (c : singularChain D.carrier n) :
    ∃ cK ∈ singularChainsIn D.carrier D.closedPart n,
      ∃ cB ∈ singularChainsIn D.carrier D.closedPartᶜ n, c = cK + cB :=
  exists_add_of_mem_singularChainsIn_union_of_disjoint D.isClopen_closedPart.isOpen
    D.isClopen_closedPart.isClosed.isOpen_compl disjoint_compl_right
    (by rw [Set.union_compl_self]; exact mem_singularChainsIn_univ c)

theorem exists_isClosedPartCycle : ∃ z, D.IsClosedPartCycle z := by
  obtain ⟨z, hz, hl⟩ := Manifold.exists_forall_isLocalCycleAt D.orientation
    finrank_euclideanSpace_fin D.isClopen_closedPart.isClosed.isCompact
    fun x hx => isInteriorPoint_of_mem_closedPart hx
  obtain ⟨zK, hK, zB, hB, rfl⟩ := D.exists_add_of_closedPart z
  refine ⟨zK, hK, ?_, fun x hx => (hl x hx).of_homologousRel ⟨0, -zB, Submodule.neg_mem _
    (singularChainsIn_mono (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hx)) _ hB), ?_⟩⟩
  · refine eq_zero_of_mem_singularChainsIn_of_disjoint disjoint_compl_right
      (singularChainBoundary_mem_singularChainsIn hK) ?_
    have h := Submodule.sub_mem _ hz (singularChainBoundary_mem_singularChainsIn hB)
    rw [map_add, add_sub_cancel_right] at h
    exact h
  · rw [map_zero]
    abel

variable {D}

/-- Two cycles of the closed components differ by a boundary. -/
theorem IsClosedPartCycle.exists_boundary_eq_sub {z z' : singularChain D.carrier 3}
    (hz : D.IsClosedPartCycle z) (hz' : D.IsClosedPartCycle z') :
    ∃ e : singularChain D.carrier 4, singularChainBoundary D.carrier 4 e = z' - z := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hloc : ∀ x ∈ D.closedPart, HomologousRel {x}ᶜ (z' - z) 0 := fun x hx => by
    obtain ⟨w, u, hu, hw⟩ := Manifold.IsLocalCycleAt.homologousRel hn
      (isInteriorPoint_of_mem_closedPart hx) (hz'.2.2 x hx) (hz.2.2 x hx)
    exact ⟨w, u, hu, by rw [hw]; abel⟩
  have hb : singularChainBoundary D.carrier 3 (z' - z) ∈
      singularChainsIn D.carrier D.closedPartᶜ (3 - 1) := by
    rw [map_sub, hz.2.1, hz'.2.1, sub_zero]
    exact Submodule.zero_mem _
  obtain ⟨e, u, hu, he⟩ := (Manifold.isLocallyDetected_of_isInteriorPoint (I := 𝓡∂ 3) hn
    D.isClopen_closedPart.isClosed.isCompact
      fun x hx => isInteriorPoint_of_mem_closedPart hx).2 (z' - z) hb hloc
  exact exists_boundary_eq_of_isClopen D.isClopen_closedPart
    (Submodule.sub_mem _ hz'.1 hz.1) hu he

/-- A transport whose holonomy at each base point is conjugate to the field. -/
def IsHolonomy (fld : D.Field G) (τ : PathTransport D.carrier G) : Prop :=
  ∀ c, ∃ g : G, τ.holonomyHom (D.base c) = (MulAut.conj g).toMonoidHom.comp (fld c)

theorem exists_isHolonomy (fld : D.Field G) : ∃ τ, IsHolonomy fld τ := by
  obtain ⟨τ, hτ⟩ := PathTransport.exists_forall_holonomyHom_eq D.base D.mk_base fld
  exact ⟨τ, fun c => ⟨1, by rw [hτ]; ext u; simp⟩⟩

variable {α : (Fin 3 → G) → Circle}

/-- The phase is independent of the transport and of the cycle. -/
theorem chainPhase_eq (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) {fld : D.Field G}
    {τ τ' : PathTransport D.carrier G} (hτ : IsHolonomy fld τ) (hτ' : IsHolonomy fld τ')
    {z z' : singularChain D.carrier 3} (hz : D.IsClosedPartCycle z)
    (hz' : D.IsClosedPartCycle z') :
    chainPhase (τ'.cochain α) z' = chainPhase (τ.cochain α) z := by
  choose g hg using hτ
  choose g' hg' using hτ'
  obtain ⟨k, -, rfl⟩ := PathTransport.exists_eq_gauge_of_forall_holonomyHom_conj τ τ' D.base
    D.mk_base (fun c => g c * (g' c)⁻¹) fun c u => by
      simp only [hg, hg', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
  obtain ⟨e, he⟩ := hz.exists_boundary_eq_sub hz'
  rw [chainPhase_cochain_gauge_of_boundary_eq_zero hα τ k hz'.2.1,
    show z' = z + (z' - z) by abel, chainPhase_add_right, ← he,
    chainPhase_cochain_boundary hα τ e, mul_one]

variable (α) in
/-- The value of a field: the angle of its phase on the closed components. -/
def dwValue (fld : D.Field G) : AddCircle (1 : ℝ) :=
  (AddCircle.homeomorphCircle one_ne_zero).symm
    (chainPhase ((exists_isHolonomy fld).choose.cochain α) D.exists_isClosedPartCycle.choose)

/-- The value can be computed with any transport and any cycle. -/
theorem toCircle_dwValue (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) {fld : D.Field G}
    {τ : PathTransport D.carrier G} (hτ : IsHolonomy fld τ)
    {z : singularChain D.carrier 3} (hz : D.IsClosedPartCycle z) :
    AddCircle.toCircle (dwValue α fld) = chainPhase (τ.cochain α) z := by
  rw [dwValue, ← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply]
  exact chainPhase_eq hα hτ (exists_isHolonomy fld).choose_spec hz
    D.exists_isClosedPartCycle.choose_spec

/-- The value of a conjugate field is the value of the field. -/
theorem dwValue_conj (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (g : ConnectedComponents D.carrier → G) (fld : D.Field G) :
    dwValue α (fld.conj g) = dwValue α fld := by
  obtain ⟨z, hz⟩ := D.exists_isClosedPartCycle
  obtain ⟨τ, hτ⟩ := exists_isHolonomy fld
  have hτ' : IsHolonomy (fld.conj g) τ := fun c => by
    obtain ⟨a, ha⟩ := hτ c
    refine ⟨a * (g c)⁻¹, ?_⟩
    ext u
    simp only [ha, Field.conj, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  apply AddCircle.injective_toCircle one_ne_zero
  rw [toCircle_dwValue hα hτ' hz, toCircle_dwValue hα hτ hz]

/-- The value does not depend on the base points. -/
theorem dwValue_rebase (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    {x : ConnectedComponents D.carrier → D.carrier} (p : ∀ c, Path (D.base c) (x c))
    (fld : D.Field G) : dwValue α (fld.rebase p) = dwValue α fld := by
  obtain ⟨z, hz⟩ := D.exists_isClosedPartCycle
  obtain ⟨τ, hτ⟩ := exists_isHolonomy fld
  have hτ' : IsHolonomy (D := D.rebase x p) (fld.rebase p) τ := fun c => by
    obtain ⟨a, ha⟩ := hτ c
    refine ⟨(τ.toFun (p c))⁻¹ * a, MonoidHom.ext fun v => ?_⟩
    obtain ⟨v, rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath (p c)).surjective v
    refine (τ.holonomyHom_fundamentalGroupMulEquivOfPath (p c) v).trans ?_
    change _ = ((τ.toFun (p c))⁻¹ * a) * fld c ((FundamentalGroup.fundamentalGroupMulEquivOfPath
      (p c)).symm (FundamentalGroup.fundamentalGroupMulEquivOfPath (p c) v)) *
        ((τ.toFun (p c))⁻¹ * a)⁻¹
    rw [MulEquiv.symm_apply_apply, ha]
    change _ * (a * fld c v * a⁻¹) * _ = _
    group
  have hz' : (D.rebase x p).IsClosedPartCycle z := hz
  apply AddCircle.injective_toCircle one_ne_zero
  rw [toCircle_dwValue hα hτ' hz', toCircle_dwValue hα hτ hz]
  rfl

namespace Embedding

variable {D₁ D₂ : BasedThreeManifold} (e : D.Embedding D₁)

/-- The continuous map of an embedding. -/
def map : C(D₁.carrier, D.carrier) :=
  ⟨e.toFun, e.isLocalDiffeomorph.contMDiff.continuous⟩

theorem isOpenEmbedding : Topology.IsOpenEmbedding e.toFun :=
  .of_continuous_injective_isOpenMap e.isLocalDiffeomorph.contMDiff.continuous e.injective
    e.isLocalDiffeomorph.isOpenMap

theorem image_connectedComponent (hr : IsClopen (Set.range e.toFun)) (x : D₁.carrier) :
    e.toFun '' connectedComponent x = connectedComponent (e.toFun x) := by
  refine (e.map.continuous.image_connectedComponent_subset x).antisymm ?_
  have hsub : connectedComponent (e.toFun x) ⊆ Set.range e.toFun :=
    hr.connectedComponent_subset (Set.mem_range_self x)
  have hpre : IsPreconnected (e.toFun ⁻¹' connectedComponent (e.toFun x)) := by
    rw [← e.isOpenEmbedding.isInducing.isPreconnected_image, Set.image_preimage_eq_of_subset hsub]
    exact isPreconnected_connectedComponent
  rintro y hy
  obtain ⟨w, rfl⟩ := hsub hy
  exact ⟨w, hpre.subset_connectedComponent mem_connectedComponent hy, rfl⟩

theorem mem_closedPart_iff (hr : IsClopen (Set.range e.toFun)) (x : D₁.carrier) :
    e.toFun x ∈ D.closedPart ↔ x ∈ D₁.closedPart := by
  have hbd : ∀ w, e.toFun w ∈ (𝓡∂ 3).boundary D.carrier ↔ w ∈ (𝓡∂ 3).boundary D₁.carrier :=
    fun w => ((e.isLocalDiffeomorph w).isBoundaryPoint_iff (by simp)).symm
  change Disjoint _ _ ↔ Disjoint _ _
  rw [← e.image_connectedComponent hr x, Set.disjoint_image_left,
    show e.toFun ⁻¹' (𝓡∂ 3).boundary D.carrier = (𝓡∂ 3).boundary D₁.carrier from Set.ext hbd]

theorem isHolonomy_comap {fld : D.Field G} {τ : PathTransport D.carrier G}
    (hτ : IsHolonomy fld τ) : IsHolonomy (e.pull fld) (τ.comap e.map) := fun c => by
  obtain ⟨a, ha⟩ := hτ (ConnectedComponents.mk (e.toFun (D₁.base c)))
  refine ⟨a, ?_⟩
  rw [← τ.holonomyHom_comap_eq_comp_mapOfEq e.map (e.base_eq c).symm, ha]
  rfl

theorem isLocalCycleAt_push (hr : IsClopen (Set.range e.toFun))
    {z : singularChain D₁.carrier 3} (hz : D₁.IsClosedPartCycle z) {v : singularChain D.carrier 3}
    (hv : v ∈ singularChainsIn D.carrier (Set.range e.toFun)ᶜ 3) {x : D.carrier}
    (hx : x ∈ D.closedPart) (hxe : x ∈ Set.range e.toFun) :
    Manifold.IsLocalCycleAt D.orientation (singularChainPush 3 e.map z + v) x := by
  obtain ⟨w, rfl⟩ := hxe
  have hw : w ∈ D₁.closedPart := (e.mem_closedPart_iff hr w).1 hx
  refine Manifold.IsLocalCycleAt.of_homologousRel (z := singularChainPush 3 e.map z)
    (Manifold.IsLocalCycleAt.push finrank_euclideanSpace_fin e.map
      (isInteriorPoint_of_mem_closedPart hw) (isInteriorPoint_of_mem_closedPart hx)
      ((e.isLocalDiffeomorph w).mdifferentiableAt (by simp)) (e.preserves w)
      (fun y hy => e.injective hy) (hz.2.2 w hw)) ⟨0, v, ?_, ?_⟩
  · exact singularChainsIn_mono (Set.compl_subset_compl.2
      (Set.singleton_subset_iff.2 (Set.mem_range_self w))) _ hv
  · rw [map_zero]
    abel

theorem push_mem_range (z : singularChain D₁.carrier 3) :
    singularChainPush 3 e.map z ∈ singularChainsIn D.carrier (Set.range e.toFun) 3 :=
  singularChainPush_mem_singularChainsIn_of_forall 3 e.map (fun w => Set.mem_range_self w) z

end Embedding

/-- The value of a disjoint union is the sum of the values. -/
theorem dwValue_additive (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) {D₁ D₂ : BasedThreeManifold}
    (e₁ : D.Embedding D₁) (e₂ : D.Embedding D₂)
    (h : IsCompl (Set.range e₁.toFun) (Set.range e₂.toFun)) (fld : D.Field G) :
    dwValue α fld = dwValue α (e₁.pull fld) + dwValue α (e₂.pull fld) := by
  obtain ⟨z₁, hz₁⟩ := D₁.exists_isClosedPartCycle
  obtain ⟨z₂, hz₂⟩ := D₂.exists_isClosedPartCycle
  obtain ⟨τ, hτ⟩ := exists_isHolonomy fld
  have hr₁ : IsClopen (Set.range e₁.toFun) :=
    ⟨by rw [← compl_compl (Set.range e₁.toFun), h.compl_eq]
        exact e₂.isOpenEmbedding.isOpen_range.isClosed_compl,
      e₁.isOpenEmbedding.isOpen_range⟩
  have hr₂ : IsClopen (Set.range e₂.toFun) := by rw [← h.compl_eq]; exact hr₁.compl
  have hz : D.IsClosedPartCycle
      (singularChainPush 3 e₁.map z₁ + singularChainPush 3 e₂.map z₂) := by
    refine ⟨Submodule.add_mem _ ?_ ?_, ?_, fun x hx => ?_⟩
    · exact singularChainPush_mem_singularChainsIn 3 e₁.map
        (fun w hw => (e₁.mem_closedPart_iff hr₁ w).2 hw) hz₁.1
    · exact singularChainPush_mem_singularChainsIn 3 e₂.map
        (fun w hw => (e₂.mem_closedPart_iff hr₂ w).2 hw) hz₂.1
    · rw [map_add, singularChainBoundary_singularChainPush,
        singularChainBoundary_singularChainPush, hz₁.2.1, hz₂.2.1, map_zero, map_zero, add_zero]
    · by_cases hx₁ : x ∈ Set.range e₁.toFun
      · exact e₁.isLocalCycleAt_push hr₁ hz₁ (by rw [h.compl_eq]; exact e₂.push_mem_range z₂)
          hx hx₁
      · rw [add_comm]
        exact e₂.isLocalCycleAt_push hr₂ hz₂ (by rw [h.symm.compl_eq]; exact e₁.push_mem_range z₁)
          hx (by rw [← h.compl_eq]; exact hx₁)
  apply AddCircle.injective_toCircle one_ne_zero
  rw [AddCircle.toCircle_add, toCircle_dwValue hα hτ hz,
    toCircle_dwValue hα (e₁.isHolonomy_comap hτ) hz₁,
    toCircle_dwValue hα (e₂.isHolonomy_comap hτ) hz₂, chainPhase_add_right,
    chainPhase_singularChainPush, chainPhase_singularChainPush]
  rfl

/-- A field that extends over a bounded four-manifold has value zero. -/
theorem dwValue_eq_zero_of_bounds (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (fld : D.Field G) {S N : BordismB.ClosedOrientedManifold 3} [IsEmpty S.carrier]
    (B : BordismB S N) (f : C(D.carrier, B.carrier))
    (ψ : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ D.carrier) (hψ : N.orientation.Preserves D.orientation ψ)
    (hf : ∀ x, f (ψ x) = B.outEnd x) (b : ConnectedComponents B.carrier → B.carrier)
    (ν : ∀ d, FundamentalGroup B.carrier (b d) →* G)
    (hν : ∀ c, ∃ p : Path (f (D.base c)) (b (ConnectedComponents.mk (f (D.base c)))), ∃ g : G,
      fld c = (MulAut.conj g).toMonoidHom.comp ((ν _).comp
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
          (FundamentalGroup.map f (D.base c))))) :
    dwValue α fld = 0 := by
  choose T hT using fun d => PathTransport.exists_holonomyHom_eq_of_point (b d) (ν d)
  have hτ : IsHolonomy fld ((PathTransport.ofComponents T).comap f) := fun c => by
    obtain ⟨p, g, hg⟩ := hν c
    set ρ := PathTransport.ofComponents T
    have hd : ρ.holonomyHom (b (ConnectedComponents.mk (f (D.base c)))) = ν _ := by
      rw [PathTransport.holonomyHom_ofComponents]
      have : ConnectedComponents.mk (b (ConnectedComponents.mk (f (D.base c)))) =
          ConnectedComponents.mk (f (D.base c)) :=
        ConnectedComponents.coe_eq_coe'.2 (pathComponent_subset_component _ ⟨p⟩)
      rw [this, hT]
    refine ⟨ρ.toFun p * g⁻¹, MonoidHom.ext fun v => ?_⟩
    have hv := ρ.holonomyHom_fundamentalGroupMulEquivOfPath p
      (FundamentalGroup.map f (D.base c) v)
    rw [hd] at hv
    have hc : (ρ.comap f).holonomyHom (D.base c) v =
        ρ.holonomyHom (f (D.base c)) (FundamentalGroup.map f (D.base c) v) := by
      induction v using Quotient.inductionOn with
      | _ q => rfl
    simp only [hg, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hv, hc]
    group
  have hint : ∀ x, (𝓡∂ 3).IsInteriorPoint x := fun x => by
    obtain ⟨w, rfl⟩ := ψ.surjective x
    exact ((ψ.isLocalDiffeomorph w).isInteriorPoint_iff (by simp)).1
      BoundarylessManifold.isInteriorPoint
  have hK : ∀ x, x ∈ D.closedPart := fun x => Set.disjoint_left.2 fun w _ hw =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint w).1 (hint w) hw
  obtain ⟨y, hy⟩ := N.exists_isFundamentalCycle
  have hyb : singularChainBoundary N.carrier 3 y = 0 := hy.boundary_eq_zero
  let ψ' : C(N.carrier, D.carrier) := ⟨ψ, ψ.continuous⟩
  have hz : D.IsClosedPartCycle (singularChainPush 3 ψ' y) := by
    refine ⟨singularChainPush_mem_singularChainsIn_of_forall 3 ψ' (fun w => hK _) y, ?_,
      fun x _ => ?_⟩
    · rw [singularChainBoundary_singularChainPush, hyb, map_zero]
    · obtain ⟨w, rfl⟩ := ψ.surjective x
      exact Manifold.IsLocalCycleAt.push finrank_euclideanSpace_fin ψ'
        BoundarylessManifold.isInteriorPoint (hint _) (ψ.mdifferentiable (by simp) w) (hψ w)
        (fun a ha => ψ.injective ha) (hy.2.2 w BoundarylessManifold.isInteriorPoint)
  obtain ⟨s, hs⟩ := S.exists_isFundamentalCycle
  obtain ⟨w, -, hw⟩ := B.exists_isFundamentalCycle_boundary_eq hs hy
  rw [singularChain_eq_zero_of_isEmpty s, map_zero, sub_zero] at hw
  apply AddCircle.injective_toCircle one_ne_zero
  rw [toCircle_dwValue hα hτ hz, AddCircle.toCircle_zero]
  have hφ : ((PathTransport.ofComponents T).comap f).cochain α =
      (PathTransport.ofComponents T).cochain α ∘ singularSimplexMap 3 f := rfl
  rw [hφ, ← chainPhase_singularChainPush, ← singularChainPush_comp,
    show f.comp ψ' = B.outEnd from ContinuousMap.ext hf, ← hw,
    chainPhase_cochain_boundary hα]

end FiniteGauge.BasedThreeManifold

open FiniteGauge

variable {G : Type u} [Group G] [Finite G]

namespace FiniteGauge.BasedThreeManifold

/-- The components of a manifold that have boundary. -/
abbrev BoundedComponent (D : BasedThreeManifold) : Type :=
  {c : ConnectedComponents D.carrier // D.base c ∉ D.closedPart}

theorem mk_mem_closedPart_iff {D : BasedThreeManifold} (x : D.carrier) :
    D.base (ConnectedComponents.mk x) ∈ D.closedPart ↔ x ∈ D.closedPart := by
  have h : connectedComponent (D.base (ConnectedComponents.mk x)) = connectedComponent x :=
    connectedComponent_eq (ConnectedComponents.coe_eq_coe'.1 (D.mk_base _)) |>.symm
  change Disjoint _ _ ↔ Disjoint _ _
  rw [h]

variable {D D₁ D₂ : BasedThreeManifold} (e₁ : D.Embedding D₁) (e₂ : D.Embedding D₂)

/-- The map of components of an embedding. -/
def Embedding.mapComponent (c : ConnectedComponents D₁.carrier) : ConnectedComponents D.carrier :=
  ConnectedComponents.mk (e₁.toFun (D₁.base c))

theorem Embedding.mapComponent_injective (hr : IsClopen (Set.range e₁.toFun)) :
    Function.Injective e₁.mapComponent := fun c c' h => by
  have h' : e₁.toFun (D₁.base c) ∈ e₁.toFun '' connectedComponent (D₁.base c') := by
    rw [e₁.image_connectedComponent hr]
    exact ConnectedComponents.coe_eq_coe'.1 h
  obtain ⟨w, hw, hwe⟩ := h'
  rw [e₁.injective hwe] at hw
  rw [← D₁.mk_base c, ← D₁.mk_base c']
  exact ConnectedComponents.coe_eq_coe'.2 hw

theorem card_boundedComponent_additive (h : IsCompl (Set.range e₁.toFun) (Set.range e₂.toFun)) :
    Nat.card D.BoundedComponent = Nat.card D₁.BoundedComponent + Nat.card D₂.BoundedComponent := by
  have hr₁ : IsClopen (Set.range e₁.toFun) :=
    ⟨by rw [← compl_compl (Set.range e₁.toFun), h.compl_eq]
        exact e₂.isOpenEmbedding.isOpen_range.isClosed_compl,
      e₁.isOpenEmbedding.isOpen_range⟩
  have hr₂ : IsClopen (Set.range e₂.toFun) := by rw [← h.compl_eq]; exact hr₁.compl
  have hfin : ∀ D' : BasedThreeManifold, Finite (ConnectedComponents D'.carrier) := fun D' =>
    finite_of_compact_of_discrete
  have hiff : ∀ {D' : BasedThreeManifold} (e : D.Embedding D'), IsClopen (Set.range e.toFun) →
      ∀ c, D.base (e.mapComponent c) ∈ D.closedPart ↔ D'.base c ∈ D'.closedPart :=
    fun e hr c => (mk_mem_closedPart_iff _).trans (e.mem_closedPart_iff hr _)
  let f : D₁.BoundedComponent ⊕ D₂.BoundedComponent → D.BoundedComponent :=
    Sum.elim (fun c => ⟨e₁.mapComponent c, fun hc => c.2 ((hiff e₁ hr₁ c).1 hc)⟩)
      (fun c => ⟨e₂.mapComponent c, fun hc => c.2 ((hiff e₂ hr₂ c).1 hc)⟩)
  have hne : ∀ c c', e₁.mapComponent c ≠ e₂.mapComponent c' := fun c c' he =>
    Set.disjoint_left.1 h.disjoint (hr₁.connectedComponent_subset (Set.mem_range_self _)
      (ConnectedComponents.coe_eq_coe'.1 he.symm)) (Set.mem_range_self _)
  have hf : Function.Bijective f := by
    refine ⟨?_, fun c => ?_⟩
    · rintro (c | c) (c' | c') he <;> have he' := congrArg Subtype.val he
      · exact congrArg Sum.inl (Subtype.ext (e₁.mapComponent_injective hr₁ he'))
      · exact absurd he' (hne _ _)
      · exact absurd he'.symm (hne _ _)
      · exact congrArg Sum.inr (Subtype.ext (e₂.mapComponent_injective hr₂ he'))
    · obtain ⟨w, hw⟩ | ⟨w, hw⟩ : D.base c.1 ∈ Set.range e₁.toFun ∨
          D.base c.1 ∈ Set.range e₂.toFun := by
        have := h.sup_eq_top.ge (Set.mem_univ (D.base c.1))
        exact this
      · have hc : e₁.mapComponent (ConnectedComponents.mk w) = c.1 := by
          rw [← D.mk_base c.1, ← hw]
          refine ConnectedComponents.coe_eq_coe'.2 (e₁.map.continuous.mapsTo_connectedComponent w
            (ConnectedComponents.coe_eq_coe'.1 (D₁.mk_base _)))
        exact ⟨Sum.inl ⟨ConnectedComponents.mk w, fun hk => c.2 (hc ▸ (hiff e₁ hr₁ _).2 hk)⟩,
          Subtype.ext hc⟩
      · have hc : e₂.mapComponent (ConnectedComponents.mk w) = c.1 := by
          rw [← D.mk_base c.1, ← hw]
          refine ConnectedComponents.coe_eq_coe'.2 (e₂.map.continuous.mapsTo_connectedComponent w
            (ConnectedComponents.coe_eq_coe'.1 (D₂.mk_base _)))
        exact ⟨Sum.inr ⟨ConnectedComponents.mk w, fun hk => c.2 (hc ▸ (hiff e₂ hr₂ _).2 hk)⟩,
          Subtype.ext hc⟩
  rw [← Nat.card_eq_of_bijective f hf]
  exact Nat.card_sum

theorem card_boundedComponent_eq_zero (hD : (𝓡∂ 3).boundary D.carrier = ∅) :
    Nat.card D.BoundedComponent = 0 := by
  have : IsEmpty D.BoundedComponent := ⟨fun c => c.2 (by
    change Disjoint _ _
    rw [hD]
    exact Set.disjoint_empty _)⟩
  exact Nat.card_of_isEmpty

end FiniteGauge.BasedThreeManifold
