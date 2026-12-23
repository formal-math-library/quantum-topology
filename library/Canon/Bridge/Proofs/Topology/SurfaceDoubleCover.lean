import Canon.Bridge.Proofs.Algebra.IndexTwoFree
import Canon.Bridge.Proofs.Topology.GraphCoverEuler
import Canon.Lemmas.Covering.FibreIndex
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.CappedEuler
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SurfaceRanks
import Canon.Other.Proofs.Lemmas.Manifold.InteriorHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.WallGroup
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PointComplementFree
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Boundary
import Canon.Other.Proofs.Lemmas.TQFT.Surface.PantsBandEuler
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.Basic

/-!
# The Euler characteristic of a double cover of a compact surface

A compact surface, with or without boundary, orientable or not, connected or not, has an Euler
characteristic, and a two-sheeted cover of it has twice as much: off a point for a closed
component and in the interior for a bordered one the fundamental group is free, and the kernel of
a homomorphism of a free group on `n` generators onto the group of order two is free on `2 n - 1`.

## Main results

* `Canon.exists_hasEulerChar_of_two_sheeted`: the Euler characteristic doubles.
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon

/-- The charts of the base carry over to the total space of a covering. -/
@[instance_reducible]
def chartedSpaceOfIsLocalHomeomorph {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (H : Type*) [TopologicalSpace H] [ChartedSpace H X] {q : E → X} (hq : IsLocalHomeomorph q) :
    ChartedSpace H E where
  atlas := range fun y => (hq y).choose.trans (chartAt H (q y))
  chartAt y := (hq y).choose.trans (chartAt H (q y))
  mem_chart_source y := ⟨(hq y).choose_spec.1, by
    show (hq y).choose y ∈ (chartAt H (q y)).source
    rw [← congrFun (hq y).choose_spec.2 y]
    exact mem_chart_source H (q y)⟩
  chart_mem_atlas y := mem_range_self y

/-- A finitely generated free group is free on finitely many generators. -/
theorem exists_mulEquiv_freeGroup_fin_of_fg {G : Type*} [Group G] [IsFreeGroup G] (hG : Group.FG G) :
    ∃ n, Nonempty (G ≃* FreeGroup (Fin n)) := by
  classical
  have := hG.finite_monoidHom (Multiplicative (ZMod 2))
  have : Finite (IsFreeGroup.Generators G) :=
    Finite.of_injective
      (fun i => IsFreeGroup.lift (fun j : IsFreeGroup.Generators G =>
        if j = i then Multiplicative.ofAdd (1 : ZMod 2) else 1)) fun i j hij => by
      by_contra hne
      have := congrFun (IsFreeGroup.lift.injective hij) i
      simp [hne] at this
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin (IsFreeGroup.Generators G)
  exact ⟨n, ⟨(IsFreeGroup.toFreeGroup G).trans (FreeGroup.freeGroupCongr σ)⟩⟩

/-- The abelianisation of a group free on `n` generators is free of rank `n`. -/
def abelianizedEquivOfFreeGroup {G : Type*} [Group G] {n : ℕ} (e : G ≃* FreeGroup (Fin n)) :
    Additive (Abelianization G) ≃+ (Fin n → ℤ) :=
  ((MulEquiv.toAdditive e.abelianizationCongr).trans (FreeAbelianGroup.equivFinsupp (Fin n))).trans
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).toAddEquiv

section OpenSurface

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [NoncompactSpace X] [PathConnectedSpace X]

/-- A two-sheeted cover of an open connected surface whose group is free on `n` generators has
Euler characteristic twice `1 - n`, that of the surface. -/
theorem hasEulerChar_of_two_sheeted_free {x : X} {n : ℕ}
    (e : FundamentalGroup X x ≃* FreeGroup (Fin n)) {q : Y → X} (hq : IsCoveringMap q)
    (h2 : ∀ x, Nat.card (q ⁻¹' {x}) = 2) :
    HasEulerChar X (1 - (n : ℤ)) ∧ HasEulerChar Y (2 * (1 - (n : ℤ))) := by
  have hX : HasEulerChar X (1 - (n : ℤ)) := by
    simpa using hasEulerChar_noncompactSurface (abelianizedEquivOfFreeGroup e)
  refine ⟨hX, ?_⟩
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  have : Finite (q ⁻¹' {x}) := Nat.finite_of_card_ne_zero (by rw [h2]; norm_num)
  obtain ⟨a, b, hab, hall⟩ := Nat.card_eq_two_iff.1 (h2 x)
  have hm : ∀ d : q ⁻¹' {x}, d = a ∨ d = b := fun d => by simpa using hall.ge (mem_univ d)
  obtain ⟨χ, hχ⟩ := hq.exists_monoidHom_zmod_two_monodromy_eq_iff (h2 x) a
  by_cases h1 : χ = 1
  · -- trivial monodromy: two copies
    have hfix : ∀ (c : q ⁻¹' {x}) γ, hq.monodromy γ c = c := by
      intro c γ
      have ha : hq.monodromy γ a = a := (hχ γ).2 (by simp [h1])
      rcases hm c with rfl | rfl
      · exact ha
      · rcases hm (hq.monodromy γ c) with h | h
        · exact absurd ((hq.monodromy_bijective γ).1 (ha.trans h.symm)) hab
        · exact h
    obtain ⟨s, hs, hqs⟩ := hq.exists_continuousMap_section_of_forall_monodromy_eq a (hfix a)
    obtain ⟨t, ht, hqt⟩ := hq.exists_continuousMap_section_of_forall_monodromy_eq b (hfix b)
    have hne : ∀ y, s y ≠ t y := fun y he => by
      have : (s : X → Y) = t := hq.eq_of_comp_eq s.continuous t.continuous
        (funext fun z => (hqs z).trans (hqt z).symm) y he
      exact hab (Subtype.ext (hs.symm.trans ((congrFun this x).trans ht)))
    have hemb : ∀ s : C(X, Y), (∀ y, q (s y) = y) → IsOpenEmbedding s := fun s hs =>
      (IsLocalHomeomorph.of_comp (g := q) (by
        rw [show q ∘ s = (Homeomorph.refl X : X → X) from funext hs]
        exact (Homeomorph.refl X).isLocalHomeomorph)
        hq.isLocalHomeomorph s.continuous).isOpenEmbedding_of_injective
        fun y y' h => (hs y).symm.trans ((congrArg q h).trans (hs y'))
    let f : X ⊕ X → Y := Sum.elim s t
    have hf : IsOpenEmbedding f := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (s.continuous.sumElim t.continuous) ?_ ((hemb s hqs).isOpenMap.sumElim (hemb t hqt).isOpenMap)
      rintro (u | u) (v | v) h <;> simp only [f, Sum.elim_inl, Sum.elim_inr] at h <;>
        have huv := congrArg q h <;> simp only [hqs, hqt] at huv <;> subst huv
      exacts [rfl, absurd h (hne _), absurd h.symm (hne _), rfl]
    have hsurj : Function.Surjective f := fun y => by
      have : Finite (q ⁻¹' {q y}) := Nat.finite_of_card_ne_zero (by rw [h2]; norm_num)
      obtain ⟨u, v, huv, hall⟩ := Nat.card_eq_two_iff.1 (h2 (q y))
      have hm : ∀ d : q ⁻¹' {q y}, d = u ∨ d = v := fun d => by simpa using hall.ge (mem_univ d)
      let S' : q ⁻¹' {q y} := ⟨s (q y), hqs _⟩
      let T' : q ⁻¹' {q y} := ⟨t (q y), hqt _⟩
      have hST : S' ≠ T' := fun h => hne _ (congrArg Subtype.val h)
      have : (⟨y, rfl⟩ : q ⁻¹' {q y}) = S' ∨ (⟨y, rfl⟩ : q ⁻¹' {q y}) = T' := by
        rcases hm ⟨y, rfl⟩ with h | h <;> rcases hm S' with h' | h' <;>
          rcases hm T' with h'' | h'' <;> simp_all
      rcases this with h | h
      · exact ⟨Sum.inl (q y), (congrArg Subtype.val h).symm⟩
      · exact ⟨Sum.inr (q y), (congrArg Subtype.val h).symm⟩
    rw [two_mul]
    exact (hX.sum hX).of_homeomorph (hf.toHomeomorphOfSurjective hsurj)
  · -- a connected cover
    have : T2Space Y := hq.t2Space
    let _ := chartedSpaceOfIsLocalHomeomorph (EuclideanSpace ℝ (Fin 2)) hq.isLocalHomeomorph
    have : LocallyPathConnectedSpace Y :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) Y
    obtain ⟨γ, hγ⟩ : ∃ γ, χ γ ≠ 1 := by
      by_contra! h
      exact h1 (MonoidHom.ext h)
    have hjoin : ∀ c : q ⁻¹' {x}, Joined (a : Y) c := by
      intro c
      by_cases hc : c = a
      · rw [hc]
      induction γ using Path.Homotopic.Quotient.ind with
      | mk p =>
      let P := hq.liftPath p a (p.source.trans a.2.symm)
      have hcm : hq.monodromy (Path.Homotopic.Quotient.mk p) a = c := by
        rcases hm c with h | h
        · exact absurd h hc
        · rcases hm (hq.monodromy (Path.Homotopic.Quotient.mk p) a) with h' | h'
          · exact absurd h' (fun e => hγ ((hχ _).1 e))
          · exact h'.trans h.symm
      rw [← hcm]
      exact ⟨⟨P, hq.liftPath_zero _ _ _, rfl⟩⟩
    have : PathConnectedSpace Y := by
      refine ⟨⟨a⟩, fun y z => ?_⟩
      have key : ∀ y, Joined (a : Y) y := fun y => by
        let p := PathConnectedSpace.somePath (q y) x
        let P := hq.liftPath p y p.source
        have hend : q (P 1) = x :=
          (congrFun (hq.liftPath_lifts p y p.source) 1).trans p.target
        exact (hjoin ⟨P 1, hend⟩).trans
          (Joined.symm ⟨⟨P, hq.liftPath_zero _ _ _, rfl⟩⟩)
      exact (key y).symm.trans (key z)
    have : NoncompactSpace Y := by
      refine not_compactSpace_iff.1 fun h => noncompact_univ X ?_
      have hsurj : Function.Surjective q := fun y => by
        have : Nonempty (q ⁻¹' {y}) :=
          (Nat.card_pos_iff.1 (by rw [h2]; norm_num)).1
        exact ⟨(Classical.arbitrary (q ⁻¹' {y})).1, (Classical.arbitrary (q ⁻¹' {y})).2⟩
      rw [← hsurj.range_eq]
      exact isCompact_range hq.continuous
    have hrange : (FundamentalGroup.mapOfEq ⟨q, hq.continuous⟩ a.2).range = χ.ker := by
      ext g
      rw [hq.mem_range_mapOfEq_iff, MonoidHom.mem_ker]
      exact hχ g
    have hinj : Function.Injective (FundamentalGroup.mapOfEq ⟨q, hq.continuous⟩ a.2) := by
      intro u v huv
      have hxa : (⟨q, hq.continuous⟩ : C(Y, X)) (a : Y) = x := a.2
      have huv' := ((FundamentalGroup.mapOfEq_apply _ hxa u).symm.trans huv).trans
        (FundamentalGroup.mapOfEq_apply _ hxa v)
      exact hq.injective_path_homotopic_map _ _ (eq_of_heq
        (((Path.Homotopic.Quotient.cast_heq _ _).symm.trans (heq_of_eq huv')).trans
          (Path.Homotopic.Quotient.cast_heq _ _)))
    obtain ⟨k⟩ := FreeGroup.nonempty_ker_mulEquiv e χ h1
    have hY := hasEulerChar_noncompactSurface (abelianizedEquivOfFreeGroup
      (((MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)).trans k))
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact absurd (MonoidHom.ext fun g => by
          obtain rfl : g = 1 := e.injective (Subsingleton.elim _ _)
          exact map_one χ) h1
      · exact h
    convert hY using 1
    rw [Fintype.card_fin]
    omega

end OpenSurface

/-- The fibres of the restriction of a map over a subset are those of the map. -/
theorem natCard_fibre_restrictPreimage {E S : Type*} {p : E → S} (A : Set S) (x : A) :
    Nat.card (A.restrictPreimage p ⁻¹' {x}) = Nat.card (p ⁻¹' {x.1}) :=
  Nat.card_congr
    { toFun := fun w => ⟨w.1.1, congrArg Subtype.val w.2⟩
      invFun := fun e => ⟨⟨e.1, show p e.1 ∈ A from mem_of_eq_of_mem e.2 x.2⟩, Subtype.ext e.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

section Surface

variable {S E : Type} [TopologicalSpace S] [TopologicalSpace E]

/-- A compact Hausdorff space with a local homeomorphism to a surface is a surface. -/
theorem IsTopologicalManifoldWithBoundary.of_isLocalHomeomorph [CompactSpace E] [T2Space E]
    (hS : IsTopologicalManifoldWithBoundary 2 S) {p : E → S} (hp : IsLocalHomeomorph p) :
    IsTopologicalManifoldWithBoundary 2 E := by
  let _ := hS.atlas
  let _ := chartedSpaceOfIsLocalHomeomorph (EuclideanHalfSpace 2) hp
  have := (𝓡∂ 2).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) E
  exact isTopologicalManifoldWithBoundary_of_chartedSpace

/-- A local homeomorphism carries interior points to interior points and back. -/
theorem preimage_manifoldInterior {p : E → S} (hp : IsLocalHomeomorph p) :
    p ⁻¹' manifoldInterior 2 S = manifoldInterior 2 E := by
  ext y
  obtain ⟨e, hy, rfl⟩ := hp y
  exact (OpenPartialHomeomorph.mem_manifoldInterior_iff e hy).symm

/-- Over an evenly covered set the total space is two copies. -/
theorem HasEulerChar.preimage_two_sheeted {A : Set S} {p : E → S} {F : Type} [TopologicalSpace F]
    [DiscreteTopology F] (hF : Nat.card F = 2) (t : Bundle.Trivialization F p) (hA : A ⊆ t.baseSet)
    {χ : ℤ} (h : HasEulerChar A χ) : HasEulerChar (p ⁻¹' A) (2 * χ) := by
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [hF]; norm_num)
  let σ : F ≃ₜ Unit ⊕ Unit :=
    (Homeomorph.mk (Finite.equivFinOfCardEq hF) (by fun_prop) (by fun_prop)).trans
      (Homeomorph.mk (finTwoEquiv.trans Equiv.boolEquivPUnitSumPUnit) (by fun_prop) (by fun_prop))
  let φ : (p ⁻¹' A : Set E) ≃ₜ A ⊕ A :=
    (((t.preimageHomeomorph hA).trans ((Homeomorph.refl A).prodCongr σ)).trans
      (Homeomorph.prodSumDistrib (X := A) (Y := Unit) (Z := Unit))).trans
        ((Homeomorph.prodUnique A Unit).sumCongr (Homeomorph.prodUnique A Unit))
  rw [two_mul]
  exact (h.sum h).of_homeomorph φ.symm

/-- The double cover of a connected compact surface. -/
theorem exists_hasEulerChar_of_two_sheeted_connected [CompactSpace S] [CompactSpace E]
    [ConnectedSpace S] (hS : IsTopologicalManifoldWithBoundary 2 S) {p : E → S}
    (hp : IsCoveringMap p) (h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2) :
    ∃ χ, HasEulerChar S χ ∧ HasEulerChar E (2 * χ) := by
  have := hS.t2Space
  have := hS.secondCountable
  have : T2Space E := hp.t2Space
  have := hS.locallyPathConnectedSpace
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have h2' : ∀ (A : Set S) (x : A), Nat.card (A.restrictPreimage p ⁻¹' {x}) = 2 := fun A x =>
    (natCard_fibre_restrictPreimage A x).trans (h2 x.1)
  by_cases hb : (manifoldBoundary 2 S).Nonempty
  · -- a bordered surface has the homotopy type of its interior
    obtain ⟨eS⟩ := hS.nonempty_homotopyEquiv_manifoldInterior
    have hE := hS.of_isLocalHomeomorph hp.isLocalHomeomorph
    obtain ⟨eE⟩ := hE.nonempty_homotopyEquiv_manifoldInterior
    choose c hc using fun x : manifoldInterior 2 S => x.2
    have : Nonempty (manifoldInterior 2 S) := ⟨eS.invFun (Classical.arbitrary S)⟩
    let j : OpenPartialHomeomorph (manifoldInterior 2 S) S :=
      isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (manifoldInterior 2 S) :=
      { atlas := range fun x => j.trans (c x)
        chartAt := fun x => j.trans (c x)
        mem_chart_source := fun x => ⟨mem_univ _, hc x⟩
        chart_mem_atlas := mem_range_self }
    obtain ⟨H⟩ := eS.left_inv
    have : PathConnectedSpace (manifoldInterior 2 S) := by
      have hj : ∀ q, Joined (eS.invFun (eS.toFun q)) q := fun q =>
        ⟨(H.evalAt q).cast (by simp) (by simp)⟩
      exact ⟨⟨eS.invFun (Classical.arbitrary S)⟩, fun a b => ((hj a).symm.trans
        ⟨(PathConnectedSpace.somePath (eS.toFun a) (eS.toFun b)).map eS.invFun.continuous⟩).trans
          (hj b)⟩
    have : NoncompactSpace (manifoldInterior 2 S) := by
      refine not_compactSpace_iff.1 fun h => ?_
      have hcl : IsClopen (manifoldInterior 2 S) :=
        ⟨(isCompact_iff_compactSpace.2 h).isClosed, isOpen_manifoldInterior⟩
      obtain ⟨y, hy⟩ := hb
      exact hy ((hcl.eq_univ ⟨_, (eS.invFun (Classical.arbitrary S)).2⟩).ge (mem_univ y))
    let x : manifoldInterior 2 S := eS.invFun (Classical.arbitrary S)
    obtain ⟨cc⟩ := eS.nonempty_fundamentalGroup_mulEquiv x
    let _ := hS.atlas
    have hfg : Group.FG (FundamentalGroup S (eS.toFun x)) :=
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 2) S).fundamentalGroup_fg _
    have := hS.isFreeGroup_of_manifoldBoundary_nonempty hb (eS.toFun x)
    obtain ⟨n, ⟨f⟩⟩ := exists_mulEquiv_freeGroup_fin_of_fg hfg
    obtain ⟨h₁, h₂⟩ := hasEulerChar_of_two_sheeted_free (cc.trans f)
      (hp.restrictPreimage (manifoldInterior 2 S)) (h2' _)
    exact ⟨_, h₁.of_homotopyEquiv eS, (h₂.of_homeomorph
      (Homeomorph.setCongr (preimage_manifoldInterior hp.isLocalHomeomorph))).of_homotopyEquiv eE⟩
  · -- a closed surface is cut into the complement of a point and a disc about it
    rw [not_nonempty_iff_eq_empty] at hb
    have hint := manifoldBoundary_eq_empty_iff.1 hb
    obtain ⟨p₀⟩ := (inferInstance : Nonempty S)
    choose c hc using fun x : S => hint.ge (mem_univ x)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S :=
      { atlas := range c, chartAt := c, mem_chart_source := hc, chart_mem_atlas := mem_range_self }
    let U : TopologicalSpace.Opens S := ⟨{p₀}ᶜ, isOpen_compl_singleton⟩
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ({p₀}ᶜ : Set S) :=
      (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) U)
    have hpc := (isPathConnected_compl_point_and_surjective (hint.ge (mem_univ p₀))).1
    have : PathConnectedSpace ({p₀}ᶜ : Set S) := isPathConnected_iff_pathConnectedSpace.1 hpc
    obtain ⟨x₀, hx₀⟩ := hpc.nonempty
    let x : ({p₀}ᶜ : Set S) := ⟨x₀, hx₀⟩
    have : NoncompactSpace ({p₀}ᶜ : Set S) := by
      refine not_compactSpace_iff.1 fun h => ?_
      have hclopen : IsClopen ({p₀} : Set S) :=
        ⟨isClosed_singleton, by simpa using (isCompact_iff_compactSpace.2 h).isClosed.isOpen_compl⟩
      exact hx₀ ((hclopen.eq_univ (singleton_nonempty p₀)).ge (mem_univ x₀))
    have hfree := isFreeGroup_compl_point hS hb p₀ x
    obtain ⟨n, ⟨f⟩⟩ := exists_mulEquiv_freeGroup_fin_of_fg
      (fundamentalGroup_fg_of_homeomorph_compl_finite (EuclideanSpace ℝ (Fin 2))
        (finite_singleton p₀) (Homeomorph.refl _) x)
    obtain ⟨h₁, h₂⟩ := hasEulerChar_of_two_sheeted_free f (hp.restrictPreimage ({p₀}ᶜ : Set S))
      (h2' _)
    -- the disc
    have := (hp p₀).1
    obtain ⟨y₀⟩ : Nonempty (p ⁻¹' {p₀}) := (Nat.card_pos_iff.1 (by rw [h2]; norm_num)).1
    have : Nonempty (p ⁻¹' {p₀}) := ⟨y₀⟩
    set t := (hp p₀).toTrivialization
    let e : OpenPartialHomeomorph S ℂ :=
      (c p₀).transHomeomorph Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
    have hpe : p₀ ∈ e.source := hc p₀
    have hn : e.target ∩ e.symm ⁻¹' t.baseSet ∈ 𝓝 (e p₀) := Filter.inter_mem
      (e.open_target.mem_nhds (e.map_source hpe))
      ((e.continuousAt_symm (e.map_source hpe)).preimage_mem_nhds (t.open_baseSet.mem_nhds
        (by rw [e.left_inv hpe]; exact (hp p₀).mem_toTrivialization_baseSet)))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hn
    have hbt : ball (e p₀) r ⊆ e.symm.source := hball.trans inter_subset_left
    let B : Set S := e.symm '' ball (e p₀) r
    have hBo : IsOpen B := e.symm.isOpen_image_of_subset_source isOpen_ball hbt
    have hBt : B ⊆ t.baseSet := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hball hz).2
    have hB : HasEulerChar B 1 := by
      have : ContractibleSpace (ball (e p₀) r) :=
        (convex_ball _ _).contractibleSpace ⟨_, mem_ball_self hr⟩
      exact hasEulerChar_of_contractible.of_homeomorph
        (e.symm.homeomorphOfImageSubsetSource (s := ball (e p₀) r) hbt rfl)
    have hBp : HasEulerChar ↥({p₀}ᶜ ∩ B) 0 := by
      have himg : e.symm '' (ball (e p₀) r \ {e p₀}) = {p₀}ᶜ ∩ B := by
        ext y
        constructor
        · rintro ⟨z, ⟨hz, hne⟩, rfl⟩
          exact ⟨fun h => hne ((e.right_inv (hbt hz)).symm.trans (congrArg e h)), z, hz, rfl⟩
        · rintro ⟨hne, z, hz, rfl⟩
          exact ⟨z, ⟨hz, fun h => hne (show e.symm z = p₀ by
            rw [show z = e p₀ from h]; exact e.left_inv hpe)⟩, rfl⟩
      exact (TQFT.hasEulerChar_punctured (convex_ball (e p₀) r) (half_pos hr)
        (closedBall_subset_ball (half_lt_self hr))).of_homeomorph
          (e.symm.homeomorphOfImageSubsetSource (s := ball (e p₀) r \ {e p₀})
            (sdiff_subset.trans hbt) himg)
    have hcover : ({p₀}ᶜ : Set S) ∪ B = univ := eq_univ_of_forall fun y => by
      by_cases hy : y = p₀
      · exact Or.inr ⟨e p₀, mem_ball_self hr, by rw [e.left_inv hpe, hy]⟩
      · exact Or.inl hy
    refine ⟨_, h₁.of_cover isOpen_compl_singleton hBo hcover hB hBp, ?_⟩
    convert h₂.of_cover (isOpen_compl_singleton.preimage hp.continuous)
      (hBo.preimage hp.continuous) (by rw [← preimage_union, hcover, preimage_univ])
      (hB.preimage_two_sheeted (h2 p₀) t hBt)
      (show HasEulerChar ↥(p ⁻¹' ({p₀}ᶜ ∩ B)) (2 * 0) from
        hBp.preimage_two_sheeted (h2 p₀) t (inter_subset_right.trans hBt)) using 1
    ring

/-- **Double covers of compact surfaces.**  A compact surface and a two-sheeted cover of it have
Euler characteristics `χ` and `2 χ`. -/
theorem exists_hasEulerChar_of_two_sheeted [CompactSpace S] [CompactSpace E]
    (hS : IsTopologicalManifoldWithBoundary 2 S) {p : E → S}
    (hp : IsCoveringMap p) (h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2) :
    ∃ χ, HasEulerChar S χ ∧ HasEulerChar E (2 * χ) := by
  classical
  have := hS.t2Space
  have := hS.locallyPathConnectedSpace
  have := hS.finite_connectedComponents
  let _ := Fintype.ofFinite (ConnectedComponents S)
  let A : ConnectedComponents S → Set S := fun C => ConnectedComponents.mk ⁻¹' {C}
  have hA : ∀ C, IsClopen (A C) := fun C =>
    (isClopen_discrete _).preimage ConnectedComponents.continuous_coe
  have key : ∀ C, ∃ χ, HasEulerChar (A C) χ ∧ HasEulerChar (p ⁻¹' A C) (2 * χ) := by
    intro C
    have : CompactSpace (A C) := isCompact_iff_compactSpace.1 (hA C).1.isCompact
    have : CompactSpace (p ⁻¹' A C) :=
      isCompact_iff_compactSpace.1 ((hA C).1.preimage hp.continuous).isCompact
    have : ConnectedSpace (A C) := by
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe C
      refine isConnected_iff_connectedSpace.1 ?_
      show IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk y})
      rw [connectedComponents_preimage_singleton]
      exact isConnected_connectedComponent
    exact exists_hasEulerChar_of_two_sheeted_connected
      (hS.of_isLocalHomeomorph (hA C).2.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      (hp.restrictPreimage (A C)) fun x => (natCard_fibre_restrictPreimage (A C) x).trans (h2 x.1)
  choose χ h₁ h₂ using key
  have hd : Pairwise fun C D => Disjoint (A C) (A D) := fun C D h =>
    (disjoint_singleton.2 h).preimage _
  refine ⟨∑ C, χ C, ?_, ?_⟩
  · have h := HasEulerChar.biUnion_finset Finset.univ (fun C _ => (hA C).2)
      (fun C _ D _ h => hd h) fun C _ => h₁ C
    exact h.of_homeomorph ((Homeomorph.setCongr (by ext y; simp [A])).trans
      (Homeomorph.Set.univ S))
  · rw [Finset.mul_sum]
    have h := HasEulerChar.biUnion_finset Finset.univ (fun C _ => (hA C).2.preimage hp.continuous)
      (fun C _ D _ h => (hd h).preimage p) fun C _ => h₂ C
    exact h.of_homeomorph ((Homeomorph.setCongr (by ext y; simp [A])).trans
      (Homeomorph.Set.univ E))

/-- A local homeomorphism of compact surfaces with two-point fibres doubles the Euler
characteristic. -/
theorem HasEulerChar.of_isLocalHomeomorph_two [CompactSpace S] [CompactSpace E] [T2Space E]
    {χ : ℤ} (h : HasEulerChar S χ) (hS : IsTopologicalManifoldWithBoundary 2 S) {p : E → S}
    (hp : IsLocalHomeomorph p) (h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2) :
    HasEulerChar E (2 * χ) := by
  have := hS.t2Space
  have hcov : IsCoveringMap p := isCoveringMap_iff_isCoveringMapOn_univ.2 <|
    hp.continuous.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun x _ => Set.finite_coe_iff.1 (Nat.finite_of_card_ne_zero (by rw [h2]; norm_num)))
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hp)
  obtain ⟨χ', h₁, h₂⟩ := exists_hasEulerChar_of_two_sheeted hS hcov h2
  rwa [h.unique h₁]

end Surface

end Canon
