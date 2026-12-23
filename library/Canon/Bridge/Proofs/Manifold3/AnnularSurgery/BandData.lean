/-
The band of a boundary piece that a deck transformation keeps.
-/
import Canon.Bridge.Proofs.AnnulusLemma.SideLabels
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.LiftedLoops
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.PartBand
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.TorusBand

/-!
# The band of a fixed piece

Off a closed set, let a component of an open part of the boundary lie in a band or be a torus, and
let a non-trivial deck transformation keep a lift of it. Then the component has a band and an
element across it, in a compact part of it, such that the transformations that keep the lift are
products of powers of the two, and the given one is a power of the core.

Route: a lifted path to the translate of a point gives the loop; in a band a part with an
essential loop holds a band, in a torus the loop is a power of the core of a band.

## Main results

* `Canon.exists_bandData`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Pointwise
open AnnulusLemma (bandArc coreClass)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon

/-- Bands with the same core give the same deck transformation. -/
theorem IsUniversalCover.loopDeck_coreClass_eq {M W : Type} [TopologicalSpace M]
    [TopologicalSpace W] [LocallyPathConnectedSpace W] {p : W → M} (hp : IsUniversalCover p)
    {η η' : C(Circle × ℝ, M)} (h : ∀ z, η' (z, 0) = η (z, 0)) {u : W} (hu : η (1, 0) = p u)
    (hu' : η' (1, 0) = p u) :
    hp.loopDeck (ContinuousMap.id M) hu' (coreClass η') =
      hp.loopDeck (ContinuousMap.id M) hu (coreClass η) := by
  obtain ⟨δ, Γ, hΓ, hδ⟩ := hp.exists_lift_loop (ContinuousMap.id M) hu
    (circlePath.map (η.comp ((ContinuousMap.id Circle).prodMk (.const Circle 0))).continuous)
  exact (hp.loopDeck_of_lift (ContinuousMap.id M) hu'
    (circlePath.map (η'.comp ((ContinuousMap.id Circle).prodMk (.const Circle 0))).continuous) Γ
    fun t => (hΓ t).trans (h _).symm).trans hδ.symm

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {W : Type} [TopologicalSpace W]
  [LocallyPathConnectedSpace W] {p : W → M}

/-- **The band of a fixed piece**: the component of `O \ S` at `p x` lies in a band or is a torus,
and `g` keeps its lift at `x`. Then a band and an element across it lie in a compact part `K` of
the component joined to `x`, every transformation that keeps the lift is a product of their
powers, and `g` is a power of the core. -/
theorem exists_bandData (hp : IsUniversalCover p) {S O : Set M} (hS : IsClosed S)
    (hOB : O ⊆ manifoldBoundary 3 M)
    (hO : IsOpen (Subtype.val ⁻¹' O : Set (manifoldBoundary 3 M))) {x : W} (hx : p x ∈ O \ S)
    {g : deckTransformations p} (hg : g ≠ 1)
    (hgQ : g • connectedComponentIn (p ⁻¹' (O \ S)) x = connectedComponentIn (p ⁻¹' (O \ S)) x)
    (htf : ∀ δ : deckTransformations p, δ ≠ 1 → ¬ IsOfFinOrder δ)
    (hcomp : (∃ κ : C(Circle × ℝ, M), IsEmbedding κ ∧ range κ ⊆ manifoldBoundary 3 M ∧
        IsOpen (Subtype.val ⁻¹' range κ : Set (manifoldBoundary 3 M)) ∧
        connectedComponentIn (O \ S) (p x) ⊆ range κ) ∨
      ∃ T : Set M, Nonempty (Circle × Circle ≃ₜ T) ∧ T ⊆ manifoldBoundary 3 M ∧
        IsOpen (Subtype.val ⁻¹' T : Set (manifoldBoundary 3 M)) ∧
        connectedComponentIn (O \ S) (p x) = T) :
    ∃ (η : C(Circle × ℝ, M)) (u : W) (hu : η (1, 0) = p u)
      (b : FundamentalGroup M (η (1, 0))) (K : Set M) (m : ℤ),
      IsEmbedding η ∧ range η ⊆ K ∧
        IsOpen (Subtype.val ⁻¹' range η : Set (manifoldBoundary 3 M)) ∧
        IsCompact K ∧ K ⊆ O \ S ∧ JoinedIn (p ⁻¹' K) x u ∧
        ((∃ ξ : Path (η (1, -1)) (η (1, 1)), (∀ s, ξ s ∈ K \ η '' {q | q.2 = 0}) ∧
          b = FundamentalGroup.fromPath (((qmk (bandArc η (-1))).trans (qmk ξ)).trans
            (qmk (bandArc η 1)).symm)) ∨ b = 1) ∧
        Commute (hp.loopDeck (ContinuousMap.id M) hu (coreClass η))
          (hp.loopDeck (ContinuousMap.id M) hu b) ∧
        (∀ δ : deckTransformations p,
          δ • connectedComponentIn (p ⁻¹' (O \ S)) x = connectedComponentIn (p ⁻¹' (O \ S)) x →
          ∃ i j : ℤ, δ = hp.loopDeck (ContinuousMap.id M) hu (coreClass η) ^ i *
            hp.loopDeck (ContinuousMap.id M) hu b ^ j) ∧
        g = hp.loopDeck (ContinuousMap.id M) hu (coreClass η) ^ m := by
  classical
  have : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  set P : Set M := O \ S
  set Q : Set M := connectedComponentIn P (p x)
  set f : C(M, M) := ContinuousMap.id M
  have hPB : P ⊆ manifoldBoundary 3 M := sdiff_subset.trans hOB
  have hPo : IsOpen (Subtype.val ⁻¹' P : Set (manifoldBoundary 3 M)) := by
    rw [preimage_sdiff]
    exact hO.sdiff (hS.preimage continuous_subtype_val)
  have hinc : IsOpenEmbedding (inclusion hPB) :=
    ⟨IsEmbedding.inclusion hPB, by rwa [range_inclusion]⟩
  have : LocallyPathConnectedSpace ↥P :=
    (AnnulusLemma.hasPlaneCharts_of_isLocalHomeomorph (DehnLemma.hasPlaneCharts_manifoldBoundary
      isTopologicalManifoldWithBoundary_of_chartedSpace)
      hinc.isLocalHomeomorph).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace ↥(p ⁻¹' P) :=
    (hp.isCoveringMap.restrictPreimage P).isLocalHomeomorph.locallyPathConnectedSpace
  have hQo : IsOpen (Subtype.val ⁻¹' Q : Set (manifoldBoundary 3 M)) := by
    convert hinc.isOpenMap _ (isOpen_connectedComponent (x := (⟨p x, hx⟩ : P))) using 1
    ext ⟨z, hz⟩
    show z ∈ connectedComponentIn P (p x) ↔ _
    rw [connectedComponentIn_eq_image hx]
    exact ⟨fun ⟨w, hw, hwz⟩ => ⟨w, hw, Subtype.ext hwz⟩,
      fun ⟨w, hw, hwz⟩ => ⟨w, hw, congrArg Subtype.val hwz⟩⟩
  -- a transformation that keeps the piece is a loop of it
  have hloop : ∀ δ : deckTransformations p,
      δ • connectedComponentIn (p ⁻¹' P) x = connectedComponentIn (p ⁻¹' P) x →
      ∃ β : Path (p x) (p x), (∀ t, β t ∈ Q) ∧
        hp.loopDeck f (rfl : f (p x) = p x) (FundamentalGroup.fromPath (qmk β)) = δ⁻¹ := by
    intro δ hδ
    have hmem : δ • x ∈ connectedComponentIn (p ⁻¹' P) x :=
      hδ ▸ Set.smul_mem_smul_set (mem_connectedComponentIn (F := p ⁻¹' P) hx)
    rw [connectedComponentIn_eq_image (show x ∈ p ⁻¹' P from hx)] at hmem
    obtain ⟨y, hy, hye⟩ := hmem
    rw [← pathComponent_eq_connectedComponent] at hy
    obtain ⟨Γ'⟩ := hy
    let Γ : Path x (δ • x) := (Γ'.map continuous_subtype_val).cast rfl hye.symm
    let β : Path (p x) (p x) := (Γ.map hp.isCoveringMap.continuous).cast rfl (δ.2 x).symm
    exact ⟨β, fun t => (isPreconnected_range β.continuous).subset_connectedComponentIn
      ⟨0, β.source⟩ (range_subset_iff.2 fun s => (Γ' s).2) (mem_range_self t),
      hp.loopDeck_of_lift f rfl β Γ fun t => rfl⟩
  obtain ⟨α, hα, hαg⟩ := hloop g hgQ
  rcases hcomp with ⟨κ, hκ, hκB, hκo, hQκ⟩ | ⟨T, ⟨e⟩, hTB, hTo, hQT⟩
  · -- a part of a band
    obtain ⟨η, θ, n, τ, hη, hηQ, hηo, hθ, -, hθα, hτ, hclass⟩ :=
      AnnulusLemma.exists_band_of_loop κ hκ hκB hκo hQκ hQo isPreconnected_connectedComponentIn
        α hα fun h => hg (inv_eq_one.1 (hαg.symm.trans (by rw [h]; exact map_one _)))
    obtain ⟨u, Γ, hu', hΓ⟩ := hp.exists_lifted_path f θ (w := x) rfl
    have hu : η (1, 0) = p u := hu'.symm
    -- moving a loop along the path
    have hmove : ∀ β : Path (p x) (p x),
        hp.loopDeck f hu (FundamentalGroup.fromPath (qmk ((θ.symm.trans β).trans θ))) =
          hp.loopDeck f rfl (FundamentalGroup.fromPath (qmk β)) := fun β => by
      have h := hp.loopDeck_conj f (w := u) (w' := x) hu rfl θ.symm Γ.symm (fun t => hΓ _)
        (FundamentalGroup.fromPath (qmk β))
      rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_trans, Path.symm_symm] at h
      exact h
    set a := coreClass η
    -- the loops of the band of the piece are powers of the core
    have hpow : ∀ β : Path (p x) (p x), (∀ t, β t ∈ Q) → ∃ k : ℤ,
        FundamentalGroup.fromPath (qmk ((θ.symm.trans β).trans θ)) = a ^ k := by
      intro β hβ
      let ψ := FundamentalGroup.fundamentalGroupMulEquivOfPath τ.symm
      let L : Path (κ (1, 0)) (κ (1, 0)) := τ.symm.trans (((θ.symm.trans β).trans θ).trans τ)
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
        (AnnulusLemma.fromPath_mem_zpowers_of_range κ hκ (0 : ℝ) L fun t => by
          have ht : L t ∈ range L := mem_range_self t
          simp only [L, Path.trans_range, Path.symm_range] at ht
          rcases ht with ⟨v, hv⟩ | ((⟨v, hv⟩ | ⟨v, hv⟩) | ⟨v, hv⟩) | ⟨v, hv⟩
          exacts [hv ▸ hτ v, hv ▸ hQκ (hθ v), hv ▸ hQκ (hβ v), hv ▸ hQκ (hθ v), hv ▸ hτ v])
      have hψL : ψ (FundamentalGroup.fromPath (qmk L)) =
          FundamentalGroup.fromPath (qmk ((θ.symm.trans β).trans θ)) := by
        refine (AnnulusLemma.mulEquivOfPath_symm_apply τ _).trans ?_
        show ((qmk τ).trans (qmk L)).trans (qmk τ).symm = qmk ((θ.symm.trans β).trans θ)
        simp only [L, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
          Path.Homotopic.Quotient.trans_refl]
        rw [← Path.Homotopic.Quotient.trans_assoc (qmk τ) (qmk τ).symm,
          Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
      obtain ⟨ε, hψκ⟩ : ∃ ε : ℤ, ψ (coreClass κ) = a ^ ε := by
        rcases hclass with h | h
        exacts [⟨1, (AnnulusLemma.mulEquivOfPath_symm_apply τ _).trans (h.trans (zpow_one a).symm)⟩,
          ⟨-1, (AnnulusLemma.mulEquivOfPath_symm_apply τ _).trans
            (h.trans (zpow_neg_one a).symm)⟩]
      change coreClass κ ^ k = _ at hk
      refine ⟨ε * k, hψL.symm.trans ?_⟩
      rw [← hk, map_zpow, zpow_mul, ← hψκ]
    -- shrink the band
    have hO₂ : IsOpen (Subtype.val ⁻¹' (η '' {z | |z.2| < 2}) : Set (manifoldBoundary 3 M)) := by
      obtain ⟨U, hU, hUe⟩ := hη.isInducing.isOpen_iff.1
        (isOpen_lt (by fun_prop) continuous_const : IsOpen {z : Circle × ℝ | |z.2| < 2})
      convert hηo.inter (hU.preimage continuous_subtype_val) using 1
      ext z
      constructor
      · rintro ⟨w, hw, hwz⟩
        exact ⟨⟨w, hwz⟩, show z.1 ∈ U from hwz ▸ hUe.ge hw⟩
      · rintro ⟨⟨w, hwz⟩, hzU⟩
        exact ⟨w, hUe.le (show η w ∈ U from hwz.symm ▸ hzU), hwz⟩
    obtain ⟨η₁, hη₁, -, hη₁O, hη₁o, hη₁0, -⟩ := AnnulusLemma.exists_band_subset η hη
      ((hηQ.trans (connectedComponentIn_subset _ _)).trans hPB) hηo hO₂
      fun z => ⟨(z, 0), show |(0 : ℝ)| < 2 by simp, rfl⟩
    have hu₁ : η₁ (1, 0) = p u := (hη₁0 1).trans hu
    have ha₁ : hp.loopDeck f hu₁ (coreClass η₁) = hp.loopDeck f hu a :=
      hp.loopDeck_coreClass_eq hη₁0 hu hu₁
    refine ⟨η₁, u, hu₁, 1, η '' (univ ×ˢ Icc (-2 : ℝ) 2) ∪ range θ, -n, hη₁, ?_, hη₁o,
      ((isCompact_univ.prod isCompact_Icc).image η.continuous).union
        (isCompact_range θ.continuous), ?_, ⟨Γ, fun t => Or.inr ⟨t, (hΓ t).symm⟩⟩, Or.inr rfl,
      ?_, fun δ hδ => ?_, ?_⟩
    · refine (hη₁O.trans (image_mono fun z hz => ?_)).trans subset_union_left
      exact ⟨trivial, (abs_lt.1 hz).1.le, (abs_lt.1 hz).2.le⟩
    · exact union_subset
        ((image_subset_range _ _).trans (hηQ.trans (connectedComponentIn_subset _ _)))
        ((range_subset_iff.2 hθ).trans (connectedComponentIn_subset _ _))
    · rw [map_one]
      exact Commute.one_right _
    · obtain ⟨β, hβ, hβδ⟩ := hloop δ hδ
      obtain ⟨k, hk⟩ := hpow β hβ
      refine ⟨-k, 0, ?_⟩
      rw [zpow_zero, mul_one, ha₁, zpow_neg, ← map_zpow, ← hk, hmove, hβδ, inv_inv]
    · rw [ha₁, zpow_neg, ← map_zpow, ← hθα, ← Path.Homotopic.Quotient.mk_symm,
        ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans, hmove, hαg,
        inv_inv]
  · -- a torus
    have hαT : ∀ t, α t ∈ T := fun t => hQT ▸ hα t
    obtain ⟨η, h₀, hmem, ξ, b, n, hη, hηT, hηo, -, hξ, -, hn, -, hb, hA⟩ :=
      exists_torusBand_of_loop e hTB hTo α hαT fun h => htf g hg
        (isOfFinOrder_inv_iff.1 (hαg ▸ (hp.loopDeck f rfl).isOfFinOrder h))
    set a := coreClass η
    obtain ⟨haA, hbA, hcomm, hgen⟩ := hA
    have hu : η (1, 0) = p x := h₀
    have hcast : ∀ β : Path (p x) (p x),
        hp.loopDeck f hu (FundamentalGroup.fromPath (qmk (β.cast h₀ h₀))) =
          hp.loopDeck f rfl (FundamentalGroup.fromPath (qmk β)) := fun β => by
      obtain ⟨δ, Γ, hΓ, hδ⟩ := hp.exists_lift_loop f rfl β
      exact (hp.loopDeck_of_lift f hu (β.cast h₀ h₀) Γ fun t => hΓ t).trans hδ.symm
    refine ⟨η, x, hu, b, T, -n, hη, hηT, hηo, ?_, hQT ▸ connectedComponentIn_subset _ _,
      ⟨Path.refl x, fun t => show p x ∈ T from α.source ▸ hαT 0⟩,
      Or.inl ⟨ξ, fun t => ⟨(hξ t).1, fun h => (hξ t).2 ?_⟩, hb⟩,
      ?_, fun δ hδ => ?_, ?_⟩
    · have he : T = range fun z => (e z : M) := by
        ext z
        exact ⟨fun hz => ⟨e.symm ⟨z, hz⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩,
          fun ⟨w, hw⟩ => hw ▸ (e w).2⟩
      exact he ▸ isCompact_range (continuous_subtype_val.comp e.continuous)
    · obtain ⟨z, hz, hze⟩ := h
      exact ⟨z, show |z.2| < 1 by rw [show z.2 = 0 from hz]; simp, hze⟩
    · exact (show Commute a b from hcomm _ haA _ hbA).map (hp.loopDeck f hu)
    · obtain ⟨β, hβ, hβδ⟩ := hloop δ hδ
      have hβT : ∀ t, β t ∈ T := fun t => hQT ▸ hβ t
      let β' : Path (⟨η (1, 0), hmem⟩ : T) ⟨η (1, 0), hmem⟩ :=
        { toFun := fun t => ⟨β t, hβT t⟩
          continuous_toFun := β.continuous.subtype_mk _
          source' := Subtype.ext (β.source.trans h₀.symm)
          target' := Subtype.ext (β.target.trans h₀.symm) }
      obtain ⟨i, j, hij⟩ := hgen _ ⟨FundamentalGroup.fromPath (qmk β'), rfl⟩
      refine ⟨-i, -j, ?_⟩
      have hc : Commute (hp.loopDeck f hu a) (hp.loopDeck f hu b) :=
        (show Commute a b from hcomm _ haA _ hbA).map _
      rw [← inv_inv δ, ← hβδ, ← hcast, show FundamentalGroup.fromPath (qmk (β.cast h₀ h₀)) =
        a ^ i * b ^ j from hij, map_mul, map_zpow, map_zpow, mul_inv_rev, zpow_neg, zpow_neg]
      exact ((hc.zpow_zpow i j).inv_inv).symm.eq
    · rw [zpow_neg, ← map_zpow, ← hn, hcast, hαg, inv_inv]

end Canon
