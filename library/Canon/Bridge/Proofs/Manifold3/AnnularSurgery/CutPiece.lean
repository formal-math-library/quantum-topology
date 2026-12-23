/-
A component of a cut side as a bounded piece.
-/
import Canon.Bridge.Proofs.Hyperbolic.Endgame.TruncationHaken
import Canon.Bridge.Proofs.TorusTheorem.Homology.Setting
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSideTopology
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutSide
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideComponent
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SurfaceStep
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Transport
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.OpenIrreducible

/-!
# A component of the cut side

In a compact side of an oriented boundaryless 3-manifold whose spheres bound balls, each component
of the part of cut function at least one half of a π₁-injective bounded surface is a bounded piece,
smoothly included, open in that part, with boundary at the level one half and π₁-injective in the
side.

Route: the cut side is a compact side of the ambient manifold; take the side of the component and
read it as a manifold with boundary.

## Main results

* `Canon.CutFrame.exists_cutPiece`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.CutFrame

open Chartwise

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {k : N → ℝ}
  [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ k x}] [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ k x}]
  [ConnectedSpace {x // 0 ≤ k x}] {S : Set {x // 0 ≤ k x}} (D : CutFrame S)

/-- **A component of the cut side is a bounded piece, π₁-injective in the side.** -/
theorem exists_cutPiece (o : ManifoldOrientation (𝓡 3) N) (hk : IsCompactSide k)
    (hb : SpheresBoundBalls {x | 0 < k x})
    (hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ k x} → N))
    (hbd : manifoldBoundary 3 {x // 0 ≤ k x} = {x : {x // 0 ≤ k x} | k x = 0})
    (hinv : ∀ r : N → {x // 0 ≤ k x}, (∀ x : {x // 0 ≤ k x}, r x = x) →
      ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ k x})
    (hS : IsSmoothTwoSidedSurface S) (hc : IsConnected S) (hinj : IsPi1Injective S)
    (hSb : (S ∩ manifoldBoundary 3 {x // 0 ≤ k x}).Nonempty) {x : {x // 0 ≤ k x}}
    (hx : 1 / 2 ≤ D.cutFunction x) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
      (_ : ChartedSpace (EuclideanHalfSpace 3) Y) (_ : IsManifold (𝓡∂ 3) ∞ Y)
      (ι : C(Y, {x // 0 ≤ k x})) (ρ : {x // 0 ≤ k x} → Y),
      TorusTheorem.IsBoundedPiece Y ∧ ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ ι ∧ LeftInverse ρ ι ∧
      ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ ρ (range ι) ∧
      range ι = connectedComponentIn {z | 1 / 2 ≤ D.cutFunction z} x ∧
      IsOpen (Subtype.val ⁻¹' range ι : Set {z // 1 / 2 ≤ D.cutFunction z}) ∧
      (∀ y, y ∈ manifoldBoundary 3 Y ↔ D.cutFunction (ι y) = 1 / 2) ∧
      ∀ y, Injective (FundamentalGroup.map ι y) := by
  classical
  let Q : Set {x // 0 ≤ k x} := {z | 1 / 2 ≤ D.cutFunction z}
  have : CompactSpace {x // 0 ≤ k x} := isCompact_iff_compactSpace.1 hk.isCompact
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hSb' : ∀ z ∈ S, (connectedComponentIn S z ∩ manifoldBoundary 3 {x // 0 ≤ k x}).Nonempty := fun z hz => by
    rwa [hc.isPreconnected.connectedComponentIn hz]
  obtain ⟨h', hside, hb', hsub, hset⟩ := hk.exists_cutSide hb hval hbd hinv hS hSb' D
  have := hside.locallyPathConnectedSpace
  have hx' : 0 ≤ h' x.1 := hset.ge ⟨x, hx, rfl⟩
  obtain ⟨g, hg, ⟨U, hU, hCU, hgU⟩, hgside, hgpos, hgzero⟩ := hside.exists_component_eqOn hx'
  obtain ⟨cs, hY, hYval, hYbd, hYinv⟩ := hg.exists_sideManifold
  have hgh : ∀ y : {y // 0 ≤ g y}, 0 ≤ h' y.1 := fun y =>
    connectedComponentIn_subset {z | 0 ≤ h' z} x.1 (hgside.le y.2)
  let ι : C({y // 0 ≤ g y}, {x // 0 ≤ k x}) := ⟨fun y => ⟨y.1, le_of_lt (show 0 < k y.1 from hsub (hgh y))⟩,
    continuous_subtype_val.subtype_mk _⟩
  have hQ : ∀ z : {x // 0 ≤ k x}, z ∈ Q ↔ 0 ≤ h' z.1 := fun z =>
    ⟨fun hz => hset.ge ⟨z, hz, rfl⟩, fun hz => by
      obtain ⟨w, hw, hwz⟩ := hset.le hz
      exact Subtype.ext hwz ▸ hw⟩
  have himg : Subtype.val '' connectedComponentIn Q x =
      connectedComponentIn {z | 0 ≤ h' z} x.1 := by
    refine Subset.antisymm ((isPreconnected_connectedComponentIn.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
        ⟨x, mem_connectedComponentIn hx, rfl⟩ ?_) fun z hz => ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact (hQ w).1 (connectedComponentIn_subset _ _ hw)
    · have hzk : 0 ≤ k z :=
        le_of_lt (show 0 < k z from hsub (connectedComponentIn_subset _ _ hz))
      refine ⟨⟨z, hzk⟩, ?_, rfl⟩
      have hp : IsPreconnected
          (Subtype.val ⁻¹' connectedComponentIn {z | 0 ≤ h' z} x.1 : Set {x // 0 ≤ k x}) := by
        refine (IsInducing.subtypeVal (Y := N) (t := {y | 0 ≤ k y})).isPreconnected_image.1 ?_
        have he : Subtype.val '' (Subtype.val ⁻¹' connectedComponentIn {z | 0 ≤ h' z} x.1 :
            Set {y // 0 ≤ k y}) = connectedComponentIn {z | 0 ≤ h' z} x.1 :=
          image_preimage_eq_of_subset fun w hw =>
            ⟨⟨w, le_of_lt (show 0 < k w from hsub (connectedComponentIn_subset _ _ hw))⟩, rfl⟩
        exact he.symm ▸ isPreconnected_connectedComponentIn
      exact hp.subset_connectedComponentIn (mem_connectedComponentIn (show 0 ≤ h' x.1 from hx'))
        (fun w hw => (hQ w).2
          (connectedComponentIn_subset {z | 0 ≤ h' z} x.1 (show w.1 ∈ _ from hw))) hz
  have hmem : ∀ z : {x // 0 ≤ k x}, z ∈ connectedComponentIn Q x ↔ 0 ≤ g z.1 := fun z => by
    constructor
    · exact fun hz => hgside.ge (himg.le ⟨z, hz, rfl⟩)
    · intro hz
      obtain ⟨w, hw, hwz⟩ := himg.ge (hgside.le hz)
      exact Subtype.ext hwz ▸ hw
  have hrange : range ι = connectedComponentIn Q x := Set.ext fun z =>
    ⟨by rintro ⟨y, rfl⟩; exact (hmem _).2 y.2,
      fun hz => ⟨⟨z.1, (hmem z).1 hz⟩, Subtype.ext rfl⟩⟩
  let y₀ : {y // 0 ≤ g y} := ⟨x.1, (hmem x).1 (mem_connectedComponentIn hx)⟩
  -- the retraction on the side and the smoothness of the inclusion
  let rM : N → {x // 0 ≤ k x} := fun z => if hz : 0 ≤ k z then ⟨z, hz⟩ else x
  have hrM : ∀ z : {x // 0 ≤ k x}, rM z = z := fun z => dif_pos z.2
  let rY : N → {y // 0 ≤ g y} := fun z => if hz : 0 ≤ g z then ⟨z, hz⟩ else y₀
  have hrY : ∀ y : {y // 0 ≤ g y}, rY y = y := fun y => dif_pos y.2
  have hιs : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ ι := by
    have := (hinv rM hrM).comp_contMDiff hYval fun y => (ι y).2
    refine this.congr fun y => ?_
    exact (hrM (ι y)).symm
  have hρ : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ (fun z : {x // 0 ≤ k x} => rY z.1) (range ι) :=
    (hYinv rY hrY).comp hval.contMDiffOn (by rintro _ ⟨y, rfl⟩; exact y.2)
  -- the level one half
  let F : N → ℝ := fun z => D.cutFunction (rM z)
  have hF : ContinuousOn F {z | 0 < k z} := (D.contMDiff_cutFunction hS.1).continuous.comp_continuousOn
    ((hinv rM hrM).continuousOn.mono fun z (hz : 0 < k z) => hz.le)
  have hlevel : ∀ z : {x // 0 ≤ k x}, 0 ≤ h' z.1 → (h' z.1 = 0 ↔ D.cutFunction z = 1 / 2) := fun z hz => by
    have hzk : 0 < k z.1 := hsub hz
    have hzQ : 1 / 2 ≤ D.cutFunction z := (hQ z).2 hz
    constructor
    · intro h0
      refine le_antisymm (not_lt.1 fun hlt => ?_) hzQ
      have : z.1 ∈ interior {w | 0 ≤ h' w} := mem_interior.2
        ⟨{w | 0 < k w} ∩ F ⁻¹' Ioi (1 / 2), fun w hw =>
          hset.ge ⟨rM w, le_of_lt (show 1 / 2 < D.cutFunction (rM w) from hw.2),
            show (rM w).1 = w by rw [show rM w = ⟨w, le_of_lt hw.1⟩ from dif_pos (le_of_lt hw.1)]⟩,
          hF.isOpen_inter_preimage hk.isOpen_pos isOpen_Ioi, hzk,
          by simpa [F, hrM] using hlt⟩
      rw [hside.interior_eq] at this
      exact (ne_of_gt (show 0 < h' z.1 from this)) h0
    · intro h0
      refine le_antisymm (not_lt.1 fun hlt => ?_) hz
      obtain ⟨v, hv⟩ := D.exists_mfderiv_cutFunction_ne_zero hS.1 h0
      have hloc : IsLocalMin F z.1 := by
        filter_upwards [hk.isOpen_pos.mem_nhds hzk,
          hside.isOpen_pos.mem_nhds (show 0 < h' z.1 from hlt)] with w hwk hw
        show D.cutFunction (rM z) ≤ D.cutFunction (rM w)
        rw [hrM, h0, show rM w = ⟨w, le_of_lt hwk⟩ from dif_pos (le_of_lt hwk)]
        exact (hQ _).2 (le_of_lt hw)
      have hFd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) F z.1 :=
        (((D.contMDiff_cutFunction hS.1).comp_contMDiffOn ((hinv rM hrM).mono
          fun w (hw : 0 < k w) => hw.le)).contMDiffAt (hk.isOpen_pos.mem_nhds hzk)).mdifferentiableAt
            (by simp)
      have hcomp : D.cutFunction = F ∘ (Subtype.val : {x // 0 ≤ k x} → N) := funext fun w => by simp [F, hrM]
      refine hv ?_
      rw [hcomp, mfderiv_comp z hFd (hval.mdifferentiableAt (by simp)),
        hloc.mfderiv_eq_zero]
      rfl
  have hlev : ∀ y : {y // 0 ≤ g y}, g y.1 = 0 ↔ D.cutFunction (ι y) = 1 / 2 := fun y =>
    ⟨fun h0 => (hlevel (ι y) (hgh y)).1 (hgzero.le h0).2,
      fun h0 => hgzero.ge ⟨hgside.le y.2, (hlevel (ι y) (hgh y)).2 h0⟩⟩
  -- the piece
  have hpiece : TorusTheorem.IsBoundedPiece {y // 0 ≤ g y} := by
    refine ⟨isCompact_iff_compactSpace.1 hg.isCompact, ?_,
      hg.isOrientableManifold (isOrientableManifold_of_manifoldOrientation o), ?_, ?_⟩
    · refine (isConnected_iff_connectedSpace (s := {z | 0 ≤ g z})).1 ?_
      rw [hgside]
      exact (isConnected_connectedComponentIn_iff (F := {z | 0 ≤ h' z})).2 hx'
    · have : SecondCountableTopology {y // 0 ≤ g y} := IsEmbedding.subtypeVal.secondCountableTopology
      refine isIrreducible_of_manifoldInterior isTopologicalManifoldWithBoundary_of_chartedSpace ?_
      have hint : manifoldInterior 3 {y // 0 ≤ g y} = {y : {y // 0 ≤ g y} | 0 < g y.1} := by
        rw [← compl_compl (manifoldInterior 3 {y // 0 ≤ g y}), show (manifoldInterior 3 {y // 0 ≤ g y})ᶜ = _ from hYbd]
        exact Set.ext fun y => ⟨fun h0 => lt_of_le_of_ne y.2 (Ne.symm h0),
          fun h0 => ne_of_gt (show 0 < g y.1 from h0)⟩
      let e : {z | 0 < g z} ≃ₜ {y : {y // 0 ≤ g y} | 0 < g y.1} :=
        { toFun := fun z => ⟨⟨z.1, le_of_lt (show 0 < g z.1 from z.2)⟩, z.2⟩
          invFun := fun y => ⟨y.1.1, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      rw [hint]
      refine IsIrreducible.of_homeomorph (SpheresBoundBalls.isIrreducible o hg.isOpen_pos ?_) e
      rw [hgpos]
      exact hb'.component ⟨x.1, rfl⟩
    · by_contra hne
      rw [not_nonempty_iff_eq_empty, hYbd] at hne
      have hgt : ∀ y : {y // 0 ≤ g y}, 1 / 2 < D.cutFunction (ι y) := fun y =>
        lt_of_le_of_ne ((hQ _).2 (hgh y)) fun h0 =>
          (eq_empty_iff_forall_notMem.1 hne) y ((hlev y).2 h0.symm)
      have hopen : IsOpen (range ι) := by
        rw [show range ι = {z : {x // 0 ≤ k x} | 1 / 2 < D.cutFunction z} ∩ Subtype.val ⁻¹' U from
          Set.ext fun z => ⟨by rintro ⟨y, rfl⟩; exact ⟨hgt y, hCU (hgside.le y.2)⟩,
            fun ⟨hz, hzU⟩ => ⟨⟨z.1, (hgU hzU).symm ▸ (hQ z).1 (show 1 / 2 ≤ D.cutFunction z from le_of_lt hz)⟩, Subtype.ext rfl⟩⟩]
        exact (isOpen_lt continuous_const (D.contMDiff_cutFunction hS.1).continuous).inter
          (hU.preimage continuous_subtype_val)
      have hclosed : IsClosed (range ι) := by
        have : CompactSpace {y // 0 ≤ g y} := isCompact_iff_compactSpace.1 hg.isCompact
        exact (isCompact_range ι.continuous).isClosed
      obtain ⟨s, hs, -⟩ := hSb
      obtain ⟨y, hy⟩ := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨_, mem_range_self y₀⟩).ge (mem_univ s)
      have := hgt y
      rw [hy, D.cutFunction_eq_zero hs] at this
      norm_num at this
  refine ⟨{y // 0 ≤ g y}, inferInstance, inferInstance, cs, hY, ι, fun z => rY z.1, hpiece, hιs, hrY, hρ,
    hrange, ?_, fun y => ?_, fun y => ?_⟩
  · rw [show (Subtype.val ⁻¹' range ι : Set {z // 1 / 2 ≤ D.cutFunction z}) =
        (fun z : {z // 1 / 2 ≤ D.cutFunction z} => z.1.1) ⁻¹' U from Set.ext fun z =>
      ⟨fun ⟨y, hy⟩ => show z.1.1 ∈ U by rw [← hy]; exact hCU (hgside.le y.2),
        fun hz => ⟨⟨z.1.1, (hgU hz).symm ▸ (hQ z.1).1 z.2⟩, Subtype.ext rfl⟩⟩]
    exact hU.preimage (by fun_prop)
  · rw [hYbd]
    exact hlev y
  · -- into the component, and from there
    let j : {y // 0 ≤ g y} ≃ₜ connectedComponentIn Q x :=
      { toFun := fun y => ⟨ι y, hrange.le (mem_range_self y)⟩
        invFun := fun z => ⟨z.1.1, (hmem z.1).1 z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := ι.continuous.subtype_mk _
        continuous_invFun := by fun_prop }
    refine (injective_iff_map_eq_one _).2 fun p hp => ?_
    induction p using Quotient.inductionOn with
    | _ γ =>
      have hd := D.homotopic_refl_of_component hS hinj (fun z hz => .inl (hSb' z hz)) (j y)
        (γ.map j.continuous) (Quotient.exact hp)
      refine Quotient.sound ?_
      have := hd.map (⟨j.symm, j.symm.continuous⟩ : C(_, {y // 0 ≤ g y}))
      exact this

end Canon.CutFrame
