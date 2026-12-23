/-
One more strand filled between two halves.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.BasePoint
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.HalfCircles
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.StepFill
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.HalfInfinite
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.StageInduction
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.TwoPieces
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.SideChain

/-!
# The step for two halves

Let the halves be injective with the strands `L` filled and the surface tubed along the strand
`i` not, with a handle or room left after `i`.  Then the halves are injective with `i` filled as
well and the circle of `i` is aspherical over `L`: in the stages the halves are two ends of the
tubed surface, and the handle addition for a tube between two surfaces applies.

## Main results

* `CyclicSurgery.Split.DoubledHalves.step_at_base`: at the point of the circle of a half.
* `CyclicSurgery.Split.DoubledHalves.injectiveAt_insert`: the step.
-/

open Set Function Metric Topology Real MulAction FundamentalGroup Canon
open Manifold3.CyclicSurgery.Tower
open scoped Manifold ContDiff NNReal
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery.Split.DoubledHalves

open TubedPosition.SolidParam

variable {M : Type} [TopologicalSpace M] [CompactSpace M] {S : Split M} (H : S.DoubledHalves)
  (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
  (h₁ : IsPathConnected S.pieceOne)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
  {L : Finset ℕ} (hL : L ⊆ Finset.range S.num) {i : ℕ} (hi : i < S.num) (hiL : i ∉ L)
  (hroom : H.genus ≠ 0 ∨ H.HasRoom (insert i L)) (hinj : H.InjectiveAt L)
  (hn : ¬ S.IsFilledInjective (S.tubedAt_subset_pieceOne i) L)

include hor hbd h₁ hflat hL hi hiL hroom hinj hn in
/-- **The step at the point of a circle.** -/
theorem step_at_base {c : Bool} {a b : ℕ}
    (h : S.AnnulusHalves (2 * i + 1) (H.half c) (H.half !c) a b) :
    (S.circleKernel (Set.inclusion (H.half_subset c) h.base)
        (filledCircles (insert i L))).comap
      (FundamentalGroup.map ⟨Set.inclusion (H.half_subset c), continuous_inclusion _⟩ h.base) ≤
        S.circleKernel h.base (filledCircles (insert i L)) ∧
    IsAsphericalRelator (QuotientGroup.mk'
      (S.circleKernel (Set.inclusion (H.half_subset c) h.base) (filledCircles L))
      (FundamentalGroup.map ⟨Set.inclusion (H.half_subset c), continuous_inclusion _⟩ h.base
        h.boundary)) := by
  classical
  have := hor.1.t2Space
  have := isPathConnected_iff_pathConnectedSpace.1 h₁
  have := isPathConnected_iff_pathConnectedSpace.1 (H.isPathConnected_tubedAt i)
  have := isPathConnected_iff_pathConnectedSpace.1 (H.isPathConnected c)
  have := isPathConnected_iff_pathConnectedSpace.1 (H.isPathConnected !c)
  obtain ⟨W, _, j, P, E, hW2, hWc, hWs, hW, hWor, hjc, hnum, hone, htwo, -, hpos, hflatW⟩ :=
    S.exists_standard_position hor hbd hflat
  have hj := hjc.isEmbedding
  have hsurf : P.surface = j '' S.surface := by
    rw [TubedPosition.surface, hone, htwo, ← image_inter hj.injective]; rfl
  have hpn := P.num_pos
  obtain ⟨C, hC, hCc, hrest, hCY, hCdis, hCun, hCk⟩ := H.exists_halfParts E hnum hj hsurf hpos
  have hiP : i ∈ Finset.range P.num := Finset.mem_range.2 (hnum ▸ hi)
  have hLP : L ⊆ Finset.range P.num := hnum ▸ hL
  obtain ⟨K, hKdef⟩ : ∃ K, K = Finset.range P.num \ insert i L := ⟨_, rfl⟩
  have hJ : insert i L ⊆ Finset.range P.num := Finset.insert_subset hiP hLP
  have hK : K ⊆ Finset.range P.num := hKdef ▸ Finset.sdiff_subset
  have hJK : Disjoint (insert i L) K := hKdef ▸ Finset.disjoint_sdiff
  have hLK : Disjoint L K := hJK.mono_left (Finset.subset_insert i L)
  have hall : strandArcs P.num (insert i L) ∪ strandArcs P.num K = negAngles P.num := by
    rw [← strandArcs_union, hKdef, Finset.union_sdiff_of_subset hJ, strandArcs_range hpn]
  have hdiK : Disjoint (strandArcs P.num K) (arc P.num (2 * i + 1)) := by
    rw [← strandArcs_singleton]
    exact disjoint_strandArcs hpn hK (Finset.singleton_subset_iff.2 hiP)
      (Finset.disjoint_singleton_right.2 fun hiK =>
        Finset.disjoint_left.1 hJK (Finset.mem_insert_self i L) hiK)
  let kL : C(S.pieceOne, E.stage (strandArcs P.num L)) :=
    ⟨fun y => ⟨j y, E.pieceOne_subset_stage (hone ▸ mem_image_of_mem _ y.2)⟩,
      (hj.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let kJ : C(S.pieceOne, E.stage (strandArcs P.num (insert i L))) :=
    ⟨fun y => ⟨j y, E.pieceOne_subset_stage (hone ▸ mem_image_of_mem _ y.2)⟩,
      (hj.continuous.comp continuous_subtype_val).subtype_mk _⟩
  -- the side of the tubed surface
  have hYt := S.image_tubedAt_eq E hnum hpos hsurf hLP hiP hiL hKdef
  have hbase : ∀ q, S.collar q = ((h.incl h.base : S.tubedAt (2 * i + 1)) : M) →
      q.1.2 ∈ arc P.num (2 * i + 1) ∨ 2 ≤ q.2 := fun q hq => .inl <| by
    rw [show q = ((1, Circle.exp (π * a / S.num)), 0) from S.isOpenEmbedding_collar.injective hq,
      ← hnum]
    refine ⟨a, ?_, rfl⟩
    rcases h.ends with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rw [ha] <;> constructor <;> push_cast <;> linarith
  obtain ⟨N, _, _, _, _, _, νT, T, ΦT, Q, Ls, sT, ιT, hbT, hpart⟩ :=
    exists_part_side E hW hWor hflatW hnum hj hone hpos hLP hK hLK subset_rfl
      (E.frontier_stage ((isArcs_strandArcs hpn L).union (isArcs_strandArcs hpn K))
        hflatW ▸ isClosed_frontier) (by simp) (S.tubedAt_subset_pieceOne i) hYt
      (isCompact_arc P.num (2 * i + 1)).isClosed hdiK
      (fun q hq hqZ r => H.collar_mem_tubedAt hq (hnum ▸ hqZ) r) (h.incl h.base) hbase kL
      fun _ => rfl
  obtain ⟨hTc, hQ, hsT, hsurT, hkerT, -, hbijT, hkeyT, -⟩ := hpart
  -- the two ends
  let seg : Path (h.symm.incl h.symm.base) (h.incl h.base) :=
    S.tubeSegment h.symm.height h.height
  obtain ⟨N₁, _, _, _, _, _, ν₁, E₁, Φ₁, L₁, s₁, hs₁, ι₁, hb₁, hend₁⟩ :=
    H.exists_halfEnd E hW hWor hflatW hnum hj hone hpos (K := K) hLP hiP hiL
      hKdef h (hC c) (hCc c) (hrest c) (hCY c) (hCk c) ΦT hQ sT hsT
      (Path.refl (sT (h.incl h.base))) kJ fun _ => rfl
  obtain ⟨-, -, hsur₁, hker₁le, -, hhom₁, hloop₁, hfill₁, hbij₁, hkey₁, hper₁, hcov₁, hι₁, -,
    hmem₁, hdom₁, hsm₁, hreg₁, hzero₁, hside₁⟩ := hend₁
  obtain ⟨N₂, _, _, _, _, _, ν₂, E₂, Φ₂, L₂, s₂, hs₂, ι₂, hb₂, hend₂⟩ :=
    H.exists_halfEnd E hW hWor hflatW hnum hj hone hpos (K := K) hLP hiP hiL hKdef h.symm
      (hC !c) (hCc !c) (hrest !c) (hCY !c) (hCk !c) ΦT hQ sT hsT
      (seg.map sT.continuous).symm kJ fun _ => rfl
  obtain ⟨hs₂v, hP₂, hsur₂, hker₂le, -, hhom₂, hloop₂, -, -, -, hper₂, hcov₂, -⟩ := hend₂
  have := E₁.connected
  have := E₂.connected
  let incT : C(S.tubedAt (2 * i + 1), S.pieceOne) :=
    ⟨Set.inclusion (S.tubedAt_subset_pieceOne i), continuous_inclusion _⟩
  let inc₁ : C(H.half c, S.pieceOne) :=
    ⟨Set.inclusion (H.half_subset c), continuous_inclusion _⟩
  let inc₂ : C(H.half !c, S.pieceOne) :=
    ⟨Set.inclusion (H.half_subset !c), continuous_inclusion _⟩
  let segP : Path (inc₂ h.symm.base) (inc₁ h.base) := seg.map incT.continuous
  obtain ⟨hsurL, hkerL⟩ := S.ker_map_stage_strands E hnum hj hone hpos L kL (fun _ => rfl)
    (inc₁ h.base)
  obtain ⟨hsurJ, hkerJ⟩ := S.ker_map_stage_strands E hnum hj hone hpos (insert i L) kJ
    (fun _ => rfl) (inc₁ h.base)
  let lam : FundamentalGroup Ls.side (Ls.inclusion (sT (h.incl h.base))) ≃*
      FundamentalGroup (E.stage (strandArcs P.num L)) (kL (inc₁ h.base)) :=
    MulEquiv.ofBijective (mapOfEq ιT hbT) hbijT
  have hlam : ∀ x, lam (FundamentalGroup.map Ls.inclusion _ (FundamentalGroup.map sT _ x)) =
      FundamentalGroup.map kL _ (FundamentalGroup.map incT _ x) := hkeyT
  let β₁ := E₁.sideHom Ls
  let β₂ := E₂.sideHom Ls
  have hhom₁' : ∀ g, E₁.hom (mapOfEq s₁ hs₁ g) =
      FundamentalGroup.map sT _ (FundamentalGroup.map h.incl h.base g) := fun g => by
    rw [hhom₁, Path.refl_symm, fundamentalGroupMulEquivOfPath_refl]
  have hhom₂' : ∀ g, E₂.hom (mapOfEq s₂ hs₂ g) =
      FundamentalGroup.map sT _ (h.carried g) := fun g => by
    rw [hhom₂, Path.symm_symm]
    exact (map_fundamentalGroupMulEquivOfPath sT seg _).symm
  have hcar : ∀ g, FundamentalGroup.map incT (h.incl h.base) (h.carried g) =
      fundamentalGroupMulEquivOfPath segP (FundamentalGroup.map inc₂ h.symm.base g) := fun g => by
    exact (map_fundamentalGroupMulEquivOfPath incT seg _).trans
      (congrArg _ (map_comp_apply incT h.symm.incl h.symm.base g).symm)
  have key₁ : ∀ g, lam (β₁ (mapOfEq s₁ hs₁ g)) =
      FundamentalGroup.map kL _ (FundamentalGroup.map inc₁ h.base g) := fun g => by
    show lam (FundamentalGroup.map Ls.inclusion _ (E₁.hom _)) = _
    rw [hhom₁', hlam, ← map_comp_apply incT]
    rfl
  have key₂ : ∀ g, lam (β₂ (mapOfEq s₂ hs₂ g)) = FundamentalGroup.map kL _
      (fundamentalGroupMulEquivOfPath segP (FundamentalGroup.map inc₂ h.symm.base g)) := fun g => by
    show lam (FundamentalGroup.map Ls.inclusion _ (E₂.hom _)) = _
    rw [hhom₂', hlam, hcar]
    rfl
  have hdead₁ : ∀ g, β₁ (mapOfEq s₁ hs₁ g) = 1 → g ∈ S.circleKernel h.base (filledCircles L) :=
    fun g hg => hinj c h.base (hkerL.le (((key₁ g).symm.trans (congrArg lam hg)).trans
      (map_one lam)))
  have hdead₂ : ∀ g, β₂ (mapOfEq s₂ hs₂ g) = 1 →
      g ∈ S.circleKernel h.symm.base (filledCircles L) := fun g hg => by
    refine hinj (!c) h.symm.base ?_
    have h1 := hkerL.le (((key₂ g).symm.trans (congrArg lam hg)).trans (map_one lam))
    rw [← S.map_circleKernel_of_path segP] at h1
    obtain ⟨x, hx, e⟩ := h1
    rwa [(fundamentalGroupMulEquivOfPath segP).injective e] at hx
  have hβ₁ : Injective β₁ := (injective_iff_map_eq_one _).2 fun x hx => by
    obtain ⟨g, rfl⟩ := hsur₁ x
    exact hker₁le (hdead₁ g hx)
  have hβ₂ : Injective β₂ := (injective_iff_map_eq_one _).2 fun x hx => by
    obtain ⟨g, rfl⟩ := hsur₂ x
    exact hker₂le (hdead₂ g hx)
  -- generation, the joint and the punctures
  have hgen : E₁.hom.range ⊔ E₂.hom.range = ⊤ := by
    refine top_unique ((Subgroup.map_top_of_surjective _ hsurT).ge.trans ?_)
    rw [← h.range_sup_eq_top, Subgroup.map_sup]
    refine sup_le_sup ?_ ?_
    · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨_, hhom₁' g⟩
    · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨_, hhom₂' g⟩
  have hjoin : E₂.hom E₂.loop = E₁.hom E₁.loop ∨ E₂.hom E₂.loop = (E₁.hom E₁.loop)⁻¹ := .inl <| by
    rw [hloop₁, hloop₂, hhom₁', hhom₂', h.map_circleClass_eq]
  have hcover : ∀ q ∈ Q, (∃ x : ({E₁.foot}ᶜ : Set E₁.surface.carrier),
      (x : E₁.surface.carrier) ∈ E₁.punctures ∧ E₁.map x = q) ∨
      ∃ x : ({E₂.foot}ᶜ : Set E₂.surface.carrier),
        (x : E₂.surface.carrier) ∈ E₂.punctures ∧ E₂.map x = q := fun q hq => by
    obtain ⟨⟨z, η⟩, ⟨rfl : z = 0, hη⟩, e⟩ := (hQ q).1 hq
    obtain ⟨l, hl, rfl⟩ := mem_caps_strandArcs.1 hη
    by_cases hc : decide (Odd l) = c
    · obtain ⟨x, hx, hxe⟩ := hcov₁ l hl hc
      exact .inl ⟨x, hx, ΦT.injective (Subtype.ext (hxe.trans e))⟩
    · obtain ⟨x, hx, hxe⟩ := hcov₂ l hl (Bool.eq_not.2 hc)
      exact .inr ⟨x, hx, ΦT.injective (Subtype.ext (hxe.trans e))⟩
  have hothers : ∀ m ∈ K, m < S.num ∧ m ∉ L ∧ i ≠ m := fun m hm =>
    ⟨hnum ▸ Finset.mem_range.1 (hK hm), fun hmL => Finset.disjoint_left.1 hLK hmL hm,
      fun e => Finset.disjoint_left.1 hJK (Finset.mem_insert_self i L) (e ▸ hm)⟩
  have halive₁ := H.isAlive_of_dead hL hi hiL hothers hper₁ hdead₁
  have halive₂ := H.isAlive_of_dead hL hi hiL hothers hper₂ hdead₂
  have hnot : ¬ Injective (FundamentalGroup.map Ls.inclusion (sT (h.incl h.base))) := fun hi' => by
    refine hn fun x => ?_
    refine S.comap_circleKernel_le_of_path (S.tubedAt_subset_pieceOne i)
      (PathConnectedSpace.somePath (h.incl h.base) x) _ fun g hg => ?_
    refine hkerT.le (hi' (lam.injective ((hlam g).trans ?_) |>.trans (map_one _).symm))
    exact Eq.trans (hkerL.ge hg) (map_one lam).symm
  have ha : a = 2 * i + 1 ∨ a = 2 * i + 2 := h.ends.elim (fun e => .inl e.1) fun e => .inr e.1
  have hroom' : H.genus ≠ 0 ∨ ∃ i' < S.num, i' ∉ L ∧ i' ≠ i := hroom.imp_right
    fun ⟨m, hm, hmJ, _⟩ => ⟨m, hm, fun hmL => hmJ (Finset.mem_insert_of_mem hmL),
      fun e => hmJ (e ▸ Finset.mem_insert_self i L)⟩
  have hr : β₁ E₁.loop ≠ 1 := fun h1 => by
    refine H.zpow_notMem_filledCircles hL hi hiL ha (f := h.leftCircle) (fun _ => rfl)
      (representsLoop_circleClass _) hroom' one_ne_zero ?_
    rw [zpow_one]
    exact hdead₁ _ (hloop₁ ▸ h1)
  -- the filling
  let ρ : C(E.stage (strandArcs P.num L), E.stage (strandArcs P.num (insert i L))) :=
    ⟨Set.inclusion (E.stage_mono (by
      rw [Finset.insert_eq, strandArcs_union]; exact subset_union_right)), continuous_inclusion _⟩
  let fillX : FundamentalGroup Ls.side (Ls.inclusion (sT (h.incl h.base))) →*
      FundamentalGroup (E.stage (strandArcs P.num (insert i L))) (kJ (inc₁ h.base)) :=
    (mapOfEq ρ (show ρ (kL (inc₁ h.base)) = kJ (inc₁ h.base) from rfl)).comp lam.toMonoidHom
  have hfillX : ∀ y x, lam y = FundamentalGroup.map kL _ x →
      fillX y = FundamentalGroup.map kJ _ x := fun y x e => by
    obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
    simp only [fillX, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e]
    exact (mapOfEq_rfl_apply ρ _).trans
      (congrArg qmk (Path.ext rfl))
  let lam₁ := MulEquiv.ofBijective (mapOfEq ι₁ hb₁) hbij₁
  let fill : FundamentalGroup Ls.side (Ls.inclusion (sT (h.incl h.base))) →*
      FundamentalGroup L₁.side (L₁.inclusion (E₁.fillIncl E₁.base)) :=
    lam₁.symm.toMonoidHom.comp fillX
  have hfill : ∀ y, mapOfEq ι₁ hb₁ (fill y) = fillX y := fun y => lam₁.apply_symm_apply _
  have hπ : ∀ x, fill (β₁ x) =
      FundamentalGroup.map L₁.inclusion _ (FundamentalGroup.map E₁.fillIncl E₁.base x) := by
    intro x
    obtain ⟨g, rfl⟩ := hsur₁ x
    exact hbij₁.1 (((hfill _).trans (hfillX _ _ (key₁ g))).trans (hkey₁ g).symm)
  have hbJ : FundamentalGroup.map inc₁ h.base h.boundary ∈
      S.circleKernel (inc₁ h.base) (filledCircles (insert i L)) :=
    S.mem_circleKernel_of_representsLoop
      (show a ∈ filledCircles (insert i L) from ⟨i, Finset.mem_insert_self i L, ha⟩)
      (inc₁.comp h.leftCircle) (fun _ => rfl) ((representsLoop_circleClass _).map inc₁)
  have hkillX : fillX (β₁ E₁.loop) = 1 := by
    rw [hloop₁, hfillX _ _ (key₁ _)]
    exact hkerJ.ge hbJ
  have hkill : fill (β₁ E₁.loop) = 1 := (congrArg lam₁.symm hkillX).trans (map_one lam₁.symm)
  have hkerX : fillX.ker ≤ Subgroup.normalClosure {β₁ E₁.loop} := by
    intro y hy
    obtain ⟨x, hx⟩ := hsurL (lam y)
    let back' := lam.symm.toMonoidHom.comp (FundamentalGroup.map kL (inc₁ h.base))
    have hle : S.circleKernel (inc₁ h.base) (filledCircles (insert i L)) ≤
        (Subgroup.normalClosure {β₁ E₁.loop}).comap back' := by
      refine (H.circleKernel_insert_le L h).trans (sup_le (fun g hg => ?_)
        (Subgroup.normalClosure_le_normal (singleton_subset_iff.2 ?_)))
      · show lam.symm (FundamentalGroup.map kL _ g) ∈ Subgroup.normalClosure {β₁ E₁.loop}
        rw [show FundamentalGroup.map kL (inc₁ h.base) g = 1 from hkerL.ge hg, map_one]
        exact one_mem _
      · show lam.symm (FundamentalGroup.map kL (inc₁ h.base)
          (FundamentalGroup.map inc₁ h.base h.boundary)) ∈ Subgroup.normalClosure {β₁ E₁.loop}
        rw [show lam.symm (FundamentalGroup.map kL (inc₁ h.base)
          (FundamentalGroup.map inc₁ h.base h.boundary)) = β₁ E₁.loop from
            lam.symm_apply_eq.2 (by rw [hloop₁]; exact (key₁ _).symm)]
        exact Subgroup.subset_normalClosure rfl
    have h3 : lam.symm (FundamentalGroup.map kL _ x) ∈ Subgroup.normalClosure {β₁ E₁.loop} :=
      hle (hkerJ.le ((hfillX y x hx.symm).symm.trans hy))
    rwa [hx, lam.symm_apply_apply] at h3
  have hker : fill.ker ≤ Subgroup.normalClosure {β₁ E₁.loop} := fun y hy => hkerX
    ((map_eq_one_iff _ lam₁.symm.injective).1 hy)
  -- the other half after the filling
  let Z : Set N₁ := {x | ν₁ x ∈ E.stageSurface (strandArcs P.num (insert i L))} \
    L₁.incl '' E₁.puncturesᶜ
  let iJ : C(L₁.side, {y // y ∈ (univ : Set N₁) ∧ 0 ≤ L₁.height y}) :=
    ⟨fun y => ⟨y, trivial, y.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hiJ : ∀ y, y ∈ range iJ ↔ (y : N₁) ∉ Z := fun y => by
    constructor
    · rintro ⟨z, rfl⟩
      exact hdom₁.le z.2.1
    · exact fun hy => ⟨⟨y, hdom₁.ge hy, y.2.2⟩, rfl⟩
  let back : C(E.stage (strandArcs P.num (insert i L)),
      {y // y ∈ (univ : Set N₁) ∧ 0 ≤ L₁.height y}) :=
    ⟨fun y => ⟨ν₁.symm y, trivial, (hside₁ _).2 (by rw [ν₁.apply_symm_apply]; exact y.2)⟩,
      (ν₁.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hiJι : iJ = back.comp ι₁ := ContinuousMap.ext fun y => Subtype.ext (by
    show (y : N₁) = ν₁.symm (ι₁ y : W)
    rw [hι₁, ν₁.symm_apply_apply])
  obtain ⟨v, hvS, hv₂, hvne⟩ := H.exists_other_half E hW hflatW hJ hKdef hC hCc hCY hCdis hCun
    ν₁ L₁.finite L₁.isEmbedding.continuous hmem₁ (E₁.fillIncl E₁.base).2
    ((hι₁ _).symm.trans (congrArg Subtype.val hb₁)) Φ₂ (E₂.finite.insert _)
    (fun p hp => .inr ((hP₂ p).2 hp)) hs₂v h.symm.base
  let g₂ : C(((insert E₂.foot E₂.punctures)ᶜ : Set E₂.surface.carrier),
      {y // y ∈ (univ : Set N₁) ∧ 0 ≤ L₁.height y}) :=
    ⟨fun p => ⟨ν₁.symm (v p), trivial,
      ((hzero₁ _).2 (by rw [ν₁.apply_symm_apply]; exact hvS p)).ge⟩,
      (ν₁.symm.continuous.comp v.continuous).subtype_mk _⟩
  have hg₂Z : ∀ p, (g₂ p : N₁) ∈ Z := fun p => by
    refine ⟨?_, fun ⟨q, hq, e⟩ => hvne p q hq ?_⟩
    · show ν₁ (g₂ p : N₁) ∈ E.stageSurface (strandArcs P.num (insert i L))
      simp only [g₂, ContinuousMap.coe_mk, ν₁.apply_symm_apply]
      exact hvS p
    · rw [e]
      exact ν₁.apply_symm_apply _
  let r : C(S.pieceOne, {y // y ∈ (univ : Set N₁) ∧ 0 ≤ L₁.height y}) := back.comp kJ
  have hr₁ : r (inc₁ h.base) = iJ (L₁.inclusion (E₁.fillIncl E₁.base)) := by
    rw [hiJι]
    exact congrArg back hb₁.symm
  have hr₂ : r (inc₂ h.symm.base) = g₂ E₂.base := Subtype.ext (by
    rw [← hs₂]
    show ν₁.symm (j (h.symm.base : M)) = ν₁.symm (v (s₂ h.symm.base))
    rw [hv₂])
  obtain ⟨q, hq⟩ := exists_trans_eq r segP hr₁ hr₂
  have hπ₂ : ∀ x, (FundamentalGroup.map iJ (L₁.inclusion (E₁.fillIncl E₁.base))
      (fill (β₂ x))).toPath.trans q =
        q.trans (FundamentalGroup.map g₂ E₂.base x).toPath := fun x => by
    obtain ⟨g, rfl⟩ := hsur₂ x
    have e1 := map_eq_mapOfEq_comp hiJι hb₁ hr₁ ((hfill _).trans (hfillX _ _ (key₂ g)))
    have e2 : FundamentalGroup.map g₂ E₂.base (mapOfEq s₂ hs₂ g) =
        mapOfEq r hr₂ (FundamentalGroup.map inc₂ h.symm.base g) := by
      obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
      simp only [mapOfEq_apply]
      refine congrArg qmk (Path.ext (funext fun t => Subtype.ext ?_))
      show ν₁.symm (v (s₂ (l t))) = ν₁.symm (j (l t : M))
      rw [hv₂]
    rw [e1, e2]
    exact hq _
  have hinjJ := TubeEnd.injective_map_of_amalgam Ls E₁ E₂ hgen hjoin hcover hβ₁ hβ₂ halive₁
    halive₂ hnot hr L₁ isOpen_univ hsm₁.contMDiffOn (fun y _ => hreg₁ y) (Z := Z)
    (fun y hy => (hzero₁ y).2 hy.1) iJ (fun _ => rfl) hiJ fill hπ hker hkill g₂ hg₂Z q hπ₂
  have hcomap : (S.circleKernel (inc₁ h.base) (filledCircles (insert i L))).comap
      (FundamentalGroup.map inc₁ h.base) ≤ S.circleKernel h.base (filledCircles (insert i L)) :=
    fun g hg => hfill₁ g (hinjJ (hbij₁.1 (((hkey₁ g).trans (hkerJ.ge hg)).trans
      (map_one _).symm) |>.trans (map_one _).symm))
  refine ⟨hcomap, ?_⟩
  -- the stage after the filling
  have hX := E.hasHalfCharts_stage (isArcs_strandArcs hpn (insert i L)) hflatW
  have hXcl := E.isClosed_stage (isArcs_strandArcs hpn (insert i L)).isClosed
  have : CompactSpace (E.stage (strandArcs P.num (insert i L))) :=
    isCompact_iff_compactSpace.1 hXcl.isCompact
  have : ConnectedSpace (E.stage (strandArcs P.num (insert i L))) :=
    isConnected_iff_connectedSpace.1 (E.isPathConnected_stage
      (isArcs_strandArcs hpn (insert i L)) (hone ▸ h₁.image hj.continuous)).isConnected
  have hbd₁ : ∀ x ∈ E₁.peripheral, Manifold3.IsPeripheralClass (fillX (β₁ x)) := fun x _ => by
    obtain ⟨g, rfl⟩ := hsur₁ x
    rw [hfillX _ _ (key₁ g)]
    have := H.isPeripheralClass_half E hW hflatW hsurf kJ (fun _ => rfl) h.base g (Path.refl _)
    rwa [fundamentalGroupMulEquivOfPath_refl] at this
  have hbd₂ : ∀ x ∈ E₂.peripheral, Manifold3.IsPeripheralClass (fillX (β₂ x)) := fun x _ => by
    obtain ⟨g, rfl⟩ := hsur₂ x
    rw [hfillX _ _ (key₂ g), map_fundamentalGroupMulEquivOfPath]
    exact H.isPeripheralClass_half E hW hflatW hsurf kJ (fun _ => rfl) h.symm.base g _
  have hinf : Infinite ↥((β₁.range ⊔ β₂.range).map fillX) := by
    have := H.infinite_quotient_circleKernel h.base (J := insert i L) (hnum ▸ hJ) hroom
    let f := (FundamentalGroup.map kJ _).comp (FundamentalGroup.map inc₁ h.base)
    have : Infinite f.range := infinite_range_of_ker_le_normal
      (S.circleKernel h.base (filledCircles (insert i L))) f fun g hg => hcomap (hkerJ.le hg)
    refine Infinite.of_injective _ (Subgroup.inclusion_injective (show f.range ≤ _ from ?_))
    rintro _ ⟨g, rfl⟩
    exact ⟨β₁ (mapOfEq s₁ hs₁ g), Subgroup.mem_sup_left ⟨_, rfl⟩, hfillX _ _ (key₁ g)⟩
  have hasph := TubeEnd.isAsphericalRelator_of_amalgam Ls E₁ E₂ hgen hjoin hcover hβ₁ hβ₂
    halive₁ halive₂ hnot hr (TubeEnd.exponent_le_one_of_amalgam Ls E₁ E₂ hgen hjoin hcover hβ₁ hβ₂
      halive₁ halive₂ hnot hr (hX.isOrientableManifold hXcl hW hWor) fillX hkerX hkillX hbd₁ hbd₂
      hinf)
  let θ := ((QuotientGroup.quotientMulEquivOfEq hkerL.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ hsurL)).trans lam.symm
  have hθ : θ.toMonoidHom (QuotientGroup.mk' _ (FundamentalGroup.map inc₁ h.base h.boundary)) =
      β₁ E₁.loop := by
    refine lam.symm_apply_eq.2 (Eq.trans ?_ (((congrArg (fun x => lam (β₁ x)) hloop₁).trans
      (key₁ h.boundary)).symm))
    rfl
  exact IsAsphericalRelator.of_bijective (φ := θ.toMonoidHom) (hθ.symm ▸ hasph) θ.bijective

include hor hbd h₁ hflat hL hi hiL hroom hinj hn in
/-- **The step.**  The halves stay injective with one more strand filled and its circle is
aspherical, if they were injective and the surface tubed along it was not. -/
theorem injectiveAt_insert : H.InjectiveAt (insert i L) ∧ H.IsAsphericalAt L i := by
  refine ⟨fun b x => ?_, fun x f hf g hg => ?_⟩
  · obtain ⟨a, a', h⟩ := H.exists_annulusHalves b i
    have := isPathConnected_iff_pathConnectedSpace.1 (H.isPathConnected b)
    exact S.comap_circleKernel_le_of_path (H.half_subset b)
      (PathConnectedSpace.somePath h.base x) _
      (H.step_at_base hor hbd h₁ hflat hL hi hiL hroom hinj hn h).1
  obtain ⟨a, a', h⟩ := H.exists_annulusHalves true i
  obtain rfl : a = 2 * i + 1 := by
    rcases h.ends with ⟨ha, -⟩ | ⟨-, hb⟩
    · exact ha
    · exact absurd (h.circle_right 1) (Set.disjoint_left.1 H.disjoint
        (by simpa [hb, odd_two_mul_add_one] using H.circle_mem a' 1))
  have := isPathConnected_iff_pathConnectedSpace.1 (H.isPathConnected true)
  let p := PathConnectedSpace.somePath h.base x
  obtain ⟨g, rfl⟩ := (fundamentalGroupMulEquivOfPath p).surjective g
  obtain rfl : f = h.leftCircle := ContinuousMap.ext fun u => Subtype.ext (hf u)
  obtain ⟨d, hd⟩ := isConj_iff.1
    (((representsLoop_mulEquivOfPath_iff p).1 hg).isConj (representsLoop_circleClass h.leftCircle))
  let inc : C(H.half true, S.pieceOne) :=
    ⟨Set.inclusion (H.half_subset true), continuous_inclusion _⟩
  let θ := QuotientGroup.congr (S.circleKernel (inc h.base) (filledCircles L))
    (S.circleKernel (inc x) (filledCircles L))
    (fundamentalGroupMulEquivOfPath (p.map inc.continuous))
    (S.map_circleKernel_of_path (p.map inc.continuous) _)
  let Θ := θ.symm.trans (MulAut.conj (QuotientGroup.mk' _ (FundamentalGroup.map inc h.base d)))
  refine IsAsphericalRelator.of_bijective (φ := Θ.toMonoidHom) ?_ Θ.bijective
  have e : θ.symm (QuotientGroup.mk' _ (FundamentalGroup.map inc x
      (fundamentalGroupMulEquivOfPath p g))) =
      QuotientGroup.mk' _ (FundamentalGroup.map inc h.base g) :=
    θ.symm_apply_eq.2 (congrArg (QuotientGroup.mk' _) (map_fundamentalGroupMulEquivOfPath inc p g))
  have e2 : Θ.toMonoidHom (QuotientGroup.mk' _ (FundamentalGroup.map inc x
      (fundamentalGroupMulEquivOfPath p g))) =
        QuotientGroup.mk' _ (FundamentalGroup.map inc h.base h.boundary) := by
    simp only [Θ, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply]
    rw [e, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul, ← map_mul,
      hd]
    rfl
  exact (congrArg IsAsphericalRelator e2).mpr
    (H.step_at_base hor hbd h₁ hflat hL hi hiL hroom hinj hn h).2

end CyclicSurgery.Split.DoubledHalves

end
