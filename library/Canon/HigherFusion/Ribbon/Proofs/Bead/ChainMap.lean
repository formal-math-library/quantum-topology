import Canon.HigherFusion.Ribbon.Proofs.Bead.ChainMembers
import Canon.HigherFusion.Ribbon.Proofs.Bead.VerticalStrands

/-!
# The map from vertical strands to configurations with chains

Selecting intervals of a family of vertical lines selects those of its configuration and the
entries of its chains.  So the configurations make a map from the vertical families to the
configurations coloured by chains.

## Main definitions

* `HigherFusion.Bead.toChains S c`: the map.

## Main results

* `HigherFusion.Bead.chainMember_select`: the configuration of a selection.
-/

open CategoryTheory Opposite Set Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Excision (timesInside)
open TangleGeneral.Labels (PathSpace union_eq_part labelModel mapPoint regridLabels
  label_regridLabels_of_mem label_regridLabels_of_notMem union_regridMember)

noncomputable section

namespace HigherFusion.Bead

variable {S : Type} [TopologicalSpace S] {c : ℕ} {K K' : Fin (2 + 1) → ℕ} {P : Type}
  [TopologicalSpace P] {v : P → TangMember (beadPlane S) K}

/-- **The configuration of a selection of intervals is the selection of the configuration**, with
the entries of the chains selected. -/
theorem chainMember_select [DiscreteTopology S] (h : IsBeadFamily c v)
    (hvert : ∀ s, IsVerticalMember (v s)) (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) (s : P) :
    chainMember c ((uprightBeadModel S c).select g (v s)) =
      mapPoint (π := chainPlane S c (SimplexCategory.mk (K' 2)))
        ((ContinuousMap.id S).prodMap (zoneChainMap c (SimplexCategory.Hom.mk (g 2) :
          SimplexCategory.mk (K' 2) ⟶ SimplexCategory.mk (K 2)))) (fun _ ↦ rfl)
        ((labelModel (chainPlane S c (SimplexCategory.mk (K 2)))).select
          (fun i : Fin (2 + 0) ↦ g i.castSucc) (chainMember c (v s))) := by
  obtain ⟨G, hG⟩ := h.isTangFamily.isMemberFamily
  have hlh : ∀ i j, (v s).base.lo i j < (v s).base.hi i j := fun i j ↦ by
    rw [← congrFun hG s]
    exact G.grid.lo_lt_hi i j s
  have hmlo : ∀ i, Monotone ((v s).base.lo i) := fun i ↦ by
    rw [← congrFun hG s]
    exact G.grid.monotone_lo i s
  have hmhi : ∀ i, Monotone ((v s).base.hi i) := fun i ↦ by
    rw [← congrFun hG s]
    exact G.grid.monotone_hi i s
  set lo' : ∀ i, Fin (K' i + 1) → ℝ := fun i j ↦ (v s).base.lo i (g i j)
  set hi' : ∀ i, Fin (K' i + 1) → ℝ := fun i j ↦ (v s).base.hi i (g i j)
  set μ := regridLabels lo' hi' (v s)
  change chainMember c μ = _
  have htimes : ∀ {t}, t ∈ Ioo (lo' 2 0) (hi' 2 (Fin.last _)) → (t, s) ∈ lastTimes v :=
    fun ht ↦ ⟨(hmlo 2 (Fin.zero_le _)).trans_lt ht.1, ht.2.trans_le (hmhi 2 (Fin.le_last _))⟩
  have hmid : lastMiddle μ ∈ Ioo (lo' 2 0) (hi' 2 (Fin.last _)) := by
    have h' := (hlh 2 (g 2 0)).trans_le (hmhi 2 ((g 2).monotone (Fin.zero_le (Fin.last _))))
    change (lo' 2 0 + hi' 2 (Fin.last _)) / 2 ∈ _
    constructor <;> linarith
  have hin : ∀ {e : Canon.Bordism.Ambient (2 + 0)} {t}, t ∈ Ioo (lo' 2 0) (hi' 2 (Fin.last _)) →
      (linePoint e t ∈ timesInside lo' hi' ↔
        e ∈ timesInside (fun i : Fin (2 + 0) ↦ lo' i.castSucc) fun i ↦ hi' i.castSucc) :=
    fun {e t} ht ↦ by
      refine ⟨fun he i ↦ linePoint_castSucc e t i ▸ he i.castSucc, fun he i ↦ ?_⟩
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · change (linePoint e t).2 2 ∈ _
        rw [linePoint_last]
        exact ht
      · rw [linePoint_castSucc]
        exact he i
  have hmem : ∀ e, linePoint e (lastMiddle μ) ∈ μ.base.union ↔
      e ∈ (chainMember c (v s)).base.union ∧
        e ∈ timesInside (fun i : Fin (2 + 0) ↦ lo' i.castSucc) fun i ↦ hi' i.castSucc := fun e ↦ by
    change _ ∈ (TangleGeneral.Excision.regridMember lo' hi' (v s).base).union ↔ _
    rw [union_regridMember, mem_inter_iff, hin hmid, mem_union_iff_lineFoot h hvert,
      lineFoot_linePoint, linePoint_last]
    exact ⟨fun h' ↦ ⟨h'.1.1, h'.2⟩, fun h' ↦ ⟨⟨h'.1, htimes hmid⟩, h'.2⟩⟩
  refine TangMember.ext (FamilyMember.ext rfl rfl (funext fun β ↦ Set.ext fun e ↦ ?_))
    (funext fun e ↦ ?_)
  · rw [Subsingleton.elim β 0]
    exact (hmem e).trans (and_congr_left' (union_eq_part (chainMember c (v s)).base ▸ Iff.rfl))
  by_cases he : linePoint e (lastMiddle μ) ∈ μ.base.union
  · obtain ⟨hfoot, hbox⟩ := (hmem e).1 he
    obtain ⟨w, hw, hwv⟩ := exists_lineLabel h hvert
    have hlab : ∀ {t}, t ∈ Ioo (lo' 2 0) (hi' 2 (Fin.last _)) →
        μ.label (linePoint e t) = (v s).label (linePoint e t) :=
      fun ht ↦ label_regridLabels_of_mem _ ((hin ht).2 hbox)
    have hzones : lineZones c μ e = lineZones c (v s) e ∘ g 2 := funext fun j ↦ by
      have hj : ((lo' 2 j) + hi' 2 j) / 2 ∈ Ioo (lo' 2 0) (hi' 2 (Fin.last _)) :=
        midpoint_mem_Ioo (fun j ↦ hlh 2 (g 2 j)) ((hmlo 2).comp (g 2).monotone)
          ((hmhi 2).comp (g 2).monotone) j
      change zoneOf c (lineHeight μ e ((lo' 2 j + hi' 2 j) / 2)) =
        zoneOf c (lineHeight (v s) e ((lo' 2 j + hi' 2 j) / 2))
      rw [lineHeight, lineHeight, hlab hj]
    have hmono : Monotone (lineZones c (v s) e) := monotone_lineZones h hvert hfoot
    have hz := hwv ⟨((e, s), lastMiddle μ), hfoot, htimes hmid⟩
    have hz₀ := hwv ⟨((e, s), lastMiddle (v s)), hfoot, lastMiddle_mem h.isTangFamily s⟩
    refine Eq.trans ?_ (congrArg (Option.map _) (label_regridLabels_of_mem _ hbox).symm)
    simp only [chainMember, if_pos he, if_pos (mem_union_chainMember.1 hfoot), hlab hmid, hz, hz₀,
      Option.bind_some, dif_pos hmono, dif_pos (hzones ▸ hmono.comp (g 2).monotone :
        Monotone (lineZones c μ e)), Option.map_some]
    refine congrArg some (chainPlane_label_ext (Prod.ext ?_ (Subtype.ext hzones)))
    exact colour_eq_lastMiddle h hvert hz (by rw [lineFoot_linePoint]; exact hz₀)
  · refine (show (chainMember c μ).label e = none from if_neg he).trans ?_
    symm
    change Option.map _ ((regridLabels (fun i : Fin (2 + 0) ↦ lo' i.castSucc)
      (fun i ↦ hi' i.castSucc) (chainMember c (v s))).label e) = none
    by_cases hbox : e ∈ timesInside (fun i : Fin (2 + 0) ↦ lo' i.castSucc) fun i ↦ hi' i.castSucc
    · rw [label_regridLabels_of_mem _ hbox]
      have hfoot : ¬ linePoint e (lastMiddle (v s)) ∈ (v s).base.union := fun h' ↦
        he ((hmem e).2 ⟨mem_union_chainMember.2 h', hbox⟩)
      simp only [chainMember, if_neg hfoot, Option.map_none]
    · rw [label_regridLabels_of_notMem _ hbox, Option.map_none]

variable (S c)

/-- **Vertical families map to configurations coloured by chains.** -/
def toChains [DiscreteTopology S] : (verticalSub S c).toDiagram ⟶ chainColoured S c where
  app _ :=
    { app := fun _ ↦ ↾fun v ↦ ⟨fun s ↦ chainMember c (v.1.1 s),
        isTangFamily_chainMember v.1.2.1 v.2⟩
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ g := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun v ↦
    Subtype.ext (funext fun s ↦ (chainMember_select v.1.2.1 v.2
      (fun i ↦ (g.unop i).toOrderHom) s).trans rfl)

end HigherFusion.Bead

end
