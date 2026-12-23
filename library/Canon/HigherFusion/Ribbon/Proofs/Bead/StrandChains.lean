import Canon.HigherFusion.Ribbon.Proofs.Bead.ChainMap
import Canon.HigherFusion.Ribbon.Proofs.Bead.LineMotions

/-!
# Vertical strands are configurations coloured by chains

The standard lines over the configurations include in the vertical families by a weak equivalence
at each index, so the map from vertical families to configurations coloured by chains is one.
Without beads the chains are constant, and the colours are pairs of a colour and a zone.

## Main definitions

* `HigherFusion.Bead.toZoneColours S c`: vertical families without beads as configurations
  coloured by colours and zones.

## Main results

* `HigherFusion.Bead.isWeakEquivalence_toChains`.
* `HigherFusion.Bead.isWeakEquivalence_toZoneColours`.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Labels (PathSpace labelModel mapPoint isTangFamily_mapPoint
  regridLabels)
open TangleGeneral.Local (Sub)
open scoped unitInterval

noncomputable section

namespace HigherFusion.Bead

section Levels

variable {S : Type} [TopologicalSpace S] [DiscreteTopology S] {c : ℕ} {K : Fin (2 + 1) → ℕ}

omit [DiscreteTopology S] in
/-- Standard lines are vertical, also within a class. -/
theorem standardLevel_le (U : TangMember (beadPlane S) K → Prop) :
    ∀ μ, U μ ∧ IsStandardMember c μ → U μ ∧ IsVerticalMember μ :=
  fun _ h ↦ ⟨h.1, h.2.isStandardTimed.1⟩

/-- **Standard lines include in the vertical families by weak equivalences**, also within a class
closed under having no new beads. -/
theorem isWeakEquivalence_standardLevel (U : TangMember (beadPlane S) K → Prop)
    (hU : ∀ μ μ', (IsUnbeaded c μ → IsUnbeaded c μ') → U μ → U μ') :
    HigherCat.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (memberLevel_mono (S := S) (c := c) (standardLevel_le (c := c) U))) := by
  have h₃ : ∀ μ, U μ ∧ IsStandardMember c μ → U μ ∧ IsStandardTimed μ :=
    fun _ h ↦ ⟨h.1, h.2.isStandardTimed⟩
  have h₂ : ∀ μ, U μ ∧ IsStandardTimed μ → U μ ∧ IsSeparatedMember μ :=
    fun _ h ↦ ⟨h.1, h.2.isSeparatedMember⟩
  have h₁ : ∀ μ, U μ ∧ IsSeparatedMember μ → U μ ∧ IsVerticalMember μ :=
    fun _ h ↦ ⟨h.1, h.2.1⟩
  have hup : ∀ {μ : TangMember (beadPlane S) K}, IsVerticalMember μ → IsUprightAtBeads c μ :=
    fun h e z hz _ ↦ h.isUprightMember e z hz
  refine ((isWeakEquivalence_memberLevel_homOfLE (c := c) h₃ fun v hv hR ↦ ?_).comp
    (isWeakEquivalence_memberLevel_homOfLE (c := c) h₂ fun v hv hR ↦ ?_)).comp
      (isWeakEquivalence_memberLevel_homOfLE (c := c) h₁ fun v hv hR ↦ ?_)
  · obtain ⟨Φ, hΦ, hΦR, h₀, hend, hkeep, hbead⟩ := exists_heightMotion hv fun a ↦ (hR a).2
    have hU' : ∀ q, U (Φ q) := fun q ↦ hU _ _ (hbead q) (hR q.2).1
    exact ⟨Φ, hΦ, fun q ↦ hup (hΦR q).1, fun q ↦ ⟨hU' q, hΦR q⟩, h₀,
      fun a ↦ ⟨hU' _, hend a⟩, fun r a h ↦ ⟨hU' _, hkeep r a h.2⟩⟩
  · obtain ⟨Φ, hΦ, hΦR, h₀, hend, hkeep, hbead⟩ :=
      exists_timingMotion hv (fun a ↦ (hR a).2.1) fun a ↦ (hR a).2
    have hU' : ∀ q, U (Φ q) := fun q ↦ hU _ _ (hbead q) (hR q.2).1
    exact ⟨Φ, hΦ, fun q ↦ hup (hΦR q).1, fun q ↦ ⟨hU' q, hΦR q⟩, h₀,
      fun a ↦ ⟨hU' _, hend a⟩, fun r a h ↦ ⟨hU' _, hkeep r a h.2⟩⟩
  · obtain ⟨Φ, hΦ, hΦR, h₀, hend, hkeep, hbead⟩ := exists_separatingMotion hv fun a ↦ (hR a).2
    have hU' : ∀ q, U (Φ q) := fun q ↦ hU _ _ (hbead q) (hR q.2).1
    exact ⟨Φ, hΦ, fun q ↦ hup (hΦR q), fun q ↦ ⟨hU' q, hΦR q⟩, h₀,
      fun a ↦ ⟨hU' _, hend a⟩, fun r a h ↦ ⟨hU' _, hkeep r a h.2⟩⟩

end Levels

variable (S : Type) [TopologicalSpace S] (c : ℕ)

/-- A colour and a chain read as a colour and the first zone of the chain. -/
def zoneColour (Z : SimplexCategory) :
    C(S × ZoneChain c Z, (S × Fin (c + 1)) × ZoneChain 0 Z) :=
  ⟨fun x ↦ ((x.1, x.2.1 0), ⟨fun _ ↦ 0, monotone_const⟩),
    (continuous_fst.prodMk ((continuous_apply 0).comp
      (continuous_subtype_val.comp continuous_snd))).prodMk continuous_const⟩

/-- A colour and a zone read as a colour and a constant chain. -/
def constantColour (Z : SimplexCategory) :
    C((S × Fin (c + 1)) × ZoneChain 0 Z, S × ZoneChain c Z) :=
  ⟨fun x ↦ (x.1.1, ⟨fun _ ↦ x.1.2, monotone_const⟩), by fun_prop⟩

variable [DiscreteTopology S]

/-- **Vertical families map to configurations coloured by chains by weak equivalences.** -/
theorem isWeakEquivalence_toChains (d : (Fin (2 + 1) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((toChains S c).app d) := by
  let K : Fin (2 + 1) → ℕ := fun i ↦ (d.unop i).len
  let U : TangMember (beadPlane S) K → Prop := fun _ ↦ True
  let lines : (chainColoured S c).obj d ≅
      (memberLevel S c (fun μ ↦ U μ ∧ IsStandardMember c μ) : SSet.{0}) :=
    { hom :=
        { app := fun L ↦ ↾fun v ↦ ⟨⟨fun s ↦ standardLines (v.1 s),
              isBeadFamily_standardLines (K := K) (μ := v.1) v.2,
              fun s e z hz _ ↦ (isVerticalMember_standardLines _).isUprightMember e z hz⟩,
            fun s ↦ ⟨trivial,
              congrArg standardLines (chainMember_standardLines (K := K) (μ := v.1) v.2 s).symm⟩⟩
          naturality := fun _ _ _ ↦ rfl }
      inv :=
        { app := fun L ↦ ↾fun w ↦ ⟨fun s ↦ chainMember c (w.1.1 s),
            isTangFamily_chainMember w.1.2.1 fun s ↦ (standardLevel_le U _ (w.2 s)).2⟩
          naturality := fun _ _ _ ↦ rfl }
      hom_inv_id := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun v ↦
        Subtype.ext (funext fun s ↦ chainMember_standardLines (K := K) (μ := v.1) v.2 s)
      inv_hom_id := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun w ↦
        Subtype.ext (Subtype.ext (funext fun s ↦ ((w.2 s).2).symm)) }
  let forget : (memberLevel S c (fun μ ↦ U μ ∧ IsVerticalMember μ) : SSet.{0}) ≅
      (verticalSub S c).toDiagram.obj d :=
    { hom := { app := fun L ↦ ↾fun w ↦ ⟨w.1, fun s ↦ (w.2 s).2⟩
               naturality := fun _ _ _ ↦ rfl }
      inv := { app := fun L ↦ ↾fun w ↦ ⟨w.1, fun s ↦ ⟨trivial, w.2 s⟩⟩
               naturality := fun _ _ _ ↦ rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  have := lines.isIso_hom
  have := forget.isIso_hom
  refine ((HigherCat.isWeakEquivalence_of_isIso lines.hom).comp
    ((isWeakEquivalence_standardLevel U fun _ _ _ h ↦ h).comp
      (HigherCat.isWeakEquivalence_of_isIso forget.hom))).of_comp_left ?_
  rw [show (lines.hom ≫ SSet.Subcomplex.homOfLE (memberLevel_mono (standardLevel_le U)) ≫
    forget.hom) ≫ (toChains S c).app d = 𝟙 _ from SSet.hom_ext fun L ↦
      ConcreteCategory.hom_ext _ _ fun v ↦
        Subtype.ext (funext fun s ↦ chainMember_standardLines (K := K) (μ := v.1) v.2 s)]
  exact HigherCat.isWeakEquivalence_of_isIso _

omit [DiscreteTopology S] in
/-- Without beads the first zone of a selection is the first zone. -/
theorem zone_select_of_isUnbeaded {K : Fin (2 + 1) → ℕ} {P : Type} [TopologicalSpace P]
    {v : P → TangMember (beadPlane S) K} (h : IsBeadFamily c v)
    (hvert : ∀ s, IsVerticalMember (v s)) {s : P} {e : Canon.Bordism.Ambient (2 + 0)}
    {z : PathSpace (chainPlane S c (SimplexCategory.mk (K 2)))}
    (hz : (chainMember c (v s)).label e = some z) (hu : IsUnbeaded c (v s))
    (j : Fin (K 2 + 1)) : z.1.1.2.1 j = z.1.1.2.1 0 :=
  le_antisymm (chain_eq_of_isUnbeaded h hvert hz hu ▸ z.1.1.2.2 (Fin.le_last j))
    (z.1.1.2.2 (Fin.zero_le j))

/-- **Vertical families without beads map to configurations coloured by colours and zones.** -/
def toZoneColours :
    (Sub.inter (unbeadedSub S c) (verticalSub S c)).toDiagram ⟶
      chainColoured (S × Fin (c + 1)) 0 where
  app d :=
    { app := fun _ ↦ ↾fun v ↦ ⟨fun s ↦ mapPoint (π := chainPlane (S × Fin (c + 1)) 0 (d.unop 2))
          (zoneColour S c (d.unop 2)) (fun _ ↦ rfl) (chainMember c (v.1.1 s)),
        isTangFamily_mapPoint _ (fun _ ↦ rfl) (isTangFamily_chainMember v.1.2.1 v.2.2)⟩
      naturality := fun _ _ _ ↦ rfl }
  naturality d d' g := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun v ↦
    Subtype.ext (funext fun s ↦ by
      let k : ∀ i : Fin (2 + 1), Fin ((d'.unop i).len + 1) →o Fin ((d.unop i).len + 1) :=
        fun i ↦ (g.unop i).toOrderHom
      refine (congrArg (mapPoint (π := chainPlane (S × Fin (c + 1)) 0 (d'.unop 2))
        (zoneColour S c (d'.unop 2)) fun _ ↦ rfl)
        (chainMember_select v.1.2.1 v.2.2 k s)).trans ?_
      refine Eq.trans ?_ (chainColoured_map_apply g _ s).symm
      refine TangMember.ext rfl (funext fun e ↦ ?_)
      let lo : ∀ i : Fin (2 + 0), Fin ((d'.unop i.castSucc).len + 1) → ℝ :=
        fun i j ↦ (chainMember c (v.1.1 s)).base.lo i (k i.castSucc j)
      let hi : ∀ i : Fin (2 + 0), Fin ((d'.unop i.castSucc).len + 1) → ℝ :=
        fun i j ↦ (chainMember c (v.1.1 s)).base.hi i (k i.castSucc j)
      change (((regridLabels lo hi (chainMember c (v.1.1 s))).label e).map _).map _ =
        ((regridLabels lo hi (mapPoint (π := chainPlane (S × Fin (c + 1)) 0 (d.unop 2))
          (zoneColour S c (d.unop 2)) (fun _ ↦ rfl) (chainMember c (v.1.1 s)))).label e).map _
      rw [Option.map_map]
      by_cases he : e ∈ timesInside lo hi
      · rw [TangleGeneral.Labels.label_regridLabels_of_mem _ he,
          TangleGeneral.Labels.label_regridLabels_of_mem _ he]
        change _ = (Option.map _ ((chainMember c (v.1.1 s)).label e)).map _
        rw [Option.map_map]
        refine Option.map_congr fun z hz ↦ ?_
        exact chainPlane_label_ext (Prod.ext (Prod.ext rfl
          (zone_select_of_isUnbeaded S c v.1.2.1 v.2.2 (Option.mem_def.1 hz) (v.2.1 s) _))
            (Subtype.ext (funext fun _ ↦
              (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm)))
      · rw [TangleGeneral.Labels.label_regridLabels_of_notMem _ he,
          TangleGeneral.Labels.label_regridLabels_of_notMem _ he]
        rfl)

/-- **They map by weak equivalences.** -/
theorem isWeakEquivalence_toZoneColours (d : (Fin (2 + 1) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((toZoneColours S c).app d) := by
  let K : Fin (2 + 1) → ℕ := fun i ↦ (d.unop i).len
  let U : TangMember (beadPlane S) K → Prop := fun μ ↦ IsUnbeaded c μ
  let up := fun ν ↦ mapPoint (π := chainPlane S c (d.unop 2))
    (π' := chainPlane (S × Fin (c + 1)) 0 (d.unop 2)) (K := baseLengths K)
    (constantColour S c (d.unop 2)) (fun _ ↦ rfl) ν
  let down := fun ν ↦ mapPoint (π := chainPlane (S × Fin (c + 1)) 0 (d.unop 2))
    (π' := chainPlane S c (d.unop 2)) (K := baseLengths K)
    (zoneColour S c (d.unop 2)) (fun _ ↦ rfl) ν
  have hdown : ∀ ν, down (up ν) = ν := fun ν ↦ TangMember.ext rfl (funext fun e ↦ by
    change ((ν.label e).map _).map _ = _
    rw [Option.map_map]
    refine (Option.map_congr fun z _ ↦ ?_).trans Option.map_id_apply
    exact chainPlane_label_ext (Prod.ext rfl (Subtype.ext (funext fun _ ↦
      (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm))))
  have hbead : ∀ ν, IsUnbeaded c (standardLines (S := S) (c := c) (K := K) (up ν)) :=
    fun ν p z hz ↦ by
    obtain ⟨⟨-, ht⟩, z₀, hz₀, rfl⟩ := label_lineMember (S := S) (c := c) (K := K) (μ := up ν) hz
    have hy : (ν.label (lineFoot p)).map _ = some z₀ := hz₀
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact (isLineHeight_standardHeight hz₀).not_isMiddle_of_zone_eq standardLo_lt_standardHi
      monotone_standardLo monotone_standardHi rfl ht
  have hfam : ∀ {L} (v : ((chainColoured (S × Fin (c + 1)) 0).obj d).obj L),
      IsTangFamily fun s ↦ up (v.1 s) := fun v ↦
    isTangFamily_mapPoint (π := chainPlane S c (d.unop 2))
      (π' := chainPlane (S × Fin (c + 1)) 0 (d.unop 2)) (K := baseLengths K) (v := v.1)
      (constantColour S c (d.unop 2)) (fun _ ↦ rfl) v.2
  have hround : ∀ {L} (w : (memberLevel S c (fun μ ↦ U μ ∧ IsStandardMember c μ) :
      SSet.{0}).obj L)
      (s), up (down (chainMember c (w.1.1 s))) = chainMember c (w.1.1 s) := fun w s ↦
    TangMember.ext rfl (funext fun e ↦ by
      change (((chainMember c (w.1.1 s)).label e).map _).map _ = _
      rw [Option.map_map]
      refine (Option.map_congr fun z hz ↦ ?_).trans Option.map_id_apply
      exact chainPlane_label_ext (Prod.ext rfl (Subtype.ext (funext fun j ↦
        (zone_select_of_isUnbeaded S c w.1.2.1 (fun s ↦ (standardLevel_le U _ (w.2 s)).2)
          (Option.mem_def.1 hz) (w.2 s).1 j).symm))))
  let lines : (chainColoured (S × Fin (c + 1)) 0).obj d ≅
      (memberLevel S c (fun μ ↦ U μ ∧ IsStandardMember c μ) : SSet.{0}) :=
    { hom :=
        { app := fun L ↦ ↾fun v ↦ ⟨⟨fun s ↦ standardLines (S := S) (c := c) (K := K) (up (v.1 s)),
              isBeadFamily_standardLines (hfam v),
              fun s e z hz _ ↦ (isVerticalMember_standardLines _).isUprightMember e z hz⟩,
            fun s ↦ ⟨hbead _, congrArg standardLines
              (chainMember_standardLines (K := K) (μ := fun s ↦ up (v.1 s)) (hfam v) s).symm⟩⟩
          naturality := fun _ _ _ ↦ rfl }
      inv :=
        { app := fun L ↦ ↾fun w ↦ ⟨fun s ↦ down (chainMember c (w.1.1 s)),
            isTangFamily_mapPoint _ _
              (isTangFamily_chainMember w.1.2.1 fun s ↦ (standardLevel_le U _ (w.2 s)).2)⟩
          naturality := fun _ _ _ ↦ rfl }
      hom_inv_id := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun v ↦
        Subtype.ext (funext fun s ↦ (congrArg down
          (chainMember_standardLines (K := K) (μ := fun s ↦ up (v.1 s)) (hfam v) s)).trans
          (hdown _))
      inv_hom_id := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun w ↦
        Subtype.ext (Subtype.ext (funext fun s ↦
          (congrArg (standardLines (S := S) (c := c) (K := K)) (hround w s)).trans
            ((w.2 s).2).symm)) }
  let forget : (memberLevel S c (fun μ ↦ U μ ∧ IsVerticalMember μ) : SSet.{0}) ≅
      (Sub.inter (unbeadedSub S c) (verticalSub S c)).toDiagram.obj d :=
    { hom := { app := fun L ↦ ↾fun w ↦ ⟨w.1, fun s ↦ (w.2 s).1, fun s ↦ (w.2 s).2⟩
               naturality := fun _ _ _ ↦ rfl }
      inv := { app := fun L ↦ ↾fun w ↦ ⟨w.1, fun s ↦ ⟨w.2.1 s, w.2.2 s⟩⟩
               naturality := fun _ _ _ ↦ rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  have := lines.isIso_hom
  have := forget.isIso_hom
  refine ((HigherCat.isWeakEquivalence_of_isIso lines.hom).comp
    ((isWeakEquivalence_standardLevel U fun _ _ h ↦ h).comp
      (HigherCat.isWeakEquivalence_of_isIso forget.hom))).of_comp_left ?_
  rw [show (lines.hom ≫ SSet.Subcomplex.homOfLE (memberLevel_mono (standardLevel_le U)) ≫
    forget.hom) ≫ (toZoneColours S c).app d = 𝟙 _ from lines.hom_inv_id]
  exact HigherCat.isWeakEquivalence_of_isIso _

end HigherFusion.Bead

end
