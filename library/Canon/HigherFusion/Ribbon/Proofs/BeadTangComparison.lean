import Canon.HigherFusion.Ribbon.Proofs.BeadLabels

/-!
# Framed tangles with beads and tangles with beads labelled by planes

The paths of frames of a framed tangle with beads give paths of planes, and with the colour and
the height they form a family with beads, so framed tangles with beads map naturally to the model
of tangles with beads.  At each index the map factors through the smooth families, and onto them
it is a weak equivalence: lifting paths of planes is inverse to it up to homotopies that keep the
colours, the heights and the upward directions.

## Main definitions

* `HigherFusion.Bead.smoothBeadFamilies S c K`: the simplicial set of smooth families with beads.
* `HigherFusion.beadTangToSmooth`: framed tangles with beads as such families.
* `HigherFusion.beadTangToModel`: the natural map to the model of tangles with beads.

## Main results

* `HigherFusion.isWeakEquivalence_beadTangToSmooth`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherBord
open HigherTangle Set Filter Canon.Bordism
open TangleGeneral.Continuous
open TangleGeneral.Labels (Labelled LabelledSimplex PathSpace pathStart points baseMap)
open scoped Topology ContDiff unitInterval RealInnerProductSpace

noncomputable section

namespace HigherFusion

variable {S : Type} [TopologicalSpace S] {c : ℕ}

namespace Bead

variable {K : Fin (2 + 1) → ℕ}

/-- Smooth heights pull back along maps of vertices. -/
theorem IsSmoothHeight.comp {l l' : ℕ} {v : ExtSimplex l → TangMember (beadPlane S) K}
    (hv : IsSmoothHeight c v) (f : Fin (l' + 1) → Fin (l + 1)) :
    IsSmoothHeight c (v ∘ ExtSimplex.map f) := by
  intro p hp
  obtain ⟨N, H, hN, hpN, hH, hHv⟩ := hv (p.1, ExtSimplex.map f p.2) hp
  let g : Times × (Fin (l' + 1) → ℝ) → Times × (Fin (l + 1) → ℝ) :=
    fun q ↦ (q.1, ExtSimplex.pushforward f q.2)
  have hg : ContDiff ℝ ∞ g :=
    contDiff_fst.prodMk ((ExtSimplex.pushforward f).contDiff.comp contDiff_snd)
  exact ⟨g ⁻¹' N, H ∘ g, hN.preimage hg.continuous, hpN, hH.comp hg.contDiffOn fun q hq ↦ hq,
    fun q hq z hz ↦ hHv (q.1, ExtSimplex.map f q.2) hq z hz⟩

/-- Smooth families with beads pull back along maps of vertices. -/
theorem IsSmoothBeadFamily.comp {l l' : ℕ} {v : ExtSimplex l → TangMember (beadPlane S) K}
    (hv : IsSmoothBeadFamily c v) (f : Fin (l' + 1) → Fin (l + 1)) :
    IsSmoothBeadFamily c (v ∘ ExtSimplex.map f) :=
  ⟨(tangModel (beadPlane S) K).isSmooth_comp hv.1 f,
    (beadModel S c).isFamily_comp hv.2.1 ⟨_, ExtSimplex.continuous_map f⟩, hv.2.2.comp f⟩

variable (S) in
/-- **The simplicial set of smooth families of tangles with beads.** -/
def smoothBeadFamilies (c : ℕ) (K : Fin (2 + 1) → ℕ) : SSet.{0} where
  obj L := {v : ExtSimplex L.unop.len → TangMember (beadPlane S) K // IsSmoothBeadFamily c v}
  map α := ↾fun v ↦ ⟨v.1 ∘ ExtSimplex.map α.unop.toOrderHom, v.2.comp _⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| funext fun s ↦
    congrArg v.1 (ExtSimplex.map_id s)
  map_comp α β := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| funext fun s ↦
    congrArg v.1 (ExtSimplex.map_comp β.unop.toOrderHom α.unop.toOrderHom s)

variable (S) in
/-- Their restriction to topological simplices. -/
def smoothBeadRestrict (c : ℕ) (d : (Fin (2 + 1) → SimplexCategory)ᵒᵖ) :
    smoothBeadFamilies S c (fun i ↦ (d.unop i).len) ⟶ (beadModel S c).diagram.obj d where
  app _ := ↾fun v ↦
    ⟨v.1 ∘ stdToExt, (beadModel S c).isFamily_comp v.2.2.1 ⟨_, continuous_stdToExt⟩⟩
  naturality _ _ α := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| funext fun s ↦
    congrArg v.1 (stdToExt_map α.unop s).symm

/-- Along a path of labels with one starting plane the upward vectors stay. -/
theorem isUpwardVector_of_path (γ : C(I, PathSpace (beadPlane S)))
    (h0 : ∀ u, (γ u).1.2 0 = (γ 0).1.2 0) (u u' : I) {w : EuclideanSpace ℝ (Fin 0 ⊕ Fin (2 + 1))}
    (hw : IsUpwardVector (γ u).1.2 w) : IsUpwardVector (γ u').1.2 w := by
  obtain ⟨U, hU⟩ := exists_continuous_upward S
  have key : ∀ s, ∃ a : ℝ, a • U (γ u) = U (γ s) := fun s ↦ by
    refine exists_smul_eq_of_plane_apply_eq_zero ((γ 0).1.2 0) ?_ (hU _).1.ne_zero.1 ?_
    · rw [← h0 u]
      exact (hU _).1.ne_zero.2
    · rw [← h0 s]
      exact (hU _).1.ne_zero.2
  let F : I → ℝ := fun s ↦ ⟪U (γ u), U (γ s)⟫
  have hFc : Continuous F := continuous_const.inner (U.continuous.comp γ.continuous)
  have hFa : ∀ s a, a • U (γ u) = U (γ s) → F s = a := fun s a ha ↦ by
    change ⟪U (γ u), U (γ s)⟫ = a
    rw [← ha, real_inner_smul_right, real_inner_self_eq_norm_sq, (hU _).2]
    norm_num
  have hne : ∀ s, F s ≠ 0 := fun s h ↦ by
    obtain ⟨a, ha⟩ := key s
    rw [hFa s a ha] at h
    exact (hU (γ s)).1.ne_zero.1 (by rw [← ha, h, zero_smul])
  have hpos : 0 < F u' := by
    refine lt_of_not_ge fun h ↦ ?_
    have hu : 0 < F u := by rw [hFa u 1 (one_smul _ _)]; exact one_pos
    obtain ⟨s, hs⟩ := intermediate_value_univ u' u hFc ⟨h, hu.le⟩
    exact hne s hs
  obtain ⟨a, ha⟩ := key u'
  rw [hFa u' a ha] at hpos
  obtain ⟨b, hb, rfl⟩ := (hU (γ u)).1.exists_pos_smul hw
  have e : b • U (γ u) = (b / a) • U (γ u') := by
    rw [← ha, smul_smul, div_mul_cancel₀ b hpos.ne']
  rw [e]
  exact (hU (γ u')).1.smul (div_pos hb hpos)

end Bead

variable {k : Fin 3 → ℕ} {l : ℕ}

namespace BeadLabelled

/-- Labels pull back. -/
theorem beadLabel_spatial {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (a : BeadLabelled S c k l) :
    (a.spatial f).beadLabel = a.beadLabel.spatial f :=
  LabelledSimplex.ext_label rfl fun _ _ _ => rfl

/-- Selecting intervals selects the labels. -/
theorem beadLabel_reindex {k' : Fin 3 → ℕ} (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (a : BeadLabelled S c k l) : (a.reindex g).beadLabel = a.beadLabel.reindex g := by
  refine LabelledSimplex.ext_label rfl fun q hq hq' => ?_
  have hx : fibreSpacePoint q ∈ curvesOf (a.reindex g).tangle :=
    (a.reindex g).fibreSpacePoint_mem ⟨q, hq⟩
  refine Prod.ext (Subtype.ext (label_eq_of_eq
    (framesLabel_reindex g a.toFramedLabelled) hq hq')) (Prod.ext (Option.some_injective _ ?_) ?_)
  · change some ((colourOn (curvesOf (a.reindex g).tangle) a.colour (fibreSpacePoint q)).get _) =
      some ((a.colour (fibreSpacePoint q)).get _)
    exact (Option.some_get _).trans ((colourOn_of_mem _ hx).trans (Option.some_get _).symm)
  · exact indicator_of_mem hx _

end BeadLabelled

section Comparison

variable (d : (Fin 3 → SimplexCategory)ᵒᵖ)

/-- The labelled tangles that read as smooth families with beads. -/
def beadFrameSub (S : Type) [TopologicalSpace S] (c : ℕ) :
    ((Labelled (r := 0) (beadFramePlane S)).obj d).Subcomplex where
  obj L := ({ρ | Bead.IsSmoothBeadFamily c (beadMembers ρ)} :
    Set (LabelledSimplex (r := 0) (e := 2) (n := 1) (beadFramePlane S)
      (fun i => (d.unop i).len) L.unop.len))
  map f ρ hρ := by
    change Bead.IsSmoothBeadFamily c
      (simplexMembers ((toPlanes ρ).spatial f.unop.toOrderHom))
    rw [simplexMembers_spatial]
    exact hρ.comp _

/-- Framed tangles with beads as labelled tangles. -/
def beadTangToFrames : (BeadTang S c).obj d ⟶ (beadFrameSub d S c : SSet.{0}) where
  app L := TypeCat.ofHom fun a : BeadLabelled S c (fun i => (d.unop i).len) L.unop.len =>
    ⟨a.beadLabel, a.isSmoothBeadFamily⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun a =>
    Subtype.ext (BeadLabelled.beadLabel_spatial f.unop.toOrderHom a)

/-- The reading is bijective. -/
theorem isWeakEquivalence_beadTangToFrames [DiscreteTopology S] :
    HigherCat.IsWeakEquivalence (beadTangToFrames (S := S) (c := c) d) := by
  have : ∀ L, IsIso ((beadTangToFrames (S := S) (c := c) d).app L) := fun L =>
    (isIso_iff_bijective _).2
      ⟨fun a b h => BeadLabelled.beadLabel_injective (congrArg Subtype.val h),
        fun z => (exists_beadLabel_eq _ z.2).imp fun _ h => Subtype.ext h⟩
  have := NatIso.isIso_of_isIso_app (beadTangToFrames (S := S) (c := c) d)
  exact HigherCat.isWeakEquivalence_of_isIso _

variable (S) in
/-- The lift of a label by planes. -/
def beadFrameLift : C(PathSpace (Bead.beadPlane S), BeadFrame S) where
  toFun y := (oneLift ⟨(PUnit.unit, y.1.2), y.2⟩, y.1.1)
  continuous_toFun := (oneLift.continuous.comp ((continuous_const.prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _)).prodMk
      (continuous_fst.comp continuous_subtype_val)

/-- The planes of the lift. -/
theorem beadFramePlanes_lift (y : PathSpace (Bead.beadPlane S)) :
    beadFramePlanes S (beadFrameLift S y) = y :=
  Subtype.ext (Prod.ext rfl
    (congrArg (fun z : PathSpace (baseMap 0 2 1) => z.1.2)
      (onePlanes_oneLift ⟨(PUnit.unit, y.1.2), y.2⟩) :))

/-- The lift starts at the same plane. -/
theorem beadFramePlane_lift (y : PathSpace (Bead.beadPlane S)) :
    beadFramePlane S (beadFrameLift S y) = pathStart (Bead.beadPlane S) y :=
  (pathStart_beadFramePlanes _).symm.trans
    (congrArg (pathStart (Bead.beadPlane S)) (beadFramePlanes_lift y))

/-- Labels as smooth families. -/
def beadFramesToSmooth :
    (beadFrameSub d S c : SSet.{0}) ⟶ Bead.smoothBeadFamilies S c (fun i => (d.unop i).len) where
  app _ := ↾fun ρ => ⟨beadMembers ρ.1, ρ.2⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun ρ => Subtype.ext
    (simplexMembers_spatial f.unop.toOrderHom (toPlanes ρ.1))

/-- Smooth families with beads as labels by lifts. -/
theorem exists_smoothToFrames :
    ∃ g : Bead.smoothBeadFamilies S c (fun i => (d.unop i).len) ⟶ (beadFrameSub d S c : SSet.{0}),
      g ≫ beadFramesToSmooth d = 𝟙 _ ∧
      ∀ L (ρ : (beadFrameSub d S c).obj L),
        (g.app L ((beadFramesToSmooth d).app L ρ)).1 = LabelledSimplex.move
          (((beadFrameLift S).comp (beadFramePlanes S)).comp .snd)
          (fun _ z => (beadFramePlane_lift _).trans (pathStart_beadFramePlanes z))
          (.const _ 0) ρ.1 := by
  have hex : ∀ L (v : (Bead.smoothBeadFamilies S c (fun i => (d.unop i).len)).obj L),
      ∃ τ : LabelledSimplex (r := 0) (e := 2) (n := 1) (pathStart (Bead.beadPlane S))
        (fun i => (d.unop i).len) L.unop.len, simplexMembers τ = v.1 := fun L v =>
    exists_simplexMembers_eq v.2.1.1 v.2.1.2
  choose τ hτ using hex
  let lift : ∀ {m : ℕ}, LabelledSimplex (r := 0) (e := 2) (n := 1)
      (pathStart (Bead.beadPlane S)) (fun i => (d.unop i).len) m →
      LabelledSimplex (r := 0) (e := 2) (n := 1) (beadFramePlane S) (fun i => (d.unop i).len) m :=
    fun {m} σ₀ => σ₀.move ((beadFrameLift S).comp .snd) (fun _ => beadFramePlane_lift) (.const _ 0)
  have hlift : ∀ {m : ℕ} (τ₀ : LabelledSimplex (r := 0) (e := 2) (n := 1)
      (pathStart (Bead.beadPlane S)) (fun i => (d.unop i).len) m), toPlanes (lift τ₀) = τ₀ :=
    fun τ₀ => LabelledSimplex.ext_label rfl fun _ _ _ => beadFramePlanes_lift _
  refine ⟨{ app := fun L => ↾fun v => ⟨lift (τ L v), ?_⟩, naturality := fun L L' f => ?_ },
    ?_, fun L ρ => ?_⟩
  · change Bead.IsSmoothBeadFamily c (simplexMembers (toPlanes (lift (τ L v))))
    rw [hlift, hτ]
    exact v.2
  · refine ConcreteCategory.hom_ext _ _ fun v => Subtype.ext ?_
    have e : τ L' ((Bead.smoothBeadFamilies S c _).map f v) =
        (τ L v).spatial f.unop.toOrderHom := simplexMembers_injective <| by
      rw [hτ, simplexMembers_spatial, hτ]
      rfl
    change lift (τ L' _) = (lift (τ L v)).spatial f.unop.toOrderHom
    exact (congrArg lift e).trans (LabelledSimplex.ext_label rfl fun _ _ _ => rfl)
  · refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun v => Subtype.ext ?_
    change simplexMembers (toPlanes (lift (τ L v))) = v.1
    rw [hlift, hτ]
  · have e : τ L ((beadFramesToSmooth d).app L ρ) = toPlanes ρ.1 :=
      simplexMembers_injective (hτ _ _)
    change lift (τ L _) = _
    exact (congrArg lift e).trans (LabelledSimplex.ext_label rfl fun _ _ _ => rfl)

/-- Moving the labels by maps that keep colours and heights and lose no upward vector keeps the
condition. -/
theorem move_mem_beadFrameSub (H : C(I × BeadFrame S, BeadFrame S))
    (hH : ∀ u z, beadFramePlane S (H (u, z)) = beadFramePlane S z) (h2 : ∀ u z, (H (u, z)).2 = z.2)
    (hup : ∀ u z w, Bead.IsUpwardVector (beadFramePlanes S (H (u, z))).1.2 w →
      Bead.IsUpwardVector (beadFramePlanes S z).1.2 w)
    {L : SimplexCategoryᵒᵖ} (u : C(ExtSimplex L.unop.len, I))
    {ρ : ((Labelled (r := 0) (beadFramePlane S)).obj d).obj L}
    (hρ : ρ ∈ (beadFrameSub d S c).obj L) :
    LabelledSimplex.move H hH u ρ ∈ (beadFrameSub d S c).obj L := by
  refine isSmoothBeadFamily_congr (hρ : Bead.IsSmoothBeadFamily c (beadMembers ρ)).1
    (fun _ => rfl) (fun s e z' hz' => ?_) (isTangFamily_simplexMembers _) hρ
  obtain ⟨x, hx, rfl, rfl, rfl⟩ := exists_timesPoint_eq _ hz'
  exact ⟨_, label_simplexMembers_timesPoint (toPlanes ρ) hx, (h2 _ _).symm, hup _ _⟩

/-- Maps of labels that agree at one time each move alike. -/
theorem move_beadFrame_congr {L : SimplexCategoryᵒᵖ} (A B : C(I × BeadFrame S, BeadFrame S))
    (hA : ∀ u z, beadFramePlane S (A (u, z)) = beadFramePlane S z)
    (hB : ∀ u z, beadFramePlane S (B (u, z)) = beadFramePlane S z) (t t' : I)
    (h : ∀ z, A (t, z) = B (t', z)) (ρ : ((Labelled (r := 0) (beadFramePlane S)).obj d).obj L) :
    LabelledSimplex.move A hA (.const _ t) ρ = LabelledSimplex.move B hB (.const _ t') ρ :=
  LabelledSimplex.ext_label rfl fun _ _ _ => h _

/-- Moving the labels at one time. -/
def beadFrameMove (H : C(I × BeadFrame S, BeadFrame S))
    (hH : ∀ u z, beadFramePlane S (H (u, z)) = beadFramePlane S z) (h2 : ∀ u z, (H (u, z)).2 = z.2)
    (hup : ∀ u z w, Bead.IsUpwardVector (beadFramePlanes S (H (u, z))).1.2 w →
      Bead.IsUpwardVector (beadFramePlanes S z).1.2 w) (t : I) :
    (beadFrameSub d S c : SSet.{0}) ⟶ (beadFrameSub d S c : SSet.{0}) where
  app _ := ↾fun ρ => ⟨LabelledSimplex.move H hH (.const _ t) ρ.1,
    move_mem_beadFrameSub d H hH h2 hup _ ρ.2⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    Subtype.ext (LabelledSimplex.ext_label rfl fun _ _ _ => rfl)

/-- Homotopic maps of labels that keep the condition are homotopic on the labelled tangles with
it. -/
theorem mk_beadFrameSub_eq (H : C(I × BeadFrame S, BeadFrame S))
    (hH : ∀ u z, beadFramePlane S (H (u, z)) = beadFramePlane S z) (h2 : ∀ u z, (H (u, z)).2 = z.2)
    (hup : ∀ u z w, Bead.IsUpwardVector (beadFramePlanes S (H (u, z))).1.2 w →
      Bead.IsUpwardVector (beadFramePlanes S z).1.2 w) :
    HigherCat.HomotopyClass.mk (beadFrameMove d H hH h2 hup (c := c) 0) =
      HigherCat.HomotopyClass.mk (beadFrameMove d H hH h2 hup 1) := by
  let X := beadFrameSub d S c
  refine HigherCat.HomotopyClass.mk_eq_of_homotopy
    (⟨{ h := SSet.Subcomplex.lift (X.ι ▷ Δ[1] ≫ Labelled.homotopyHom H hH d) ?_
        h₀ := ?_
        h₁ := ?_
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }⟩ : Nonempty (SSet.Homotopy _ _)).some
  · rintro L _ ⟨z, rfl⟩
    exact move_mem_beadFrameSub d H hH h2 hup _ z.1.2
  · refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun ρ => Subtype.ext ?_
    refine LabelledSimplex.ext_label rfl fun q hq _ => congrArg H (Prod.ext ?_ rfl)
    exact param_ι₀ ρ.1 q.2
  · refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun ρ => Subtype.ext ?_
    refine LabelledSimplex.ext_label rfl fun q hq _ => congrArg H (Prod.ext ?_ rfl)
    exact param_ι₁ ρ.1 q.2

/-- The upward vectors stay along crossing. -/
theorem isUpwardVector_crossing (s : I) (z : BeadFrame S) {w : TangleSpace 2 1}
    (hw : Bead.IsUpwardVector (beadFramePlanes S (oneCrossing (s, z.1), z.2)).1.2 w) :
    Bead.IsUpwardVector (beadFramePlanes S z).1.2 w := by
  let γ : C(I, PathSpace (Bead.beadPlane S)) :=
    (beadFramePlanes S).comp ((oneCrossing.comp ((ContinuousMap.id I).prodMk (.const _ z.1))).prodMk
      (.const _ z.2))
  have h0 : ∀ u, (γ u).1.2 0 = (γ 0).1.2 0 := fun u =>
    (framePlane_crossing u z.1.1).trans (framePlane_crossing 0 z.1.1).symm
  have h := Bead.isUpwardVector_of_path γ h0 s 0 hw
  have e : oneCrossing (0, z.1) = z.1 := Subtype.ext (crossing_zero z.1.1)
  change Bead.IsUpwardVector (beadFramePlanes S (oneCrossing (0, z.1), z.2)).1.2 w at h
  rwa [e] at h

/-- The upward vectors stay along sliding. -/
theorem isUpwardVector_sliding (s : I) (z : BeadFrame S) {w : TangleSpace 2 1}
    (hw : Bead.IsUpwardVector (beadFramePlanes S (oneSliding (s, z.1), z.2)).1.2 w) :
    Bead.IsUpwardVector (beadFramePlanes S z).1.2 w := by
  let γ : C(I, PathSpace (Bead.beadPlane S)) :=
    (beadFramePlanes S).comp ((oneSliding.comp ((ContinuousMap.id I).prodMk (.const _ z.1))).prodMk
      (.const _ z.2))
  have h0 : ∀ u, (γ u).1.2 0 = (γ 0).1.2 0 := fun u =>
    (framePlane_sliding u z.1.1).trans (framePlane_sliding 0 z.1.1).symm
  have h := Bead.isUpwardVector_of_path γ h0 s 0 hw
  change Bead.IsUpwardVector (beadFramePlanes S (oneSliding (0, z.1), z.2)).1.2 w at h
  rw [oneSliding_zero] at h
  exact isUpwardVector_crossing 1 z h

variable (S) in
/-- Crossing, backwards, with colours and heights kept. -/
def beadCrossing : C(I × BeadFrame S, BeadFrame S) :=
  ⟨fun p => (oneCrossing (unitInterval.symm p.1, p.2.1), p.2.2), by fun_prop⟩

variable (S) in
/-- Sliding, backwards, with colours and heights kept. -/
def beadSliding : C(I × BeadFrame S, BeadFrame S) :=
  ⟨fun p => (oneSliding (unitInterval.symm p.1, p.2.1), p.2.2), by fun_prop⟩

/-- Sliding keeps the starting plane. -/
theorem beadFramePlane_sliding (u : I) (z : BeadFrame S) :
    beadFramePlane S (beadSliding S (u, z)) = beadFramePlane S z :=
  framePlane_sliding _ z.1.1

/-- Crossing keeps the starting plane. -/
theorem beadFramePlane_crossing (u : I) (z : BeadFrame S) :
    beadFramePlane S (beadCrossing S (u, z)) = beadFramePlane S z :=
  framePlane_crossing _ z.1.1

/-- Sliding begins at the lift of the planes. -/
theorem beadSliding_zero (z : BeadFrame S) :
    beadSliding S (0, z) = beadFrameLift S (beadFramePlanes S z) := by
  refine Prod.ext ?_ rfl
  change oneSliding (unitInterval.symm 0, z.1) = oneLift (onePlanes z.1)
  rw [unitInterval.symm_zero, oneSliding_one]

/-- Sliding ends where crossing begins. -/
theorem beadSliding_one (z : BeadFrame S) : beadSliding S (1, z) = beadCrossing S (0, z) := by
  refine Prod.ext ?_ rfl
  change oneSliding (unitInterval.symm 1, z.1) = oneCrossing (unitInterval.symm 0, z.1)
  rw [unitInterval.symm_zero, unitInterval.symm_one]
  exact oneSliding_zero z.1

/-- Crossing ends at the identity. -/
theorem beadCrossing_one (z : BeadFrame S) : beadCrossing S (1, z) = z := by
  refine Prod.ext ?_ rfl
  change oneCrossing (unitInterval.symm 1, z.1) = z.1
  rw [unitInterval.symm_one]
  exact Subtype.ext (crossing_zero z.1.1)

variable (c) in
/-- Moving the labels by sliding. -/
def beadSlide (t : I) : (beadFrameSub d S c : SSet.{0}) ⟶ (beadFrameSub d S c : SSet.{0}) :=
  beadFrameMove d (beadSliding S) beadFramePlane_sliding (fun _ _ => rfl)
    (fun _ z _ hw => isUpwardVector_sliding _ z hw) t

variable (c) in
/-- Moving the labels by crossing. -/
def beadCross (t : I) : (beadFrameSub d S c : SSet.{0}) ⟶ (beadFrameSub d S c : SSet.{0}) :=
  beadFrameMove d (beadCrossing S) beadFramePlane_crossing (fun _ _ => rfl)
    (fun _ z _ hw => isUpwardVector_crossing _ z hw) t

/-- Sliding ends where crossing begins, on labelled tangles. -/
theorem beadSlide_one : beadSlide (S := S) c d 1 = beadCross c d 0 :=
  SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun ρ => by
    refine Subtype.ext ?_
    exact move_beadFrame_congr d (beadSliding S) (beadCrossing S) beadFramePlane_sliding
      beadFramePlane_crossing 1 0 beadSliding_one ρ.1

/-- Crossing ends at the identity, on labelled tangles. -/
theorem beadCross_one : beadCross (S := S) c d 1 = 𝟙 _ :=
  SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun ρ => by
    refine Subtype.ext ?_
    exact LabelledSimplex.ext_label rfl fun _ _ _ => beadCrossing_one _

/-- **Labels read as smooth families by a weak equivalence.** -/
theorem isWeakEquivalence_beadFramesToSmooth :
    HigherCat.IsWeakEquivalence (beadFramesToSmooth (S := S) (c := c) d) := by
  obtain ⟨g, hg, hgf⟩ := exists_smoothToFrames (S := S) (c := c) d
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ g ?_ (by rw [hg])
  have e0 : beadFramesToSmooth d ≫ g = beadSlide c d 0 :=
    SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun ρ => by
      refine Subtype.ext ((hgf L ρ).trans ?_)
      exact move_beadFrame_congr d _ (beadSliding S) _ beadFramePlane_sliding 0 0
        (fun z => (beadSliding_zero z).symm) ρ.1
  exact (congrArg _ e0).trans <| (mk_beadFrameSub_eq d _ _ _ _).trans <|
    (congrArg _ (beadSlide_one d)).trans <|
      (mk_beadFrameSub_eq d _ _ _ _).trans (congrArg _ (beadCross_one d))

variable (S c) in
/-- **Framed tangles with beads as smooth families with beads.** -/
def beadTangToSmooth :
    (BeadTang S c).obj d ⟶ Bead.smoothBeadFamilies S c (fun i => (d.unop i).len) :=
  beadTangToFrames d ≫ beadFramesToSmooth d

/-- **Onto the smooth families it is a weak equivalence.** -/
theorem isWeakEquivalence_beadTangToSmooth [DiscreteTopology S] :
    HigherCat.IsWeakEquivalence (beadTangToSmooth S c d) :=
  (isWeakEquivalence_beadTangToFrames d).comp (isWeakEquivalence_beadFramesToSmooth d)

variable (S c) in
/-- **The natural map of framed tangles with beads to the model of tangles with beads.** -/
def beadTangToModel : BeadTang S c ⟶ (Bead.beadModel S c).diagram where
  app d := beadTangToSmooth S c d ≫ Bead.smoothBeadRestrict S c d
  naturality d d' g := SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun a =>
    Subtype.ext <| funext fun s => by
      let b : BeadLabelled S c (fun i => (d.unop i).len) L.unop.len := a
      change simplexMembers (toPlanes (b.reindex fun i => (g.unop i).toOrderHom).beadLabel)
        (stdToExt s) = _
      rw [BeadLabelled.beadLabel_reindex]
      exact congrFun (simplexMembers_reindex (fun i => (g.unop i).toOrderHom)
        (toPlanes b.beadLabel)) (stdToExt s)

end Comparison

end HigherFusion

end
