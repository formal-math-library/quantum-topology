import Canon.HigherFusion.Ribbon.Proofs.Bead.StrandChains
import Canon.HigherFusion.Ribbon.Proofs.Bead.StrandValues
import Canon.HigherFusion.Ribbon.Proofs.BeadUnbeaded

/-!
# Upright families without beads see what families without beads see

The labelled point with a colour and the integer of a zone is a vertical line without beads, and
its configuration is the standard strand of that colour and zone.  Evaluation at these strands is
a weak equivalence, so transformations out of the families without beads restrict by weak
equivalences to those out of the upright ones.

## Main results

* `HigherFusion.Bead.toZoneColours_unbeadedPoint`: the configuration of the point.
* `HigherFusion.Bead.isWeakEquivalence_precomp_inter_uprightSub`.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite Set
open HigherCat HigherBord HigherTangle
open TangleGeneral TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Labels (PathSpace pathStart mapPoint)
open TangleGeneral.Local (Sub)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion.Bead

section Member

variable {k n l : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  (u : C(ExtSimplex l, PathSpace π)) (hu : ∀ s, pathStart π (u s) = basePoint 0 k n)
  (K : Fin (k + n) → ℕ)

/-- The member of a family of labelled standard points. -/
abbrev standardPointMember (s : ExtSimplex l) : TangMember π K :=
  simplexMembers (TangleGeneral.Labels.LabelledSimplex.pointFamily (pathStart π) u hu K) s

variable {u hu K}

/-- Its points: those with vanishing normal times inside the standard box. -/
theorem mem_union_standardPointMember {s : ExtSimplex l} {e : Canon.Bordism.Ambient (k + n)} :
    e ∈ (standardPointMember u hu K s).base.union ↔ e.1 = 0 ∧
      (∀ b : Fin k, e.2 (Fin.castAdd n b) = 0) ∧
      e ∈ timesInside (standardPointMember u hu K s).base.lo
        (standardPointMember u hu K s).base.hi :=
  mem_union_stableTuple.trans <| and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨Subsingleton.elim _ _, h.1, h.2⟩⟩

/-- Its labels. -/
theorem label_standardPointMember {s : ExtSimplex l} {e : Canon.Bordism.Ambient (k + n)}
    (h : e ∈ (standardPointMember u hu K s).base.union) :
    (standardPointMember u hu K s).label e = some (u s) :=
  label_simplexMembers_of_mem _ h

end Member

variable (S : Type) [TopologicalSpace S] (c : ℕ)

/-- The label of a colour and the integer of a zone. -/
abbrev zoneLabel (p : S × Fin (c + 1)) : PathSpace (beadPlane S) :=
  verticalLabel (p.1, ((p.2 : ℕ) : ℝ))

/-- Its labelled point without beads. -/
abbrev zonePoint (p : S × Fin (c + 1)) :
    ((unbeadedSub S c).toDiagram.obj (op (cellIndex (2 + 1) 2))) _⦋0⦌ :=
  unbeadedPoint (zoneLabel S c p) rfl fun h ↦
    not_isMiddle_of_mem_beadZone (natCast_mem_beadZone c p.2) h

variable {S c}

/-- The point is a vertical line without beads. -/
theorem mem_zonePoint (p : S × Fin (c + 1)) :
    (Sub.inter (unbeadedSub S c) (verticalSub S c)).Mem (zonePoint S c p).1 := by
  refine ⟨(zonePoint S c p).2, fun s e z hz ↦ ?_⟩
  by_cases he : e ∈ ((zonePoint S c p).1.1 s).base.union
  · rw [show ((zonePoint S c p).1.1 s).label e = some (zoneLabel S c p) from
      label_simplexMembers_of_mem _ he] at hz
    obtain rfl := Option.some_injective _ hz
    rfl
  · rw [show ((zonePoint S c p).1.1 s).label e = none from
      label_simplexMembers_of_notMem _ he] at hz
    cases hz

variable [DiscreteTopology S]

omit [DiscreteTopology S] in
/-- The configuration of a standard vertical line at the integer of a zone is a standard point
with that colour and zone. -/
theorem chainMember_standardPointMember (p : S × Fin (c + 1)) {K : Fin (2 + 1) → ℕ}
    {u₃ : C(ExtSimplex 0, PathSpace (beadPlane S))}
    {hu₃ : ∀ s, pathStart (beadPlane S) (u₃ s) = basePoint 0 2 1}
    {u₂ : C(ExtSimplex 0, PathSpace (chainPlane (S × Fin (c + 1)) 0 (SimplexCategory.mk (K 2))))}
    {hu₂ : ∀ s, pathStart (chainPlane (S × Fin (c + 1)) 0 (SimplexCategory.mk (K 2))) (u₂ s) =
      basePoint 0 2 0} (s : ExtSimplex 0) (h₃ : u₃ s = zoneLabel S c p)
    (h₂ : (u₂ s).1.1.1 = p) :
    mapPoint (π := chainPlane (S × Fin (c + 1)) 0 (SimplexCategory.mk (K 2)))
      (zoneColour S c (SimplexCategory.mk (K 2))) (fun _ ↦ rfl)
        (chainMember c (standardPointMember u₃ hu₃ K s)) =
      standardPointMember u₂ hu₂ (baseLengths K) s := by
  set μ := standardPointMember u₃ hu₃ K s
  set ν := standardPointMember u₂ hu₂ (baseLengths K) s
  have hlast : ∀ j, μ.base.lo 2 j < μ.base.hi 2 j := fun j ↦ (standardIntervals (K 2) 0).lt j s
  have hmid : lastMiddle μ ∈ Ioo (μ.base.lo 2 0) (μ.base.hi 2 (Fin.last _)) := by
    have h : μ.base.lo 2 0 < μ.base.hi 2 (Fin.last _) := (hlast 0).trans_le
      ((standardIntervals (K 2) 0).b_mono 0 (Fin.last _)
      (Fin.zero_le _) s)
    change (μ.base.lo 2 0 + μ.base.hi 2 (Fin.last _)) / 2 ∈ _
    constructor <;> linarith
  have hline : ∀ e t, t ∈ Ioo (μ.base.lo 2 0) (μ.base.hi 2 (Fin.last _)) →
      (linePoint e t ∈ μ.base.union ↔ e ∈ ν.base.union) := fun e t ht ↦ by
    rw [mem_union_standardPointMember, mem_union_standardPointMember]
    refine and_congr Iff.rfl (and_congr (forall_congr' fun b ↦ ?_) ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩)
    · exact iff_of_eq (congrArg (· = 0) (linePoint_castSucc e t b))
    · have := h i.castSucc
      rw [linePoint_castSucc] at this
      exact this
    · refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · change (linePoint e t).2 2 ∈ _
        rw [linePoint_last]
        exact ht
      · rw [linePoint_castSucc]
        exact h i
  refine TangMember.ext (FamilyMember.ext rfl rfl (funext fun β ↦ Set.ext fun e ↦ ?_))
    (funext fun e ↦ ?_)
  · rw [Subsingleton.elim β 0, ← TangleGeneral.Labels.union_eq_part ν.base]
    exact hline e _ hmid
  by_cases he : e ∈ ν.base.union
  · have hall : ∀ t ∈ Ioo (μ.base.lo 2 0) (μ.base.hi 2 (Fin.last _)),
        μ.label (linePoint e t) = some (zoneLabel S c p) := fun t ht ↦
      (label_standardPointMember ((hline e t ht).2 he)).trans (congrArg some h₃)
    have hzones : lineZones c μ e = fun _ ↦ p.2 := funext fun j ↦ by
      rw [lineZones, lineHeight, hall _ (midpoint_mem_Ioo hlast
        (fun a b h ↦ (standardIntervals (K 2) 0).a_mono a b h s)
        (fun a b h ↦ (standardIntervals (K 2) 0).b_mono a b h s) j), Option.elim_some]
      exact zoneOf_of_mem_beadZone (natCast_mem_beadZone c p.2)
    refine Eq.trans ?_ (label_standardPointMember he).symm
    change ((chainMember c μ).label e).map _ = _
    simp only [chainMember, if_pos ((hline e _ hmid).2 he), hall _ hmid, Option.bind_some]
    rw [dif_pos (hzones ▸ monotone_const), Option.map_some]
    refine congrArg some (chainPlane_label_ext (Prod.ext ?_
      (Subtype.ext (funext fun _ ↦ (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm))))
    refine Eq.trans ?_ h₂.symm
    exact Prod.ext rfl (congrFun hzones 0)
  · refine (show ((chainMember c μ).label e).map _ = none from ?_).trans
      (label_simplexMembers_of_notMem _ he).symm
    simp only [chainMember, if_neg (mt (hline e _ hmid).1 he), Option.map_none]

omit [DiscreteTopology S] in
/-- The strand carried to the index of a cell is the standard point. -/
theorem map_strandPoint (q : S × Fin (c + 1)) {J : Fin (2 + 1) → SimplexCategory}
    (f : J ⟶ colourIndex ⦋0⦌) :
    ((chainColoured (S × Fin (c + 1)) 0).map f.op).app (op ⦋0⦌)
        (strandPoint (S × Fin (c + 1)) 0 q) =
      pointAt (Z := J 2) (L := op ⦋0⦌) (S × Fin (c + 1)) 0
        ((initFunctor 2).map f ≫ colourPlace 0)
        ((strandColour (S × Fin (c + 1)) 0 (f 2 ≫ 𝟙 _)).comp (colourVertex q)) := by
  rw [chainColoured_map]
  exact chainMap_strandApp (L := op ⦋0⦌) (S × Fin (c + 1)) 0 _ _ (colourPlace 0) (𝟙 _)
    (colourVertex q)

omit [DiscreteTopology S] in
/-- The point is the standard member with its label. -/
theorem zonePoint_apply (p : S × Fin (c + 1)) (s : Canon.TopologicalSimplex 0) :
    (zonePoint S c p).1.1 s = standardPointMember (π := beadPlane S)
      (ContinuousMap.const _ (zoneLabel S c p)) (fun _ ↦ rfl)
        (fun i ↦ (cellIndex (2 + 1) 2 i).len) (stdToExt s) :=
  rfl

/-- A point at the index of a cell is the standard member with its label. -/
theorem pointAt_id_apply {T : Type} [TopologicalSpace T] {Z : SimplexCategory}
    (u : C(ExtSimplex 0, PathSpace (chainPlane T 0 Z))) (s : Canon.TopologicalSimplex 0) :
    (pointAt (L := op ⦋0⦌) T 0 (𝟙 (cellIndex (2 + 0) 2)) u).1 s =
      standardPointMember u (fun _ ↦ (DimensionZero.subsingleton_normalPlanes 2).elim _ _)
        (fun i ↦ (cellIndex (2 + 0) 2 i).len) (stdToExt s) :=
  congrArg (fun σ ↦ simplexMembers σ (stdToExt s))
    (TangleGeneral.Labels.LabelledSimplex.reindex_id _)

/-- **The configuration of the point is the standard strand.** -/
theorem toZoneColours_unbeadedPoint (p : S × Fin (c + 1))
    (f : cellIndex (2 + 1) 2 ⟶ colourIndex ⦋0⦌)
    (hf : (initFunctor 2).map f ≫ colourPlace 0 = 𝟙 _) :
    ((toZoneColours S c).app (op (cellIndex (2 + 1) 2))).app (op ⦋0⦌)
        ⟨(zonePoint S c p).1, mem_zonePoint p⟩ =
      ((chainColoured (S × Fin (c + 1)) 0).map f.op).app (op ⦋0⦌)
        (strandPoint (S × Fin (c + 1)) 0 p) := by
  rw [map_strandPoint, hf]
  refine Subtype.ext (funext fun s ↦ ?_)
  change mapPoint (π := chainPlane (S × Fin (c + 1)) 0 (cellIndex (2 + 1) 2 2))
    (zoneColour S c (cellIndex (2 + 1) 2 2)) (fun _ ↦ rfl)
      (chainMember c ((zonePoint S c p).1.1 s)) = _
  rw [zonePoint_apply]
  refine (chainMember_standardPointMember p (K := fun i ↦ (cellIndex (2 + 1) 2 i).len)
    (u₂ := (strandColour (S × Fin (c + 1)) 0 (f 2 ≫ 𝟙 _)).comp (colourVertex p))
    (hu₂ := fun _ ↦ (DimensionZero.subsingleton_normalPlanes 2).elim _ _)
    (stdToExt s) rfl rfl).trans ?_
  exact (pointAt_id_apply _ s).symm

omit [TopologicalSpace S] [DiscreteTopology S] in
/-- Evaluations at points carried along an equality of indices. -/
theorem isWeakEquivalence_pi_lift_evalAt_eqToHom {D : Type} [Category D] {F G : D ⥤ SSet.{0}}
    {ι : Type} {d d' : D} (e : d = d') (x : ι → (F.obj d) _⦋0⦌)
    (h : IsWeakEquivalence (Pi.lift fun p ↦ coherentNat.evalAt (F := F) (G := G) d (x p))) :
    IsWeakEquivalence (Pi.lift fun p ↦ coherentNat.evalAt (F := F) (G := G) d'
      ((F.map (eqToHom e)).app (op ⦋0⦌) (x p))) := by
  subst e
  simpa using h

variable (S c) [Finite S] {Y : NUpleSimplicialSpace.{0} 3}

/-- **Transformations out of the families without beads into a rigid braided category restrict by
weak equivalences to those out of the upright ones.** -/
theorem isWeakEquivalence_precomp_inter_uprightSub (hY : IsKMonoidal 2 0 Y) (hA : HasAdjoints Y) :
    IsWeakEquivalence (coherentNat.precomp (Sub.homOfLE
      (fun _ _ _ h ↦ h.1 : Sub.inter (unbeadedSub S c) (uprightSub S c) ≤ unbeadedSub S c)) Y) := by
  have hK : ∀ d, SSet.KanComplex (Y.obj d) := fun d ↦ hY.1.1.kanComplex_level d
  let R := Sub.inter (unbeadedSub S c) (verticalSub S c)
  have hR : R ≤ unbeadedSub S c := fun _ _ _ h ↦ h.1
  have e : (colourIndex ⦋0⦌ : Fin (2 + 1) → SimplexCategory) = cellIndex (2 + 1) 2 :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hpts : IsWeakEquivalence (Pi.lift fun p : S × Fin (c + 1) ↦ coherentNat.evalAt
      (F := R.toDiagram) (G := Y) (op (cellIndex (2 + 1) 2))
      ⟨(zonePoint S c p).1, mem_zonePoint p⟩) := by
    refine ((Bridge.isWeakEquivalence_precomp
      (fun d ↦ isWeakEquivalence_toZoneColours S c d) hK).of_comp_left ?_)
    refine (congrArg IsWeakEquivalence ?_).mp (isWeakEquivalence_pi_lift_evalAt_eqToHom
      (congrArg op e) (strandPoint (S × Fin (c + 1)) 0)
      (isWeakEquivalence_pi_lift_evalAt_strandPoint (S × Fin (c + 1)) 0 hY.1.1
        (hY.2 1 rfl)))
    refine Limits.Pi.hom_ext _ _ fun p ↦ ?_
    rw [Category.assoc, Pi.lift_π, Pi.lift_π]
    refine Eq.trans (congrArg (coherentNat.evalAt _) ?_)
      (coherentNat.precomp_evalAt (toZoneColours S c) _ _).symm
    rw [toZoneColours_unbeadedPoint p (eqToHom e.symm) (funext fun i ↦ ?_),
      ← eqToHom_op]
    change ((initFunctor 2).map (eqToHom e.symm)) i ≫ colourPlace 0 i = 𝟙 _
    rw [eqToHom_map, Functor.eqToHom_proj, colourPlace]
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)
  have hAV : IsWeakEquivalence (coherentNat.precomp (Sub.homOfLE hR) Y) :=
    isWeakEquivalence_precomp_unbeaded_of_points hY hA hR (zoneLabel S c) (fun _ ↦ rfl)
      (fun p ↦ ⟨rfl, natCast_mem_beadZone c p.2⟩) (fun p ↦ mem_zonePoint p) hpts
  refine IsWeakEquivalence.of_comp_right (Bridge.isWeakEquivalence_precomp
    (fun d ↦ isWeakEquivalence_inter_verticalSub_le_inter_uprightSub S c d) hK) ?_
  rwa [← coherentNat.precomp_comp]

end HigherFusion.Bead

end
