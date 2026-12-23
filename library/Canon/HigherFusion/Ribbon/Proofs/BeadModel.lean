import Canon.TangleGeneral.Continuous.Proofs.Marked.CutModel
import Canon.TangleGeneral.Excision.Proofs.SmallBase
import Canon.TangleGeneral.Labels.Proofs.Framed

/-!
# Tangles with beads as a model that may be cut

A height on a tangle in space passes the middles `j + 1/2` of the gaps of a target grid upwards:
these points are the crossings, or beads.  A member with beads is a tangle labelled by a colour
and a height, with, in the heights of the ambient space, a circle over each bead.  The times are
constant on a circle, so no cut through a bead is regular: new intervals give a family exactly
when they avoid the beads, and the members form a cut model with the regridding of labels.

## Main definitions

* `HigherFusion.Bead.IsUpwardVector`, `IsUpright`: directions and upright labels.
* `HigherFusion.Bead.IsPassingUp`: heights that pass the middles upwards.
* `HigherFusion.Bead.beadBase`: the member with its circles.
* `HigherFusion.Bead.beadModel S c`: the cut model.
* `HigherFusion.Bead.uprightBeadModel S c`: that of the members upright at their beads, with its
  subdiagrams `unbeadedSub`, `uprightSub` and its inclusion `uprightBeadModelι` in all families.
-/

open CategoryTheory Set Filter Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Labels (PathSpace regridLabels labelModel)
open scoped Topology unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion.Bead

/-- A colour and a height, with the base plane over them. -/
abbrev beadPlane (S : Type) [TopologicalSpace S] : C(S × ℝ, Plane 2 1) :=
  ContinuousMap.const (S × ℝ) (basePoint 0 2 1)

variable {S : Type} [TopologicalSpace S] {K K' : Fin (2 + 1) → ℕ} {c : ℕ}

/-- The middle of one of `c` gaps. -/
def IsMiddle (c : ℕ) (x : ℝ) : Prop :=
  ∃ j : ℕ, j < c ∧ x = j + 1 / 2

/-- The unit vector of the last direction. -/
def verticalVector : EuclideanSpace ℝ (Fin 0 ⊕ Fin (2 + 1)) :=
  EuclideanSpace.single (.inr 2) 1

/-- A vector is upward for a path of planes to the base plane when it moves, without vanishing and
normal to the planes, to the vertical vector. -/
def IsUpwardVector (γ : PlanePath 2 1) (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (2 + 1))) : Prop :=
  ∃ u : C(I, EuclideanSpace ℝ (Fin 0 ⊕ Fin (2 + 1))),
    (∀ τ, u τ ≠ 0 ∧ (γ τ).1 (u τ) = 0) ∧ u 0 = v ∧ u 1 = verticalVector

/-- A label is upright when none of the planes of its path contains the vertical vector. -/
def IsUpright (z : PathSpace (beadPlane S)) : Prop :=
  ∀ τ, (z.1.2 τ).1 verticalVector ≠ verticalVector

/-- The height passes every middle upwards: near a point at a middle it is below it behind the
point and above it in front, along the upward direction. -/
def IsPassingUp (c : ℕ) (μ : TangMember (beadPlane S) K) : Prop :=
  ∀ e z, μ.label e = some z → IsMiddle c z.1.1.2 → ∀ v, IsUpwardVector z.1.2 v →
    ∀ᶠ e' in 𝓝[μ.base.union] e, ∀ z', μ.label e' = some z' →
      (inner ℝ (toEuclid (2 + 1) (e' - e)) v < 0 → z'.1.1.2 < z.1.1.2) ∧
        (0 < inner ℝ (toEuclid (2 + 1) (e' - e)) v → z.1.1.2 < z'.1.1.2)

/-- The member is upright at its beads. -/
def IsUprightAtBeads (c : ℕ) (μ : TangMember (beadPlane S) K) : Prop :=
  ∀ e z, μ.label e = some z → IsMiddle c z.1.1.2 → IsUpright z

/-- The member has no beads. -/
def IsUnbeaded (c : ℕ) (μ : TangMember (beadPlane S) K) : Prop :=
  ∀ e z, μ.label e = some z → ¬ IsMiddle c z.1.1.2

/-- All labels of the member are upright. -/
def IsUprightMember (μ : TangMember (beadPlane S) K) : Prop :=
  ∀ e z, μ.label e = some z → IsUpright z

/-- The circle in the first two heights over all times. -/
def beadCircle : Set (Canon.Bordism.Ambient (2 + 1)) :=
  {e | (e.1 0 - 2) ^ 2 + e.1 1 ^ 2 = 1 ∧ ∀ j, 2 ≤ j → e.1 j = 0}

/-- The circle is away from height zero. -/
theorem fst_ne_zero_of_mem_beadCircle {e : Canon.Bordism.Ambient (2 + 1)} (h : e ∈ beadCircle) :
    e.1 ≠ 0 := by
  intro h0
  have := h.1
  simp [h0] at this
  norm_num at this

/-- The circles over the beads of a member. -/
def beadRings (c : ℕ) (μ : TangMember (beadPlane S) K) : Set (Canon.Bordism.Ambient (2 + 1)) :=
  {e | e ∈ beadCircle ∧ ∃ z, μ.label (0, e.2) = some z ∧ IsMiddle c z.1.1.2}

/-- The member with a circle over each of its beads. -/
def beadBase (c : ℕ) (μ : TangMember (beadPlane S) K) : FamilyMember (2 + 1) 1 K :=
  ⟨μ.base.lo, μ.base.hi, fun β ↦ μ.base.part β ∪ beadRings c μ⟩

/-- New intervals keep the beads inside them. -/
theorem beadBase_regridLabels (lo hi : ∀ i, Fin (K' i + 1) → ℝ)
    (μ : TangMember (beadPlane S) K) :
    beadBase c (regridLabels lo hi μ) = regridMember lo hi (beadBase c μ) := by
  refine FamilyMember.ext rfl rfl (funext fun β ↦ Set.ext fun e ↦ ?_)
  change e ∈ μ.base.part β ∩ timesInside lo hi ∪ beadRings c (regridLabels lo hi μ) ↔
    e ∈ (μ.base.part β ∪ beadRings c μ) ∩ timesInside lo hi
  have hin : ((0, e.2) : Canon.Bordism.Ambient (2 + 1)) ∈ timesInside lo hi ↔
      e ∈ timesInside lo hi := Iff.rfl
  constructor
  · rintro (⟨hp, he⟩ | ⟨hc, z, hz, hm⟩)
    · exact ⟨Or.inl hp, he⟩
    · by_cases he : e ∈ timesInside lo hi
      · rw [TangleGeneral.Labels.label_regridLabels_of_mem μ (hin.2 he)] at hz
        exact ⟨Or.inr ⟨hc, z, hz, hm⟩, he⟩
      · rw [TangleGeneral.Labels.label_regridLabels_of_notMem μ (mt hin.1 he)] at hz
        exact (Option.some_ne_none z hz.symm).elim
  · rintro ⟨hp | ⟨hc, z, hz, hm⟩, he⟩
    · exact Or.inl ⟨hp, he⟩
    · exact Or.inr ⟨hc, z,
        (TangleGeneral.Labels.label_regridLabels_of_mem μ (hin.2 he)).trans hz, hm⟩

/-- A label of a member with new intervals is one of the member, inside them. -/
theorem of_label_regridLabels {lo hi : ∀ i, Fin (K' i + 1) → ℝ}
    {μ : TangMember (beadPlane S) K} {e : Canon.Bordism.Ambient (2 + 1)}
    {z : PathSpace (beadPlane S)} (h : (regridLabels lo hi μ).label e = some z) :
    e ∈ timesInside lo hi ∧ μ.label e = some z := by
  by_cases he : e ∈ timesInside lo hi
  · exact ⟨he, (TangleGeneral.Labels.label_regridLabels_of_mem μ he).symm.trans h⟩
  · rw [TangleGeneral.Labels.label_regridLabels_of_notMem μ he] at h
    exact (Option.some_ne_none z h.symm).elim

/-- New intervals keep the passing upwards. -/
theorem IsPassingUp.regrid {μ : TangMember (beadPlane S) K} (h : IsPassingUp c μ)
    (lo hi : ∀ i, Fin (K' i + 1) → ℝ) : IsPassingUp c (regridLabels lo hi μ) := by
  intro e z hz hm v hv
  have hs : (regridLabels lo hi μ).base.union ⊆ μ.base.union := by
    change (regridMember lo hi μ.base).union ⊆ _
    rw [TangleGeneral.Labels.union_regridMember]
    exact inter_subset_left
  filter_upwards [(h e z (of_label_regridLabels hz).2 hm v hv).filter_mono (nhdsWithin_mono e hs)]
    with e' he' z' hz'
  exact he' z' (of_label_regridLabels hz').2

/-- New intervals keep uprightness at the beads. -/
theorem IsUprightAtBeads.regrid {μ : TangMember (beadPlane S) K} (h : IsUprightAtBeads c μ)
    (lo hi : ∀ i, Fin (K' i + 1) → ℝ) : IsUprightAtBeads c (regridLabels lo hi μ) :=
  fun e z hz ↦ h e z (of_label_regridLabels hz).2

/-- New intervals keep a member without beads. -/
theorem IsUnbeaded.regrid {μ : TangMember (beadPlane S) K} (h : IsUnbeaded c μ)
    (lo hi : ∀ i, Fin (K' i + 1) → ℝ) : IsUnbeaded c (regridLabels lo hi μ) :=
  fun e z hz ↦ h e z (of_label_regridLabels hz).2

/-- New intervals keep an upright member. -/
theorem IsUprightMember.regrid {μ : TangMember (beadPlane S) K} (h : IsUprightMember μ)
    (lo hi : ∀ i, Fin (K' i + 1) → ℝ) : IsUprightMember (regridLabels lo hi μ) :=
  fun e z hz ↦ h e z (of_label_regridLabels hz).2

/-- A continuous family of tangles with beads: labelled tangles with heights passing the middles
upwards which with the circles over the beads form a family of members. -/
structure IsBeadFamily (c : ℕ) {P : Type} [TopologicalSpace P]
    (v : P → TangMember (beadPlane S) K) : Prop where
  isTangFamily : IsTangFamily v
  passingUp : ∀ s, IsPassingUp c (v s)
  isMemberFamily : IsMemberFamily 1 fun s ↦ beadBase c (v s)

/-- The part without heights of a family in a box is one. -/
theorem isMemberFamily_setOf_fst_eq_zero {P : Type} [TopologicalSpace P]
    {b b' : P → FamilyMember (2 + 1) 1 K} (hb : IsMemberFamily 1 b)
    (hlo : ∀ s, (b' s).lo = (b s).lo) (hhi : ∀ s, (b' s).hi = (b s).hi)
    (hsep : ∀ s β, ∀ e ∈ (b s).part β, e.1 = 0 ∨ e ∈ beadCircle)
    (hpart : ∀ s β, (b' s).part β = {e ∈ (b s).part β | e.1 = 0}) : IsMemberFamily 1 b' := by
  obtain ⟨F, rfl⟩ := hb
  refine ⟨⟨F.grid, fun β ↦ {p ∈ F.part β | p.1.1 = 0}, fun β ↦ ?_,
    fun β γ h ↦ (F.disjoint h).mono (fun p hp ↦ hp.1) fun p hp ↦ hp.1⟩,
    funext fun s ↦ ?_⟩
  swap
  · exact FamilyMember.ext (hlo s).symm (hhi s).symm (funext fun β ↦ (hpart s β).symm)
  obtain ⟨N, hN⟩ := F.isFamily β
  let V : Set (Canon.Bordism.Ambient (2 + 1) × P) :=
    {p | (p.1.1 0 - 2) ^ 2 + p.1.1 1 ^ 2 ≠ 1}
  have hV : IsOpen V := isOpen_ne_fun (by fun_prop) continuous_const
  have hkey : ∀ p ∈ F.part β, p ∈ V ↔ p.1.1 = 0 := fun p hp ↦ by
    rcases hsep p.2 β p.1 hp with h | h
    · exact ⟨fun _ ↦ h, fun h' ↦ by change _ ≠ _; simp [h']; norm_num⟩
    · exact ⟨fun h' ↦ absurd h.1 h', fun h' ↦ absurd h' (fst_ne_zero_of_mem_beadCircle h)⟩
  have heq : {p ∈ F.part β | p.1.1 = 0} = F.part β ∩ V :=
    Set.ext fun p ↦ ⟨fun h ↦ ⟨h.1, (hkey p h.1).2 h.2⟩, fun h ↦ ⟨h.1, (hkey p h.1).1 h.2⟩⟩
  refine ⟨N, ⟨fun p hp ↦ hN.mem_box p hp.1, fun p hp ↦ hN.eq_zero p hp.1, ?_,
    fun p hp hb ↦ ⟨hN.isClosed p (closure_mono (fun q hq ↦ hq.1) hp) hb, ?_⟩,
    hN.bounded.subset (image_mono fun q hq ↦ hq.1), fun p hp i j hj ↦ ?_⟩⟩
  · rw [heq]
    exact IsFibrewiseSubmanifold.of_local fun q hq ↦ ⟨_, paramIncl N ⁻¹' V,
      hN.isFibrewiseSubmanifold, hq.1, hV.preimage (continuous_paramIncl N), hq.2,
      fun q' hq' ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hq'⟩⟩⟩
  · exact (isClosed_eq (continuous_fst.comp continuous_fst) continuous_const).closure_subset_iff.2
      (fun q hq ↦ hq.2) hp
  · have h := hN.submersive p hp.1 i j hj
    have hVp : IsOpen {e : Canon.Bordism.Ambient (2 + 1) | (e, p.2) ∈ V} :=
      hV.preimage (continuous_id.prodMk continuous_const)
    rw [show paramTangent {q ∈ F.part β | q.1.1 = 0} p = paramTangent (F.part β) p from ?_]
    · exact h
    · rw [paramTangent, paramTangent, show {e : Canon.Bordism.Ambient (2 + 1) |
          (e, p.2) ∈ {q ∈ F.part β | q.1.1 = 0}} = {e | (e, p.2) ∈ F.part β} ∩
            {e | (e, p.2) ∈ V} by rw [heq]; rfl,
        tangentConeAt_inter_nhds (hVp.mem_nhds ((hkey p hp.1).2 hp.2))]

/-- **The cut model of tangles with beads.** -/
def beadModel (S : Type) [TopologicalSpace S] (c : ℕ) : CutModel 1 (2 + 1) where
  Member K := TangMember (beadPlane S) K
  base μ := beadBase c μ
  IsFamily v := IsBeadFamily c v
  isMemberFamily h := h.isMemberFamily
  isFamily_comp h φ := ⟨h.isTangFamily.comp φ, fun s ↦ h.passingUp (φ s),
    h.isMemberFamily.comp φ⟩
  regrid := regridLabels
  base_regrid := beadBase_regridLabels
  regrid_regrid := (labelModel (beadPlane S)).regrid_regrid
  regrid_self h := (labelModel (beadPlane S)).regrid_self h.isTangFamily
  isFamily_regrid {K K'} {P} _ {v} {lo hi} hv hb := by
    have hb' : IsMemberFamily 1 fun s ↦ beadBase c (regridLabels (lo s) (hi s) (v s)) := by
      simpa only [beadBase_regridLabels] using hb
    refine ⟨(labelModel (beadPlane S)).isFamily_regrid hv.isTangFamily ?_,
      fun s ↦ (hv.passingUp s).regrid _ _, hb'⟩
    have h0 : ∀ s β, ∀ e ∈ (v s).base.part β, e.1 = 0 := fun s β e he ↦
      hv.isTangFamily.fst_eq_zero s e (mem_iUnion.2 ⟨β, he⟩)
    refine isMemberFamily_setOf_fst_eq_zero hb (fun _ ↦ rfl) (fun _ ↦ rfl) ?_ fun s β ↦ ?_
    · exact fun s β e he ↦ he.1.imp (h0 s β e) And.left
    · refine Set.ext fun e ↦ ⟨fun he ↦ ⟨⟨Or.inl he.1, he.2⟩, h0 s β e he.1⟩, ?_⟩
      rintro ⟨⟨he | he, hin⟩, h0'⟩
      · exact ⟨he, hin⟩
      · exact (fst_ne_zero_of_mem_beadCircle he.1 h0').elim

/-- The cut model of the tangles with beads that are upright at their beads. -/
def uprightBeadModel (S : Type) [TopologicalSpace S] (c : ℕ) : CutModel 1 (2 + 1) :=
  (beadModel S c).subModel (fun μ ↦ IsUprightAtBeads c μ) fun lo hi _ h ↦ h.regrid lo hi

/-- The families upright at their beads among all families with beads. -/
def uprightBeadModelι (S : Type) [TopologicalSpace S] (c : ℕ) :
    (uprightBeadModel S c).diagram ⟶ (beadModel S c).diagram where
  app _ :=
    { app := fun _ ↦ ↾fun v ↦ ⟨v.1, v.2.1⟩
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- The families without beads. -/
def unbeadedSub (S : Type) [TopologicalSpace S] (c : ℕ) :
    TangleGeneral.Local.Sub (uprightBeadModel S c).diagram :=
  (uprightBeadModel S c).memberSub (fun μ ↦ IsUnbeaded c μ) fun lo hi _ h ↦ h.regrid lo hi

/-- The upright families. -/
def uprightSub (S : Type) [TopologicalSpace S] (c : ℕ) :
    TangleGeneral.Local.Sub (uprightBeadModel S c).diagram :=
  (uprightBeadModel S c).memberSub (fun μ ↦ IsUprightMember μ) fun lo hi _ h ↦ h.regrid lo hi

end HigherFusion.Bead

end
