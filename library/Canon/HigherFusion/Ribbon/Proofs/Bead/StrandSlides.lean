import Canon.HigherFusion.Ribbon.Proofs.Bead.StrandFamilies
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Sliding along strands

In a family of labelled curves whose paths all start upright the curves are graphs over the last
time, and they are kept inside the box by the intervals of the first two directions.  So over a
contractible space of parameters they cover the open interval of last times trivially: each point
can be slid along its strand to every last time, continuously.

## Main definitions

* `HigherFusion.Bead.lastTimes v`: the last times of the boxes over the parameters.
* `HigherFusion.Bead.IsStrandSlide v T`: sliding along strands.

## Main results

* `HigherFusion.Bead.notMem_Icc_of_ne_last`: no strand meets an interval of the first directions.
* `HigherFusion.Bead.exists_strandSlide`: strands can be slid along.
-/

open Set Filter Canon.Bordism HigherBord HigherTangle
open CobordismLow (totalSet)
open TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion.Bead

variable {P : Type} [TopologicalSpace P] {X : Type} [TopologicalSpace X] {π : C(X, Plane 2 1)}
  {K : Fin (2 + 1) → ℕ}

/-- All paths of the members start upright. -/
def StartsUpright (v : P → TangMember π K) : Prop :=
  ∀ s e z, (v s).label e = some z → (z.1.2 0).1 verticalVector ≠ verticalVector

/-- The last times of the boxes of a function to members, over the parameters. -/
def lastTimes (v : P → TangMember π K) : Set (ℝ × P) :=
  {q | q.1 ∈ Ioo ((v q.2).base.lo 2 0) ((v q.2).base.hi 2 (Fin.last _))}

/-- Sliding along strands: from each point to the point with any last time on its strand. -/
structure IsStrandSlide (v : P → TangMember π K)
    (T : Canon.Bordism.Ambient (2 + 1) × P → ℝ → Canon.Bordism.Ambient (2 + 1)) : Prop where
  continuousOn : ContinuousOn
    (fun a : (Canon.Bordism.Ambient (2 + 1) × P) × ℝ ↦ T a.1 a.2)
    {a | a.1 ∈ totalSet (fun s ↦ (v s).base) ∧ (a.2, a.1.2) ∈ lastTimes v}
  mem : ∀ p ∈ totalSet (fun s ↦ (v s).base), ∀ t, (t, p.2) ∈ lastTimes v →
    (T p t, p.2) ∈ totalSet (fun s ↦ (v s).base) ∧ (T p t).2 2 = t
  self : ∀ p ∈ totalSet (fun s ↦ (v s).base), T p (p.1.2 2) = p.1
  trans : ∀ p ∈ totalSet (fun s ↦ (v s).base), ∀ t, (t, p.2) ∈ lastTimes v → ∀ t',
    (t', p.2) ∈ lastTimes v → T (T p t, p.2) t' = T p t'

variable {v : P → TangMember π K}

/-- The points of a family have their last times in the boxes. -/
theorem mem_lastTimes (hv : IsTangFamily v) {p : Canon.Bordism.Ambient (2 + 1) × P}
    (hp : p ∈ totalSet fun s ↦ (v s).base) : (p.1.2 2, p.2) ∈ lastTimes v := by
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  have h := (isParamFamilyIn_part G hG hv).mem_box p ((Set.ext_iff.1
    (fibre_part_eq_union G hG p.2) p.1).2 hp) 2
  have hs : G.member p.2 = (v p.2).base := congrFun hG p.2
  change p.1.2 2 ∈ Ioo ((v p.2).base.lo 2 0) ((v p.2).base.hi 2 (Fin.last _))
  rw [← hs]
  exact h

/-- The last times form an open set. -/
theorem isOpen_lastTimes (hv : IsTangFamily v) : IsOpen (lastTimes v) := by
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  simp only [lastTimes, ← congrFun hG, ParamFamily.member, mem_Ioo, ofPred_and]
  exact (isOpen_lt ((G.grid.lo 2 0).continuous.comp continuous_snd) continuous_fst).inter
    (isOpen_lt continuous_fst ((G.grid.hi 2 _).continuous.comp continuous_snd))

/-- A point whose path starts upright has near it a graph over the last time. -/
theorem exists_isLastGraph (hv : IsTangFamily v) (hup : StartsUpright v)
    {p : Canon.Bordism.Ambient (2 + 1) × P} (hp : p ∈ totalSet fun s ↦ (v s).base) :
    ∃ O W ρ, IsLastGraph (totalSet fun s ↦ (v s).base) O W ρ ∧ p ∈ W ∧ ∀ z,
      (v p.2).label p.1 = some z →
        (z.1.2 0).1 (toEuclid (2 + 1) (graphVelocity ρ (p.1.2 2, p.2))) = 0 := by
  obtain ⟨w, -, hwv⟩ := hv.exists_label
  have hz := (hwv ⟨p, hp⟩).1
  obtain ⟨O, W, ρ, hO, hW, hpW, hρ, hval, huniq, hn⟩ :=
    exists_uprightGraph hv hz (hup _ _ _ hz)
  refine ⟨O, W, ρ, ⟨hO, hW, hρ, fun q hq ↦ (hval q hq).1, fun q hq ↦ (hval q hq).2,
    fun q hq hqM ↦ huniq q hq hqM⟩, hpW, fun z hz' ↦ ?_⟩
  obtain rfl : w ⟨p, hp⟩ = z := Option.some_injective _ (hz.symm.trans hz')
  exact hn

/-- No strand meets an interval of the first two directions. -/
theorem notMem_Icc_of_ne_last (hv : IsTangFamily v) (hup : StartsUpright v)
    {p : Canon.Bordism.Ambient (2 + 1) × P} (hp : p ∈ totalSet fun s ↦ (v s).base) {i : Fin (2 + 1)}
    (hi : i ≠ 2) (j : Fin (K i + 1)) :
    p.1.2 i ∉ Icc ((v p.2).base.lo i j) ((v p.2).base.hi i j) := fun hij ↦ by
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  have hs : G.member p.2 = (v p.2).base := congrFun hG p.2
  rw [← hs] at hij
  have hM := isParamFamilyIn_part G hG hv
  have hsub := hM.submersive p ((Set.ext_iff.1 (fibre_part_eq_union G hG p.2) p.1).2 hp) i j hij
  rw [paramTangent, fibre_part_eq_union G hG p.2] at hsub
  obtain ⟨O, W, ρ, h, hpW, -⟩ := exists_isLastGraph hv hup hp
  have h₀ : ∀ q ∈ totalSet (fun s ↦ (v s).base), q.1.1 = 0 := fun q hq ↦
    hv.fst_eq_zero q.2 q.1 hq
  rw [show Submodule.span ℝ (tangentConeAt ℝ (v p.2).base.union p.1) =
    Submodule.span ℝ {graphVelocity ρ (p.1.2 2, p.2)} from h.span_tangentConeAt h₀ hpW hp] at hsub
  obtain ⟨u, hu, huv⟩ := hsub (Pi.single i 1)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
  have h₁ := huv 2 (Fin.le_last i)
  have h₂ := huv i le_rfl
  simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at h₂
  simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Ne.symm hi),
    h.graphVelocity_last (h.unique p hpW hp).1, mul_one] at h₁
  simp [h₁] at h₂

/-- The last times over a parameter space form one interval over it. -/
private def lastTimesHomeomorph (hv : IsTangFamily v) :
    lastTimes v ≃ₜ Ioo (0 : ℝ) 1 × P where
  toFun q := (⟨(q.1.1 - (v q.1.2).base.lo 2 0) /
      ((v q.1.2).base.hi 2 (Fin.last _) - (v q.1.2).base.lo 2 0), by
    have h := q.2
    constructor
    · exact div_pos (sub_pos.2 h.1) (sub_pos.2 (h.1.trans h.2))
    · rw [div_lt_one (sub_pos.2 (h.1.trans h.2))]
      linarith [h.2]⟩, q.1.2)
  invFun a := ⟨((v a.2).base.lo 2 0 +
      (a.1 : ℝ) * ((v a.2).base.hi 2 (Fin.last _) - (v a.2).base.lo 2 0), a.2), by
    obtain ⟨G, hG⟩ := hv.isMemberFamily
    have hlt : (v a.2).base.lo 2 0 < (v a.2).base.hi 2 (Fin.last _) := by
      rw [← congrFun hG a.2]
      exact (G.grid.lo_lt_hi 2 0 a.2).trans_le (G.grid.monotone_hi 2 a.2 (Fin.zero_le _))
    constructor
    · exact lt_add_of_pos_right _ (mul_pos a.1.2.1 (sub_pos.2 hlt))
    · nlinarith [a.1.2.2, sub_pos.2 hlt]⟩
  left_inv q := by
    have h := sub_pos.2 (q.2.1.trans q.2.2)
    refine Subtype.ext (Prod.ext ?_ rfl)
    field_simp
    ring
  right_inv a := by
    obtain ⟨G, hG⟩ := hv.isMemberFamily
    have hlt : (v a.2).base.lo 2 0 < (v a.2).base.hi 2 (Fin.last _) := by
      rw [← congrFun hG a.2]
      exact (G.grid.lo_lt_hi 2 0 a.2).trans_le (G.grid.monotone_hi 2 a.2 (Fin.zero_le _))
    refine Prod.ext (Subtype.ext ?_) rfl
    have h := (sub_pos.2 hlt).ne'
    field_simp
    ring
  continuous_toFun := by
    obtain ⟨G, hG⟩ := hv.isMemberFamily
    have hne : ∀ q : lastTimes v,
        G.grid.hi 2 (Fin.last _) q.1.2 - G.grid.lo 2 0 q.1.2 ≠ 0 := fun q ↦ (sub_pos.2
      ((G.grid.lo_lt_hi 2 0 q.1.2).trans_le
        (G.grid.monotone_hi 2 q.1.2 (Fin.zero_le _)))).ne'
    simp only [← congrFun hG, ParamFamily.member]
    fun_prop (disch := exact hne)
  continuous_invFun := by
    obtain ⟨G, hG⟩ := hv.isMemberFamily
    simp only [← congrFun hG, ParamFamily.member]
    fun_prop

section Covering

variable [T2Space P]

/-- A point of a family, by its last time and its parameter. -/
private def strandTime (hv : IsTangFamily v) (p : totalSet fun s ↦ (v s).base) : lastTimes v :=
  ⟨(p.1.1.2 2, p.1.2), mem_lastTimes hv p.2⟩

omit [T2Space P] in
/-- The last time of a point of the family is continuous. -/
private theorem continuous_strandTime (hv : IsTangFamily v) :
    Continuous (strandTime hv) := by
  unfold strandTime
  fun_prop

omit [T2Space P] in
/-- Along an upright family the last time is a local homeomorphism. -/
private theorem isLocalHomeomorph_strandTime (hv : IsTangFamily v) (hup : StartsUpright v) :
    IsLocalHomeomorph (strandTime hv) := by
  intro p
  obtain ⟨O, W, ρ, h, hpW, -⟩ := exists_isLastGraph hv hup p.2
  let O' : Set (lastTimes v) :=
    {q | q.1 ∈ O ∧ ((inclLinear (2 + 1) 0 (ρ q.1), q.1.2) :
      Canon.Bordism.Ambient (2 + 1) × P) ∈ W}
  have hρc : ContinuousOn (fun q : ℝ × P ↦
      ((inclLinear (2 + 1) 0 (ρ q), q.2) : Canon.Bordism.Ambient (2 + 1) × P)) O :=
    ((inclLinear (2 + 1) 0).continuous.comp_continuousOn h.smooth.continuousOn).prodMk
      continuousOn_snd
  have hO' : IsOpen O' :=
    (hρc.isOpen_inter_preimage h.isOpen_dom h.isOpen_nhd).preimage continuous_subtype_val
  have hinv : ∀ q ∈ O', ((inclLinear (2 + 1) 0 (ρ q.1), q.1.2) :
      Canon.Bordism.Ambient (2 + 1) × P) ∈ totalSet fun s ↦ (v s).base := fun q hq ↦ h.mem _ hq.1
  classical
  let φ : OpenPartialHomeomorph (totalSet fun s ↦ (v s).base) (lastTimes v) :=
    { toFun := strandTime hv
      invFun := fun q ↦ if hq : q ∈ O' then ⟨_, hinv q hq⟩ else p
      source := Subtype.val ⁻¹' W
      target := O'
      map_source' := fun x hx ↦ by
        obtain ⟨hO, he⟩ := h.unique x.1 hx x.2
        refine ⟨hO, ?_⟩
        change ((inclLinear (2 + 1) 0 (ρ (x.1.1.2 2, x.1.2)), x.1.2) :
          Canon.Bordism.Ambient (2 + 1) × P) ∈ W
        rw [he]
        exact hx
      map_target' := fun q hq ↦ by
        rw [mem_preimage, dif_pos hq]
        exact hq.2
      left_inv' := fun x hx ↦ by
        obtain ⟨hO, he⟩ := h.unique x.1 hx x.2
        have hx' : strandTime hv x ∈ O' := ⟨hO, by
          change ((inclLinear (2 + 1) 0 (ρ (x.1.1.2 2, x.1.2)), x.1.2) :
            Canon.Bordism.Ambient (2 + 1) × P) ∈ W
          rw [he]
          exact hx⟩
        rw [dif_pos hx']
        exact Subtype.ext (Prod.ext he rfl)
      right_inv' := fun q hq ↦ by
        rw [dif_pos hq]
        exact Subtype.ext (Prod.ext (h.last _ hq.1) rfl)
      open_source := h.isOpen_nhd.preimage continuous_subtype_val
      open_target := hO'
      continuousOn_toFun := (continuous_strandTime hv).continuousOn
      continuousOn_invFun := by
        refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
        refine (hρc.comp continuous_subtype_val.continuousOn fun q hq ↦ hq.1).congr fun q hq ↦ ?_
        simp only [Function.comp_apply, dif_pos hq] }
  exact ⟨φ, hpW, rfl⟩

/-- Over compact parameters the last time is a covering map. -/
private theorem isCoveringMap_strandTime [CompactSpace P] (hv : IsTangFamily v)
    (hup : StartsUpright v) : IsCoveringMap (strandTime hv) := by
  have hloc := isLocalHomeomorph_strandTime hv hup
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  have hM := isParamFamilyIn_part G hG hv
  have := (isOpen_lastTimes hv).locallyCompactSpace
  have hproper : IsProperMap (strandTime hv) := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_strandTime hv, fun C hC ↦ ?_⟩
    let B : Set ((Fin (2 + 1) → ℝ) × P) := {q | (q.1 2, q.2) ∈ Subtype.val '' C ∧
      ∀ i, i ≠ 2 → q.1 i ∈ Icc (G.grid.hi i 0 q.2) (G.grid.lo i (Fin.last _) q.2)}
    obtain ⟨a, b, hab⟩ : ∃ a b : Fin (2 + 1) → ℝ, ∀ q ∈ B, ∀ i, q.1 i ∈ Icc (a i) (b i) := by
      have hz : IsCompact ((fun q : lastTimes v ↦ q.1.1) '' C) := hC.image (by fun_prop)
      choose a ha using fun i ↦ (isCompact_range (G.grid.hi i 0).continuous).bddBelow
      choose b hb using fun i ↦ (isCompact_range (G.grid.lo i (Fin.last _)).continuous).bddAbove
      obtain ⟨a₂, ha₂⟩ := hz.bddBelow
      obtain ⟨b₂, hb₂⟩ := hz.bddAbove
      refine ⟨Function.update a 2 a₂, Function.update b 2 b₂, fun q hq i ↦ ?_⟩
      obtain rfl | hi := eq_or_ne i 2
      · obtain ⟨c, hc, hcq⟩ := hq.1
        simp only [Function.update_self]
        have : c.1.1 = q.1 2 := congrArg Prod.fst hcq
        exact this ▸ ⟨ha₂ ⟨c, hc, rfl⟩, hb₂ ⟨c, hc, rfl⟩⟩
      · simp only [Function.update_of_ne hi]
        exact ⟨(ha i ⟨_, rfl⟩).trans (hq.2 i hi).1, (hq.2 i hi).2.trans (hb i ⟨_, rfl⟩)⟩
    have hBc : IsCompact B := by
      refine ((isCompact_univ_pi fun i ↦ isCompact_Icc (a := a i) (b := b i)).prod
        isCompact_univ).of_isClosed_subset ?_ fun q hq ↦ ⟨fun i _ ↦ hab q hq i, trivial⟩
      simp only [B, mem_Icc, ofPred_and, ofPred_forall]
      exact ((hC.image continuous_subtype_val).isClosed.preimage (by fun_prop)).inter
        (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
          (isClosed_le (by fun_prop) (by fun_prop)).inter
            (isClosed_le (by fun_prop) (by fun_prop)))
    have hBbox : B ⊆ G.grid.box := fun q hq i ↦ by
      obtain rfl | hi := eq_or_ne i 2
      · obtain ⟨c, -, hcq⟩ := hq.1
        have h := hcq ▸ c.2
        simp only [lastTimes, ← congrFun hG] at h
        exact h
      · exact ⟨(G.grid.lo_lt_hi i 0 q.2).trans_le (hq.2 i hi).1,
          (hq.2 i hi).2.trans_lt (G.grid.lo_lt_hi i (Fin.last _) q.2)⟩
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    convert hM.proper hBc hBbox using 1
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxG : x.1 ∈ G.part 0 := (Set.ext_iff.1 (fibre_part_eq_union G hG x.1.2) x.1.1).2 x.2
      refine ⟨hxG, ⟨_, hx, rfl⟩, fun i hi ↦ ?_⟩
      have hbox := hM.mem_box x.1 hxG i
      have h : ∀ j, x.1.1.2 i ∉ Icc (G.grid.lo i j x.1.2) (G.grid.hi i j x.1.2) := fun j ↦ by
        have := notMem_Icc_of_ne_last hv hup x.2 hi j
        rwa [← congrFun hG] at this
      exact ⟨(not_le.1 fun h' ↦ h 0 ⟨hbox.1.le, h'⟩).le,
        (not_le.1 fun h' ↦ h (Fin.last _) ⟨h', hbox.2.le⟩).le⟩
    · rintro ⟨hpG, ⟨c, hc, hcp⟩, -⟩
      refine ⟨⟨p, (Set.ext_iff.1 (fibre_part_eq_union G hG p.2) p.1).1 hpG⟩, ?_, rfl⟩
      rw [mem_preimage, show strandTime hv ⟨p, _⟩ = c from Subtype.ext hcp.symm]
      exact hc
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  refine hproper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun q _ ↦ ?_)
    (by simpa [← isLocalHomeomorph_iff_isLocalHomeomorphOn_univ] using hloc)
  exact (hproper.isCompact_preimage isCompact_singleton).finite
    (.of_openPartialHomeomorph _ subset_rfl fun e _ ↦ (hloc e).imp fun φ h ↦ ⟨h.1, h.2.symm⟩)

/-- **Strands can be slid along** over a contractible compact space of parameters. -/
theorem exists_strandSlide [CompactSpace P] [ContractibleSpace P] [LocallyPathConnectedSpace P]
    (hv : IsTangFamily v) (hup : StartsUpright v) : ∃ T, IsStrandSlide v T := by
  have hcov := isCoveringMap_strandTime hv hup
  have := (convex_Ioo (0 : ℝ) 1 : Convex ℝ (Ioo (0 : ℝ) 1)).contractibleSpace
    (nonempty_Ioo.2 one_pos)
  have := (lastTimesHomeomorph hv).contractibleSpace
  have := (isOpen_lastTimes hv).locallyPathConnectedSpace
  choose F hF hFp using fun p : totalSet (fun s ↦ (v s).base) ↦
    (hcov.existsUnique_continuousMap_lifts (ContinuousMap.id (lastTimes v)) (strandTime hv p) p
      rfl).exists
  have huniq : ∀ p p', F p (strandTime hv p') = p' → F p = F p' := fun p p' h ↦
    DFunLike.coe_injective (hcov.eq_of_comp_eq (F p).continuous (F p').continuous
      ((hFp p).trans (hFp p').symm) _ (h.trans (hF p').symm))
  classical
  let T : Canon.Bordism.Ambient (2 + 1) × P → ℝ → Canon.Bordism.Ambient (2 + 1) := fun p t ↦
    if h : p ∈ totalSet (fun s ↦ (v s).base) ∧ (t, p.2) ∈ lastTimes v then
      (F ⟨p, h.1⟩ ⟨(t, p.2), h.2⟩).1.1
    else p.1
  have hT : ∀ p (hp : p ∈ totalSet fun s ↦ (v s).base) t (ht : (t, p.2) ∈ lastTimes v),
      (T p t, p.2) = (F ⟨p, hp⟩ ⟨(t, p.2), ht⟩).1 ∧ (T p t).2 2 = t := fun p hp t ht ↦ by
    have h : strandTime hv (F ⟨p, hp⟩ ⟨(t, p.2), ht⟩) = ⟨(t, p.2), ht⟩ := congrFun (hFp ⟨p, hp⟩) _
    simp only [T, dif_pos (And.intro hp ht)]
    exact ⟨Prod.ext rfl (congrArg (fun q : lastTimes v ↦ q.1.2) h).symm,
      congrArg (fun q : lastTimes v ↦ q.1.1) h⟩
  refine ⟨T, ⟨?_, fun p hp t ht ↦ ?_, fun p hp ↦ ?_, fun p hp t ht t' ht' ↦ ?_⟩⟩
  · intro a ha
    set p₀ : totalSet (fun s ↦ (v s).base) := ⟨a.1, ha.1⟩
    obtain ⟨φ, hpφ, hφ⟩ := hcov.isLocalHomeomorph p₀
    have hev : ∀ᶠ p in 𝓝 p₀, F p₀ (strandTime hv p) = p := by
      have h₁ : ∀ᶠ p in 𝓝 p₀, F p₀ (strandTime hv p) ∈ φ.source :=
        ((F p₀).continuous.comp (continuous_strandTime hv)).continuousAt.preimage_mem_nhds
          (φ.open_source.mem_nhds (by rwa [Function.comp_apply, hF]))
      filter_upwards [h₁, φ.open_source.mem_nhds hpφ] with p hp hp'
      exact φ.injOn hp hp' (by rw [← hφ]; exact congrFun (hFp p₀) (strandTime hv p))
    have hc : ContinuousAt (fun x : {a : (Canon.Bordism.Ambient (2 + 1) × P) × ℝ |
        a.1 ∈ totalSet (fun s ↦ (v s).base) ∧ (a.2, a.1.2) ∈ lastTimes v} ↦
          (F p₀ ⟨(x.1.2, x.1.1.2), x.2.2⟩).1.1) ⟨a, ha⟩ := by
      fun_prop
    rw [continuousWithinAt_iff_continuousAt_domRestrict _ ha]
    refine hc.congr ?_
    have hp : Tendsto (fun x : {a : (Canon.Bordism.Ambient (2 + 1) × P) × ℝ |
        a.1 ∈ totalSet (fun s ↦ (v s).base) ∧ (a.2, a.1.2) ∈ lastTimes v} ↦
          (⟨x.1.1, x.2.1⟩ : totalSet fun s ↦ (v s).base)) (𝓝 ⟨a, ha⟩) (𝓝 p₀) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    filter_upwards [hp.eventually hev] with x hx
    change _ = T x.1.1 x.1.2
    rw [show T x.1.1 x.1.2 = _ from congrArg Prod.fst (hT _ x.2.1 _ x.2.2).1, huniq _ _ hx]
  · obtain ⟨h₁, h₂⟩ := hT p hp t ht
    exact ⟨h₁ ▸ (F ⟨p, hp⟩ _).2, h₂⟩
  · have ht := mem_lastTimes hv hp
    exact congrArg Prod.fst ((hT p hp _ ht).1.trans (congrArg Subtype.val (hF ⟨p, hp⟩)))
  · obtain ⟨h₁, h₂⟩ := hT p hp t ht
    have hp' : (T p t, p.2) ∈ totalSet fun s ↦ (v s).base := h₁ ▸ (F ⟨p, hp⟩ _).2
    have heq : (⟨(T p t, p.2), hp'⟩ : totalSet fun s ↦ (v s).base) =
        F ⟨p, hp⟩ ⟨(t, p.2), ht⟩ := Subtype.ext h₁
    have hF' : F ⟨p, hp⟩ = F ⟨(T p t, p.2), hp'⟩ := huniq _ _ (by
      rw [show strandTime hv ⟨(T p t, p.2), hp'⟩ = ⟨(t, p.2), ht⟩ from
        Subtype.ext (Prod.ext h₂ rfl), heq])
    exact (congrArg Prod.fst (hT _ hp' t' ht').1).trans ((congrArg (fun f : C(lastTimes v,
      totalSet fun s ↦ (v s).base) ↦ (f ⟨(t', p.2), ht'⟩).1.1) hF').symm.trans
      (congrArg Prod.fst (hT p hp t' ht').1).symm)

end Covering

end HigherFusion.Bead

end
