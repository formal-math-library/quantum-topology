import Canon.Bridge.Proofs.HigherBord.Smoothing.Hyperplanes
import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.Squash

/-!
# The free parts of a wall over the squashed points

The free parts of the points of a wall, with the squashed points of the stratum under them, form
for large `N` families of subsets of `ℝ^N` that are compact over compact parts of the box.  A
point of such a family comes from one point of the link and one label, and all the free parts of
the vectors of the wall over it depend on it alone.

## Main definitions

* `CobordismSingularities.Extend.squashBox p N`: the parameters over the box.
* `CobordismSingularities.Extend.srcPoints p i j β`: the points of the sources of a wall.
* `CobordismSingularities.Extend.memberSet p i W β N j`: the families.
* `CobordismSingularities.Extend.IsWallRoom X i R p β N`: the bounds on the coordinates.

## Main results

* `CobordismSingularities.Extend.exists_isWallRoom`: there is room in every large `ℝ^N`.
* `CobordismSingularities.Extend.eq_of_memberPoint_eq`: the families determine the sources.
* `CobordismSingularities.Extend.isCompact_memberSet`: compactness.
-/

open Bundle Filter HigherBord Set Topology

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ}

/-- The times and the parameter of a point of `ℝ^N`, the parameter read in the chart. -/
def boxParam {N : ℕ} (u : Ambient N n l) : (Fin n → ℝ) × ExtSimplex l :=
  (u.2.1, (ExtSimplex.chart l).symm fun c => u.2.2 c.succ)

/-- A point over the extended simplex is over its own parameter. -/
theorem boxParam_restrictPoint {N : ℕ} (b : TotalInf n l) :
    boxParam (restrictPoint N b) = b.2 :=
  Prod.ext rfl ((ExtSimplex.chart l).symm_apply_apply b.2.2)

/-- The parameters are continuous. -/
theorem continuous_boxParam {N : ℕ} :
    Continuous (boxParam : Ambient N n l → (Fin n → ℝ) × ExtSimplex l) :=
  (continuous_fst.comp continuous_snd).prodMk ((ExtSimplex.chart l).symm.continuous.comp
    (continuous_pi fun c => (continuous_apply c.succ).comp (continuous_snd.comp continuous_snd)))

/-- Restricting is continuous. -/
theorem continuous_restrictSeq (N : ℕ) : Continuous (restrictSeq N) :=
  continuous_pi fun _ => continuous_apply _

/-- Restricting is continuous. -/
theorem continuous_restrictPoint (N : ℕ) :
    Continuous (restrictPoint N : TotalInf n l → Ambient N n l) :=
  ((continuous_restrictSeq N).comp continuous_fst).prodMk
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

/-- A sequence that vanishes from `N` on is extended from its first coordinates. -/
theorem extendZero_restrictSeq {N : ℕ} {v : ℕ → ℝ} (h : ∀ c, N ≤ c → v c = 0) :
    extendZero N (restrictSeq N v) = v := by
  funext c
  unfold extendZero restrictSeq
  split_ifs with hc
  · rfl
  · exact (h c (not_lt.1 hc)).symm

variable {X : SingularityShape n k}

/-- The spaces of labels of the structured shape are discrete. -/
theorem discreteTopology_label (i : Fin k) :
    DiscreteTopology (X.toStructured.bundle i.succ).Base :=
  inferInstanceAs (DiscreteTopology (WithDiscreteTopology (X.Label i.succ)))

variable (p : X.toStructured.Tuple m K l) (i : Fin k) (W : ℝ) (β : Fin m)

/-- The parameters of `ℝ^N` over the box of the bordism. -/
def squashBox (N : ℕ) : Set (Ambient N n l) := boxParam ⁻¹' boxFamily p.intervals

/-- The points of the stratum and of the link under the sources of a wall. -/
def srcPoints (j : Fin ((i : ℕ) + 1)) : Set (TotalInf n l × (ℕ → ℝ)) :=
  {s | ((s.1, 0), (s.2, 0)) ∈ wallSource p i j β}

/-- The free part of the wall over a point of the sources, with the squashed point. -/
def memberPoint (N : ℕ) (j : Fin ((i : ℕ) + 1)) (s : TotalInf n l × (ℕ → ℝ)) :
    (Fin N → ℝ) × Ambient N n l :=
  (restrictSeq N (freePart k i (wallFun p i j β ((s.1, 0), (s.2, 0))).1),
    restrictPoint N (squashPoint k i W s.1))

/-- The free parts of a wall over the squashed points. -/
def memberSet (N : ℕ) (j : Fin ((i : ℕ) + 1)) : Set ((Fin N → ℝ) × Ambient N n l) :=
  memberPoint p i W β N j '' srcPoints p i β j

variable (X) (R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x)

/-- The coordinates of the retractions at the labels of the stratum and of all the points and
vectors of the walls are below `N`. -/
structure IsWallRoom (N : ℕ) : Prop where
  le : k ≤ N
  width : ∀ zS ∈ p.strata i.succ β, (R zS.2.proj).N ≤ N
  zero : ∀ j, ∀ q ∈ wallSource p i j β, ∀ c, N ≤ c →
    (wallFun p i j β q).1 c = 0 ∧ (wallFun p i j β q).2 c = 0 ∧ q.1.1.1 c = 0 ∧
      linkEmb k i q.2.1 c = 0 ∧ linkEmb k i q.2.2 c = 0

variable {X p i W β R}

/-- **There is room in every large `ℝ^N`.** -/
theorem exists_isWallRoom (hX : ∀ i x, X.IsLink i x) (hkn : k ≤ n) :
    ∃ N₀, ∀ N, N₀ ≤ N → IsWallRoom X p i β R N := by
  have := discreteTopology_label (X := X) i
  choose r hr using fun j => exists_bound (p.2.1 j)
  have hfin := finite_labels (p.2.1 i.succ) β
  let N₁ := hfin.toFinset.sup fun x => (R x).N
  refine ⟨max k (max N₁ (Finset.univ.sup r)), fun N hN => ?_⟩
  simp only [max_le_iff] at hN
  have hwidth : ∀ zS ∈ p.strata i.succ β, (R zS.2.proj).N ≤ N := fun zS hS =>
    (Finset.le_sup (f := fun x => (R x).N) (hfin.mem_toFinset.2 ⟨zS, hS, rfl⟩)).trans hN.2.1
  refine ⟨hN.1, hwidth, fun j q hq c hc => ?_⟩
  have hr' : ∀ j', r j' ≤ c := fun j' =>
    ((Finset.le_sup (Finset.mem_univ j')).trans hN.2.2).trans hc
  obtain ⟨zS, hS, e1, hv⟩ := mem_wallSource_iff.1 hq
  obtain ⟨-, hz⟩ : _ ∧ wallImage p i j β q ∈ Prod.fst '' p.strata _ β :=
    ⟨trivial, ((wallImage_image (isRegularLink_toStructured hkn hX i j)).le
      (mem_image_of_mem _ hq)).1⟩
  obtain ⟨z, hzs, hze⟩ := hz
  have h1 := hr _ β z hzs c (hr' _)
  rw [hze] at h1
  refine ⟨h1.1, h1.2, e1 ▸ (hr _ β zS hS c (hr' _)).1, ?_⟩
  have hlt : ∀ d, linkCoord k i d = c → (R zS.2.proj).M ≤ d := fun d hd => by
    by_contra h
    have := (R zS.2.proj).room.lt d (not_le.1 h)
    have := hwidth zS hS
    omega
  by_cases hc' : ∃ d, linkCoord k i d = c
  · obtain ⟨d, rfl⟩ := hc'
    rw [linkEmb_apply_linkCoord i.isLt.le, linkEmb_apply_linkCoord i.isLt.le]
    exact (R zS.2.proj).room.zero j _ hv d (hlt d rfl)
  · exact ⟨linkEmb_eq_zero (fun d hd => hc' ⟨d, hd⟩) _,
      linkEmb_eq_zero (fun d hd => hc' ⟨d, hd⟩) _⟩

/-- The points of the sources under a source. -/
theorem mem_srcPoints (hX : ∀ i x, X.IsLink i x) (hkn : k ≤ n) {j : Fin ((i : ℕ) + 1)}
    {q : FamilyVector n l × PointVector} (hq : q ∈ wallSource p i j β) :
    (q.1.1, q.2.1) ∈ srcPoints p i β j :=
  zero_mem_wallSource (isRegularLink_toStructured hkn hX i j) hq

/-- A coordinate of the free part, of the stratum, or the radial one: a wall vanishes on none. -/
theorem eq_of_freePart_eq {x x' : ℕ → ℝ} (hfree : freePart k i x = freePart k i x')
    (hstr : (stratumCoords k ((i : ℕ) + 1)).indicator x =
      (stratumCoords k ((i : ℕ) + 1)).indicator x')
    (hrad : x (radialCoord k i) = x' (radialCoord k i)) : x = x' := by
  funext c
  by_cases h1 : c ∈ stratumCoords k ((i : ℕ) + 1)
  · simpa [h1] using congrFun hstr c
  · rcases eq_or_ne c (radialCoord k i) with rfl | h2
    · exact hrad
    · have hc : c ∈ range (linkCoord k i) := (mem_range_linkCoord i.isLt).2 ⟨h1, h2⟩
      simpa [freePart_eq_indicator i.isLt.le, hc] using congrFun hfree c

/-- Restricting a squashed point of a source loses nothing. -/
theorem extendZero_restrictPoint_squash {N : ℕ} (hroom : IsWallRoom X p i β R N)
    {j : Fin ((i : ℕ) + 1)} {q : FamilyVector n l × PointVector} (hq : q ∈ wallSource p i j β) :
    Total.toInf (⟨restrictSeq N (squashPoint k i W q.1.1).1, q.1.1.2⟩ : Total N n l) =
      squashPoint k i W q.1.1 := by
  refine Prod.ext ?_ rfl
  simp only [Total.toInf]
  refine extendZero_restrictSeq fun c hc => ?_
  have hc' : ¬c < k - ((i : ℕ) + 1) := by
    have := hroom.le
    omega
  simpa [squashPoint, hc'] using (hroom.zero j q hq c hc).2.2.1

/-- The restricted squashed points of sources determine the squashed points. -/
theorem squashPoint_eq_of_restrictPoint_eq {N : ℕ} (hroom : IsWallRoom X p i β R N)
    {j j' : Fin ((i : ℕ) + 1)} {q q' : FamilyVector n l × PointVector}
    (hq : q ∈ wallSource p i j β) (hq' : q' ∈ wallSource p i j' β)
    (h : restrictPoint N (squashPoint k i W q.1.1) = restrictPoint N (squashPoint k i W q'.1.1)) :
    squashPoint k i W q.1.1 = squashPoint k i W q'.1.1 := by
  rw [← extendZero_restrictPoint_squash hroom hq, ← extendZero_restrictPoint_squash hroom hq']
  have h3 : q.1.1.2 = q'.1.1.2 :=
    Prod.ext (congrArg (fun u => u.2.1) h :) (ExtSimplex.ext (congrArg (fun u => u.2.2) h :))
  exact Prod.ext (congrArg (extendZero N) (congrArg Prod.fst h :) :) h3

/-- The free part of a wall loses nothing by restricting. -/
theorem extendZero_restrictSeq_free {N : ℕ} (hroom : IsWallRoom X p i β R N)
    {j : Fin ((i : ℕ) + 1)} {q : FamilyVector n l × PointVector} (hq : q ∈ wallSource p i j β) :
    extendZero N (restrictSeq N (freePart k i (wallFun p i j β q).1)) =
        freePart k i (wallFun p i j β q).1 ∧
      extendZero N (restrictSeq N (freePart k i (wallFun p i j β q).2)) =
        freePart k i (wallFun p i j β q).2 := by
  constructor <;> refine extendZero_restrictSeq fun c hc => ?_ <;>
    rw [freePart_eq_indicator i.isLt.le] <;> refine indicator_apply_eq_zero.2 fun _ => ?_
  exacts [(hroom.zero j q hq c hc).1, (hroom.zero j q hq c hc).2.1]

/-- **A point of a family determines its sources**: the label and the point of the link, and with
them the free parts of all the vectors of the wall. -/
theorem eq_of_memberPoint_eq (hflat : IsFlat W p) (hW : 0 < W) (hX : ∀ i x, X.IsLink i x)
    (hkn : k ≤ n) {N : ℕ} (hroom : IsWallRoom X p i β R N) {j : Fin ((i : ℕ) + 1)}
    {s s' : TotalInf n l × (ℕ → ℝ)} (hs : s ∈ srcPoints p i β j) (hs' : s' ∈ srcPoints p i β j)
    (he : memberPoint p i W β N j s = memberPoint p i W β N j s') :
    s'.2 = s.2 ∧
      (∀ zS ∈ p.strata i.succ β, ∀ zS' ∈ p.strata i.succ β, zS.1.1 = s.1 → zS'.1.1 = s'.1 →
        zS'.2.proj = zS.2.proj) ∧
      ∀ u, ((s.1, 0), (s.2, u)) ∈ wallSource p i j β →
        ((s'.1, 0), (s.2, u)) ∈ wallSource p i j β ∧
          freePart k i (wallFun p i j β ((s'.1, 0), (s.2, u))).2 =
            freePart k i (wallFun p i j β ((s.1, 0), (s.2, u))).2 := by
  have hsq : squashPoint k i W s.1 = squashPoint k i W s'.1 :=
    squashPoint_eq_of_restrictPoint_eq hroom hs hs' (congrArg Prod.snd he :)
  obtain ⟨zS, hS, hzS, -⟩ := mem_wallSource_iff.1 hs
  obtain ⟨zS', hS', hzS', -⟩ := mem_wallSource_iff.1 hs'
  obtain ⟨h1, h1'⟩ : zS.1.1 = s.1 ∧ zS'.1.1 = s'.1 :=
    ⟨congrArg Prod.fst hzS, congrArg Prod.fst hzS'⟩
  have key := fun u (hu : ((s.1, 0), (s.2, u)) ∈ wallSource p i j β) =>
    wallFun_eq_of_squashPoint_eq hflat hW hX hkn hS hS' (h1.symm ▸ h1'.symm ▸ hsq) (e := (s.2, u))
      (h1.symm ▸ hu)
  obtain ⟨-, hmem, hf1, -⟩ := key 0 hs
  rw [h1'] at hmem hf1
  rw [h1] at hf1
  refine ⟨?_, fun z hz z' hz' e e' => ?_, fun u hu => ?_⟩
  · obtain ⟨ha, hb, hc, hd⟩ := wallFun_proj hs'
    obtain ⟨ha', hb', hc', hd'⟩ := wallFun_proj hmem
    have hpt : (wallFun p i j β ((s'.1, 0), (s'.2, 0))).1 =
        (wallFun p i j β ((s'.1, 0), (s.2, 0))).1 := by
      refine eq_of_freePart_eq (i := i) ?_ (ha.trans ha'.symm) (hc.trans hc'.symm)
      have h := congrArg (extendZero N) (congrArg Prod.fst he :)
      simp only [memberPoint] at h
      rw [(extendZero_restrictSeq_free hroom hs).1, (extendZero_restrictSeq_free hroom hs').1] at h
      rw [← h, hf1]
    have hzero : ∀ e, ((s'.1, 0), (e, 0)) ∈ wallSource p i j β →
        (wallFun p i j β ((s'.1, 0), (e, 0))).2 = 0 := fun e he' => by
      simpa using congrArg Prod.snd (wallFun_smul_add
        (isRegularLink_toStructured hkn hX i j) he' he' rfl rfl 0 0).2
    exact (congrArg (fun x : FamilyVector n l × PointVector => x.2.1)
      (injOn_wallImage hs' hmem (Prod.ext (Prod.ext hpt rfl)
        (Prod.ext ((hzero _ hs').trans (hzero _ hmem).symm) rfl))) :)
  · obtain ⟨hlab, -⟩ := key 0 hs
    rw [proj_eq (p.2.1 i.succ) β hz' hS' (e'.trans h1'.symm),
      proj_eq (p.2.1 i.succ) β hz hS (e.trans h1.symm)]
    exact hlab
  · obtain ⟨-, h2, -, h3⟩ := key u hu
    rw [h1'] at h2 h3
    rw [h1] at h3
    exact ⟨h2, h3⟩

/-- The free parts are continuous along the sources. -/
theorem continuousOn_memberPoint (N : ℕ) (j : Fin ((i : ℕ) + 1)) :
    ContinuousOn (memberPoint p i W β N j) (srcPoints p i β j) := by
  have hsrc : Continuous fun s : TotalInf n l × (ℕ → ℝ) =>
      (((s.1, 0), (s.2, 0)) : FamilyVector n l × PointVector) :=
    (continuous_fst.prodMk continuous_const).prodMk (continuous_snd.prodMk continuous_const)
  have hfree : Continuous (freePart k i) := by
    refine continuous_pi fun c => ?_
    simp only [freePart_eq_indicator i.isLt.le]
    by_cases hc : c ∈ range (linkCoord k i)
    · simpa [hc] using continuous_apply c
    · simpa [hc] using continuous_const
  exact (((continuous_restrictSeq N).comp hfree).comp_continuousOn
    (continuous_fst.comp_continuousOn
      (continuousOn_wallFun.comp hsrc.continuousOn fun s hs => hs))).prodMk
    (((continuous_restrictPoint N).comp ((continuous_squashPoint W).comp
      continuous_fst)).continuousOn)

/-- The sources over compact sets of times are compact. -/
theorem isCompact_srcPoints (hX : ∀ i x, X.IsLink i x) (hkn : k ≤ n) (j : Fin ((i : ℕ) + 1))
    {T : Set ((Fin n → ℝ) × ExtSimplex l)} (hT : T ⊆ boxFamily p.intervals) (hTc : IsCompact T) :
    IsCompact (srcPoints p i β j ∩ {s | s.1.2 ∈ T}) := by
  have := discreteTopology_label (X := X) i
  convert isCompact_wallPoints (isRegularLink_toStructured hkn hX i j) (p := p) (β := β) hT hTc
    using 1
  ext s
  constructor
  · exact fun hs => ⟨_, ⟨hs.1, hs.2⟩, rfl⟩
  · rintro ⟨q, ⟨hq, hqT⟩, rfl⟩
    exact ⟨mem_srcPoints hX hkn hq, hqT⟩

/-- **The families are compact over compact parts of the box.** -/
theorem isCompact_memberSet (hX : ∀ i x, X.IsLink i x) (hkn : k ≤ n) (N : ℕ)
    (j : Fin ((i : ℕ) + 1)) {C : Set (Ambient N n l)} (hC : C ⊆ squashBox p N)
    (hCc : IsCompact C) : IsCompact (memberSet p i W β N j ∩ Prod.snd ⁻¹' C) := by
  have hT := isCompact_srcPoints (β := β) hX hkn j (T := boxParam '' C)
    (image_subset_iff.2 hC) (hCc.image continuous_boxParam)
  convert (hT.image_of_continuousOn ((continuousOn_memberPoint N j).mono
    inter_subset_left)).inter_right (hCc.isClosed.preimage continuous_snd) using 1
  ext z
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hz⟩
    exact ⟨⟨s, ⟨hs, _, hz, boxParam_restrictPoint _⟩, rfl⟩, hz⟩
  · rintro ⟨⟨s, hs, rfl⟩, hz⟩
    exact ⟨⟨s, hs.1, rfl⟩, hz⟩

/-- The families lie over the box. -/
theorem memberSet_subset_squashBox {N : ℕ} {j : Fin ((i : ℕ) + 1)}
    {z : (Fin N → ℝ) × Ambient N n l} (hz : z ∈ memberSet p i W β N j) :
    z.2 ∈ squashBox p N := by
  obtain ⟨s, hs, rfl⟩ := hz
  obtain ⟨zS, hS, h1, -⟩ := mem_wallSource_iff.1 hs
  show boxParam _ ∈ boxFamily p.intervals
  rw [show (memberPoint p i W β N j s).2 = restrictPoint N (squashPoint k i W s.1) from rfl,
    boxParam_restrictPoint, show (squashPoint k i W s.1).2 = s.1.2 from rfl,
    ← show zS.1.1.2 = s.1.2 from congrArg (fun y => y.1.2) h1]
  exact p.subset_box i.succ β hS

/-- The parameters over the box form an open set. -/
theorem isOpen_squashBox (N : ℕ) : IsOpen (squashBox p N) :=
  (isOpen_boxes p.intervals).preimage continuous_boxParam

end CobordismSingularities.Extend
