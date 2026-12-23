import Canon.CobordismSingularities.Structured.Proofs.Extend.WallFacts.Link
import Canon.Lemmas.Bordism.Higher.BoxImage

/-!
# The identifications of the walls of a tuple

The identification of a wall is a function on the pairs of a vector of the stratum `i + 1` and a
vector of the link at its label; with the times its values are exactly the vectors of the stratum
`j` on the wall.

## Main definitions

* `CobordismSingularities.Extend.wallFun p i j β`: the identification.
* `CobordismSingularities.Extend.wallImage p i j β`: the vector of the wall, times included.

## Main results

* `CobordismSingularities.Extend.wallImage_image`: its image.
* `CobordismSingularities.Extend.exists_continuousOn_leftInverse`: a continuous inverse over
  discrete labels.
* `CobordismSingularities.Extend.exists_smooth_left`: smoothness along the link.
-/

open Bundle Filter Function HigherBord Set Topology
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : StructuredShape n k} (p : X.Tuple m K l) (i : Fin k)
  (j : Fin ((i : ℕ) + 1)) (β : Fin m)

/-- The identification of a wall of a tuple. -/
def wallFun : FamilyVector n l × PointVector → PointVector :=
  (p.2.2.2.1 i j β).choose

/-- The point and vector of the wall, times included, that a source gives. -/
def wallImage (q : FamilyVector n l × PointVector) : FamilyVector n l :=
  (((wallFun p i j β q).1, q.1.1.2), ((wallFun p i j β q).2, q.1.2.2))

/-- The domain of the identification. -/
abbrev wallSource : Set (FamilyVector n l × PointVector) :=
  X.wallDomain i j (p.strata i.succ β)

variable {p i j β}

/-- The domain consists of the vectors of the stratum with those of the link at their labels. -/
theorem mem_wallSource_iff {q : FamilyVector n l × PointVector} :
    q ∈ wallSource p i j β ↔
      ∃ zS ∈ p.strata i.succ β, zS.1 = q.1 ∧ (zS.2.proj, q.2) ∈ X.linkVectors i j := by
  constructor
  · rintro ⟨zS, hS, zE, hE, hx, rfl⟩
    exact ⟨zS, hS, rfl, zE, hE, Prod.ext hx rfl⟩
  · rintro ⟨zS, hS, h1, zE, hE, h2⟩
    exact ⟨zS, hS, zE, hE, congrArg Prod.fst h2,
      Prod.ext h1.symm (congrArg Prod.snd h2).symm⟩

/-- The wall is the graph of the identification. -/
theorem walls_eq : p.walls i j β = (fun q => (q, wallFun p i j β q)) '' wallSource p i j β :=
  (p.2.2.2.1 i j β).choose_spec.1

/-- A graph entry of the wall. -/
theorem mem_walls_iff {q : FamilyVector n l × PointVector} {y : PointVector} :
    (q, y) ∈ p.walls i j β ↔ q ∈ wallSource p i j β ∧ wallFun p i j β q = y := by
  rw [walls_eq]
  constructor
  · rintro ⟨q', hq', he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    exact ⟨hq', rfl⟩
  · rintro ⟨hq, rfl⟩
    exact ⟨q, hq, rfl⟩

/-- The identification is continuous. -/
theorem continuousOn_wallFun : ContinuousOn (wallFun p i j β) (wallSource p i j β) :=
  (p.2.2.2.1 i j β).choose_spec.2.1

/-- With the times the identification is injective. -/
theorem injOn_wallImage : InjOn (wallImage p i j β) (wallSource p i j β) :=
  fun _ hq _ hq' h => (p.2.2.2.1 i j β).choose_spec.2.2.1 hq hq'
    (Prod.ext (Prod.ext (congrArg (fun y => y.1.1) h :) (congrArg (fun y => y.2.1) h :))
      (Prod.ext (congrArg (fun y => y.1.2) h :) (congrArg (fun y => y.2.2) h :)))

/-- The part of the wall in the coordinates of the stratum, and the radial coordinate. -/
theorem wallFun_proj {q : FamilyVector n l × PointVector} (hq : q ∈ wallSource p i j β) :
    (stratumCoords k (i + 1)).indicator (wallFun p i j β q).1 = q.1.1.1 ∧
      (stratumCoords k (i + 1)).indicator (wallFun p i j β q).2 = q.1.2.1 ∧
      (wallFun p i j β q).1 (radialCoord k i) = 0 ∧ (wallFun p i j β q).2 (radialCoord k i) = 0 :=
  (p.2.2.2.1 i j β).choose_spec.2.2.2.1 q hq

/-- The point of the wall depends on the points alone. -/
theorem wallFun_fst_eq {q q' : FamilyVector n l × PointVector} (hq : q ∈ wallSource p i j β)
    (hq' : q' ∈ wallSource p i j β) (h1 : q.1.1 = q'.1.1) (h2 : q.2.1 = q'.2.1) :
    (wallFun p i j β q).1 = (wallFun p i j β q').1 :=
  (p.2.2.2.1 i j β).choose_spec.2.2.2.2.1 q hq q' hq' h1 h2

/-- The vectors of the domain over two points form a subspace, on which the identification is
linear. -/
theorem wallFun_smul_add (hreg : IsRegularLink X i j) {q q' : FamilyVector n l × PointVector}
    (hq : q ∈ wallSource p i j β) (hq' : q' ∈ wallSource p i j β) (h1 : q.1.1 = q'.1.1)
    (h2 : q.2.1 = q'.2.1) (a a' : ℝ) :
    ((q.1.1, a • q.1.2 + a' • q'.1.2), (q.2.1, a • q.2.2 + a' • q'.2.2)) ∈ wallSource p i j β ∧
      wallFun p i j β ((q.1.1, a • q.1.2 + a' • q'.1.2), (q.2.1, a • q.2.2 + a' • q'.2.2)) =
        ((wallFun p i j β q).1,
          a • (wallFun p i j β q).2 + a' • (wallFun p i j β q').2) := by
  obtain ⟨zS, hS, e1, hv⟩ := mem_wallSource_iff.1 hq
  obtain ⟨zS', hS', e1', hv'⟩ := mem_wallSource_iff.1 hq'
  have hpt : zS.1.1 = zS'.1.1 := by rw [e1, e1']; exact h1
  obtain ⟨x, v, v', ev, ev', hsum⟩ := exists_smul_add (p.2.1 i.succ) β hS hS' hpt a a'
  have hx : zS.2.proj = x := by rw [ev]
  have hx' : zS'.2.proj = x := by rw [ev']
  rw [hx] at hv
  rw [hx', show q'.2 = (q.2.1, q'.2.2) from Prod.ext h2.symm rfl] at hv'
  have hmem : ((q.1.1, a • q.1.2 + a' • q'.1.2), (q.2.1, a • q.2.2 + a' • q'.2.2)) ∈
      wallSource p i j β :=
    mem_wallSource_iff.2 ⟨_, hsum, by rw [← e1, ← e1'], hreg.smul_add x _ _ _ hv hv' a a'⟩
  refine ⟨hmem, Prod.ext (wallFun_fst_eq hmem hq rfl rfl) ?_⟩
  obtain ⟨L, hL⟩ := (p.2.2.2.1 i j β).choose_spec.2.2.2.2.2.1 q.1.1 q.2.1
  change ∀ q₀ ∈ wallSource p i j β, q₀.1.1 = q.1.1 → q₀.2.1 = q.2.1 →
    (wallFun p i j β q₀).2 = L (q₀.1.2, q₀.2.2) at hL
  rw [hL _ hmem rfl rfl, hL q hq rfl rfl, hL q' hq' h1.symm h2.symm, ← map_smul, ← map_smul,
    ← map_add]
  rfl

/-- The source with both vectors zero. -/
theorem zero_mem_wallSource (hreg : IsRegularLink X i j) {q : FamilyVector n l × PointVector}
    (hq : q ∈ wallSource p i j β) : ((q.1.1, 0), (q.2.1, 0)) ∈ wallSource p i j β := by
  simpa using (wallFun_smul_add hreg hq hq rfl rfl 0 0).1

/-- The value of the stratum `j` at a vector of the wall is that of the link with no radial
component. -/
theorem mem_strata_of_mem_link {zS : X.Graph i.succ l} (hS : zS ∈ p.strata i.succ β)
    {e : PointVector}
    {v : (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Total}
    (hv : ((e, (0, zS.2)), v) ∈ X.link i j) :
    (wallImage p i j β (zS.1, e), v) ∈ p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β := by
  have hq : (zS.1, e) ∈ wallSource p i j β := ⟨zS, hS, _, hv, rfl, rfl⟩
  obtain ⟨-, -, h3, -⟩ := wallFun_proj hq
  obtain ⟨ε, -, hpos, hε⟩ := p.2.2.2.2.1 i j β
  refine (hε (wallImage p i j β (zS.1, e), v) ?_).2
    ⟨zS, hS, _, hv, _, mem_walls_iff.2 ⟨hq, rfl⟩, 0, 0, le_rfl, rfl, ?_, ?_, rfl⟩
  · exact lt_of_eq_of_lt h3 (hpos _ (p.subset_box i.succ β hS))
  · simp [wallImage]
  · simp [wallImage]

/-- A vector of the stratum `j` on the wall is given by a link. -/
theorem exists_mem_link_of_mem_strata {z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l}
    (hz : z ∈ p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β)
    (h1 : z.1.1.1 (radialCoord k i) = 0) (h2 : z.1.2.1 (radialCoord k i) = 0) :
    ∃ zS ∈ p.strata i.succ β, ∃ e : PointVector, ((e, (0, zS.2)), z.2) ∈ X.link i j ∧
      (zS.1, e) ∈ wallSource p i j β ∧ wallImage p i j β (zS.1, e) = z.1 := by
  obtain ⟨ε, -, hpos, hε⟩ := p.2.2.2.2.1 i j β
  obtain ⟨zS, hS, zE, hE, y, hy, a, b, -, hb, e1, e2, e3⟩ :=
    (hε z (lt_of_eq_of_lt h1 (hpos _ (p.subset_box _ β hz)))).1 hz
  obtain ⟨hq, rfl⟩ := mem_walls_iff.1 hy
  obtain ⟨-, -, hy1, hy2⟩ := wallFun_proj hq
  have ha : a = 0 := by
    have := congrArg (fun y : TotalInf n l => y.1 (radialCoord k i)) e1
    simpa [hy1, h1] using this.symm
  have hb0 : b = 0 := by
    have := congrArg (fun y : (ℕ → ℝ) × (Fin n → ℝ) => y.1 (radialCoord k i)) e2
    simpa [hy2, h2] using this.symm
  subst ha hb0
  refine ⟨zS, hS, zE.1.1, ?_, hq, ?_⟩
  · rw [← hb, e3]
    exact hE
  · refine Prod.ext ?_ ?_
    · rw [e1]
      simp [wallImage]
    · rw [e2]
      simp [wallImage]

variable (p i j β) in
/-- The vectors of the stratum `j` on the wall. -/
def wallVectors : Set (FamilyVector n l) :=
  Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β ∩
    {y | y.1.1 (radialCoord k i) = 0 ∧ y.2.1 (radialCoord k i) = 0}

/-- **The image of the identification** consists of the vectors of the stratum on the wall. -/
theorem wallImage_image (hreg : IsRegularLink X i j) :
    wallImage p i j β '' wallSource p i j β = wallVectors p i j β := by
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨-, -, h3, h4⟩ := wallFun_proj hq
    obtain ⟨zS, hS, zE, hE, hx, rfl⟩ := hq
    obtain ⟨v, hv⟩ := hreg.full zE hE 0 zS.2 hx.symm
    exact ⟨⟨_, mem_strata_of_mem_link hS hv, rfl⟩, h3, h4⟩
  · rintro ⟨⟨z, hz, rfl⟩, h1, h2⟩
    obtain ⟨zS, -, e, -, hq, he⟩ := exists_mem_link_of_mem_strata hz h1 h2
    exact ⟨_, hq, he⟩

/-- The label of the stratum at its points is continuous. -/
theorem exists_continuousOn_label [Nonempty (X.bundle i.succ).Base] :
    ∃ c : TotalInf n l → (X.bundle i.succ).Base,
      ContinuousOn c ((fun z => z.1.1) '' p.strata i.succ β) ∧
        ∀ z ∈ p.strata i.succ β, c z.1.1 = z.2.proj := by
  obtain ⟨V, hV, hVz⟩ := exists_continuousOn_value (p.2.1 i.succ) β
  refine ⟨fun s => (V (s, 0)).proj, ?_, fun z hz => ?_⟩
  · refine (FiberBundle.continuous_proj _ _).comp_continuousOn
      (hV.comp (continuous_id.prodMk continuous_const).continuousOn ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, exists_zero_vector (p.2.1 i.succ) β hz, rfl⟩
  · exact (congrArg TotalSpace.proj (hVz _ (exists_zero_vector (p.2.1 i.succ) β hz)) :)

/-- **The wall is proper.** Over discrete labels the pairs of a point of the stratum over a
compact set of times and a point of the link at its label form a compact set. -/
theorem isCompact_wallPoints (hreg : IsRegularLink X i j)
    [DiscreteTopology (X.bundle i.succ).Base] {T : Set ((Fin n → ℝ) × ExtSimplex l)}
    (hT : T ⊆ boxFamily p.intervals) (hTc : IsCompact T) :
    IsCompact ((fun q => (q.1.1, q.2.1)) ''
      (wallSource p i j β ∩ {q | q.1.1.2 ∈ T})) := by
  rcases isEmpty_or_nonempty (X.bundle i.succ).Base with hB | hB
  · rw [show wallSource p i j β = ∅ from eq_empty_of_forall_notMem fun q hq => by
      obtain ⟨zS, -⟩ := hq
      exact hB.false zS.2.proj]
    simp
  obtain ⟨c, hc, hcz⟩ := exists_continuousOn_label (p := p) (i := i) (β := β)
  let S : Set (TotalInf n l) := (fun z => z.1.1) '' p.strata i.succ β ∩ Prod.snd ⁻¹' T
  have hS : IsCompact S := isCompact_points (p.2.1 i.succ) β hT hTc
  have hfin : (c '' S).Finite :=
    (hS.image_of_continuousOn (hc.mono inter_subset_left)).finite_of_discrete
  have hE : ∀ x, IsCompact (Prod.fst '' {q | (x, q) ∈ X.linkVectors i j}) := hreg.isCompact_points
  have hSx : ∀ x, IsCompact (S ∩ c ⁻¹' {x}) := fun x => by
    obtain ⟨C, hC, hCS⟩ := (continuousOn_iff_isClosed.1 (hc.mono inter_subset_left)) {x}
      (isClosed_discrete _)
    rw [inter_comm, hCS, inter_comm]
    exact hS.inter_right hC
  convert hfin.isCompact_biUnion (fun x _ => (hSx x).prod (hE x)) using 1
  ext ⟨s, e⟩
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨q, ⟨hq, hqT⟩, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 heq
    obtain ⟨zS, hzS, e1, hv⟩ := mem_wallSource_iff.1 hq
    have hsS : q.1.1 ∈ S := ⟨⟨zS, hzS, congrArg Prod.fst e1⟩, hqT⟩
    have hcq : c q.1.1 = zS.2.proj := by rw [← hcz zS hzS, e1]
    exact ⟨zS.2.proj, ⟨_, hsS, hcq⟩, ⟨hsS, hcq⟩, ⟨_, hv, rfl⟩⟩
  · rintro ⟨x, -, ⟨⟨⟨zS, hzS, rfl⟩, hqT⟩, hx⟩, ⟨e', hv, rfl⟩⟩
    refine ⟨((zS.1.1, zS.1.2), e'), ⟨mem_wallSource_iff.2 ⟨zS, hzS, rfl, ?_⟩, hqT⟩, rfl⟩
    rw [← hcz zS hzS, show c zS.1.1 = x from hx]
    exact hv

/-- **The inverse of the wall is continuous.** Over discrete labels the vector of the link is a
continuous function of the point and vector of the wall, as is the vector of the stratum, which
is its part in the coordinates of the stratum. -/
theorem exists_continuousOn_leftInverse (hreg : IsRegularLink X i j)
    [DiscreteTopology (X.bundle i.succ).Base] :
    ∃ g : FamilyVector n l → FamilyVector n l × PointVector,
      ContinuousOn g (wallVectors p i j β) ∧
        ∀ q ∈ wallSource p i j β, g (wallImage p i j β q) = q := by
  classical
  let ind : (ℕ → ℝ) → ℕ → ℝ := (stratumCoords k (i + 1)).indicator
  have hind : Continuous ind := continuous_pi fun q => by
    by_cases hq : q ∈ stratumCoords k (i + 1)
    · simpa [ind, indicator, hq] using continuous_apply q
    · simpa [ind, indicator, hq] using continuous_const
  let g : FamilyVector n l → FamilyVector n l × PointVector := fun y =>
    if h : ∃ q ∈ wallSource p i j β, wallImage p i j β q = y then h.choose else ((y.1, y.2), 0)
  have hg : ∀ q ∈ wallSource p i j β, g (wallImage p i j β q) = q := fun q hq => by
    have h : ∃ q' ∈ wallSource p i j β, wallImage p i j β q' = wallImage p i j β q :=
      ⟨q, hq, rfl⟩
    rw [show g (wallImage p i j β q) = h.choose from dif_pos h]
    exact injOn_wallImage h.choose_spec.1 hq h.choose_spec.2
  refine ⟨g, ?_, hg⟩
  have hgY : ∀ y ∈ wallVectors p i j β,
      g y ∈ wallSource p i j β ∧ wallImage p i j β (g y) = y := fun y hy => by
    rw [← wallImage_image hreg] at hy
    obtain ⟨q, hq, rfl⟩ := hy
    rw [hg q hq]
    exact ⟨hq, rfl⟩
  intro y₀ hy₀
  obtain ⟨hq₀, hy₀e⟩ := hgY y₀ hy₀
  set q₀ := g y₀ with hq₀def
  obtain ⟨zS₀, hzS₀, eS₀, hv₀⟩ := mem_wallSource_iff.1 hq₀
  have : Nonempty (X.bundle i.succ).Base := ⟨zS₀.2.proj⟩
  obtain ⟨c, hc, hcz⟩ := exists_continuousOn_label (p := p) (i := i) (β := β)
  have hbox₀ : q₀.1.1.2 ∈ boxFamily p.intervals := by
    rw [← eS₀]
    exact p.subset_box i.succ β hzS₀
  rw [ContinuousWithinAt, tendsto_iff_ultrafilter]
  intro U hU
  have hUY : ∀ᶠ y in (U : Filter _), y ∈ wallVectors p i j β := hU self_mem_nhdsWithin
  have hUy : Tendsto id (U : Filter _) (𝓝 y₀) := hU.trans nhdsWithin_le_nhds
  have : LocallyCompactSpace (ExtSimplex l) := ExtSimplex.isLocallyCompactSpace l
  obtain ⟨T, hT, hTsub, hTc⟩ := local_compact_nhds ((isOpen_boxes p.intervals).mem_nhds hbox₀)
  have hUT : ∀ᶠ y in (U : Filter _), (g y).1.1.2 ∈ T := by
    have h1 : ∀ᶠ y in (U : Filter (FamilyVector n l)), y.1.2 ∈ T := by
      refine ((continuous_snd.comp continuous_fst).tendsto y₀).comp hUy ?_
      show T ∈ 𝓝 y₀.1.2
      rw [← hy₀e]
      exact hT
    filter_upwards [h1, hUY] with y hy hyY
    rw [← (hgY y hyY).2] at hy
    exact hy
  -- the points
  obtain ⟨se, hse, hlim⟩ :=
    (isCompact_wallPoints (p := p) (β := β) hreg hTsub hTc).ultrafilter_le_nhds
      (U.map fun y => ((g y).1.1, (g y).2.1)) (le_principal_iff.2 (Filter.mem_map.2
      (by
        filter_upwards [hUY, hUT] with y hy hyT
        exact ⟨g y, ⟨(hgY y hy).1, hyT⟩, rfl⟩)))
  obtain ⟨q₁, ⟨hq₁, -⟩, rfl⟩ := hse
  replace hlim : Tendsto (fun y => ((g y).1.1, (g y).2.1)) (U : Filter _)
      (𝓝 (q₁.1.1, q₁.2.1)) := hlim
  have hzero : Tendsto (fun y => (((g y).1.1, 0), ((g y).2.1, 0))) (U : Filter _)
      (𝓝[wallSource p i j β] ((q₁.1.1, 0), (q₁.2.1, 0))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hUY.mono fun y hy => zero_mem_wallSource hreg (hgY y hy).1⟩
    have hc' : Continuous fun z : TotalInf n l × (ℕ → ℝ) =>
        (((z.1, 0), (z.2, 0)) : FamilyVector n l × PointVector) :=
      (continuous_fst.prodMk continuous_const).prodMk (continuous_snd.prodMk continuous_const)
    exact (hc'.tendsto _).comp hlim
  have hpts : q₁.1.1 = q₀.1.1 ∧ q₁.2.1 = q₀.2.1 := by
    have h0 := zero_mem_wallSource hreg hq₀
    have h1 := zero_mem_wallSource hreg hq₁
    have ht := ((continuousOn_wallFun _ h1).tendsto.comp hzero).fst_nhds
    have ht' : Tendsto (fun y : FamilyVector n l => y.1.1) (U : Filter _) (𝓝 y₀.1.1) :=
      ((continuous_fst.comp continuous_fst).tendsto y₀).comp hUy
    have e : (wallFun p i j β ((q₁.1.1, 0), (q₁.2.1, 0))).1 = y₀.1.1 := by
      refine tendsto_nhds_unique ht (ht'.congr' (hUY.mono fun y hy => ?_))
      show y.1.1 = (wallFun p i j β _).1
      rw [wallFun_fst_eq (zero_mem_wallSource hreg (hgY y hy).1) (hgY y hy).1 rfl rfl]
      exact (congrArg (fun z : FamilyVector n l => z.1.1) (hgY y hy).2).symm
    have ht2 : Tendsto (fun y => (g y).1.1.2) (U : Filter _) (𝓝 q₁.1.1.2) :=
      ((continuous_snd.comp continuous_fst : Continuous fun z : TotalInf n l × (ℕ → ℝ) =>
        z.1.2).tendsto (q₁.1.1, q₁.2.1)).comp hlim
    have e2 : q₁.1.1.2 = y₀.1.2 :=
      tendsto_nhds_unique ht2 ((((continuous_snd.comp continuous_fst).tendsto y₀).comp hUy).congr'
        (hUY.mono fun y hy => (congrArg (fun z : FamilyVector n l => z.1.2) (hgY y hy).2).symm))
    have hz1 : (wallFun p i j β ((q₁.1.1, 0), (q₁.2.1, 0))).2 = 0 := by
      have := congrArg Prod.snd (wallFun_smul_add hreg h1 h1 rfl rfl 0 0).2
      simpa using this
    have hz0 : (wallFun p i j β ((q₀.1.1, 0), (q₀.2.1, 0))).2 = 0 := by
      have := congrArg Prod.snd (wallFun_smul_add hreg h0 h0 rfl rfl 0 0).2
      simpa using this
    have heq : ((q₁.1.1, (0 : (ℕ → ℝ) × (Fin n → ℝ))), (q₁.2.1, (0 : ℕ → ℝ))) =
        ((q₀.1.1, 0), (q₀.2.1, 0)) := by
      refine injOn_wallImage h1 h0 (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ rfl))
      · show (wallFun p i j β _).1 = (wallFun p i j β _).1
        rw [e, wallFun_fst_eq h0 hq₀ rfl rfl]
        exact (congrArg (fun z : FamilyVector n l => z.1.1) hy₀e).symm
      · exact e2.trans (congrArg (fun z : FamilyVector n l => z.1.2) hy₀e).symm
      · exact hz1.trans hz0.symm
    exact ⟨congrArg (fun z => z.1.1) heq, congrArg (fun z => z.2.1) heq⟩
  have hlim' : Tendsto (fun y => ((g y).1.1, (g y).2.1)) (U : Filter _)
      (𝓝 (q₀.1.1, q₀.2.1)) := by
    rw [← hpts.1, ← hpts.2]
    exact hlim
  -- the label is eventually constant
  set x₀ := zS₀.2.proj with hx₀
  have hlab : ∀ᶠ y in (U : Filter _), (x₀, (g y).2) ∈ X.linkVectors i j := by
    have hcw : Tendsto (fun y => c (g y).1.1) (U : Filter _) (𝓝 x₀) := by
      rw [hx₀, ← hcz zS₀ hzS₀, eS₀]
      refine (hc _ ⟨zS₀, hzS₀, congrArg Prod.fst eS₀⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim'.fst_nhds, hUY.mono fun y hy => ?_⟩)
      obtain ⟨zS, hzS, e1, -⟩ := mem_wallSource_iff.1 (hgY y hy).1
      exact ⟨zS, hzS, congrArg Prod.fst e1⟩
    rw [nhds_discrete] at hcw
    filter_upwards [tendsto_pure.1 hcw, hUY] with y hy hyY
    obtain ⟨zS, hzS, e1, hv⟩ := mem_wallSource_iff.1 (hgY y hyY).1
    rw [← hy, ← e1, hcz zS hzS]
    exact hv
  -- the vectors
  obtain ⟨R, hR⟩ := hreg.bound x₀
  let res : (ℕ → ℝ) → Fin R → ℝ := fun u q => u q
  have hext : ∀ q, (x₀, q) ∈ X.linkVectors i j → extendZero R (res q.2) = q.2 := fun q hq =>
    funext fun a => by
      by_cases ha : a < R
      · simp [res, extendZero, ha]
      · simp [extendZero, ha, (hR q hq a (not_lt.1 ha)).2]
  let N : FamilyVector n l → ℝ := fun y => 1 + ‖res (g y).2.2‖
  have hN : ∀ y, 0 < N y := fun y => add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)
  let φ : FamilyVector n l → (Fin R → ℝ) × ℝ := fun y =>
    ((N y)⁻¹ • res (g y).2.2, (N y)⁻¹)
  have hφ : ∀ y, φ y ∈ Metric.closedBall (0 : Fin R → ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      ‖(φ y).1‖ + (φ y).2 = 1 := fun y => by
    have h1 : ‖(φ y).1‖ + (φ y).2 = 1 := by
      simp only [φ, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hN y)]
      field_simp [(hN y).ne']
      simp only [N]; ring
    refine ⟨⟨?_, inv_nonneg.2 (hN y).le, ?_⟩, h1⟩
    · rw [mem_closedBall_zero_iff]
      linarith [inv_nonneg.2 (hN y).le, show (φ y).2 = (N y)⁻¹ from rfl]
    · linarith [norm_nonneg (φ y).1, show (φ y).2 = (N y)⁻¹ from rfl]
  obtain ⟨⟨w, a⟩, -, hwa⟩ := ((isCompact_closedBall (0 : Fin R → ℝ) 1).prod
    isCompact_Icc).ultrafilter_le_nhds (U.map φ) (le_principal_iff.2 (Filter.mem_map.2
      (Eventually.of_forall fun y => (hφ y).1)))
  have hw : Tendsto (fun y => (φ y).1) (U : Filter _) (𝓝 w) := (continuous_fst.tendsto _).comp hwa
  have ha : Tendsto (fun y => (φ y).2) (U : Filter _) (𝓝 a) := (continuous_snd.tendsto _).comp hwa
  have hsum : ‖w‖ + a = 1 :=
    tendsto_nhds_unique (hw.norm.add ha) (tendsto_const_nhds.congr fun y => (hφ y).2.symm)
  have hy2 : Tendsto (fun y : FamilyVector n l => y.2) (U : Filter _) (𝓝 y₀.2) :=
    (continuous_snd.tendsto y₀).comp hUy
  have hscale : Tendsto (fun y => (φ y).2 • y.2) (U : Filter _) (𝓝 (a • y₀.2)) := ha.smul hy2
  have hS : ∀ᶠ y in (U : Filter _), (g y).1.2 = (ind y.2.1, y.2.2) := hUY.mono fun y hy => by
    obtain ⟨h1, h2⟩ := hgY y hy
    conv_rhs => rw [← h2]
    exact Prod.ext (wallFun_proj h1).2.1.symm rfl
  have hscaled : ∀ᶠ y in (U : Filter _),
      (((g y).1.1, (φ y).2 • (g y).1.2), ((g y).2.1, extendZero R (φ y).1)) ∈
          wallSource p i j β ∧
        wallImage p i j β (((g y).1.1, (φ y).2 • (g y).1.2), ((g y).2.1, extendZero R (φ y).1)) =
          (y.1, (φ y).2 • y.2) := by
    filter_upwards [hUY, hlab] with y hy hv
    obtain ⟨h1, h2⟩ := hgY y hy
    have he : extendZero R (φ y).1 = (φ y).2 • (g y).2.2 := by
      conv_rhs => rw [← hext _ hv]
      funext b
      by_cases hb : b < R <;> simp [φ, extendZero, hb]
    obtain ⟨h3, h4⟩ := wallFun_smul_add hreg h1 h1 rfl rfl (φ y).2 0
    simp only [zero_smul, add_zero] at h3 h4
    rw [he]
    exact ⟨h3, Prod.ext
      (Prod.ext ((congrArg Prod.fst h4 :).trans (congrArg (fun z : FamilyVector n l => z.1.1) h2 :))
        (congrArg (fun z : FamilyVector n l => z.1.2) h2 :))
      (Prod.ext ((congrArg Prod.snd h4 :).trans
          (congrArg (fun z : FamilyVector n l => (φ y).2 • z.2.1) h2 :))
        (congrArg (fun z : FamilyVector n l => (φ y).2 • z.2.2) h2 :))⟩
  have hS₀ : q₀.1.2 = (ind y₀.2.1, y₀.2.2) := by
    conv_rhs => rw [← hy₀e]
    exact Prod.ext (wallFun_proj hq₀).2.1.symm rfl
  have hqlim : Tendsto
      (fun y => (((g y).1.1, (φ y).2 • (g y).1.2), ((g y).2.1, extendZero R (φ y).1)))
      (U : Filter _) (𝓝 ((q₀.1.1, a • q₀.1.2), (q₀.2.1, extendZero R w))) := by
    have hvS : Tendsto (fun y => (φ y).2 • (g y).1.2) (U : Filter _) (𝓝 (a • q₀.1.2)) := by
      rw [hS₀]
      refine ha.smul ((((hind.comp continuous_fst).prodMk continuous_snd).tendsto y₀.2).comp hy2
        |>.congr' (hS.mono fun y hy => hy.symm))
    exact (hlim'.fst_nhds.prodMk_nhds hvS).prodMk_nhds
      (hlim'.snd_nhds.prodMk_nhds
        (((continuous_pi fun b => by
          by_cases hb : b < R
          · simpa [extendZero, hb] using continuous_apply (⟨b, hb⟩ : Fin R)
          · simpa [extendZero, hb] using continuous_const :
          Continuous (extendZero R)).tendsto w).comp hw))
  have hlimmem : ((q₀.1.1, a • q₀.1.2), (q₀.2.1, extendZero R w)) ∈ wallSource p i j β := by
    obtain ⟨x, v, v', ev, -, hsm⟩ := exists_smul_add (p.2.1 i.succ) β hzS₀ hzS₀ rfl a 0
    refine mem_wallSource_iff.2 ⟨_, hsm, ?_, ?_⟩
    · simp [← eS₀]
    · have hxx : x = x₀ := by rw [hx₀, ev]
      show (x, _) ∈ _
      rw [hxx]
      refine (hreg.isClosed_vectors x₀).mem_of_tendsto
        ((continuous_snd.tendsto _).comp hqlim) ?_
      filter_upwards [hlab] with y hy
      show (x₀, ((g y).2.1, extendZero R (φ y).1)) ∈ _
      have he : extendZero R (φ y).1 = (φ y).2 • (g y).2.2 := by
        conv_rhs => rw [← hext _ hy]
        funext b
        by_cases hb : b < R <;> simp [φ, extendZero, hb]
      rw [he]
      simpa using hreg.smul_add x₀ _ _ _ hy hy (φ y).2 0
  have hwy : (wallImage p i j β ((q₀.1.1, a • q₀.1.2), (q₀.2.1, extendZero R w))).2 =
      a • y₀.2 := by
    refine tendsto_nhds_unique ?_ (hscale.congr' (hscaled.mono fun y hy =>
      (congrArg Prod.snd hy.2).symm))
    have h1 := (continuousOn_wallFun _ hlimmem).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hqlim, hscaled.mono fun y hy => hy.1⟩)
    exact h1.snd_nhds.prodMk_nhds (((continuous_snd.comp
      (continuous_snd.comp continuous_fst)).tendsto _).comp hqlim)
  have huniq : extendZero R w = a • q₀.2.2 := by
    obtain ⟨h3, h4⟩ := wallFun_smul_add hreg hq₀ hq₀ rfl rfl a 0
    simp only [zero_smul, add_zero] at h3 h4
    have := injOn_wallImage hlimmem h3 (Prod.ext (Prod.ext
      (wallFun_fst_eq hlimmem h3 rfl rfl) rfl) ?_)
    · exact congrArg (fun z => z.2.2) this
    · rw [hwy]
      conv_lhs => rw [← hy₀e]
      exact Prod.ext (congrArg Prod.snd h4).symm rfl
  have hw' : w = a • res q₀.2.2 := funext fun b => by
    simpa [extendZero, res] using congrFun huniq (b : ℕ)
  have hapos : 0 < a := by
    by_contra hcon
    have hnn : 0 ≤ a := ge_of_tendsto' ha fun y => (hφ y).1.2.1
    obtain rfl : a = 0 := le_antisymm (not_lt.1 hcon) hnn
    simp [hw'] at hsum
  have hu : Tendsto (fun y => (g y).2.2) (U : Filter _) (𝓝 q₀.2.2) := by
    have h1 : Tendsto (fun y => res (g y).2.2) (U : Filter _) (𝓝 (res q₀.2.2)) := by
      have h := (ha.inv₀ hapos.ne').smul hw
      rw [hw', inv_smul_smul₀ hapos.ne'] at h
      refine h.congr fun y => ?_
      simp only [φ, inv_inv, smul_inv_smul₀ (hN y).ne']
    have hc' : Continuous (extendZero R) := continuous_pi fun b => by
      by_cases hb : b < R
      · simpa [extendZero, hb] using continuous_apply (⟨b, hb⟩ : Fin R)
      · simpa [extendZero, hb] using continuous_const
    rw [← hext q₀.2 hv₀]
    exact ((hc'.tendsto _).comp h1).congr' (hlab.mono fun y hy => hext _ hy)
  show Tendsto g (U : Filter _) (𝓝 q₀)
  have hvS : Tendsto (fun y => (g y).1.2) (U : Filter _) (𝓝 q₀.1.2) := by
    rw [hS₀]
    exact (((hind.comp continuous_fst).prodMk continuous_snd).tendsto y₀.2).comp hy2
      |>.congr' (hS.mono fun y hy => hy.symm)
  exact (hlim'.fst_nhds.prodMk_nhds hvS).prodMk_nhds (hlim'.snd_nhds.prodMk_nhds hu)

/-- Over a point of the stratum the wall is on the link the restriction of a smooth map of
finitely many coordinates, with derivative the map of vectors and injective on those of the link. -/
theorem exists_smooth_left (hreg : IsRegularLink X i j) {q₀ : FamilyVector n l × PointVector}
    (hq₀ : q₀ ∈ wallSource p i j β) :
    ∃ (r r' : ℕ) (Ψ : (Fin r → ℝ) → Fin r' → ℝ), ContDiff ℝ ∞ Ψ ∧
      ∀ q ∈ wallSource p i j β, q.1.1 = q₀.1.1 → ∃ e u : Fin r → ℝ,
        q.2 = (extendZero r e, extendZero r u) ∧
        (wallFun p i j β q).1 = extendZero r' (Ψ e) ∧
        wallFun p i j β ((q.1.1, 0), q.2) =
          (extendZero r' (Ψ e), extendZero r' (fderiv ℝ Ψ e u)) ∧
        ∀ u' : Fin r → ℝ, ((q.1.1, 0), (q.2.1, extendZero r u')) ∈ wallSource p i j β →
          fderiv ℝ Ψ e u' = fderiv ℝ Ψ e u → u' = u := by
  obtain ⟨U, -, hU, r, r', Ψ, hΨ, hr⟩ :=
    (p.2.2.2.1 i j β).choose_spec.2.2.2.2.2.2 _ (zero_mem_wallSource hreg hq₀)
  refine ⟨r, r', Ψ q₀.1.1, hΨ.1 _ hU, fun q hq hs => ?_⟩
  have hq0 : ((q.1.1, 0), q.2) ∈ wallSource p i j β := by
    obtain ⟨zS, hS, e1, hv⟩ := mem_wallSource_iff.1 hq
    refine mem_wallSource_iff.2 ⟨_, exists_zero_vector (p.2.1 i.succ) β hS, ?_, hv⟩
    rw [e1]
  obtain ⟨e, u, he, hval⟩ := hr _ hq0 (hs.symm ▸ hU) rfl
  change wallFun p i j β ((q.1.1, 0), q.2) = _ at hval
  change q.2 = _ at he
  rw [hs] at hval
  refine ⟨e, u, he, ?_, hs ▸ hval, fun u' hu' hd => ?_⟩
  · rw [← wallFun_fst_eq hq0 hq rfl rfl, hs, hval]
  · obtain ⟨e', u'', he', hval'⟩ := hr _ hu' (hs.symm ▸ hU) rfl
    change wallFun p i j β ((q.1.1, 0), (q.2.1, extendZero r u')) = _ at hval'
    change (q.2.1, extendZero r u') = _ at he'
    rw [he] at he'
    obtain rfl : e = e' := extendZero_injective r (congrArg Prod.fst he' :)
    obtain rfl : u' = u'' := extendZero_injective r (congrArg Prod.snd he' :)
    change _ = (extendZero r' (Ψ q.1.1 e), extendZero r' (fderiv ℝ (Ψ q.1.1) e u')) at hval'
    rw [hs, hd, ← hval, ← hs] at hval'
    have heq : ((q.1.1, (0 : (ℕ → ℝ) × (Fin n → ℝ))), (q.2.1, extendZero r u')) =
        ((q.1.1, 0), q.2) := injOn_wallImage hu' hq0 (Prod.ext (Prod.ext
          (congrArg Prod.fst hval' :) rfl)
          (Prod.ext (congrArg Prod.snd hval' :) rfl))
    refine extendZero_injective r ?_
    have h2 := congrArg (fun z : FamilyVector n l × PointVector => z.2.2) heq
    exact h2.trans (congrArg Prod.snd he)

end CobordismSingularities.Extend
