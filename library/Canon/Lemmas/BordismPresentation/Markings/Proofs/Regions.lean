/-
The regions into which collared curves cut a closed oriented surface, as images of typed surfaces.
-/
import Canon.Lemmas.BordismPresentation.Markings.Decomposition.Circles
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CollaredType

/-!
# The regions of a surface cut along curves

Let disjoint curves of a closed orientable surface be the middle circles of disjoint annuli.  A
component of their complement is, with the middle halves of the annuli removed, a compact surface
of some type `(g, n, 0)` with one boundary circle for each side of a curve in the component; and
pushing these circles back onto the curves maps it onto the closure of the component.

## Main definitions

* `BordismPresentation.Markings.RegionModel`: such a surface with its map.

## Main results

* `BordismPresentation.Markings.nonempty_regionModel`
-/

noncomputable section

open Set Topology Surface Filter Function

namespace BordismPresentation.Markings

variable {Y : Type} [TopologicalSpace Y] {ι : Type}

/-- The sign of a side. -/
def sideSign (s : Bool) : ℝ := if s then 1 else -1

/-- A sign is one or minus one. -/
theorem sideSign_mul_self (s : Bool) : sideSign s * sideSign s = 1 := by
  cases s <;> simp [sideSign]

/-- A surface of type `(g, n, 0)` mapped onto the closure of a region `V` cut off by the curves
`γ`: its `n` boundary circles go onto the curves beside `V`, one for each side in `V`, and the
rest bijectively onto `V`. -/
structure RegionModel (γ : ι → Circle → Y) (V : Set Y) where
  /-- The surface. -/
  carrier : Set Y
  /-- The sides of curves in the region. -/
  sides : Set (ι × Bool)
  /-- The genus of the surface. -/
  genus : ℕ
  /-- The boundary circles. -/
  rim : sides → Circle → carrier
  /-- The map onto the closure of the region. -/
  toFun : carrier → Y
  isCompact : IsCompact carrier
  isOfType : IsOfType ↥carrier genus (Nat.card sides) 0
  continuous_rim : ∀ e, Continuous (rim e)
  injective_rim : ∀ e, Injective (rim e)
  disjoint_rim : Pairwise fun e e' => Disjoint (range (rim e)) (range (rim e'))
  not_isPlanarAt_rim : ∀ e z, ¬ IsPlanarAt (rim e z)
  exists_rim : ∀ x, ¬ IsPlanarAt x → ∃ e z, x = rim e z
  continuous : Continuous toFun
  injOn : InjOn toFun {x | IsPlanarAt x}
  image_eq : toFun '' {x | IsPlanarAt x} = V
  apply_rim : ∀ e z, toFun (rim e z) = γ e.1.1 z
  range_eq : range toFun = closure V
  isOpen_union : ∀ i, (i, true) ∈ sides → (i, false) ∈ sides → IsOpen (V ∪ range (γ i))

variable {κ : ι → Circle × ℝ → Y} (hκ : ∀ i, IsOpenEmbedding (κ i))
  (hκd : Pairwise fun i j => Disjoint (range (κ i)) (range (κ j)))

include hκ hκd in
/-- A point of the annuli has one place in them. -/
theorem collar_inj {i j : ι} {p p' : Circle × ℝ} (h : κ i p = κ j p') : i = j ∧ p = p' := by
  obtain rfl : i = j := by_contra fun hne =>
    disjoint_left.1 (hκd hne) (mem_range_self p) ⟨p', h.symm⟩
  exact ⟨rfl, (hκ i).injective h⟩

variable [T2Space Y] [Finite ι]

include hκ hκd in
/-- A change of the heights which moves nothing far from the middle circles extends to the
surface. -/
theorem exists_extend {f : ℝ → ℝ} (hf : ∀ t, 2 ≤ |t| → f t = t) :
    ∃ q : Y → Y, (∀ i z t, q (κ i (z, t)) = κ i (z, f t)) ∧
      (∀ y, (∀ i z t, κ i (z, t) ≠ y) → q y = y) ∧
      ∀ y, (∀ i z t, κ i (z, t) = y → ContinuousAt f t) → ContinuousAt q y := by
  classical
  let g : (ι × Circle × ℝ) → Y := fun a => κ a.1 (a.2.1, f a.2.2)
  let q : Y → Y := fun y =>
    if h : ∃ a : ι × Circle × ℝ, κ a.1 a.2 = y then g h.choose else y
  have hq : ∀ i z t, q (κ i (z, t)) = κ i (z, f t) := fun i z t => by
    have h : ∃ a : ι × Circle × ℝ, κ a.1 a.2 = κ i (z, t) := ⟨(i, z, t), rfl⟩
    simp only [q, dif_pos h]
    obtain ⟨h1, h2⟩ := collar_inj hκ hκd h.choose_spec
    show κ h.choose.1 (h.choose.2.1, f h.choose.2.2) = _
    rw [h2, h1]
  have hq' : ∀ y, (∀ i z t, κ i (z, t) ≠ y) → q y = y := fun y hy =>
    dif_neg fun ⟨a, ha⟩ => hy a.1 a.2.1 a.2.2 ha
  refine ⟨q, hq, hq', fun y hy => ?_⟩
  by_cases h : ∃ i z t, κ i (z, t) = y
  · obtain ⟨i, z, t, rfl⟩ := h
    rw [← (hκ i).continuousAt_iff]
    refine ContinuousAt.congr ?_ (Eventually.of_forall fun p => (hq i p.1 p.2).symm)
    exact (hκ i).continuous.continuousAt.comp
      (continuousAt_fst.prodMk ((hy i z t rfl).comp continuousAt_snd))
  · push Not at h
    set A := ⋃ i, κ i '' ((univ : Set Circle) ×ˢ Icc (-2 : ℝ) 2) with hA
    have hAc : IsClosed A := isClosed_iUnion_of_finite fun i =>
      ((isCompact_univ.prod isCompact_Icc).image (hκ i).continuous).isClosed
    have hyA : y ∈ Aᶜ := fun hyA => by
      obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hyA
      exact h i p.1 p.2 hp
    refine continuousAt_id.congr ?_
    filter_upwards [hAc.isOpen_compl.mem_nhds hyA] with x hx
    by_cases hx' : ∃ i z t, κ i (z, t) = x
    · obtain ⟨i, z, t, rfl⟩ := hx'
      rw [hq, hf t (le_of_not_gt fun ht => hx (mem_iUnion.2
        ⟨i, (z, t), ⟨mem_univ _, abs_le.1 ht.le⟩, rfl⟩))]
      rfl
    · push Not at hx'
      exact (hq' x hx').symm

/-- The change of heights which pushes the middle halves onto the middle circles. -/
def collapse (t : ℝ) : ℝ := max 0 (min t (2 * t - 2)) + min 0 (max t (2 * t + 2))

/-- The change of heights which undoes `collapse` off the middle circles. -/
def spread (t : ℝ) : ℝ := if 0 < t then max t (1 + t / 2) else min t (-1 + t / 2)

/-- The collapse moves no height beyond two. -/
theorem collapse_of_two_le {t : ℝ} (h : 2 ≤ |t|) : collapse t = t := by
  rcases le_abs'.1 h with h' | h'
  · rw [collapse, max_eq_left (by rw [min_le_iff]; left; linarith),
      min_eq_right (by rw [max_le_iff]; constructor <;> linarith), max_eq_left (by linarith)]
    ring
  · rw [collapse, min_eq_left (a := t) (by linarith), max_eq_right (by linarith),
      min_eq_left (by rw [le_max_iff]; left; linarith)]
    ring

/-- The spread moves no height beyond two. -/
theorem spread_of_two_le {t : ℝ} (h : 2 ≤ |t|) : spread t = t := by
  rcases le_abs'.1 h with h' | h'
  · rw [spread, if_neg (by linarith), min_eq_left (by linarith)]
  · rw [spread, if_pos (by linarith), max_eq_left (by linarith)]

/-- The collapse of a height beyond one on a side. -/
theorem collapse_mul (s : Bool) {a : ℝ} (ha : 1 ≤ a) :
    collapse (sideSign s * a) = sideSign s * min a (2 * a - 2) := by
  cases s <;> simp only [sideSign, collapse, if_true, Bool.false_eq_true, if_false]
  · rw [max_eq_left (by rw [min_le_iff]; left; linarith), zero_add, neg_one_mul, neg_one_mul,
      show 2 * -a + 2 = -(2 * a - 2) by ring, max_neg_neg]
    exact min_eq_right (neg_nonpos.2 (le_min (by linarith) (by linarith)))
  · rw [one_mul, one_mul, min_eq_left (a := (0 : ℝ)) (by rw [le_max_iff]; left; linarith),
      add_zero]
    exact max_eq_right (le_min (by linarith) (by linarith))

/-- The spread of a positive height on a side. -/
theorem spread_mul (s : Bool) {a : ℝ} (ha : 0 < a) :
    spread (sideSign s * a) = sideSign s * max a (1 + a / 2) := by
  cases s <;> simp only [sideSign, spread, if_true, Bool.false_eq_true, if_false]
  · rw [if_neg (by linarith), neg_one_mul, neg_one_mul,
      show -1 + -a / 2 = -(1 + a / 2) by ring, min_neg_neg]
  · rw [one_mul, one_mul, if_pos ha]

/-- The spread is continuous off the middle. -/
theorem continuousAt_spread {t : ℝ} (ht : t ≠ 0) : ContinuousAt spread t := by
  rcases ht.lt_or_gt with h | h
  · refine ContinuousAt.congr (f := fun u => min u (-1 + u / 2)) (by fun_prop) ?_
    filter_upwards [eventually_lt_nhds h] with u hu
    rw [spread, if_neg (by linarith)]
  · refine ContinuousAt.congr (f := fun u => max u (1 + u / 2)) (by fun_prop) ?_
    filter_upwards [eventually_gt_nhds h] with u hu
    rw [spread, if_pos hu]

/-- A change of heights by a side and a positive factor. -/
theorem exists_sideSign_mul {t : ℝ} (ht : t ≠ 0) : ∃ (s : Bool) (a : ℝ), 0 < a ∧
    t = sideSign s * a := by
  rcases ht.lt_or_gt with h | h
  · exact ⟨false, -t, by linarith, by simp [sideSign]⟩
  · exact ⟨true, t, h, by simp [sideSign]⟩

variable [CompactSpace Y]

include hκ hκd in
/-- A component of the complement of collared curves has a model. -/
theorem nonempty_regionModel [SecondCountableTopology Y] (hY : Canon.HasPlaneCharts Y)
    (hYo : Canon.IsOrientableManifold 2 Y) {γ : ι → Circle → Y}
    (hγ : ∀ i z, κ i (z, 0) = γ i z) {y₀ : Y} (hy₀ : y₀ ∉ ⋃ i, range (γ i)) :
    Nonempty (RegionModel γ (connectedComponentIn (⋃ i, range (γ i))ᶜ y₀)) := by
  classical
  set R := (⋃ i, range (γ i))ᶜ with hRdef
  set V := connectedComponentIn R y₀ with hVdef
  have hγc : ∀ i, Continuous (γ i) := fun i => by
    rw [show γ i = fun z => κ i (z, 0) from funext fun z => (hγ i z).symm]
    exact (hκ i).continuous.comp (by fun_prop)
  have hR : IsOpen R :=
    (isClosed_iUnion_of_finite fun i => (isCompact_range (hγc i)).isClosed).isOpen_compl
  have hVo : IsOpen V := by
    choose c hc using hY
    let _ : ChartedSpace ℂ Y :=
      { atlas := range c, chartAt := c, mem_chart_source := hc, chart_mem_atlas := mem_range_self }
    have : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace ℂ Y
    exact hR.connectedComponentIn
  have hVR : V ⊆ R := connectedComponentIn_subset _ _
  have hRiff : ∀ i z t, κ i (z, t) ∈ R ↔ t ≠ 0 := by
    intro i z t
    simp only [hRdef, mem_compl_iff, mem_iUnion, mem_range, ← hγ, not_exists]
    refine ⟨fun h ht => h i z (ht ▸ rfl), fun ht j w h => ?_⟩
    obtain ⟨rfl, h'⟩ := collar_inj hκ hκd h
    exact ht (congrArg Prod.snd h').symm
  -- the two halves of an annulus
  let half : ι → Bool → Set Y := fun i s =>
    κ i '' ((univ : Set Circle) ×ˢ {t | 0 < sideSign s * t})
  let sides : Set (ι × Bool) := {e | half e.1 e.2 ⊆ V}
  have hside : ∀ i s z a, 0 < a → (κ i (z, sideSign s * a) ∈ V ↔ (i, s) ∈ sides) := by
    intro i s z a ha
    have hm : κ i (z, sideSign s * a) ∈ half i s := by
      refine mem_image_of_mem _ ⟨mem_univ _, ?_⟩
      show 0 < sideSign s * (sideSign s * a)
      rwa [← mul_assoc, sideSign_mul_self, one_mul]
    refine ⟨fun h => ?_, fun h => h hm⟩
    have hc : IsPreconnected (half i s) := by
      refine (isPreconnected_univ.prod ?_).image _ (hκ i).continuous.continuousOn
      cases s
      · convert isPreconnected_Iio (a := (0 : ℝ)) using 1
        ext; simp [sideSign]
      · convert isPreconnected_Ioi (a := (0 : ℝ)) using 1
        ext; simp [sideSign]
    refine (hc.subset_connectedComponentIn hm ?_).trans (connectedComponentIn_eq h).symm.subset
    rintro _ ⟨⟨w, t⟩, ⟨-, ht⟩, rfl⟩
    exact (hRiff i w t).2 fun ht0 => by simp [ht0] at ht
  -- the closure of the region
  have hcl : ∀ y ∈ closure V, y ∈ V ∨ ∃ i s z, (i, s) ∈ sides ∧ κ i (z, 0) = y := by
    intro y hy
    by_cases hyR : y ∈ R
    · left
      exact ((isPreconnected_connectedComponentIn (F := R) (x := y₀)).subset_closure
        (subset_insert y V) (insert_subset hy subset_closure)).subset_connectedComponentIn
          (mem_insert_of_mem _ (mem_connectedComponentIn hy₀)) (insert_subset hyR hVR)
          (mem_insert _ _)
    · right
      simp only [hRdef, mem_compl_iff, not_not, mem_iUnion, mem_range] at hyR
      obtain ⟨i, z, rfl⟩ := hyR
      obtain ⟨_, ⟨⟨w, t⟩, rfl⟩, hV⟩ := mem_closure_iff_nhds.1 hy _
        ((hκ i).isOpen_range.mem_nhds ⟨(z, 0), hγ i z⟩)
      obtain ⟨s, a, ha, rfl⟩ := exists_sideSign_mul ((hRiff i w t).1 (hVR hV))
      exact ⟨i, s, z, (hside i s w a ha).1 hV, hγ i z⟩
  have hlim : ∀ i s (z : Circle) (S : Set Y) (b : ℝ),
      (∀ a, 0 < a → κ i (z, sideSign s * (b + a)) ∈ S) → κ i (z, sideSign s * b) ∈ closure S := by
    intro i s z S b hS
    refine mem_closure_of_tendsto (f := fun a : ℝ => κ i (z, sideSign s * (b + a)))
      (b := 𝓝[>] (0 : ℝ)) ?_ ?_
    · have hc : Continuous fun a : ℝ => κ i (z, sideSign s * (b + a)) :=
        (hκ i).continuous.comp (by fun_prop)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha using hS a ha
  -- the surface
  set K := {y ∈ V | ∀ i z t, κ i (z, t) = y → 1 ≤ |t|} with hKdef
  have hKκ : ∀ i s z a, 0 ≤ a → (κ i (z, sideSign s * a) ∈ K ↔ (i, s) ∈ sides ∧ 1 ≤ a) := by
    intro i s z a ha
    have habs : |sideSign s * a| = a := by cases s <;> simp [sideSign, abs_of_nonneg ha]
    constructor
    · rintro ⟨hV, h⟩
      have h1 := h i z _ rfl
      rw [habs] at h1
      exact ⟨(hside i s z a (by linarith)).1 hV, h1⟩
    · rintro ⟨he, h1⟩
      refine ⟨(hside i s z a (by linarith)).2 he, fun j w t h => ?_⟩
      obtain ⟨-, h'⟩ := collar_inj hκ hκd h
      rwa [show t = _ from congrArg Prod.snd h', habs]
  have hKeq : K = closure V \ ⋃ i, κ i '' ((univ : Set Circle) ×ˢ Ioo (-1 : ℝ) 1) := by
    ext y
    constructor
    · rintro ⟨hV, h⟩
      refine ⟨subset_closure hV, fun hy => ?_⟩
      obtain ⟨i, ⟨z, t⟩, ⟨-, ht⟩, e⟩ := mem_iUnion.1 hy
      exact absurd (h i z t e) (not_le.2 (abs_lt.2 ht))
    · rintro ⟨hy, hn⟩
      rcases hcl y hy with hV | ⟨i, s, z, -, rfl⟩
      · exact ⟨hV, fun i z t e => le_of_not_gt fun ht =>
          hn (mem_iUnion.2 ⟨i, (z, t), ⟨mem_univ _, abs_lt.1 ht⟩, e⟩)⟩
      · have h0 : (z, (0 : ℝ)) ∈ (univ : Set Circle) ×ˢ Ioo (-1 : ℝ) 1 := ⟨mem_univ _, by norm_num⟩
        exact absurd (mem_iUnion.2 ⟨i, mem_image_of_mem (κ i) h0⟩) hn
  have hKc : IsCompact K := by
    rw [hKeq]
    exact (isClosed_closure.sdiff (isOpen_iUnion fun i =>
      (hκ i).isOpenMap _ (isOpen_univ.prod isOpen_Ioo))).isCompact
  -- the collapse and its inverse
  obtain ⟨q, hqκ, hq', hqc⟩ := exists_extend hκ hκd (f := collapse) fun t => collapse_of_two_le
  obtain ⟨p, hpκ, hp', hpc⟩ := exists_extend hκ hκd (f := spread) fun t => spread_of_two_le
  have hcol : Continuous collapse := by unfold collapse; fun_prop
  have hqcont : Continuous q :=
    continuous_iff_continuousAt.2 fun y => hqc y fun i z t _ => hcol.continuousAt
  -- off the rim the surface is the region
  set Ko := {y ∈ V | ∀ i z t, κ i (z, t) = y → 1 < |t|} with hKodef
  have hKoK : Ko ⊆ K := fun y hy => ⟨hy.1, fun i z t e => (hy.2 i z t e).le⟩
  have habs : ∀ (s : Bool) (a : ℝ), 0 < a → |sideSign s * a| = a := fun s a ha => by
    cases s <;> simp [sideSign, abs_of_pos ha]
  have hp1 : ∀ y ∈ V, p y ∈ Ko ∧ q (p y) = y := by
    intro y hy
    by_cases h : ∃ i z t, κ i (z, t) = y
    · obtain ⟨i, z, t, rfl⟩ := h
      obtain ⟨s, a, ha, rfl⟩ := exists_sideSign_mul ((hRiff i z t).1 (hVR hy))
      have hb : 1 < max a (1 + a / 2) := lt_max_of_lt_right (by linarith)
      rw [hpκ, spread_mul s ha]
      refine ⟨⟨(hside i s z _ (by linarith)).2 ((hside i s z a ha).1 hy), fun j w u e => ?_⟩, ?_⟩
      · obtain ⟨-, h'⟩ := collar_inj hκ hκd e
        rw [show u = _ from congrArg Prod.snd h', habs s _ (by linarith)]
        exact hb
      · rw [hqκ, collapse_mul s hb.le]
        congr 3
        rcases le_total a 2 with h2 | h2
        · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
          ring
        · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    · push Not at h
      rw [hp' y h]
      exact ⟨⟨hy, fun i z t e => absurd e (h i z t)⟩, hq' y h⟩
  have hq1 : ∀ y ∈ Ko, q y ∈ V ∧ p (q y) = y := by
    rintro y ⟨hy, hy1⟩
    by_cases h : ∃ i z t, κ i (z, t) = y
    · obtain ⟨i, z, t, rfl⟩ := h
      obtain ⟨s, a, ha, rfl⟩ := exists_sideSign_mul ((hRiff i z t).1 (hVR hy))
      have ha1 : 1 < a := by simpa [habs s a ha] using hy1 i z _ rfl
      have hb : 0 < min a (2 * a - 2) := lt_min ha (by linarith)
      rw [hqκ, collapse_mul s ha1.le]
      refine ⟨(hside i s z _ hb).2 ((hside i s z a ha).1 hy), ?_⟩
      rw [hpκ, spread_mul s hb]
      congr 3
      rcases le_total a 2 with h2 | h2
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    · push Not at h
      rw [hq' y h]
      exact ⟨hy, hp' y h⟩
  have hpV : p '' V = Ko := Subset.antisymm (image_subset_iff.2 fun y hy => (hp1 y hy).1)
    fun y hy => ⟨q y, (hq1 y hy).1, (hq1 y hy).2⟩
  have hKconn : IsConnected K := by
    have hVc : IsConnected V := isConnected_connectedComponentIn_iff.2 hy₀
    have hpon : ContinuousOn p V := fun y hy => (hpc y fun i z t e =>
      continuousAt_spread ((hRiff i z t).1 (e ▸ hVR hy))).continuousWithinAt
    refine ((hVc.image p hpon).subset_closure (hpV ▸ hKoK) fun y hy => ?_)
    rw [hpV]
    by_cases h : y ∈ Ko
    · exact subset_closure h
    · simp only [hKodef, mem_ofPred_eq, not_and, not_forall, not_lt] at h
      obtain ⟨i, z, t, rfl, ht⟩ := h hy.1
      obtain ⟨s, a, ha, rfl⟩ := exists_sideSign_mul ((hRiff i z t).1 (hVR hy.1))
      rw [habs s a ha] at ht
      obtain ⟨he, h1⟩ := (hKκ i s z a ha.le).1 hy
      refine hlim i s z Ko a fun c hc => ⟨(hside i s z _ (by linarith)).2 he, fun j w u e => ?_⟩
      obtain ⟨-, h'⟩ := collar_inj hκ hκd e
      rw [show u = _ from congrArg Prod.snd h', habs s _ (by linarith)]
      linarith
  -- the collars of the rim
  let σ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (Homeomorph.addRight
    ((orderIsoIooNegOneOne ℝ).symm ⟨0, by norm_num⟩)).trans (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hσ0 : (σ 0 : ℝ) = 0 := by simp [σ]
  have hσpos : ∀ t, 0 ≤ (σ t : ℝ) ↔ 0 ≤ t := fun t => by
    have hm : StrictMono fun t => (σ t : ℝ) := fun a b hab =>
      (orderIsoIooNegOneOne ℝ).strictMono (show Homeomorph.addRight _ a < Homeomorph.addRight _ b
        by simpa using hab)
    have := hm.le_iff_le (a := 0) (b := t)
    simpa [hσ0] using this
  let τ : sides → Circle × ℝ → Y := fun e x =>
    κ e.1.1 (x.1, sideSign e.1.2 * (1 + (σ x.2 : ℝ)))
  have hpos : ∀ t, 0 < 1 + (σ t : ℝ) := fun t => by linarith [(σ t).2.1]
  have hτ : ∀ e, IsOpenEmbedding (τ e) := fun e => by
    refine (hκ _).comp (IsOpenEmbedding.prodMap (f := fun z : Circle => z)
      (g := fun t : ℝ => sideSign e.1.2 * (1 + (σ t : ℝ))) IsOpenEmbedding.id ?_)
    have h1 : IsOpenEmbedding fun t : ℝ => (σ t : ℝ) :=
      isOpen_Ioo.isOpenEmbedding_subtypeVal.comp σ.isOpenEmbedding
    exact ((Homeomorph.mulLeft₀ (sideSign e.1.2) (by cases e.1.2 <;> simp [sideSign]))
      |>.isOpenEmbedding.comp ((Homeomorph.addLeft (1 : ℝ)).isOpenEmbedding.comp h1))
  have hτd : Pairwise fun e e' => Disjoint (range (τ e)) (range (τ e')) := by
    rintro ⟨⟨i, s⟩, he⟩ ⟨⟨j, s'⟩, he'⟩ hne
    refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨x', h⟩
    obtain ⟨hij, h'⟩ := collar_inj hκ hκd h
    refine hne (Subtype.ext (Prod.ext hij.symm ?_))
    have h2 : sideSign s' * _ = sideSign s * _ := congrArg Prod.snd h'
    have := hpos x.2
    have := hpos x'.2
    cases s <;> cases s' <;> simp [sideSign] at h2 ⊢ <;> linarith
  have hrimmem : ∀ (e : sides) (z : Circle), κ e.1.1 (z, sideSign e.1.2 * 1) ∈ K := fun e z =>
    (hKκ _ _ z 1 zero_le_one).2 ⟨e.2, le_rfl⟩
  obtain ⟨g, n, hgn, hnp⟩ := exists_isOfType_of_collars hY hYo hτ hτd hKc hKconn
    (fun e x => (hKκ _ _ x.1 _ (hpos x.2).le).trans
      ⟨fun h => (hσpos _).1 (by linarith [h.2]),
        fun h => ⟨e.2, by linarith [(hσpos _).2 h]⟩⟩) fun y hy => by
      by_cases h : y ∈ Ko
      · left
        have hopen : IsOpen (V \ ⋃ i, κ i '' ((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1)) :=
          hVo.sdiff (isClosed_iUnion_of_finite fun i =>
            ((isCompact_univ.prod isCompact_Icc).image (hκ i).continuous).isClosed)
        refine mem_interior.2 ⟨_, fun x hx => ⟨hx.1, fun i z t e => le_of_not_gt fun ht =>
          hx.2 (mem_iUnion.2 ⟨i, (z, t), ⟨mem_univ _, abs_le.1 ht.le⟩, e⟩)⟩, hopen, h.1,
          fun hy' => ?_⟩
        obtain ⟨i, ⟨z, t⟩, ⟨-, ht⟩, e⟩ := mem_iUnion.1 hy'
        exact absurd (h.2 i z t e) (not_lt.2 (abs_le.2 ht))
      · simp only [hKodef, mem_ofPred_eq, not_and, not_forall, not_lt] at h
        obtain ⟨i, z, t, rfl, ht⟩ := h hy.1
        obtain ⟨s, a, ha, rfl⟩ := exists_sideSign_mul ((hRiff i z t).1 (hVR hy.1))
        rw [habs s a ha] at ht
        obtain ⟨he, h1⟩ := (hKκ i s z a ha.le).1 hy
        exact Or.inr ⟨⟨(i, s), he⟩, z, by simp [τ, hσ0, le_antisymm ht h1]⟩
  let rim : sides → Circle → K := fun e z => ⟨_, hrimmem e z⟩
  have hrimτ : ∀ e z, (rim e z : Y) = τ e (z, 0) := fun e z => by simp [rim, τ, hσ0]
  have hrim : ∀ x : K, ¬ IsPlanarAt x ↔ ∃ e z, x = rim e z := fun x =>
    (hnp x).trans (exists₂_congr fun e z => by rw [Subtype.ext_iff, hrimτ, eq_comm])
  have hplan : {x : K | IsPlanarAt x} = Subtype.val ⁻¹' Ko := by
    ext x
    rw [mem_ofPred_eq, ← not_not (a := IsPlanarAt x), hrim]
    constructor
    · intro h
      refine ⟨x.2.1, fun i z t e => lt_of_le_of_ne (x.2.2 i z t e) fun ht => h ?_⟩
      obtain ⟨s, a, ha, rfl⟩ := exists_sideSign_mul ((hRiff i z t).1 (e ▸ hVR x.2.1))
      rw [habs s a ha] at ht
      subst ht
      exact ⟨⟨(i, s), ((hKκ i s z 1 zero_le_one).1 (e ▸ x.2)).1⟩, z, Subtype.ext e.symm⟩
    · rintro h ⟨e, z, rfl⟩
      have := h.2 _ z _ rfl
      rw [habs _ 1 one_pos] at this
      exact lt_irrefl _ this
  have hinjrim : ∀ e, Injective (rim e) := fun e z w h =>
    congrArg Prod.fst ((hκ _).injective (congrArg Subtype.val h))
  have hrd : Pairwise fun e e' => Disjoint (range (rim e)) (range (rim e')) := fun e e' hne => by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, h⟩
    exact disjoint_left.1 (hτd hne) ⟨(z, 0), (hrimτ e z).symm⟩
      ⟨(w, 0), (hrimτ e' w).symm.trans (congrArg Subtype.val h)⟩
  have hrc : ∀ e, Continuous (rim e) := fun e =>
    ((hκ _).continuous.comp (by fun_prop)).subtype_mk _
  have hqrim : ∀ e z, q (rim e z : Y) = γ e.1.1 z := fun e z => by
    show q (κ _ _) = _
    rw [hqκ, collapse_mul _ le_rfl, ← hγ]
    norm_num
  have himg : (fun x : K => q x) '' {x | IsPlanarAt x} = V := by
    rw [hplan]
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hq1 x hx).1
    · exact fun hv => ⟨⟨p v, hKoK (hp1 v hv).1⟩, (hp1 v hv).1, (hp1 v hv).2⟩
  refine ⟨⟨K, sides, g, rim, fun x => q x, hKc, ?_, hrc, hinjrim, hrd,
    fun e z => (hrim _).2 ⟨e, z, rfl⟩, fun x hx => (hrim x).1 hx,
    hqcont.comp continuous_subtype_val, ?_, himg, hqrim, ?_, fun i ht hf => ?_⟩⟩
  · have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    rwa [card_eq_of_circles hgn hrc hinjrim hrd (fun e z => (hrim _).2 ⟨e, z, rfl⟩)
      fun x hx => (hrim x).1 hx]
  · rw [hplan]
    intro x hx x' hx' h
    exact Subtype.ext ((hq1 x hx).2.symm.trans ((congrArg p h).trans (hq1 x' hx').2))
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, rfl⟩
      by_cases hx : IsPlanarAt x
      · exact subset_closure (himg ▸ mem_image_of_mem _ hx)
      · obtain ⟨e, z, rfl⟩ := (hrim x).1 hx
        show q _ ∈ _
        rw [hqrim, ← hγ, show (0 : ℝ) = sideSign e.1.2 * 0 by simp]
        exact hlim _ _ z V 0 fun a ha => (hside _ _ z _ (by linarith)).2 e.2
    · rcases hcl y hy with hV | ⟨i, s, z, he, rfl⟩
      · obtain ⟨x, -, hx⟩ := himg.symm.subset hV
        exact ⟨x, hx⟩
      · exact ⟨rim ⟨(i, s), he⟩ z, by rw [hγ]; exact hqrim ⟨(i, s), he⟩ z⟩
  · have hU : V ∪ range (γ i) = V ∪ range (κ i) := by
      refine Subset.antisymm (union_subset_union_right _ ?_) (union_subset subset_union_left ?_)
      · rintro _ ⟨z, rfl⟩
        exact ⟨(z, 0), hγ i z⟩
      · rintro _ ⟨⟨z, t⟩, rfl⟩
        by_cases h0 : t = 0
        · exact Or.inr ⟨z, by rw [h0, hγ]⟩
        · obtain ⟨s, a, ha, rfl⟩ := exists_sideSign_mul h0
          exact Or.inl ((hside i s z a ha).2 (by cases s <;> assumption))
    rw [hU]
    exact hVo.union (hκ i).isOpen_range

end BordismPresentation.Markings
