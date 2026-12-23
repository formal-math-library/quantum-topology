import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.CobordismProgram.LongManifold.CutFunction
import Canon.Lemmas.CobordismProgram.LongManifold.Cylinder

/-!
# Long manifolds with cuts

The simplices of the spaces of long manifolds with cuts: a smooth family over the extended
simplex of structured manifolds in `ℝ × ℝ^∞`, proper over the line and the parameters, with
smooth regular heights `cuts`, any two of which are everywhere equal or everywhere different.
Pulling back along the flattening of the line at the cuts, and along the paths to it from the
identity, makes it a cylinder near each cut.

## Main definitions

* `CobordismProgram.LongManifold.LongCuts F E d p l`: long manifolds with `p + 1` cuts over the
  extended `l`-simplex, with `spatial` and `reindex`.
* `CobordismProgram.LongManifold.LongCuts.IsStraight`: a cylinder near each cut.
* `CobordismProgram.LongManifold.LongCuts.flatten c`: the pullback along the path, at the times
  given by the values `c` at the vertices.

## Main results

* `LongCuts.flatten_spatial`, `LongCuts.flatten_zero`, `LongCuts.isStraight_flatten_one`,
  `LongCuts.isStraight_flatten`.
-/

open Bundle HigherBord Set

open scoped ContDiff

noncomputable section

namespace CobordismProgram.LongManifold

/-- The affine retraction of `ℝ^(l+1)` onto the extended simplex. -/
def simplexRetraction (l : ℕ) (e : Fin (l + 1) → ℝ) : ExtSimplex l :=
  ⟨fun i => e i + (1 - ∑ j, e j) / (l + 1), by
    have h : (l : ℝ) + 1 ≠ 0 := by positivity
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ h, add_sub_cancel]⟩

/-- The retraction fixes the extended simplex. -/
theorem simplexRetraction_self {l : ℕ} (s : ExtSimplex l) : simplexRetraction l s.1 = s := by
  refine ExtSimplex.ext (funext fun i => ?_)
  simp [simplexRetraction, s.2]

/-- A smooth function on the extended simplex composed with the retraction is smooth. -/
theorem contDiff_comp_retraction {l : ℕ} {a : ExtSimplex l → ℝ} (ha : ExtSimplex.IsSmooth a) :
    ContDiff ℝ ∞ fun e => a (simplexRetraction l e) := by
  obtain ⟨G, hG, hGa⟩ := ha
  have h : (fun e => a (simplexRetraction l e)) = G ∘ fun e => (simplexRetraction l e).1 :=
    funext fun e => (hGa _).symm
  rw [h]
  exact hG.comp (contDiff_pi.2 fun i => (contDiff_apply ℝ ℝ i).add
    ((contDiff_const.sub (ContDiff.sum fun j _ => contDiff_apply ℝ ℝ j)).div_const _))

variable {X : Type} (F : Type) (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- A smooth family over the extended `l`-simplex of long manifolds with `p + 1` cuts at regular
heights, any two of which are everywhere equal or everywhere different. -/
@[ext]
structure LongCuts (d p l : ℕ) where
  /-- The cuts. -/
  cuts : Fin (p + 1) → ExtSimplex l → ℝ
  /-- The cuts are smooth. -/
  isSmooth_cuts : ∀ j, ExtSimplex.IsSmooth (cuts j)
  /-- The cuts are ordered. -/
  monotone_cuts : ∀ s, Monotone fun j => cuts j s
  /-- Two cuts are everywhere equal or everywhere different. -/
  eq_or_ne : ∀ i j, (∀ s, cuts i s = cuts j s) ∨ ∀ s, cuts i s ≠ cuts j s
  /-- The graph of the structure of the long manifolds. -/
  graph : Set (GraphInf F E 1 l)
  /-- The long manifolds form a structured family. -/
  isFamily : IsStructuredFamily F E d univ graph
  /-- The cuts are regular heights. -/
  regular : ∀ j s, IsRegularLevel graph ((fun _ => cuts j s), s)

variable {F E} {d p p' l m : ℕ}

omit [(x : X) → AddCommGroup (E x)] [(x : X) → Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] in
/-- Being a regular level is pulled back along maps of extended simplices. -/
theorem IsRegularLevel.preimage {G : Set (GraphInf F E 1 l)} {f : Fin (m + 1) → Fin (l + 1)}
    {t : Fin 1 → ℝ} {s : ExtSimplex m} (h : IsRegularLevel G (t, ExtSimplex.map f s)) :
    IsRegularLevel (GraphInf.map f ⁻¹' G) (t, s) := by
  intro z hz hzp
  have h2 : (GraphInf.map f z).1.1.2 = (t, ExtSimplex.map f s) :=
    congrArg (fun q : (Fin 1 → ℝ) × ExtSimplex m => (q.1, ExtSimplex.map f q.2)) hzp
  obtain ⟨w, hw, hwz, hne⟩ := h (GraphInf.map f z) hz h2
  refine ⟨((z.1.1, w.1.2), w.2), ?_, rfl, hne⟩
  have he : GraphInf.map f (((z.1.1, w.1.2), w.2) : GraphInf F E 1 m) = w :=
    Prod.ext (Prod.ext hwz.symm rfl) rfl
  rw [mem_preimage, he]
  exact hw

namespace LongCuts

/-- Pullback along the map of extended simplices of a map of vertex sets. -/
def spatial (f : Fin (m + 1) → Fin (l + 1)) (A : LongCuts F E d p l) : LongCuts F E d p m where
  cuts j s := A.cuts j (ExtSimplex.map f s)
  isSmooth_cuts j := (A.isSmooth_cuts j).comp_map f
  monotone_cuts _ := A.monotone_cuts _
  eq_or_ne i j := (A.eq_or_ne i j).imp (fun h _ => h _) fun h _ => h _
  graph := GraphInf.map f ⁻¹' A.graph
  isFamily := A.isFamily.pullback f
  regular j _ := (A.regular j _).preimage

/-- Selection of cuts along a monotone map of index sets. -/
def reindex (g : Fin (p' + 1) →o Fin (p + 1)) (A : LongCuts F E d p l) : LongCuts F E d p' l where
  cuts j := A.cuts (g j)
  isSmooth_cuts _ := A.isSmooth_cuts _
  monotone_cuts s := (A.monotone_cuts s).comp g.monotone
  eq_or_ne _ _ := A.eq_or_ne _ _
  graph := A.graph
  isFamily := A.isFamily
  regular _ s := A.regular _ s

/-- Pulling back along the identity changes nothing. -/
theorem spatial_id (A : LongCuts F E d p l) : A.spatial id = A := by
  refine LongCuts.ext (funext fun j => funext fun s => congrArg (A.cuts j) (ExtSimplex.map_id s))
    ?_
  ext z
  exact Iff.of_eq (congrArg (· ∈ A.graph) (GraphInf.map_id z))

/-- Pullbacks compose. -/
theorem spatial_comp {k : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (g : Fin (l + 1) → Fin (k + 1))
    (A : LongCuts F E d p k) : A.spatial (g ∘ f) = (A.spatial g).spatial f := by
  refine LongCuts.ext
    (funext fun j => funext fun s => congrArg (A.cuts j) (ExtSimplex.map_comp f g s)) ?_
  ext z
  exact Iff.of_eq (congrArg (· ∈ A.graph) (GraphInf.map_comp f g z))

/-- The cuts are continuous. -/
theorem continuous_cuts (A : LongCuts F E d p l) (j : Fin (p + 1)) : Continuous (A.cuts j) := by
  obtain ⟨G, hG, hGa⟩ := A.isSmooth_cuts j
  exact (hG.continuous.comp continuous_subtype_val).congr hGa

/-- The family is a cylinder near each cut. -/
def IsStraight (A : LongCuts F E d p l) : Prop :=
  ∀ j, IsCylindricalAt A.graph (A.cuts j)

/-- Straightness pulls back along maps of parameters. -/
theorem IsStraight.spatial {A : LongCuts F E d p l} (h : A.IsStraight)
    (f : Fin (m + 1) → Fin (l + 1)) : (A.spatial f).IsStraight := by
  intro j
  obtain ⟨ε, hε, hpos, hiff⟩ := h j
  exact ⟨fun s => ε (ExtSimplex.map f s), hε.comp (ExtSimplex.continuous_map f),
    fun s => hpos _, fun z hz => hiff (GraphInf.map f z) hz⟩

/-- Straightness is kept by forgetting and repeating cuts. -/
theorem IsStraight.reindex {A : LongCuts F E d p l} (h : A.IsStraight)
    (g : Fin (p' + 1) →o Fin (p + 1)) : (A.reindex g).IsStraight := fun _ => h _

/-- A width below a third of each gap between cuts: continuous and positive. -/
theorem exists_width (A : LongCuts F E d p l) :
    ∃ δ : ExtSimplex l → ℝ, Continuous δ ∧ (∀ s, 0 < δ s) ∧
      ∀ (i : Fin p) (s : ExtSimplex l), A.cuts i.succ s ≠ A.cuts i.castSucc s →
        3 * δ s ≤ A.cuts i.succ s - A.cuts i.castSucc s := by
  classical
  let N : Finset (Fin p) := {i | ∀ s, A.cuts i.succ s ≠ A.cuts i.castSucc s}
  have hgap : ∀ i ∈ N, ∀ s, 0 < A.cuts i.succ s - A.cuts i.castSucc s := fun i hi s => by
    have hi' : ∀ s, A.cuts i.succ s ≠ A.cuts i.castSucc s := by simpa [N] using hi
    exact sub_pos.2 (lt_of_le_of_ne (A.monotone_cuts s (Fin.castSucc_lt_succ (i := i)).le)
      (hi' s).symm)
  let D : ExtSimplex l → ℝ :=
    fun s => 1 + ∑ i ∈ N, 3 / (A.cuts i.succ s - A.cuts i.castSucc s)
  have hD : ∀ s, 0 < D s := fun s => by
    have h : 0 ≤ ∑ i ∈ N, 3 / (A.cuts i.succ s - A.cuts i.castSucc s) :=
      Finset.sum_nonneg fun i hi => div_nonneg (by norm_num) (hgap i hi s).le
    simp only [D]
    linarith
  refine ⟨fun s => 1 / D s, continuous_const.div ?_ fun s => (hD s).ne', fun s => by
    have := hD s
    positivity, fun i s hne => ?_⟩
  · exact continuous_const.add (continuous_finsetSum _ fun i hi => continuous_const.div
      ((A.continuous_cuts _).sub (A.continuous_cuts _)) fun s => (hgap i hi s).ne')
  · have hi : i ∈ N := by
      rcases A.eq_or_ne i.succ i.castSucc with h | h
      · exact absurd (h s) hne
      · simpa [N] using h
    have h1 : 3 / (A.cuts i.succ s - A.cuts i.castSucc s) ≤
        ∑ i ∈ N, 3 / (A.cuts i.succ s - A.cuts i.castSucc s) :=
      Finset.single_le_sum
        (f := fun i : Fin p => 3 / (A.cuts i.succ s - A.cuts i.castSucc s))
        (fun j hj => div_nonneg (by norm_num) (hgap j hj s).le) hi
    have h2 : 3 / (A.cuts i.succ s - A.cuts i.castSucc s) ≤ D s := by
      simp only [D]
      linarith
    rw [div_le_iff₀ (hgap i hi s)] at h2
    rw [mul_one_div, div_le_iff₀ (hD s), mul_comm]
    exact h2

/-- The time of the path of flattenings: a smooth step of the affine function with the values
`c` at the vertices, on the retraction. -/
def time (c : Fin (l + 1) → ℝ) (e : Fin (l + 1) → ℝ) : ℝ :=
  Real.smoothTransition (ExtSimplex.affine c (simplexRetraction l e))

/-- The map of heights of the flattening. -/
def flattenMap (A : LongCuts F E d p l) (c : Fin (l + 1) → ℝ) (u : ℝ) (e : Fin (l + 1) → ℝ) : ℝ :=
  cutPath (time c e) (fun j => A.cuts j (simplexRetraction l e)) u

/-- The derivative of the map of heights of the flattening. -/
def flattenSlope (A : LongCuts F E d p l) (c : Fin (l + 1) → ℝ) (u : ℝ) (e : Fin (l + 1) → ℝ) :
    ℝ :=
  cutPathSlope (time c e) (fun j => A.cuts j (simplexRetraction l e)) u

/-- Flattening is a reparametrisation of the time. -/
theorem isReparam_flatten (A : LongCuts F E d p l) (c : Fin (l + 1) → ℝ) :
    IsReparam (A.flattenMap c) (A.flattenSlope c) := by
  refine ⟨contDiff_cutPath ?_ (contDiff_pi.2 fun j => contDiff_comp_retraction (A.isSmooth_cuts j))
    fun i => ?_, fun u s => hasDerivAt_cutPath _ _ u⟩
  · exact Real.smoothTransition.contDiff.comp
      (contDiff_comp_retraction (ExtSimplex.isSmooth_affine c))
  · exact (A.eq_or_ne i.succ i.castSucc).imp (fun h _ => h _) fun h _ => h _

/-- The slope of flattening is not negative. -/
theorem flattenSlope_nonneg (A : LongCuts F E d p l) (c : Fin (l + 1) → ℝ) (u : ℝ)
    (e : Fin (l + 1) → ℝ) : 0 ≤ A.flattenSlope c u e :=
  cutPathSlope_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) _ _

/-- A degenerate value of the flattening is a cut, hence regular. -/
theorem isRegularLevel_of_flattenSlope_eq_zero (A : LongCuts F E d p l) (c : Fin (l + 1) → ℝ)
    (q : (Fin 1 → ℝ) × ExtSimplex l) (h : A.flattenSlope c (q.1 0) q.2.1 = 0) :
    IsRegularLevel A.graph (moveBase (A.flattenMap c) q) := by
  obtain ⟨j, hj⟩ := exists_cutPath_eq_of_slope_eq_zero (A.monotone_cuts _)
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) h
  have he : moveBase (A.flattenMap c) q = ((fun _ => A.cuts j q.2), q.2) := by
    refine Prod.ext (funext fun _ => ?_) rfl
    change A.flattenMap c (q.1 0) q.2.1 = _
    rw [flattenMap, time, hj, simplexRetraction_self]
  rw [he]
  exact A.regular j q.2

/-- The pullback along the flattening path. -/
def flatten (c : Fin (l + 1) → ℝ) (A : LongCuts F E d p l) : LongCuts F E d p l where
  cuts := A.cuts
  isSmooth_cuts := A.isSmooth_cuts
  monotone_cuts := A.monotone_cuts
  eq_or_ne := A.eq_or_ne
  graph := graphMove (A.flattenMap c) (A.flattenSlope c) A.graph
  isFamily := isStructuredFamily_graphMove (A.isReparam_flatten c) (A.flattenSlope_nonneg c)
    (fun _ => ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩) A.isFamily
    (A.isRegularLevel_of_flattenSlope_eq_zero c)
  regular j s := by
    refine isRegularLevel_graphMove (A.isReparam_flatten c) (A.flattenSlope_nonneg c) A.isFamily
      (A.isRegularLevel_of_flattenSlope_eq_zero c) ?_
    have he : moveBase (A.flattenMap c) ((fun _ => A.cuts j s), s) =
        ((fun _ => A.cuts j s), s) := by
      refine Prod.ext (funext fun _ => ?_) rfl
      change A.flattenMap c (A.cuts j s) s.1 = _
      rw [flattenMap, simplexRetraction_self]
      exact cutPath_apply_cut (A.monotone_cuts s) _ j
    rw [he]
    exact A.regular j s

/-- The time is natural in the extended simplex. -/
theorem time_map (f : Fin (m + 1) → Fin (l + 1)) (c : Fin (l + 1) → ℝ) (s : ExtSimplex m) :
    time c (ExtSimplex.map f s).1 = time (c ∘ f) s.1 := by
  rw [time, time, simplexRetraction_self, simplexRetraction_self, ExtSimplex.affine_map]

/-- Flattening commutes with pullback along maps of extended simplices. -/
theorem flatten_spatial (f : Fin (m + 1) → Fin (l + 1)) (c : Fin (l + 1) → ℝ)
    (A : LongCuts F E d p l) : (A.flatten c).spatial f = (A.spatial f).flatten (c ∘ f) := by
  refine LongCuts.ext rfl ?_
  change GraphInf.map f ⁻¹' graphMove _ _ A.graph = graphMove _ _ (GraphInf.map f ⁻¹' A.graph)
  refine preimage_graphMove f (fun u s => ?_) (fun u s => ?_) A.graph
  · rw [flattenMap, flattenMap, time_map, simplexRetraction_self, simplexRetraction_self]
    rfl
  · rw [flattenSlope, flattenSlope, time_map, simplexRetraction_self, simplexRetraction_self]
    rfl

/-- At time zero nothing moves. -/
theorem flatten_zero (A : LongCuts F E d p l) : A.flatten (fun _ => 0) = A := by
  refine LongCuts.ext rfl ?_
  have h0 : ∀ s : ExtSimplex l, time (fun _ => 0) s.1 = 0 := fun s => by
    rw [time, ExtSimplex.affine_zero, Real.smoothTransition.zero]
  refine graphMove_id A.isFamily (fun u s => ?_) fun u s => ?_
  · rw [flattenMap, h0, cutPath_zero]
    rfl
  · rw [flattenSlope, h0, cutPathSlope]
    ring

/-- At equal cuts the time is one. -/
theorem time_one (s : ExtSimplex l) : time (fun _ => 1) s.1 = 1 := by
  rw [time, ExtSimplex.affine_one, Real.smoothTransition.one]

/-- Within the width of a cut the flattening is affine, with slope one minus the time. -/
theorem flatten_near_cut {δ : ExtSimplex l → ℝ} (A : LongCuts F E d p l)
    (hδ : ∀ (i : Fin p) (s : ExtSimplex l), A.cuts i.succ s ≠ A.cuts i.castSucc s →
      3 * δ s ≤ A.cuts i.succ s - A.cuts i.castSucc s)
    (c : Fin (l + 1) → ℝ) (j : Fin (p + 1)) (s : ExtSimplex l) {u : ℝ}
    (hu : |u - A.cuts j s| < δ s) :
    A.flattenMap c u s.1 - A.cuts j s = (1 - time c s.1) * (u - A.cuts j s) ∧
      A.flattenSlope c u s.1 = 1 - time c s.1 := by
  have hloc : ∀ v, |v - A.cuts j s| < δ s → cutFun (fun i => A.cuts i s) v = A.cuts j s :=
    fun v hv => cutFun_eq_of_abs_sub_le (A.monotone_cuts s) j fun i hne => by
      have := hδ i s hne
      linarith
  have hslope : cutSlope (fun i => A.cuts i s) u = 0 := by
    refine (hasDerivAt_cutFun _ u).unique ?_
    refine (hasDerivAt_const u (A.cuts j s)).congr_of_eventuallyEq ?_
    have hopen : IsOpen {v : ℝ | |v - A.cuts j s| < δ s} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    filter_upwards [hopen.mem_nhds hu] with v hv using hloc v hv
  refine ⟨?_, ?_⟩
  · rw [flattenMap, simplexRetraction_self, cutPath, hloc u hu]
    ring
  · rw [flattenSlope, simplexRetraction_self, cutPathSlope, hslope, mul_zero, add_zero]

/-- A flattened family is straight when, at each level, the family is straight or the path has
arrived. -/
theorem isStraight_flatten (A : LongCuts F E d p l) (c : Fin (l + 1) → ℝ)
    (h : A.IsStraight ∨ ∀ s : ExtSimplex l, time c s.1 = 1) : (A.flatten c).IsStraight := by
  intro j
  obtain ⟨δ, hδc, hδpos, hδ⟩ := A.exists_width
  obtain ⟨ε, hεc, hεpos, hε⟩ : ∃ ε : ExtSimplex l → ℝ, Continuous ε ∧ (∀ s, 0 < ε s) ∧
      ∀ z : GraphInf F E 1 l, |graphTime z - A.cuts j (graphParam z)| < ε (graphParam z) →
        time c (graphParam z).1 ≠ 1 →
          (z ∈ A.graph ↔ setTime (A.cuts j (graphParam z)) z ∈ A.graph) := by
    rcases h with h | h
    · obtain ⟨ε, h1, h2, h3⟩ := h j
      exact ⟨ε, h1, h2, fun z hz _ => h3 z hz⟩
    · exact ⟨fun _ => 1, continuous_const, fun _ => one_pos, fun z _ hz => absurd (h _) hz⟩
  refine ⟨fun s => min (δ s) (ε s), hδc.min hεc, fun s => lt_min (hδpos s) (hεpos s),
    fun z hz => ?_⟩
  set s := graphParam z with hs
  set a := A.cuts j s
  obtain ⟨hmap, hsl⟩ := A.flatten_near_cut hδ c j s (lt_of_lt_of_le hz (min_le_left _ _))
  obtain ⟨hmap', hsl'⟩ := A.flatten_near_cut hδ c j s (u := a)
    (by rw [sub_self, abs_zero]; exact hδpos s)
  have hρ0 := Real.smoothTransition.nonneg (ExtSimplex.affine c (simplexRetraction l s.1))
  have hρ1 := Real.smoothTransition.le_one (ExtSimplex.affine c (simplexRetraction l s.1))
  have hle : |A.flattenMap c (graphTime z) s.1 - a| < ε s := by
    rw [hmap, abs_mul, abs_of_nonneg (by rw [time]; linarith)]
    calc (1 - time c s.1) * |graphTime z - a| ≤ 1 * |graphTime z - a| :=
          mul_le_mul_of_nonneg_right (by rw [time]; linarith) (abs_nonneg _)
      _ < ε s := by rw [one_mul]; exact lt_of_lt_of_le hz (min_le_right _ _)
  have hval : A.flattenMap c a s.1 = a := by
    rw [sub_self, mul_zero, sub_eq_zero] at hmap'
    exact hmap'
  change z ∈ graphMove _ _ A.graph ↔ setTime a z ∈ graphMove _ _ A.graph
  by_cases hρ : time c s.1 = 1
  · refine mem_graphMove_congr ?_ rfl rfl (hsl.trans hsl'.symm) fun w _ => Iff.rfl
    refine Prod.ext rfl (Prod.ext (funext fun _ => ?_) rfl)
    change A.flattenMap c (graphTime z) s.1 = A.flattenMap c a s.1
    rw [hρ, sub_self, zero_mul, sub_eq_zero] at hmap
    rw [hval, hmap]
  · -- move the triples of the graph at the height of `z` to the cut
    let G' : Set (GraphInf F E 1 l) := {w | setTime a w ∈ A.graph}
    have hG : ∀ w : GraphInf F E 1 l, w.1.1.2 = moveBase (A.flattenMap c) z.1.1.2 →
        (w ∈ A.graph ↔ w ∈ G') := by
      intro w hw
      have ht : graphTime w = A.flattenMap c (graphTime z) s.1 :=
        congrFun (congrArg Prod.fst hw) 0
      have hp : graphParam w = s := (congrArg (fun q : (Fin 1 → ℝ) × ExtSimplex l => q.2) hw :)
      have h' := hε w (by rw [ht, hp]; exact hle) (by rw [hp]; exact hρ)
      rwa [hp] at h'
    let h1 := A.flattenMap c (graphTime z) s.1
    refine (mem_graphMove_congr rfl rfl rfl rfl hG).trans ?_
    constructor
    · rintro ⟨w, hw, w₁, hw₁, e, e₁, hv, hl, horth⟩
      have hpos : ∀ {w : GraphInf F E 1 l}, w.1.1 = movePoint (A.flattenMap c) z.1.1 →
          (setTime a w).1.1 = movePoint (A.flattenMap c) (setTime a z).1.1 := by
        intro w e
        refine Prod.ext (congrArg Prod.fst e :) (Prod.ext (funext fun _ => hval.symm) ?_)
        exact (congrArg (fun y : TotalInf 1 l => y.2.2) e :)
      refine ⟨setTime a w, hw, setTime a w₁, hw₁, hpos e, hpos e₁, ?_, hl, fun w₂ hw₂ e₂ => ?_⟩
      · exact hv.trans (congrArg (fun t : ℝ => (z.1.2.1, t • z.1.2.2)) (hsl.trans hsl'.symm))
      · refine horth (setTime h1 w₂) ?_ ?_
        · change setTime a (setTime h1 w₂) ∈ A.graph
          have hw₂a : setTime a (setTime h1 w₂) = w₂ := by
            rw [setTime_setTime]
            conv_rhs => rw [← setTime_self w₂]
            have ht : graphTime w₂ = a :=
              (congrFun (congrArg (fun y : TotalInf 1 l => y.2.1) e₂) 0).trans hval
            rw [ht]
          rw [hw₂a]
          exact hw₂
        · exact Prod.ext (congrArg Prod.fst e₂ :)
            (Prod.ext rfl (congrArg (fun y : TotalInf 1 l => y.2.2) e₂ :))
    · rintro ⟨w, hw, w₁, hw₁, e, e₁, hv, hl, horth⟩
      have hself : ∀ {w : GraphInf F E 1 l},
          w.1.1 = movePoint (A.flattenMap c) (setTime a z).1.1 →
          setTime a (setTime h1 w) = w := by
        intro w e
        rw [setTime_setTime]
        conv_rhs => rw [← setTime_self w]
        have ht : graphTime w = a :=
          (congrFun (congrArg (fun y : TotalInf 1 l => y.2.1) e) 0).trans hval
        rw [ht]
      have hpos : ∀ {w : GraphInf F E 1 l},
          w.1.1 = movePoint (A.flattenMap c) (setTime a z).1.1 →
          (setTime h1 w).1.1 = movePoint (A.flattenMap c) z.1.1 := fun {w} e =>
        Prod.ext (congrArg Prod.fst e :)
          (Prod.ext rfl (congrArg (fun y : TotalInf 1 l => y.2.2) e :))
      refine ⟨setTime h1 w, ?_, setTime h1 w₁, ?_, hpos e, hpos e₁, ?_, hl, fun w₂ hw₂ e₂ => ?_⟩
      · exact (hself e).symm ▸ hw
      · exact (hself e₁).symm ▸ hw₁
      · exact hv.trans (congrArg (fun t : ℝ => (z.1.2.1, t • z.1.2.2)) (hsl'.trans hsl.symm))
      · refine horth (setTime a w₂) hw₂
          (Prod.ext (congrArg Prod.fst e₂ :) (Prod.ext (funext fun _ => hval.symm) ?_))
        exact (congrArg (fun y : TotalInf 1 l => y.2.2) e₂ :)

/-- The flattened family is straight. -/
theorem isStraight_flatten_one (A : LongCuts F E d p l) :
    (A.flatten fun _ => 1).IsStraight :=
  A.isStraight_flatten _ (Or.inr time_one)

end LongCuts

end CobordismProgram.LongManifold
