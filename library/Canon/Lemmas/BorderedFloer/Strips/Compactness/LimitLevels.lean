/-
Late curves with the curves of their levels.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LevelData
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LevelIndex
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LevelWindings

/-!
# Limits in levels

A sequence of tautological maps of a class has a subsequence whose heights settle in levels that
are simple curves with chords at exactly the limits of the heights.  The index of the class is
the sum of the weights of the levels, the number of levels lost, the excess of the ramification and
twice the defects; and near each limit of a height the late curves are as ramified as the excess
allows at most.

## Main definitions

* `BorderedFloer.Strips.levelWeight`: the index of a simple curve less twice its defect.
* `BorderedFloer.Strips.LimitLevels`: late curves with the curves of their levels.

## Main results

* `BorderedFloer.Strips.LimitLevels.sum_length`, `levels_le`, `eq_of_length_eq`: the levels lost.
* `BorderedFloer.Strips.exists_limitLevels`: they exist.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer HeegaardFloer.ModelDisk FloerAnalysis
  BorderedFloer.Strips.Adjunction BorderedFloer.IndexAdditivity
open BorderedFloer.Strips.East (eastPoint)

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

variable (H) in
/-- By the adjunction, the index of a simple curve of this class less twice its defect: the Euler
measure and half the Maslov number of the class, the ramification and the number of levels. -/
def levelWeight (V : H.Surface → ℂ) (x y : H.Generator) (n : H.Surface → ℤ)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) {X : Type} (Pm Pp : Set X) (v : X → ℂ) : ℚ :=
  H.eulerMeasure n + (maslovNumber H V n x y : ℚ) / 2 +
    ramification H Pm Pp v {a | a.re ∈ Ioo (0 : ℝ) 1} + ρs.length

variable (H) in
/-- Late curves of a class whose heights settle in levels, with simple curves for the levels. -/
structure LimitLevels (J : H.StructureFamily) (V : H.Surface → ℂ) (x y : H.Generator)
    (n : H.Surface → ℤ) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) {G : Type*}
    [MetricSpace G] (e : SymmetricProductSpace H.Surface H.genus → G)
    (w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) where
  /-- The sources of the late curves. -/
  X : ℕ → Type
  /-- Their topologies. -/
  [topology : ∀ j, TopologicalSpace (X j)]
  /-- Their charts. -/
  [charts : ∀ j, ChartedSpace (EuclideanHalfSpace 2) (X j)]
  /-- Their punctures at `-∞`. -/
  Pm : ∀ j, Set (X j)
  /-- Their punctures at `+∞`. -/
  Pp : ∀ j, Set (X j)
  /-- Their punctures at east infinity. -/
  E : ∀ j, Set (X j)
  /-- Their maps to the surface. -/
  u : ∀ j, X j → H.Surface
  /-- Their maps to the strip. -/
  v : ∀ j, X j → ℂ
  /-- They are embedded curves. -/
  isCurve : ∀ j, H.IsEmbeddedCurve J x y ρs (Pm j) (Pp j) (E j) (u j) (v j)
  /-- They are in the class. -/
  isDomain : ∀ j, H.IsDomain (u j) n
  /-- The maps are theirs. -/
  isTautological : ∀ j, IsTautological H (Pm j) (Pp j) (u j) (v j) (w j)
  /-- The heights. -/
  t : ℕ → Fin ρs.length → ℝ
  /-- They increase. -/
  strictMono : ∀ j, StrictMono (t j)
  /-- The punctures are at them. -/
  cover : ∀ j, ∀ q ∈ E j, ∃ l, v j q = 1 + t j l * Complex.I
  /-- The chords at them. -/
  mem_iff : ∀ j (l : Fin ρs.length) d, d ∈ ρs[(l : ℕ)] ↔
    ∃ q ∈ E j, v j q = 1 + t j l * Complex.I ∧ H.HasChord (u j) q d
  /-- A bound of the multiplicities. -/
  M : ℕ
  /-- The number of levels. -/
  m : ℕ
  /-- The tuples between the levels. -/
  Q : Fin (m + 1) → SymmetricProductSpace H.Surface H.genus
  /-- The levels. -/
  W : Fin m → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus
  /-- Their exceptional points. -/
  B : Fin m → Set ℂ
  /-- The moving heights. -/
  c : ℕ → Fin m → ℝ
  /-- The chain. -/
  system : IsLevelSystem H J M e x y w Q W B c
  /-- The level of each height. -/
  blk : Fin ρs.length → Fin m
  /-- Its limit there. -/
  τ : Fin ρs.length → ℝ
  /-- The levels are in order. -/
  monotone_blk : Monotone blk
  /-- The heights converge. -/
  tendsto_height : ∀ l, Tendsto (fun j => t j l - c j (blk l)) atTop (𝓝 (τ l))
  /-- The limits are in order. -/
  τ_le : ∀ l l', l ≤ l' → blk l = blk l' → τ l ≤ τ l'
  /-- The generators between the levels. -/
  z : Fin (m + 1) → H.Generator
  /-- The lowest one. -/
  z_zero : z 0 = x
  /-- The highest one. -/
  z_last : z (Fin.last m) = y
  /-- The sources of the levels. -/
  Xl : Fin m → Type
  /-- Their topologies. -/
  [levelTopology : ∀ i, TopologicalSpace (Xl i)]
  /-- Their charts. -/
  [levelCharts : ∀ i, ChartedSpace (EuclideanHalfSpace 2) (Xl i)]
  /-- Their chords. -/
  ρl : Fin m → List (Finset (Fin (4 * k) × Fin (4 * k)))
  /-- Their punctures at `-∞`. -/
  Pml : ∀ i, Set (Xl i)
  /-- Their punctures at `+∞`. -/
  Ppl : ∀ i, Set (Xl i)
  /-- Their punctures at east infinity. -/
  El : ∀ i, Set (Xl i)
  /-- Their maps to the surface. -/
  ul : ∀ i, Xl i → H.Surface
  /-- Their maps to the strip. -/
  vl : ∀ i, Xl i → ℂ
  /-- Their tautological maps. -/
  wl : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)
  /-- Their classes. -/
  nl : Fin m → H.Surface → ℤ
  /-- The levels are simple curves. -/
  isSimpleCurve : ∀ i,
    IsSimpleCurve H J (z i.castSucc) (z i.succ) (ρl i) (Pml i) (Ppl i) (El i) (ul i) (vl i)
  /-- With these maps. -/
  isTautological_level : ∀ i, IsTautological H (Pml i) (Ppl i) (ul i) (vl i) (wl i)
  /-- The levels are these maps. -/
  stripForm_eq : ∀ i, ∀ p ∈ closedStrip, stripForm (wl i) p = W i p
  /-- In these classes. -/
  isDomain_level : ∀ i, H.IsDomain (ul i) (nl i)
  /-- With nonempty sets of chords. -/
  nonempty : ∀ i, ∀ ρ ∈ ρl i, ρ.Nonempty
  /-- None is trivial. -/
  nontrivial : ∀ i, ∃ q, ul i q ∉ (z i.castSucc).1
  /-- The heights of the levels. -/
  tl : ∀ i, Fin (ρl i).length → ℝ
  /-- They increase. -/
  strictMono_level : ∀ i, StrictMono (tl i)
  /-- The punctures of the levels are at them. -/
  cover_level : ∀ i, ∀ q ∈ El i, ∃ l, vl i q = 1 + tl i l * Complex.I
  /-- The chords at them. -/
  mem_iff_level : ∀ i (l : Fin (ρl i).length) d, d ∈ (ρl i)[(l : ℕ)] ↔
    ∃ q ∈ El i, vl i q = 1 + tl i l * Complex.I ∧ H.HasChord (ul i) q d
  /-- They are the limits of the heights. -/
  exists_iff : ∀ i s, (∃ l, tl i l = s) ↔ ∃ l, blk l = i ∧ τ l = s
  /-- The classes add. -/
  eqOn_sum : EqOn n (∑ i, nl i) (H.alphaSet ∪ H.betaSet)ᶜ
  /-- The defects of the levels. -/
  δ : Fin m → ℕ
  /-- They vanish for the embedded and immersed levels only. -/
  δ_eq_zero : ∀ i, δ i = 0 ↔ InjOn (fun q => (ul i q, vl i q)) (Pml i ∪ Ppl i ∪ El i)ᶜ ∧
    ∀ a : ℂ, a.re ∈ Ioo (0 : ℝ) 1 → IsImmersedOver (ul i) (vl i) a
  /-- The ramification left outside the levels. -/
  excess : ℕ
  /-- Where it is left. -/
  free : ℕ → Set ℂ
  /-- A part of the open strip. -/
  free_subset : ∀ j, free j ⊆ {a | a.re ∈ Ioo (0 : ℝ) 1}
  /-- The late curves are there as ramified as the excess. -/
  eventually_ramification_eq :
    ∀ᶠ j in atTop, ramification H (Pm j) (Pp j) (v j) (free j) = excess
  /-- It contains half discs about the limits of the heights. -/
  exists_half_disc : ∀ l, ∃ R : ℝ, 0 < R ∧ ∀ᶠ j in atTop, ∀ ζ : ℂ, ‖ζ‖ < R → 0 < ζ.im →
    eastPoint (τ l + c j (blk l)) ζ ∈ free j
  /-- **The index.** -/
  index_eq : H.embeddedIndex x y n ρs =
    (∑ i, levelWeight H V (z i.castSucc) (z i.succ) (nl i) (ρl i) (Pml i) (Ppl i) (vl i)) +
      ((ρs.length : ℚ) - ∑ i, ((ρl i).length : ℚ)) + excess + 2 * ∑ i, (δ i : ℚ)
  /-- The index of an embedded and immersed level is its weight. -/
  index_level : ∀ i, δ i = 0 → H.embeddedIndex (z i.castSucc) (z i.succ) (nl i) (ρl i) =
    levelWeight H V (z i.castSucc) (z i.succ) (nl i) (ρl i) (Pml i) (Ppl i) (vl i)

variable {J : H.StructureFamily} {V : H.Surface → ℂ} {x y : H.Generator} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {G : Type*} [MetricSpace G]
  {e : SymmetricProductSpace H.Surface H.genus → G}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- The topology of the source of a late curve. -/
instance (D : LimitLevels H J V x y n ρs e w) (j : ℕ) : TopologicalSpace (D.X j) := D.topology j

/-- The charts of the source of a late curve. -/
instance (D : LimitLevels H J V x y n ρs e w) (j : ℕ) :
    ChartedSpace (EuclideanHalfSpace 2) (D.X j) := D.charts j

/-- The topology of the source of a level. -/
instance (D : LimitLevels H J V x y n ρs e w) (i : Fin D.m) : TopologicalSpace (D.Xl i) :=
  D.levelTopology i

/-- The charts of the source of a level. -/
instance (D : LimitLevels H J V x y n ρs e w) (i : Fin D.m) :
    ChartedSpace (EuclideanHalfSpace 2) (D.Xl i) := D.levelCharts i

namespace LimitLevels

/-- The levels have as many sets of chords as there are different limits of heights. -/
theorem sum_length (D : LimitLevels H J V x y n ρs e w) :
    ∑ i, (D.ρl i).length = (Finset.univ.image fun l => (D.blk l, D.τ l)).card := by
  classical
  have key : (Finset.univ.sigma fun i => (Finset.univ : Finset (Fin (D.ρl i).length))).card =
      (Finset.univ.image fun l => (D.blk l, D.τ l)).card := by
    refine Finset.card_nbij (fun p => (p.1, D.tl p.1 p.2)) (fun p _ => ?_) (fun p _ q _ hpq => ?_)
      fun a ha => ?_
    · obtain ⟨l, hl, hτ⟩ := (D.exists_iff p.1 _).1 ⟨p.2, rfl⟩
      exact Finset.mem_image.2 ⟨l, Finset.mem_univ _, Prod.ext hl hτ⟩
    · obtain ⟨i, l⟩ := p
      obtain ⟨i', l'⟩ := q
      simp only [Prod.mk.injEq] at hpq
      obtain ⟨rfl, h2⟩ := hpq
      obtain rfl := (D.strictMono_level i).injective h2
      rfl
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨l', hl'⟩ := (D.exists_iff (D.blk l) (D.τ l)).2 ⟨l, rfl, rfl⟩
      exact ⟨⟨_, l'⟩, by simp, Prod.ext rfl hl'⟩
  simpa using key

/-- No more levels of chords than heights, and equally many only if the limits differ. -/
theorem length_le (D : LimitLevels H J V x y n ρs e w) :
    ∑ i, (D.ρl i).length ≤ ρs.length := by
  classical
  rw [D.sum_length]
  exact (Finset.card_image_le).trans (by simp)

/-- If no level is lost the limits in a level differ. -/
theorem eq_of_length_eq (D : LimitLevels H J V x y n ρs e w)
    (h : ∑ i, (D.ρl i).length = ρs.length) {l l' : Fin ρs.length} (hb : D.blk l = D.blk l')
    (hτ : D.τ l = D.τ l') : l = l' := by
  classical
  have hcard : (Finset.univ.image fun l => (D.blk l, D.τ l)).card =
      (Finset.univ : Finset (Fin ρs.length)).card := by rw [← D.sum_length, h]; simp
  exact Finset.card_image_iff.1 hcard (Finset.mem_univ l) (Finset.mem_univ l') (Prod.ext hb hτ)

end LimitLevels

/-- The levels of a subsequence. -/
theorem IsLevelSystem.comp {M m : ℕ} {Q : Fin (m + 1) → SymmetricProductSpace H.Surface H.genus}
    {W : Fin m → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Fin m → Set ℂ}
    {c : ℕ → Fin m → ℝ} (h : IsLevelSystem H J M e x y w Q W B c) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) :
    IsLevelSystem H J M e x y (fun j => w (ψ j)) Q W B fun j => c (ψ j) where
  chain :=
    ⟨fun i i' hii' => (h.chain.gap i i' hii').comp hψ.tendsto_atTop,
      fun i R ε hε => hψ.tendsto_atTop.eventually (h.chain.tendsto i R ε hε),
      h.chain.end_bot, h.chain.end_top, fun ε hε => (h.chain.neck ε hε).imp fun _ hR =>
        hψ.tendsto_atTop.eventually hR⟩
  limit i := (h.limit i).comp hψ
  nontrivial := h.nontrivial
  generator := h.generator
  bottom := h.bottom
  top := h.top

/-- **Limits in levels exist.** -/
theorem exists_limitLevels {U : Set H.Surface} (hU : IsOpen U) (hpU : H.puncture ∈ U)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver U)
    (hV : IsAngularField H V) (he : Continuous e) (he' : Function.Injective e)
    (w : ℕ → tautMaps H J x y n ρs) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Nonempty (LimitLevels H J V x y n ρs e fun j => (w (φ j)).1) := by
  classical
  have hN : U ∈ 𝓝 H.puncture := hU.mem_nhds hpU
  obtain ⟨M, K, hMK⟩ := exists_curveMap_bounds hN hJ hV x y n ρs
  obtain ⟨φ, hφ, m, Q, W, B, c, hsys, -⟩ := exists_levelSystem (w := fun j => (w j).1) hJ hU hpU he
    (fun j => ⟨ρs, (hMK _ (w j).2).1⟩) fun j => (hMK _ (w j).2).2
  choose X tX cX Pm Pp E u v hc hn hw using fun j => (w (φ j)).2
  choose t ht hcov hiff hpt using fun j =>
    (isSimpleCurve_of_isCurve (hc j)).exists_height_data (hc j).nonempty_chords (hw j)
  obtain ⟨ψ, hψ, blk, τ, hblk, hτ, hτle, hWpt⟩ :=
    hsys.exists_height_limits he he' hJ hU hpU ht hpt
  have h := hsys.comp hψ
  obtain ⟨z, nl, hz0, hzl, hz, hlev, hev⟩ := h.exists_levelCurves hJ hU hpU he he'
  choose ρ₀ Xl tXl cXl Pml Ppl El ul vl wl hs₀ hwl hW _ hnl _ using hlev
  choose ρl hs hne using fun i => (hs₀ i).exists_chordList
  choose tl htl hcovl hiffl hptl using fun i => (hs i).exists_height_data (hne i) (hwl i)
  have hrange : ∀ i s, (∃ l, tl i l = s) ↔ ∃ l, blk l = i ∧ τ l = s := fun i s => by
    rw [← hptl i s, hW i (1, s) ⟨by simp, mem_univ _⟩, hWpt]
  obtain ⟨j₀, hj₀⟩ := hev.exists
  have hsum : EqOn n (∑ i, nl i) (H.alphaSet ∪ H.betaSet)ᶜ :=
    hj₀ (X (ψ j₀)) x y ρs _ _ _ _ _ n (isSimpleCurve_of_isCurve (hc _)) (hw _) (hn _)
  obtain ⟨δ, C, hδ, hC, hindex, hrest⟩ :=
    h.exists_levelIndex hN hJ hV hz hs hwl hW hnl hsum
  obtain ⟨r₀, hr₀⟩ := exists_ramification_eq hN hJ hV x y n ρs
  have hr : ∀ j, ramification H (Pm j) (Pp j) (v j) {a : ℂ | a.re ∈ Ioo (0 : ℝ) 1} = r₀ :=
    fun j => hr₀ (X j) _ _ _ _ _ (hc j) (hn j)
  -- one radius for the discs
  choose R hR _ hfree using fun l => exists_edge_radius h.chain.gap C hC (blk l) (τ l)
  obtain ⟨r, hfree', hrest'⟩ := ((eventually_all.2 hfree).and hrest).exists
  obtain ⟨j₁, hle, hS⟩ := (hindex.and hrest').exists
  obtain ⟨hle, -⟩ := hle (X (ψ j₁)) ρs _ _ _ _ _ (hc _) (hn _) (hw _)
  rw [hr] at hle
  set Sl : ℕ := ∑ i, (ramification H (Pml i) (Ppl i) (vl i)
    {a : ℂ | a.re ∈ Ioo (0 : ℝ) 1} + 2 * δ i)
    with hSl
  obtain ⟨excess, hex⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨fun j => φ (ψ j), hφ.comp hψ, ⟨{
    X := fun j => X (ψ j), topology := fun j => tX (ψ j), charts := fun j => cX (ψ j)
    Pm := fun j => Pm (ψ j), Pp := fun j => Pp (ψ j), E := fun j => E (ψ j)
    u := fun j => u (ψ j), v := fun j => v (ψ j)
    isCurve := fun j => hc (ψ j), isDomain := fun j => hn (ψ j)
    isTautological := fun j => hw (ψ j)
    t := fun j => t (ψ j), strictMono := fun j => ht (ψ j), cover := fun j => hcov (ψ j)
    mem_iff := fun j => hiff (ψ j)
    M := M, m := m, Q := Q, W := W, B := B, c := fun j => c (ψ j), system := h
    blk := blk, τ := τ, monotone_blk := hblk, tendsto_height := hτ, τ_le := hτle
    z := z, z_zero := hz0, z_last := hzl
    Xl := Xl, levelTopology := tXl, levelCharts := cXl, ρl := ρl, Pml := Pml, Ppl := Ppl
    El := El, ul := ul, vl := vl, wl := wl, nl := nl
    isSimpleCurve := hs, isTautological_level := hwl, stripForm_eq := hW
    isDomain_level := hnl, nonempty := hne
    nontrivial := fun i => h.exists_notMem_generator he' (hs i) (hwl i) (hW i)
    tl := tl, strictMono_level := htl, cover_level := hcovl, mem_iff_level := hiffl
    exists_iff := hrange, eqOn_sum := hsum, δ := δ, δ_eq_zero := hδ
    excess := excess
    free := fun j => {a | a.re ∈ Ioo (0 : ℝ) 1} \ ⋃ i, ⋃ d ∈ C i,
      {a | a.re ∈ Ioo (0 : ℝ) 1 ∧ stripMap (a - c (ψ j) i * Complex.I) ∈ ball (stripMap d) r}
    free_subset := fun j => sdiff_subset
    eventually_ramification_eq := ?_
    exists_half_disc := fun l => ⟨R l, hR l, hfree' l⟩
    index_eq := ?_, index_level := fun i hi => ?_ }⟩⟩
  · filter_upwards [hrest'] with j hj
    have := hj (X (ψ j)) ρs _ _ _ _ _ (hc _) (hn _) (hw _)
    rw [hr] at this
    omega
  · have hx : maslovNumber H V n x y =
        ∑ i, maslovNumber H V (nl i) (z i.castSucc) (z i.succ) := by
      rw [← maslovNumber_sum hV z nl hsum, hz0, hzl]
    have heu : H.eulerMeasure n = ∑ i, H.eulerMeasure (nl i) := by
      have h' := hsum
      rw [← offCurves_eq] at h'
      rw [← eulerMeasure_sum]
      simp only [AnalyticBorderedDiagram.eulerMeasure, FloerAnalysis.eulerMeasure_congr h',
        hsum (H.sectorPoint_notMem _)]
    obtain ⟨m', hm'⟩ := ((isSimpleCurve_of_isCurve (hc (ψ j₁))).exists_quadrantSums hJ (hn _)).2
    rw [(isSimpleCurve_of_isCurve (hc (ψ j₁))).embeddedIndex_eq_of_adjunction (D := 0) (hn _) hm'
      (by simpa using adjunction_of_isCurve (hc (ψ j₁)) hN hJ hV (hn _) hm'), hr, hex, hSl, hx, heu]
    simp only [levelWeight]
    push_cast
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    ring
  · obtain ⟨D, hD, hD0⟩ := (hs i).exists_embeddedIndex_eq hN hJ hV (hnl i)
    rw [hD, hD0.2 ((hδ i).1 hi)]
    simp only [levelWeight]
    push_cast
    ring

end BorderedFloer.Strips

end
