/-
The winding of the self-incidence of a simple curve in terms of the domain and the chords.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.CircleLevels
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Ends

/-!
# The boundary part of the adjunction

The windings about the generators pushed to both sides give the quadrant sums corrected by the
turns, the defects at the heights the Maslov components of the sets of chords, their linkings and
the changes of side along the chords.  So the winding of the self-incidence of a simple curve on
circles close to the unit circle is determined by the generators, the quadrant sums and the
sequence of chords.

## Main results

* `BorderedFloer.Strips.Adjunction.twiceIotaSequence_ofFn`: the sequence as sums.
* `BorderedFloer.Strips.Adjunction.winding_identity`: the identity.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer HeegaardFloer.ModelDisk SymmetricProductSpace FloerAnalysis
  FloerAnalysis.IND FloerAnalysis.TransverseField BorderedFloer.IndexAdditivity

noncomputable section

namespace BorderedFloer.Strips.Adjunction

/-- Twice the Maslov component of a sequence by sums over the sets and over their pairs. -/
theorem twiceIotaSequence_ofFn {n N : ℕ} (ρ : Fin N → Finset (Fin n × Fin n)) :
    twiceIotaSequence (List.ofFn ρ) =
      ∑ l, twiceIota (ρ l) + ∑ l, ∑ m ∈ Finset.Iio l, twiceLink (ρ m) (ρ l) := by
  classical
  induction N with
  | zero => simp [twiceIotaSequence]
  | succ N ih =>
    have h0 : Finset.Iio (0 : Fin (N + 1)) = ∅ := by ext m; simp
    rw [List.ofFn_succ, twiceIotaSequence, ih, List.map_ofFn, List.sum_ofFn, Fin.sum_univ_succ,
      Fin.sum_univ_succ (f := fun l => ∑ m ∈ Finset.Iio l, twiceLink (ρ m) (ρ l))]
    have h1 : ∀ l : Fin N, ∑ m ∈ Finset.Iio l.succ, twiceLink (ρ m) (ρ l.succ) =
        twiceLink (ρ 0) (ρ l.succ) + ∑ m ∈ Finset.Iio l, twiceLink (ρ m.succ) (ρ l.succ) :=
      fun l => by
        rw [show Finset.Iio l.succ = insert 0 ((Finset.Iio l).map (Fin.succEmb N)) by
            ext m; refine Fin.cases ?_ (fun i => ?_) m <;> simp,
          Finset.sum_insert (by simp), Finset.sum_map]
        rfl
    simp only [h1, Finset.sum_add_distrib, Function.comp_def, h0, Finset.sum_empty]
    ring

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {V : H.Surface → ℂ} {n m : H.Surface → ℤ}

open Classical in
/-- The defects at the heights, taken to both sides. -/
theorem level_defects {N : ℕ} {t R : Fin N → ℝ} {f : ℂ → SymmetricProductSpace H.Surface H.genus}
    {P : Fin N → Fin H.genus → ℂ → H.Surface} {C : Fin N → Finset (Fin H.genus)}
    {ch : Fin N → Fin H.genus → Fin (4 * k) × Fin (4 * k)} {g : Fin N → Fin H.genus → ℂ → ℂ}
    (hl : ∀ l, IsLevel H f (t l) (R l) (P l) (C l) (ch l) (g l))
    {ρ : Fin N → Finset (Fin (4 * k) × Fin (4 * k))} (hρ : ∀ l, BijOn (ch l) ↑(C l) ↑(ρ l))
    {s : ℝ} (hs : IsSmallShift H.angle s) :
    ((∑ l, ∑ i ∈ C l, ∑ j ∈ C l,
        levelDefect H.angle (endSign Z) (Narrower H.angle (ch l i) (ch l j)) (ch l i) (ch l j) s) -
      ∑ l, ∑ q ∈ Finset.Iio l, ∑ i ∈ C l, ∑ j ∈ C q,
        squareDefect H.angle (endSign Z) (ch l i) (ch q j) s) +
    ((∑ l, ∑ i ∈ C l, ∑ j ∈ C l,
        levelDefect H.angle (endSign Z) (Narrower H.angle (ch l i) (ch l j)) (ch l i) (ch l j)
          (-s)) -
      ∑ l, ∑ q ∈ Finset.Iio l, ∑ i ∈ C l, ∑ j ∈ C q,
        squareDefect H.angle (endSign Z) (ch l i) (ch q j) (-s)) =
      2 * twiceIotaSequence (List.ofFn ρ) + ∑ l, ∑ a ∈ ρ l, (endSign Z a.2 - endSign Z a.1) := by
  have hsum : ∀ l q (F : Fin (4 * k) × Fin (4 * k) → Fin (4 * k) × Fin (4 * k) → ℤ),
      ∑ i ∈ C l, ∑ j ∈ C q, F (ch l i) (ch q j) = ∑ a ∈ ρ l, ∑ b ∈ ρ q, F a b := fun l q F => by
    rw [← Finset.sum_nbij (ch l) (hρ l).mapsTo (hρ l).injOn (hρ l).surjOn (fun i _ => rfl)]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_nbij (ch q) (hρ q).mapsTo (hρ q).injOn (hρ q).surjOn (fun j _ => rfl)
  have hlt : ∀ l, ∀ a ∈ ρ l, a.1 < a.2 := fun l a ha => by
    obtain ⟨i, hi, rfl⟩ := (hρ l).surjOn ha
    exact ((hl l).log i hi).1
  have hne : ∀ l, ∀ a ∈ ρ l, ∀ b ∈ ρ l, a ≠ b → a.1 ≠ b.1 ∧ a.2 ≠ b.2 := fun l a ha b hb hab => by
    obtain ⟨i, hi, rfl⟩ := (hρ l).surjOn ha
    obtain ⟨j, hj, rfl⟩ := (hρ l).surjOn hb
    exact (hl l).ends i hi j hj fun e => hab (by rw [e])
  have hD := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin N))) rfl fun l _ =>
    sum_level_defect H.angle_spec.1 (endSign_eq (Z := Z)) (hlt l) (hne l) hs
  have hS := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin N))) rfl fun l _ =>
    Finset.sum_congr (s₁ := Finset.Iio l) rfl fun q _ =>
      Finset.sum_congr (s₁ := ρ l) rfl fun a ha => Finset.sum_congr (s₁ := ρ q) rfl fun b _ =>
        square_defect (b := b) H.angle_spec.1 (endSign_eq (Z := Z)) (hlt l a ha) hs
  have hL : ∀ l q, twiceLink (ρ q) (ρ l) = ∑ a ∈ ρ l, ∑ b ∈ ρ q, twiceLink {b} {a} := fun l q => by
    simp only [twiceLink, Finset.sum_singleton]
    exact Finset.sum_comm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← hL] at hD hS
  rw [twiceIotaSequence_ofFn]
  simp only [hsum _ _ fun a b => levelDefect H.angle (endSign Z) (Narrower H.angle a b) a b s,
    hsum _ _ fun a b => levelDefect H.angle (endSign Z) (Narrower H.angle a b) a b (-s),
    hsum _ _ fun a b => squareDefect H.angle (endSign Z) a b s,
    hsum _ _ fun a b => squareDefect H.angle (endSign Z) a b (-s)]
  linarith

/-- Over the circle the puncture is reached only at the heights of the chords. -/
theorem puncture_notMem (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H Pm Pp u v w) {z : ℂ} (hz : ‖z‖ = 1)
    (hne : ∀ q ∈ E, z ≠ circlePoint (edgeAngle (v q).im)) :
    H.puncture ∉ points (diskExtension w z) := by
  intro hp
  rcases eq_or_ne z.re 0 with hre | hre
  · obtain ⟨⟨-, hx⟩, -, hy⟩ := h.points_end hw
    have him : z.im = 1 ∨ z.im = -1 := by
      have e := Complex.sq_norm z
      rw [hz, Complex.normSq_apply, hre] at e
      exact (mul_self_eq_one_iff).1 (by linarith)
    obtain ⟨G, hG⟩ : ∃ G : H.Generator, H.puncture ∈ G.1 := by
      rcases him with hi | hi
      · exact ⟨y, (hy _).1 (by rwa [show z = Complex.I from Complex.ext (by simp [hre])
          (by simp [hi])] at hp)⟩
      · exact ⟨x, (hx _).1 (by rwa [show z = -Complex.I from Complex.ext (by simp [hre])
          (by simp [hi])] at hp)⟩
    obtain ⟨j, hj⟩ : ∃ j, H.puncture ∈ range (H.beta j) := by
      simpa [AnalyticBorderedDiagram.betaSet] using (G.2.1 hG).2
    exact disjoint_left.1 (H.circle_spec.1 j).2 hj H.endChart_spec.1
  · obtain ⟨c, s, hside, hc, hs, hsw⟩ := h.exists_fibre hw hz hre
    rw [hsw, Multiset.mem_map] at hp
    obtain ⟨q, hq, hqp⟩ := hp
    have hqE := (h.eq_puncture_iff q).1 hqp
    have hvq := ((hs q).1 hq).2
    have hre1 := h.re_east hqE
    refine hne q hqE ?_
    rw [(edgeAngle_spec _).2, ← hc, ← hvq]
    congr 1
    exact Complex.ext (by simp [hre1]) (by simp)

/-- **The boundary part of the adjunction.** -/
theorem winding_identity (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H Pm Pp u v w) (hV : IsAngularField H V) {N : Set H.Surface}
    (hN : N ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ N, ∀ b : ℂ, (J s a b : ℂ) = Complex.I * b)
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet, HasWindingAt a w (n a))
    (hconst : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    (hjump : HasCornerJumps n x y) (hm : ∀ a ∈ x.1 ∪ y.1, H.HasQuadrantSum n a (m a))
    {FR : ℂ → ℂ} (hFR : IsGlued (closedBall 0 1) (diskExtension w) (diskExtension w)
      (fun φ z => selfIncidence V φ.1 (diskExtension w z)) FR)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ < 1)
    (hzero : ∀ z : ℂ, ρ₀ ≤ ‖z‖ → ‖z‖ ≤ 1 → FR z = 0 →
      ‖z‖ = 1 ∧ H.puncture ∈ points (diskExtension w z))
    {W : ℤ} (hW : ∀ ρ ∈ Ico ρ₀ 1, HasWinding (fun z => FR (ρ * z)) W) :
    4 * W + 2 * (turnSum H V y - turnSum H V x) =
      (∑ᶠ a ∈ x.1, m a) + (∑ᶠ a ∈ y.1, m a) + 2 * twiceIotaSequence ρs +
        ∑ l : Fin ρs.length, ∑ a ∈ ρs[(l : ℕ)], (endSign Z a.2 - endSign Z a.1) := by
  classical
  obtain ⟨t, lab, ht, hbij, hl⟩ := h.chords
  obtain ⟨Φ⟩ := exists_rotatingPush H hV
  suffices key : ∃ (M : ℕ) (t : Fin M → ℝ) (ρ : Fin M → Finset (Fin (4 * k) × Fin (4 * k)))
      (R : Fin M → ℝ) (P : Fin M → Fin H.genus → ℂ → H.Surface)
      (C : Fin M → Finset (Fin H.genus)) (ch : Fin M → Fin H.genus → Fin (4 * k) × Fin (4 * k))
      (g : Fin M → Fin H.genus → ℂ → ℂ), StrictMono t ∧
      (∀ l, IsLevel H (diskExtension w) (t l) (R l) (P l) (C l) (ch l) (g l)) ∧
      (∀ l, BijOn (ch l) ↑(C l) ↑(ρ l)) ∧
      (∀ q ∈ E, ∃ l, t l = (v q).im) ∧ twiceIotaSequence ρs = twiceIotaSequence (List.ofFn ρ) ∧
      ∑ l : Fin ρs.length, ∑ a ∈ ρs[(l : ℕ)], (endSign Z a.2 - endSign Z a.1) =
        ∑ l, ∑ a ∈ ρ l, (endSign Z a.2 - endSign Z a.1) by
    obtain ⟨M, t, ρ, R, P, C, ch, g, ht, hlev, hbij, hcover, hseq, hside⟩ := key
    have hev := eventually_winding_levels Φ hV (fun z hz => h.points_mem hw hz) (h.points_end hw).1
      (h.points_end hw).2 hn ht hlev (fun z hz hne => puncture_notMem h hw hz fun q hq => by
        obtain ⟨l, hl⟩ := hcover q hq
        exact hl ▸ hne l) hFR hρ₀ hzero hW
    have hneg : Tendsto (fun e : ℝ => -e) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with e (he : (0 : ℝ) < e)
        exact neg_ne_zero.2 he.ne'
    have hpos : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝[≠] 0) :=
      nhdsWithin_mono _ fun e (he : (0 : ℝ) < e) => he.ne'
    obtain ⟨e, hp, hq, hsh, hs⟩ := ((hpos.eventually hev).and ((hneg.eventually hev).and
      ((hpos.eventually (eventually_isSmallShift H.angle_spec.1 (endSign_eq (Z := Z))
        H.angle_spec.2)).and
        (eventually_sum_push hV Φ.isPush hconst hjump hm)))).exists
    have hd := level_defects hlev hbij hsh.1
    rw [finsum_mem_add_distrib (CurvePunctures.finite_generator x),
      finsum_mem_add_distrib (CurvePunctures.finite_generator y)] at hs
    simp only [neg_neg] at hq
    rw [hseq, hside]
    linarith
  rcases isEmpty_or_nonempty (Fin (4 * k) × Fin (4 * k)) with hE | hE
  · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun l => l.elim0, fun l => l.elim0,
      fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0,
      fun q hq => (hE.false (lab ⟨q, hq⟩).2).elim, ?_, by simp [Finset.eq_empty_of_isEmpty]⟩
    rw [← List.ofFn_getElem (xs := ρs), twiceIotaSequence_ofFn, List.ofFn_zero, twiceIotaSequence]
    simp [Finset.eq_empty_of_isEmpty, twiceIota, twiceLink]
  · set lab' : X → Fin (4 * k) × Fin (4 * k) := fun q =>
      if hq : q ∈ E then (lab ⟨q, hq⟩).2 else Classical.arbitrary _ with hlab'
    have hlev : ∀ l : Fin ρs.length, ∃ R P C ch g,
        IsLevel H (diskExtension w) (t l) R P C ch g ∧ BijOn ch ↑C ↑(ρs[(l : ℕ)]) := by
      intro l
      have hheight : ∀ {q} (hq : q ∈ E), v q = 1 + t l * Complex.I ↔ (lab ⟨q, hq⟩).1 = l :=
        fun {q} hq => by
          rw [(hl ⟨q, hq⟩).1]
          refine ⟨fun e => ht.injective ?_, fun e => by rw [e]⟩
          simpa using congrArg Complex.im e
      refine exists_isLevel h hw hN hJ (t l) (lab := lab') ⟨fun q hq => ?_, fun q hq q' hq' e => ?_,
        fun a ha => ?_⟩ fun q hq _ => by rw [hlab']; simp only [dif_pos hq]; exact (hl ⟨q, hq⟩).2
      · simp only [hlab', dif_pos hq.1]
        have key : ∀ z : Fin ρs.length × (Fin (4 * k) × Fin (4 * k)),
            z.2 ∈ ρs[(z.1 : ℕ)] → z.1 = l → z.2 ∈ ρs[(l : ℕ)] := fun z hz e => by subst e; exact hz
        exact key _ (hbij.mapsTo (mem_univ _)) ((hheight hq.1).1 hq.2)
      · simp only [hlab', dif_pos hq.1, dif_pos hq'.1] at e
        exact congrArg Subtype.val (hbij.injOn (mem_univ ⟨q, hq.1⟩) (mem_univ ⟨q', hq'.1⟩)
          (Prod.ext (((hheight hq.1).1 hq.2).trans ((hheight hq'.1).1 hq'.2).symm) e))
      · obtain ⟨⟨q, hq⟩, -, e⟩ := hbij.surjOn (show ((l, a) : Fin ρs.length × _) ∈
          {l : Fin ρs.length × (Fin (4 * k) × Fin (4 * k)) | l.2 ∈ ρs[(l.1 : ℕ)]} from ha)
        exact ⟨q, ⟨hq, (hheight hq).2 (by rw [e])⟩, by simp [hlab', dif_pos hq, e]⟩
    choose R P C ch g hlev hch using hlev
    refine ⟨_, t, fun l => ρs[(l : ℕ)], R, P, C, ch, g, ht, hlev, hch,
      fun q hq => ⟨(lab ⟨q, hq⟩).1, by rw [(hl ⟨q, hq⟩).1]; simp⟩, by rw [List.ofFn_getElem], rfl⟩

end BorderedFloer.Strips.Adjunction
