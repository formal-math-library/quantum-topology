/-
Two sketches of strings with the same regions and the same strings are carried onto each other.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.IsotopicDrawings
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Loops
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.GeneralPosition
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Official

/-!
# The regions and strings of a sketch determine it

A sketch of strings in the plane has vertices, at which several strings meet.  A function that has
one value on every region and on every string, and tells them apart, names the regions and the
strings.  If two sketches have the same names around their vertices and at their ends, and the
strings without ends have the same regions on their sides, then a diffeomorphism of the plane
carries one sketch onto the other.

## Main definitions and results

* `Checks.RecordColours.Separates`: a function tells the regions and the strings apart.
* `Checks.RecordColours.isCarried_of_colouring`: the diffeomorphism.
-/

open Set Filter Topology Metric ShadedPlanar FurtherNotions.PlanarIsotopy

noncomputable section

namespace Checks.RecordColours

variable {ι α K : Type} {X : ι → Colour} {v v' : ι → ℂ} {S S' : Set ℂ} {d e : ι → ℕ → α}
  {c : ℕ → Prop → α} {f f' : ℂ → α} {d' e' : ι → ℕ → K} {c' : ℕ → Prop → K} {h : ℂ → K}

/-- Two points at which `f` has the same value, no vertices and both on `S` or both off it, lie in
a connected set without vertices that is part of `S` or does not meet it. -/
def Separates (v : ι → ℂ) (S : Set ℂ) (f : ℂ → α) : Prop :=
  ∀ p q, (∀ i, v i ≠ p) → (∀ i, v i ≠ q) → (p ∈ S ↔ q ∈ S) → f p = f q →
    ∃ C, IsPreconnected C ∧ (C ⊆ S ∨ C ⊆ Sᶜ) ∧ (∀ i, v i ∉ C) ∧ p ∈ C ∧ q ∈ C

/-- Every colouring is a function of one that tells the regions and the strings apart. -/
theorem Separates.exists_factor (hs : Separates v S f)
    (hh : IsPlaneColouring X v univ S d' e' c' h) :
    ∃ H : Prop → α → K, ∀ p, (∀ i, v i ≠ p) → h p = H (p ∈ S) (f p) := by
  classical
  refine ⟨fun P a => if hx : ∃ p, (∀ i, v i ≠ p) ∧ (p ∈ S ↔ P) ∧ f p = a then h hx.choose else h 0,
    fun p hp => ?_⟩
  have hx : ∃ q, (∀ i, v i ≠ q) ∧ (q ∈ S ↔ p ∈ S) ∧ f q = f p := ⟨p, hp, Iff.rfl, rfl⟩
  obtain ⟨hq, hqS, hfq⟩ := hx.choose_spec
  obtain ⟨C, hC, hCS, hvC, hpC, hqC⟩ := hs _ _ hp hq hqS.symm hfq.symm
  dsimp only
  rw [dif_pos hx]
  exact hh.eq_of_isPreconnected hC hCS (fun i _ => hvC i) hpC hqC

/-- Near a vertex there is no other one. -/
theorem eventually_ne_vertex [Finite ι] (v : ι → ℂ) (p : ℂ) : ∀ᶠ q in 𝓝[≠] p, ∀ i, v i ≠ q := by
  have h1 : (range v \ {p})ᶜ ∈ 𝓝 p :=
    ((finite_range v).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with q hq hne i hi
  exact hq ⟨⟨i, hi⟩, hne⟩

/-- A ray leads into the punctured neighbourhood of its origin. -/
theorem tendsto_ray_ne (p : ℂ) {a : ℂ} (ha : a ≠ 0) :
    Tendsto (fun u : ℝ => p + u * a) (𝓝[>] 0) (𝓝[≠] p) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h1 : Continuous fun u : ℝ => p + u * a := by fun_prop
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu
    simpa [ha] using (mem_Ioi.1 hu).ne'


/-- Right below a vertex there are no strings. -/
theorem notMem_below {n : ℕ} {p : ℂ} (h : IsVertexAt n S p) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, p - u * Complex.I ∉ S := by
  have h1 := (tendsto_ray_ne p (neg_ne_zero.2 Complex.I_ne_zero)).mono_right nhdsWithin_le_nhds
  filter_upwards [h1.eventually h, self_mem_nhdsWithin] with u hu h0
  rw [sub_eq_add_neg, ← mul_neg, hu, add_sub_cancel_left]
  intro h2
  have h3 := (abs_nonneg _).trans (abs_re_le_im_of_mem_cone h2)
  simp only [Complex.mul_im, Complex.neg_im, Complex.I_im, Complex.ofReal_re, Complex.neg_re,
    Complex.I_re, Complex.ofReal_im] at h3
  linarith [mem_Ioi.1 h0]

/-- **Colourings are carried from one set of strings to another** by functions with the same
colours that tell the regions and the strings apart. -/
theorem transfer [Finite ι] (hv : ∀ i, IsVertexAt (2 * (X i).2) S (v i))
    (hv' : ∀ i, IsVertexAt (2 * (X i).2) S' (v' i))
    (htop : ∀ᶠ y : ℝ in atTop, ∀ a : ℝ, (⟨a, y⟩ : ℂ) ∈ S ↔ (⟨a, y⟩ : ℂ) ∈ S')
    (hf : IsPlaneColouring X v univ S d e c f) (hf' : IsPlaneColouring X v' univ S' d e c f')
    (hh : IsPlaneColouring X v univ S d' e' c' h) {H : Prop → α → K}
    (hH : ∀ p, (∀ i, v i ≠ p) → h p = H (p ∈ S) (f p)) :
    IsPlaneColouring X v' univ S' d' e' c' fun q => H (q ∈ S') (f' q) := by
  have hI : -Complex.I ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
  have hne (i : ι) {a : ℂ} (ha : a ≠ 0) : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ j, v j ≠ v i + u * a :=
    (tendsto_ray_ne _ ha).eventually (eventually_ne_vertex v (v i))
  refine ⟨fun q hq => ?_, fun i _ => ?_, fun i _ m hm => ?_, fun i _ m hm => ?_, ?_⟩
  · filter_upwards [hf'.eventually_eq q hq] with q' h1 h2
    simp only [h1 h2, h2]
  · obtain ⟨u, h1, h2, h3, h4⟩ := ((notMem_below (hv i)).and ((hf.below i (mem_univ i)).and
      ((hh.below i (mem_univ i)).and (hne i hI)))).exists
    have h5 : d' i 0 = H False (d i 0) := by
      rw [← h3, hH _ (by simpa [sub_eq_add_neg] using h4), h2, eq_false h1]
    filter_upwards [notMem_below (hv' i), hf'.below i (mem_univ i)] with u h6 h7
    rw [h7, eq_false h6, h5]
  · have h0 : gapDir (2 * (X i).2) m ≠ 0 := fun h0 => by
      have h1 := dir_im_pos (gap_mem hm.le).1 (gap_mem hm.le).2
      rw [← gapDir, h0] at h1
      exact h1.false
    obtain ⟨u, h1, h2, h3, h4⟩ := (((hv i).notMem_of_gap hm.le).and
      ((hf.gap i (mem_univ i) m hm).and ((hh.gap i (mem_univ i) m hm).and (hne i h0)))).exists
    have h5 : d' i m = H False (d i m) := by rw [← h3, hH _ h4, h2, eq_false h1]
    filter_upwards [(hv' i).notMem_of_gap hm.le, hf'.gap i (mem_univ i) m hm] with u h6 h7
    rw [h7, eq_false h6, h5]
  · have h0 : markDir (2 * (X i).2) m ≠ 0 := Complex.exp_ne_zero _
    obtain ⟨u, h1, h2, h3, h4⟩ := (((hv i).mem_of_mark hm).and ((hf.mark i (mem_univ i) m hm).and
      ((hh.mark i (mem_univ i) m hm).and (hne i h0)))).exists
    have h5 : e' i m = H True (e i m) := by rw [← h3, hH _ h4, h2, eq_true h1]
    filter_upwards [(hv' i).mem_of_mark hm, hf'.mark i (mem_univ i) m hm] with u h6 h7
    rw [h7, eq_true h6, h5]
  · have h1 : ∀ᶠ y : ℝ in atTop, ∀ i, (v i).im < y :=
      eventually_all.2 fun i => eventually_gt_atTop _
    filter_upwards [htop, hf.top, hf'.top, hh.top, h1] with y h2 h3 h4 h5 h6 a
    have h7 : leftCount S' ⟨a, y⟩ = leftCount S ⟨a, y⟩ := by
      rw [leftCount, leftCount]
      congr 1
      ext w
      refine ⟨fun ⟨h8, h9, h10⟩ => ⟨?_, h9, h10⟩, fun ⟨h8, h9, h10⟩ => ⟨?_, h9, h10⟩⟩
      · rw [← Complex.eta w, show w.im = y from h9] at h8 ⊢
        exact (h2 _).2 h8
      · rw [← Complex.eta w, show w.im = y from h9] at h8 ⊢
        exact (h2 _).1 h8
    rw [h4, h7, ← h2 a, ← h3, ← hH _ fun i hi => (h6 i).ne (by rw [hi]), h5]


variable {w w' : List (Slice ι)} {s t r : ℝ} {B B' : Set ℝ} {z z' : ℕ → ℂ}

/-- The colours on the two sides of a string are a function of the colour of the string. -/
theorem exists_sides [Finite ι] (hD : IsDrawing X v s t r ∅ w B S) (hz : HasEvents X v w S z)
    (hi : ∀ i, i ∈ discs w) (hf : IsPlaneColouring X v univ S d e c f) (hs : Separates v S f) :
    ∃ σ : α → Set α, (∀ q ∈ S, (∀ k < w.length, (z k).im ≠ q.im) →
        sideValues S f q = σ (f q)) ∧
      (∀ i, ∀ m < 2 * (X i).2, σ (e i m) = {d i m, d i ((m + 1) % (2 * (X i).2))}) ∧
      ∀ t < B.ncard, σ (c t True) = {c t False, c (t + 1) False} := by
  have hI : {i | i ∈ discs w} = univ := eq_univ_of_forall hi
  obtain ⟨F, hG, hT, hFc, hF⟩ := IsPlaneColouring.exists_colouring hD hz (hI ▸ hf)
  let G : ℕ → ℕ → Prop → Set α := fun k t P => {a | P ∧ (a = F k t False ∨ a = F k (t + 1) False)}
  have hG0 : ∀ k t, G k t False = ∅ := fun k t => by simp [G]
  have hG1 : ∀ k t, G k t True = {F k t False, F k (t + 1) False} := fun k t => by
    ext; simp [G]
  have hgap : IsGapColouring X w (fun _ _ => (∅ : Set α)) fun k t => G k t False := fun k hk => by
    simp only [hG0]
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    split <;> simp
  have hstrand : IsStrandColouring X w
      (fun i m => ({d i m, d i ((m + 1) % (2 * (X i).2))} : Set α)) fun k t => G k t True := by
    simp only [hG1]
    exact hG.sides
  obtain ⟨g, hg, hgG⟩ := exists_isPlaneColouring hD hz hgap hstrand
  rw [hI] at hg
  obtain ⟨H, hH⟩ := hs.exists_factor hg
  have hnv : ∀ q : ℂ, (∀ k < w.length, (z k).im ≠ q.im) → ∀ i, v i ≠ q := fun q hq i h1 => by
    obtain ⟨k, hk, h2, -⟩ := hz.exists_vertex (hi i)
    exact hq k hk (by rw [← h2, h1])
  have hσ : ∀ q ∈ S, (∀ k < w.length, (z k).im ≠ q.im) → sideValues S f q = H True (f q) :=
    fun q hq hne => by
      rw [hD.sideValues_eq hz (fun q hq => (hF q hq).symm) hq hne, ← eq_true hq,
        ← hH q (hnv q hne), hgG q hne, rowColour, eq_true hq, hG1]
  refine ⟨H True, hσ, fun i m hm => ?_, fun t ht => ?_⟩
  · obtain ⟨k, hk, h1, h2⟩ := hz.exists_vertex (hi i)
    have hv : IsVertexAt (2 * (X i).2) S (v i) := by
      obtain ⟨p, h2⟩ := h2
      have h3 := hz.event k hk
      rw [h2] at h3
      rw [h1]
      exact h3.2.2.2
    have h0 : markDir (2 * (X i).2) m ≠ 0 := Complex.exp_ne_zero _
    obtain ⟨u, h3, h4, h5, h6⟩ := ((hv.mem_of_mark hm).and ((hf.mark i (mem_univ i) m hm).and
      ((hg.mark i (mem_univ i) m hm).and
        ((tendsto_ray_ne _ h0).eventually (eventually_ne_vertex v (v i)))))).exists
    rw [← h4, ← eq_true h3, ← hH _ h6, h5]
  · have h1 : IsPlace X w (w.length, t) := by
      refine ⟨le_rfl, B.ncard, ?_, ht⟩
      have h2 := hD.runs
      rwa [ncard_empty, ← List.take_length (l := w)] at h2
    obtain ⟨q, hq, -, hne, h2, h3⟩ := hD.exists_place hz h1 finite_empty
    dsimp only at h2 h3
    have h4 : f q = c t True := by rw [← hF q hne, rowColour, h2, h3, eq_true hq, hFc]
    rw [← h4, ← hσ q hq hne, hD.sideValues_eq hz (fun q hq => (hF q hq).symm) hq hne, h2, h3, hFc]

/-- The colours on the sides of a string under a function of the colours. -/
theorem sideValues_comp [Finite ι] (hD : IsDrawing X v s t r ∅ w B S) (hz : HasEvents X v w S z)
    (hi : ∀ i, i ∈ discs w) (hf : IsPlaneColouring X v univ S d e c f)
    (hh : IsPlaneColouring X v univ S d' e' c' h) {H : Prop → α → K}
    (hH : ∀ p, (∀ i, v i ≠ p) → h p = H (p ∈ S) (f p)) {q : ℂ} (hq : q ∈ S)
    (hne : ∀ k < w.length, (z k).im ≠ q.im) :
    sideValues S h q = H False '' sideValues S f q := by
  have hI : {i | i ∈ discs w} = univ := eq_univ_of_forall hi
  have hfh : IsPlaneColouring X v univ S (fun i m => (d i m, d' i m)) (fun i m => (e i m, e' i m))
      (fun t P => (c t P, c' t P)) fun q => (f q, h q) := by
    refine ⟨fun q hq => ?_, fun i hi => ?_, fun i hi m hm => ?_, fun i hi m hm => ?_, ?_⟩
    · filter_upwards [hf.eventually_eq q hq, hh.eventually_eq q hq] with q' h1 h2 h3
      rw [h1 h3, h2 h3]
    · filter_upwards [hf.below i hi, hh.below i hi] with u h1 h2
      rw [h1, h2]
    · filter_upwards [hf.gap i hi m hm, hh.gap i hi m hm] with u h1 h2
      rw [h1, h2]
    · filter_upwards [hf.mark i hi m hm, hh.mark i hi m hm] with u h1 h2
      rw [h1, h2]
    · filter_upwards [hf.top, hh.top] with y h1 h2 a
      rw [h1, h2]
  obtain ⟨F, -, -, -, hF⟩ := IsPlaneColouring.exists_colouring hD hz (hI ▸ hfh)
  have hnv : ∀ i, v i ≠ q := fun i h1 => by
    obtain ⟨k, hk, h2, -⟩ := hz.exists_vertex (hi i)
    exact hne k hk (by rw [← h2, h1])
  have h1 := hD.sideValues_eq hz (fun q hq => (hF q hq).symm) hq hne
  have h2 := hD.sideValues_eq hz (h := f) (F := fun k t P => (F k t P).1)
    (fun q hq => (congrArg Prod.fst (hF q hq)).symm) hq hne
  have h3 := hD.sideValues_eq hz (h := h) (F := fun k t P => (F k t P).2)
    (fun q hq => (congrArg Prod.snd (hF q hq)).symm) hq hne
  have h4 : ∀ x ∈ sideValues S (fun q => (f q, h q)) q, x.2 = H False x.1 := by
    rintro x hx
    have hv : (range v)ᶜ ∈ 𝓝 q := (finite_range v).isClosed.isOpen_compl.mem_nhds
      fun ⟨i, hi⟩ => hnv i hi
    obtain ⟨q', ⟨h5, rfl⟩, h6⟩ := (hx.and_eventually hv).exists
    exact (hH _ fun i hi => h6 ⟨i, hi⟩).trans (by rw [eq_false h5])
  rw [h1] at h4
  rw [h2, h3, image_pair, h4 _ (Or.inl rfl), h4 _ (Or.inr rfl)]

/-- A string of the colour `a` ends at no vertex and at none of the `n` upper ends. -/
def IsLoopColour (X : ι → Colour) (n : ℕ) (e : ι → ℕ → α) (c : ℕ → Prop → α) (a : α) : Prop :=
  (∀ i, ∀ m < 2 * (X i).2, a ≠ e i m) ∧ ∀ t < n, a ≠ c t True

/-- The strands `x` and `x'` of two drawings are seen at points with the same colour. -/
def Matched (w w' : List (Slice ι)) (S S' : Set ℂ) (z z' : ℕ → ℂ) (f f' : ℂ → α)
    (x x' : ℕ × ℕ) : Prop :=
  ∃ q ∈ S, ∃ q' ∈ S', (∀ k < w.length, (z k).im ≠ q.im) ∧
    (∀ k < w'.length, (z' k).im ≠ q'.im) ∧ f q = f' q' ∧
    (storey z w.length q.im, leftCount S q) = x ∧ (storey z' w'.length q'.im, leftCount S' q') = x'

/-- **Drawings with the same regions and strings have the same colourings**, strand by strand. -/
theorem carries [Finite ι] (hD : IsDrawing X v s t r ∅ w B S) (hz : HasEvents X v w S z)
    (hi : ∀ i, i ∈ discs w) (hD' : IsDrawing X v' s t r ∅ w' B S') (hz' : HasEvents X v' w' S' z')
    (hi' : ∀ i, i ∈ discs w') (hf : IsPlaneColouring X v univ S d e c f)
    (hf' : IsPlaneColouring X v' univ S' d e c f') (hs : Separates v S f)
    (hs' : Separates v' S' f')
    (hex : ∀ q' ∈ S', (∀ i, v' i ≠ q') → ∃ q ∈ S, (∀ i, v i ≠ q) ∧ f q = f' q')
    (hside : ∀ q ∈ S, ∀ q' ∈ S', (∀ i, v i ≠ q) → (∀ i, v' i ≠ q') → f q = f' q' →
      IsLoopColour X B.ncard e c (f q) → sideValues S f q = sideValues S' f' q') :
    Carries X w w' (Matched w w' S S' z z' f f') := by
  have hI : {i | i ∈ discs w} = univ := eq_univ_of_forall hi
  have hI' : {i | i ∈ discs w'} = univ := eq_univ_of_forall hi'
  have hnv : ∀ q : ℂ, (∀ k < w.length, (z k).im ≠ q.im) → ∀ i, v i ≠ q := fun q hq i h1 => by
    obtain ⟨k, hk, h2, -⟩ := hz.exists_vertex (hi i)
    exact hq k hk (by rw [← h2, h1])
  have hnv' : ∀ q : ℂ, (∀ k < w'.length, (z' k).im ≠ q.im) → ∀ i, v' i ≠ q := fun q hq i h1 => by
    obtain ⟨k, hk, h2, -⟩ := hz'.exists_vertex (hi' i)
    exact hq k hk (by rw [← h2, h1])
  have hvert {u : ι → ℂ} {l : List (Slice ι)} {T : Set ℂ} {y : ℕ → ℂ} (hy : HasEvents X u l T y)
      (hl : ∀ i, i ∈ discs l) (i : ι) : IsVertexAt (2 * (X i).2) T (u i) := by
    obtain ⟨k, hk, h1, p, h2⟩ := hy.exists_vertex (hl i)
    have h3 := hy.event k hk
    rw [h2] at h3
    rw [h1]
    exact h3.2.2.2
  have htop : ∀ᶠ y : ℝ in atTop, ∀ a : ℝ, (⟨a, y⟩ : ℂ) ∈ S ↔ (⟨a, y⟩ : ℂ) ∈ S' := by
    filter_upwards [eventually_ge_atTop t] with y hy a
    rw [hD.above _ hy, hD'.above _ hy]
  obtain ⟨σ, hσ, hσe, hσc⟩ := exists_sides hD hz hi hf hs
  obtain ⟨σ', hσ', hσe', hσc'⟩ := exists_sides hD' hz' hi' hf' hs'
  refine ⟨fun x' hx' => ?_, fun {K d' e' F} hF => ?_⟩
  · obtain ⟨q', hq', -, hne', h1, h2⟩ := hD'.exists_place hz' hx' finite_empty
    obtain ⟨q₀, hq₀, hv₀, hfq₀⟩ := hex q' hq' (hnv' q' hne')
    have h3 : ∀ᶠ q in 𝓝 q₀, ∀ k < w.length, (z k).im ≠ q₀.im → (z k).im ≠ q.im := by
      have h4 : ∀ᶠ q in 𝓝 q₀, ∀ k ∈ {k | k < w.length}, (z k).im ≠ q₀.im → (z k).im ≠ q.im := by
        rw [eventually_all_finite (finite_lt_nat _)]
        intro k _
        by_cases h5 : (z k).im = q₀.im
        · exact Eventually.of_forall fun q h => absurd h5 h
        · filter_upwards [Complex.continuous_im.continuousAt.eventually_ne (Ne.symm h5)]
            with q hq _ using hq.symm
      exact h4
    obtain ⟨q, ⟨h4, -, h5⟩, h6, h7⟩ := ((frequently_same hz hD.isClosed (fun i _ => hv₀ i)
      q₀.im).and_eventually (h3.and (hf.eventually_eq q₀ fun i _ => hv₀ i))).exists
    have hq : q ∈ S := h5.2 hq₀
    have hne : ∀ k < w.length, (z k).im ≠ q.im := fun k hk h8 =>
      (eq_or_ne (z k).im q₀.im).elim (fun h9 => h4 (h8.symm.trans h9)) fun h9 => h6 k hk h9 h8
    exact ⟨_, hD.isPlace hz hq hne, q, hq, q', hq', hne, hne', (h7 h5).trans hfq₀, rfl,
      Prod.ext h1 h2⟩
  · obtain ⟨h, hh, hhF⟩ := exists_isPlaneColouring hD hz hF.gap hF.strand
    rw [hI] at hh
    obtain ⟨H, hH⟩ := hs.exists_factor hh
    have hh' := transfer (hvert hz hi) (hvert hz' hi') htop hf hf' hh hH
    obtain ⟨F', hG, hT, htop', hF'⟩ := IsPlaneColouring.exists_colouring hD' hz' (hI' ▸ hh')
    refine ⟨F', ⟨hG, hT⟩, htop', ?_⟩
    rintro _ _ ⟨q, hq, q', hq', hne, hne', hqq, rfl, rfl⟩
    have h1 : sideValues S f q = sideValues S' f' q' := by
      by_cases h2 : IsLoopColour X B.ncard e c (f q)
      · exact hside q hq q' hq' (hnv q hne) (hnv' q' hne') hqq h2
      rw [hσ q hq hne, hσ' q' hq' hne', ← hqq]
      rw [IsLoopColour, not_and_or] at h2
      push Not at h2
      rcases h2 with ⟨i, m, hm, h2⟩ | ⟨t, ht, h2⟩
      · rw [h2, hσe i m hm, hσe' i m hm]
      · rw [h2, hσc t ht, hσc' t ht]
    have h2 := hD'.sideValues_eq hz' (fun q hq => (hF' q hq).symm) hq' hne'
    have h3 := hD.sideValues_eq hz hhF hq hne
    refine Prod.ext ?_ ?_
    · have h4 := hF' q' hne'
      have h5 := hhF q hne
      rw [rowColour, eq_true hq'] at h4
      rw [rowColour, eq_true hq] at h5
      simp only [view]
      rw [h4, ← h5, hH q (hnv q hne), eq_true hq, hqq]
    · rw [view, ← h2, view, ← h3, sideValues_comp hD hz hi hf hh hH hq hne, h1]
      exact sideValues_comp (H := H) hD' hz' hi' hf' hh' (fun _ _ => rfl) hq' hne'

/-- The relation between the strands, read backwards. -/
theorem flip_matched : flip (Matched w w' S S' z z' f f') = Matched w' w S' S z' z f' f := by
  ext x' x
  exact ⟨fun ⟨q, hq, q', hq', h1, h2, h3, h4, h5⟩ => ⟨q', hq', q, hq, h2, h1, h3.symm, h5, h4⟩,
    fun ⟨q', hq', q, hq, h1, h2, h3, h4, h5⟩ => ⟨q, hq, q', hq', h2, h1, h3.symm, h5, h4⟩⟩

/-- A list of slices isotopic to that of a picture is the list of a picture. -/
theorem exists_isotopic {Y : Colour} {T : Picture X Y} (h : IsoIn X 0 (2 * Y.2) T.word w') :
    ∃ T' : Picture X Y, T'.word = w' ∧ Isotopic T T' := by
  have h1 : ∀ {l l'}, IsoIn X 0 (2 * Y.2) l l' → (IsShaded X Y.1 l ↔ IsShaded X Y.1 l') := by
    intro l l' h
    induction h with
    | rel _ _ h => exact isShaded_iff_of_step h.2.2
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have h2 := valid_iff.1 T.valid
  refine ⟨⟨w', valid_iff.2 ⟨h.runs_iff.1 h2.1, (h1 h).1 h2.2⟩,
    h.perm_discs.nodup_iff.1 T.nodup, fun i => h.perm_discs.mem_iff.1 (T.mem i)⟩, rfl, ?_⟩
  exact isotopic_iff.2 h

variable {φ : ℂ ≃ₜ ℂ} {v₁ : ι → ℂ}

/-- A colouring is carried along by a homeomorphism that is a translation near the vertices. -/
theorem map_isPlaneColouring (hf : IsPlaneColouring X v univ S d e c f)
    (hbox : ∀ z, φ z ≠ z → |z.re| < r ∧ s < z.im ∧ z.im < t)
    (hφ : ∀ i, ∀ᶠ z in 𝓝 (v i), φ z = z + (v₁ i - v i)) :
    IsPlaneColouring X v₁ univ (φ '' S) d e c (f ∘ φ.symm) := by
  have hv : ∀ i, φ (v i) = v₁ i := fun i => by rw [(hφ i).self_of_nhds, add_sub_cancel]
  have hray {i : ι} {a : ℂ} (ha : a ≠ 0) :
      ∀ᶠ u : ℝ in 𝓝[>] 0, φ.symm (v₁ i + u * a) = v i + u * a := by
    filter_upwards [((tendsto_ray_ne (v i) ha).mono_right nhdsWithin_le_nhds).eventually (hφ i)]
      with u hu
    rw [φ.symm_apply_eq, hu]
    ring
  have hI : -Complex.I ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
  refine ⟨fun q hq => ?_, fun i hi => ?_, fun i hi m hm => ?_, fun i hi m hm => ?_, ?_⟩
  · have h1 := hf.eventually_eq (φ.symm q) fun i hi h => hq i hi (by rw [← hv, h, φ.apply_symm_apply])
    filter_upwards [φ.symm.continuous.continuousAt.eventually h1] with q' h2 h3
    simp only [φ.image_eq_preimage_symm, mem_preimage] at h3
    exact h2 h3
  · filter_upwards [hf.below i hi, hray hI] with u h1 h2
    rw [Function.comp_apply, sub_eq_add_neg, ← mul_neg, h2, mul_neg, ← sub_eq_add_neg, h1]
  · have h0 : gapDir (2 * (X i).2) m ≠ 0 := fun h0 => by
      have h1 := dir_im_pos (gap_mem hm.le).1 (gap_mem hm.le).2
      rw [← gapDir, h0] at h1
      exact h1.false
    filter_upwards [hf.gap i hi m hm, hray h0] with u h1 h2
    rw [Function.comp_apply, h2, h1]
  · have h0 : markDir (2 * (X i).2) m ≠ 0 := Complex.exp_ne_zero _
    filter_upwards [hf.mark i hi m hm, hray h0] with u h1 h2
    rw [Function.comp_apply, h2, h1]
  · filter_upwards [hf.top, eventually_ge_atTop t] with y h1 h2 a
    have h3 : ∀ z : ℂ, z.im = y → φ z = z := fun z hz => by_contra fun h =>
      ((hbox z h).2.2.trans_le (h2.trans hz.ge)).false
    have h4 : ∀ z : ℂ, z.im = y → (z ∈ φ '' S ↔ z ∈ S) := fun z hz => by
      conv_lhs => rw [← h3 z hz]
      exact φ.injective.mem_set_image
    have h5 : leftCount (φ '' S) ⟨a, y⟩ = leftCount S ⟨a, y⟩ := by
      rw [leftCount, leftCount]
      congr 1
      ext w
      exact and_congr_left fun h => h4 w h.1
    have h6 : φ.symm ⟨a, y⟩ = ⟨a, y⟩ := by rw [φ.symm_apply_eq, h3 _ rfl]
    rw [Function.comp_apply, h6, h1, h5, h4 _ rfl]

/-- The regions and strings are told apart after a homeomorphism as well. -/
theorem Separates.map (hs : Separates v S f) (hv : ∀ i, φ (v i) = v₁ i) :
    Separates v₁ (φ '' S) (f ∘ φ.symm) := by
  have hS : ∀ p, p ∈ φ '' S ↔ φ.symm p ∈ S := fun p => by rw [φ.image_eq_preimage_symm]; rfl
  intro p q hp hq hpq hfpq
  rw [hS, hS] at hpq
  obtain ⟨C, hC, hCS, hvC, hpC, hqC⟩ := hs (φ.symm p) (φ.symm q)
    (fun i h => hp i (by rw [← hv, h, φ.apply_symm_apply]))
    (fun i h => hq i (by rw [← hv, h, φ.apply_symm_apply])) hpq hfpq
  refine ⟨φ '' C, hC.image _ φ.continuous.continuousOn, hCS.imp (image_mono ·) fun h => ?_,
    fun i h => hvC i ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ h1
    exact h hx (φ.injective.mem_set_image.1 h1)
  · rwa [← hv, φ.injective.mem_set_image] at h
  · exact ⟨_, hpC, φ.apply_symm_apply p⟩
  · exact ⟨_, hqC, φ.apply_symm_apply q⟩

/-- The colours on the sides of a string are carried along by a homeomorphism. -/
theorem sideValues_map (q : ℂ) : sideValues (φ '' S) (f ∘ φ.symm) (φ q) = sideValues S f q := by
  ext κ
  rw [sideValues, mem_ofPred, ← φ.map_nhds_eq, frequently_map]
  simp only [Function.comp_apply, φ.symm_apply_apply, φ.injective.mem_set_image]
  rfl

variable {k : ℕ}

/-- **Sketches with the same regions and strings are carried onto each other.**  Two sketches of
strings with vertices and ends are given, each with a function that tells its regions and its
strings apart.  The functions have the same colours around the vertices and at the ends, they have
the same colours on the strings, and the strings without ends have the same colours on their
sides. -/
theorem isCarried_of_colouring [Finite ι] (hS : IsSketch X v (2 * k) S) (hS' : IsSketch X v' (2 * k) S')
    (hf : IsPlaneColouring X v univ S d e c f) (hf' : IsPlaneColouring X v' univ S' d e c f')
    (hs : Separates v S f) (hs' : Separates v' S' f')
    (hex : ∀ q ∈ S, (∀ i, v i ≠ q) → ∃ q' ∈ S', (∀ i, v' i ≠ q') ∧ f' q' = f q)
    (hex' : ∀ q' ∈ S', (∀ i, v' i ≠ q') → ∃ q ∈ S, (∀ i, v i ≠ q) ∧ f q = f' q')
    (hside : ∀ q ∈ S, ∀ q' ∈ S', (∀ i, v i ≠ q) → (∀ i, v' i ≠ q') → f q = f' q' →
      IsLoopColour X (2 * k) e c (f q) → sideValues S f q = sideValues S' f' q') :
    IsCarried (-3 / 5) (3 / 5) (3 / 5) univ v S v' S' := by
  obtain ⟨w, v₁, S₁, hc, hD, hn, hi⟩ := hS.exists_isDrawing
  obtain ⟨w', v₂, S₂, hc', hD', hn', hi'⟩ := hS'.exists_isDrawing
  suffices h : IsCarried (-3 / 5) (3 / 5) (1 / 2) univ v₁ S₁ v₂ S₂ from
    ((hc.mono (by norm_num) (by norm_num) (by norm_num) subset_rfl).trans
      (h.mono le_rfl le_rfl (by norm_num) subset_rfl)).trans
      (hc'.symm.mono (by norm_num) (by norm_num) (by norm_num) subset_rfl)
  obtain ⟨φ, -, hbox, rfl, hφ⟩ := hc
  obtain ⟨ψ, -, hbox', rfl, hψ⟩ := hc'
  have hv : ∀ i, φ (v i) = v₁ i := fun i => by
    rw [(hφ i (mem_univ i)).self_of_nhds, add_sub_cancel]
  have hv' : ∀ i, ψ (v' i) = v₂ i := fun i => by
    rw [(hψ i (mem_univ i)).self_of_nhds, add_sub_cancel]
  replace hf := map_isPlaneColouring hf hbox fun i => hφ i (mem_univ i)
  replace hf' := map_isPlaneColouring hf' hbox' fun i => hψ i (mem_univ i)
  replace hs := hs.map hv
  replace hs' := hs'.map hv'
  have hne (q : ℂ) (hq : ∀ i, v₁ i ≠ φ q) (i : ι) : v i ≠ q := fun h => hq i (by rw [← hv, h])
  have hne' (q : ℂ) (hq : ∀ i, v₂ i ≠ ψ q) (i : ι) : v' i ≠ q := fun h => hq i (by rw [← hv', h])
  have hB : (ends (2 * k)).ncard = 2 * k := ncard_ends _
  -- the shadings of the vertices
  obtain ⟨T, rfl, hT⟩ := hD.exists_picture hB hn hi false
  have hT' : IsDrawing (fun i => (shade false (leftCount (φ '' S) (v₁ i)), (X i).2)) v₂ (-1 / 2)
      (1 / 2) (1 / 2) ∅ w' (ends (2 * k)) (ψ '' S') := ⟨hD'.1, hD'.2, hD'.3, hD'.4, hD'.5⟩
  generalize hX : (fun i => (shade false (leftCount (φ '' S) (v₁ i)), (X i).2)) = X₀ at T hT hT'
  have hX2 : ∀ i, (X₀ i).2 = (X i).2 := fun i => by rw [← hX]
  replace hf : IsPlaneColouring X₀ v₁ univ (φ '' S) d e c (f ∘ φ.symm) := by
    subst hX
    exact ⟨hf.1, hf.2, hf.3, hf.4, hf.5⟩
  replace hf' : IsPlaneColouring X₀ v₂ univ (ψ '' S') d e c (f' ∘ ψ.symm) := by
    subst hX
    exact ⟨hf'.1, hf'.2, hf'.3, hf'.4, hf'.5⟩
  have hl : ∀ a, IsLoopColour X₀ (2 * k) e c a → IsLoopColour X (2 * k) e c a := fun a h =>
    ⟨fun i m hm => h.1 i m (hX2 i ▸ hm), h.2⟩
  obtain ⟨z, hz⟩ := hT.exists_hasEvents
  obtain ⟨z', hz'⟩ := hT'.exists_hasEvents
  have h1 : Carries X₀ T.word w' (Matched T.word w' (φ '' S) (ψ '' S') z z' (f ∘ φ.symm)
      (f' ∘ ψ.symm)) := by
    refine carries hT hz hi hT' hz' hi' hf hf' hs hs' ?_ ?_
    · rintro _ ⟨q', hq', rfl⟩ h
      obtain ⟨q, hq, h1, h2⟩ := hex' q' hq' (hne' q' h)
      exact ⟨φ q, mem_image_of_mem _ hq, fun i h => h1 i (φ.injective ((hv i).trans h)), by simpa⟩
    · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ h1 h2 h3 h4
      rw [sideValues_map, sideValues_map]
      simp only [Function.comp_apply, Homeomorph.symm_apply_apply, hB] at h3 h4
      exact hside q hq q' hq' (hne q h1) (hne' q' h2) h3 (hl _ h4)
  have h2 : Carries X₀ w' T.word (flip (Matched T.word w' (φ '' S) (ψ '' S') z z' (f ∘ φ.symm)
      (f' ∘ ψ.symm))) := by
    rw [flip_matched]
    refine carries hT' hz' hi' hT hz hi hf' hf hs' hs ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩ h
      obtain ⟨q', hq', h1, h2⟩ := hex q hq (hne q h)
      exact ⟨ψ q', mem_image_of_mem _ hq', fun i h => h1 i (ψ.injective ((hv' i).trans h)), by simpa⟩
    · rintro _ ⟨q', hq', rfl⟩ _ ⟨q, hq, rfl⟩ h1 h2 h3 h4
      rw [sideValues_map, sideValues_map]
      simp only [Function.comp_apply, Homeomorph.symm_apply_apply, hB] at h3 h4
      exact (hside q hq q' hq' (hne q h2) (hne' q' h1) h3.symm (hl _ (h3 ▸ h4))).symm
  have hr := hT.runs
  have hr' := hT'.runs
  rw [ncard_empty, hB] at hr hr'
  obtain ⟨T', rfl, hTT⟩ := exists_isotopic (T := T)
    (isoIn_of_carries hr hr' hn hn' (fun i => iff_of_true (hi i) (hi' i)) h1 h2)
  exact isCarried_of_isotopic hTT (by norm_num) (by norm_num) hB hT hT' (by norm_num) (by norm_num)

end Checks.RecordColours
