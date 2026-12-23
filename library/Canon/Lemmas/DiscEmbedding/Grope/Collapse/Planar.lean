/-
A disc with round holes squeezes onto their edges and finitely many arcs.
-/
import Canon.Lemmas.DiscEmbedding.Grope.Collapse.ArcUnion
import Canon.Lemmas.DiscEmbedding.Grope.Collapse.Distance
import Canon.Lemmas.DiscEmbedding.Grope.Collapse.Shrink
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A disc with holes squeezes onto a graph

The closed unit disc less finitely many disjoint open round holes, as a horizontal set of
`ℂ × ℂ`, squeezes onto the edges of the holes together with an arc union through any given
finite set. The holes may be points. If the holes have disjoint shadows on the real
axis the squeeze is vertical, towards the graph of a function through all centres; in general
they are shrunk and the disc turned first.

## Main definitions and results

* `DiscEmbedding.IsDiscSpine P ε F L`: edges of the holes and arcs through `F`.
* `DiscEmbedding.exists_isDiscSpine`: the squeeze.
* `DiscEmbedding.exists_squeezesOnto_intervals`: the squeeze of a disc onto given real intervals.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- The set `L` consists of the edges of the holes and an arc union in the kept disc which meets
each edge in finitely many points, and `F` lies in `L`. -/
structure IsDiscSpine (P : Finset ℂ) (ε : ℝ) (F : Finset ℂ) (L : Set ℂ) : Prop where
  /-- It is closed. -/
  isClosed : IsClosed L
  /-- It lies in the kept disc. -/
  subset : L ⊆ keptDisc P ε
  /-- It contains the edges. -/
  sphere_subset : ∀ p ∈ P, sphere p ε ⊆ L
  /-- It contains the given points. -/
  mem_of_mem : ∀ f ∈ F, f ∈ keptDisc P ε → f ∈ L
  /-- Off the edges it is an arc union. -/
  exists_arcs : ∃ A, IsArcUnion 𝓘(ℝ, ℂ) A ∧ L = (⋃ p ∈ P, sphere p ε) ∪ A ∧
    ∀ p ∈ P, (sphere p ε ∩ A).Finite

/-- An interval less finitely many open intervals is a finite union of closed intervals, which
meet at most at their ends. -/
private theorem exists_Icc_cover (s : Finset (ℝ × ℝ)) (hs : ∀ i ∈ s, i.1 ≤ i.2) (a b : ℝ) :
    ∃ t : Finset (ℝ × ℝ), (∀ i ∈ t, i.1 ≤ i.2) ∧
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → (Icc i.1 i.2 ∩ Icc j.1 j.2).Subsingleton) ∧
      Icc a b \ (⋃ i ∈ s, Ioo i.1 i.2) = ⋃ i ∈ t, Icc i.1 i.2 := by
  classical
  suffices ∃ t : Finset (ℝ × ℝ),
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → (Icc i.1 i.2 ∩ Icc j.1 j.2).Subsingleton) ∧
      Icc a b \ (⋃ i ∈ s, Ioo i.1 i.2) = ⋃ i ∈ t, Icc i.1 i.2 by
    obtain ⟨t, hsub, ht⟩ := this
    refine ⟨{i ∈ t | i.1 ≤ i.2}, fun i hi => (Finset.mem_filter.1 hi).2, fun i hi j hj =>
      hsub i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1, ht.trans ?_⟩
    ext x
    simp only [mem_iUnion, Finset.mem_filter, exists_prop]
    exact ⟨fun ⟨i, hi, hx⟩ => ⟨i, ⟨hi, hx.1.trans hx.2⟩, hx⟩, fun ⟨i, hi, hx⟩ => ⟨i, hi.1, hx⟩⟩
  induction s using Finset.induction with
  | empty => exact ⟨{(a, b)}, by simp, by simp⟩
  | insert i s _ ih =>
    obtain ⟨t, hsub, ht⟩ := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
    refine ⟨(t.image fun u => (u.1, min u.2 i.1)) ∪ t.image fun u => (max u.1 i.2, u.2), ?_, ?_⟩
    · intro j hj k hk hjk x hx y hy
      have hin : ∀ w, w ∈ (t.image fun u => (u.1, min u.2 i.1)) ∪
          t.image (fun u => (max u.1 i.2, u.2)) → ∃ u ∈ t, Icc w.1 w.2 ⊆ Icc u.1 u.2 ∧
          ((w = (u.1, min u.2 i.1)) ∨ w = (max u.1 i.2, u.2)) := by
        intro w hw
        simp only [Finset.mem_union, Finset.mem_image] at hw
        rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · exact ⟨u, hu, Icc_subset_Icc le_rfl (min_le_left _ _), Or.inl rfl⟩
        · exact ⟨u, hu, Icc_subset_Icc (le_max_left _ _) le_rfl, Or.inr rfl⟩
      obtain ⟨u, hu, huI, huj⟩ := hin j hj
      obtain ⟨u', hu', huI', huk⟩ := hin k hk
      by_cases huu : u = u'
      · subst huu
        have hi := hs i (Finset.mem_insert_self i s)
        rcases huj with rfl | rfl <;> rcases huk with rfl | rfl
        · exact absurd rfl hjk
        · linarith [hx.1.2.trans (min_le_right _ _), (le_max_right u.1 i.2).trans hx.2.1,
            hy.1.2.trans (min_le_right _ _), (le_max_right u.1 i.2).trans hy.2.1]
        · linarith [hx.2.2.trans (min_le_right _ _), (le_max_right u.1 i.2).trans hx.1.1,
            hy.2.2.trans (min_le_right _ _), (le_max_right u.1 i.2).trans hy.1.1]
        · exact absurd rfl hjk
      · exact hsub u hu u' hu' huu ⟨huI hx.1, huI' hx.2⟩ ⟨huI hy.1, huI' hy.2⟩
    rw [Finset.set_biUnion_insert, union_comm, ← sdiff_sdiff, ht]
    ext x
    simp only [Set.mem_sdiff, mem_iUnion, exists_prop, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨u, hu, h1, h2⟩, h⟩
      rcases le_or_gt x i.1 with h' | h'
      · exact ⟨_, Or.inl ⟨u, hu, rfl⟩, h1, le_min h2 h'⟩
      · exact ⟨_, Or.inr ⟨u, hu, rfl⟩, max_le h1 (not_lt.1 fun h2' => h ⟨h', h2'⟩), h2⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩, h1, h2⟩
      · exact ⟨⟨u, hu, h1, h2.trans (min_le_left _ _)⟩,
          fun h => (h2.trans (min_le_right _ _)).not_gt h.1⟩
      · exact ⟨⟨u, hu, (le_max_left _ _).trans h1, h2⟩,
          fun h => ((le_max_right _ _).trans h1).not_gt h.2⟩

variable {P F : Finset ℂ} {ε : ℝ}

section Shadows

variable {g : ℝ → ℝ} {s : ℝ}

/-- Half the vertical chord of the hole at `p` over `x`. -/
private def chord (ε : ℝ) (p : ℂ) (x : ℝ) : ℝ := Real.sqrt (ε ^ 2 - (x - p.re) ^ 2)

private theorem chord_of_le (hε : 0 ≤ ε) {p : ℂ} {x : ℝ} (h : ε ≤ |x - p.re|) :
    chord ε p x = 0 :=
  Real.sqrt_eq_zero_of_nonpos (by nlinarith [sq_abs (x - p.re)])

private theorem sq_sign (hs : |s| = 1) : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]

/-- The height of a point over the graph, on the side of the sign `s`. -/
private def rise (g : ℝ → ℝ) (s : ℝ) (z : ℂ) : ℝ := s * (z.im - g z.re)

/-- The point over `x` at the height `u`. -/
private def lift (g : ℝ → ℝ) (s x u : ℝ) : ℂ := x + (g x + s * u : ℝ) * Complex.I

private theorem lift_re (x u : ℝ) : (lift g s x u).re = x := by simp [lift]

private theorem rise_lift (hs : |s| = 1) (x u : ℝ) : rise g s (lift g s x u) = u := by
  simp [rise, lift, ← mul_assoc, sq_sign hs]

private theorem lift_rise (hs : |s| = 1) (z : ℂ) : lift g s z.re (rise g s z) = z := by
  apply Complex.ext
  · simp [lift]
  · simp [lift, rise, ← mul_assoc, sq_sign hs]

private theorem sq_lift_le_one {z : ℂ} (hs : |s| = 1) (hz : z ∈ keptDisc P ε) :
    z.re ^ 2 + (g z.re + s * rise g s z) ^ 2 ≤ 1 := by
  have h := hz.1
  rw [← Complex.re_add_im z, Complex.norm_add_mul_I, Real.sqrt_le_one] at h
  rwa [rise, ← mul_assoc, sq_sign hs, one_mul, add_sub_cancel]

/-- A point above the graph and above the hole chords is kept, if a point further out is. -/
private theorem lift_mem_kept (hε : 0 ≤ ε) (hgp : ∀ p ∈ P, ∀ x, |x - p.re| ≤ ε → g x = p.im)
    (hgd : ∀ x, |x| ≤ 1 → x ^ 2 + g x ^ 2 ≤ 1) (hs : |s| = 1) {x u u' : ℝ}
    (hu' : 0 ≤ u') (huu' : u' ≤ u) (hu : x ^ 2 + (g x + s * u) ^ 2 ≤ 1)
    (hchord : ∀ p ∈ P, chord ε p x ≤ u') : lift g s x u' ∈ keptDisc P ε := by
  refine ⟨?_, fun p hp => ?_⟩
  · have hx : |x| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (g x + s * u)])
    have hb := hgd x hx
    rw [lift, Complex.norm_add_mul_I, Real.sqrt_le_one]
    rcases eq_or_lt_of_le (hu'.trans huu') with h0 | hpos
    · rw [show u' = 0 by linarith]
      simpa using hb
    · have hl : g x + s * u' = (1 - u' / u) * g x + u' / u * (g x + s * u) := by
        field_simp
        ring
      have ht : u' / u ≤ 1 := (div_le_one hpos).2 huu'
      rw [hl]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht) (div_nonneg hu' hpos.le))
        (sq_nonneg (g x - (g x + s * u))), mul_le_mul_of_nonneg_left hb (sub_nonneg.2 ht),
        mul_le_mul_of_nonneg_left hu (div_nonneg hu' hpos.le)]
  · rw [show lift g s x u' - p
        = ((x - p.re : ℝ) : ℂ) + ((g x + s * u' - p.im : ℝ) : ℂ) * Complex.I by
      apply Complex.ext <;> simp [lift]]
    rw [Complex.norm_add_mul_I]
    refine Real.le_sqrt_of_sq_le ?_
    rcases le_or_gt ε |x - p.re| with h | h
    · nlinarith [sq_abs (x - p.re), sq_nonneg (g x + s * u' - p.im)]
    · have hge := (Real.sqrt_le_left hu').1 (hchord p hp)
      rw [hgp p hp x h.le, add_sub_cancel_left, mul_pow, ← sq_abs s, hs]
      linarith

private theorem chord_le_rise (hε : 0 ≤ ε) (hgp : ∀ p ∈ P, ∀ x, |x - p.re| ≤ ε → g x = p.im)
    (hs : |s| = 1) {z : ℂ} (hz : z ∈ keptDisc P ε) (hr : 0 ≤ rise g s z) {p : ℂ}
    (hp : p ∈ P) : chord ε p z.re ≤ rise g s z := by
  rcases le_or_gt ε |z.re - p.re| with h | h
  · rw [chord_of_le hε h]
    exact hr
  · refine (Real.sqrt_le_left hr).2 ?_
    have := hz.2 p hp
    rw [← sq_le_sq₀ hε (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply] at this
    simp only [Complex.sub_re, Complex.sub_im] at this
    rw [rise, hgp p hp _ h.le, mul_pow, ← sq_abs s, hs]
    linarith

/-- The half of the kept disc on the side `s`. -/
private def side (P : Finset ℂ) (ε : ℝ) (g : ℝ → ℝ) (s : ℝ) : Set ℂ :=
  {z | z ∈ keptDisc P ε ∧ 0 ≤ rise g s z}

/-- The part of a half which stays. -/
private def sideSpine (P F : Finset ℂ) (ε : ℝ) (g : ℝ → ℝ) (s : ℝ) : Set ℂ :=
  {z | z ∈ side P ε g s ∧ (rise g s z = 0 ∨ (∃ p ∈ P, z ∈ sphere p ε) ∨
    ∃ f ∈ F, z.re = f.re ∧ rise g s z ≤ rise g s f)}

/-- The entries of the height below which nothing moves at the stage `n`. -/
private def entry (P F : Finset ℂ) (ε : ℝ) (g : ℝ → ℝ) (s : ℝ) (n : ℕ) (x : ℝ) : ↥P ⊕ ↥F → ℝ
  | .inl p => chord ε p x
  | .inr f => max (rise g s f) 0 * max 0 (1 - (n : ℝ) * |x - (f : ℂ).re|)

private theorem entry_nonneg (n : ℕ) (x : ℝ) (i : ↥P ⊕ ↥F) : 0 ≤ entry P F ε g s n x i := by
  rcases i with p | f
  · exact Real.sqrt_nonneg _
  · exact mul_nonneg (le_max_right _ _) (le_max_left _ _)

private theorem entry_le (n : ℕ) (x : ℝ) (i : ↥P ⊕ ↥F) :
    entry P F ε g s n x i ≤ ‖entry P F ε g s n x‖ :=
  (le_abs_self _).trans (norm_le_pi_norm (entry P F ε g s n x) i)

private theorem norm_entry_anti {m n : ℕ} (h : m ≤ n) (x : ℝ) :
    ‖entry P F ε g s n x‖ ≤ ‖entry P F ε g s m x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => le_trans ?_ (entry_le m x i)
  rw [Real.norm_of_nonneg (entry_nonneg n x i)]
  rcases i with p | f
  · exact le_rfl
  · have hmn : (m : ℝ) ≤ n := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by
      nlinarith [abs_nonneg (x - (f : ℂ).re)])) (le_max_right _ _)

private theorem continuous_norm_entry (n : ℕ) :
    Continuous fun x => ‖entry P F ε g s n x‖ := by
  refine continuous_norm.comp (continuous_pi fun i => ?_)
  rcases i with p | f
  · exact Continuous.sqrt (by fun_prop)
  · simp only [entry]
    fun_prop

/-- The vertical squeeze of one side. -/
private theorem squeezesOnto_side (hε : 0 ≤ ε) (hg : Continuous g)
    (hgp : ∀ p ∈ P, ∀ x, |x - p.re| ≤ ε → g x = p.im)
    (hgd : ∀ x, |x| ≤ 1 → x ^ 2 + g x ^ 2 ≤ 1) (hs : |s| = 1) :
    SqueezesOnto 𝓘(ℝ, ℂ × ℂ) (side P ε g s ×ˢ ({0} : Set ℂ))
      (sideSpine P F ε g s ×ˢ ({0} : Set ℂ)) := by
  have hrise : Continuous (rise g s) := by unfold rise; fun_prop
  have hS : IsCompact (side P ε g s ×ˢ ({0} : Set ℂ)) :=
    ((isCompact_keptDisc P ε).inter_right (isClosed_le continuous_const hrise)).prod
      isCompact_singleton
  have key := squeezesOnto_of_distance (E := ℂ × ℂ)
    (P := fun r z => (z.1 - ((r * s : ℝ) : ℂ) * Complex.I, z.2))
    (v := fun _ => (-((s : ℂ) * Complex.I), 0)) contDiff_const (fun z => by simp)
    (fun z => (contDiff_const.sub ((Complex.ofRealCLM.contDiff.comp
      (contDiff_id.mul contDiff_const)).mul contDiff_const)).prodMk contDiff_const)
    (fun r z => by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const r z.2)
      simpa using (((hasDerivAt_id r).mul_const s).ofReal_comp.mul_const Complex.I).const_sub z.1)
    hS (dn := fun n z => rise g s z.1 - ‖entry P F ε g s n z.1.re‖)
    (fun n => (hrise.comp continuous_fst).sub ((continuous_norm_entry n).comp
      (Complex.continuous_re.comp continuous_fst)))
    (fun m n hmn z => sub_le_sub_left (norm_entry_anti hmn _) _)
    (fun n z hz r hr => by
      obtain ⟨⟨hzk, -⟩, hzw⟩ := hz
      have hre : (z.1 - ((r * s : ℝ) : ℂ) * Complex.I).re = z.1.re := by simp
      have hrise' : rise g s (z.1 - ((r * s : ℝ) : ℂ) * Complex.I) = rise g s z.1 - r := by
        simp only [rise, hre]
        simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        linear_combination (-r) * sq_sign hs
      have h0 := norm_nonneg (entry P F ε g s n z.1.re)
      refine ⟨⟨⟨?_, ?_⟩, hzw⟩, ?_⟩
      · have := lift_mem_kept hε hgp hgd hs (u' := rise g s z.1 - r) (by linarith [hr.2])
          (sub_le_self _ hr.1) (sq_lift_le_one hs hzk) fun p hp =>
            (entry_le n z.1.re (Sum.inl ⟨p, hp⟩)).trans (by linarith [hr.2])
        change z.1 - ((r * s : ℝ) : ℂ) * Complex.I ∈ keptDisc P ε
        rwa [← lift_rise (g := g) hs (z.1 - _), hre, hrise']
      · change 0 ≤ rise g s (z.1 - ((r * s : ℝ) : ℂ) * Complex.I)
        linarith [hr.2]
      · simp only [hre, hrise']
        ring)
  suffices hset : sideSpine P F ε g s ×ˢ ({0} : Set ℂ) = {z | z ∈ side P ε g s ×ˢ ({0} : Set ℂ) ∧
      ∀ n : ℕ, rise g s z.1 - ‖entry P F ε g s n z.1.re‖ ≤ 0} by
    rw [hset]; exact key
  ext z
  simp only [mem_prod, mem_singleton_iff, sideSpine, sub_nonpos]
  constructor
  · rintro ⟨⟨hside, h⟩, hw⟩
    refine ⟨⟨hside, hw⟩, fun n => ?_⟩
    rcases h with h | ⟨p, hp, hps⟩ | ⟨f, hf, hre, hle⟩
    · rw [h]
      exact norm_nonneg _
    · refine le_trans ?_ (entry_le n z.1.re (Sum.inl ⟨p, hp⟩))
      rw [mem_sphere, dist_eq_norm] at hps
      have habs : |z.1.re - p.re| ≤ ε := by
        rw [← hps, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
      refine Real.le_sqrt_of_sq_le ?_
      rw [rise, hgp p hp _ habs, mul_pow, sq s, sq_sign hs, ← hps, Complex.sq_norm,
        Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]
      linarith
    · refine le_trans ?_ (entry_le n z.1.re (Sum.inr ⟨f, hf⟩))
      simp [entry, hre, hle]
  · rintro ⟨⟨hside, hw⟩, hall⟩
    refine ⟨⟨hside, ?_⟩, hw⟩
    by_contra! hne
    obtain ⟨h0, hsph, hseg⟩ := hne
    have hpos : 0 < rise g s z.1 := lt_of_le_of_ne hside.2 (Ne.symm h0)
    obtain ⟨n, hn⟩ := ((Finset.eventually_all F).2 fun f _ => show ∀ᶠ n : ℕ in atTop,
        z.1.re ≠ f.re → 1 ≤ (n : ℝ) * |z.1.re - f.re| by
      by_cases hne : z.1.re = f.re
      · exact Eventually.of_forall fun _ h => absurd hne h
      · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
          (abs_pos.2 (sub_ne_zero.2 hne)) |>.eventually_ge_atTop 1] with n hn _ using hn).exists
    refine absurd (hall n) (not_le.2 ((pi_norm_lt_iff hpos).2 fun i => ?_))
    rw [Real.norm_of_nonneg (entry_nonneg n _ i)]
    rcases i with ⟨p, hp⟩ | ⟨f, hf⟩
    · refine lt_of_le_of_ne (chord_le_rise hε hgp hs hside.1 hside.2 hp) fun he => hsph p hp ?_
      change chord ε p z.1.re = _ at he
      rcases le_or_gt ε |z.1.re - p.re| with h | h
      · rw [chord_of_le hε h] at he
        linarith
      · have hnn : 0 ≤ ε ^ 2 - (z.1.re - p.re) ^ 2 := by
          nlinarith [sq_abs (z.1.re - p.re), abs_nonneg (z.1.re - p.re)]
        rw [chord, Real.sqrt_eq_iff_mul_self_eq hnn hpos.le, rise, hgp p hp _ h.le] at he
        rw [mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hε, Complex.sq_norm,
          Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im]
        linear_combination -he - ((z.1.im - p.im) ^ 2) * sq_sign hs
    · simp only [entry]
      by_cases hre : z.1.re = f.re
      · have := hseg f hf hre
        simp only [hre, sub_self, abs_zero, mul_zero, sub_zero, max_eq_right zero_le_one, mul_one]
        exact max_lt this hpos
      · rw [max_eq_left (by linarith [hn f hf hre] : 1 - (n : ℝ) * |z.1.re - f.re| ≤ 0), mul_zero]
        exact hpos

/-- The kept disc squeezes onto the spines of its two sides. -/
private theorem squeezesOnto_sides (hε : 0 ≤ ε) (hg : Continuous g)
    (hgp : ∀ p ∈ P, ∀ x, |x - p.re| ≤ ε → g x = p.im)
    (hgd : ∀ x, |x| ≤ 1 → x ^ 2 + g x ^ 2 ≤ 1) :
    SqueezesOnto 𝓘(ℝ, ℂ × ℂ) (keptDisc P ε ×ˢ ({0} : Set ℂ))
      ((sideSpine P F ε g 1 ∪ sideSpine P F ε g (-1)) ×ˢ ({0} : Set ℂ)) := by
  have hrise : ∀ s, Continuous (rise g s) := fun s => by unfold rise; fun_prop
  have hboth : keptDisc P ε ⊆ side P ε g 1 ∪ side P ε g (-1) := fun z hz => by
    rcases le_total 0 (rise g 1 z) with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, by simp only [rise, neg_one_mul, one_mul] at h ⊢; linarith⟩
  have hside : keptDisc P ε = side P ε g 1 ∪ side P ε g (-1) :=
    subset_antisymm hboth (union_subset (fun z hz => hz.1) fun z hz => hz.1)
  have hdis : ∀ s, |s| = 1 → Disjoint ((side P ε g s ×ˢ ({0} : Set ℂ)) \
      (sideSpine P F ε g s ×ˢ ({0} : Set ℂ))) (side P ε g (-s) ×ˢ ({0} : Set ℂ)) := by
    intro s _
    rw [disjoint_left]
    rintro z ⟨⟨hz, hw⟩, hn⟩ ⟨hz', -⟩
    have h1 : rise g (-s) z.1 = -rise g s z.1 := by simp [rise]
    exact hn ⟨⟨hz, Or.inl (le_antisymm (by linarith [hz'.2]) hz.2)⟩, hw⟩
  have hcl : ∀ s, IsClosed (side P ε g s ×ˢ ({0} : Set ℂ)) := fun s =>
    ((isClosed_keptDisc P ε).inter (isClosed_le continuous_const (hrise s))).prod
      isClosed_singleton
  rw [hside, union_prod, union_prod]
  exact (squeezesOnto_side hε hg hgp hgd abs_one).union
    (squeezesOnto_side hε hg hgp hgd (by simp))
    (prod_mono (fun z hz => hz.1) subset_rfl) (prod_mono (fun z hz => hz.1) subset_rfl)
    (hcl 1) (hcl (-1)) (hdis 1 abs_one) (by simpa using hdis (-1) (by simp))

/-- The squeeze when the holes have disjoint shadows on the axis. -/
private theorem exists_isDiscSpine_shadows (hε : 0 ≤ ε) (hgs : ContDiff ℝ ∞ g)
    (hin : ∀ p ∈ P, ‖p‖ + ε < 1) (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * ε < ‖p - q‖)
    (hgp : ∀ p ∈ P, ∀ x, |x - p.re| ≤ ε → g x = p.im)
    (hgd : ∀ x, |x| ≤ 1 → x ^ 2 + g x ^ 2 ≤ 1) (hF : ∀ f ∈ F, f ∈ keptDisc P ε) :
    ∃ L, IsDiscSpine P ε F L ∧
      SqueezesOnto 𝓘(ℝ, ℂ × ℂ) (keptDisc P ε ×ˢ ({0} : Set ℂ)) (L ×ˢ ({0} : Set ℂ)) := by
  classical
  have hrise : ∀ s, Continuous (rise g s) := fun s => by
    unfold rise; exact continuous_const.mul (Complex.continuous_im.sub
      (hgs.continuous.comp Complex.continuous_re))
  have hneg : ∀ z, rise g (-1) z = -rise g 1 z := fun z => by simp [rise]
  have hs1 : |(1 : ℝ)| = 1 := abs_one
  have hs2 : |(-1 : ℝ)| = 1 := by simp
  set L := sideSpine P F ε g 1 ∪ sideSpine P F ε g (-1) with hL
  have hclosed : ∀ s, IsClosed (sideSpine P F ε g s) := fun s => by
    have : sideSpine P F ε g s = side P ε g s ∩ ({z | rise g s z = 0} ∪
        ((⋃ p ∈ P, sphere p ε) ∪ ⋃ f ∈ F, {z | z.re = f.re ∧ rise g s z ≤ rise g s f})) := by
      ext z
      simp only [sideSpine, mem_ofPred_eq, mem_inter_iff, mem_union, mem_iUnion, exists_prop]
    rw [this]
    refine ((isClosed_keptDisc P ε).inter (isClosed_le continuous_const (hrise s))).inter
      ((isClosed_eq (hrise s) continuous_const).union ((P.finite_toSet.isClosed_biUnion fun p _ =>
        isClosed_sphere).union (F.finite_toSet.isClosed_biUnion fun f _ => ?_)))
    exact (isClosed_eq Complex.continuous_re continuous_const).inter
      (isClosed_le (hrise s) continuous_const)
  have hboth : ∀ z, z ∈ keptDisc P ε → z ∈ side P ε g 1 ∨ z ∈ side P ε g (-1) := fun z hz =>
    (le_total 0 (rise g 1 z)).imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, by rw [hneg]; linarith⟩
  have hsphere : ∀ p ∈ P, sphere p ε ⊆ L := fun p hp z hz => by
    have hn : ‖z - p‖ = ε := by rwa [mem_sphere, dist_eq_norm] at hz
    have hk : z ∈ keptDisc P ε := by
      refine ⟨by linarith [norm_le_insert' z p, hin p hp], fun q hq => ?_⟩
      by_cases hqp : p = q
      · exact hqp ▸ hn.ge
      · linarith [norm_sub_le_norm_sub_add_norm_sub p z q, norm_sub_rev p z, hsep p hp q hq hqp]
    exact (hboth z hk).imp (fun h => ⟨h, Or.inr (Or.inl ⟨p, hp, hz⟩)⟩)
      fun h => ⟨h, Or.inr (Or.inl ⟨p, hp, hz⟩)⟩
  -- the arcs: pieces of the graph and vertical segments
  let holes := P.image fun p => (p.re - ε, p.re + ε)
  let hole : ℝ → ℝ := fun x => ‖fun p : ↥P => chord ε p x‖
  let sgn : Bool → ℝ := fun b => if b then 1 else -1
  have hsgn : ∀ b, |sgn b| = 1 := fun b => by cases b <;> simp [sgn]
  have hholenn : ∀ x, 0 ≤ hole x := fun x => norm_nonneg _
  have hholele : ∀ {p} (_ : p ∈ P) (x : ℝ), chord ε p x ≤ hole x := fun {p} hp x =>
    (le_abs_self _).trans (norm_le_pi_norm (fun p : ↥P => chord ε p x) ⟨p, hp⟩)
  have hhole : ∀ b z, z ∈ keptDisc P ε → 0 ≤ rise g (sgn b) z → hole z.re ≤ rise g (sgn b) z :=
    fun b z hz hr => (pi_norm_le_iff_of_nonneg hr).2 fun p => by
      rw [chord, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact chord_le_rise hε hgp (hsgn b) hz hr p.2
  let idx : Finset (ℝ × Bool) :=
    ((F ×ˢ Finset.univ).filter fun fb => 0 ≤ rise g (sgn fb.2) fb.1).image
      fun fb => (fb.1.re, fb.2)
  let top : ℝ × Bool → ℝ := fun k => (insert (hole k.1)
    ((F.filter fun f => f.re = k.1 ∧ 0 ≤ rise g (sgn k.2) f).image (rise g (sgn k.2)))).max'
      (Finset.insert_nonempty _ _)
  have htople : ∀ k, hole k.1 ≤ top k := fun k => Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have htop : ∀ k ∈ idx, ∃ f ∈ F, f.re = k.1 ∧ top k ≤ rise g (sgn k.2) f := fun k hk => by
    rcases Finset.mem_insert.1 (Finset.max'_mem _
        (Finset.insert_nonempty (hole k.1) ((F.filter fun f => f.re = k.1 ∧
          0 ≤ rise g (sgn k.2) f).image (rise g (sgn k.2))))) with he | he
    · obtain ⟨⟨f, b⟩, hfb, rfl⟩ := Finset.mem_image.1 hk
      obtain ⟨hfb', hr⟩ := Finset.mem_filter.1 hfb
      obtain ⟨hf, -⟩ := Finset.mem_product.1 hfb'
      exact ⟨f, hf, rfl, he.trans_le (hhole b f (hF f hf) hr)⟩
    · obtain ⟨f, hf, he'⟩ := Finset.mem_image.1 he
      obtain ⟨hf', hre, -⟩ := Finset.mem_filter.1 hf
      exact ⟨f, hf', hre, he'.symm.le⟩
  set G : Set ℂ := (fun x => lift g 1 x 0) '' (Icc (-1) 1 \ ⋃ u ∈ holes, Ioo u.1 u.2) with hG
  set Vt : Set ℂ := ⋃ k ∈ idx, lift g (sgn k.2) k.1 '' Icc (hole k.1) (top k) with hVt
  have hGmem : ∀ z ∈ G, z ∈ L ∧ rise g 1 z = 0 := by
    rintro _ ⟨y, hy, rfl⟩
    have hfar : ∀ p ∈ P, ε ≤ |y - p.re| := fun p hp => by
      by_contra! h
      obtain ⟨h1, h2⟩ := abs_lt.1 h
      exact hy.2 (mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ hp,
        ⟨by dsimp only; linarith, by dsimp only; linarith⟩⟩)
    have hk := lift_mem_kept hε hgp hgd hs1 (x := y) (u := 0) (u' := 0) le_rfl le_rfl
      (by simpa using hgd y (abs_le.2 hy.1)) fun p hp => (chord_of_le hε (hfar p hp)).le
    exact ⟨Or.inl ⟨⟨hk, (rise_lift hs1 y 0).ge⟩, Or.inl (rise_lift hs1 y 0)⟩, rise_lift hs1 y 0⟩
  have hVmem : ∀ z ∈ Vt, z ∈ L ∧ ∃ f ∈ F, z.re = f.re := by
    intro z hz
    obtain ⟨⟨x, b⟩, hk, u, hu, rfl⟩ := mem_iUnion₂.1 hz
    obtain ⟨f, hf, rfl, hfu⟩ := htop _ hk
    dsimp only at hu hfu ⊢
    have hu1 : u ≤ rise g (sgn b) f := hu.2.trans hfu
    have hk' := lift_mem_kept hε hgp hgd (hsgn b) ((hholenn _).trans hu.1) hu1
      (sq_lift_le_one (hsgn b) (hF f hf)) fun p hp => (hholele hp _).trans hu.1
    have hr := rise_lift (g := g) (hsgn b) f.re u
    have hmem : lift g (sgn b) f.re u ∈ sideSpine P F ε g (sgn b) :=
      ⟨⟨hk', hr.symm ▸ (hholenn _).trans hu.1⟩,
        Or.inr (Or.inr ⟨f, hf, lift_re _ _, hr.symm ▸ hu1⟩)⟩
    refine ⟨?_, f, hf, lift_re _ _⟩
    cases b
    · exact Or.inr hmem
    · exact Or.inl hmem
  have hlift0 : ∀ b x, lift g (sgn b) x 0 = lift g 1 x 0 := fun b x => by simp [lift]
  have hAU : IsArcUnion 𝓘(ℝ, ℂ) (G ∪ Vt) := by
    obtain ⟨t, htle, htsub, ht⟩ := exists_Icc_cover holes (fun u hu => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hu
      dsimp only
      linarith) (-1) 1
    have hGs : ContDiff ℝ ∞ fun x => lift g 1 x 0 :=
      Complex.ofRealCLM.contDiff.add ((Complex.ofRealCLM.contDiff.comp
        (hgs.add contDiff_const)).mul contDiff_const)
    have hGi : Injective fun x => lift g 1 x 0 := fun x y h => by
      simpa [lift] using congrArg Complex.re h
    have hGd : ∀ x, deriv (fun x => lift g 1 x 0) x ≠ 0 := fun x h0 => by
      have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
        ((hGs.differentiable (by simp)).differentiableAt.hasDerivAt (x := x))
      rw [h0, map_zero] at h
      have h' : HasDerivAt (fun y : ℝ => y) 0 x := by simpa [Function.comp_def, lift] using h
      exact one_ne_zero ((hasDerivAt_id x).unique h')
    have hV1 : ∀ (k : ℝ × Bool) (u : ℝ),
        HasDerivAt (lift g (sgn k.2) k.1) ((sgn k.2 : ℂ) * Complex.I) u := fun k u => by
      unfold lift
      simpa using ((((hasDerivAt_id u).const_mul (sgn k.2)).const_add (g k.1)).ofReal_comp
        |>.mul_const Complex.I).const_add (k.1 : ℂ)
    have hVi : ∀ k : ℝ × Bool, Injective (lift g (sgn k.2) k.1) := fun k u v h => by
      simpa [rise_lift (hsgn k.2)] using congrArg (rise g (sgn k.2)) h
    refine IsArcUnion.union ?_ (IsArcUnion.biUnion idx (fun k _ => isArcUnion_image_Icc (htople k)
      (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add
        (contDiff_const.mul contDiff_id))).mul contDiff_const)) (hVi k).injOn
      fun u _ => by
        rw [(hV1 k u).deriv]
        refine mul_ne_zero (Complex.ofReal_ne_zero.2 fun h => ?_) Complex.I_ne_zero
        simpa [h] using hsgn k.2) fun k _ k' _ hne => ?_) ?_
    · rw [hG, ht, image_iUnion₂]
      exact IsArcUnion.biUnion t (fun i hi => isArcUnion_image_Icc (htle i hi) hGs hGi.injOn
        fun x _ => hGd x) fun i hi j hj hij => by
          rw [← image_inter hGi]
          exact ((htsub i hi j hj hij).image _).finite
    · refine (finite_singleton (lift g 1 k.1 0)).subset ?_
      rintro _ ⟨⟨u, hu, rfl⟩, u', hu', he⟩
      have hre : k'.1 = k.1 := by simpa [lift] using congrArg Complex.re he
      have hb : k'.2 ≠ k.2 := fun h => hne (Prod.ext hre.symm h.symm)
      have hu0 : u = 0 := by
        have := congrArg (rise g (sgn k.2)) he
        rw [rise_lift (hsgn k.2)] at this
        have hneg' : rise g (sgn k.2) (lift g (sgn k'.2) k'.1 u') = -u' := by
          revert hb
          cases k.2 <;> cases k'.2 <;> simp [sgn, rise, lift]
        rw [hneg'] at this
        linarith [(hholenn _).trans hu.1, (hholenn _).trans hu'.1]
      simp [hu0, hlift0]
    · refine (F.finite_toSet.image fun f => lift g 1 f.re 0).subset ?_
      rintro z ⟨hzG, hzV⟩
      obtain ⟨f, hf, hre⟩ := (hVmem z hzV).2
      refine ⟨f, hf, ?_⟩
      dsimp only
      rw [← hre, ← (hGmem z hzG).2, lift_rise hs1]
  have hcover : ∀ b, sideSpine P F ε g (sgn b) ⊆ (⋃ p ∈ P, sphere p ε) ∪ (G ∪ Vt) := by
    rintro b z ⟨⟨hk, hr⟩, h | ⟨p, hp, hz⟩ | ⟨f, hf, hre, hle⟩⟩
    · have hz1 : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hk.1
      have hfar : z.re ∉ ⋃ u ∈ holes, Ioo u.1 u.2 := by
        intro hm
        obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.1 hm
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
        obtain ⟨h1, h2⟩ := hzu
        dsimp only at h1 h2
        have := chord_le_rise hε hgp (hsgn b) hk hr hp
        rw [h, chord, Real.sqrt_le_left le_rfl] at this
        nlinarith
      refine Or.inr (Or.inl ⟨z.re, ⟨abs_le.1 hz1, hfar⟩, ?_⟩)
      dsimp only
      rw [← hlift0 b, ← h, lift_rise (hsgn b)]
    · exact Or.inl (mem_iUnion₂.2 ⟨p, hp, hz⟩)
    · refine Or.inr (Or.inr (mem_iUnion₂.2 ⟨(f.re, b), Finset.mem_image.2 ⟨(f, b),
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hf, Finset.mem_univ _⟩, hr.trans hle⟩, rfl⟩,
        rise g (sgn b) z, ⟨hre ▸ hhole b z hk hr, hle.trans (Finset.le_max' _ _
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_filter.2 ⟨hf, rfl, hr.trans hle⟩))))⟩, ?_⟩))
      dsimp only
      rw [← hre, lift_rise (hsgn b)]
  have hsubL : L ⊆ keptDisc P ε := by rintro z (hz | hz) <;> exact hz.1.1
  refine ⟨L, ⟨(hclosed 1).union (hclosed (-1)), hsubL, hsphere, fun f hf _ => ?_,
    G ∪ Vt, hAU, ?_, fun p hp => ?_⟩, ?_⟩
  · exact (hboth f (hF f hf)).imp (fun h => ⟨h, Or.inr (Or.inr ⟨f, hf, rfl, le_rfl⟩)⟩)
      fun h => ⟨h, Or.inr (Or.inr ⟨f, hf, rfl, le_rfl⟩)⟩
  · refine subset_antisymm (union_subset (by simpa [sgn] using hcover true)
      (by simpa [sgn] using hcover false)) (union_subset (iUnion₂_subset hsphere)
        (union_subset (fun z hz => (hGmem z hz).1) fun z hz => (hVmem z hz).1))
  · refine Finite.subset (((finite_singleton (p + ε)).union (finite_singleton (p - ε))).union
      (F.finite_toSet.biUnion fun f _ =>
        (finite_singleton ((f.re : ℂ) + (p.im + chord ε p f.re : ℝ) * Complex.I)).union
          (finite_singleton ((f.re : ℂ) + (p.im - chord ε p f.re : ℝ) * Complex.I)))) ?_
    rintro z ⟨hz, hzc⟩
    have hd : (z.re - p.re) ^ 2 + (z.im - p.im) ^ 2 = ε ^ 2 := by
      rw [mem_sphere, dist_eq_norm] at hz
      rw [← hz, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]
      ring
    rcases hzc with hzG | hzV
    · refine Or.inl ?_
      have h := (hGmem z hzG).2
      have him : z.im = p.im := by
        rw [rise, one_mul, sub_eq_zero] at h
        rw [h, hgp p hp]
        rw [← sq_le_sq₀ (abs_nonneg _) hε, sq_abs]
        nlinarith
      rw [him, sub_self, zero_pow two_ne_zero, add_zero, sq_eq_sq_iff_eq_or_eq_neg] at hd
      rcases hd with hd | hd
      · exact Or.inl (Complex.ext (by simp; linarith) (by simp [him]))
      · exact Or.inr (Complex.ext (by simp; linarith) (by simp [him]))
    · obtain ⟨f, hf, hre⟩ := (hVmem z hzV).2
      refine Or.inr (mem_iUnion₂.2 ⟨f, hf, ?_⟩)
      have hch : chord ε p f.re = |z.im - p.im| := by
        rw [chord, ← Real.sqrt_sq_eq_abs, ← hre]
        congr 1
        linarith
      rcases abs_cases (z.im - p.im) with ⟨ha, -⟩ | ⟨ha, -⟩
      · exact Or.inl (Complex.ext (by simp [hre]) (by simp [hch, ha]))
      · exact Or.inr (Complex.ext (by simp [hre]) (by simp [hch, ha]))
  · rw [hL]
    exact squeezesOnto_sides hε hgs.continuous hgp hgd

/-- **The disc squeezes onto given real intervals** and an arc union through given points of its
circle. The arcs lie on the real diameter and on vertical segments over the points. -/
theorem exists_squeezesOnto_intervals {μ : Type*} [Finite μ] (a b : μ → ℝ)
    (hab : ∀ c, -1 ≤ a c ∧ b c ≤ 1) (hF : ∀ f ∈ F, ‖f‖ = 1) :
    ∃ A : Set ℂ, IsArcUnion 𝓘(ℝ, ℂ) A ∧ A ⊆ closedBall 0 1 ∧ (F : Set ℂ) ⊆ A ∧
      (∀ c, (A ∩ Complex.ofReal '' Icc (a c) (b c)).Finite) ∧
      Complex.ofReal '' Icc (-1) 1 ⊆ (⋃ c, Complex.ofReal '' Icc (a c) (b c)) ∪ A ∧
      SqueezesOnto 𝓘(ℝ, ℂ × ℂ) (closedBall 0 1 ×ˢ ({0} : Set ℂ))
        (((⋃ c, Complex.ofReal '' Icc (a c) (b c)) ∪ A) ×ˢ ({0} : Set ℂ)) := by
  classical
  have := Fintype.ofFinite μ
  set gaps : Finset (ℝ × ℝ) := Finset.univ.image fun c => (a c, max (a c) (b c))
  set R : Set ℂ := Complex.ofReal '' (Icc (-1) 1 \ ⋃ u ∈ gaps, Ioo u.1 u.2)
  set V : Set ℂ := ⋃ f ∈ F, segment ℝ (f.re : ℂ) f
  have hseg : ∀ {f z : ℂ}, z ∈ segment ℝ (f.re : ℂ) f →
      z.re = f.re ∧ ∃ θ ∈ Icc (0 : ℝ) 1, z.im = θ * f.im := by
    intro f z hz
    rw [segment_eq_image'] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    exact ⟨by simp, θ, hθ, by simp⟩
  have hax : ∀ {x : ℝ}, x ∈ Icc (-1 : ℝ) 1 → (x : ℂ) ∈ closedBall (0 : ℂ) 1 := fun h => by
    simpa [abs_le] using h
  have hVb : V ⊆ closedBall 0 1 := iUnion₂_subset fun f hf => by
    refine (convex_closedBall (0 : ℂ) 1).segment_subset (hax (abs_le.1 ?_)) ?_
    · exact (Complex.abs_re_le_norm f).trans (hF f hf).le
    · simp [hF f hf]
  have hRb : R ⊆ closedBall 0 1 := by rintro _ ⟨x, hx, rfl⟩; exact hax hx.1
  have hVax : ∀ {z}, z ∈ V → z.im = 0 → z ∈ (fun f : ℂ => (f.re : ℂ)) '' (F : Set ℂ) :=
    fun {z} hz him => by
      obtain ⟨f, hf, hzf⟩ := mem_iUnion₂.1 hz
      exact ⟨f, hf, Complex.ext (by simp [(hseg hzf).1]) (by simp [him])⟩
  have hinj : Injective Complex.ofReal := Complex.ofReal_injective
  have hRarc : IsArcUnion 𝓘(ℝ, ℂ) R := by
    obtain ⟨t, htle, htsub, ht⟩ := exists_Icc_cover gaps (fun u hu => by
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hu
      exact le_max_left _ _) (-1) 1
    simp only [R, ht, image_iUnion₂]
    refine IsArcUnion.biUnion t (fun i hi => isArcUnion_image_Icc (htle i hi)
      Complex.ofRealCLM.contDiff hinj.injOn fun x _ => ?_) fun i hi j hj hij => ?_
    · rw [show deriv Complex.ofReal x = 1 by simpa using (hasDerivAt_id x).ofReal_comp.deriv]
      simp
    · rw [← image_inter hinj]
      exact ((htsub i hi j hj hij).image _).finite
  have hVarc : IsArcUnion 𝓘(ℝ, ℂ) V := by
    refine IsArcUnion.biUnion F (fun f _ => isArcUnion_segment _ _) fun f hf f' hf' hne =>
      (finite_singleton (f.re : ℂ)).subset ?_
    rintro z ⟨hz, hz'⟩
    obtain ⟨hre, θ, hθ, him⟩ := hseg hz
    obtain ⟨hre', θ', hθ', him'⟩ := hseg hz'
    refine Complex.ext (by simpa using hre) ?_
    have h1 : ‖f‖ ^ 2 = ‖f'‖ ^ 2 := by rw [hF f hf, hF f' hf']
    simp only [Complex.sq_norm, Complex.normSq_apply, ← hre.symm.trans hre', add_right_inj] at h1
    have hneim : f'.im = -f.im := (mul_self_eq_mul_self_iff.1 h1.symm).resolve_left fun h =>
      hne (Complex.ext (hre.symm.trans hre') h.symm)
    rw [hneim, him] at him'
    rcases eq_or_ne f.im 0 with h0 | h0
    · simp [him, h0]
    · have : θ = -θ' := mul_right_cancel₀ h0 (by linarith)
      simp [him, show θ = 0 by linarith [hθ.1, hθ'.1]]
  have hon : ∀ x ∈ Icc (-1 : ℝ) 1,
      (x : ℂ) ∈ (⋃ c, Complex.ofReal '' Icc (a c) (b c)) ∪ (R ∪ V) := fun x hx => by
    by_cases hg : x ∈ ⋃ u ∈ gaps, Ioo u.1 u.2
    · obtain ⟨u, hu, h1, h2⟩ := mem_iUnion₂.1 hg
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hu
      exact Or.inl (mem_iUnion.2 ⟨c, x, ⟨h1.le,
        ((lt_max_iff.1 h2).resolve_left h1.not_gt).le⟩, rfl⟩)
    · exact Or.inr (Or.inl ⟨x, ⟨hx, hg⟩, rfl⟩)
  refine ⟨R ∪ V, hRarc.union hVarc
      ((F.finite_toSet.image fun f : ℂ => (f.re : ℂ)).subset ?_), union_subset hRb hVb,
    fun f hf => Or.inr (mem_iUnion₂.2 ⟨f, hf, right_mem_segment ℝ _ _⟩), fun c => ?_, ?_, ?_⟩
  · rintro z ⟨⟨x, -, rfl⟩, hz⟩
    exact hVax hz (Complex.ofReal_im x)
  · refine ((Finite.image Complex.ofReal (toFinite {a c, b c})).union
      (F.finite_toSet.image fun f : ℂ => (f.re : ℂ))).subset ?_
    rintro _ ⟨hz | hz, x, hx, rfl⟩
    · obtain ⟨y, hy, he⟩ := hz
      obtain rfl : y = x := hinj he
      refine Or.inl (mem_image_of_mem _ (by_contra fun h => hy.2 (mem_iUnion₂.2
        ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c), ?_⟩)))
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
      exact ⟨lt_of_le_of_ne hx.1 (Ne.symm h.1), (lt_of_le_of_ne hx.2 h.2).trans_le (le_max_right _ _)⟩
    · exact Or.inr (hVax hz (Complex.ofReal_im x))
  · rintro _ ⟨x, hx, rfl⟩
    exact hon x hx
  · have hset : sideSpine ∅ F 0 (fun _ => 0) 1 ∪ sideSpine ∅ F 0 (fun _ => 0) (-1)
        = (⋃ c, Complex.ofReal '' Icc (a c) (b c)) ∪ (R ∪ V) := by
      have hmem : ∀ s : ℝ, ∀ z, z ∈ sideSpine ∅ F 0 (fun _ => 0) s ↔
          ‖z‖ ≤ 1 ∧ 0 ≤ s * z.im ∧
            (s * z.im = 0 ∨ ∃ f ∈ F, z.re = f.re ∧ s * z.im ≤ s * f.im) := fun s z => by
        simp [sideSpine, side, rise, keptDisc, and_assoc]
      ext z
      constructor
      · have key : ∀ s : ℝ, s ≠ 0 → z ∈ sideSpine ∅ F 0 (fun _ => 0) s →
            z ∈ (⋃ c, Complex.ofReal '' Icc (a c) (b c)) ∪ (R ∪ V) := fun s hs hz => by
          obtain ⟨hn, h0, h⟩ := (hmem s z).1 hz
          by_cases him : z.im = 0
          · rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [him])]
            exact hon _ (abs_le.1 ((Complex.abs_re_le_norm z).trans hn))
          · obtain ⟨f, hf, hre, hle⟩ := h.resolve_left (mul_ne_zero hs him)
            have hpos : 0 < s * z.im := h0.lt_of_ne' (mul_ne_zero hs him)
            have hfne : f.im ≠ 0 := fun h' => by rw [h', mul_zero] at hle; linarith
            refine Or.inr (Or.inr (mem_iUnion₂.2 ⟨f, hf, ?_⟩))
            rw [segment_eq_image']
            refine ⟨z.im / f.im, ?_, Complex.ext (by simp [hre]) (by simp [hfne])⟩
            rw [← mul_div_mul_left z.im f.im hs]
            exact ⟨div_nonneg h0 (h0.trans hle), (div_le_one (hpos.trans_le hle)).2 hle⟩
        rintro (h | h)
        exacts [key 1 one_ne_zero h, key (-1) (by norm_num) h]
      · have haxis : ∀ x ∈ Icc (-1 : ℝ) 1,
            (x : ℂ) ∈ sideSpine ∅ F 0 (fun _ => 0) 1 := fun x hx =>
          (hmem 1 _).2 ⟨mem_closedBall_zero_iff.1 (hax hx), by simp, Or.inl (by simp)⟩
        rintro (hz | ⟨x, hx, rfl⟩ | hz)
        · obtain ⟨c, x, hx, rfl⟩ := mem_iUnion.1 hz
          exact Or.inl (haxis x ⟨(hab c).1.trans hx.1, hx.2.trans (hab c).2⟩)
        · exact Or.inl (haxis x hx.1)
        · obtain ⟨f, hf, hzf⟩ := mem_iUnion₂.1 hz
          obtain ⟨hre, θ, hθ, him⟩ := hseg hzf
          have hn := mem_closedBall_zero_iff.1 (hVb hz)
          rcases le_total 0 f.im with h | h
          · exact Or.inl ((hmem 1 z).2 ⟨hn, by rw [him]; nlinarith [hθ.1],
              Or.inr ⟨f, hf, hre, by rw [him]; nlinarith [hθ.2]⟩⟩)
          · exact Or.inr ((hmem (-1) z).2 ⟨hn, by rw [him]; nlinarith [hθ.1],
              Or.inr ⟨f, hf, hre, by rw [him]; nlinarith [hθ.2]⟩⟩)
    have hk : keptDisc ∅ 0 = closedBall (0 : ℂ) 1 := by ext x; simp [keptDisc]
    rw [← hset, ← hk]
    exact squeezesOnto_sides le_rfl continuous_const (by simp) fun x hx => by
      simpa [abs_le] using hx

end Shadows

/-- A unit number turns finitely many distinct points to distinct real parts. -/
private theorem exists_turn (P : Finset ℂ) :
    ∃ τ : ℂ, ‖τ‖ = 1 ∧ ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (τ * p).re ≠ (τ * q).re := by
  classical
  obtain ⟨t, ht⟩ := ((P ×ˢ P).image fun pq => (pq.1 - pq.2).re / (pq.1 - pq.2).im).exists_notMem
  set w : ℂ := 1 + t * Complex.I
  have hw : w ≠ 0 := fun h => by simpa [w] using congrArg Complex.re h
  refine ⟨(‖w‖⁻¹ : ℝ) * w, by simp [hw], fun p hp q hq hpq he => ?_⟩
  have h0 : (w * (p - q)).re = 0 := by
    simp only [mul_assoc, Complex.re_ofReal_mul] at he
    rw [mul_sub, Complex.sub_re, sub_eq_zero]
    exact mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.2 hw)) he
  simp only [w, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, sub_zero, zero_add, add_zero, one_mul] at h0
  refine ht (Finset.mem_image.2 ⟨(p, q), Finset.mk_mem_product hp hq, ?_⟩)
  have him : (p - q).im ≠ 0 := fun h => hpq (sub_eq_zero.1 (Complex.ext (by
    rw [h] at h0; simpa using h0) h))
  rw [div_eq_iff him]
  linarith

/-- The graph function through the centres of holes with disjoint shadows. -/
private theorem exists_graph (hε : 0 ≤ ε) (hin : ∀ p ∈ P, ‖p‖ + ε < 1)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * ε < |p.re - q.re|) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ p ∈ P, ∀ x, |x - p.re| ≤ ε → g x = p.im) ∧
      ∀ x, |x| ≤ 1 → x ^ 2 + g x ^ 2 ≤ 1 := by
  classical
  have hev : ∀ᶠ σ in 𝓝 (0 : ℝ), (∀ p ∈ P, (|p.re| + ε + σ) ^ 2 + p.im ^ 2 < 1) ∧
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * ε + 2 * σ < |p.re - q.re| := by
    refine ((Finset.eventually_all P).2 fun p hp => ?_).and ((Finset.eventually_all P).2
      fun p hp => (Finset.eventually_all P).2 fun q hq => ?_)
    · have h1 : (|p.re| + ε) ^ 2 + p.im ^ 2 < 1 := by
        have h2 : |p.re| ≤ ‖p‖ := Complex.abs_re_le_norm p
        have h3 : p.re ^ 2 + p.im ^ 2 = ‖p‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        nlinarith [hin p hp, sq_abs p.re, abs_nonneg p.re, norm_nonneg p]
      exact (((continuous_const.add continuous_id).pow 2).add continuous_const).tendsto' 0 _
        (by simp) |>.eventually (gt_mem_nhds h1)
    · by_cases hpq : p = q
      · exact Eventually.of_forall fun _ h => absurd hpq h
      · filter_upwards [((continuous_const.add (continuous_const.mul continuous_id)).tendsto'
          (0 : ℝ) (2 * ε) (by simp) : Tendsto (fun σ : ℝ => 2 * ε + 2 * σ) _ _).eventually
          (gt_mem_nhds (hsep p hp q hq hpq))] with σ hσ _ using hσ
  obtain ⟨σ, ⟨hσin, hσsep⟩, hσ⟩ :=
    (hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) |>.exists
  replace hσ : 0 < σ := hσ
  let bump : ℂ → ℝ → ℝ := fun p =>
    (⟨ε + σ / 2, ε + σ, by linarith, by linarith⟩ : ContDiffBump p.re)
  have hzero : ∀ (p : ℂ) (x : ℝ), ε + σ ≤ |x - p.re| → bump p x = 0 := fun p x h =>
    ContDiffBump.zero_of_le_dist _ (by rwa [Real.dist_eq])
  have hone : ∀ x, ∀ p ∈ P, |x - p.re| < ε + σ → ∑ q ∈ P, q.im * bump q x = p.im * bump p x :=
    fun x p hp hx => Finset.sum_eq_single_of_mem p hp fun q hq hqp => by
      have hq' : ε + σ ≤ |x - q.re| := by
        linarith [hσsep p hp q hq hqp.symm, abs_sub_le p.re x q.re, abs_sub_comm p.re x]
      rw [hzero q x hq', mul_zero]
  refine ⟨fun x => ∑ p ∈ P, p.im * bump p x,
    ContDiff.sum fun p _ => contDiff_const.mul (ContDiffBump.contDiff _), fun p hp x hx => ?_,
    fun x hx => ?_⟩
  · dsimp only
    rw [hone x p hp (by linarith), show bump p x = 1 from ContDiffBump.one_of_mem_closedBall _ (by
      rw [mem_closedBall, Real.dist_eq]; linarith), mul_one]
  · dsimp only
    by_cases h : ∃ p ∈ P, |x - p.re| < ε + σ
    · obtain ⟨p, hp, hxp⟩ := h
      rw [hone x p hp hxp]
      have hb : 0 ≤ bump p x ∧ bump p x ≤ 1 :=
        ⟨ContDiffBump.nonneg _, ContDiffBump.le_one _⟩
      have habs : |x| ≤ |p.re| + ε + σ := by
        linarith [abs_sub_abs_le_abs_sub x p.re]
      have h1 : x ^ 2 ≤ (|p.re| + ε + σ) ^ 2 :=
        sq_le_sq.2 (habs.trans (le_abs_self _))
      have h2 : (p.im * bump p x) ^ 2 ≤ p.im ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hb.1 hb.2)
      linarith [hσin p hp]
    · push Not at h
      rw [Finset.sum_eq_zero fun p hp => by rw [hzero p x (h p hp), mul_zero]]
      simpa [sq] using abs_le_one_iff_mul_self_le_one.1 hx

/-- **A disc with round holes squeezes onto a graph** through any finite set. -/
theorem exists_isDiscSpine (F : Finset ℂ) (hε : 0 ≤ ε) (hin : ∀ p ∈ P, ‖p‖ + ε < 1)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * ε < ‖p - q‖) :
    ∃ L, IsDiscSpine P ε F L ∧
      SqueezesOnto 𝓘(ℝ, ℂ × ℂ) (keptDisc P ε ×ˢ ({0} : Set ℂ)) (L ×ˢ ({0} : Set ℂ)) := by
  classical
  obtain ⟨τ, hτ, hτP⟩ := exists_turn P
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  -- smaller holes with disjoint shadows after the turn
  obtain ⟨φ, ψ, ε', hφ, hψ, hψφ, hφψ, hε', hε'le, hshadow, hkept, hsph⟩ :
      ∃ (φ ψ : ℂ → ℂ) (ε' : ℝ), ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧ (∀ x, ψ (φ x) = x) ∧
        (∀ x, φ (ψ x) = x) ∧ 0 ≤ ε' ∧ ε' ≤ ε ∧
        (∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * ε' < |(τ * p).re - (τ * q).re|) ∧
        (∀ x, φ x ∈ keptDisc P ε' ↔ x ∈ keptDisc P ε) ∧
        ∀ p ∈ P, ∀ x, φ x ∈ sphere p ε' ↔ x ∈ sphere p ε := by
    rcases hε.eq_or_lt with rfl | hpos
    · exact ⟨id, id, 0, contDiff_id, contDiff_id, fun _ => rfl, fun _ => rfl, le_rfl, le_rfl,
        fun p hp q hq h => by simpa using sub_ne_zero.2 (hτP p hp q hq h), fun _ => Iff.rfl,
        fun _ _ _ => Iff.rfl⟩
    have hev : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
        2 * (c * ε) < |(τ * p).re - (τ * q).re| := by
      refine (Finset.eventually_all P).2 fun p hp => (Finset.eventually_all P).2 fun q hq => ?_
      by_cases hpq : p = q
      · exact Eventually.of_forall fun _ h => absurd hpq h
      · filter_upwards [((continuous_const.mul (continuous_id.mul continuous_const)).tendsto'
          (0 : ℝ) 0 (by simp) : Tendsto (fun c : ℝ => 2 * (c * ε)) _ _).eventually
          (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 (hτP p hp q hq hpq))))] with c hc _ using hc
    obtain ⟨c, hcP, hc0, hc1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
    obtain ⟨φ, ψ, h1, h2, h3, h4, h5, h6⟩ := exists_shrink hpos hin hsep hc0 hc1
    exact ⟨φ, ψ, c * ε, h1, h2, h3, h4, by positivity, mul_le_of_le_one_left hε hc1, hcP, h5, h6⟩
  set Φ : ℂ → ℂ := fun x => τ * φ x with hΦ
  set Ψ : ℂ → ℂ := fun x => ψ (τ⁻¹ * x) with hΨ
  have hΨΦ : ∀ x, Ψ (Φ x) = x := fun x => by simp [hΦ, hΨ, hτ0, hψφ]
  have hΦΨ : ∀ x, Φ (Ψ x) = x := fun x => by simp [hΦ, hΨ, hτ0, hφψ]
  have hnorm : ∀ a b : ℂ, ‖τ * a - τ * b‖ = ‖a - b‖ := fun a b => by
    rw [← mul_sub, norm_mul, hτ, one_mul]
  set P' := P.image (fun p => τ * p) with hP'
  have hk : ∀ x, Φ x ∈ keptDisc P' ε' ↔ x ∈ keptDisc P ε := fun x => by
    rw [← hkept x]
    simp [keptDisc, hΦ, hP', hτ, hnorm]
  have hs : ∀ p ∈ P, ∀ x, Φ x ∈ sphere (τ * p) ε' ↔ x ∈ sphere p ε := fun p hp x => by
    rw [← hsph p hp x]
    simp only [hΦ, mem_sphere, dist_eq_norm, hnorm]
  have hin' : ∀ p ∈ P', ‖p‖ + ε' < 1 := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    rw [norm_mul, hτ, one_mul]
    linarith [hin q hq]
  have hshadow' : ∀ p ∈ P', ∀ q ∈ P', p ≠ q → 2 * ε' < |p.re - q.re| := fun p hp q hq h => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hq
    exact hshadow a ha b hb fun e => h (e ▸ rfl)
  obtain ⟨g, hg, hgp, hgd⟩ := exists_graph hε' hin' hshadow'
  obtain ⟨L', ⟨hLc, hLk, hLs, hLF, A, hA, hLeq, hfin⟩, hsq⟩ :=
    exists_isDiscSpine_shadows (F := {x ∈ F.image Φ | x ∈ keptDisc P' ε'}) hε' hg hin'
      (fun p hp q hq h => (hshadow' p hp q hq h).trans_le
        (by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _)) hgp hgd
      fun f hf => (Finset.mem_filter.1 hf).2
  have hΦs : ContDiff ℝ ∞ Φ := contDiff_const.mul hφ
  have hΨs : ContDiff ℝ ∞ Ψ := hψ.comp (contDiff_const.mul contDiff_id)
  let e : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    { toFun := Ψ, invFun := Φ, left_inv := hΦΨ, right_inv := hΨΦ
      contMDiff_toFun := hΨs.contMDiff, contMDiff_invFun := hΦs.contMDiff }
  have himg : Ψ '' A = Φ ⁻¹' A :=
    image_eq_preimage_of_inverse hΦΨ hΨΦ ▸ rfl
  have hA' : IsArcUnion 𝓘(ℝ, ℂ) (Φ ⁻¹' A) := himg ▸ hA.image
    (fun x _ => hΨs.contMDiff x)
    (fun x _ => (e.mfderivToContinuousLinearEquiv (by simp) x).injective)
    (finite_empty.subset fun x hx => by
      obtain ⟨-, y, -, hne, he⟩ := hx
      exact (hne (LeftInverse.injective hΦΨ he)).elim)
  have hbU : Φ ⁻¹' (⋃ p ∈ P', sphere p ε') = ⋃ p ∈ P, sphere p ε := by
    ext x
    simp only [hP', Finset.mem_image, mem_preimage, mem_iUnion, exists_prop]
    exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, hx⟩ => ⟨p, hp, (hs p hp x).1 hx⟩,
      fun ⟨p, hp, hx⟩ => ⟨_, ⟨p, hp, rfl⟩, (hs p hp x).2 hx⟩⟩
  refine ⟨Φ ⁻¹' L', ⟨hLc.preimage hΦs.continuous, fun x hx => (hk x).1 (hLk hx),
    fun p hp x hx => hLs _ (Finset.mem_image_of_mem _ hp) ((hs p hp x).2 hx),
    fun f hf hfk => hLF _ (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hf, (hk f).2 hfk⟩)
      ((hk f).2 hfk), Φ ⁻¹' A, hA', ?_, fun p hp => ?_⟩, ?_⟩
  · rw [← hbU, hLeq, preimage_union]
  · have : sphere p ε ∩ Φ ⁻¹' A = Φ ⁻¹' (sphere (τ * p) ε' ∩ A) := by
      rw [preimage_inter]
      congr 1
      ext x
      exact (hs p hp x).symm
    rw [this]
    exact (hfin _ (Finset.mem_image_of_mem _ hp)).preimage (LeftInverse.injective hΨΦ).injOn
  · have hq : ∀ z : ℂ × ℂ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
        (fun z : ℂ × ℂ => (Ψ z.1, z.2)) z :=
      Diffeomorph.isLocalDiffeomorph (M := ℂ × ℂ) (N := ℂ × ℂ)
        { toFun := fun z => (Ψ z.1, z.2), invFun := fun z => (Φ z.1, z.2)
          left_inv := fun z => by simp [hΦΨ], right_inv := fun z => by simp [hΨΦ]
          contMDiff_toFun := ((hΨs.comp contDiff_fst).prodMk contDiff_snd).contMDiff
          contMDiff_invFun := ((hΦs.comp contDiff_fst).prodMk contDiff_snd).contMDiff }
    have hpre : ∀ A : Set ℂ,
        (fun z : ℂ × ℂ => (Ψ z.1, z.2)) '' (A ×ˢ ({0} : Set ℂ)) = (Φ ⁻¹' A) ×ˢ ({0} : Set ℂ) := by
      intro A
      ext ⟨a, b⟩
      constructor
      · rintro ⟨z, ⟨hz, hz0⟩, he⟩
        cases he
        exact ⟨by rw [mem_preimage, hΦΨ]; exact hz, hz0⟩
      · rintro ⟨ha, hb⟩
        exact ⟨(Φ a, b), ⟨ha, hb⟩, by simp [hΨΦ]⟩
    have := hsq.image_of_injOn ((isCompact_keptDisc P' ε').prod isCompact_singleton)
      (fun a _ b _ he => by
        simp only [Prod.mk.injEq] at he
        exact Prod.ext (LeftInverse.injective hΦΨ he.1) he.2)
      isOpen_univ (subset_univ _) (fun z _ => hq z) (prod_mono hLk subset_rfl)
    rw [hpre, hpre] at this
    convert this using 3
    ext x
    exact (hk x).symm

end DiscEmbedding
