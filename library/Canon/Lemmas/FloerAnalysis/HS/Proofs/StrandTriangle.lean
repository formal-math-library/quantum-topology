/-
A triangle in a band between the core and two graphs, which a strand of the core may cross.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandRegion

/-!
# Triangles between the core and two graphs

In a positive band let the graph of `g` rise from the core at `L` and meet the graph of `h` at
`R`, and let the graph of `h` pass from below the core to above it at an angle `m` between.  The
region below `g`, above the core up to `m` and above `h` from there on is a triangular region whose
short side is the piece of the core over `[L, m]`.  The graph of `h` may return below the core
before `R`; then a strand of the core crosses the region, apart from the short side.

## Main results

* `FloerAnalysis.Isotopy.strandRegion`: the region.
* `FloerAnalysis.Isotopy.IsBand.exists_strandTriangle`: it is a triangular region.
* `FloerAnalysis.Isotopy.IsBand.isClosed_strand`: the other strand is closed.
-/

open Set Filter Topology Metric Function HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Isotopy

variable {S : Type} [TopologicalSpace S] {G : ℝ × ℝ → S} {L m R : ℝ} {g h : ℝ → ℝ}

/-- The lower boundary: the core up to `m`, then the graph of `h`. -/
def strandFloor (m : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ m then 0 else h t

/-- The region over `[L, R]` below `g`, above the core up to `m` and above `h` from there on. -/
def strandRegion (G : ℝ × ℝ → S) (L m R : ℝ) (g h : ℝ → ℝ) : Set S :=
  G '' betweenGraphs L R (strandFloor m h) g

/-- The short side of the region, on the core. -/
def strandSide (G : ℝ × ℝ → S) (L m : ℝ) : Set S :=
  (fun t => G (t, 0)) '' Icc L m

/-- The two graphs and the core meet as the sides of the region. -/
structure IsStrand (L m R : ℝ) (g h : ℝ → ℝ) : Prop where
  lt_left : L < m
  lt_right : m < R
  turn : R - L < 2 * π
  continuous_upper : ContinuousOn g (Icc L R)
  continuous_lower : ContinuousOn h (Icc L R)
  small : ∀ t ∈ Icc L R, |g t| < 1 ∧ |h t| < 1
  zero_left : g L = 0
  zero_middle : h m = 0
  meet_right : g R = h R
  pos : ∀ t ∈ Ioc L m, 0 < g t
  lt : ∀ t ∈ Ico m R, h t < g t
  neg : ∀ t ∈ Ico L m, h t < 0

namespace IsStrand

variable (hs : IsStrand L m R g h)
include hs

/-- The lower boundary is continuous. -/
theorem continuousOn_strandFloor : ContinuousOn (strandFloor m h) (Icc L R) := by
  rw [← Icc_union_Icc_eq_Icc hs.lt_left.le hs.lt_right.le]
  refine ((continuousOn_const (c := (0 : ℝ))).congr fun t ht => if_pos ht.2).union_of_isClosed
    ((hs.continuous_lower.mono (Icc_subset_Icc_left hs.lt_left.le)).congr fun t ht => ?_)
    isClosed_Icc isClosed_Icc
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · simp [hs.zero_middle]
  · exact if_neg hlt.not_ge

/-- The lower boundary is below `g` between the ends. -/
theorem strandFloor_lt {t : ℝ} (ht : t ∈ Ioo L R) : strandFloor m h t < g t := by
  unfold strandFloor
  split_ifs with htm
  exacts [hs.pos t ⟨ht.1, htm⟩, hs.lt t ⟨(not_le.1 htm).le, ht.2⟩]

/-- The lower boundary meets `g` at the ends. -/
theorem strandFloor_ends : strandFloor m h L = g L ∧ strandFloor m h R = g R := by
  rw [strandFloor, if_pos hs.lt_left.le, strandFloor, if_neg hs.lt_right.not_ge]
  exact ⟨hs.zero_left.symm, hs.meet_right.symm⟩

/-- The two boundaries stay in the strip. -/
theorem abs_lt_one {t : ℝ} (ht : t ∈ Icc L R) : |strandFloor m h t| < 1 ∧ |g t| < 1 := by
  refine ⟨?_, (hs.small t ht).1⟩
  unfold strandFloor
  split_ifs
  exacts [by simp, (hs.small t ht).2]

/-- The region lies in the strip. -/
theorem mem_strip {p : ℝ × ℝ} (hp : p ∈ betweenGraphs L R (strandFloor m h) g) : |p.2| < 1 := by
  obtain ⟨ht, h1, h2⟩ := hp
  obtain ⟨a, b⟩ := hs.abs_lt_one ht
  rw [abs_lt] at a b ⊢
  constructor <;> linarith

end IsStrand

variable [ChartedSpace ℂ S] [RiemannSurface S]

namespace IsBand

variable (hG : IsBand G) (hs : IsStrand L m R g h)
include hG hs

omit [RiemannSurface S] in
/-- Two points over the interval with one image are equal. -/
theorem eq_of_strandRegion {p q : ℝ × ℝ} (hp : p.1 ∈ Icc L R) (hq : q.1 ∈ Icc L R) (hp' : |p.2| < 1)
    (hq' : |q.2| < 1) (he : G p = G q) : p = q :=
  hG.eq_of_abs_lt hp' hq' he
    (lt_of_le_of_lt (abs_le.2 ⟨by linarith [hp.1, hq.2], by linarith [hp.2, hq.1]⟩) hs.turn)

/-- **The strand.**  A closed set that meets the band over the interval only on the core meets
the region, outside the short side, in a closed set, when `h` is positive just after `m`. -/
theorem isClosed_strand {A : Set S} (hA : IsClosed A)
    (hAG : ∀ p : ℝ × ℝ, p.1 ∈ Icc L R → |p.2| < 1 → G p ∈ A → p.2 = 0)
    (hev : ∀ᶠ t in 𝓝[>] m, 0 < h t) :
    IsClosed ((A ∩ strandRegion G L m R g h) \ strandSide G L m) := by
  obtain ⟨m', hm', hpos⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 hev
  set K : Set ℝ := {t | t ∈ Icc m R ∧ m' ≤ t ∧ h t ≤ 0 ∧ 0 ≤ g t} with hK
  have hKc : IsCompact K := by
    have hc : ∀ f : ℝ → ℝ, ContinuousOn f (Icc L R) → ContinuousOn f (Icc m R) := fun f hf =>
      hf.mono (Icc_subset_Icc_left hs.lt_left.le)
    refine isCompact_Icc.of_isClosed_subset ?_ fun t ht => ht.1
    have e : K = (Icc m R ∩ Ici m') ∩ ((Icc m R ∩ h ⁻¹' Iic 0) ∩ (Icc m R ∩ g ⁻¹' Ici 0)) := by
      ext t
      simp only [hK, mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_preimage, mem_Iic]
      tauto
    rw [e]
    exact (isClosed_Icc.inter isClosed_Ici).inter
      (((hc h hs.continuous_lower).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).inter
        ((hc g hs.continuous_upper).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici))
  have e : (A ∩ strandRegion G L m R g h) \ strandSide G L m =
      A ∩ (fun t => G (t, 0)) '' K := by
    ext x
    constructor
    · rintro ⟨⟨hxA, ⟨t, y⟩, hp, rfl⟩, hnot⟩
      obtain rfl : y = 0 := hAG (t, y) hp.1 (hs.mem_strip hp) hxA
      have htm : m < t := not_le.1 fun htm => hnot ⟨t, ⟨hp.1.1, htm⟩, rfl⟩
      have h1 : h t ≤ 0 := by simpa [strandFloor, htm.not_ge] using hp.2.1
      exact ⟨hxA, t, ⟨⟨htm.le, hp.1.2⟩, not_lt.1 fun hlt => (hpos ⟨htm, hlt.le⟩).not_ge h1, h1,
        hp.2.2⟩, rfl⟩
    · rintro ⟨hxA, t, ⟨htI, htm', h1, h2⟩, rfl⟩
      have htm : m < t := lt_of_lt_of_le hm' htm'
      refine ⟨⟨hxA, (t, 0), ⟨⟨hs.lt_left.le.trans htI.1, htI.2⟩, ?_, h2⟩, rfl⟩, ?_⟩
      · simpa [strandFloor, htm.not_ge] using h1
      · rintro ⟨s, hs', he⟩
        have := congrArg Prod.fst (hG.eq_of_strandRegion hs (p := (s, 0)) (q := (t, 0))
          ⟨hs'.1, hs'.2.trans hs.lt_right.le⟩ ⟨hs.lt_left.le.trans htI.1, htI.2⟩
          (by simp) (by simp) he)
        simp only at this
        linarith [hs'.2]
  rw [e]
  exact hA.inter (hKc.image (hG.contMDiff.continuous.comp (by fun_prop))).isClosed

variable [PreconnectedSpace S]

/-- **A triangle between the core and two graphs.**  The curves `B` and `C` meet the band over
the interval only on the graphs of `g` and `h`.  Then the region is triangular for its short side
and `B ∪ C`: the vertices are over `L`, `m` and `R`, the sides on the core, `h` and `g`. -/
theorem exists_strandTriangle (hpos : IsPositiveAt G 0) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo L m)
    (hd : DifferentiableAt ℝ g t₀) {B C : Set S}
    (hB : ∀ p : ℝ × ℝ, p.1 ∈ Icc L R → |p.2| < 1 → G p ∈ B → p.2 = g p.1)
    (hC : ∀ p : ℝ × ℝ, p.1 ∈ Icc L R → |p.2| < 1 → G p ∈ C → p.2 = h p.1) :
    ∃ (Φ : S → ℂ) (Ψ : ℂ → S),
      IsTriangleRegion (strandRegion G L m R g h) (strandSide G L m) (B ∪ C) Φ Ψ ∧
      Ψ (-Complex.I) = G (L, 0) ∧ Ψ Complex.I = G (m, 0) ∧ Ψ (-1) = G (R, g R) ∧
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → Ψ z ∈ strandSide G L m) ∧
      (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → Ψ z ∈ (fun t => G (t, h t)) '' Icc m R) ∧
      ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → Ψ z ∈ (fun t => G (t, g t)) '' Icc L R := by
  have hfl : ∀ t, t ≤ m → strandFloor m h t = 0 := fun t ht => if_pos ht
  have hflr : ∀ t, m ≤ t → strandFloor m h t = h t := fun t ht => by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [strandFloor, hs.zero_middle]
    · exact if_neg hlt.not_ge
  have hev : (fun _ => (0 : ℝ)) =ᶠ[𝓝 t₀] strandFloor m h := by
    filter_upwards [Iio_mem_nhds ht₀.2] with t ht
    exact (hfl t (le_of_lt ht)).symm
  have hA : ∀ p ∈ betweenGraphs L R (strandFloor m h) g, G p ∈ strandSide G L m →
      p.2 = strandFloor m h p.1 ∧ p.1 ≤ m := by
    rintro ⟨t, y⟩ hp ⟨s, hs', he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hG.eq_of_strandRegion hs (p := (s, 0)) (q := (t, y))
      ⟨hs'.1, hs'.2.trans hs.lt_right.le⟩ hp.1 (by simp) (hs.mem_strip hp) he)
    exact ⟨(hfl _ hs'.2).symm, hs'.2⟩
  have hB' : ∀ p ∈ betweenGraphs L R (strandFloor m h) g, G p ∈ B ∪ C →
      p.2 = strandFloor m h p.1 ∧ m ≤ p.1 ∨ p.2 = g p.1 := by
    rintro ⟨t, y⟩ hp (hpB | hpC)
    · exact Or.inr (hB _ hp.1 (hs.mem_strip hp) hpB)
    · obtain rfl : y = h t := hC (t, y) hp.1 (hs.mem_strip hp) hpC
      rcases lt_or_ge t m with hlt | hge
      · exfalso
        have h1 := hp.2.1
        rw [hfl t hlt.le] at h1
        exact (hs.neg t ⟨hp.1.1, hlt⟩).not_ge h1
      · exact Or.inl ⟨(hflr t hge).symm, hge⟩
  obtain ⟨Φ, Ψ, hR, v0, v1, v2, s0, s1, s2⟩ := hG.exists_isTriangleRegion hpos hs.lt_left
    hs.lt_right hs.turn hs.continuousOn_strandFloor hs.continuous_upper (fun t ht => hs.abs_lt_one ht)
    hs.strandFloor_ends.1 hs.strandFloor_ends.2 (fun t ht => hs.strandFloor_lt ht)
    ⟨ht₀.1, ht₀.2.trans hs.lt_right⟩ ((differentiableAt_const 0).congr_of_eventuallyEq hev.symm) hd
    (A := strandSide G L m) (B := B ∪ C) hA hB'
  refine ⟨Φ, Ψ, hR, ?_, ?_, ?_, fun z hz hre => ?_, fun z hz hre him => ?_, s2⟩
  · rw [v0, hfl L hs.lt_left.le]
  · rw [v1, hfl m le_rfl]
  · rw [v2, hs.strandFloor_ends.2]
  · obtain ⟨t, ht, he⟩ := s0 z hz hre
    exact ⟨t, ht, by simpa [hfl t ht.2] using he⟩
  · obtain ⟨t, ht, he⟩ := s1 z hz hre him
    exact ⟨t, ht, by simpa [hflr t ht.1] using he⟩

end IsBand

end FloerAnalysis.Isotopy

end
