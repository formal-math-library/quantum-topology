/-
The ribbons of boundary fields and the module ribbons of a replacement.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Replace.Points
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs

/-!
# Named ribbons of replacements

## Main results

* `DefectTQFT.FRS.IsReplacement.leg_strictMonoOn`: ribbons of boundary fields run up their lines.
* `DefectTQFT.FRS.IsReplacement.exists_leg`: each insertion has one, starting there.
* `DefectTQFT.FRS.IsReplacement.module_forward`: module ribbons run forwards.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E G' V' E' : Set X.carrier} {disc disc' : X.carrier → Net.Disc X.carrier}
  {K K' H : Network X} {q : X.carrier} {c : ℝ}

omit [RightRigidCategory C] in
/-- A positive multiple of the second vector keeps a pair positive. -/
theorem IsPositivePair.smul_right {p : X.carrier} {n v v' : TangentSpace (𝓡∂ 2) p} {x : ℝ}
    (hx : 0 < x) (hv : v = x • v') (h : IsPositivePair X.orientation p n v') :
    IsPositivePair X.orientation p n v := by
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair X.orientation p
  rw [hσ] at h ⊢
  rw [hv]
  have hlin : area (tangentCoord n) (tangentCoord (x • v')) =
      x * area (tangentCoord n) (tangentCoord v') := by
    have : tangentCoord (x • v') = x • tangentCoord v' := rfl
    rw [this]
    simp only [area, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hlin]
  nlinarith

namespace IsReplacement

variable (h : IsReplacement P G V E disc K G' V' E' disc' K' q c H)
include h

theorem leg_props {b : X.Bdry} {r : Fin H.graph.ribbons} (hl : H.IsBoundaryLeg b r) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    P.depth (H.strand r τ).1 < 1 ∧ P.proj (H.strand r τ).1 = X.bdryPt b := by
  rcases h.source r hτ with ⟨-, ρ, s, hs, -, hsame, -, hleg, -⟩ |
    ⟨-, r', s, hs, -, hsame, -, hleg, -⟩
  · have hl' := (hleg b).1 hl
    rw [hsame.1]
    exact ⟨h.drawn.leg_depth b ρ hl' s hs, (h.drawn.leg_line b ρ hl').2 s hs⟩
  · have hl' := (hleg b).1 hl
    rw [hsame.1]
    exact ⟨h.drawn'.leg_depth b r' hl' s hs, (h.drawn'.leg_line b r' hl').2 s hs⟩

/-- In the region the ribbon of a boundary field is deeper than `c`, outside not. -/
theorem leg_mem_iff {b : X.Bdry} {r : Fin H.graph.ribbons} (hl : H.IsBoundaryLeg b r) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : (H.strand r τ).1 ∈ P.openReach c (disc q).openPart ↔
      c < P.depth (H.strand r τ).1 ∧ X.bdryPt b ∈ (disc q).openPart := by
  obtain ⟨hd, hp⟩ := h.leg_props hl hτ
  constructor
  · rintro (⟨y, -, e⟩ | ⟨h1, -, h3⟩)
    · exact absurd hd (not_lt.2 (e ▸ P.one_le_depth_push y))
    · exact ⟨h1, hp ▸ h3⟩
  · exact fun e => Or.inr ⟨e.1, hd, hp.symm ▸ e.2⟩

/-- **Ribbons of boundary fields run up their lines.** -/
theorem leg_strictMonoOn {b : X.Bdry} {r : Fin H.graph.ribbons} (hl : H.IsBoundaryLeg b r) :
    StrictMonoOn (fun s => P.depth (H.strand r s).1) (Icc 0 1) := by
  intro τ hτ τ' hτ' hlt
  show P.depth (H.strand r τ).1 < P.depth (H.strand r τ').1
  rcases h.splice.ribbon r with ⟨ρ, hT, e1, -, -⟩ | ⟨r₀, a, b', σ, -, hs⟩
  · have hin : ∀ t ∈ Icc (0 : ℝ) 1, (H.strand r t).1 ∈ P.openReach c (disc q).openPart :=
      fun t ht => by_contra fun hn => by
        have : t ∈ K.outsideTimes (P.openReach c (disc q).openPart) ρ := ⟨ht, e1 ▸ hn⟩
        rw [hT] at this
        exact this
    rcases h.source r hτ with ⟨-, ρ', s, hs', -, hsame, -, hleg, -⟩ | ⟨hn, -⟩
    · obtain ⟨rfl, -⟩ := K.strand_injective ρ ρ' τ hτ s hs' (e1 ▸ hsame.1)
      rw [e1]
      exact (h.drawn.leg_line b ρ ((hleg b).1 hl)).1 hτ hτ' hlt
    · exact absurd (hin τ hτ) hn
  -- outside the region the depths are at most `c`, inside more
  have hout : ∀ t ∈ Icc (0 : ℝ) 1, (H.strand r t).1 ∉ P.openReach c (disc q).openPart →
      X.bdryPt b ∈ (disc q).openPart → P.depth (H.strand r t).1 ≤ c := fun t ht hn hb =>
    not_lt.1 fun hlt' => hn ((h.leg_mem_iff hl ht).2 ⟨hlt', hb⟩)
  by_cases hi : (H.strand r τ).1 ∈ P.openReach c (disc q).openPart <;>
    by_cases hi' : (H.strand r τ').1 ∈ P.openReach c (disc q).openPart
  · -- both inside: not before the outside interval
    have hside : ∀ t ∈ Icc (0 : ℝ) 1, (H.strand r t).1 ∈ P.openReach c (disc q).openPart →
        b' < t := fun t ht hin => by
      obtain ⟨ρ, s, hsI, -, -, hsame, hside⟩ := hs.exists_inside ht hin
      rcases hside with ⟨-, u, hu, hsu, -, -⟩ | ⟨hbt, -⟩
      · exfalso
        rcases h.source r ht with ⟨-, ρ', s', hs', -, hsame', -, hleg, -⟩ | ⟨hn, -⟩
        · obtain ⟨rfl, rfl⟩ := K.strand_injective ρ ρ' s hsI s' hs'
            (hsame.1.symm.trans hsame'.1)
          have hl' := (hleg b).1 hl
          obtain ⟨hd, hbo⟩ := (h.leg_mem_iff hl ht).1 hin
          have hlt' : P.depth (K.strand ρ s).1 < P.depth (K.strand ρ u).1 :=
            (h.drawn.leg_line b ρ hl').1 hsI hu.1 hsu
          rw [hsame.1] at hd
          exact hu.2 (Or.inr ⟨hd.trans hlt', h.drawn.leg_depth b ρ hl' u hu.1,
            ((h.drawn.leg_line b ρ hl').2 u hu.1).symm ▸ hbo⟩)
        · exact hn hin
      · exact hbt
    have hb1 : b' < 1 := (hside τ hτ hi).trans_le hτ.2
    obtain ⟨ρ, π, -, hπm, -, hπ1, hπb, -, hπs⟩ := hs.exit hb1
    have hm : τ ∈ Icc b' 1 := ⟨(hside τ hτ hi).le, hτ.2⟩
    have hm' : τ' ∈ Icc b' 1 := ⟨(hside τ' hτ' hi').le, hτ'.2⟩
    have hI : ∀ t ∈ Icc b' 1, π t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨hπb.1.1.trans (hπm.monotoneOn (left_mem_Icc.2 hs.le_one) ht ht.1),
        hπ1 ▸ hπm.monotoneOn ht (right_mem_Icc.2 hs.le_one) ht.2⟩
    rcases h.source r hτ with ⟨-, ρ', s', hs', -, hsame', -, hleg, -⟩ | ⟨hn, -⟩
    · obtain ⟨rfl, -⟩ := K.strand_injective ρ ρ' (π τ) (hI τ hm) s' hs'
        ((hπs τ hm).1.symm.trans hsame'.1)
      rw [(hπs τ hm).1, (hπs τ' hm').1]
      exact (h.drawn.leg_line b ρ ((hleg b).1 hl)).1 (hI τ hm) (hI τ' hm') (hπm hm hm' hlt)
    · exact absurd hi hn
  · -- inside, then outside: impossible
    exfalso
    obtain ⟨ρ, s, hsI, -, -, hsame, hside⟩ := hs.exists_inside hτ hi
    have hm' := (hs.outside τ' hτ').1 hi'
    rcases hside with ⟨-, u, hu, hsu, -, -⟩ | ⟨hbt, -⟩
    · rcases h.source r hτ with ⟨-, ρ', s', hs', -, hsame', -, hleg, -⟩ | ⟨hn, -⟩
      · obtain ⟨rfl, rfl⟩ := K.strand_injective ρ ρ' s hsI s' hs'
          (hsame.1.symm.trans hsame'.1)
        have hl' := (hleg b).1 hl
        obtain ⟨hd, hbo⟩ := (h.leg_mem_iff hl hτ).1 hi
        have hlt' : P.depth (K.strand ρ s).1 < P.depth (K.strand ρ u).1 :=
          (h.drawn.leg_line b ρ hl').1 hsI hu.1 hsu
        rw [hsame.1] at hd
        exact hu.2 (Or.inr ⟨hd.trans hlt', h.drawn.leg_depth b ρ hl' u hu.1,
          ((h.drawn.leg_line b ρ hl').2 u hu.1).symm ▸ hbo⟩)
      · exact hn hi
    · linarith [hm'.2]
  · obtain ⟨hd, hbo⟩ := (h.leg_mem_iff hl hτ').1 hi'
    exact (hout τ hτ hi hbo).trans_lt hd
  · have hm := (hs.outside τ hτ).1 hi
    have hm' := (hs.outside τ' hτ').1 hi'
    rcases h.source r hτ with ⟨hin, -⟩ | ⟨-, r', s, hs', -, hsame, -, hleg, -⟩
    · exact absurd hin hi
    · obtain ⟨rfl, -⟩ := K'.strand_injective r₀ r' (σ τ) (hs.mem_outsideTimes hm).1 s hs'
        ((hs.same τ hm).1.symm.trans hsame.1)
      rw [(hs.same τ hm).1, (hs.same τ' hm').1]
      exact (h.drawn'.leg_line b r₀ ((hleg b).1 hl)).1 (hs.mem_outsideTimes hm).1
        (hs.mem_outsideTimes hm').1 (hs.strictMono hm hm' hlt)

/-- **Each boundary insertion has its ribbon**, starting there. -/
theorem exists_leg (b : X.Bdry) :
    ∃ r, H.IsBoundaryLeg b r ∧ H.strand r 0 = (X.bdryPt b, 0) := by
  obtain ⟨U, -, -, hs₁, hs₂, -⟩ := h.band
  obtain ⟨r', hl, e⟩ := h.drawn'.leg b
  have h0 : P.depth (X.bdryPt b) = 0 := (P.isCollar.1.eq_zero_iff _).2 (X.bdryPt_boundary b)
  have hnO : (K'.strand r' 0).1 ∉ P.openReach c (disc q).openPart := fun hin => by
    have := P.le_depth_of_mem_reach (P.openReach_subset_reach h.half_lt.le _ hin)
    rw [e, h0] at this
    linarith
  obtain ⟨r, τ, hτ, -, hsame⟩ := h.splice.ribbon_out r' 0 (left_mem_Icc.2 zero_le_one) hnO
  have hout : (H.strand r τ).1 ∉ P.openReach c (disc q).openPart := by
    rw [hsame.1]
    exact hnO
  have hτ0 : τ = 0 := by
    rcases h.splice.ribbon r with ⟨ρ, hT, e1, -, -⟩ | ⟨r₀, a, b', σ, -, hs⟩
    · have : τ ∈ K.outsideTimes (P.openReach c (disc q).openPart) ρ := ⟨hτ, e1 ▸ hout⟩
      rw [hT] at this
      exact absurd this id
    have hm := (hs.outside τ hτ).1 hout
    obtain ⟨rfl, hσ⟩ := K'.strand_injective r₀ r' (σ τ) (hs.mem_outsideTimes hm).1 0
      (left_mem_Icc.2 zero_le_one) ((hs.same τ hm).1.symm.trans hsame.1)
    have ha0 : σ a = 0 := le_antisymm
      (hσ ▸ hs.strictMono.monotoneOn (left_mem_Icc.2 hs.lt.le) hm hm.1)
      (hs.mem_outsideTimes (left_mem_Icc.2 hs.lt.le)).1.1
    have hta : τ = a :=
      hs.strictMono.injOn hm (left_mem_Icc.2 hs.lt.le) (hσ.trans ha0.symm)
    exact hta.trans ((hs.start_iff hs₂ hs₁ h.isOpen_region).2 ha0)
  subst hτ0
  refine ⟨r, ?_, hsame.1.trans e⟩
  rcases h.source r hτ with ⟨hin, -⟩ | ⟨-, r'', s, hs', -, hsame', -, hleg, -⟩
  · exact absurd hin hout
  · obtain ⟨rfl, -⟩ := K'.strand_injective r' r'' 0 (left_mem_Icc.2 zero_le_one) s hs'
      (hsame.1.symm.trans hsame'.1)
    exact (hleg b).2 hl

theorem module_line (r : Fin H.graph.ribbons) (hr : H.EndsAsModule r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : P.depth (H.strand r s).1 = 1 := by
  rcases h.source r hs with ⟨-, ρ, t, ht, -, hsame, hm, -⟩ | ⟨-, r', t, ht, -, hsame, hm, -⟩
  · rw [hsame.1]
    exact h.drawn.module_line ρ (hm.1 hr) t ht
  · rw [hsame.1]
    exact h.drawn'.module_line r' (hm.1 hr) t ht

/-- **Module ribbons run forwards.** -/
theorem module_forward (r : Fin H.graph.ribbons) (hr : H.EndsAsModule r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (n : TangentSpace (𝓡∂ 2) (H.strand r s).1)
    (hn : (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (H.strand r s).1 n) < 0) :
    IsPositivePair X.orientation (H.strand r s).1 n (curveVelocity (H.strand r) s).1 := by
  rcases h.source r hs with ⟨-, ρ, t, ht, -, ⟨ep, -, x, hx, ev⟩, hm, -⟩ |
    ⟨-, r', t, ht, -, ⟨ep, -, x, hx, ev⟩, hm, -⟩
  · have key := h.drawn.module_forward ρ (hm.1 hr) t ht
    rw [← ep] at key
    exact IsPositivePair.smul_right hx (congrArg Prod.fst ev) (key n hn)
  · have key := h.drawn'.module_forward r' (hm.1 hr) t ht
    rw [← ep] at key
    exact IsPositivePair.smul_right hx (congrArg Prod.fst ev) (key n hn)

end IsReplacement

end DefectTQFT.FRS

end
