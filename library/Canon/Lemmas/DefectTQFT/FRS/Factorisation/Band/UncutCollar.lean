/-
The collar of the uncut sheet read off a collar bent in the half-discs.
-/
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.DefectTQFT.FRS.Existence.SheetPartCollar
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.CapCollar
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.CollarLift
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.RestPatch
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Interval

/-!
# The collar of the uncut sheet

The lines of a bent collar of a cut sheet which are not over the half turns stay off the closed
half-discs, so they are lines in the uncut sheet.  Near the ends of the cut interval they are the
polar lines around its middle, and these go on across the interval.  Together they are the lines
of a collar of the uncut sheet, up to any depth below `5`.

## Main definitions

* `DefectTQFT.FRS.endPolar s ρ φ`: polar points, the angle measured from an end of the diameter.

## Main results

* `DefectTQFT.FRS.SheetPatch.follows_of_lines`: collars with the same lines correspond.
* `DefectTQFT.FRS.IntervalCut.CapCollar.exists_uncutLines`: the collar.
* `DefectTQFT.FRS.IntervalCut.CapCollar.exists_uncutCollar`: it follows the bent one.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open FlatDisc
open BandProfile (radiusAt radiusAt_of_le radiusAt_pos strictAnti_radiusAt)

/-- The point of radius `ρ` at the angle `φ` from the end `(side s, 0)` of the diameter. -/
def endPolar (s : Bool) (ρ φ : ℝ) : ℝ × ℝ := (side s * (ρ * Real.cos φ), ρ * Real.sin φ)

/-- The angle `φ` from the end `(side s, 0)` as an angle of a half turn. -/
def endAngle (s : Bool) (φ : ℝ) : ℝ := if s then φ else π - φ

theorem capPolar_endAngle (b s : Bool) (ρ φ : ℝ) :
    capPolar b ρ (endAngle s (side b * φ)) = endPolar s ρ φ := by
  cases b <;> cases s <;>
    simp [capPolar, endAngle, endPolar, side, Real.cos_pi_sub, add_comm π, Real.cos_add_pi,
      Real.sin_add_pi]

theorem IsLineRadius.apply_endAngle {r : ℝ → ℝ} (hr : IsLineRadius r) (b s : Bool) (φ : ℝ) :
    r (endAngle s (side b * φ)) = r φ := by
  have h : r (side b * φ) = r φ := by cases b <;> simp [side, hr.neg]
  cases s
  · exact (hr.mirror _).trans h
  · exact h

theorem endPolar_mem_disc (s : Bool) {ρ : ℝ} (φ : ℝ) (h : ρ ∈ Icc (0 : ℝ) 1) :
    endPolar s ρ φ ∈ disc := by
  rw [← capPolar_endAngle true s]
  exact capPolar_mem_disc _ _ h

theorem abs_endPolar_snd_le (s : Bool) {ρ : ℝ} (φ : ℝ) (h : ρ ∈ Icc (0 : ℝ) 1) :
    |(endPolar s ρ φ).2| ≤ |φ| := by
  show |ρ * Real.sin φ| ≤ |φ|
  rw [abs_mul, abs_of_nonneg h.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) h.2).trans Real.abs_sin_le_abs

/-- The negative side of a small angle that is not `0`. -/
private theorem exists_side_mul_sin_neg {φ : ℝ} (h : φ ≠ 0) (hπ : |φ| < π) :
    ∃ b, side b * φ < 0 ∧ side b * Real.sin φ < 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hπ
  rcases h.lt_or_gt with h | h
  · exact ⟨true, by simpa [side] using h,
      by simpa [side] using Real.sin_neg_of_neg_of_neg_pi_lt h h1⟩
  · exact ⟨false, by simpa [side] using h, by simpa [side] using Real.sin_pos_of_pos_of_lt_pi h h2⟩

/-- The points of the circle near the ends of the diameter are polar points of small angles. -/
private theorem exists_endPolar_one {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 = 1) {η : ℝ}
    (hη : η ∈ Icc 0 (π / 2)) (h : |p.2| < Real.sin η) :
    ∃ s φ, |φ| ≤ η ∧ p = endPolar s 1 φ := by
  have hp2 : |p.2| ≤ 1 := h.le.trans (Real.sin_le_one η)
  obtain ⟨hl, hu⟩ := abs_le.1 hp2
  have hsin := Real.sin_arcsin hl hu
  have hcos : Real.cos (Real.arcsin p.2) = |p.1| := by
    rw [Real.cos_arcsin, show 1 - p.2 ^ 2 = p.1 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  obtain ⟨hl', hu'⟩ := abs_lt.1 h
  have hbound : |Real.arcsin p.2| ≤ η := by
    refine abs_le.2 ⟨?_, ?_⟩
    · rw [← Real.arcsin_sin (x := -η) (by linarith [hη.2]) (by linarith [hη.1, Real.pi_pos])]
      exact Real.monotone_arcsin (by rw [Real.sin_neg]; linarith)
    · rw [← Real.arcsin_sin (x := η) (by linarith [hη.1, Real.pi_pos]) hη.2]
      exact Real.monotone_arcsin hu'.le
  refine ⟨decide (0 ≤ p.1), Real.arcsin p.2, hbound, Prod.ext ?_ ?_⟩
  · show p.1 = side _ * (1 * Real.cos (Real.arcsin p.2))
    rw [hcos, one_mul]
    rcases le_or_gt 0 p.1 with h0 | h0
    · simp [side, h0, abs_of_nonneg h0]
    · simp [side, not_le.2 h0, abs_of_neg h0]
  · show p.2 = 1 * Real.sin (Real.arcsin p.2)
    rw [hsin, one_mul]

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A}
  {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  {Y : IntervalCut X f ε M N U U' ψ ψ'} {r : ℝ → ℝ} {δ κ : ℝ}

/-- **The collar of the uncut sheet**: for any depth `a < 5` there is one whose lines up to depth
`a` are those of the bent collar which are not over the half turns, and near the two ends of the
interval the polar lines of the radius of the band. -/
theorem IntervalCut.CapCollar.exists_uncutLines (K : Y.CapCollar r δ κ) (hr : IsLineRadius r)
    (hδ : δ ∈ Ioo 0 ε) (hf : IsIntervalCollar X f ε M N) {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 5) :
    ∃ c' : BoundaryCollar X.carrier,
      (∀ n, (∀ b, ∀ φ ∈ Icc 0 π, K.bottom b φ ≠ n) → ∃ m, ∀ t ∈ Icc 0 a,
        c'.point t m ∉ f '' chord ∧ Y.rest (c'.point t m) = K.collar.point t n) ∧
      ∃ bottom : Bool → ℝ → c'.base.carrier, (∀ right, ∀ t ∈ Icc 0 a,
        ∀ φ ∈ Icc (-δ / 4) (δ / 4), c'.point t (bottom right φ) =
          f (side right * (radiusAt (r φ) t * Real.cos φ), radiusAt (r φ) t * Real.sin φ)) ∧
        ∀ t ∈ Icc 0 a, ∀ m, ∀ z ∈ unitDisc, |z.2| ≤ δ / 64 → c'.point t m = f z →
          ∃ right, ∃ φ ∈ Icc (-δ / 4) (δ / 4), m = bottom right φ := by
  obtain ⟨hε0, hε1⟩ := hf.width
  have hπ := Real.two_le_pi
  have hδ1 : δ < 1 := hδ.2.trans hε1
  -- radii
  set R : ℝ → ℝ → ℝ := fun t φ => radiusAt (r φ) t with hRdef
  have hr01 : ∀ φ, r φ ∈ Ioo (4 / 25 : ℝ) 1 := fun φ =>
    ⟨(show (4 / 25 : ℝ) < 2 / 5 by norm_num).trans_le (hr.mem φ).1, (hr.mem φ).2⟩
  have hR0 : ∀ φ, R 0 φ = 1 := fun φ => by
    rw [hRdef]
    show radiusAt (r φ) 0 = 1
    rw [radiusAt_of_le (hr01 φ) zero_le_one, zero_mul, sub_zero]
  have hR : ∀ t, 0 ≤ t → ∀ φ, R t φ ∈ Icc (0 : ℝ) 1 := fun t ht φ =>
    ⟨(radiusAt_pos (hr01 φ) t).le, hR0 φ ▸ (strictAnti_radiusAt (hr01 φ)).antitone ht⟩
  -- the polar lines near the ends
  have hend : ∀ b s φ, side b * φ ∈ Icc (-δ / 4) (1 / 200) → ∀ t ∈ Icc (0 : ℝ) 5,
      K.collar.point t (K.bottom b (endAngle s (side b * φ))) =
        Y.cap b (endPolar s (R t φ) φ) := fun b s φ hφ t ht => by
    have hdom : endAngle s (side b * φ) ∈ Icc (-δ / 4) (π + δ / 4) := by
      cases s <;> simp only [endAngle, Bool.false_eq_true, if_false, if_true] <;>
        constructor <;> linarith [hφ.1, hφ.2, hδ.1]
    have hpole : endAngle s (side b * φ) ∉ Ioo (π / 2 - 1 / 10) (π / 2 + 1 / 10) := by
      cases s <;> simp only [endAngle, Bool.false_eq_true, if_false, if_true] <;>
        exact fun h => by linarith [h.1, h.2, hφ.1, hφ.2]
    have hkeep : endAngle s (side b * φ) ∉ Ioo (1 / 200 : ℝ) (π - 1 / 200) := by
      cases s <;> simp only [endAngle, Bool.false_eq_true, if_false, if_true] <;>
        exact fun h => by linarith [h.1, h.2, hφ.2]
    rw [K.point_eq b t ht _ hdom (Or.inr (Or.inl hpole)), (K.band b).angle_eq _ _ hkeep,
      (K.band b).radius_eq, hr.apply_endAngle, capPolar_endAngle]
  -- the strip and its identifications with the pieces
  have hstrip : ∀ {s ρ φ}, ρ ∈ Icc (0 : ℝ) 1 → |φ| ≤ δ / 4 → endPolar s ρ φ ∈ discStrip ε :=
    fun {s ρ φ} hρ hφ => ⟨endPolar_mem_disc s φ hρ,
      (abs_endPolar_snd_le s φ hρ).trans_lt (by linarith [hδ.1, hδ.2])⟩
  have hchord : ∀ {p}, p ∈ discStrip ε → (f p ∈ f '' chord ↔ p.2 = 0) := fun {p} hp =>
    ⟨fun ⟨q, hq, he⟩ => (hf.injOn ⟨hq.1, by rw [hq.2, abs_zero]; exact hε0⟩ hp he) ▸ hq.2,
      fun h => ⟨p, ⟨hp.1, h⟩, rfl⟩⟩
  have hcap : ∀ {b p}, p ∈ discStrip ε → p ∈ discCap ε b := fun {b p} hp => by
    refine ⟨hp.1, ?_⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 hp.2
    cases b <;> simp [side] <;> linarith
  have hrest : ∀ {b p}, p ∈ discStrip ε → side b * p.2 < 0 → Y.rest (f p) = Y.cap b p :=
    fun {b p} hp h => (Y.overlap (f p) (fun h' => by
      rw [(hchord hp).1 h', mul_zero] at h
      exact lt_irrefl _ h) b p (hcap hp)).2 ⟨h, rfl⟩
  have : Nonempty X.carrier := ⟨f (0, 0)⟩
  have : Nonempty K.collar.base.carrier := ⟨K.bottom true 0⟩
  have : Nonempty Y.sheet.carrier := ⟨Y.cap true (0, 0)⟩
  set O : Set X.carrier := (f '' chord)ᶜ with hO
  have hOopen : IsOpen O := hf.isClosed_interval.isOpen_compl
  have hrestd : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ Y.rest x := fun x hx =>
    Y.isLocalDiffeomorphAt_rest hf hx
  set Ωr : Set Y.sheet.carrier := Y.rest '' O with hΩr
  set Ψr : Y.sheet.carrier → X.carrier := Function.invFunOn Y.rest O with hΨr
  have hΩro : IsOpen Ωr := Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt hOopen hrestd
  have hΨr_rest : ∀ x ∈ O, Ψr (Y.rest x) = x := fun x hx =>
    Y.rest_injOn.leftInvOn_invFunOn hx
  have hΨrd : ∀ z ∈ Ωr, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ Ψr z := by
    rintro _ ⟨x, hx, rfl⟩
    exact Manifold.isLocalDiffeomorphAt_invFunOn hOopen Y.rest_injOn hx (hrestd x hx)
  have hΨri : InjOn Ψr Ωr := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    rw [hΨr_rest x hx, hΨr_rest y hy] at h
    rw [h]
  have hΨr_inv : ∀ x ∈ O, Function.invFunOn Ψr Ωr x = Y.rest x := fun x hx => by
    conv_lhs => rw [← hΨr_rest x hx]
    exact hΨri.leftInvOn_invFunOn (mem_image_of_mem _ hx)
  set W : Set Carrier := {x | |(flatCoord x).2| < ε} with hW
  have hWo : IsOpen W := isOpen_lt
    (continuous_abs.comp (continuous_snd.comp contMDiff_flatCoord.continuous)) continuous_const
  have hWs : ∀ x ∈ W, flatCoord x ∈ discStrip ε := fun x hx => ⟨flatCoord_mem x, hx⟩
  set q : Carrier → Y.sheet.carrier := Y.cap true ∘ flatCoord with hq
  have hqd : ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ q x := fun x hx => by
    have h := Y.isLocalDiffeomorphAt_cap true (hcap (hWs x hx))
    rwa [flatPt_flatCoord] at h
  have hqi : InjOn q W := fun x hx y hy h =>
    flatCoord_injective (Y.cap_injective true true _ _ (hcap (hWs x hx)) (hcap (hWs y hy)) h).2
  set Ωe : Set Y.sheet.carrier := q '' W with hΩe
  set Ψe : Y.sheet.carrier → X.carrier := (f ∘ flatCoord) ∘ Function.invFunOn q W with hΨe
  have hΩeo : IsOpen Ωe := Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt hWo hqd
  have hmemW : ∀ {p}, p ∈ discStrip ε → flatPt p ∈ W := fun {p} hp => by
    show |(flatCoord (flatPt p)).2| < ε
    rw [flatCoord_flatPt hp.1]
    exact hp.2
  have hΨe_cap : ∀ {p}, p ∈ discStrip ε → Y.cap true p ∈ Ωe ∧ Ψe (Y.cap true p) = f p :=
    fun {p} hp => by
      have he : q (flatPt p) = Y.cap true p := congrArg (Y.cap true) (flatCoord_flatPt hp.1)
      refine ⟨⟨_, hmemW hp, he⟩, ?_⟩
      show f (flatCoord (Function.invFunOn q W (Y.cap true p))) = f p
      rw [← he, hqi.leftInvOn_invFunOn (hmemW hp), flatCoord_flatPt hp.1]
  have hΨed : ∀ z ∈ Ωe, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ Ψe z := by
    rintro _ ⟨x, hx, rfl⟩
    refine IsLocalDiffeomorphAt.comp _ _
      (Manifold.isLocalDiffeomorphAt_invFunOn hWo hqi hx (hqd x hx)) ?_
    rw [hqi.leftInvOn_invFunOn hx]
    exact (hf.spec hx).1
  have hΨei : InjOn Ψe Ωe := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    have h' : f (flatCoord x) = f (flatCoord y) := by
      simp only [hΨe, Function.comp_apply, hqi.leftInvOn_invFunOn hx,
        hqi.leftInvOn_invFunOn hy] at h
      exact h
    rw [flatCoord_injective (hf.injOn (hWs x hx) (hWs y hy) h')]
  -- depths below `5`
  obtain ⟨g₁, hg₁, hg₁d, hg₁id, hg₁lt⟩ :=
    Manifold.exists_contDiff_squeeze (show 0 < 5 - a by linarith [ha.2])
  set σ : ℝ → ℝ := fun t => a + g₁ (t - a) with hσdef
  have hσ : ContDiff ℝ ∞ σ := contDiff_const.add (hg₁.comp (contDiff_id.sub contDiff_const))
  have hσd : ∀ t, 0 < deriv σ t := fun t => by
    rw [hσdef, deriv_const_add', deriv_comp_sub_const]
    exact hg₁d _
  have hσid : ∀ t ≤ a, σ t = t := fun t ht => by
    rw [hσdef]
    show a + g₁ (t - a) = t
    rw [hg₁id _ (by linarith [ha.2])]
    ring
  have hσ0 : σ 0 = 0 := hσid 0 ha.1
  have hσm : StrictMono σ := strictMono_of_deriv_pos hσd
  have hσT : ∀ T : EuclideanHalfSpace 1, σ (Manifold.halfLineCoord T) ∈ Icc (0 : ℝ) 5 := fun T =>
    ⟨hσ0 ▸ hσm.monotone (Manifold.halfLineCoord_nonneg T), by
      have := hg₁lt (Manifold.halfLineCoord T - a)
      rw [hσdef]
      show a + g₁ (Manifold.halfLineCoord T - a) ≤ 5
      linarith⟩
  -- the bottom of the collar
  obtain ⟨c₀, -⟩ := BoundaryCollar.exists_avoiding X.orientation (K := (∅ : Set X.carrier))
    isClosed_empty (empty_subset _)
  have hendbd : ∀ s φ, |φ| ≤ δ / 4 → f (endPolar s 1 φ) ∈ (𝓡∂ 2).boundary X.carrier :=
    fun s φ hφ => (hf.boundary _ (hstrip ⟨zero_le_one, le_rfl⟩ hφ)).2 (by
      show (side s * (1 * Real.cos φ)) ^ 2 + (1 * Real.sin φ) ^ 2 = 1
      rw [one_mul, one_mul, mul_pow, show side s ^ 2 = 1 by cases s <;> simp [side], one_mul,
        Real.cos_sq_add_sin_sq])
  have : Nonempty c₀.base.carrier :=
    ⟨(c₀.mem_boundary_iff.1 (hendbd true 0 (by rw [abs_zero]; linarith [hδ.1]))).choose⟩
  set β : c₀.base.carrier → X.carrier := c₀.point 0 with hβ
  have hβc : Continuous β := c₀.contMDiff_point_zero.continuous
  have hβb : ∀ m, β m ∈ (𝓡∂ 2).boundary X.carrier := fun m => c₀.mem_boundary_iff.2 ⟨m, rfl⟩
  have hβi : ∀ {m m'}, β m = β m' → m = m' := fun h => (c₀.point_injective le_rfl le_rfl h).2
  set gR := K.collar.lift c₀ σ Ψr Ωr with hgR
  set gE := K.collar.lift c₀ σ Ψe Ωe with hgE
  classical
  set g : EuclideanHalfSpace 1 × c₀.base.carrier → X.carrier :=
    fun p => if β p.2 ∈ f '' chord then gE p else gR p with hg
  -- lines off the half turns stay off the closed half-discs
  have hoff : ∀ n, (∀ b, ∀ φ ∈ Icc 0 π, K.bottom b φ ≠ n) → ∀ t ∈ Icc (0 : ℝ) 5,
      K.collar.point t n ∈ Ωr := fun n hn t ht => by
    rw [hΩr, hO, Y.image_rest_eq hf, mem_compl_iff, mem_iUnion]
    rintro ⟨b, p, ⟨hp', hpb⟩, he⟩
    have hp : p ∈ discCap ε b := ⟨hp', by linarith⟩
    suffices hneg : side b * p.2 < 0 by linarith
    by_cases hn' : ∃ i, ∃ φ ∈ Icc (-δ / 4) (π + δ / 4), K.bottom i φ = n
    · obtain ⟨i, φ, hφ, rfl⟩ := hn'
      have hout : φ < 0 ∨ π < φ := by
        by_contra h
        rw [not_or, not_lt, not_lt] at h
        exact hn i φ h rfl
      have hpole : φ ∉ Ioo (π / 2 - 1 / 10) (π / 2 + 1 / 10) := fun h => by
        rcases hout with h' | h' <;> linarith [h.1, h.2]
      have hang : (K.band i).angle t φ = φ := by
        rcases hout with h' | h'
        · exact (K.band i).angle_of_le_zero h'.le
        · exact (K.band i).angle_of_pi_le h'.le
      rw [K.point_eq i t ht φ hφ (Or.inr (Or.inl hpole)), hang] at he
      have hρ : 0 < (K.band i).radius t φ := (K.band i).radius_pos t φ
      have hρ1 : (K.band i).radius t φ ≤ 1 := by
        rw [(K.band i).radius_eq]
        exact (hR t ht.1 φ).2
      have hs : Real.sin φ < 0 := by
        rcases hout with h' | h'
        · exact Real.sin_neg_of_neg_of_neg_pi_lt h' (by linarith [hφ.1])
        · have h2 := Real.sin_pos_of_pos_of_lt_pi (x := φ - π) (by linarith)
            (by linarith [hφ.2])
          rw [Real.sin_sub_pi] at h2
          linarith
      have hlow : -ε < side i * (capPolar i ((K.band i).radius t φ) φ).2 := by
        rw [side_mul_capPolar_snd]
        have h1 : -(δ / 4) ≤ Real.sin φ := by
          rcases hout with h' | h'
          · have h2 := (abs_le.1 ((Real.abs_sin_le_abs (x := φ)).trans_eq
              (abs_of_neg h'))).1
            linarith [hφ.1]
          · have h2 := (Real.abs_sin_le_abs (x := φ - π)).trans_eq
              (abs_of_pos (sub_pos.2 h'))
            rw [Real.sin_sub_pi, abs_neg] at h2
            linarith [(abs_le.1 h2).1, hφ.2]
        nlinarith [hδ.1, hδ.2]
      obtain ⟨rfl, rfl⟩ := Y.cap_injective b i _ _ hp
        ⟨capPolar_mem_disc i φ ⟨hρ.le, hρ1⟩, hlow⟩ he
      rw [side_mul_capPolar_snd]
      exact mul_neg_of_pos_of_neg hρ hs
    · push Not at hn'
      linarith [K.outside t ht n hn' b p hp he.symm, hδ.1]
  -- the lines of the sheet
  have hfootR : ∀ m, β m ∈ O → K.collar.point 0 (K.collar.foot (Y.rest (β m))) = Y.rest (β m) :=
    fun m hm => K.collar.point_zero_foot (((Y.rest_smooth _ hm).2.2).2 (hβb m))
  have hlineR : ∀ p, β p.2 ∈ O →
      K.collar.point (σ (Manifold.halfLineCoord p.1)) (K.collar.foot (Y.rest (β p.2))) ∈ Ωr ∧
      gR p = Ψr (K.collar.point (σ (Manifold.halfLineCoord p.1))
        (K.collar.foot (Y.rest (β p.2)))) := fun p hp => by
    refine ⟨hoff _ (fun b φ hφ h => ?_) _ (hσT p.1), ?_⟩
    · have hmem := K.point_mem_capRegion hδ.1 b
        (left_mem_Icc.2 (show (0 : ℝ) ≤ 5 by norm_num)) hφ
      rw [h, hfootR _ hp] at hmem
      obtain ⟨z, ⟨hz, hz0⟩, hze⟩ := hmem
      have := ((Y.overlap _ hp b z ⟨hz, by linarith⟩).1 hze.symm).1
      linarith
    · show Ψr (K.collar.point (σ (Manifold.halfLineCoord p.1))
        (K.collar.foot (Function.invFunOn Ψr Ωr (β p.2)))) = _
      rw [hΨr_inv _ hp]
  -- the lines at the ends
  set δ' := min (δ / 4) (1 / 200) with hδ'
  have hδ'0 : 0 < δ' := lt_min (by linarith [hδ.1]) (by norm_num)
  have hδ'δ : δ' ≤ δ / 4 := min_le_left _ _
  have hlineE : ∀ p s φ, |φ| ≤ δ' → β p.2 = f (endPolar s 1 φ) →
      β p.2 ∈ Ψe '' Ωe ∧
      K.collar.map (Manifold.halfLineMap σ p.1,
        K.collar.foot (Function.invFunOn Ψe Ωe (β p.2))) ∈ Ωe ∧
      gE p = f (endPolar s (R (σ (Manifold.halfLineCoord p.1)) φ) φ) := fun p s φ hφ he => by
    have hone := hstrip (s := s) (φ := φ) ⟨zero_le_one, le_rfl⟩ (hφ.trans hδ'δ)
    have hin : side true * φ ∈ Icc (-δ / 4) (1 / 200) := by
      obtain ⟨h1, h2⟩ := abs_le.1 hφ
      simp only [side, if_true, one_mul]
      exact ⟨by linarith, h2.trans (min_le_right _ _)⟩
    have h0 := hend true s φ hin 0 (left_mem_Icc.2 (by norm_num))
    rw [hR0] at h0
    have hinv : Function.invFunOn Ψe Ωe (β p.2) = Y.cap true (endPolar s 1 φ) := by
      rw [he, ← (hΨe_cap hone).2]
      exact hΨei.leftInvOn_invFunOn (hΨe_cap hone).1
    have hpt : K.collar.point (σ (Manifold.halfLineCoord p.1))
        (K.collar.foot (Function.invFunOn Ψe Ωe (β p.2))) =
          Y.cap true (endPolar s (R (σ (Manifold.halfLineCoord p.1)) φ) φ) := by
      rw [hinv, ← h0, K.collar.foot_point]
      exact hend true s φ hin _ (hσT p.1)
    have hline := hΨe_cap (hstrip (s := s) (φ := φ) (hR _ (hσT p.1).1 φ) (hφ.trans hδ'δ))
    refine ⟨⟨_, (hΨe_cap hone).1, (hΨe_cap hone).2.trans he.symm⟩, ?_, ?_⟩
    · show K.collar.point (σ (Manifold.halfLineCoord p.1))
        (K.collar.foot (Function.invFunOn Ψe Ωe (β p.2))) ∈ Ωe
      rw [hpt]
      exact hline.1
    show Ψe (K.collar.point (σ (Manifold.halfLineCoord p.1))
      (K.collar.foot (Function.invFunOn Ψe Ωe (β p.2)))) = _
    rw [hpt, hline.2]
  have hline : ∀ p s φ, |φ| ≤ δ / 4 → β p.2 = f (endPolar s 1 φ) →
      g p = f (endPolar s (R (σ (Manifold.halfLineCoord p.1)) φ) φ) := fun p s φ hφ he => by
    have hone := hstrip (s := s) (φ := φ) ⟨zero_le_one, le_rfl⟩ hφ
    rcases eq_or_ne φ 0 with h0 | h0
    · have hc : β p.2 ∈ f '' chord := by
        rw [he, hchord hone]
        simp [endPolar, h0]
      simp only [hg, if_pos hc]
      exact (hlineE p s φ (by rw [h0, abs_zero]; exact hδ'0.le) he).2.2
    · have hφπ : |φ| < π := by linarith
      obtain ⟨b, hb, hbs⟩ := exists_side_mul_sin_neg h0 hφπ
      have hneg : ∀ ρ, 0 < ρ → side b * (endPolar s ρ φ).2 < 0 := fun ρ hρ => by
        show side b * (ρ * Real.sin φ) < 0
        rw [mul_left_comm]
        exact mul_neg_of_pos_of_neg hρ hbs
      have hc : β p.2 ∉ f '' chord := fun h => by
        rw [he, hchord hone] at h
        have := hneg 1 one_pos
        rw [h, mul_zero] at this
        exact lt_irrefl _ this
      have hin : side b * φ ∈ Icc (-δ / 4) (1 / 200) := by
        refine ⟨?_, by linarith⟩
        have h1 := neg_abs_le (side b * φ)
        rw [abs_mul, show |side b| = 1 by cases b <;> simp [side], one_mul] at h1
        linarith
      have h00 := hend b s φ hin 0 (left_mem_Icc.2 (by norm_num))
      rw [hR0, ← hrest hone (hneg 1 one_pos), ← he] at h00
      simp only [hg, if_neg hc]
      rw [(hlineR p hc).2, ← h00, K.collar.foot_point, hend b s φ hin _ (hσT p.1),
        ← hrest (hstrip (hR _ (hσT p.1).1 φ) hφ) (hneg _ (radiusAt_pos (hr01 φ) _))]
      refine hΨr_rest _ fun h => ?_
      rw [hchord (hstrip (hR _ (hσT p.1).1 φ) hφ)] at h
      have := hneg _ (radiusAt_pos (hr01 φ) (σ (Manifold.halfLineCoord p.1)))
      rw [show (endPolar s (radiusAt (r φ) (σ (Manifold.halfLineCoord p.1))) φ).2 = 0 from h,
        mul_zero] at this
      exact lt_irrefl _ this
  -- the boundary near the interval
  have hparam : ∀ m, ∀ x ∈ {x : Carrier | |(flatCoord x).2| < Real.sin δ'},
      f (flatCoord x) = β m → ∃ s φ, |φ| ≤ δ' ∧ β m = f (endPolar s 1 φ) := fun m x hx he => by
    have hstr : flatCoord x ∈ discStrip ε := ⟨flatCoord_mem x,
      hx.trans_le ((Real.sin_le hδ'0.le).trans (by linarith [hδ.1, hδ.2]))⟩
    obtain ⟨s, φ, hφ, hp⟩ := exists_endPolar_one
      ((hf.boundary _ hstr).1 (he ▸ hβb m))
      ⟨hδ'0.le, by linarith [min_le_right (δ / 4) (1 / 200 : ℝ)]⟩ hx
    exact ⟨s, φ, hφ, by rw [← hp, he]⟩
  have hsin : 0 < Real.sin δ' := Real.sin_pos_of_pos_of_lt_pi hδ'0 (by linarith [hδ.1])
  have hends : ∀ m, β m ∈ f '' chord → ∃ s, β m = f (endPolar s 1 0) := fun m hm => by
    obtain ⟨p, hp, he⟩ := hm
    obtain ⟨s, φ, hφ, hm'⟩ := hparam m (flatPt p) (by
      show |(flatCoord (flatPt p)).2| < Real.sin δ'
      rw [flatCoord_flatPt hp.1, hp.2, abs_zero]
      exact hsin) (by rw [flatCoord_flatPt hp.1, he])
    refine ⟨s, ?_⟩
    have hone := hstrip (s := s) (φ := φ) ⟨zero_le_one, le_rfl⟩ (hφ.trans hδ'δ)
    have h2 : Real.sin φ = 0 := by
      simpa [endPolar] using (hchord hone).1 (by rw [← hm', ← he]; exact ⟨p, hp, rfl⟩)
    obtain ⟨h3, h4⟩ := abs_le.1 hφ
    rwa [(Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hδ.1]) (by linarith [hδ.1])).1 h2]
      at hm'
  have hgchord : ∀ p, β p.2 ∈ f '' chord → ∃ s, β p.2 = f (endPolar s 1 0) ∧
      g p = f (endPolar s (R (σ (Manifold.halfLineCoord p.1)) 0) 0) := fun p hp => by
    obtain ⟨s, hs⟩ := hends _ hp
    exact ⟨s, hs, hline p s 0 (by rw [abs_zero]; linarith [hδ.1]) hs⟩
  have hgO : ∀ p, β p.2 ∈ O → g p ∈ O ∧ Y.rest (g p) =
      K.collar.point (σ (Manifold.halfLineCoord p.1)) (K.collar.foot (Y.rest (β p.2))) :=
    fun p hp => by
      obtain ⟨hmem, he⟩ := hlineR p hp
      simp only [hg, if_neg (show β p.2 ∉ f '' chord from hp)]
      rw [he]
      exact ⟨Function.invFunOn_mem hmem, Function.invFunOn_eq hmem⟩
  have hginC : ∀ p, β p.2 ∈ f '' chord → g p ∈ f '' chord := fun p hp => by
    obtain ⟨s, -, he⟩ := hgchord p hp
    rw [he, hchord (hstrip (hR _ (hσT p.1).1 0) (by rw [abs_zero]; linarith [hδ.1]))]
    simp [endPolar]
  have hglocal : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ g := fun p => by
    by_cases hp : β p.2 ∈ f '' chord
    · obtain ⟨s, hs⟩ := hends _ hp
      obtain ⟨hm, hmem, -⟩ := hlineE p s 0 (by rw [abs_zero]; exact hδ'0.le) hs
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (K.collar.isLocalDiffeomorphAt_lift c₀ hσ hσd hσ0 hΩeo hΨed hΨei hm hmem) ?_
      have hV : IsOpen ((f ∘ flatCoord) '' {x : Carrier | |(flatCoord x).2| < Real.sin δ'}) :=
        Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt (isOpen_lt
          (continuous_abs.comp (continuous_snd.comp contMDiff_flatCoord.continuous))
          continuous_const) fun x hx => (hf.spec (show |(flatCoord x).2| < ε from
            lt_of_lt_of_le hx ((Real.sin_le hδ'0.le).trans (by linarith [hδ.1, hδ.2])))).1
      obtain ⟨z, hz, hze⟩ := hp
      filter_upwards [((hV.preimage (hβc.comp continuous_snd)).mem_nhds ⟨flatPt z, by
        show |(flatCoord (flatPt z)).2| < Real.sin δ'
        rw [flatCoord_flatPt hz.1, hz.2, abs_zero]
        exact hsin, by
        show f (flatCoord (flatPt z)) = β p.2
        rw [flatCoord_flatPt hz.1, hze]⟩)] with p' hp'
      obtain ⟨x, hx, hxe⟩ := hp'
      obtain ⟨s', φ, hφ, he⟩ := hparam p'.2 x hx hxe
      rw [hline p' s' φ (hφ.trans hδ'δ) he]
      exact (hlineE p' s' φ hφ he).2.2
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (K.collar.isLocalDiffeomorphAt_lift c₀ hσ hσd hσ0 hΩro hΨrd hΨri
          ⟨_, mem_image_of_mem _ hp, hΨr_rest _ hp⟩ ?_) ?_
      · show K.collar.point (σ (Manifold.halfLineCoord p.1))
          (K.collar.foot (Function.invFunOn Ψr Ωr (β p.2))) ∈ Ωr
        rw [hΨr_inv _ hp]
        exact (hlineR p hp).1
      · filter_upwards [((hOopen.preimage (hβc.comp continuous_snd)).mem_nhds hp)] with p' hp'
        simp only [hg, if_neg (show β p'.2 ∉ f '' chord from hp')]
        rfl
  have hσinj : ∀ {T T' : EuclideanHalfSpace 1},
      σ (Manifold.halfLineCoord T) = σ (Manifold.halfLineCoord T') → T = T' := fun h =>
    Manifold.halfLine_ext (hσm.injective h)
  have hginj : Function.Injective g := fun p p' h => by
    by_cases hp : β p.2 ∈ f '' chord
    · by_cases hp' : β p'.2 ∈ f '' chord
      · obtain ⟨s, hs, he⟩ := hgchord p hp
        obtain ⟨s', hs', he'⟩ := hgchord p' hp'
        rw [he, he'] at h
        have h0 : |(0 : ℝ)| ≤ δ / 4 := by rw [abs_zero]; linarith [hδ.1]
        have heq := congrArg Prod.fst
          (hf.injOn (hstrip (hR _ (hσT p.1).1 0) h0) (hstrip (hR _ (hσT p'.1).1 0) h0) h)
        simp only [endPolar, Real.cos_zero, mul_one] at heq
        have hpos : ∀ t, 0 < R t 0 := radiusAt_pos (hr01 0)
        obtain rfl : s = s' := by
          have h1 := hpos (σ (Manifold.halfLineCoord p.1))
          have h2 := hpos (σ (Manifold.halfLineCoord p'.1))
          cases s <;> cases s' <;> first
            | rfl
            | (simp only [side, Bool.false_eq_true, if_false, if_true] at heq; linarith)
        have hRe : R (σ (Manifold.halfLineCoord p.1)) 0 =
            R (σ (Manifold.halfLineCoord p'.1)) 0 :=
          mul_left_cancel₀ (show side s ≠ 0 by cases s <;> simp [side]) heq
        exact Prod.ext (hσinj ((strictAnti_radiusAt (hr01 0)).injective hRe))
          (hβi (hs.trans hs'.symm))
      · exact absurd (h ▸ hginC p hp) (hgO p' hp').1
    · by_cases hp' : β p'.2 ∈ f '' chord
      · exact absurd (h.symm ▸ hginC p' hp') (hgO p hp).1
      · have he := congrArg Y.rest h
        rw [(hgO p hp).2, (hgO p' hp').2] at he
        obtain ⟨h1, h2⟩ := K.collar.point_injective (hσT p.1).1 (hσT p'.1).1 he
        have h3 := congrArg (K.collar.point 0) h2
        rw [hfootR _ hp, hfootR _ hp'] at h3
        exact Prod.ext (hσinj h1) (hβi (Y.rest_injOn hp hp' h3))
  have hg0 : ∀ m, g (Manifold.halfLineMk 0, m) = β m := fun m => by
    have hT : σ (Manifold.halfLineCoord (Manifold.halfLineMk 0)) = 0 := by
      rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, hσ0]
    by_cases hm : β m ∈ f '' chord
    · obtain ⟨s, hs, he⟩ := hgchord (Manifold.halfLineMk 0, m) hm
      rw [he, hT, hR0]
      exact hs.symm
    · simp only [hg, if_neg hm]
      rw [(hlineR (Manifold.halfLineMk 0, m) hm).2, hT, hfootR m hm, hΨr_rest _ hm]
  let c' : BoundaryCollar X.carrier := ⟨c₀.base, g, hglocal, hginj, by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · exact ⟨(Manifold.halfLineMk 0, c₀.foot x), by simp,
        (hg0 _).trans (c₀.point_zero_foot hx)⟩
    · rintro _ ⟨⟨T, m⟩, hT, rfl⟩
      obtain rfl : T = Manifold.halfLineMk 0 :=
        Manifold.halfLine_ext (by simpa using show Manifold.halfLineCoord T = 0 from hT)
      rw [hg0]
      exact hβb m⟩
  have hcoord : ∀ t ∈ Icc 0 a, σ (Manifold.halfLineCoord (Manifold.halfLineMk t)) = t :=
    fun t ht => by rw [Manifold.halfLineCoord_mk_of_nonneg ht.1, hσid t ht.2]
  refine ⟨c', fun n hn => ?_, fun s φ => c₀.foot (f (endPolar s 1 φ)), fun s t ht φ hφ => ?_,
    fun t ht m z hz hz2 he => ?_⟩
  · obtain ⟨x, hx, he⟩ := hoff n hn 0 (left_mem_Icc.2 (by norm_num))
    have hxb : x ∈ (𝓡∂ 2).boundary X.carrier :=
      ((Y.rest_smooth x hx).2.2).1 (he ▸ K.collar.mem_boundary_iff.2 ⟨n, rfl⟩)
    refine ⟨c₀.foot x, fun t ht => ?_⟩
    have hfx : β (c₀.foot x) = x := c₀.point_zero_foot hxb
    obtain ⟨h1, h2⟩ := hgO (Manifold.halfLineMk t, c₀.foot x)
      (show β (c₀.foot x) ∈ O from hfx.symm ▸ hx)
    refine ⟨h1, ?_⟩
    rw [show c'.point t (c₀.foot x) = g (Manifold.halfLineMk t, c₀.foot x) from rfl, h2,
      hcoord t ht, hfx, he, K.collar.foot_point]
  · have hφ' : |φ| ≤ δ / 4 := abs_le.2 ⟨by linarith [hφ.1], hφ.2⟩
    show g (Manifold.halfLineMk t, c₀.foot (f (endPolar s 1 φ))) = _
    rw [hline (Manifold.halfLineMk t, c₀.foot (f (endPolar s 1 φ))) s φ hφ'
      (c₀.point_zero_foot (hendbd s φ hφ')), hcoord t ht]
    rfl
  · -- near the interval there are only the lines of its ends
    have hzs : z ∈ discStrip ε := ⟨hz, hz2.trans_lt (by linarith [hδ.1, hδ.2])⟩
    change g (Manifold.halfLineMk t, m) = f z at he
    by_cases hm : β m ∈ f '' chord
    · obtain ⟨s, hs⟩ := hends _ hm
      refine ⟨s, 0, ⟨by linarith [hδ.1], by linarith [hδ.1]⟩, ?_⟩
      show m = c₀.foot (f (endPolar s 1 0))
      rw [← hs]
      exact (c₀.foot_point 0 m).symm
    obtain ⟨hO', hrest'⟩ := hgO (Manifold.halfLineMk t, m) hm
    rw [he] at hO' hrest'
    rw [hcoord t ht] at hrest'
    have hne : z.2 ≠ 0 := fun h => hO' ((hchord hzs).2 h)
    obtain ⟨b, hb⟩ : ∃ b, side b * z.2 < 0 := by
      rcases hne.lt_or_gt with h | h
      · exact ⟨true, by simpa [side] using h⟩
      · exact ⟨false, by simpa [side] using h⟩
    rw [hrest hzs hb] at hrest'
    set n := K.collar.foot (Y.rest (β m)) with hn
    have ht5 : t ∈ Icc (0 : ℝ) 5 := ⟨ht.1, ht.2.trans ha.2.le⟩
    by_cases hn' : ∃ i, ∃ φ ∈ Icc (-δ / 4) (π + δ / 4), K.bottom i φ = n
    · obtain ⟨i, φ, hφ, he'⟩ := hn'
      have hout : φ < 0 ∨ π < φ := by
        by_contra h
        rw [not_or, not_lt, not_lt] at h
        have hmem := K.point_mem_capRegion hδ.1 i (left_mem_Icc.2 (show (0 : ℝ) ≤ 5 by norm_num)) h
        rw [he', hn, hfootR m hm] at hmem
        obtain ⟨w, ⟨hw, hw0⟩, hwe⟩ := hmem
        linarith [((Y.overlap _ hm i w ⟨hw, by linarith⟩).1 hwe.symm).1]
      obtain ⟨s, φ', hφ', hφneg, hangle⟩ : ∃ s φ', |φ'| ≤ δ / 4 ∧ side i * φ' < 0 ∧
          endAngle s (side i * φ') = φ := by
        have hside : ∀ x : ℝ, side i * (side i * x) = x := fun x => by cases i <;> simp [side]
        have habs : ∀ x : ℝ, |side i * x| = |x| := fun x => by cases i <;> simp [side]
        rcases hout with h | h
        · refine ⟨true, side i * φ, ?_, (hside φ).symm ▸ h, (if_pos rfl).trans (hside φ)⟩
          rw [habs, abs_of_neg h]
          linarith [hφ.1]
        · refine ⟨false, side i * (π - φ), ?_, (hside (π - φ)).symm ▸ sub_neg.2 h,
            (if_neg Bool.false_ne_true).trans ?_⟩
          · rw [habs, abs_of_neg (by linarith)]
            linarith [hφ.2]
          · rw [hside]
            ring
      have hin : side i * φ' ∈ Icc (-δ / 4) (1 / 200) := by
        refine ⟨?_, by linarith⟩
        have h1 := neg_abs_le (side i * φ')
        rw [abs_mul, show |side i| = 1 by cases i <;> simp [side], one_mul] at h1
        linarith
      -- the line is the polar one
      have h0 := hend i s φ' hin 0 (left_mem_Icc.2 (by norm_num))
      rw [hR0, hangle, he', hn, hfootR m hm] at h0
      have hone := hstrip (s := s) (φ := φ') ⟨zero_le_one, le_rfl⟩ hφ'
      have hsneg : side i * (endPolar s 1 φ').2 < 0 := by
        show side i * (1 * Real.sin φ') < 0
        rw [one_mul, show side i * Real.sin φ' = Real.sin (side i * φ') by
          cases i <;> simp [side]]
        exact Real.sin_neg_of_neg_of_neg_pi_lt hφneg (by linarith [hin.1])
      rw [← hrest hone hsneg] at h0
      have hβm : β m = f (endPolar s 1 φ') := Y.rest_injOn hm (fun h => by
        rw [(hchord hone).1 h, mul_zero] at hsneg
        exact lt_irrefl _ hsneg) h0
      refine ⟨s, φ', ⟨by linarith [(abs_le.1 hφ').1], (abs_le.1 hφ').2⟩, ?_⟩
      show m = c₀.foot (f (endPolar s 1 φ'))
      rw [← hβm]
      exact (c₀.foot_point 0 m).symm
    · push Not at hn'
      have h1 := K.outside t ht5 n hn' b z (hcap hzs) hrest'.symm
      obtain ⟨h2, h3⟩ := abs_le.1 hz2
      cases b <;> simp only [side, Bool.false_eq_true, if_false, if_true] at h1 <;>
        linarith [hδ.1]

/-- A collar has depth `3` off its lines up to depth `4`. -/
private theorem BoundaryCollar.depth_eq_three {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace 2) Z] (c : BoundaryCollar Z) {x : Z}
    (h : ¬∃ t ∈ Icc (0 : ℝ) 4, ∃ n, c.point t n = x) : c.depth x = 3 := by
  by_cases hx : x ∈ range c.map
  · obtain ⟨p, rfl⟩ := hx
    have hp : 4 < Manifold.halfLineCoord p.1 := not_le.1 fun hle =>
      h ⟨_, ⟨Manifold.halfLineCoord_nonneg _, hle⟩, p.2,
        congrArg c.map (Prod.ext (Manifold.halfLineMk_coord _) rfl)⟩
    rw [c.depth_map, BoundaryCollar.depthProfile,
      Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  · exact c.depth_of_notMem_range hx

/-- The push fixes what is off the lines up to depth `4`. -/
private theorem BoundaryCollar.push_eq_of_off {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace 2) Z] (c : BoundaryCollar Z) {x : Z}
    (h : ¬∃ t ∈ Icc (0 : ℝ) 4, ∃ n, c.point t n = x) : c.push x = x :=
  c.push_eq_self fun p hp he => h ⟨_, ⟨Manifold.halfLineCoord_nonneg _, hp⟩, p.2,
    (congrArg c.map (show (Manifold.halfLineMk (Manifold.halfLineCoord p.1), p.2) = p from
      Prod.ext (Manifold.halfLineMk_coord _) rfl)).trans he⟩

/-- Collars correspond over a patch when each line up to depth `4` of either is carried to one of
the other or stays off the patch. -/
theorem SheetPatch.follows_of_lines {X₁ X₂ : WorldSheet k A} (P : SheetPatch X₁ X₂)
    {c : BoundaryCollar X₁.carrier} {c' : BoundaryCollar X₂.carrier}
    (h : ∀ n, (∃ m, ∀ t ∈ Icc (0 : ℝ) 4,
        c.point t n ∈ P.toPart.source ∧ P.toPart (c.point t n) = c'.point t m) ∨
      ∀ t ∈ Icc (0 : ℝ) 4, c.point t n ∉ P.toPart.source)
    (h' : ∀ m, (∃ n, ∀ t ∈ Icc (0 : ℝ) 4,
        c.point t n ∈ P.toPart.source ∧ P.toPart (c.point t n) = c'.point t m) ∨
      ∀ t ∈ Icc (0 : ℝ) 4, c'.point t m ∉ P.toPart.target) :
    P.Follows c c' := by
  have hshift : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 4 → BoundaryCollar.shift t ∈ Icc (0 : ℝ) 4 :=
    fun {t} ht => ⟨zero_le_one.trans (BoundaryCollar.one_le_shift ht.1),
      (BoundaryCollar.strictMono_shift.monotone ht.2).trans_eq
        (BoundaryCollar.shift_of_ge (by norm_num))⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 4 := ⟨le_rfl, by norm_num⟩
  -- off the lines there, off the lines here
  have hoff : ∀ x ∈ P.toPart.source, (¬∃ t ∈ Icc (0 : ℝ) 4, ∃ n, c.point t n = x) →
      ¬∃ t ∈ Icc (0 : ℝ) 4, ∃ m, c'.point t m = P.toPart x := fun x hx hn => by
    rintro ⟨t, ht, m, he⟩
    rcases h' m with ⟨n, hl⟩ | hl
    · obtain ⟨hs, he'⟩ := hl t ht
      exact hn ⟨t, ht, n, P.toPart.injOn hs hx (he'.trans he)⟩
    · exact hl t ht (he ▸ P.toPart.map_source hx)
  have hlow : ∀ {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace 2) Z]
      (d : BoundaryCollar Z) {x : Z}, d.depth x < 2 →
      ∃ t ∈ Icc (0 : ℝ) 4, ∃ n, d.point t n = x := fun {Z} _ _ d {x} hx => by
    by_contra hn
    linarith [d.depth_eq_three hn]
  refine ⟨fun x => ?_, fun y hy => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hd => ?_,
    fun x hd hm => ?_, fun y hd hm => ?_⟩
  · by_cases hx : ∃ t ∈ Icc (0 : ℝ) 4, ∃ n, c.point t n = x
    · obtain ⟨t, ht, n, rfl⟩ := hx
      rw [c.push_point ht.1]
      rcases h n with ⟨m, hl⟩ | hl
      · exact iff_of_true (hl _ (hshift ht)).1 (hl t ht).1
      · exact iff_of_false (hl _ (hshift ht)) (hl t ht)
    · rw [c.push_eq_of_off hx]
  · by_cases hy' : ∃ t ∈ Icc (0 : ℝ) 4, ∃ m, c'.point t m = y
    · obtain ⟨t, ht, m, rfl⟩ := hy'
      rw [c'.push_point ht.1] at hy
      rcases h' m with ⟨n, hl⟩ | hl
      · exact (hl t ht).2 ▸ P.toPart.map_source (hl t ht).1
      · exact absurd hy (hl _ (hshift ht))
    · rwa [c'.push_eq_of_off hy'] at hy
  · by_cases hx' : ∃ t ∈ Icc (0 : ℝ) 4, ∃ n, c.point t n = x
    · obtain ⟨t, ht, n, rfl⟩ := hx'
      rcases h n with ⟨m, hl⟩ | hl
      · rw [(hl t ht).2, c'.push_point ht.1, c.push_point ht.1, (hl _ (hshift ht)).2]
      · exact absurd hx (hl t ht)
    · rw [c.push_eq_of_off hx', c'.push_eq_of_off (hoff x hx hx')]
  · by_cases hx' : ∃ t ∈ Icc (0 : ℝ) 4, ∃ n, c.point t n = x
    · obtain ⟨t, ht, n, rfl⟩ := hx'
      rcases h n with ⟨m, hl⟩ | hl
      · rw [(hl t ht).2, BoundaryCollar.point, BoundaryCollar.point, c'.depth_map, c.depth_map]
      · exact absurd hx (hl t ht)
    · rw [c.depth_eq_three hx', c'.depth_eq_three (hoff x hx hx')]
  · obtain ⟨t, ht, n, rfl⟩ := hlow c hd
    rcases h n with ⟨m, hl⟩ | hl
    · rw [c.proj_point, (hl t ht).2, c'.proj_point, (hl 0 h0).2]
      exact ⟨(hl 0 h0).1, rfl⟩
    · exact absurd hx (hl t ht)
  · obtain ⟨t, ht, n, rfl⟩ := hlow c hd
    rw [c.proj_point] at hm
    rcases h n with ⟨m, hl⟩ | hl
    · exact (hl t ht).1
    · exact absurd hm (hl 0 h0)
  · obtain ⟨t, ht, m, rfl⟩ := hlow c' hd
    rw [c'.proj_point] at hm
    rcases h' m with ⟨n, hl⟩ | hl
    · exact (hl t ht).2 ▸ P.toPart.map_source (hl t ht).1
    · exact absurd hm (hl 0 h0)

/-- **The collar of the uncut sheet follows the bent one** over the patch of the cut, and near the
two ends of the interval has the polar lines of the radius of the band. -/
theorem IntervalCut.CapCollar.exists_uncutCollar (K : Y.CapCollar r δ κ) (hr : IsLineRadius r)
    (hδ : δ ∈ Ioo 0 ε) (hf : IsIntervalCollar X f ε M N) {a : ℝ} (ha : a ∈ Ico (4 : ℝ) 5)
    (P : SheetPatch Y.sheet X) (hsrc : P.toPart.source = (⋃ b, Y.capRegion 0 b)ᶜ)
    (hP : ∀ x ∉ f '' chord, P.toPart (Y.rest x) = x) :
    ∃ c' : BoundaryCollar X.carrier, P.Follows K.collar c' ∧
      ∃ bottom : Bool → ℝ → c'.base.carrier, (∀ right, ∀ t ∈ Icc 0 a,
        ∀ φ ∈ Icc (-δ / 4) (δ / 4), c'.point t (bottom right φ) =
          f (side right * (radiusAt (r φ) t * Real.cos φ), radiusAt (r φ) t * Real.sin φ)) ∧
        ∀ t ∈ Icc 0 a, ∀ m, ∀ z ∈ unitDisc, |z.2| ≤ δ / 64 → c'.point t m = f z →
          ∃ right, ∃ φ ∈ Icc (-δ / 4) (δ / 4), m = bottom right φ := by
  obtain ⟨c', hlines, bottom, hb⟩ :=
    K.exists_uncutLines hr hδ hf (a := a) ⟨by linarith [ha.1], ha.2⟩
  have hsrc' : P.toPart.source = Y.rest '' (f '' chord)ᶜ := by
    rw [hsrc, Y.image_rest_eq hf]
  have htgt : ∀ x ∈ P.toPart.target, x ∉ f '' chord := fun x hx => by
    obtain ⟨z, hz, he⟩ := hsrc' ▸ P.toPart.map_target hx
    rw [← P.toPart.right_inv hx, ← he, hP z hz]
    exact hz
  have h4 : Icc (0 : ℝ) 4 ⊆ Icc 0 a := Icc_subset_Icc le_rfl ha.1
  have h0 : (0 : ℝ) ∈ Icc 0 a := h4 ⟨le_rfl, by norm_num⟩
  have hcarried : ∀ n, (∀ b, ∀ φ ∈ Icc 0 π, K.bottom b φ ≠ n) → ∃ m, ∀ t ∈ Icc (0 : ℝ) 4,
      K.collar.point t n ∈ P.toPart.source ∧ P.toPart (K.collar.point t n) = c'.point t m :=
    fun n hn => by
      obtain ⟨m, hm⟩ := hlines n hn
      exact ⟨m, fun t ht => ⟨hsrc' ▸ ⟨_, (hm t (h4 ht)).1, (hm t (h4 ht)).2⟩,
        by rw [← (hm t (h4 ht)).2, hP _ (hm t (h4 ht)).1]⟩⟩
  have hhalf : ∀ b, ∀ φ ∈ Icc 0 π, ∀ t ∈ Icc (0 : ℝ) 4,
      K.collar.point t (K.bottom b φ) ∉ P.toPart.source := fun b φ hφ t ht h => by
    rw [hsrc] at h
    exact h (mem_iUnion.2 ⟨b,
      K.point_mem_capRegion hδ.1 b ⟨ht.1, ht.2.trans (by norm_num)⟩ hφ⟩)
  refine ⟨c', P.follows_of_lines (fun n => ?_) (fun m => ?_), bottom, hb⟩
  · by_cases hn : ∀ b, ∀ φ ∈ Icc 0 π, K.bottom b φ ≠ n
    · exact Or.inl (hcarried n hn)
    · push Not at hn
      obtain ⟨b, φ, hφ, rfl⟩ := hn
      exact Or.inr (hhalf b φ hφ)
  have hxb : c'.point 0 m ∈ (𝓡∂ 2).boundary X.carrier := c'.mem_boundary_iff.2 ⟨m, rfl⟩
  by_cases hx : c'.point 0 m ∈ f '' chord
  · obtain ⟨p, ⟨hp, hp0⟩, he⟩ := hx
    have hps : p ∈ discStrip ε := ⟨hp, by rw [hp0, abs_zero]; exact hf.width.1⟩
    have h1 := (hf.boundary p hps).1 (he.symm ▸ hxb)
    rw [hp0, zero_pow two_ne_zero, add_zero, sq_eq_one_iff] at h1
    obtain ⟨s, hs⟩ : ∃ s, p = (side s, 0) := by
      rcases h1 with h1 | h1
      · exact ⟨true, Prod.ext (by simp [side, h1]) hp0⟩
      · exact ⟨false, Prod.ext (by simp [side, h1]) hp0⟩
    have hline : ∀ t ∈ Icc 0 a, c'.point t (bottom s 0) = f (side s * radiusAt (r 0) t, 0) :=
      fun t ht => by
        rw [hb.1 s t ht 0 ⟨by linarith [hδ.1], by linarith [hδ.1]⟩]
        simp
    have hL : r 0 ∈ Ioo (4 / 25 : ℝ) 1 :=
      ⟨(show (4 / 25 : ℝ) < 2 / 5 by norm_num).trans_le (hr.mem 0).1, (hr.mem 0).2⟩
    obtain rfl : m = bottom s 0 := by
      refine (c'.point_injective le_rfl le_rfl (he.symm.trans ?_)).2
      rw [hline 0 h0, hs, radiusAt_of_le hL zero_le_one, zero_mul, sub_zero, mul_one]
    refine Or.inr fun t ht h => htgt _ h ⟨(side s * radiusAt (r 0) t, 0), ⟨?_, rfl⟩,
      (hline t (h4 ht)).symm⟩
    show (side s * radiusAt (r 0) t) ^ 2 + 0 ^ 2 ≤ 1
    have h2 := radiusAt_pos hL t
    have h3 : radiusAt (r 0) t ≤ 1 := by
      refine ((strictAnti_radiusAt hL).antitone ht.1).trans_eq ?_
      rw [radiusAt_of_le hL zero_le_one]
      ring
    rw [mul_pow, show side s ^ 2 = 1 by cases s <;> simp [side], one_mul]
    nlinarith
  · obtain ⟨n, hn⟩ := K.collar.mem_boundary_iff.1 (((Y.rest_smooth _ hx).2.2).2 hxb)
    have hoff : ∀ b, ∀ φ ∈ Icc 0 π, K.bottom b φ ≠ n := fun b φ hφ h => by
      refine hhalf b φ hφ 0 ⟨le_rfl, by norm_num⟩ ?_
      rw [h, hn, hsrc']
      exact mem_image_of_mem _ hx
    obtain ⟨m', hm'⟩ := hcarried n hoff
    have hmm : m' = m := (c'.point_injective le_rfl le_rfl
      (((hm' 0 ⟨le_rfl, by norm_num⟩).2.symm).trans (by rw [hn, hP _ hx]))).2
    exact Or.inl ⟨n, hmm ▸ hm'⟩

end DefectTQFT.FRS

end
