/-
Symmetries of a decorated sphere move the walls isotopically.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.PieceEnds
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.RibbonMap
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Symmetry
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.WallTurn
import Canon.Lemmas.MarkedSurface.Proofs.RadialArcs
import Canon.Lemmas.Surface.PuncturedPlaneSphere

/-!
# Symmetries and isotopies of the walls

A map of the plane that moves the punctures of a decorated sphere by the ribbon braid of a symmetry
carries each piece of wall to an arc that is homotopic to a piece of wall off the punctures.  So an
isotopy that keeps the punctures and the walls near them carries the image of the walls back to the
walls.

## Main results

* `DefectTQFT.RTDefect.IsRibbonMap.exists_isotopy`: this isotopy.
-/

open CategoryTheory hiding IsPreconnected
open Set Filter Topology Metric DefectTQFT.StratifiedComplex ComplementaryLemmas.RTDefect
open FurtherNotions.RTDefect FurtherTheory FurtherTheory.RTDefect MonoidalCategory TensorCat
open MarkedSurface (IsRadialFamily)
open Braid (BraidGroup artinRepresentation)
open Published3 (closedBraidLongitude.strand)
open scoped OnePoint

noncomputable section

universe v

namespace DefectTQFT.RTDefect

section Paths

open Path.Homotopic.Quotient

/-- A path can be cancelled on the left. -/
theorem trans_left_cancel {X : Type*} [TopologicalSpace X] {a b c : X}
    {p : Path.Homotopic.Quotient a b} {q q' : Path.Homotopic.Quotient b c}
    (h : p.trans q = p.trans q') : q = q' := by
  rw [← refl_trans q, ← symm_trans p, trans_assoc, h, ← trans_assoc, symm_trans, refl_trans]

/-- The image of a path between walls is known from the words. -/
theorem map_eq_of_wordPath_eq {N : ℕ} {g : C(Unmarked N, Unmarked N)} {a b : Unmarked N}
    {ε : Path.Homotopic.Quotient (above N) (g (above N))}
    {γ : Path.Homotopic.Quotient (above N) a} {δ : Path.Homotopic.Quotient (above N) b}
    {σ : Path.Homotopic.Quotient a b} {γ' : Path.Homotopic.Quotient (above N) (g a)}
    {δ' : Path.Homotopic.Quotient (above N) (g b)} {σ' : Path.Homotopic.Quotient (g a) (g b)}
    {v w w' s t : FreeGroup (Fin N)}
    (h₁ : γ.trans σ = (wordPath N w).trans δ) (h₂ : γ'.trans σ' = (wordPath N w').trans δ')
    (h₃ : ε.trans (γ.map g) = (wordPath N s).trans γ')
    (h₄ : ε.trans (δ.map g) = (wordPath N t).trans δ')
    (hε : ε.trans ((wordPath N w).map g) = (wordPath N v).trans ε)
    (h : wordPath N v = wordPath N (s * w' * t⁻¹)) : σ.map g = σ' := by
  refine trans_left_cancel (p := (wordPath N s).trans γ') ?_
  rw [← h₃, trans_assoc, ← map_trans, h₁, map_trans, ← trans_assoc, hε, trans_assoc, h₄,
    ← trans_assoc, h, ← wordPath_mul, inv_mul_cancel_right, wordPath_mul, trans_assoc, ← h₂,
    ← trans_assoc, h₃]

end Paths

/-! ### Discs around the punctures -/

variable {marks : Bool → List ℕ}

/-- The disc of radius `ρ` around a puncture. -/
def punctureDisc (ρ : ℝ) (p : Puncture marks) (z : ℂ) : OnePoint ℂ :=
  ((place p + ρ * z : ℂ) : OnePoint ℂ)

theorem isOpenEmbedding_punctureDisc {ρ : ℝ} (hρ : 0 < ρ) (p : Puncture marks) :
    IsOpenEmbedding (punctureDisc ρ p) :=
  OnePoint.isOpenEmbedding_coe.comp (((Homeomorph.mulLeft₀ (ρ : ℂ) (by exact_mod_cast hρ.ne')).trans
    (Homeomorph.addLeft (place p : ℂ))).isOpenEmbedding)

/-- Small discs are disjoint. -/
theorem eq_of_punctureDisc_eq {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 8)) {p p' : Puncture marks}
    {z w : ℂ} (hz : ‖z‖ < 3) (hw : ‖w‖ < 3) (h : punctureDisc ρ p z = punctureDisc ρ p' w) :
    p = p' := by
  have h₁ := OnePoint.coe_injective h
  have h₂ : ((((place p : ℕ) : ℤ) - ((place p' : ℕ) : ℤ) : ℤ) : ℂ) = ρ * (w - z) := by
    push_cast
    linear_combination h₁
  have h₃ := congrArg norm h₂
  rw [Complex.norm_intCast, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le] at h₃
  have h₄ : ‖w - z‖ < 6 := (norm_sub_le w z).trans_lt (by linarith)
  have h₅ : |(((place p : ℕ) : ℤ) - ((place p' : ℕ) : ℤ) : ℤ)| < 1 := by
    have : ρ * ‖w - z‖ < 1 := by nlinarith [hρ.1, hρ.2, norm_nonneg (w - z)]
    rw [← h₃] at this
    exact_mod_cast this
  rw [Int.abs_lt_one_iff, sub_eq_zero] at h₅
  exact bijective_place.1 (Fin.ext (by exact_mod_cast h₅))

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  {h : IsEquator d left right back} {c : d.sphere.Space ≃ₜ OnePoint ℂ}
  {t : Puncture d.marks → ℤ → ℝ} {ε : ℝ}

/-- The direction of a wall at a puncture. -/
def direction (t : Puncture d.marks → ℤ → ℝ) (q : Puncture d.marks) (m : ℤ) : ℂ :=
  Complex.exp (sideAngle q.1 (t q m) * Complex.I)

theorem norm_direction (t : Puncture d.marks → ℤ → ℝ) (q : Puncture d.marks) (m : ℤ) :
    ‖direction t q m‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Different walls have different directions. -/
theorem IsRadialChart.emod_eq_of_direction_eq (hc : IsRadialChart h c t ε) {q : Puncture d.marks}
    (hT : 0 < (d.around q.1 q.2).length) {m n : ℤ} (he : direction t q m = direction t q n) :
    m % (d.around q.1 q.2).length = n % (d.around q.1 q.2).length := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have h₁ : sideAngle q.1 (t q m) = sideAngle q.1 (t q n) + k * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa using this
  have h₂ : t q m = t q (n + (if q.1 then k else -k) * (d.around q.1 q.2).length) := by
    rw [hc.angle_add q hT]
    unfold sideAngle at h₁
    split_ifs at h₁ ⊢
    · exact h₁
    · push_cast
      linarith
  rw [(hc.angles q hT).strictMono.injective h₂, Int.add_mul_emod_self_right]

/-! ### The arcs of the pieces outside of the discs -/

section Family

variable {κ : Type*} {x : κ → List ℕ} {q : κ → Bool → Puncture d.marks} {m : κ → Bool → ℤ}

/-- A piece of wall in a chart, without the radii of length `ρ` at its ends. -/
def outerArc (c : d.sphere.Space ≃ₜ OnePoint ℂ) (ρ : ℝ) {l : List ℕ}
    (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hn : 2 ≤ l.length) (s : unitInterval) :
    OnePoint ℂ :=
  c (pieceArc hl hn (ρ + s * (l.length - 1 - 2 * ρ)))

variable {l : List ℕ} (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hn : 2 ≤ l.length)

theorem continuous_outerArc (c : d.sphere.Space ≃ₜ OnePoint ℂ) (ρ : ℝ) :
    Continuous (outerArc c ρ hl hn) :=
  c.continuous.comp ((continuous_pieceArc hl hn).comp (by fun_prop))

include hn in
/-- The times outside of the discs. -/
theorem time_mem {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 8)) (s : unitInterval) :
    ρ + s * (l.length - 1 - 2 * ρ) ∈ Ioo (0 : ℝ) (l.length - 1) ∧
      (s ≠ 0 → s ≠ 1 → ρ + s * (l.length - 1 - 2 * ρ) ∈ Ioo ρ (l.length - 1 - ρ)) := by
  have h₂ : (2 : ℝ) ≤ l.length := by exact_mod_cast hn
  have h₃ : (0 : ℝ) < l.length - 1 - 2 * ρ := by linarith [hρ.2]
  refine ⟨⟨by nlinarith [hρ.1, s.2.1], by nlinarith [hρ.1, s.2.2]⟩, fun h₀ h₁ => ⟨?_, ?_⟩⟩
  · have := unitInterval.pos_iff_ne_zero.2 h₀
    nlinarith [show (0 : ℝ) < s from this]
  · have := unitInterval.lt_one_iff_ne_one.2 h₁
    nlinarith [show (s : ℝ) < 1 from this]

theorem outerArc_zero (c : d.sphere.Space ≃ₜ OnePoint ℂ) (ρ : ℝ) :
    outerArc c ρ hl hn 0 = c (pieceArc hl hn ρ) := by
  rw [outerArc, Icc.coe_zero, zero_mul, add_zero]

theorem outerArc_one (c : d.sphere.Space ≃ₜ OnePoint ℂ) {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 8))
    (hl' : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l.reverse) (hn' : 2 ≤ l.reverse.length) :
    outerArc c ρ hl hn 1 = c (pieceArc hl' hn' ρ) := by
  have h₂ : (2 : ℝ) ≤ l.length := by exact_mod_cast hn
  rw [pieceArc_reverse hl hn _ _ ⟨hρ.1.le, by linarith [hρ.2]⟩, outerArc, Icc.coe_one, one_mul,
    show ρ + (l.length - 1 - 2 * ρ) = l.length - 1 - ρ by ring]

/-- The pieces of wall run from rim to rim outside of small discs around the punctures. -/
theorem IsPieceFamily.isRadialFamily (hx : IsPieceFamily x q m) (hc : IsRadialChart h c t ε)
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 ε) :
    IsRadialFamily (punctureDisc ρ) q (fun i b => direction t (q i b) (m i b))
      fun i => outerArc c ρ (hx.isPiece i) (hx.two_le i) := by
  have hρ' : ρ ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hρ.1, hρ.2.trans hc.le⟩
  have hinj {i j : κ} {s s' : unitInterval} (he : outerArc c ρ (hx.isPiece i) (hx.two_le i) s =
      outerArc c ρ (hx.isPiece j) (hx.two_le j) s') : i = j := by
    by_contra hij
    exact pieceArc_ne _ _ _ _ (hx.ne hij).1 (hx.ne hij).2 (time_mem (hx.two_le i) hρ' s).1
      (Ioo_subset_Icc_self (time_mem (hx.two_le j) hρ' s').1) (c.injective he)
  refine ⟨fun i => continuous_outerArc _ _ c ρ, fun i s s' he => ?_, fun i => ?_, fun i => ?_,
    fun i s h₀ h₁ p => ?_, fun i j hij => disjoint_left.2 ?_⟩
  · have h₂ : (2 : ℝ) ≤ (x i).length := by exact_mod_cast hx.two_le i
    have := eq_of_pieceArc_eq _ _ (time_mem (hx.two_le i) hρ' s).1
      (Ioo_subset_Icc_self (time_mem (hx.two_le i) hρ' s').1) (c.injective he)
    exact Subtype.ext (mul_right_cancel₀ (by linarith [hρ'.2]) (add_left_cancel this))
  · exact (outerArc_zero _ _ c ρ).trans (hc.apply_pieceArc (hx.isPiece i) (hx.two_le i)
      (hx.isEnd i false) (Ioc_subset_Icc_self hρ))
  · exact (outerArc_one _ _ c hρ' _ _).trans (hc.apply_pieceArc (isPiece_reverse (hx.isPiece i))
      (by simpa using hx.two_le i) (hx.isEnd i true) (Ioc_subset_Icc_self hρ))
  · rintro ⟨z, hz, he⟩
    refine hc.apply_pieceArc_ne (hx.isPiece i) (hx.two_le i) (q := p) (Ioc_subset_Icc_self hρ)
      ((time_mem (hx.two_le i) hρ' s).2 h₀ h₁) (z := ρ * z) ?_ he.symm
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
    exact mul_le_of_le_one_right hρ.1.le (mem_closedBall_zero_iff.1 hz)
  · rintro _ ⟨s, rfl⟩ ⟨s', he⟩
    exact hij (hinj he.symm)

end Family

section Ribbon

variable {β : BraidGroup (size d.marks)} {π : Equiv.Perm (Puncture d.marks)}
  {r : Puncture d.marks → ℤ} {F : OnePoint ℂ ≃ₜ OnePoint ℂ} {ψ : Puncture d.marks → ℝ ≃o ℝ}
  {g : C(Unmarked (size d.marks), Unmarked (size d.marks))}
  {η : Path.Homotopic.Quotient (above _) (g (above _))}
  (hF : IsRibbonMap t ε β π r F ψ g η)

include hF

/-- The radii along the walls go to such radii. -/
theorem IsRibbonMap.apply_disc (hπ : ∀ q, (π q).1 = q.1) {q : Puncture d.marks}
    (hT : 0 < (d.around q.1 q.2).length) (m : ℤ) {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    (hρs : ρ * s ≤ ε) : F (punctureDisc ρ q (s * direction t q m)) =
      punctureDisc ρ (π q) (s * direction t (π q) (m + r q)) := by
  have h := hF.disc q (ρ * s) (sideAngle q.1 (t q m)) (mul_nonneg hρ hs) hρs
  rw [hF.turn q hT, ← hπ q] at h
  simp only [punctureDisc, direction, ← mul_assoc, ← Complex.ofReal_mul]
  rw [← hπ q]
  exact h

/-- The images of the arcs between the discs. -/
theorem IsRibbonMap.isRadialFamily {κ : Type*} {q : κ → Bool → Puncture d.marks}
    {m : κ → Bool → ℤ} (hπ : ∀ q, (π q).1 = q.1)
    (hT : ∀ i b, 0 < (d.around (q i b).1 (q i b).2).length) {ρ : ℝ} (hρ : ρ ∈ Ioc 0 ε)
    {a : κ → unitInterval → OnePoint ℂ}
    (ha : IsRadialFamily (punctureDisc ρ) q (fun i b => direction t (q i b) (m i b)) a) :
    IsRadialFamily (punctureDisc ρ) (fun i b => π (q i b))
      (fun i b => direction t (π (q i b)) (m i b + r (q i b))) fun i s => F (a i s) := by
  have key (i : κ) (b : Bool) : F (punctureDisc ρ (q i b) (direction t (q i b) (m i b))) =
      punctureDisc ρ (π (q i b)) (direction t (π (q i b)) (m i b + r (q i b))) := by
    simpa using hF.apply_disc hπ (hT i b) (m i b) hρ.1.le zero_le_one (by simpa using hρ.2)
  refine ⟨fun i => F.continuous.comp (ha.continuous i), fun i => F.injective.comp (ha.injective i),
    fun i => (congrArg F (ha.zero i)).trans (key i false),
    fun i => (congrArg F (ha.one i)).trans (key i true), fun i s h₀ h₁ p => ?_, fun i j hij => ?_⟩
  · rintro ⟨z, hz, he⟩
    obtain ⟨p, rfl⟩ := π.surjective p
    obtain ⟨α, hα⟩ := (ψ p).surjective z.arg
    refine ha.notMem i s h₀ h₁ p ⟨‖z‖ * Complex.exp (α * Complex.I), ?_, F.injective ?_⟩
    · rwa [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, norm_norm, ← mem_closedBall_zero_iff]
    · have h := hF.disc p (ρ * ‖z‖) α (mul_nonneg hρ.1.le (norm_nonneg z))
        ((mul_le_of_le_one_right hρ.1.le (mem_closedBall_zero_iff.1 hz)).trans hρ.2)
      simp only [hα, Complex.ofReal_mul, mul_assoc, Complex.norm_mul_exp_arg_mul_I] at h
      exact h.trans he
  · rw [range_comp' F, range_comp' F]
    exact (disjoint_image_iff F.injective).2 (ha.disjoint i j hij)

end Ribbon

/-- A piece starts on the edge along its wall. -/
theorem IsEnd.exists_side {l : List ℕ} {q : Puncture d.marks} {m : ℤ} (he : IsEnd l q m)
    (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hn : 2 ≤ l.length)
    (hc : IsEquatorChart h c) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) : ∃ z : ℂ, c (pieceArc hl hn ρ) = z ∧
      if m % (d.around q.1 q.2).length < back q.1 q.2 then 0 < z.im else z.im < 0 := by
  obtain ⟨u, hu, r, rfl⟩ := he
  exact hc.exists_side hu (support_pieceArc hl hn (i := 0) hn (by simpa using hρ))

section Homotopy

variable {β : BraidGroup (size d.marks)} {π : Equiv.Perm (Puncture d.marks)}
  {r : Puncture d.marks → ℤ} {F : OnePoint ℂ ≃ₜ OnePoint ℂ} {ψ : Puncture d.marks → ℝ ≃o ℝ}
  {g : C(Unmarked (size d.marks), Unmarked (size d.marks))}
  {η : Path.Homotopic.Quotient (above _) (g (above _))}
  (hF : IsRibbonMap t ε β π r F ψ g η) {κ : Type*} {x x' : κ → List ℕ}
  {q : κ → Bool → Puncture d.marks} {m : κ → Bool → ℤ}

include hF

/-- The image of a piece of wall is homotopic to a piece of wall. -/
theorem IsRibbonMap.exists_homotopy (hc : IsRadialChart h c t ε)
    (hs : IsSymmetry d.around back d.sphere d.strand β π r) (hx : IsPieceFamily x q m)
    (hx' : IsPieceFamily x' (fun i b => π (q i b)) fun i b => m i b + r (q i b)) {ρ : ℝ}
    (hρ : ρ ∈ Ioc 0 ε) (i : κ) : ∃ Φ : C(unitInterval × unitInterval, Unmarked (size d.marks)),
      (∀ s, (Φ (0, s) : OnePoint ℂ) = F (outerArc c ρ (hx.isPiece i) (hx.two_le i) s)) ∧
      (∀ s, (Φ (1, s) : OnePoint ℂ) = outerArc c ρ (hx'.isPiece i) (hx'.two_le i) s) ∧
      (∀ s, Φ (s, 0) = Φ (0, 0)) ∧ ∀ s, Φ (s, 1) = Φ (0, 1) := by
  have hρ' : ρ ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hρ.1, hρ.2.trans hc.le⟩
  have hoff {l : List ℕ} (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hn : 2 ≤ l.length)
      (s : unitInterval) : ∃ z : ℂ, outerArc c ρ hl hn s = z ∧ z.im ≠ 0 :=
    hc.isEquatorChart.exists_im_ne_of_mem (pieceArc_mem_openWalls hl hn (time_mem hn hρ' s).1)
  -- the pieces as paths off the punctures
  let arc {l : List ℕ} (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hn : 2 ≤ l.length) :
      C(unitInterval, Unmarked (size d.marks)) :=
    ⟨fun s => ⟨outerArc c ρ hl hn s, ne_of_mem_slit _ (i := 0)
      (let ⟨z, hz, hz'⟩ := hoff hl hn s; ⟨z, hz, fun h => (hz' h).elim⟩)⟩,
        (continuous_outerArc hl hn c ρ).subtype_mk _⟩
  let p : Path (arc (hx.isPiece i) (hx.two_le i) 0) (arc (hx.isPiece i) (hx.two_le i) 1) :=
    ⟨arc _ _, rfl, rfl⟩
  have hπ (q) := (hs.1 q).1
  have hfam := hx.isRadialFamily hc hρ
  have hfam' := hx'.isRadialFamily hc hρ
  have hfamF := hF.isRadialFamily hπ (fun i b => (hx.isEnd i b).length_pos) hρ hfam
  have h₀ : g (arc (hx.isPiece i) (hx.two_le i) 0) = arc (hx'.isPiece i) (hx'.two_le i) 0 :=
    Subtype.ext ((hF.coe _).trans ((hfamF.zero i).trans (hfam'.zero i).symm))
  have h₁ : g (arc (hx.isPiece i) (hx.two_le i) 1) = arc (hx'.isPiece i) (hx'.two_le i) 1 :=
    Subtype.ext ((hF.coe _).trans ((hfamF.one i).trans (hfam'.one i).symm))
  let p' : Path (g (arc (hx.isPiece i) (hx.two_le i) 0)) (g (arc (hx.isPiece i) (hx.two_le i) 1)) :=
    ⟨arc _ _, h₀.symm, h₁.symm⟩
  have key : (Path.Homotopic.Quotient.mk p).map g = .mk p' := by
    have hρ₁ : ρ ∈ Ioo (0 : ℝ) 1 := ⟨hρ.1, by linarith [hρ'.2]⟩
    have him {p : Prop} [Decidable p] {z : ℂ} (h : if p then 0 < z.im else z.im < 0) :
        z.im ≠ 0 := by
      split_ifs at h
      exacts [h.ne', h.ne]
    have hlen {i : κ} (x : κ → List ℕ) (h : 2 ≤ (x i).length) : 2 ≤ (x i).reverse.length := by
      simpa using h
    -- the ends of both pieces
    obtain ⟨z, hz, hzs⟩ := (hx.isEnd i false).exists_side (hx.isPiece i) (hx.two_le i)
      hc.isEquatorChart hρ₁
    obtain ⟨w, hw, hws⟩ := (hx.isEnd i true).exists_side (isPiece_reverse (hx.isPiece i))
      (hlen x (hx.two_le i)) hc.isEquatorChart hρ₁
    obtain ⟨z', hz', hzs'⟩ := (hx'.isEnd i false).exists_side (hx'.isPiece i) (hx'.two_le i)
      hc.isEquatorChart hρ₁
    obtain ⟨w', hw', hws'⟩ := (hx'.isEnd i true).exists_side (isPiece_reverse (hx'.isPiece i))
      (hlen x' (hx'.two_le i)) hc.isEquatorChart hρ₁
    replace hz : (arc (hx.isPiece i) (hx.two_le i) 0 : OnePoint ℂ) = z :=
      (outerArc_zero _ _ c ρ).trans hz
    replace hw : (arc (hx.isPiece i) (hx.two_le i) 1 : OnePoint ℂ) = w :=
      (outerArc_one _ _ c hρ' _ _).trans hw
    replace hz' := (congrArg Subtype.val h₀).trans
      ((outerArc_zero (hx'.isPiece i) (hx'.two_le i) c ρ).trans hz')
    replace hw' := (congrArg Subtype.val h₁).trans
      ((outerArc_one (hx'.isPiece i) (hx'.two_le i) c hρ' _ _).trans hw')
    obtain ⟨γ, hγ⟩ := exists_isTurned (q i false) (m i false) hz (him hzs)
    obtain ⟨δ, hδ⟩ := exists_isTurned (q i true) (m i true) hw (him hws)
    obtain ⟨γ', hγ'⟩ := exists_isTurned (π (q i false)) (m i false + r (q i false)) hz' (him hzs')
    obtain ⟨δ', hδ'⟩ := exists_isTurned (π (q i true)) (m i true + r (q i true)) hw' (him hws')
    have e₁ := hγ.trans_eq hδ ⟨p, rfl, hoff _ _⟩ hz hw hzs hws
    have e₂ := hγ'.trans_eq hδ' ⟨p', rfl, hoff _ _⟩ hz' hw' hzs' hws'
    have e₃ := hF.path _ (hx.isEnd i false).length_pos _ ρ hρ _ γ γ' (hfam.zero i) hγ hγ'
    have e₄ := hF.path _ (hx.isEnd i true).length_pos _ ρ hρ _ δ δ' (hfam.one i) hδ hδ'
    refine map_eq_of_wordPath_eq e₁ e₂ e₃ e₄ (hF.loop _)
      ((wordPath_eq_iff (place (q i false)).pos).2 ?_)
    have h := (hs.2 _ _ _ _ (isJoined_iff.2
      ⟨x i, hx.isPiece i, hx.isEnd i false, hx.isEnd i true⟩)).2
    simpa only [mul_assoc] using h
  obtain ⟨Φ⟩ := Path.Homotopic.Quotient.eq.1 key
  refine ⟨Φ.toContinuousMap, fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · exact (congrArg Subtype.val (Φ.apply_zero s)).trans (hF.coe _)
  · exact congrArg Subtype.val (Φ.apply_one s)
  · exact (Φ.source s).trans (Φ.source 0).symm
  · exact (Φ.target s).trans (Φ.target 0).symm

end Homotopy

theorem mem_range_outerArc {l : List ℕ} (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l)
    (hn : 2 ≤ l.length) {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 8)) {y : OnePoint ℂ} :
    y ∈ range (outerArc c ρ hl hn) ↔
      ∃ s ∈ Icc ρ (l.length - 1 - ρ), pieceArc hl hn s = c.symm y := by
  have h₂ : (2 : ℝ) ≤ l.length := by exact_mod_cast hn
  have h₃ : (0 : ℝ) < l.length - 1 - 2 * ρ := by linarith [hρ.2]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩, (c.symm_apply_apply _).symm⟩
  · rintro ⟨s, hs, he⟩
    refine ⟨⟨(s - ρ) / (l.length - 1 - 2 * ρ), div_nonneg (by linarith [hs.1]) h₃.le,
      (div_le_one h₃).2 (by linarith [hs.2])⟩, ?_⟩
    rw [outerArc, div_mul_cancel₀ _ h₃.ne', add_sub_cancel, he, c.apply_symm_apply]

/-- The radius of the disc of radius `ρ` along a wall. -/
def radius (t : Puncture d.marks → ℤ → ℝ) (ρ : ℝ) (q : Puncture d.marks) (m : ℤ) :
    Set (OnePoint ℂ) :=
  range fun s : unitInterval => punctureDisc ρ q ((s : ℝ) * direction t q m)

theorem mem_radius {ρ : ℝ} (hρ : 0 < ρ) {q : Puncture d.marks} {m : ℤ} {y : OnePoint ℂ} :
    y ∈ radius t ρ q m ↔ ∃ s ∈ Icc 0 ρ, y = ((place q +
      s * Complex.exp (sideAngle q.1 (t q m) * Complex.I) : ℂ) : OnePoint ℂ) := by
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨ρ * s, ⟨mul_nonneg hρ.le s.2.1, mul_le_of_le_one_right hρ.le s.2.2⟩, ?_⟩
    rw [Complex.ofReal_mul, mul_assoc]
    rfl
  · rintro ⟨s, hs, rfl⟩
    refine ⟨⟨s / ρ, div_nonneg hs.1 hρ.le, (div_le_one hρ).2 hs.2⟩, ?_⟩
    simp only [punctureDisc]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hρ.ne']
    rfl

/-- The radius does not depend on full turns. -/
theorem IsRadialChart.direction_eq (hc : IsRadialChart h c t ε) {q : Puncture d.marks}
    (hT : 0 < (d.around q.1 q.2).length) {m n : ℤ}
    (he : m % (d.around q.1 q.2).length = n % (d.around q.1 q.2).length) :
    direction t q m = direction t q n := by
  obtain ⟨k, hk⟩ := Int.ModEq.dvd he
  obtain rfl : n = m + k * (d.around q.1 q.2).length := by linarith
  rw [direction, direction, hc.angle_add q hT]
  refine (Complex.exp_eq_exp_iff_exists_int.2 ⟨if q.1 then k else -k, ?_⟩).symm
  cases q.1 <;> simp [sideAngle] <;> ring

variable {β : BraidGroup (size d.marks)} {π : Equiv.Perm (Puncture d.marks)}
  {r : Puncture d.marks → ℤ} {F : OnePoint ℂ ≃ₜ OnePoint ℂ} {ψ : Puncture d.marks → ℝ ≃o ℝ}
  {g : C(Unmarked (size d.marks), Unmarked (size d.marks))}
  {η : Path.Homotopic.Quotient (above _) (g (above _))}

/-- **Symmetries move the walls isotopically.**  A ribbon map of a symmetry can be corrected by an
isotopy that keeps the punctures and further points of small discs around them and ends with a map
that keeps the radii along the walls.  Then it carries walls to walls. -/
theorem IsRibbonMap.exists_isotopy (hF : IsRibbonMap t ε β π r F ψ g η)
    (hc : IsRadialChart h c t ε) (hs : IsSymmetry d.around back d.sphere d.strand β π r)
    {M : Set (OnePoint ℂ)} (hM : M.Finite)
    (hMD : ∀ x ∈ M, ∃ (q : Puncture d.marks) (z : ℂ), ‖z‖ ≤ ε / 3 ∧
      x = ((place q + z : ℂ) : OnePoint ℂ))
    (hMt : ∀ (q : Puncture d.marks) (m : ℤ), 0 < (d.around q.1 q.2).length → ∀ ρ ∈ Ioo 0 (ε / 3),
      ((place q + ρ * Complex.exp (sideAngle q.1 (t q m) * Complex.I) : ℂ) : OnePoint ℂ) ∉ M) :
    ∃ H : unitInterval → OnePoint ℂ ≃ₜ OnePoint ℂ,
      Continuous (fun x : unitInterval × OnePoint ℂ => H x.1 x.2) ∧ H 0 = Homeomorph.refl _ ∧
      (∀ s, ∀ x ∈ M, H s x = x) ∧
      (∀ s (q : Puncture d.marks), H s ((place q : ℂ) : OnePoint ℂ) =
        ((place q : ℂ) : OnePoint ℂ)) ∧
      (∀ x, (∀ l, d.sphere.labelAt (c.symm (H 1 (F (c x)))) ≠ some ⟨3, l⟩) ↔
        ∀ l, d.sphere.labelAt x ≠ some ⟨3, l⟩) ∧
      ∀ (q : Puncture d.marks) (m : ℤ), 0 < (d.around q.1 q.2).length →
        let R := (fun ρ : ℝ => ((place q +
          ρ * Complex.exp (sideAngle q.1 (t q m) * Complex.I) : ℂ) : OnePoint ℂ)) '' Icc 0 (ε / 3)
        H 1 '' R = R := by
  have hρ : ε / 3 ∈ Ioc 0 ε := ⟨by linarith [hc.pos], by linarith [hc.pos]⟩
  have hρ' : ε / 3 ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hρ.1, hρ.2.trans hc.le⟩
  obtain ⟨κ, hκ, x, q, m, hx⟩ := exists_isPieceFamily d
  obtain ⟨x', hx'⟩ := hx.exists_symmetry hs
  have hπ (q) := (hs.1 q).1
  have hT (i : κ) (b : Bool) := (hx.isEnd i b).length_pos
  have hT' (i : κ) (b : Bool) := (hx'.isEnd i b).length_pos
  have hfam' := hx'.isRadialFamily hc hρ
  have hfamF := hF.isRadialFamily hπ hT hρ (hx.isRadialFamily hc hρ)
  choose Φ hΦ0 hΦ1 hΦz hΦo using hF.exists_homotopy hc hs hx hx' hρ
  have hD0 (p : Puncture d.marks) : punctureDisc (ε / 3) p 0 = ((place p : ℂ) : OnePoint ℂ) := by
    simp [punctureDisc]
  let M' : Set (OnePoint ℂ) := M ∪ range (fun p : Puncture d.marks => punctureDisc (ε / 3) p 0) ∪
    range fun y : κ × Bool => punctureDisc (ε / 3) (π (q y.1 y.2))
      (direction t (π (q y.1 y.2)) (m y.1 y.2 + r (q y.1 y.2)))
  have hM' : M'.Finite := (hM.union (finite_range _)).union (finite_range _)
  have hD (p : Puncture d.marks) := isOpenEmbedding_punctureDisc hρ.1 p
  have heq {p p' : Puncture d.marks} {z w : ℂ} (hz : ‖z‖ < 3) (hw : ‖w‖ < 3)
      (h : punctureDisc (ε / 3) p z = punctureDisc (ε / 3) p' w) : p = p' ∧ z = w := by
    obtain rfl := eq_of_punctureDisc_eq hρ' hz hw h
    exact ⟨rfl, (hD p).injective h⟩
  have hu (q) (m) := norm_direction (d := d) t q m
  obtain ⟨H, hH, hH0, hfix, harc, hrad⟩ := IsRadialFamily.exists_isotopy hD (M := M')
    (fun p p' hp => disjoint_left.2 (by
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
      exact hp (heq (mem_ball_zero_iff.1 hz) (mem_ball_zero_iff.1 hw) h.symm).1))
    (fun i b => hu _ _) (fun i b j e h₁ h₂ => hx'.unique i b j e h₁
      (hc.emod_eq_of_direction_eq (hT' i b) (by rwa [← h₁] at h₂)))
    (fun i b => .inl (.inr ⟨_, rfl⟩)) (fun i b => .inr ⟨(i, b), rfl⟩) (by
      rintro y ((hy | ⟨p, rfl⟩) | ⟨⟨i, b⟩, rfl⟩)
      · obtain ⟨p, z, hz, rfl⟩ := hMD y hy
        have h₀ : ((ε / 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
        refine mem_iUnion.2 ⟨p, z / (ε / 3 : ℝ), ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
          exact (div_le_one hρ.1).2 hz
        · rw [punctureDisc, mul_div_cancel₀ _ h₀]
      · exact mem_iUnion.2 ⟨p, 0, by simp, rfl⟩
      · exact mem_iUnion.2 ⟨_, _, by simp [hu], rfl⟩)
    (fun i b s h₀ h₁ => by
      have hs : ‖(s : ℂ) * direction t (π (q i b)) (m i b + r (q i b))‖ = s := by
        rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg h₀.le]
      rintro ((hy | ⟨p, hp⟩) | ⟨⟨j, e⟩, hp⟩)
      · refine hMt _ (m i b + r (q i b)) (hT' i b) (ε / 3 * s) ⟨mul_pos hρ.1 h₀,
          mul_lt_of_lt_one_right hρ.1 h₁⟩ ?_
        rw [Complex.ofReal_mul, mul_assoc]
        exact hy
      · have := congrArg norm (heq (by simp) (by rw [hs]; linarith) hp).2
        rw [hs, norm_zero] at this
        linarith
      · have := congrArg norm (heq (by rw [hu]; norm_num) (by rw [hs]; linarith) hp).2
        rw [hs, hu] at this
        linarith)
    Surface.isOfType_onePoint_complex hM' hfamF hfam' (F := fun i y => (Φ i y).1)
    (fun i => continuous_subtype_val.comp (Φ i).continuous)
    (fun i y p hp => (Φ i y).2 (place p) (hp.trans (hD0 p))) hΦ0 hΦ1
    (fun i s => (congrArg Subtype.val (hΦz i s)).trans (hΦ0 i 0))
    (fun i s => (congrArg Subtype.val (hΦo i s)).trans (hΦ0 i 1))
  have hfix' (s) (p : Puncture d.marks) : H s ((place p : ℂ) : OnePoint ℂ) =
      ((place p : ℂ) : OnePoint ℂ) := by
    rw [← hD0]
    exact hfix s _ (.inl (.inr ⟨p, rfl⟩))
  have hrad' (i b) : H 1 '' radius t (ε / 3) (π (q i b)) (m i b + r (q i b)) =
      radius t (ε / 3) (π (q i b)) (m i b + r (q i b)) := hrad i b
  have hrF (i b) : F '' radius t (ε / 3) (q i b) (m i b) =
      radius t (ε / 3) (π (q i b)) (m i b + r (q i b)) := by
    rw [radius, ← range_comp]
    exact congrArg range (funext fun s => hF.apply_disc hπ (hT i b) (m i b) hρ.1.le s.2.1
      ((mul_le_of_le_one_right hρ.1.le s.2.2).trans hρ.2))
  refine ⟨H, hH, hH0, fun s y hy => hfix s y (.inl (.inl hy)), hfix', fun y => ?_,
    fun p n hp => ?_⟩
  · obtain ⟨y, rfl⟩ := c.symm.surjective y
    have hF0 (p : Puncture d.marks) : F ((place p : ℂ) : OnePoint ℂ) =
        ((place (π p) : ℂ) : OnePoint ℂ) := by
      simpa using hF.disc p 0 0 le_rfl hc.pos.le
    rw [hx'.forall_ne_iff hc (Ioc_subset_Icc_self hρ), hx.forall_ne_iff hc (Ioc_subset_Icc_self hρ),
      c.apply_symm_apply, c.apply_symm_apply]
    refine or_congr ⟨fun ⟨p, hp⟩ => ?_, fun ⟨p, hp⟩ => ⟨π p, ?_⟩⟩ (or_congr
      (exists_congr fun i => ?_) (exists_congr fun i => exists_congr fun b => ?_))
    · obtain ⟨p, rfl⟩ := π.surjective p
      rw [← hfix' 1, ← hF0] at hp
      exact ⟨p, F.injective ((H 1).injective hp)⟩
    · rw [hp, hF0, hfix']
    · rw [← mem_range_outerArc _ _ hρ', ← mem_range_outerArc _ _ hρ', ← harc i,
        (H 1).injective.mem_set_image, range_comp' F, F.injective.mem_set_image]
    · rw [← mem_radius hρ.1, ← mem_radius hρ.1, ← hrad' i b, (H 1).injective.mem_set_image,
        ← hrF i b, F.injective.mem_set_image]
  · obtain ⟨i, b, rfl, hm⟩ := hx'.surjective p n hp
    have hR : (fun ρ : ℝ => ((place (π (q i b)) + ρ * Complex.exp (sideAngle (π (q i b)).1
        (t (π (q i b)) n) * Complex.I) : ℂ) : OnePoint ℂ)) '' Icc 0 (ε / 3) =
        radius t (ε / 3) (π (q i b)) (m i b + r (q i b)) := by
      rw [radius, hc.direction_eq hp hm]
      ext y
      rw [← radius, mem_radius hρ.1]
      exact exists_congr fun s => and_congr_right fun _ => eq_comm
    simp only [hR, hrad' i b]

end DefectTQFT.RTDefect
