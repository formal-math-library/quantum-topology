/-
The book outside the lenses as the book cut at a slab of the seam.
-/
import Canon.DGGPR.Proofs.Local.ImageFamily
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.Comparison
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.SlabShift
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LoopCoupon.OffLines
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.JoinFigure
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensFamily
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PushFigure

/-!
# The lenses and a slab of the seam

The lenses of a layout are at the times `[-κ √edge, κ √edge]` about the seam.  An increasing
change of the time next to the seam moves this interval onto a slab `[t₂, margin]` just after the
seam.  The dual graph of the book off the lenses goes to the straight picture cut at the slab with
the strands of the triangles outside the regions, and figures put in the slab at the depths of the
lenses go to the figures in the slab.

## Main definitions

* `FieldTheoryResults.Orbifold.retime`: a change of the time of straight points.
* `FieldTheoryResults.Orbifold.lensTimed`: the slab moved affinely onto the depths of the lenses.
* `FieldTheoryResults.Orbifold.spareStrands`: the strands of the triangles outside the regions.
* `FieldTheoryResults.Orbifold.slabInterior`: a figure without its ribbons at the ends of the slab.

## Main results

* `FieldTheoryResults.Orbifold.exists_seamRetime`: the change of the time as a diffeomorphism of the book.
* `FieldTheoryResults.Orbifold.IsLensFamily.mem_lens_iff`: the strands of the row inside the lenses.
* `FieldTheoryResults.Orbifold.IsLensFamily.exists_diffeomorph_lensSlab`: the diffeomorphism and the figure.
-/

open Set Function Filter Topology RibbonGraphB DGGPR CategoryTheory MonoidalCategory Manifold
open scoped Manifold ContDiff
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (Ordered bookSchedule bookLayering bookFlips bookWord rowTable slots monodromy_bookWord)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightFigure
  straightPoint straightDomain bookChart lane toSpace centroid)
open Canon.HandlebodyProfile (edge)

universe w' v' v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ}

/-- Straight points with the time changed by `q`. -/
def retime (q : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, q p.2.2)

/-- The straight points of the slab moved affinely onto the depths of the lenses. -/
def lensTimed (κ a₁ b₁ : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  retime fun t => κ * √edge * (2 * (t - a₁) / (b₁ - a₁) - 1)

/-- The change of the time is differentiable with the obvious differential. -/
theorem hasFDerivAt_retime {q : ℝ → ℝ} (p : ℝ × ℝ × ℝ) (hq : DifferentiableAt ℝ q p.2.2) :
    DifferentiableAt ℝ (retime q) p ∧
      ∀ v, fderiv ℝ (retime q) p v = (v.1, v.2.1, deriv q p.2.2 * v.2.2) := by
  have h : HasFDerivAt (retime q) ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (deriv q p.2.2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
    hasFDerivAt_fst.prodMk (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.prodMk
        (hq.hasDerivAt.comp_hasFDerivAt p ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt))
  exact ⟨h.differentiableAt, fun v => by simp [h.fderiv]⟩

section Lanes

variable {C : Type u} [Category.{v} C]

/-- The velocity of a strand at rest. -/
theorem deriv_toSpace (z : ℂ) (t : ℝ) :
    deriv (fun s => toSpace z s) t = ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :=
  ((hasDerivAt_const t z.re).prodMk
    ((hasDerivAt_const t z.im).prodMk (hasDerivAt_id t))).deriv

/-- **An increasing change of the time carries a strand at rest** to the one at the changed
times. -/
theorem map_retime_lane {q : ℝ → ℝ} (c : Fin n → ℂ) (T : Ordered (Vertex n)) {I : Set ℝ}
    (hq : ∀ s ∈ I, DifferentiableAt ℝ q s) (hpos : ∀ s ∈ I, 0 < deriv q s) (X : C) :
    Figure.map (retime q) (lane (fun _ => c) T I X) = lane (fun _ => c) T (q '' I) X := by
  refine Prod.ext (Set.ext fun z => ?_) (image_empty _)
  constructor
  · rintro ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
    refine ⟨q s, mem_image_of_mem q hs, a * deriv q s, mul_pos ha (hpos s hs), b, hb,
      e * deriv q s, ?_⟩
    have hv := (hasFDerivAt_retime (toSpace (centroid c T) s) (hq s hs)).2
    simp only [deriv_toSpace, hv, show (toSpace (centroid c T) s).2.2 = s from rfl]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> simp [toSpace] <;> ring
  · rintro ⟨_, ⟨s, hs, rfl⟩, a, ha, b, hb, e, rfl⟩
    have hd := (hpos s hs).ne'
    refine ⟨_, ⟨s, hs, a / deriv q s, div_pos ha (hpos s hs), b, hb, e / deriv q s, rfl⟩, ?_⟩
    have hv := (hasFDerivAt_retime (toSpace (centroid c T) s) (hq s hs)).2
    simp only [deriv_toSpace, hv, show (toSpace (centroid c T) s).2.2 = s from rfl]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> simp [toSpace] <;> field_simp

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]

/-- The part inside a set of a drawn strand is the strand at the times there. -/
theorem figureWithin_image_lane (φ : ℝ × ℝ × ℝ → M) (c : ℝ → Fin n → ℂ) (T : Ordered (Vertex n))
    (I : Set ℝ) (X : C) (U : Set M) :
    figureWithin (Figure.image (𝓡∂ (2 + 1)) φ (lane c T I X)) U =
      Figure.image (𝓡∂ (2 + 1)) φ (lane c T {s ∈ I | φ (toSpace (centroid (c s) T) s) ∈ U} X) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (by
    simp [figureWithin, Figure.image, lane, curveFigureOn])
  · rintro ⟨⟨y, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩, hz⟩
    exact ⟨_, ⟨s, ⟨hs, hz⟩, a, ha, b, hb, e, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
    exact ⟨⟨_, ⟨s, hs.1, a, ha, b, hb, e, rfl⟩, rfl⟩, hs.2⟩

/-- The times of a point of a strand at rest. -/
theorem mem_lane {c : Fin n → ℂ} {T : Ordered (Vertex n)} {I : Set ℝ} {X : C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (lane (fun _ => c) T I X).1) :
    straightPoint z.1 = centroid c T ∧ z.1.2.2 ∈ I := by
  obtain ⟨s, hs, a, -, b, -, e, rfl⟩ := hz
  exact ⟨Complex.ext rfl rfl, hs⟩

/-- The points of strands of the row. -/
theorem mem_rowStrands {I : Set ℝ} {col : Fin (4 * (n + 1)) → C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (rowStrands I col).1) :
    straightPoint z.1 ∈ range (fun i => centroid (slots n) (rowTable n i)) ∧ z.1.2.2 ∈ I := by
  simp only [rowStrands, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
  obtain ⟨i, hi⟩ := hz
  exact ⟨⟨i, (mem_lane hi).1.symm⟩, (mem_lane hi).2⟩

/-- Strands of the row have no coupons. -/
theorem snd_rowStrands (I : Set ℝ) (col : Fin (4 * (n + 1)) → C) :
    (rowStrands I col).2 = ∅ := by
  simp [rowStrands, lane, curveFigureOn, Prod.snd_iSup]

end Lanes

/-- A figure in the slab without its ribbons at the ends. -/
def slabInterior {C : Type u} [Category.{v} C] (a₁ b₁ : ℝ) (F : Figure C) : Figure C :=
  ({z ∈ F.1 | z.1.2.2 ∈ Ioo a₁ b₁}, F.2)

/-- A picture of a turn without its ribbons next to the seam. -/
def awayFromSeam {C : Type u} [Category.{v} C] (D : ℝ) (F : Figure C) : Figure C :=
  ({z ∈ F.1 | z.1.2.2 ∈ Icc D (1 - D)}, F.2)

section Book

variable {ι : Type} {X : Type v'} [TopologicalSpace X] {x₀ : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x₀ ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {γ : C(V.carrier, X)}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d₀ : ReshetikhinTuraev.Component w → G}
  (P : Presentation φ w t d₀ V.orientation γ)

/-- The straight points over the slots at a time next to the seam are in the domain. -/
theorem mem_domain_seam {D : ℝ} (hD : D ≤ 1 / 4)
    (h₀ : ∀ s ≤ D, (bookSchedule w).time s = 0)
    (h₁ : ∀ s, 1 - D ≤ s → (bookSchedule w).time s = (bookWord w).length) {p : ℝ × ℝ × ℝ}
    (hp : straightPoint p ∈ straightDomain (slots n)) (ht : p.2.2 ∈ Ioo (-D) D) :
    straightPoint p ∈
      straightDomain (centres (bookWord w) ((bookSchedule w).time (Int.fract p.2.2))) := by
  have hc : centres (bookWord w) 0 = slots n := funext fun k => Braid.strand_zero _ k
  rcases le_or_gt 0 p.2.2 with h | h
  · rwa [Int.fract_eq_self.2 ⟨h, by linarith [ht.2]⟩, h₀ _ ht.2.le, hc]
  · have e : Int.fract p.2.2 = p.2.2 + 1 := by
      rw [← Int.fract_add_one, Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith⟩]
    rwa [e, h₁ _ (by linarith [ht.1]), Cell.centres_length, Cell.straightDomain_comp, hc]

/-- The straight coordinates are differentiable at a point of the domain. -/
theorem mdifferentiableAt_bookChart {p : ℝ × ℝ × ℝ} (hp : straightPoint p ∈
    straightDomain (centres (bookWord w) ((bookSchedule w).time (Int.fract p.2.2)))) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      (bookChart P.quot (bookWord w) (bookSchedule w).time) p := by
  obtain ⟨-, -, ε, hε, he₀, he₁⟩ := Cell.time_ends (bookSchedule w)
  exact (Cell.isLocalDiffeomorphAt_bookChart P (monodromy_bookWord w) hε he₀ he₁
    (Stages.contDiff_staircase _ _) hp).1.mdifferentiableAt (by simp)

/-- A point of the middle of the turn is no point next to the seam. -/
theorem bookChart_ne_seam {D : ℝ} (hD₀ : 0 < D) (hD : D ≤ 1 / 4)
    (h₀ : ∀ s ≤ D, (bookSchedule w).time s = 0)
    (h₁ : ∀ s, 1 - D ≤ s → (bookSchedule w).time s = (bookWord w).length) {p p' : ℝ × ℝ × ℝ}
    (hp : straightPoint p ∈
      straightDomain (centres (bookWord w) ((bookSchedule w).time (Int.fract p.2.2))))
    (ht : p.2.2 ∈ Icc D (1 - D)) (hp' : straightPoint p' ∈ straightDomain (slots n))
    (ht' : p'.2.2 ∈ Ioo (-D) D) :
    bookChart P.quot (bookWord w) (bookSchedule w).time p ≠
      bookChart P.quot (bookWord w) (bookSchedule w).time p' := by
  intro e
  obtain ⟨-, ef⟩ := eq_of_bookChart_eq P (monodromy_bookWord w) hp
    (mem_domain_seam hD h₀ h₁ hp' ht') e
  rw [Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩] at ef
  rcases le_or_gt 0 p'.2.2 with h | h
  · rw [Int.fract_eq_self.2 ⟨h, by linarith [ht'.2]⟩] at ef
    linarith [ht.1, ht'.2]
  · have e₁ : Int.fract p'.2.2 = p'.2.2 + 1 := by
      rw [← Int.fract_add_one, Int.fract_eq_self.2 ⟨by linarith [ht'.1], by linarith⟩]
    linarith [ht.2, ht'.1]

/-- **An increasing change of the time next to the seam** as a diffeomorphism of the book: near
the straight points over a compact set it changes the time, the points of the middle of the turn
stay, and it moves one interval onto another affinely. -/
theorem exists_seamRetime {D : ℝ} (hD : D ≤ 1 / 4)
    (h₀ : ∀ s ≤ D, (bookSchedule w).time s = 0)
    (h₁ : ∀ s, 1 - D ≤ s → (bookSchedule w).time s = (bookWord w).length)
    {Z : Set ℂ} (hZ : IsCompact Z) (hZd : Z ⊆ straightDomain (slots n)) {a b c d : ℝ}
    (ha : -D < a) (hab : a < b) (hb : b < D) (hc : -D < c) (hcd : c < d) (hd : d < D) :
    ∃ (Ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V.carrier) (q : ℝ → ℝ),
      V.orientation.Preserves V.orientation Ψ ∧ Differentiable ℝ q ∧ (∀ s, 0 < deriv q s) ∧
      q '' Ioo (-D) D = Ioo (-D) D ∧ q '' Ioo a b = Ioo c d ∧
      (∀ s ∈ Icc a b, q s = c + (d - c) / (b - a) * (s - a)) ∧
      (∀ p, straightPoint p ∈ Z → p.2.2 ∈ Ioo (-D) D → ∀ᶠ p' in 𝓝 p,
        Ψ (bookChart P.quot (bookWord w) (bookSchedule w).time p') =
          bookChart P.quot (bookWord w) (bookSchedule w).time (retime q p')) ∧
      ∀ p : ℝ × ℝ × ℝ, straightPoint p ∈
          straightDomain (centres (bookWord w) ((bookSchedule w).time (Int.fract p.2.2))) →
        p.2.2 ∈ Icc D (1 - D) → ∀ᶠ p' in 𝓝 p,
        Ψ (bookChart P.quot (bookWord w) (bookSchedule w).time p') =
          bookChart P.quot (bookWord w) (bookSchedule w).time p' := by
  have hD₀ : 0 < D := by linarith
  have hW := monodromy_bookWord w
  have hs : centres (bookWord w) 0 = slots n := funext fun k => Braid.strand_zero _ k
  have hU : IsOpen (straightDomain (centres (bookWord w) 0)) := isOpen_iff_eventually.2 fun z hz =>
    Cell.eventually_mem_straightDomain (c := fun _ => centres (bookWord w) 0) continuousAt_const
      continuousAt_id hz
  obtain ⟨T, hT, hTab⟩ := exists_isSupportedFamily_affine ha hab hb hc hcd hd
  obtain ⟨Θ, Ψ, hΘ, hsp, -, hnear, hΨo, hΨ, hfix⟩ :=
    exists_slabMove P hW hD₀ h₀ h₁ (Stages.contDiff_staircase _ _) hD hU subset_rfl hZ
      (hs.symm ▸ hZd) hT
  have hq : ContDiff ℝ ∞ (T 1) := hT.contDiff 1
  have hmono : StrictMono (T 1) := by
    rcases hq.continuous.strictMono_of_inj (hT.bijective 1).1 with h | h
    · exact h
    · have h1 := h (show D + 1 < D + 2 by linarith)
      rw [hT.eq_of_notMem 1 fun hh => by linarith [hh.2],
        hT.eq_of_notMem 1 fun hh => by linarith [hh.2]] at h1
      linarith
  have hdiff : Differentiable ℝ (T 1) := hq.differentiable (by simp)
  have hpos : ∀ s, 0 < deriv (T 1) s := fun s => by
    obtain ⟨T', hT', hinv⟩ := hT.exists_inverse
    have hd' := ((hT'.contDiff 1).differentiable (by simp) (T 1 s)).hasDerivAt
    have h := hd'.comp s (hdiff s).hasDerivAt
    rw [show T' 1 ∘ T 1 = id from funext fun r => (hinv 1 r).1] at h
    have e := h.unique (hasDerivAt_id s)
    rcases (hmono.monotone.deriv_nonneg (x := s)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at e
      exact absurd e zero_ne_one
  have hab' : ∀ s ∈ Icc a b, T 1 s = c + (d - c) / (b - a) * (s - a) := fun s hs' =>
    (eventually_nhdsSet_iff_forall.1 hTab s hs').self_of_nhds
  have hIoo : T 1 '' Ioo a b = Ioo c d := by
    have e₁ : T 1 a = c := by simp [hab' a (left_mem_Icc.2 hab.le)]
    have e₂ : T 1 b = d := by
      rw [hab' b (right_mem_Icc.2 hab.le), div_mul_cancel₀ _ (sub_pos.2 hab).ne']
      ring
    ext y
    constructor
    · rintro ⟨s, hs', rfl⟩
      exact ⟨e₁ ▸ hmono hs'.1, e₂ ▸ hmono hs'.2⟩
    · intro hy
      obtain ⟨s, rfl⟩ := (hT.bijective 1).2 y
      exact ⟨s, ⟨hmono.lt_iff_lt.1 (e₁.trans_lt hy.1), hmono.lt_iff_lt.1 (hy.2.trans_eq e₂.symm)⟩,
        rfl⟩
  refine ⟨Ψ, T 1, hΨo, hdiff, hpos, Subset.antisymm (hT.mapsTo 1).image_subset fun y hy => ?_,
    hIoo, hab', fun p hp ht => ?_, fun p hp ht => ?_⟩
  · obtain ⟨s, rfl⟩ := (hT.bijective 1).2 y
    refine ⟨s, by_contra fun hs' => ?_, rfl⟩
    rw [hT.eq_of_notMem 1 hs'] at hy
    exact hs' hy
  · have hc₁ : ContinuousAt straightPoint p :=
      (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousAt
    have hc₂ : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.2) p := by fun_prop
    filter_upwards [hc₁.eventually (hU.eventually_mem (hs.symm ▸ hZd hp)),
      hc₁.eventually (eventually_nhdsSet_iff_forall.1 hnear _ hp),
      hc₂.eventually (isOpen_Ioo.eventually_mem ht)] with p' hzU hzn ht'
    rw [hΨ p' ⟨hzU, ht'⟩]
    congr 1
    obtain ⟨e₁, e₂⟩ := Complex.ext_iff.1 (hsp p')
    exact Prod.ext e₁ (Prod.ext e₂ (hzn p' rfl))
  · set χ := bookChart P.quot (bookWord w) (bookSchedule w).time
    obtain ⟨-, -, -, K, hK, hKO, hKid⟩ := id hΘ
    have hKc : ∀ p' ∈ K, straightPoint p' ∈ straightDomain (slots n) ∧ p'.2.2 ∈ Ioo (-D) D :=
      fun p' hp' => ⟨hs ▸ (hKO hp').1, (hKO hp').2⟩
    have hKi : IsClosed (χ '' K) := (hK.image_of_continuousOn fun p' hp' =>
      (mdifferentiableAt_bookChart P (mem_domain_seam hD h₀ h₁ (hKc p' hp').1
        (hKc p' hp').2)).continuousAt.continuousWithinAt).isClosed
    have hpK : χ p ∉ χ '' K := by
      rintro ⟨p', hp', e⟩
      exact bookChart_ne_seam P hD₀ hD h₀ h₁ hp ht (hKc p' hp').1 (hKc p' hp').2 e.symm
    filter_upwards [(mdifferentiableAt_bookChart P hp).continuousAt.eventually
      (hKi.isOpen_compl.eventually_mem hpK)] with p' hp'
    by_cases hO : χ p' ∈ χ '' {p | straightPoint p ∈ straightDomain (centres (bookWord w) 0) ∧
        p.2.2 ∈ Ioo (-D) D}
    · obtain ⟨p'', hp'', e⟩ := hO
      have hnK : p'' ∉ K := fun h => hp' ⟨p'', h, e⟩
      rw [← e, hΨ p'' hp'', hKid 1 p'' hnK]
    · exact hfix _ hO

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

omit [MonoidalCategory C] in
/-- **A change of the time near a figure** carries its drawing to that of the changed figure. -/
theorem map_image_retime {Ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V.carrier} {q : ℝ → ℝ}
    (F : Figure C) (hq : Differentiable ℝ q)
    (h₁ : ∀ z ∈ F.1, straightPoint z.1 ∈
        straightDomain (centres (bookWord w) ((bookSchedule w).time (Int.fract z.1.2.2))) ∧
      straightPoint z.1 ∈ straightDomain
        (centres (bookWord w) ((bookSchedule w).time (Int.fract (q z.1.2.2)))) ∧
      ∀ᶠ p in 𝓝 z.1, Ψ (bookChart P.quot (bookWord w) (bookSchedule w).time p) =
        bookChart P.quot (bookWord w) (bookSchedule w).time (retime q p))
    (h₂ : ∀ r ∈ F.2, ∀ e, Ψ (bookChart P.quot (bookWord w) (bookSchedule w).time (r.1 e)) =
      bookChart P.quot (bookWord w) (bookSchedule w).time (retime q (r.1 e))) :
    BordismFigure.map Ψ (Figure.image (𝓡∂ (2 + 1))
        (bookChart P.quot (bookWord w) (bookSchedule w).time) F) =
      Figure.image (𝓡∂ (2 + 1)) (bookChart P.quot (bookWord w) (bookSchedule w).time)
        (Figure.map (retime q) F) := by
  rw [Spanning.map_figureImage _ _ _ (fun z hz => mdifferentiableAt_bookChart P (h₁ z hz).1)
      (fun z _ => Ψ.mdifferentiable (by simp) _)]
  have e₁ := Cell.image_congr_germ (F := F)
    (φ := Ψ ∘ bookChart P.quot (bookWord w) (bookSchedule w).time)
    (ψ := bookChart P.quot (bookWord w) (bookSchedule w).time ∘ retime q)
    (fun z hz => (h₁ z hz).2.2) fun r hr => funext fun x => by
      simp only [comp_apply, h₂ r hr x]
  have e₂ := image_figureMap (bookChart P.quot (bookWord w) (bookSchedule w).time) (retime q) F
    fun z hz => ⟨mdifferentiableAt_bookChart P
      (show straightPoint (retime q z.1) ∈ straightDomain (centres (bookWord w)
        ((bookSchedule w).time (Int.fract (retime q z.1).2.2))) from (h₁ z hz).2.1),
      (hasFDerivAt_retime z.1 (hq _)).1⟩
  exact e₁.trans e₂.symm

omit [MonoidalCategory C] in
/-- **The straight picture cut at a slab after the seam**: the middle of the turn and the strands
of the row at the other times next to the seam. -/
theorem image_cutSlab_eq {sh : BookShears w} {slack : ℝ} (Ch : BookChoices sh slack)
    {D : ℝ} (hD₀ : 0 < D) (hD : D ≤ 1 / 4)
    (hDF : (bookFlips w).length * D + MoveBall.rate ≤ 1 / 2)
    (h₀ : ∀ s ≤ D, (bookSchedule w).time s = 0)
    (h₁ : ∀ s, 1 - D ≤ s → (bookSchedule w).time s = (bookWord w).length)
    {obj : Fin (bookFlips w).length → Fin 4 → C} {coupon : Fin (bookFlips w).length → Arrow C}
    {col : ℕ → Fin (4 * (n + 1)) → C}
    (hcol : ∀ i, col (bookFlips w).length i = col 0 (Stages.wordIndex (bookWord w) i))
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ D) :
    Figure.image (𝓡∂ (2 + 1)) (bookChart P.quot (bookWord w) (bookSchedule w).time)
        (cutSlab a b (straightFigure (centres (bookWord w) ∘ (bookSchedule w).time) (rowTable n)
          (bookFlips w) Ch.straighten obj coupon col)) =
      Figure.image (𝓡∂ (2 + 1)) (bookChart P.quot (bookWord w) (bookSchedule w).time)
          (awayFromSeam D (straightFigure (centres (bookWord w) ∘ (bookSchedule w).time)
            (rowTable n) (bookFlips w) Ch.straighten obj coupon col)) ⊔
        Figure.image (𝓡∂ (2 + 1)) (bookChart P.quot (bookWord w) (bookSchedule w).time)
          (rowStrands (Ioo (-D) D \ Ioo a b) (col 0)) := by
  set χ := bookChart P.quot (bookWord w) (bookSchedule w).time with hχ
  set T := straightFigure (centres (bookWord w) ∘ (bookSchedule w).time) (rowTable n)
    (bookFlips w) Ch.straighten obj coupon col with hT
  clear_value T
  have hW := monodromy_bookWord w
  have hs : centres (bookWord w) 0 = slots n := funext fun k => Braid.strand_zero _ k
  have hmem : ∀ z ∈ T.1, z.1.2.2 ∈ Icc (0 : ℝ) 1 := fun z hz =>
    (Cell.straightSupport_mem (bookSchedule w) Ch.straightening (Cell.quot_one P hW)
      (Cell.bookFlips_pos w) _ (Cell.fst_straightFigure_mem _ obj coupon col z (hT ▸ hz))).1
  have hstart := fst_straightFigure_start Ch (I := Ico 0 D \ Ioo a b)
    (fun s hs' => Ico_subset_Icc_self hs'.1) hDF (fun s hs' => by
      filter_upwards [Iio_mem_nhds hs'.1.2] with u hu
      simp only [comp_apply, h₀ u (le_of_lt hu), hs]) obj coupon col
  have hend := fst_straightFigure_end Ch (I := Ioc (1 - D) 1) Ioc_subset_Icc_self
    (by simpa using hDF) (fun s hs' => by
      filter_upwards [Ioi_mem_nhds hs'.1] with u hu
      simp only [comp_apply, h₁ u (le_of_lt hu), Cell.centres_length, hs]) obj coupon hcol
  -- the strands before the seam are those before the end of the turn, a turn earlier
  have hshift : Figure.image (𝓡∂ (2 + 1)) χ (rowStrands (Ioc (1 - D) 1) (col 0)) =
      Figure.image (𝓡∂ (2 + 1)) χ (rowStrands (Ioc (-D) 0) (col 0)) := by
    simp only [rowStrands, image_iSup]
    refine iSup_congr fun i => ?_
    have hdeq : ∀ s, deriv (fun u : ℝ => u + 1) s = 1 := fun s => by simp
    rw [show Ioc (1 - D) 1 = (fun u : ℝ => u + 1) '' Ioc (-D) 0 by
        rw [image_add_const_Ioc]; congr 1 <;> ring,
      ← map_retime_lane (slots n) _ (fun s _ => by fun_prop) (fun s _ => by simp [hdeq]),
      image_figureMap]
    · refine congrArg (Figure.image (𝓡∂ (2 + 1)) · _) (funext fun p => ?_)
      exact Cell.bookChart_congr P.quot rfl (Int.fract_add_one p.2.2)
    · intro z hz
      refine ⟨mdifferentiableAt_bookChart P ?_, (hasFDerivAt_retime _ (by fun_prop)).1⟩
      obtain ⟨e, ht⟩ := mem_lane hz
      show straightPoint z.1 ∈
        straightDomain (centres (bookWord w) ((bookSchedule w).time (Int.fract (z.1.2.2 + 1))))
      rw [Int.fract_add_one]
      exact mem_domain_seam hD h₀ h₁
        (e ▸ Cell.centroid_mem_straightDomain (Stages.isStage_rowTable n) i)
        ⟨ht.1, ht.2.trans_lt hD₀⟩
  have hsplit : cutSlab a b T = awayFromSeam D T ⊔
      (rowStrands (Ico 0 D \ Ioo a b) (col 0) ⊔ rowStrands (Ioc (1 - D) 1) (col 0)) := by
    refine Prod.ext ?_ (show T.2 = T.2 ⊔ (_ ⊔ _) by simp [snd_rowStrands])
    rw [Prod.fst_sup, Prod.fst_sup, ← hstart, ← hend]
    ext z
    simp only [cutSlab, awayFromSeam, sup_eq_union, mem_union, mem_ofPred_eq, Set.mem_sdiff, ← hT]
    constructor
    · rintro ⟨hz, ht⟩
      obtain ⟨t₀, t₁⟩ := hmem z hz
      rcases lt_or_ge z.1.2.2 D with h | h
      · exact Or.inr (Or.inl ⟨hz, ⟨t₀, h⟩, ht⟩)
      rcases le_or_gt z.1.2.2 (1 - D) with h' | h'
      · exact Or.inl ⟨hz, h, h'⟩
      · exact Or.inr (Or.inr ⟨hz, h', t₁⟩)
    · rintro (⟨hz, ht⟩ | ⟨hz, -, ht⟩ | ⟨hz, ht⟩)
      · exact ⟨hz, fun h => by linarith [ht.1, h.2]⟩
      · exact ⟨hz, ht⟩
      · exact ⟨hz, fun h => by linarith [ht.1, h.2]⟩
  rw [hsplit, image_sup, image_sup, hshift, ← image_sup]
  congr 2
  have hI : Ioo (-D) D \ Ioo a b = Ico 0 D \ Ioo a b ∪ Ioc (-D) 0 := by
    ext s
    simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_Ico, mem_Ioc]
    constructor
    · rintro ⟨⟨l, r⟩, h⟩
      rcases le_or_gt s 0 with h' | h'
      · exact Or.inr ⟨l, h'⟩
      · exact Or.inl ⟨⟨h'.le, r⟩, h⟩
    · rintro (⟨⟨l, r⟩, h⟩ | ⟨l, r⟩)
      · exact ⟨⟨by linarith, r⟩, h⟩
      · exact ⟨⟨l, by linarith⟩, fun h => by linarith [h.1]⟩
  simp only [rowStrands, hI, lane, curveFigureOn_union, iSup_sup_eq]

end Book

variable {ι : Type} {X : Type v'} [TopologicalSpace X] {x₀ : X}
  {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x₀ ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {γ : C(V.carrier, X)}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d₀ : ReshetikhinTuraev.Component w → G}
  {g a : ι → ℕ} {δ : ∀ j, RegionIndex (g j) → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {K : ι → ℝ × ℝ × ℝ → ℂ} {P : Presentation φ w t d₀ V.orientation γ}
  {hL : IsRegionLayout w g a} {b κ : ℝ} {ρ : C(page n, ℝ)}
  {Φ : ∀ j, C(closedRounded (g j), V.carrier)}
  {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The strands of the triangles of the row outside the regions. -/
def spareStrands (hL : IsRegionLayout w g a) (I : Set ℝ) (col : Fin (4 * (n + 1)) → C) :
    Figure C :=
  ⨆ i : {i // ∀ j, i ∉ range (regionTri (hL.le j))},
    lane (fun _ => slots n) (rowTable n i.1) I (col i.1)

/-- The weights of the middle of a triangle. -/
theorem barycenter_triangle_apply (l : Fin 3) :
    (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) l = 3⁻¹ := by
  show (Fintype.card (Fin 3) : ℝ)⁻¹ = 3⁻¹
  simp

/-- The centroid of a triangle of the row is its middle point. -/
theorem centroid_eq_rowPoint (i : Fin (4 * (n + 1))) :
    centroid (slots n) (rowTable n i) = rowPoint i stdSimplex.barycenter := by
  simp [centroid, rowPoint, point, Finset.smul_sum, barycenter_triangle_apply]

/-- **The strands of the row inside the lenses**: those of the regions at the times less than the
depth of their middles. -/
theorem IsLensFamily.mem_lens_iff (hΦ : IsLensFamily P hL δ K b κ ρ Φ) {D : ℝ} (hD : D ≤ 1 / 4)
    (h₀ : ∀ s ≤ D, (bookSchedule w).time s = 0)
    (h₁ : ∀ s, 1 - D ≤ s → (bookSchedule w).time s = (bookWord w).length)
    (hκD : κ * √edge ≤ D) (i : Fin (4 * (n + 1))) {s : ℝ} (hs : s ∈ Ioo (-D) D) :
    bookChart P.quot (bookWord w) (bookSchedule w).time
        (toSpace (centroid (slots n) (rowTable n i)) s) ∈
      (⋃ j, Φ j '' {y | y.1 ∈ openRounded (g j)}) ↔
    (∃ j, i ∈ range (regionTri (hL.le j))) ∧ s ∈ Ioo (-(κ * √edge)) (κ * √edge) := by
  have hD₀ : 0 < D := by linarith [hs.1, hs.2]
  have hc : centres (bookWord w) 0 = slots n := funext fun k => Braid.strand_zero _ k
  have hκ := hΦ.depth_pos
  have hinj := injOn_bookChart_seam P (monodromy_bookWord w) hD₀ h₀ h₁ hD
  have hpos : ∀ l, (0 : ℝ) < (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) l := fun l => by
    simp [barycenter_triangle_apply]
  have hmid : ∀ j x, planeProfile (g j) (δ j x stdSimplex.barycenter) = edge := fun j x =>
    ((hΦ.isPattern j).flat x).self_of_nhds
  have hdom : centroid (slots n) (rowTable n i) ∈ straightDomain (slots n) :=
    Cell.centroid_mem_straightDomain (Stages.isStage_rowTable n) i
  constructor
  · intro hmem
    obtain ⟨j, y, hy, e⟩ := mem_iUnion.1 hmem
    obtain ⟨x, q, ex, hlt, hin⟩ := hΦ.exists_of_mem_openRounded hy
    rw [hΦ.apply_inside j y hy] at e
    have hzlt : |κ * y.1.2.2| < κ * √edge := by
      rw [abs_mul, abs_of_pos hκ]
      refine mul_lt_mul_of_pos_left ?_ hκ
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _)
        (hlt.trans_le (Canon.HandlebodyProfile.profile_le_edge _ _))
    obtain ⟨z₁, z₂⟩ := abs_lt.1 hzlt
    have hp : toSpace (K j y.1) (-(κ * y.1.2.2)) =
        toSpace (centroid (slots n) (rowTable n i)) s := by
      refine hinj ⟨?_, ?_⟩ ⟨?_, hs⟩ e
      · rw [hc, show straightPoint (toSpace (K j y.1) (-(κ * y.1.2.2))) = K j y.1 from
          Complex.ext rfl rfl, ← ex, regionPoint_eq_rowPoint]
        exact hin.2
      · exact ⟨by simp [toSpace]; linarith, by simp [toSpace]; linarith⟩
      · rw [hc]
        exact hdom
    simp only [toSpace, Prod.mk.injEq] at hp
    have hpt : rowPoint i stdSimplex.barycenter = rowPoint (regionTri (hL.le j) x) q := by
      rw [← centroid_eq_rowPoint, ← regionPoint_eq_rowPoint, ex]
      exact (Complex.ext hp.1 hp.2.1).symm
    refine ⟨⟨j, x, ((eq_of_rowPoint_eq w hpos hpt).1).symm⟩, ?_, ?_⟩ <;> linarith [hp.2.2]
  · rintro ⟨⟨j, x, rfl⟩, h₂, h₃⟩
    have hz : (-(s / κ)) ^ 2 < planeProfile (g j) (δ j x stdSimplex.barycenter) := by
      rw [hmid, neg_sq]
      have h : |s / κ| < √edge := by
        rw [abs_div, abs_of_pos hκ, div_lt_iff₀ hκ, abs_lt]
        constructor <;> linarith
      have h' := mul_self_lt_mul_self (abs_nonneg _) h
      have he : (0 : ℝ) ≤ edge := (hmid j x) ▸ ((hΦ.isPattern j).pos x _ hpos).le
      rw [abs_mul_abs_self, Real.mul_self_sqrt he] at h'
      rwa [sq]
    obtain ⟨y, hy, e⟩ := (Set.ext_iff.1 (hΦ.isChart j).image_inside
      (regionPoint (hL.le j) x stdSimplex.barycenter, -(s / κ))).2 ⟨x, _, rfl, hz⟩
    simp only [Prod.mk.injEq] at e
    have hy' : y ∈ closedRounded (g j) := le_of_lt (show y.2.2 ^ 2 < _ from hy)
    refine mem_iUnion.2 ⟨j, ⟨y, hy'⟩, hy, ?_⟩
    rw [hΦ.apply_inside j ⟨y, hy'⟩ hy]
    simp only [e.1, e.2, regionPoint_eq_rowPoint, centroid_eq_rowPoint]
    congr 2
    field_simp

/-- A point of a lens is next to the seam, over the row. -/
theorem IsLensFamily.exists_seam_point (hΦ : IsLensFamily P hL δ K b κ ρ Φ) {y : V.carrier}
    (hy : y ∈ ⋃ j, Φ j '' {y | y.1 ∈ openRounded (g j)}) :
    ∃ p, straightPoint p ∈ straightDomain (slots n) ∧ |p.2.2| ≤ κ * √edge ∧
      bookChart P.quot (bookWord w) (bookSchedule w).time p = y := by
  obtain ⟨j, y', hy', rfl⟩ := mem_iUnion.1 hy
  obtain ⟨x, q, ex, hlt, hin⟩ := hΦ.exists_of_mem_openRounded hy'
  refine ⟨_, ?_, ?_, (hΦ.apply_inside j y' hy').symm⟩
  · rw [show straightPoint (toSpace (K j y'.1) (-(κ * y'.1.2.2))) = K j y'.1 from
      Complex.ext rfl rfl, ← ex, regionPoint_eq_rowPoint]
    exact hin.2
  · show |-(κ * y'.1.2.2)| ≤ _
    rw [abs_neg, abs_mul, abs_of_pos hΦ.depth_pos, ← Real.sqrt_sq_eq_abs]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (hlt.le.trans (Canon.HandlebodyProfile.profile_le_edge _ _))) hΦ.depth_pos.le

/-- **The book outside the lenses moved to a slab of the seam**: one diffeomorphism carries the
dual graph of the book off the lenses, with figures of the slab put at the depths of the lenses,
to the straight picture cut at the slab with the spare strands and these figures. -/
theorem IsLensFamily.exists_diffeomorph_lensSlab [Finite ι] (hΦ : IsLensFamily P hL δ K b κ ρ Φ)
    {c : ℝ} (hcF : ((bookFlips w).length : ℝ) * c + MoveBall.rate ≤ 1 / 2)
    (hκc : κ * √edge < c) (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅)
    {sh : BookShears w} {slack : ℝ} {Ch : BookChoices sh slack} (E : BookScene Ch) {t₂ : ℝ}
    (ht₂ : t₂ ∈ Ioo 0 E.margin)
    {Cs : Fin (bookLayering w).flips → Set (page n)} {hts : ℕ → page n → ℝ}
    {hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs hts}
    {e : V.carrier ≃ₜ V.carrier}
    {he : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}
    {τ : Fin (bookFlips w).length × Fin 4 → ℝ × ℝ × ℝ → ℝ}
    {r : Fin (bookFlips w).length × Fin 4 → ℝ}
    (hT : ((bookLayering w).withHeights hh).IsTimed P.isBookMap_bookMap Ch.straighten e τ r)
    (hr : ∀ x, r x < Ch.depth x.1) (D : ((P.system hh hB).map e he).DualData C)
    (F : ι → Figure C) {K' : ι → Set (ℝ × ℝ × ℝ)}
    (hK' : ∀ i, IsCompact (K' i) ∧ LiesIn (F i) (K' i) ∧
      ∀ p ∈ K' i, straightPoint p ∈ straightDomain (slots n) ∧ p.2.2 ∈ Icc t₂ E.margin)
    (hends : ∀ i, ∀ z ∈ (F i).1, z.1.2.2 ∈ Ioo t₂ E.margin ∨ z ∈ (rowStrands {t₂, E.margin}
      (((bookLayering w).withHeights hh).colour (fun x => D.obj x) 0)).1) :
    ∃ Θ : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V.carrier,
      V.orientation.Preserves V.orientation Θ ∧
      BordismFigure.map Θ
          (figureWithin D.innerFigure (⋃ i, Φ i '' {y | y.1 ∈ openRounded (g i)})ᶜ ⊔
            ⨆ i, Figure.image (𝓡∂ (2 + 1))
              (bookChart P.quot (bookWord w) (bookSchedule w).time ∘ lensTimed κ t₂ E.margin)
              (slabInterior t₂ E.margin (F i))) =
        Figure.image (𝓡∂ (2 + 1)) (bookChart P.quot (bookWord w) (bookSchedule w).time)
          (cutSlab t₂ E.margin (straightFigure (centres (bookWord w) ∘ (bookSchedule w).time)
              (rowTable n) (bookFlips w) Ch.straighten (fun m j => D.obj (m, j))
              (fun m => Arrow.mk (D.coupon m))
              (((bookLayering w).withHeights hh).colour fun x => D.obj x)) ⊔
            (spareStrands hL (Icc t₂ E.margin)
                (((bookLayering w).withHeights hh).colour (fun x => D.obj x) 0) ⊔
              ⨆ i, F i)) := by
  classical
  set χ := bookChart P.quot (bookWord w) (bookSchedule w).time with hχ
  set col := ((bookLayering w).withHeights hh).colour fun x => D.obj x with hcol
  set obj := fun m j => D.obj (m, j)
  set coupon := fun m => Arrow.mk (D.coupon m)
  set T := straightFigure (centres (bookWord w) ∘ (bookSchedule w).time) (rowTable n)
    (bookFlips w) Ch.straighten obj coupon col with hTdef
  set U := ⋃ i, Φ i '' {y | y.1 ∈ openRounded (g i)} with hUdef
  set B := κ * √edge with hBdef
  have hW := monodromy_bookWord w
  have hF1 : (1 : ℝ) ≤ (bookFlips w).length := by exact_mod_cast Cell.bookFlips_pos w
  have hedge : (0 : ℝ) ≤ B := mul_nonneg hΦ.depth_pos.le (Real.sqrt_nonneg _)
  have hB0 : 0 < B := mul_pos hΦ.depth_pos (Real.sqrt_pos.2
    Canon.HandlebodyProfile.edge_pos)
  -- the room next to the seam
  set S := Stages.timeScale (bookFlips w).length
  have hS : S = (bookFlips w).length := max_eq_left hF1
  set R := min (max b (1 / 10 / S)) ((1 / 2 - MoveBall.rate) / (bookFlips w).length) with hR
  have hrate : MoveBall.rate = 1 / 50 := rfl
  have hmR : E.margin < R := by
    have hs' := (le_div_iff₀ (by positivity)).1 E.seamTime_le
    refine lt_min (lt_max_of_lt_right ?_) ?_
    · rw [lt_div_iff₀ (by rw [hS]; linarith), hS]
      nlinarith [E.margin_lt]
    · rw [lt_div_iff₀ (by linarith), hrate]
      nlinarith [E.margin_lt]
  have hBR : B < R := by
    refine lt_min (lt_max_of_lt_left hΦ.depth_lt) (hκc.trans_le ?_)
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hR4 : R ≤ 1 / 4 := by
    refine (min_le_left _ _).trans (max_le hΦ.margin_le ?_)
    rw [hS, div_le_iff₀ (by linarith)]
    linarith
  have hRF : (bookFlips w).length * R + MoveBall.rate ≤ 1 / 2 := by
    have := (le_div_iff₀ (show (0 : ℝ) < (bookFlips w).length by linarith)).1
      (min_le_right (max b (1 / 10 / S)) ((1 / 2 - MoveBall.rate) / (bookFlips w).length))
    rw [← hR] at this
    linarith
  have hS0 : 0 < S := by rw [hS]; linarith
  have h₀ : ∀ s ≤ R, (bookSchedule w).time s = 0 := fun s hs => by
    rcases le_max_iff.1 (hs.trans (min_le_left _ _)) with h | h
    · exact hΦ.time_start s h
    · refine (Stages.staircase_of_le ?_).trans (bookSchedule w).depth_zero
      rw [le_div_iff₀ hS0] at h
      linarith
  have h₁ : ∀ s, 1 - R ≤ s → (bookSchedule w).time s = (bookWord w).length := fun s hs => by
    rcases le_max_iff.1 (show 1 - s ≤ max b (1 / 10 / S) by
      linarith [min_le_left (max b (1 / 10 / S))
        ((1 / 2 - MoveBall.rate) / (bookFlips w).length)]) with h | h
    · exact hΦ.time_end s (by linarith)
    · refine (Stages.staircase_of_ge ?_).trans (bookSchedule w).depth_last
      rw [le_div_iff₀ hS0] at h
      linarith
  have hR0 : 0 < R := by linarith
  -- the compact part of the page
  let Z : Set ℂ := range (fun i => centroid (slots n) (rowTable n i)) ∪
    ⋃ i, straightPoint '' K' i
  have hspc : Continuous straightPoint :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hZ : IsCompact Z := (finite_range _).isCompact.union
    (isCompact_iUnion fun i => (hK' i).1.image hspc)
  have hcen : ∀ i, centroid (slots n) (rowTable n i) ∈ straightDomain (slots n) :=
    fun i => Cell.centroid_mem_straightDomain (Stages.isStage_rowTable n) i
  have hZd : Z ⊆ straightDomain (slots n) := by
    rintro _ (⟨i, rfl⟩ | hz)
    · exact hcen i
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hz
      exact ((hK' i).2.2 p hp).1
  obtain ⟨Ψ, q, hΨ, hq, hqd, hqR, hqB, hqlin, hnear, hfar⟩ :=
    exists_seamRetime P hR4 h₀ h₁ hZ hZd (a := -B) (b := B) (c := t₂) (d := E.margin)
      (by linarith) (by linarith) hBR (by linarith [ht₂.1]) ht₂.2 hmR
  refine ⟨Ψ, hΨ, ?_⟩
  have hqmem : ∀ {s}, s ∈ Ioo (-R) R → q s ∈ Ioo (-R) R := fun hs => hqR ▸ mem_image_of_mem q hs
  have hcolend : ∀ i, col (bookFlips w).length i = col 0 (Stages.wordIndex (bookWord w) i) :=
    fun i => ((bookLayering w).withHeights hh).colour_flips _ i
  -- the straight picture of the book
  have hT' : D.innerFigure = Figure.image (𝓡∂ (2 + 1)) χ (awayFromSeam R T) ⊔
      Figure.image (𝓡∂ (2 + 1)) χ (rowStrands (Ioo (-R) R) (col 0)) := by
    rw [P.innerFigure_system_map hB Ch.straightening hh hT hr D]
    have e := image_cutSlab_eq P Ch hR0 hR4 hRF h₀ h₁ (obj := obj) (coupon := coupon) hcolend
      (a := 0) (b := 0) le_rfl hR0.le
    simp only [cutSlab, Ioo_self, Set.mem_empty_iff_false, not_false_eq_true, and_true,
      ofPred_mem_eq, Set.sdiff_empty] at e
    exact e
  have hmidmem : ∀ p ∈ Cell.straightSupport (bookSchedule w) Ch.straighten,
      straightPoint p ∈
        straightDomain (centres (bookWord w) ((bookSchedule w).time (Int.fract p.2.2))) := by
    intro p hp
    obtain ⟨ht, hd⟩ := Cell.straightSupport_mem (bookSchedule w) Ch.straightening
      (Cell.quot_one P hW) (Cell.bookFlips_pos w) p hp
    rwa [Cell.straightDomain_fract (bookSchedule w) ht]
  have hmid₁ : ∀ z ∈ (awayFromSeam R T).1, straightPoint z.1 ∈
      straightDomain (centres (bookWord w) ((bookSchedule w).time (Int.fract z.1.2.2))) :=
    fun z hz => hmidmem _ (Cell.fst_straightFigure_mem _ obj coupon col z hz.1)
  have hmid₂ : ∀ z ∈ (awayFromSeam R T).2, ∀ x, straightPoint (z.1 x) ∈
      straightDomain (centres (bookWord w) ((bookSchedule w).time (Int.fract (z.1 x).2.2))) ∧
      (z.1 x).2.2 ∈ Icc R (1 - R) := by
    intro z hz x
    refine ⟨hmidmem _ (Cell.snd_straightFigure_mem _ obj coupon col z hz x), ?_⟩
    change z ∈ T.2 at hz
    simp only [hTdef, straightFigure, lane, curveFigureOn, Prod.snd_sup, Prod.snd_iSup,
      sup_eq_union, iSup_eq_iUnion, mem_union, mem_iUnion, mem_empty_iff_false, exists_false,
      or_false] at hz
    obtain ⟨k, y, hy, rfl⟩ := hz
    obtain rfl : y = _ := hy
    obtain ⟨u₁, u₂⟩ := spider_time_bounds (C := Ch)
      ((centres (bookWord w) ∘ (bookSchedule w).time) (((k.1 : ℝ) + 1 / 2) / (bookFlips w).length))
      k (p := DualModel.square (x.1.1, if (bookFlips w)[k.1].positive then x.1.2 else 1 - x.1.2))
      fun i => (DualModel.square_mem_openTetrahedron (by
        obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := x.2
        refine ⟨⟨h₁, h₂⟩, ?_⟩
        dsimp only
        split <;> constructor <;> linarith) i).le
    constructor
    · refine le_of_lt (lt_of_mul_lt_mul_left (a := ((bookFlips w).length : ℝ)) ?_ (by linarith))
      exact lt_of_le_of_lt (by linarith) u₁
    · refine le_of_lt (lt_of_mul_lt_mul_left (a := ((bookFlips w).length : ℝ)) ?_ (by linarith))
      exact lt_of_lt_of_le u₂ (by linarith)
  have hoff : ∀ p : ℝ × ℝ × ℝ, straightPoint p ∈
      straightDomain (centres (bookWord w) ((bookSchedule w).time (Int.fract p.2.2))) →
      p.2.2 ∈ Icc R (1 - R) → χ p ∉ U := fun p hp ht hmem => by
    obtain ⟨p', hp', ht', e⟩ := hΦ.exists_seam_point hmem
    obtain ⟨l, u⟩ := abs_le.1 ht'
    exact bookChart_ne_seam P hR0 hR4 h₀ h₁ hp ht hp' ⟨by linarith, by linarith⟩ e.symm
  -- the times of the strands off the lenses
  let kept : Fin (4 * (n + 1)) → Set ℝ := fun i =>
    if ∃ j, i ∈ range (regionTri (hL.le j)) then Ioo (-R) R \ Ioo (-B) B else Ioo (-R) R
  have hkept : ∀ i, {s ∈ Ioo (-R) R | χ (toSpace (centroid (slots n) (rowTable n i)) s) ∈ Uᶜ} =
      kept i := fun i => by
    ext s
    by_cases hs : s ∈ Ioo (-R) R
    · have hm : χ (toSpace (centroid (slots n) (rowTable n i)) s) ∈ U ↔
          (∃ j, i ∈ range (regionTri (hL.le j))) ∧ s ∈ Ioo (-B) B :=
        hΦ.mem_lens_iff hR4 h₀ h₁ hBR.le i hs
      simp only [mem_ofPred_eq, hs, true_and, mem_compl_iff, hm, kept]
      split_ifs with h
      · simp only [h, true_and, Set.mem_sdiff, hs]
      · simp only [h, false_and, not_false_eq_true, hs]
    · simp only [mem_ofPred_eq, hs, false_and, kept]
      split_ifs <;> simp [hs]
  have hwithin : figureWithin D.innerFigure Uᶜ = Figure.image (𝓡∂ (2 + 1)) χ (awayFromSeam R T) ⊔
      ⨆ i, Figure.image (𝓡∂ (2 + 1)) χ
        (lane (fun _ => slots n) (rowTable n i) (kept i) (col 0 i)) := by
    rw [hT', figureWithin_sup, figureWithin_image_of_mem
      (fun z hz => hoff _ (hmid₁ z hz) hz.2)
      fun z hz x => hoff _ (hmid₂ z hz x).1 (hmid₂ z hz x).2]
    simp only [rowStrands, image_iSup, figureWithin_iSup, figureWithin_image_lane, hkept]
  -- the moved pieces
  have hmove₀ : BordismFigure.map Ψ (Figure.image (𝓡∂ (2 + 1)) χ (awayFromSeam R T)) =
      Figure.image (𝓡∂ (2 + 1)) χ (awayFromSeam R T) := by
    rw [Spanning.map_figureImage _ _ _ (fun z hz => mdifferentiableAt_bookChart P (hmid₁ z hz))
      (fun z _ => Ψ.mdifferentiable (by simp) _)]
    exact Cell.image_congr_germ (fun z hz => hfar _ (hmid₁ z hz) hz.2) fun z hz =>
      funext fun x => (hfar _ (hmid₂ z hz x).1 (hmid₂ z hz x).2).self_of_nhds
  have hmove₁ : ∀ i, BordismFigure.map Ψ (Figure.image (𝓡∂ (2 + 1)) χ
      (lane (fun _ => slots n) (rowTable n i) (kept i) (col 0 i))) =
      Figure.image (𝓡∂ (2 + 1)) χ
        (lane (fun _ => slots n) (rowTable n i) (q '' kept i) (col 0 i)) := fun i => by
    have hsub : kept i ⊆ Ioo (-R) R := by
      simp only [kept]
      split_ifs
      exacts [sdiff_subset, subset_rfl]
    rw [map_image_retime P _ hq (fun z hz => ?_) (by simp [lane, curveFigureOn]),
      map_retime_lane _ _ (fun s _ => hq s) (fun s _ => hqd s)]
    obtain ⟨ez, ht⟩ := mem_lane hz
    exact ⟨mem_domain_seam hR4 h₀ h₁ (ez ▸ hcen i) (hsub ht),
      mem_domain_seam (p := retime q z.1) hR4 h₀ h₁
        (show straightPoint z.1 ∈ _ from ez ▸ hcen i) (hqmem (hsub ht)),
      hnear _ (ez ▸ Or.inl (mem_range_self i)) (hsub ht)⟩
  have hmove₂ : ∀ i, BordismFigure.map Ψ (Figure.image (𝓡∂ (2 + 1))
      (χ ∘ lensTimed κ t₂ E.margin) (slabInterior t₂ E.margin (F i))) =
      Figure.image (𝓡∂ (2 + 1)) χ (slabInterior t₂ E.margin (F i)) := by
    intro i
    set L := fun s => κ * √edge * (2 * (s - t₂) / (E.margin - t₂) - 1) with hLdef
    have hm : (0 : ℝ) < E.margin - t₂ := by linarith [ht₂.2]
    have hLd : Differentiable ℝ L := by fun_prop
    have hLc : ∀ s, (L s + B) * (E.margin - t₂) = 2 * B * (s - t₂) := fun s => by
      simp only [hLdef, ← hBdef]
      field_simp
      ring
    have hLI : ∀ s ∈ Icc t₂ E.margin, L s ∈ Icc (-B) B := fun s hs => by
      constructor <;> by_contra h <;> push Not at h <;> nlinarith [hLc s, hs.1, hs.2]
    have hLq : ∀ s ∈ Icc t₂ E.margin, q (L s) = s := fun s hs => by
      rw [hqlin _ (hLI s hs)]
      have := hLc s
      field_simp
      linarith
    have hK : ∀ p ∈ K' i, straightPoint (lensTimed κ t₂ E.margin p) ∈ Z ∧
        (lensTimed κ t₂ E.margin p).2.2 ∈ Ioo (-R) R := fun p hp => by
      refine ⟨Or.inr (mem_iUnion.2 ⟨i, p, hp, rfl⟩), ?_⟩
      obtain ⟨l, u⟩ := hLI _ ((hK' i).2.2 p hp).2
      exact ⟨lt_of_lt_of_le (by linarith) l, u.trans_lt hBR⟩
    rw [Spanning.map_figureImage _ _ _ (fun z hz => ?_) (fun z _ => Ψ.mdifferentiable (by simp) _)]
    · refine Cell.image_congr_germ (fun z hz => ?_) fun z hz => funext fun x => ?_
      · have hz' := hK _ ((hK' i).2.1.1 z hz.1)
        have hc' : ContinuousAt (lensTimed κ t₂ E.margin) z.1 :=
          (hasFDerivAt_retime (q := L) _ (hLd _)).1.continuousAt
        have ht' : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.2) z.1 := by fun_prop
        filter_upwards [hc'.eventually (hnear _ hz'.1 hz'.2),
          ht'.eventually (isOpen_Ioo.eventually_mem hz.2)] with p hp hpt
        show Ψ (χ _) = χ p
        rw [hp]
        exact congrArg χ (Prod.ext rfl (Prod.ext rfl (hLq _ (Ioo_subset_Icc_self hpt))))
      · have hx := (hK' i).2.1.2 z hz x
        show Ψ (χ _) = χ (z.1 x)
        rw [(hnear _ (hK _ hx).1 (hK _ hx).2).self_of_nhds]
        exact congrArg χ (Prod.ext rfl (Prod.ext rfl (hLq _ ((hK' i).2.2 _ hx).2)))
    · have hz' := hK _ ((hK' i).2.1.1 z hz.1)
      exact (mdifferentiableAt_bookChart P (mem_domain_seam hR4 h₀ h₁ (hZd hz'.1) hz'.2)).comp _
        (hasFDerivAt_retime (q := L) _ (hLd _)).1.mdifferentiableAt
  rw [BordismFigure.map_sup, hwithin, BordismFigure.map_sup, hmove₀, bordismFigure_map_iSup,
    bordismFigure_map_iSup]
  simp only [hmove₁, hmove₂]
  rw [image_sup]
  refine Eq.trans ?_ (congrArg₂ (· ⊔ ·) (image_cutSlab_eq P Ch hR0 hR4 hRF h₀ h₁ (obj := obj)
    (coupon := coupon) hcolend ht₂.1.le hmR.le).symm rfl)
  rw [sup_assoc, sup_assoc]
  refine congrArg (_ ⊔ ·) ?_
  rw [← image_iSup, ← image_iSup, ← image_sup, ← image_sup]
  refine congrArg _ ?_
  have hslab : q '' (Ioo (-R) R \ Ioo (-B) B) = Ioo (-R) R \ Ioo t₂ E.margin := by
    rw [Set.image_sdiff (strictMono_of_deriv_pos hqd).injective, hqR, hqB]
  have hslabR : Icc t₂ E.margin ⊆ Ioo (-R) R := fun s hs =>
    ⟨lt_of_lt_of_le (by linarith [ht₂.1]) hs.1, hs.2.trans_lt hmR⟩
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sup, rowStrands, spareStrands, Prod.fst_iSup, sup_eq_union,
      iSup_eq_iUnion]
    ext z
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (⟨i, hz⟩ | ⟨i, hz⟩)
      · obtain ⟨s, hs, rest⟩ := hz
        simp only [kept] at hs
        split_ifs at hs with h
        · rw [hslab] at hs
          exact Or.inl ⟨i, s, hs, rest⟩
        · rw [hqR] at hs
          by_cases hs' : s ∈ Ioo t₂ E.margin
          · exact Or.inr (Or.inl ⟨⟨i, not_exists.1 h⟩, s, Ioo_subset_Icc_self hs', rest⟩)
          · exact Or.inl ⟨i, s, ⟨hs, hs'⟩, rest⟩
      · exact Or.inr (Or.inr ⟨i, hz.1⟩)
    · rintro (⟨i, s, hs, rest⟩ | ⟨⟨i, hi⟩, s, hs, rest⟩ | ⟨i, hz⟩)
      · refine Or.inl ⟨i, s, ?_, rest⟩
        simp only [kept]
        split_ifs
        · rw [hslab]; exact hs
        · rw [hqR]; exact hs.1
      · refine Or.inl ⟨i, s, ?_, rest⟩
        simp only [kept, show ¬ ∃ j, i ∈ range (regionTri (hL.le j)) from
          fun ⟨j, hj⟩ => hi j hj, if_false, hqR]
        exact hslabR hs
      · rcases hends i z hz with h | h
        · exact Or.inr ⟨i, hz, h⟩
        · simp only [rowStrands, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at h
          obtain ⟨i', s, hs, rest⟩ := h
          refine Or.inl ⟨i', s, ?_, rest⟩
          have hs₁ : s ∈ Icc t₂ E.margin ∧ s ∉ Ioo t₂ E.margin := by
            rcases hs with rfl | rfl
            · exact ⟨left_mem_Icc.2 ht₂.2.le, fun h => lt_irrefl _ h.1⟩
            · exact ⟨right_mem_Icc.2 ht₂.2.le, fun h => lt_irrefl _ h.2⟩
          simp only [kept]
          split_ifs
          · rw [hslab]; exact ⟨hslabR hs₁.1, hs₁.2⟩
          · rw [hqR]; exact hslabR hs₁.1
  · simp only [Prod.snd_sup, rowStrands, spareStrands, Prod.snd_iSup, lane, curveFigureOn,
      slabInterior, sup_eq_union, iSup_eq_iUnion, iUnion_empty, empty_union]

end FieldTheoryResults.Orbifold

end
