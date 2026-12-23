/-
Figures in members placed at the seam, read in straight coordinates.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PlacementColumn
import Canon.Homfly.GraphBasis.Proofs.Spanning.DrawnSubstitution
import Canon.Lemmas.DGGPR.EmptyUnion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.SlabShift
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.MarkedBlock
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.MemberFamily
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Thinning
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.MemberWindow
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.LeafExpansion

/-!
# Placed members

On a shifted holed rectangle the straight points of the page at the seam are the points of the
page themselves.  So thin copies of members at the seam, read in straight coordinates, are the
slabs at their windows, and a shift of the times next to the seam puts all of them between two
given times: the figures in the fillings at the leaves go by one diffeomorphism to the straight
figure of the windows.

## Main results

* `FieldTheoryResults.Orbifold.seamPage_mem_straightDomain`: the rectangle on the straight page.
* `FieldTheoryResults.Orbifold.eventually_bookPoint_seamPage`: its points are their own book points.
* `FieldTheoryResults.Orbifold.isCompact_iUnion_seamPage`: the rectangles as a part of the page for the
  sums over the seam.
* `FieldTheoryResults.Orbifold.eventually_surgery_seamBook`: the two readings next to the seam.
* `FieldTheoryResults.Orbifold.eventually_exists_placedMembers`: **the figures of the members in straight
  coordinates**.
-/

open Set Filter Topology Function Manifold RibbonGraphB DGGPR
open CategoryTheory (Category MonoidalCategory RightRigidCategory)
open scoped Manifold ContDiff Topology
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (bookChart bookPoint straightPoint straightDomain
  pagePoint BookShears BookChoices BookScene)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (slots bookWord bookSchedule bookFlips)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (centres mid rectSize hexSize halfWide peak)

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Page

variable {n g a : ℕ}

/-- The bounds of a point of the shifted rectangle. -/
theorem seamPage_bounds (h : a + g ≤ n) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ holedRect g) :
    |(seamPage a x - mid n).re| ≤ (n : ℝ) / 2 ∧ |(seamPage a x - mid n).im| ≤ 1 / 2 ∧
      ∀ k : Fin n, 1 / 4 ≤ ‖seamPage a x - slots n k‖ := by
  obtain ⟨-, ⟨h0, h0'⟩, ⟨h2, h2'⟩, hh⟩ := hx
  have hn : (a : ℝ) + g ≤ n := by exact_mod_cast h
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  refine ⟨?_, ?_, fun k => ?_⟩
  · simp only [seamPage, Complex.sub_re, Complex.ofReal_re, mid, abs_le]
    constructor <;> linarith
  · simp only [seamPage, Complex.sub_im, Complex.ofReal_im, sub_zero, abs_le]
    exact ⟨by linarith, h2'⟩
  rcases lt_or_ge (k : ℕ) a with hk | hk
  · have : ((k : ℕ) : ℝ) + 1 ≤ a := by exact_mod_cast hk
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [seamPage, slots, Complex.sub_re, Complex.natCast_re]
    linarith
  rcases lt_or_ge (k : ℕ) (a + g) with hk' | hk'
  · have hi := hh ⟨k - a, by omega⟩
    simp only [Nat.cast_sub hk] at hi
    have he : ‖seamPage a x - slots n k‖ ^ 2 = (x 0 - ((k : ℕ) - a)) ^ 2 + x 2 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [seamPage, slots, Complex.sub_re, Complex.sub_im, Complex.natCast_re,
        Complex.natCast_im]
      ring
    refine (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).1 ?_
    rw [he]
    linarith
  · have : (a : ℝ) + g ≤ (k : ℕ) := by exact_mod_cast hk'
    rw [norm_sub_rev]
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [seamPage, slots, Complex.sub_re, Complex.natCast_re]
    linarith

/-- **The shifted rectangle is on the straight page of the slots.** -/
theorem seamPage_mem_straightDomain (h : a + g ≤ n) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ holedRect g) : seamPage a x ∈ straightDomain (slots n) := by
  obtain ⟨hre, him, hfar⟩ := seamPage_bounds h hx
  refine ⟨?_, fun k hk => ?_⟩
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hw : 0 < halfWide n := Model.halfWide_pos n
    have hp : (1 : ℝ) ≤ peak n := by unfold peak; linarith
    refine max_lt ?_ ?_
    · rw [div_lt_one hw]
      exact hre.trans_lt (by unfold halfWide; linarith)
    · have h₁ : |(seamPage a x - mid n).re| * ((1 - 1 / peak n) / halfWide n) ≤
          (n : ℝ) / 2 * (1 / halfWide n) := by
        refine mul_le_mul hre (div_le_div_of_nonneg_right ?_ hw.le)
          (div_nonneg (by rw [sub_nonneg, div_le_one (by linarith)]; exact hp) hw.le)
          (by linarith)
        linarith [show (0 : ℝ) ≤ 1 / peak n by positivity]
      have h₂ : |(seamPage a x - mid n).im| / peak n ≤ 1 / 2 / peak n :=
        div_le_div_of_nonneg_right him (by linarith)
      have h₃ : 1 / 2 / peak n + (n : ℝ) / 2 * (1 / halfWide n) < 1 := by
        unfold peak halfWide
        rw [show (n : ℝ) / 2 * (1 / (((n : ℝ) + 3) / 2)) = n / ((n : ℝ) + 3) by field_simp,
          div_add_div _ _ (by positivity) (by positivity), div_lt_one (by positivity)]
        linarith
      linarith
  · obtain ⟨h₀, h₁⟩ := (Cell.mem_slit_iff (slots n) k _).1 hk
    have := (Complex.norm_le_abs_re_add_abs_im (Model.frame (slots n k) (seamPage a x)))
    rw [Model.norm_frame, h₀, abs_zero, add_zero] at this
    linarith [hfar k]

/-- **Near the shifted rectangle a straight point is its own point of the page.** -/
theorem eventually_bookPoint_seamPage (h : a + g ≤ n) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ holedRect g) :
    ∀ᶠ z in 𝓝 (seamPage a x), bookPoint (slots n) z = z := by
  obtain ⟨hre, him, hfar⟩ := seamPage_bounds h hx
  have hr : ∀ᶠ z in 𝓝 (seamPage a x), |(z - (mid n : ℂ)).re| < (n : ℝ) / 2 + 1 / 4 :=
    ((Complex.continuous_re.comp (continuous_id.sub continuous_const)).abs.tendsto _).eventually
      (Iio_mem_nhds (show |(seamPage a x - (mid n : ℂ)).re| < (n : ℝ) / 2 + 1 / 4 by linarith))
  have hi : ∀ᶠ z in 𝓝 (seamPage a x), |(z - (mid n : ℂ)).im| < 3 / 4 :=
    ((Complex.continuous_im.comp (continuous_id.sub continuous_const)).abs.tendsto _).eventually
      (Iio_mem_nhds (show |(seamPage a x - (mid n : ℂ)).im| < 3 / 4 by linarith))
  have hk : ∀ᶠ z in 𝓝 (seamPage a x), ∀ k : Fin n, (1 / 10 : ℝ) < ‖z - slots n k‖ :=
    eventually_all.2 fun k => ((continuous_id.sub continuous_const).norm.tendsto _).eventually
      (Ioi_mem_nhds (lt_of_lt_of_le (by norm_num) (hfar k)))
  filter_upwards [hr, hi, hk] with z hr hi hk
  rw [bookPoint, Model.push_of_far _ fun k => (hk k).le]
  refine Model.straighten_of_rect n (max_le ?_ ?_)
  · rw [div_le_one (by positivity)]
    exact hr.le
  · rw [div_le_one (by norm_num)]
    exact hi.le

/-- **The shifted rectangles form a compact part of the straight page.** -/
theorem isCompact_iUnion_seamPage {J : Type*} [Finite J] (a g : J → ℕ)
    (h : ∀ k, a k + g k ≤ n) :
    IsCompact (⋃ k, seamPage (a k) '' holedRect (g k)) ∧
      ⋃ k, seamPage (a k) '' holedRect (g k) ⊆ straightDomain (slots n) :=
  ⟨isCompact_iUnion fun _ => (isCompact_holedRect _).image
      (Complex.equivRealProdCLM.symm.continuous.comp
        (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).add continuous_const).prodMk
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))),
    iUnion_subset fun k => image_subset_iff.2 fun _ hx => seamPage_mem_straightDomain (h k) hx⟩

/-- The straight point of a place in the window is that of its slot coordinates. -/
theorem windowPoint_eq_seamPage (δ : ℝ) (p : ℝ × ℝ × ℝ) :
    windowPoint g a (p.1, p.2.1) = seamPage a (scaleNormal 0 (memberPlace g δ p)) := by
  obtain ⟨e0, -, e2⟩ := memberPlace_apply (g := g) (δ := δ) p
  refine Complex.ext ?_ ?_ <;> simp [windowPoint, pageInv, seamPage, scaleNormal, e0, e2]

/-- A thinned place of a member is a point of the slab at its window. -/
theorem seamChart_memberPlace (w : List (Fin (n - 1) × Bool)) (δ ε : ℝ) (p : ℝ × ℝ × ℝ) :
    seamChart w a (scaleNormal ε (memberPlace g δ p)) =
      seamBook w (-(windowSlab g a (ε * δ) (2 * (ε * δ)) p).2.2,
        straightPoint (windowSlab g a (ε * δ) (2 * (ε * δ)) p)) := by
  obtain ⟨e0, e1, e2⟩ := memberPlace_apply (g := g) (δ := δ) p
  rw [seamChart]
  congr 1
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
    simp [windowSlab, windowPoint, pageInv, seamPage, scaleNormal, straightPoint, e0, e1, e2]
  ring

end Page

/-- The slab at a window is smooth. -/
theorem contDiff_windowSlab (g a : ℕ) (t₀ w : ℝ) : ContDiff ℝ ∞ (windowSlab g a t₀ w) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => pageInv g (p.1, p.2.1) :=
    contDiff_pageInv.comp (contDiff_fst.prodMk contDiff_snd.fst)
  exact (h.fst.add contDiff_const).prodMk
    (h.snd.prodMk (contDiff_const.sub (contDiff_const.mul contDiff_snd.snd)))

variable {n : ℕ} {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {f : C(V.carrier, X)}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}

/-- **Next to the seam the two readings agree** over straight points that are their own points of
the page. -/
theorem eventually_surgery_seamBook (P : Presentation φ w t d V.orientation f)
    {W : List (Fin (n - 1) × Bool)} (hW : ∀ z, monodromy W z = monodromy w z) {tm : ℝ → ℝ}
    {δ : ℝ} (hδ : 0 < δ) (h₀ : ∀ t ≤ δ, tm t = 0) (h₁ : ∀ t, 1 - δ ≤ t → tm t = W.length)
    (htm : ContDiff ℝ ∞ tm) {Z : Set ℂ} (hZd : Z ⊆ straightDomain (slots n))
    (hZ : ∀ z ∈ Z, ∀ᶠ z' in 𝓝 z, bookPoint (slots n) z' = z') :
    ∀ᶠ q in 𝓝ˢ {q : ℝ × ℝ × ℝ | straightPoint q ∈ Z ∧ q.2.2 = 0},
      P.surgery (Knot.stereoInv (seamBook w (-q.2.2, straightPoint q))) =
        bookChart P.quot W tm q := by
  refine eventually_nhdsSet_iff_forall.2 fun q hq => ?_
  obtain ⟨hz, ht⟩ := hq
  have e₀ : centres W 0 = slots n := funext fun k => Braid.strand_zero W k
  have hdom : straightPoint q ∈ straightDomain (centres W (tm q.2.2)) := by
    rw [ht, h₀ 0 hδ.le, e₀]
    exact hZd hz
  have hc₁ : ContinuousAt straightPoint q :=
    (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousAt
  have hc₂ : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.2) q := by fun_prop
  filter_upwards [Cell.eventually_bookChart_eq P hW hδ h₀ h₁ htm (p := q)
      (by rw [ht]; exact ⟨le_rfl, one_pos⟩) hdom,
    hc₁.eventually (hZ _ hz),
    hc₂.eventually (Iio_mem_nhds (show q.2.2 < δ by rw [ht]; exact hδ))] with q' hq' hb hlt
  rw [hq'.2.2, Cell.bookSpace, CGP.sphereChart_eq_stereoInv, Skein.ofCoords3_coords3,
    h₀ _ hlt.le, pagePoint, turnInv_of_nonpos W le_rfl, e₀, hb]

variable {I : Type w} {A : I → BordismB.ExtendedSurface}
  {N : ∀ a, BordismB.ExtendedBordismB BordismB.ExtendedSurface.empty (A a)} {m : I → ℕ}
  {ι : ∀ a, (N a).toBordismB.carrier → EuclideanSpace ℝ (Fin 3)}
  {Cat : Type u} [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat]

omit [MonoidalCategory Cat] [RightRigidCategory Cat] in
/-- **Figures in placed members, in straight coordinates.**  In a bordism presented by a book
with thin enough copies of the members at the seam, the union over the leaves of figures in the
members is carried by one diffeomorphism that preserves the orientation to the figure of their
slabs at the windows, at times between two given ones next to the seam; the straight points of
the slabs lie on the shifted rectangles. -/
theorem eventually_exists_placedMembers (hι : ∀ a w, scaleNormal 0 (ι a w) ∈ holedRect (m a))
    {l : FreeMagma (Option I)} (P : Presentation φ w t d V.orientation f) {a : ListLeaf l → ℕ}
    (ha : ∀ i, a i + m i.label ≤ n)
    {sh : BookShears w} {slack : ℝ} {Ch : BookChoices sh slack} (E : BookScene Ch) {t₂ : ℝ}
    (ht₂ : t₂ ∈ Ioo 0 E.margin) (g : ListLeaf l → ℕ) {δ : ListLeaf l → ℝ} (hδ : ∀ i, 0 < δ i)
    (T : ListLeaf l → Figure Cat) {K : ListLeaf l → Set (ℝ × ℝ × ℝ)}
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ openCube ∧ LiesIn (T i) (K i) ∧
      ∀ p ∈ K i, memberPlace (g i) (δ i) p ∈ range (ι i.label)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j₁ : (listFilling N l).toBordismB.carrier → V.carrier,
      MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ →
      (∀ i x, j₁ (ListLeaf.map N l i x) =
        P.surgery (Knot.stereoInv (seamChart w (a i) (scaleNormal ε (ι i.label x))))) →
      ∀ F : ∀ i : ListLeaf l, BordismFigure Cat (N i.label).toBordismB.carrier,
      (∀ i {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
        (j : (N i.label).toBordismB.carrier → M) (e : EuclideanSpace ℝ (Fin 3) → M),
        MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j → e ∘ ι i.label = j →
          (F i).map j = Figure.image (𝓡∂ (2 + 1)) (e ∘ memberPlace (g i) (δ i)) (T i)) →
    ∃ (Θ : V.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V.carrier) (t₀ len : ListLeaf l → ℝ),
      V.orientation.Preserves V.orientation Θ ∧
      (∀ i, 0 < len i ∧ t₂ ≤ t₀ i - len i ∧ t₀ i ≤ E.margin) ∧
      (∀ i, ∀ p ∈ K i, windowPoint (g i) (a i) (p.1, p.2.1) ∈
        ⋃ k : ListLeaf l, seamPage (a k) '' holedRect (m k.label)) ∧
      ((leafFigure N l F).map j₁).map Θ = Figure.image (𝓡∂ (2 + 1))
        (bookChart P.quot (bookWord w) (bookSchedule w).time)
        (⨆ i, (T i).map (windowSlab (g i) (a i) (t₀ i) (len i))) := by
  have hW := Stages.monodromy_bookWord w
  set tm := (bookSchedule w).time with htm_def
  set W := bookWord w
  have htm : ContDiff ℝ ∞ tm := Stages.contDiff_staircase _ _
  -- the times next to the seam
  let L : ℝ := (bookFlips w).length
  have hL : 1 ≤ L := Nat.one_le_cast.2 (Cell.bookFlips_pos w)
  have hS : Stages.timeScale (bookFlips w).length = L := max_eq_left hL
  let δ₀ : ℝ := 1 / (10 * L)
  have hδ₀ : 0 < δ₀ := by positivity
  have hLδ : L * δ₀ = 1 / 10 := by
    simp only [δ₀]
    field_simp
  have h₀ : ∀ t ≤ δ₀, tm t = 0 := fun t ht =>
    (Stages.staircase_of_le (by rw [hS]; nlinarith)).trans (bookSchedule w).depth_zero
  have h₁ : ∀ t, 1 - δ₀ ≤ t → tm t = W.length := fun t ht =>
    (Stages.staircase_of_ge (by rw [hS]; nlinarith)).trans (bookSchedule w).depth_last
  have hδ' : δ₀ ≤ 1 / 4 := by nlinarith
  have hmargin : E.margin < δ₀ := by
    have h := E.seamTime_le
    have h8 : 1 / (8 * L) / 2 < δ₀ := by
      simp only [δ₀]
      rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith [E.margin_lt]
  -- the straight page
  have e₀ : centres W 0 = slots n := funext fun k => Braid.strand_zero W k
  set Z := ⋃ k : ListLeaf l, seamPage (a k) '' holedRect (m k.label)
  obtain ⟨hZc, hZd⟩ : IsCompact Z ∧ Z ⊆ straightDomain (slots n) :=
    isCompact_iUnion_seamPage a (fun k => m k.label) ha
  have hZb : ∀ z ∈ Z, ∀ᶠ z' in 𝓝 z, bookPoint (slots n) z' = z' := fun z hz => by
    obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.1 hz
    exact eventually_bookPoint_seamPage (ha k) hx
  have hwin : ∀ i, ∀ p ∈ K i, windowPoint (g i) (a i) (p.1, p.2.1) ∈ Z := fun i p hp => by
    obtain ⟨x, hx⟩ := (hK i).2.2.2 p hp
    exact mem_iUnion.2 ⟨i, _, hι _ x, by rw [windowPoint_eq_seamPage (δ i), hx]⟩
  have hU : IsOpen (straightDomain (centres W 0)) := isOpen_iff_eventually.2 fun z hz =>
    Cell.eventually_mem_straightDomain (c := fun _ : ℂ => centres W 0) continuousAt_const
      continuousAt_id hz
  -- small proportions at which the readings agree
  have hbridge := eventually_surgery_seamBook P hW hδ₀ h₀ h₁ htm hZd hZb
  have hnear : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, ∀ p ∈ K i, ∀ᶠ p' in 𝓝 p,
      P.surgery (Knot.stereoInv (seamChart w (a i) (scaleNormal ε (memberPlace (g i) (δ i) p')))) =
        bookChart P.quot W tm
          (windowSlab (g i) (a i) (ε * δ i) (2 * (ε * δ i)) p') := by
    refine eventually_all.2 fun i => (hK i).1.eventually_forall_of_forall_eventually fun p hp => ?_
    let Q : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun r =>
      windowSlab (g i) (a i) (r.1 * δ i) (2 * (r.1 * δ i)) r.2
    have hQ : Continuous Q := by
      have h : Continuous fun r : ℝ × (ℝ × ℝ × ℝ) => pageInv (g i) (r.2.1, r.2.2.1) :=
        contDiff_pageInv.continuous.comp (by fun_prop)
      exact (h.fst.add continuous_const).prodMk (h.snd.prodMk (by fun_prop))
    have h := (hQ.tendsto (0, p)).eventually (eventually_nhdsSet_iff_forall.1 hbridge (Q (0, p))
      ⟨by simpa [Q, windowSlab, straightPoint] using hwin i p hp, by simp [Q, windowSlab]⟩)
    have h' := h.eventually_nhds
    rw [nhds_prod_eq] at h' ⊢
    refine h'.mono fun r hr => ?_
    have hs : Tendsto (fun p' => (r.1, p')) (𝓝 r.2) (𝓝 r) :=
      (continuous_const.prodMk continuous_id).tendsto r.2
    filter_upwards [hs.eventually hr] with p' hp'
    rw [seamChart_memberPlace]
    exact hp'
  -- one proportion
  let D : ℝ := 1 + ∑ i, δ i
  have hD : ∀ i, δ i ≤ D := fun i => (Finset.single_le_sum (fun k _ => (hδ k).le)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have hD0 : 0 < D := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun k _ => (hδ k).le)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * D < δ₀ :=
    Eventually.filter_mono nhdsWithin_le_nhds (((continuous_id.mul
      continuous_const).tendsto 0).eventually
      (Iio_mem_nhds (by simpa using hδ₀)))
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, hsmall, self_mem_nhdsWithin]
    with ε hεnear hεD hε j₁ hj hj₁ F hF
  have hε0 : 0 < ε := hε
  have hεD0 : 0 < ε * D := mul_pos hε0 hD0
  obtain ⟨Ψ, hΨ, hshift, -⟩ := exists_slabShift P hW hδ₀ h₀ h₁ htm hδ' hU subset_rfl hZc
    (e₀ ▸ hZd) (a := -(ε * D)) (b := ε * D) (c := t₂) (d' := E.margin) (by linarith) (by linarith)
    hεD (by linarith [ht₂.1]) ht₂.2 hmargin
  have hdiff : ∀ i, 0 < (E.margin - t₂) * δ i / D := fun i =>
    div_pos (mul_pos (sub_pos.2 ht₂.2) (hδ i)) hD0
  let t₀ : ListLeaf l → ℝ := fun i => t₂ + (E.margin - t₂) * (δ i + D) / (2 * D)
  let len : ListLeaf l → ℝ := fun i => (E.margin - t₂) * δ i / D
  have hgap : ∀ i, 0 ≤ E.margin - t₀ i ∧ t₀ i - len i - t₂ = E.margin - t₀ i := fun i => by
    have e₁ : E.margin - t₀ i = (E.margin - t₂) * (D - δ i) / (2 * D) := by
      simp only [t₀]
      field_simp
      ring
    refine ⟨e₁ ▸ div_nonneg (mul_nonneg (sub_nonneg.2 ht₂.2.le) (sub_nonneg.2 (hD i)))
      (by positivity), ?_⟩
    rw [e₁]
    simp only [t₀, len]
    field_simp
    ring
  refine ⟨Ψ, t₀, len, hΨ, fun i => ⟨hdiff i, ?_, ?_⟩, hwin, ?_⟩
  · linarith [hgap i]
  · linarith [hgap i]
  -- leaf by leaf
  have hTd : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Ψ ∘ j₁) :=
    (Ψ.mdifferentiable (by simp)).comp hj
  have key : ∀ i, (F i).map ((Ψ ∘ j₁) ∘ ListLeaf.map N l i) =
      Figure.image (𝓡∂ (2 + 1)) (bookChart P.quot W tm)
        ((T i).map (windowSlab (g i) (a i) (t₀ i) (len i))) := fun i => by
    rw [hF i _
      (fun x => Ψ (P.surgery (Knot.stereoInv (seamChart w (a i) (scaleNormal ε x)))))
      (hTd.comp (ListLeaf.mdifferentiable_map N l i))
      (funext fun x => congrArg Ψ (hj₁ i x).symm)]
    have hgerm : ∀ p ∈ K i,
        ((fun x => Ψ (P.surgery (Knot.stereoInv (seamChart w (a i) (scaleNormal ε x))))) ∘
          memberPlace (g i) (δ i)) =ᶠ[𝓝 p]
        bookChart P.quot W tm ∘ windowSlab (g i) (a i) (t₀ i) (len i) := by
      intro p hp
      obtain ⟨-, h0, h1⟩ := (hK i).2.1 hp
      have hq : windowSlab (g i) (a i) (ε * δ i) (2 * (ε * δ i)) p ∈
          {q | straightPoint q ∈ Z ∧ q.2.2 ∈ Icc (-(ε * D)) (ε * D)} := by
        refine ⟨by simpa [windowSlab, straightPoint] using hwin i p hp, ?_⟩
        have hle := mul_le_mul_of_nonneg_left (hD i) hε0.le
        have := mul_nonneg (mul_pos hε0 (hδ i)).le h0.le
        have := mul_le_mul_of_nonneg_left h1.le (mul_pos hε0 (hδ i)).le
        simp only [windowSlab, mem_Icc]
        constructor <;> linarith
      filter_upwards [hεnear i p hp, (contDiff_windowSlab (g i) (a i) _ _).continuous.continuousAt
        |>.eventually (eventually_nhdsSet_iff_forall.1 hshift _ hq)] with p' h₁' h₂'
      simp only [comp_apply]
      rw [h₁', h₂']
      refine congrArg _ (Prod.ext rfl (Prod.ext rfl ?_))
      simp only [windowSlab, t₀, len]
      field_simp
      ring
    rw [Cell.image_congr_germ (fun z hz => hgerm _ ((hK i).2.2.1.1 z hz))
      fun v hv => funext fun q => (hgerm _ ((hK i).2.2.1.2 v hv q)).self_of_nhds]
    refine (SkeinStructure.GraphBasis.image_map _ _
      (fun z _ => (contDiff_windowSlab _ _ _ _).differentiable (by simp) _) fun z hz => ?_).symm
    have hp := (hK i).2.1 ((hK i).2.2.1.1 z hz)
    refine (Cell.isLocalDiffeomorphAt_bookChart P hW hδ₀ h₀ h₁ htm ?_).1.mdifferentiableAt
      (by simp)
    obtain ⟨-, h0, h1⟩ := hp
    have hl := hdiff i
    have hlo : 0 ≤ (windowSlab (g i) (a i) (t₀ i) (len i) z.1).2.2 ∧
        (windowSlab (g i) (a i) (t₀ i) (len i) z.1).2.2 ≤ δ₀ := by
      obtain ⟨h2, h3⟩ := hgap i
      have := mul_nonneg hl.le h0.le
      have := mul_le_mul_of_nonneg_left h1.le hl.le
      simp only [windowSlab]
      constructor <;> linarith [ht₂.1]
    rw [Int.fract_eq_self.2 ⟨hlo.1, by linarith⟩, h₀ _ hlo.2, e₀]
    simpa [windowSlab, straightPoint] using hZd (hwin i _ ((hK i).2.2.1.1 z hz))
  rw [BordismFigure.map_map_eq _ _ _ hj (Ψ.mdifferentiable (by simp))]
  have hleaf : ∀ i, ((F i).map (ListLeaf.map N l i)).map (Ψ ∘ j₁) =
      (F i).map ((Ψ ∘ j₁) ∘ ListLeaf.map N l i) := fun i =>
    BordismFigure.map_map_eq _ _ _ (ListLeaf.mdifferentiable_map N l i) hTd
  rw [DefectTQFT.image_iSup]
  refine Prod.ext ?_ ?_
  · refine (image_iUnion).trans ?_
    rw [Prod.fst_iSup, iSup_eq_iUnion]
    exact iUnion_congr fun i => congrArg Prod.fst ((hleaf i).trans (key i))
  · refine (image_iUnion).trans ?_
    rw [Prod.snd_iSup, iSup_eq_iUnion]
    exact iUnion_congr fun i => congrArg Prod.snd ((hleaf i).trans (key i))

end FieldTheoryResults.Orbifold

end
