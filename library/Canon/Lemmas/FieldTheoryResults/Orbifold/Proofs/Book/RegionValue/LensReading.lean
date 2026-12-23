/-
Graphs of a filling read through the lens of a region.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Height
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PatternGerm
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.Region

/-!
# Graphs of a filling in the lens of a region

A filling whose interior is the open rounded handlebody is read in the slab at the seam by the
chart of the region and the height: the upper sheet goes to the earlier face.  If the marked
points lie at the middles of the triangles of the two sheets and the collar is upright there,
every graph of the filling is, up to a diffeomorphism, a diagram between the strands of the
region.

## Main definitions

* `FieldTheoryResults.Orbifold.slabTime`, `lensPlace`: the time of a height and the reading.
* `FieldTheoryResults.Orbifold.ReachesMiddle`: an upright arrival over a middle.

## Main results

* `FieldTheoryResults.Orbifold.exists_lensDiagram`: the diagram and the figure.
-/

open Set Filter Function Topology RibbonGraphB Manifold CategoryTheory MonoidalCategory DGGPR
open scoped Manifold ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightPoint centroid
  laneFraming toSpace straightDomain)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (seamPlace openHexagon slant straightScale
  straightScale_pos seamSlope)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (rowTable slots PageStrand)
open Canon.HandlebodyProfile (edge edge_pos)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The time of a height of the lens: the top is at `t₂`, the bottom at `m`. -/
def slabTime (t₂ m z : ℝ) : ℝ :=
  (m + t₂) / 2 - (m - t₂) / (2 * √edge) * z

/-- The reading of the rounded handlebody in the slab: the chart and the time. -/
def lensPlace (K : ℝ × ℝ × ℝ → ℂ) (t₂ m : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((K p).re, (K p).im, slabTime t₂ m p.2.2)

/-- The straight point at the middle of a triangle of a region is its centroid. -/
theorem regionPoint_barycenter {n g a : ℕ} (h : a + g ≤ n) (x : RegionIndex g) :
    regionPoint h x stdSimplex.barycenter =
      centroid (slots n) (rowTable n (regionTri h x)) := by
  simp [regionPoint, point, centroid, Finset.smul_sum, stdSimplex.barycenter]
  refine Finset.sum_congr rfl fun l _ => congrArg (· * _) ?_
  show ((3⁻¹ : ℝ) : ℂ) = _
  push_cast
  rfl

/-- Across the middle of a strand the place moves along the first coordinate. -/
theorem fderiv_seamRead_laneFraming {n : ℕ} {w : List (Fin (n - 1) × Bool)} {s : BookShears w}
    {slack : ℝ} {C : BookChoices s slack} (E : BookScene C) (i : Fin (4 * (n + 1))) :
    fderiv ℝ (fun q : ℝ × ℝ => seamRead E ⟨q.1, q.2⟩)
        ((centroid (slots n) (rowTable n i)).re, (centroid (slots n) (rowTable n i)).im)
        ((laneFraming (slots n) (rowTable n i)).re, (laneFraming (slots n) (rowTable n i)).im) =
      (-(straightScale n * (laneFraming (slots n) (rowTable n i)).im), 0) := by
  set c := centroid (slots n) (rowTable n i)
  set F := laneFraming (slots n) (rowTable n i)
  have hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ => seamRead E ⟨q.1, q.2⟩) (c.re, c.im) :=
    (contDiff_seamRead_pair E).differentiable (by simp) _
  have hline : HasDerivAt (fun h : ℝ => ((c.re, c.im) : ℝ × ℝ) + h • (F.re, F.im))
      (F.re, F.im) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((F.re, F.im) : ℝ × ℝ)).const_add
      ((c.re, c.im) : ℝ × ℝ)
  refine (hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).unique ?_
  have h0 : Tendsto (fun h : ℝ => c + h • F) (𝓝 0) (𝓝 c) := by
    simpa using (show Continuous fun h : ℝ => c + h • F by fun_prop).tendsto 0
  have hev : ∀ᶠ h : ℝ in 𝓝 0,
      seamRead E ⟨(((c.re, c.im) : ℝ × ℝ) + h • (F.re, F.im)).1,
        (((c.re, c.im) : ℝ × ℝ) + h • (F.re, F.im)).2⟩ =
      ((2 : ℝ)⁻¹ - straightScale n * F.im * h, (seamPlace n (.inl i)).2) := by
    filter_upwards [h0.eventually (seamRead_eventuallyEq E i)] with h hh
    rw [show (⟨_, _⟩ : ℂ) = c + h • F from Complex.ext (by simp) (by simp), hh]
    have hF : F.im ≠ 0 := (Stages.laneFraming_rowTable_im_neg i).ne
    have hm : (slant F).re - seamSlope n i * F.im = 0 := by
      rw [seamSlope, div_mul_cancel₀ _ hF, sub_self]
    simp only [slant, Complex.add_re, Complex.ofReal_re] at hm ⊢
    refine Prod.ext ?_ ?_
    · simp [c]
      ring
    · simp [c]
      right
      linear_combination h * hm
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (straightScale n * F.im)).const_sub
    ((2 : ℝ)⁻¹)).prodMk (hasDerivAt_const (0 : ℝ) (seamPlace n (.inl i)).2)

section Place

variable {n g a : ℕ} {h : a + g ≤ n} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {K : ℝ × ℝ × ℝ → ℂ} {t₂ m : ℝ}

/-- The time of an open height is inside the slab. -/
theorem slabTime_mem (ht : t₂ < m) {z : ℝ} (hz : z ^ 2 < edge) :
    slabTime t₂ m z ∈ Ioo t₂ m := by
  have hs : 0 < √edge := Real.sqrt_pos.2 edge_pos
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (Real.lt_sqrt (abs_nonneg z) |>.2 (by rwa [sq_abs]))
  have e : slabTime t₂ m z = (m + t₂) / 2 - (m - t₂) / 2 * (z / √edge) := by
    simp [slabTime]
    ring
  have e₁ : z / √edge < 1 := (div_lt_one hs).2 h₂
  have e₂ : -1 < z / √edge := (lt_div_iff₀ hs).2 (by linarith)
  rw [e]
  constructor <;> nlinarith

/-- The reading is smooth inside. -/
theorem IsRegionChart.contDiffOn_lensPlace (hK : IsRegionChart h δ K) (t₂ m : ℝ) :
    ContDiffOn ℝ ∞ (lensPlace K t₂ m) (openRounded g) :=
  (Complex.reCLM.contDiff.comp_contDiffOn hK.contDiffOn).prodMk
    ((Complex.imCLM.contDiff.comp_contDiffOn hK.contDiffOn).prodMk
      (show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => slabTime t₂ m p.2.2 by
        unfold slabTime; fun_prop).contDiffOn)

/-- The reading is injective inside. -/
theorem IsRegionChart.injOn_lensPlace (hK : IsRegionChart h δ K) (ht : t₂ < m) :
    InjOn (lensPlace K t₂ m) (openRounded g) := fun p hp q hq e => by
  simp only [lensPlace, slabTime, Prod.mk.injEq, sub_right_inj] at e
  refine hK.injOn hp hq (Prod.ext (Complex.ext e.1 e.2.1) (mul_left_cancel₀ ?_ e.2.2))
  exact (div_pos (sub_pos.2 ht) (mul_pos two_pos (Real.sqrt_pos.2 edge_pos))).ne'

/-- The reading reverses the orientation inside. -/
theorem IsRegionChart.det_lensPlace_neg (hK : IsRegionChart h δ K) (ht : t₂ < m)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ openRounded g) :
    det3 (fderiv ℝ (lensPlace K t₂ m) p (1, 0, 0)) (fderiv ℝ (lensPlace K t₂ m) p (0, 1, 0))
      (fderiv ℝ (lensPlace K t₂ m) p (0, 0, 1)) < 0 := by
  have hd : DifferentiableAt ℝ K p :=
    (hK.contDiffOn.contDiffAt ((isOpen_openRounded g).mem_nhds hp)).differentiableAt (by simp)
  set c := (m - t₂) / (2 * √edge)
  have hc : 0 < c := div_pos (sub_pos.2 ht) (mul_pos two_pos (Real.sqrt_pos.2 edge_pos))
  let P₃ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hf : HasFDerivAt (lensPlace K t₂ m) ((Complex.reCLM.comp (fderiv ℝ K p)).prod
      ((Complex.imCLM.comp (fderiv ℝ K p)).prod (-(c • P₃)))) p :=
    (Complex.reCLM.hasFDerivAt.comp p hd.hasFDerivAt).prodMk
      ((Complex.imCLM.hasFDerivAt.comp p hd.hasFDerivAt).prodMk
        ((P₃.hasFDerivAt.const_mul c).const_sub _))
  rw [hf.fderiv]
  have := mul_pos hc (hK.cross_pos p hp)
  simp [det3, P₃]
  nlinarith

/-- The reading inside is in the open slab over the hexagon. -/
theorem IsRegionChart.lensPlace_mem (hK : IsRegionChart h δ K) (ht : t₂ < m)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ openRounded g) :
    straightPoint (lensPlace K t₂ m p) ∈ openHexagon n ∧
      (lensPlace K t₂ m p).2.2 ∈ Ioo t₂ m := by
  obtain ⟨x, q, hx, hlt⟩ := hK.image_inside.subset (mem_image_of_mem _ hp)
  refine ⟨?_, slabTime_mem ht (hlt.trans_le (Canon.HandlebodyProfile.profile_le_edge g _))⟩
  rw [show straightPoint (lensPlace K t₂ m p) = (K p, p.2.2).1 from Complex.ext rfl rfl, ← hx]
  exact ((hK.profile_pos_iff x q).1 ((sq_nonneg _).trans_lt hlt)).2.1

end Place

variable {Cat : Type u} [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat]
  {n g a : ℕ} {h : a + g ≤ n} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {K : ℝ × ℝ × ℝ → ℂ} {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ}
  {C : BookChoices s slack} {S : DecoratedSurface Cat}
  {N : BordismB (DecoratedSurface.empty : DecoratedSurface Cat).surface S.surface}

/-- Near the surface the map `j` of the filling is upright over the middle of the triangle `x`
on the sheet `top`, the marked point having the colour and direction of the strand and its vector
read along the framing of the strand. -/
def ReachesMiddle (colS : PageStrand n → Cat) (h : a + g ≤ n)
    (δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)) (K : ℝ × ℝ × ℝ → ℂ)
    (j : N.carrier → ℝ × ℝ × ℝ) (top : Bool) (x : RegionIndex g)
    (p : MarkedPoint Cat S.surface) : Prop :=
  colS (.inl (regionTri h x)) = p.colour ∧
    (!(rowTable n (regionTri h x)).2) = (p.positive == top) ∧
    ∃ (ζ : S.surface.carrier → ℝ × ℝ) (P : Set S.surface.carrier) (γ ε y : ℝ),
      IsOpen P ∧ p.pt ∈ P ∧ 0 < γ ∧ 0 < ε ∧ 0 < y ∧ ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ ζ P ∧
      ζ p.pt = δ x stdSimplex.barycenter ∧
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (planeChart K ∘ ζ) p.pt p.vec =
        y • ((laneFraming (slots n) (rowTable n (regionTri h x))).re,
          (laneFraming (slots n) (rowTable n (regionTri h x))).im) ∧
      ∀ z ∈ P, ∀ u ∈ Ioo (0 : ℝ) ε, j (N.outCollar (halfLineMk u, z)) =
        ((ζ z).1, (ζ z).2, if top then √edge - γ * u else γ * u - √edge)

/-- **The graphs of a filling in a lens**, as diagrams between the strands of the region.  The
inverse reading is smooth and reverses the orientation; a graph whose coupons it shows by squares
descending in time is not moved. -/
theorem exists_lensDiagram (hδ : IsRegionPattern g δ) (hK : IsRegionChart h δ K) (E : BookScene C)
    {t₂ : ℝ} (ht : t₂ < E.margin) (colS : PageStrand n → Cat) {j : N.carrier → ℝ × ℝ × ℝ}
    (hj : ∀ x ∈ (𝓡∂ (2 + 1)).interior N.carrier,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ j x ∧
        N.orientation.PreservesAt
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) j x)
    (hji : InjOn j ((𝓡∂ (2 + 1)).interior N.carrier))
    (hjr : j '' (𝓡∂ (2 + 1)).interior N.carrier = openRounded g)
    (e : ↥S.marks → Bool × RegionIndex g) (hcover : Surjective e)
    (hreach : ∀ i, ReachesMiddle colS h δ K j (e i).1 (e i).2 i.1)
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) N) :
    ∃ (κ : ℝ × ℝ × ℝ → N.carrier) (T' : CobordismGraph (S := DecoratedSurface.empty) (S' := S) N)
      (Ed : Diagram (rowPoints colS (range (regionTri h))) (rowPoints colS (range (regionTri h))))
      (F₀ : Figure Cat),
      (∀ x ∈ (𝓡∂ (2 + 1)).interior N.carrier, κ (lensPlace K t₂ E.margin (j x)) = x) ∧
      (∀ p ∈ lensPlace K t₂ E.margin '' openRounded g,
        κ p ∈ (𝓡∂ (2 + 1)).interior N.carrier ∧ lensPlace K t₂ E.margin (j (κ p)) = p) ∧
      (∀ m, (⟨N, T, m⟩ : DecoratedCobordism DecoratedSurface.empty S).IsDiffeomorphic
        ⟨N, T', m⟩) ∧
      Ed.support ∩ openCube ⊆ seamBox E t₂ '' (lensPlace K t₂ E.margin '' openRounded g) ∧
      F₀.map (seamBox E t₂) = Ed.figure ∧
      (∀ p, (∃ z ∈ F₀.1, z.1 = p) ∨ (∃ q ∈ F₀.2, ∃ x, q.1 x = p) →
        p ∈ lensPlace K t₂ E.margin '' openRounded g ∨ ∃ x : RegionIndex g,
          straightPoint p = centroid (slots n) (rowTable n (regionTri h x)) ∧
            p.2.2 ∈ ({t₂, E.margin} : Set ℝ)) ∧
      T'.figure = Figure.image (𝓡∂ (2 + 1)) κ
        (({z ∈ F₀.1 | z.1.2.2 ∈ Ioo t₂ E.margin}, F₀.2) : Figure Cat) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ κ
        (lensPlace K t₂ E.margin '' openRounded g) ∧
      (∀ p ∈ lensPlace K t₂ E.margin '' openRounded g,
        (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          N.orientation κ p) ∧
      ((∀ w ∈ T.figure.2, ∃ f : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ f ∧
        (∀ q ∈ unitSquare, f q ∈ lensPlace K t₂ E.margin '' openRounded g ∧
          Function.Injective (fderiv ℝ f q) ∧ (fderiv ℝ f q (0, 1)).2.2 < 0) ∧
        IsSameCoupon (fun q => κ (f q)) w.1) → T' = T) := by
  classical
  set Ω := (𝓡∂ (2 + 1)).interior N.carrier
  set L := lensPlace K t₂ E.margin
  have hΩ : IsOpen Ω := (𝓡∂ (2 + 1)).isOpen_interior (n := (∞ : ℕ∞ω)) (by simp)
  have hLd := hK.contDiffOn_lensPlace t₂ E.margin
  have hLi := hK.injOn_lensPlace (t₂ := t₂) (m := E.margin) ht
  have hdet : ∀ p ∈ openRounded g, (fderiv ℝ L p).det < 0 := fun p hp => by
    rw [clm_det_eq_det3]
    exact hK.det_lensPlace_neg ht hp
  have hbij : ∀ p ∈ openRounded g, Bijective (fderiv ℝ L p) := fun p hp =>
    ((LinearMap.isUnit_iff_isUnit_det _).2 (hdet p hp).ne.isUnit |> (Module.End.isUnit_iff _).1)
  obtain ⟨hO, hLinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv
    (isOpen_openRounded g) hLd hLi hbij
  set Lv := invFunOn L (openRounded g)
  have hLv : ∀ p ∈ openRounded g, Lv (L p) = p := fun p hp => hLi.leftInvOn_invFunOn hp
  have : Nonempty N.carrier := by
    obtain ⟨i, -⟩ := hcover (true, .inr (0, true))
    exact ⟨N.outCollar (halfLineMk 0, i.1.pt)⟩
  set κ := invFunOn j Ω ∘ Lv
  have hκj : ∀ x ∈ Ω, κ (L (j x)) = x := fun x hx => by
    show invFunOn j Ω (Lv (L (j x))) = x
    rw [hLv _ (hjr ▸ mem_image_of_mem j hx)]
    exact hji.leftInvOn_invFunOn hx
  have hκ : ∀ p ∈ L '' openRounded g, κ p ∈ Ω ∧ L (j (κ p)) = p := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hjr.symm.subset hy
    exact ⟨by rwa [hκj x hx], by rw [hκj x hx]⟩
  have hinv : ∀ x ∈ Ω, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (invFunOn j Ω) (j x) := fun x hx =>
    Manifold.isLocalDiffeomorphAt_invFunOn hΩ hji hx (hj x hx).1
  have hκs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ κ (L '' openRounded g) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hjr.symm.subset hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h₂ := (hinv x hx).contMDiffAt
    rw [← hLv _ hy] at h₂
    exact h₂.comp (L (j x))
      ((hLinv.contDiffAt (hO.mem_nhds (mem_image_of_mem L hy))).contMDiffAt)
  have hκo : ∀ p ∈ L '' openRounded g,
      (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        N.orientation κ p := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hjr.symm.subset hy
    have hLy : DifferentiableAt ℝ L (j x) :=
      (hLd.contDiffAt ((isOpen_openRounded g).mem_nhds hy)).differentiableAt (by simp)
    have hLvy : DifferentiableAt ℝ Lv (L (j x)) :=
      (hLinv.contDiffAt (hO.mem_nhds (mem_image_of_mem L hy))).differentiableAt (by simp)
    have h₁ : (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) Lv (L (j x)) := by
      refine Manifold.Orientation.PreservesAt.of_comp_right
        (Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg
          (o := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) rfl rfl
          (D := fderiv ℝ L (j x)) mfderiv_eq_fderiv (hdet _ hy)) ?_
        hLvy.mdifferentiableAt hLy.mdifferentiableAt
      exact (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq
        (eventually_of_mem ((isOpen_openRounded g).mem_nhds hy) fun z hz => (hLv z hz).symm)
    have h₂ : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        N.orientation (invFunOn j Ω) (j x) := by
      refine Manifold.Orientation.PreservesAt.of_comp_right (hj x hx).2 ?_
        ((hinv x hx).mdifferentiableAt (by simp)) ((hj x hx).1.mdifferentiableAt (by simp))
      exact (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq
        (eventually_of_mem (hΩ.mem_nhds hx) fun z hz => (hji.leftInvOn_invFunOn hz).symm)
    rw [← hLv _ hy] at h₂
    exact h₂.comp h₁ (by rw [hLv _ hy]; exact (hinv x hx).mdifferentiableAt (by simp))
      hLvy.mdifferentiableAt
  have hreach' : ∀ i, ReachesRow E t₂ colS κ (L '' openRounded g) (e i).1
      (regionTri h (e i).2) i.1 := fun i => ?_
  · obtain ⟨T', Ed, F₀, hdiff, hsupp, hF₀, hpts, hfig, hexact⟩ := exists_regionDiagram E ht colS
      (range (regionTri h)) hO
      (by rintro _ ⟨y, hy, rfl⟩; exact hK.lensPlace_mem ht hy) hκs
      (fun p hp q hq e' => by rw [← (hκ p hp).2, e', (hκ q hq).2]) hκo
      (fun x hx => ⟨L (j x), mem_image_of_mem L (hjr ▸ mem_image_of_mem j hx), hκj x hx⟩)
      (fun i => ((e i).1, regionTri h (e i).2)) (fun i => mem_range_self _)
      (by
        rintro top _ ⟨x, rfl⟩
        obtain ⟨i, hi⟩ := hcover (top, x)
        exact ⟨i, by rw [hi]⟩)
      hreach' T
    exact ⟨κ, T', Ed, F₀, hκj, hκ, hdiff, hsupp, hF₀,
      fun p hp => (hpts p hp).imp_right fun ⟨_, ⟨x, rfl⟩, hx⟩ => ⟨x, hx⟩, hfig, hκs, hκo,
      hexact⟩
  have hi := hreach i
  generalize (e i).1 = top, (e i).2 = x at hi ⊢
  obtain ⟨hcol, hdir, ζ, P, γ, ε, y, hP, hpP, hγ, hε, hy, hζ, hζp, hvec, hcollar⟩ := hi
  -- over a neighbourhood of the middle the chart does not depend on the height
  obtain ⟨Q, hQK, hQo, hQm⟩ := eventually_nhds_iff.1 ((hK.middle x).and (hδ.flat x))
  set P' := P ∩ ζ ⁻¹' Q
  have hP' : IsOpen P' := hζ.continuousOn.isOpen_inter_preimage hP hQo
  have hpP' : i.1.pt ∈ P' := ⟨hpP, by rwa [mem_preimage, hζp]⟩
  set c := centroid (slots n) (rowTable n (regionTri h x)) with hcdef
  set F := laneFraming (slots n) (rowTable n (regionTri h x)) with hF
  have hu0 := hK.boundary x stdSimplex.barycenter √edge
    (by rw [Real.sq_sqrt edge_pos.le, (hδ.flat x).self_of_nhds])
  rw [← (hQK _ hQm).1 0 (by simpa using edge_pos.le) |>.trans rfl,
    regionPoint_barycenter h x, ← hcdef] at hu0
  have hcentre : planeChart K (δ x stdSimplex.barycenter) = (c.re, c.im) := by
    simp [planeChart, hu0]
  have hKζ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ (planeChart K ∘ ζ) P' := fun z hz =>
    ((hK.planeChart_regular (hQK _ hz.2).2).1.contMDiffAt.comp_contMDiffWithinAt z
      ((hζ z hz.1).mono inter_subset_left))
  refine ⟨hcol, hdir, planeChart K ∘ ζ, P', (E.margin - t₂) / (2 * √edge) * γ, ε,
    y * -(straightScale n * F.im), hP', hpP',
    mul_pos (div_pos (sub_pos.2 ht) (mul_pos two_pos (Real.sqrt_pos.2 edge_pos))) hγ, hε,
    mul_pos hy (neg_pos.2 (mul_neg_of_pos_of_neg (straightScale_pos n)
      (Stages.laneFraming_rowTable_im_neg _))), hKζ, ?_, ?_, fun z hz u hu => ?_⟩
  · simp only [Function.comp_apply, hζp, hcentre]
    show seamRead E c = _
    rw [(seamRead_eventuallyEq E (regionTri h x)).self_of_nhds]
    simp [← hcdef, seamPlace, slant]
  · have hR : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun q : ℝ × ℝ => seamRead E ⟨q.1, q.2⟩) ((planeChart K ∘ ζ) i.1.pt) :=
      ((contDiff_seamRead_pair E).differentiable (by simp) _).mdifferentiableAt
    rw [show (fun z => seamRead E ⟨((planeChart K ∘ ζ) z).1, ((planeChart K ∘ ζ) z).2⟩) =
      (fun q : ℝ × ℝ => seamRead E ⟨q.1, q.2⟩) ∘ (planeChart K ∘ ζ) from rfl,
      mfderiv_comp_apply _ hR ((hKζ.contMDiffAt (hP'.mem_nhds hpP')).mdifferentiableAt
        (by simp)) _, hvec, mfderiv_eq_fderiv]
    simp only [Function.comp_apply, hζp, hcentre]
    refine ((fderiv ℝ (fun q : ℝ × ℝ => seamRead E ⟨q.1, q.2⟩) (c.re, c.im)).map_smul y _).trans ?_
    simp [F, c, fderiv_seamRead_laneFraming]
  · have hint : N.outCollar (halfLineMk u, z) ∈ Ω := by
      show _ ∈ (𝓡∂ (2 + 1)).interior N.carrier
      rw [← ModelWithCorners.compl_boundary, mem_compl_iff, N.boundary_eq]
      rintro (⟨p, -, hp⟩ | ⟨p, hp₀, hp⟩)
      · exact N.disjoint_range.le_bot ⟨⟨p, hp⟩, mem_range_self _⟩
      · obtain rfl := N.injective_outCollar hp
        have : max u 0 = 0 := by simpa [halfLineMk] using hp₀
        exact (max_eq_left hu.1.le ▸ hu.1.ne') this
    have hjm : j (N.outCollar (halfLineMk u, z)) ∈ openRounded g :=
      hjr ▸ mem_image_of_mem j hint
    have hval := hcollar z hz.1 u hu
    set t := if top then √edge - γ * u else γ * u - √edge
    have ht2 : t ^ 2 ≤ edge := by
      rw [hval] at hjm
      exact (hjm.le).trans (Canon.HandlebodyProfile.profile_le_edge g _)
    have hKt : K ((ζ z).1, (ζ z).2, t) = K ((ζ z).1, (ζ z).2, 0) :=
      ((hQK _ hz.2).1 t ht2).trans ((hQK _ hz.2).1 0 (by simpa using edge_pos.le)).symm
    have key : ((((planeChart K ∘ ζ) z).1, ((planeChart K ∘ ζ) z).2,
        if top then t₂ + (E.margin - t₂) / (2 * √edge) * γ * u
          else E.margin - (E.margin - t₂) / (2 * √edge) * γ * u) : ℝ × ℝ × ℝ) =
        L (j (N.outCollar (halfLineMk u, z))) := by
      rw [hval]
      simp only [L, lensPlace, hKt, planeChart, Function.comp_apply]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      have hs : √edge ≠ 0 := (Real.sqrt_pos.2 edge_pos).ne'
      show _ = slabTime t₂ E.margin t
      cases top <;> simp [t, slabTime] <;> field_simp <;> ring
    rw [key]
    exact ⟨mem_image_of_mem L hjm, hκj _ hint⟩

end FieldTheoryResults.Orbifold

end
