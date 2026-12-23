/-
The product of the triangular regions at the tops of a slide.
-/
import Canon.Lemmas.FloerAnalysis.HS.CrossedSmallTriangles
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SlideTopBands
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SlideTopPants
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SlideTopTests
import Canon.Lemmas.FloerAnalysis.HS.Proofs.StrandDirections
import Canon.Lemmas.FloerAnalysis.HS.Proofs.StrandFrontier
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleData
import Canon.Lemmas.FloerAnalysis.HS.SlideTopCorners
import Canon.Lemmas.FloerAnalysis.Triangle.Multiplicity

/-!
# The triangle at the tops of a slide

The regions of all circles are disjoint, as they lie in their bands.  Their product is a class of
triangles at three generators, the first the top corners of the cores and the slid family, the
last the top of the cores and the translates.  It has index zero and multiplicity zero off the
regions, for the complex structure it holds exactly one triangle in the classes that vanish off
the regions, and the regions leave free the test points that recognise it.  Off any two of the
three families each region reaches its frontier, so the points off the regions and the circles
meet every region of each of the three pairs.

## Main results

* `FloerAnalysis.HS.SlideBase.exists_topTriangle`: the triangle, with its regions.
-/

noncomputable section

open Set Metric Function Complex HeegaardFloer HeegaardFloer.ClassMaslov
open HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

namespace FloerAnalysis.HS.SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K) {η : ℝ}

/-- The sides of a region at the tops lie on its circles. -/
theorem IsTopRegion.mem_range {l : Fin D.d} {X E : Set D.Surface} {Φ : D.Surface → ℂ}
    {Ψ : ℂ → D.Surface} {φ : OpenPartialHomeomorph D.Surface ℂ}
    (h : B.IsTopRegion η l X E Φ Ψ φ) :
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → Ψ z ∈ range (B.coreCurve l)) ∧
    (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → Ψ z ∈ range (B.slidFamily l)) ∧
    ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → Ψ z ∈ range (B.translateCurve η l) := by
  obtain ⟨σa, σb, σc, La, Lb, Lc, e⟩ := h.edges
  have hpi := Real.pi_pos
  have key : ∀ z : ℂ, ‖z‖ = 1 → Complex.exp (z.arg * Complex.I) = z := fun z hz => by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  refine ⟨fun z hz hre => ⟨_, (e.param_a z.arg
    (abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hre))).trans (by rw [key z hz])⟩,
    fun z hz hre him => ?_, fun z hz hre him =>
      ⟨_, (e.param_c z.arg ?_).trans (by rw [key z hz])⟩⟩
  · set α := (-z).arg
    have h0 : 0 ≤ α := Complex.arg_nonneg_iff.2 (by simpa using him)
    have h1 : α ≤ π / 2 :=
      (abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 (by simpa using hre))).2
    refine ⟨_, (e.param_b (α + π) ⟨by linarith, by linarith⟩).trans ?_⟩
    congr 1
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, key _ (by simpa using hz)]
    ring
  · refine ⟨?_, Complex.arg_le_pi z⟩
    by_contra hlt
    push Not at hlt
    have h1 : z.re = Real.cos z.arg := by
      rw [Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)), hz, div_one]
    have h2 := Real.cos_pos_of_mem_Ioo (x := z.arg)
      ⟨by linarith [Complex.arg_nonneg_iff.2 him], hlt⟩
    linarith

/-- **A region that the cores meet only in its short side** reaches its frontier off them and
either of the two other families, as these share finitely many points. -/
theorem IsTopRegion.reachesFrontier {l : Fin D.d} {X E : Set D.Surface} {Φ : D.Surface → ℂ}
    {Ψ : ℂ → D.Surface} {φ : OpenPartialHomeomorph D.Surface ℂ}
    (h : B.IsTopRegion η l X E Φ Ψ φ) (hE : circleSet B.coreCurve ∩ X ⊆ E)
    (hfin : (circleSet B.slidFamily ∩ circleSet (B.translateCurve η)).Finite) :
    ReachesFrontier (circleSet B.coreCurve ∪ circleSet B.slidFamily) X ∧
      ReachesFrontier (circleSet B.coreCurve ∪ circleSet (B.translateCurve η)) X := by
  have hR := h.region
  have hcore : ∀ z ∈ closedBall (0 : ℂ) 1, Ψ z ∈ circleSet B.coreCurve → ‖z‖ = 1 ∧ 0 ≤ z.re :=
    fun z hz hm => hR.right_inv z hz ▸
      hR.side_right _ (hR.inv_mapsTo hz) (hE ⟨hm, hR.inv_mapsTo hz⟩)
  have hball : ∀ z ∈ ball (0 : ℂ) 1, Ψ z ∉ circleSet B.coreCurve ∧
      Ψ z ∉ circleSet B.slidFamily ∪ circleSet (B.translateCurve η) := fun z hz => by
    have hz' := ball_subset_closedBall hz
    refine ⟨fun hm => (mem_ball_zero_iff.1 hz).ne (hcore z hz' hm).1, fun hm => ?_⟩
    have := (hR.side_left _ (hR.inv_mapsTo hz') hm).1
    rw [hR.right_inv z hz'] at this
    exact (mem_ball_zero_iff.1 hz).ne this
  -- an arc on either of the two other families leaves the third one
  have harc : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ U V : Set D.Surface, (U ∩ V).Finite →
      (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ σ * z.im → Ψ z ∈ V) →
      ∃ z : ℂ, ‖z‖ = 1 ∧ Ψ z ∉ circleSet B.coreCurve ∪ U := by
    intro σ hσ U V hUV hV
    set f : ℝ → ℂ := fun t => ⟨-√(1 - t ^ 2), σ * t⟩
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hf : ∀ t ∈ Ioo (0 : ℝ) 1, ‖f t‖ = 1 ∧ (f t).re < 0 ∧ 0 ≤ σ * (f t).im := fun t ht => by
      have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      refine ⟨?_, neg_lt_zero.2 (Real.sqrt_pos.2 h1), ?_⟩
      · have hs := Real.mul_self_sqrt h1.le
        rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
        linear_combination hs + t * t * hσσ
      · show 0 ≤ σ * (σ * t)
        rw [← mul_assoc, hσσ, one_mul]
        exact ht.1.le
    have hcb : ∀ t ∈ Ioo (0 : ℝ) 1, f t ∈ closedBall (0 : ℂ) 1 := fun t ht =>
      mem_closedBall_zero_iff.2 (hf t ht).1.le
    obtain ⟨t, ht, htU⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, Ψ (f t) ∉ U := by
      by_contra hall
      push Not at hall
      have hinj : InjOn (fun t => Ψ (f t)) (Ioo 0 1) := fun t ht t' ht' e => by
        have h' := congrArg Complex.im ((hR.right_inv _ (hcb t ht)).symm.trans
          ((congrArg Φ e).trans (hR.right_inv _ (hcb t' ht'))))
        simpa [f, show σ ≠ 0 from fun h0 => by simp [h0] at hσσ] using h'
      refine ((Ioo_infinite zero_lt_one).image hinj) (hUV.subset ?_)
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨hall t ht, hV _ (hf t ht).1 (hf t ht).2.1.le (hf t ht).2.2⟩
    exact ⟨f t, (hf t ht).1, fun hm => hm.elim
      (fun hm => (hcore _ (hcb t ht) hm).2.not_gt (hf t ht).2.1) htU⟩
  obtain ⟨-, hb, hc⟩ := h.mem_range
  constructor <;> refine reachesFrontier_of_region hR (fun z hz hm => hm.elim (hball z hz).1 ?_) ?_
  · exact fun hm => (hball z hz).2 (Or.inl hm)
  · exact harc 1 (Or.inl rfl) _ _ hfin fun z h1 h2 h3 =>
      mem_iUnion.2 ⟨l, hc z h1 h2 (by linarith)⟩
  · exact fun hm => (hball z hz).2 (Or.inr hm)
  · exact harc (-1) (Or.inr rfl) _ _ (inter_comm _ _ ▸ hfin) fun z h1 h2 h3 =>
      mem_iUnion.2 ⟨l, hb z h1 h2 (by linarith)⟩

/-- **The triangle at the tops**, with its regions.  Its vertices are the top corners of the cores
and the slid family, a generator, and the top of the cores and the translates; the points off the
regions and the circles meet every region of each pair. -/
theorem exists_topTriangle (hw : range D.w ⊆ K) (hη : η ∈ Ioc 0 (1 / 16))
    {a : Fin D.d → Circle → D.Surface} (hc : ∀ i, IsDiagramFamily D (B.families a η i))
    (hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j))
    (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
      range (B.families a η i m) ∩ range (B.families a η j m') ∩
        range (B.families a η l m'') = ∅) :
    ∃ (θ : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 2)
      (θ' : (familiesQuadruple D (B.families a η) hc hx h3).Generator 2 3)
      (θ'' : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 3)
      (X : Set D.Surface),
      θ''.1 = SymmetricProductSpace.mk (topPoint B.band 0 (0, η)) ∧
      (∃ top, B.IsTopCorners top ∧ θ.1 = SymmetricProductSpace.mk top) ∧
      IsClosed X ∧ Disjoint X K ∧ B.AvoidsTopTests η X ∧
      Xᶜ ⊆ closure (Xᶜ ∩ (⋃ i, ⋃ m, range (B.families a η i m))ᶜ) ∧
      MeetsEveryRegion (range ∘ B.families a η 1) (range ∘ B.families a η 2)
        (Xᶜ ∩ (⋃ i, ⋃ m, range (B.families a η i m))ᶜ) ∧
      MeetsEveryRegion (range ∘ B.families a η 2) (range ∘ B.families a η 3)
        (Xᶜ ∩ (⋃ i, ⋃ m, range (B.families a η i m))ᶜ) ∧
      MeetsEveryRegion (range ∘ B.families a η 1) (range ∘ B.families a η 3)
        (Xᶜ ∩ (⋃ i, ⋃ m, range (B.families a η i m))ᶜ) ∧
      ∃ (ψ₀ : TriangleClass (torus (range ∘ B.families a η 1)) (torus (range ∘ B.families a η 2))
          (torus (range ∘ B.families a η 3)) θ.1 θ'.1 θ''.1)
        (u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
        IsWFreeTriangle D.w ψ₀ ∧
        IsTriangleIndex (range ∘ B.families a η 1) (range ∘ B.families a η 2)
          (range ∘ B.families a η 3) ψ₀ 0 ∧
        (∀ p ∉ X, IsTriangleMultiplicity p ψ₀ 0) ∧
        {w | ∃ ψ : TriangleClass (torus (range ∘ B.families a η 1))
            (torus (range ∘ B.families a η 2)) (torus (range ∘ B.families a η 3)) θ.1 θ'.1 θ''.1,
          (∀ p ∈ Xᶜ ∩ (⋃ i, ⋃ m, range (B.families a η i m))ᶜ,
              IsTriangleMultiplicity p ψ 0) ∧
            w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (fun _ => StandardDisk.smulI 0) ψ} = {u₀} ∧
        ∃ (R E : Fin D.d → Set D.Surface) (Φ : Fin D.d → D.Surface → ℂ)
          (Ψ : Fin D.d → ℂ → D.Surface) (φ : Fin D.d → OpenPartialHomeomorph D.Surface ℂ),
          (∀ l, B.IsTopRegion η l (R l) (E l) (Φ l) (Ψ l) (φ l)) ∧
          Pairwise (Function.onFun Disjoint R) ∧ (⋃ l, R l) = X ∧
          ∀ z, u₀ z = SymmetricProductSpace.mk fun l => Ψ l z := by
  classical
  have hfam : ∀ i, CurveFamily.IsCurveFamily (B.families a η i) := fun i =>
    Diag.isCurveFamily_of_isSmoothEmbedding (hc i).isSmoothEmbedding (hc i).disjoint
  have hfin : (circleSet B.slidFamily ∩ circleSet (B.translateCurve η)).Finite :=
    (familiesQuadruple D (B.families a η) hc hx h3).finite_inter (i := 2) (j := 3) (by decide)
  -- regions with the test facts
  have hsel : ∀ l, ∃ (X E : Set D.Surface) (Φ : D.Surface → ℂ) (Ψ : ℂ → D.Surface)
      (φ : OpenPartialHomeomorph D.Surface ℂ), B.IsTopRegion η l X E Φ Ψ φ ∧
      ((l ≠ B.kept ∧ l ≠ B.slid) → ∃ α : ℝ, Injective (fun c => modelHeight η c α) ∧
        ∀ θ ∈ ({α, α + π} : Set ℝ), ∀ y : ℝ, |y| < 1 → B.band l (θ, y) ∉ X) ∧
      ((l = B.kept ∨ l = B.slid) → (∀ x : ℝ, (x : ℂ) ∈ B.window → B.chart x ∈ X →
          x ∈ Icc (B.modelLeft η 3 l) (B.modelLeft η 2 l)) ∧
        ∃ z ∈ B.window, B.chart z ∈ B.shell l '' {p | |p.2| < 1} ∧ B.chart z ∉ X ∧
          roundForm (B.modelLeft η 3 l) (B.modelRight η 3 l) z < 0 ∧
          0 < roundForm (B.modelLeft η 1 l) (B.modelRight η 1 l) z ∧
          0 < roundForm (B.modelLeft η 2 l) (B.modelRight η 2 l) z) ∧
      (Ψ (-I) ∈ range (B.coreCurve l) ∩ range (B.slidFamily l) ∧
        (l ≠ B.kept → l ≠ B.slid → Ψ (-I) = topPoint B.band 0 (1 / 8, 0) l) ∧
        ((l = B.kept ∨ l = B.slid) → ∃ z ∈ B.window, Ψ (-I) = B.chart z ∧ 0 < z.im)) ∧
      ReachesFrontier (circleSet B.coreCurve ∪ circleSet B.slidFamily) X ∧
      ReachesFrontier (circleSet B.coreCurve ∪ circleSet (B.translateCurve η)) X := fun l => by
    by_cases hl : l = B.kept ∨ l = B.slid
    · obtain ⟨X, E, Φ, Ψ, φ, h, hz, hr₁, hr₂, ht⟩ := B.exists_pantsTopRegion hη hl
        (hfam 1) (hfam 2) (hfam 3) (hx 1 2 (by decide)) (hx 2 3 (by decide)) (hx 1 3 (by decide))
      exact ⟨X, E, Φ, Ψ, φ, h, fun h' => absurd hl (not_or.2 h'), fun _ => ht,
        ⟨⟨h.mem_range.1 _ (by simp) (by simp), h.mem_range.2.1 _ (by simp) (by simp) (by simp)⟩,
          fun h1 h2 => absurd hl (not_or.2 ⟨h1, h2⟩), fun _ => hz⟩, hr₁, hr₂⟩
    · obtain ⟨X, E, Φ, Ψ, φ, h, hE, hz, ht⟩ :=
        B.exists_bandTopRegion hη (not_or.1 hl).1 (not_or.1 hl).2
      exact ⟨X, E, Φ, Ψ, φ, h, fun _ => ht, fun h' => absurd h' hl,
        ⟨⟨h.mem_range.1 _ (by simp) (by simp), h.mem_range.2.1 _ (by simp) (by simp) (by simp)⟩,
          fun _ _ => hz, fun h' => absurd h' hl⟩, IsTopRegion.reachesFrontier B h hE hfin⟩
  choose Xl El Φ Ψ φ hreg hband hpant hcorner hfront₁ hfront₂ using hsel
  choose σa σb σc La Lb Lc hedge using fun l => (hreg l).edges
  have hdisj : Pairwise (Function.onFun Disjoint Xl) := fun i j hij => by
    refine disjoint_left.2 fun x hi hj => hij ?_
    obtain ⟨p, hp, rfl⟩ := (hreg i).subset_band hi
    obtain ⟨q, hq, e⟩ := (hreg j).subset_band hj
    exact B.isBandFamily_shell.eq_of_apply_eq i j p q hp hq e.symm
  set E : Set D.Surface := ⋃ l, El l
  set X : Set D.Surface := ⋃ l, Xl l
  have hXlc : ∀ l, IsClosed (Xl l) := fun l =>
    ((hreg l).region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hreg l).region.inv_continuousOn).isClosed
  have hXc : IsClosed X := isClosed_iUnion_of_finite hXlc
  have hXK : Disjoint X K := disjoint_iUnion_left.2 fun l => disjoint_left.2 fun x hx hK => by
    obtain ⟨p, hp, rfl⟩ := (hreg l).subset_band hx
    exact B.isBandFamily_shell.notMem l p hp hK
  have hown : ∀ l, ∀ p ∈ Xl l, p ∈ E → p ∈ El l := by
    intro l p hp hpE
    obtain ⟨m, hm⟩ := mem_iUnion.1 hpE
    obtain rfl : l = m := by
      by_contra hne
      exact disjoint_left.1 (hdisj hne) hp ((hreg m).side_subset hm).2
    exact hm
  have hR : ∀ l, IsTriangleRegion (Xl l) E
      ((⋃ j, range (B.slidFamily j)) ∪ ⋃ j, range (B.translateCurve η j)) (Φ l) (Ψ l) := fun l =>
    { (hreg l).region with
      side_right := fun p hp hpE => (hreg l).region.side_right p hp (hown l p hp hpE) }
  have hrest : IsClosed (((⋃ j, range (B.coreCurve j)) ∩ ⋃ l, Xl l) \ E) := by
    have he : ((⋃ j, range (B.coreCurve j)) ∩ ⋃ l, Xl l) \ E =
        ⋃ l, (circleSet B.coreCurve ∩ Xl l) \ El l := by
      ext p
      constructor
      · rintro ⟨⟨hp, hl⟩, hpE⟩
        obtain ⟨l, hl⟩ := mem_iUnion.1 hl
        exact mem_iUnion.2 ⟨l, ⟨hp, hl⟩, fun h => hpE (mem_iUnion.2 ⟨l, h⟩)⟩
      · intro hp'
        obtain ⟨l, ⟨hp, hl⟩, hpE⟩ := mem_iUnion.1 hp'
        exact ⟨⟨hp, mem_iUnion.2 ⟨l, hl⟩⟩, fun h => hpE (hown l p hl h)⟩
    rw [he]
    exact isClosed_iUnion_of_finite fun l => (hreg l).isClosed_rest
  -- the vertices
  have hI : ‖(-I : ℂ)‖ = 1 ∧ ‖(-1 : ℂ)‖ = 1 ∧ ‖(I : ℂ)‖ = 1 := by simp
  let θ : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 2 :=
    ⟨SymmetricProductSpace.mk fun l => Ψ l (-I),
      ⟨_, fun l => (hreg l).mem_range.1 _ hI.1 (by simp), rfl⟩,
      ⟨_, fun l => (hreg l).mem_range.2.1 _ hI.1 (by simp) (by simp), rfl⟩⟩
  let θ' : (familiesQuadruple D (B.families a η) hc hx h3).Generator 2 3 :=
    ⟨SymmetricProductSpace.mk fun l => Ψ l (-1),
      ⟨_, fun l => (hreg l).mem_range.2.1 _ hI.2.1 (by simp) (by simp), rfl⟩,
      ⟨_, fun l => (hreg l).mem_range.2.2 _ hI.2.1 (by simp) (by simp), rfl⟩⟩
  let θ'' : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 3 :=
    ⟨SymmetricProductSpace.mk fun l => Ψ l I,
      ⟨_, fun l => (hreg l).mem_range.1 _ hI.2.2 (by simp), rfl⟩,
      ⟨_, fun l => (hreg l).mem_range.2.2 _ hI.2.2 (by simp) (by simp), rfl⟩⟩
  -- the test points
  have htests : B.AvoidsTopTests η X := by
    refine ⟨iUnion_subset fun l => (hreg l).subset_skeleton, fun l h1 h2 => ?_, fun x hxW hxX => ?_,
      fun l hl => ?_⟩
    · obtain ⟨α, hinj, hα⟩ := hband l ⟨h1, h2⟩
      refine ⟨α, hinj, fun θ hθ y hy hyX => ?_⟩
      have hy' : |y| < 1 := abs_lt.2 hy
      obtain ⟨m, hm⟩ := mem_iUnion.1 hyX
      obtain ⟨q, hq, e⟩ := (hreg m).subset_band hm
      rw [B.band_of_ne h2] at e
      obtain rfl := B.isBandFamily_shell.eq_of_apply_eq m l q (θ, y) hq hy' e
      exact hα θ hθ y hy' hm
    · obtain ⟨m, hm⟩ := mem_iUnion.1 hxX
      by_cases hmp : m = B.kept ∨ m = B.slid
      · exact ⟨m, hmp, (hpant m hmp).1 x hxW hm⟩
      · obtain ⟨q, hq, e⟩ := (hreg m).subset_band hm
        exact absurd ⟨(x : ℂ), hxW, e.symm⟩
          (B.shell_window m (not_or.1 hmp).1 (not_or.1 hmp).2 q hq)
    · obtain ⟨-, z, hzW, ⟨q, hq, hzq⟩, hzX, hforms⟩ := hpant l hl
      refine ⟨z, hzW, fun hmem => ?_, hforms⟩
      obtain ⟨m, hm⟩ := mem_iUnion.1 hmem
      obtain ⟨q', hq', e⟩ := (hreg m).subset_band hm
      obtain rfl := B.isBandFamily_shell.eq_of_apply_eq m l q' q hq' hq (e.trans hzq.symm)
      exact hzX hm
  have hdense : Xᶜ ⊆ closure (Xᶜ ∩ (⋃ i, ⋃ m, range (B.families a η i m))ᶜ) :=
    (familiesQuadruple D (B.families a η) hc hx h3).dense_compl_curves.open_subset_closure_inter
      hXc.isOpen_compl
  have hoff : ∀ {p : D.Surface}, p ∈ Xᶜ ∩ (⋃ i, ⋃ m, range (B.families a η i m))ᶜ →
      ∀ i : Fin 4, p ∉ ⋃ m, range (B.families a η i m) := fun hp i h =>
    hp.2 (mem_iUnion.2 ⟨i, h⟩)
  obtain ⟨u, h, hu, -, huniq⟩ := setOf_crossedTriangle_eq (a := range ∘ B.coreCurve)
    (b := range ∘ B.slidFamily) (c := range ∘ B.translateCurve η) hR
    (fun z h1 h2 => ⟨_, fun l => (hreg l).mem_range.1 z h1 h2, rfl⟩)
    (fun z h1 h2 h3 => ⟨_, fun l => (hreg l).mem_range.2.1 z h1 h2 h3, rfl⟩)
    (fun z h1 h2 h3 => ⟨_, fun l => (hreg l).mem_range.2.2 z h1 h2 h3, rfl⟩)
    (x := θ.1) (y := θ'.1) (v := θ''.1) rfl rfl rfl hdisj
    (isClosed_iUnion_of_finite fun l => (hreg l).isCompact_side.isClosed) hrest
    (fun l => mem_iUnion.2 ⟨l, (hreg l).vertex_mem⟩)
    (D := Xᶜ ∩ (⋃ i, ⋃ m, range (B.families a η i m))ᶜ) hdense
    (fun p hp => hoff hp 1) (fun p hp => hoff hp 2) (fun p hp => hoff hp 3)
    (fun p hp l hl => hp.1 (mem_iUnion.2 ⟨l, hl⟩))
  have hmult : ∀ p ∉ X, IsTriangleMultiplicity p
      (Quot.mk _ ⟨u, h⟩ : TriangleClass (torus (range ∘ B.coreCurve))
        (torus (range ∘ B.slidFamily)) (torus (range ∘ B.translateCurve η)) θ.1 θ'.1 θ''.1) 0 := by
    intro p hp
    obtain ⟨u', h', hu', -, hm'⟩ := exists_smallTriangle (a := range ∘ B.coreCurve)
      (b := range ∘ B.slidFamily) (c := range ∘ B.translateCurve η)
      (fun z h1 h2 => ⟨_, fun l => (hreg l).mem_range.1 z h1 h2, rfl⟩)
      (fun z h1 h2 h3 => ⟨_, fun l => (hreg l).mem_range.2.1 z h1 h2 h3, rfl⟩)
      (fun z h1 h2 h3 => ⟨_, fun l => (hreg l).mem_range.2.2 z h1 h2 h3, rfl⟩)
      (x := θ.1) (y := θ'.1) (v := θ''.1) rfl rfl rfl hR
    obtain rfl : u' = u := ContinuousMap.ext fun z => (hu' z).trans (hu z).symm
    exact hm' p fun l hl => hp (mem_iUnion.2 ⟨l, hl⟩)
  have hcl : ∀ (i : Fin 4) k, IsClosed ((range ∘ B.families a η i) k) := fun i k =>
    (isCompact_range ((hfam i).continuous k)).isClosed
  -- off the slid family and the translates a region reaches the middle of its short side
  have hfront₃ : ∀ l,
      ReachesFrontier (circleSet B.slidFamily ∪ circleSet (B.translateCurve η)) (Xl l) := by
    intro l
    refine reachesFrontier_of_region (hreg l).region (fun z hz hm => ?_) ⟨1, by simp, fun hm => ?_⟩
    · have hz' := ball_subset_closedBall hz
      have := ((hreg l).region.side_left _ ((hreg l).region.inv_mapsTo hz') hm).1
      rw [(hreg l).region.right_inv z hz'] at this
      exact (mem_ball_zero_iff.1 hz).ne this
    · have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
      have := ((hreg l).region.side_left _ ((hreg l).region.inv_mapsTo h1) hm).2
      rw [(hreg l).region.right_inv _ h1] at this
      norm_num at this
  refine ⟨θ, θ', θ'', X, congrArg SymmetricProductSpace.mk (funext fun l => (hreg l).top),
    ⟨fun l => Ψ l (-I), hcorner, rfl⟩, hXc, hXK, htests, hdense,
    meetsEveryRegion_of_reachesFrontier (hcl 1) (hcl 2) hXlc hdisj (iUnion_union_distrib _ _).symm
      hfront₁ hdense,
    meetsEveryRegion_of_reachesFrontier (hcl 2) (hcl 3) hXlc hdisj (iUnion_union_distrib _ _).symm
      hfront₃ hdense,
    meetsEveryRegion_of_reachesFrontier (hcl 1) (hcl 3) hXlc hdisj (iUnion_union_distrib _ _).symm
      hfront₂ hdense,
    Quot.mk _ ⟨u, h⟩, u, ?_, ?_, hmult, huniq, Xl, El, Φ, Ψ, φ, hreg, hdisj, rfl, hu⟩
  · intro i n
    have hwX : D.w i ∉ X := fun hm => disjoint_left.1 hXK hm (hw (mem_range_self i))
    have hwc : ∀ j : Fin 4, ∀ k, D.w i ∉ range (B.families a η j k) := fun j k e =>
      (hc j).w_notMem i (mem_iUnion.2 ⟨k, e⟩)
    refine ⟨fun hn => isTriangleMultiplicity_unique
      (fun k => ⟨hwc 1 k, hwc 2 k, hwc 3 k⟩) hn (hmult _ hwX), ?_⟩
    rintro rfl
    exact hmult _ hwX
  · exact isTriangleIndex_of_edgeTurns (fun l => hR l) hdisj hu h
      (fun l => (hreg l).mem_maximalAtlas) (fun l => (hreg l).subset_source)
      (Diag.isCurveFamily_of_isSmoothEmbedding (hc 1).isSmoothEmbedding (hc 1).disjoint)
      (Diag.isCurveFamily_of_isSmoothEmbedding (hc 2).isSmoothEmbedding (hc 2).disjoint)
      (Diag.isCurveFamily_of_isSmoothEmbedding (hc 3).isSmoothEmbedding (hc 3).disjoint)
      hedge

end FloerAnalysis.HS.SlideBase

end
