/-
Classes from the top generator of circles that bound lenses in pairs.
-/
import Canon.Lemmas.FloerAnalysis.BP.CrossingMeasure
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.HS.SideDomains
import Canon.Lemmas.FloerAnalysis.HS.StraighteningCoordinates
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.HeegaardFloer.Degree
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# Lenses and top generators

A lens of a lower and an upper circle is a disc region with its closure on itself and these two
circles, at whose first corner it is the quarter `0` and at whose second corner the quarter `3` of
a positive chart.  When the circles of a diagram meet only in pairs, in the two corners of a lens
each, the first corners make a generator from which the sums of lenses lead to every other
generator, with index the number of the lenses used.

## Main definitions

* `FloerAnalysis.HS.IsLens`: lenses.

## Main results

* `FloerAnalysis.HS.exists_lensCorner`: the chart at a corner given by two functions.
* `FloerAnalysis.HS.exists_class_of_lenses`: the classes.
-/

open Set Filter Topology Metric Manifold3 HeegaardFloer Complex
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.HS

/-- The set `R` is the quarter `q` of a positive chart at `p` in which `A` and `B` are the
axes. -/
def IsCornerQuarter {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (A B R : Set S) (p : S)
    (q : ZMod 4) : Prop :=
  ∃ Ψ : OpenPartialHomeomorph S ℂ, IsStraightening 1 p Ψ ∧
    (∀ x ∈ Ψ.source, (x ∈ A ↔ (Ψ x).im = 0) ∧ (x ∈ B ↔ (Ψ x).re = 0)) ∧
    ∀ k, quadrantPoint (CornerChart.onUniv Ψ) k ∈ R ↔ k = q

/-- The region `R` is a lens of the circles number `i` with the corners `top` and `bot`. -/
structure IsLens (D : PointedDiagram) (i : Fin D.d) (R : Set D.Surface) (top bot : D.Surface) :
    Prop where
  mem_regions : R ∈ regions (range ∘ D.lower) (range ∘ D.upper)
  euler : AlgebraicTopology.eulerCharacteristic ↥R = 1
  closure_subset : closure R ⊆ R ∪ (range (D.lower i) ∪ range (D.upper i))
  inter_eq : range (D.lower i) ∩ range (D.upper i) = {top, bot}
  ne : top ≠ bot
  isCornerQuarter_top : IsCornerQuarter (circleSet D.lower) (circleSet D.upper) R top 0
  isCornerQuarter_bot : IsCornerQuarter (circleSet D.lower) (circleSet D.upper) R bot 3

/-- **The chart at a corner.**  Where in coordinates `φ` the two sets are the zeros of `u` and
`v` and the third is `u < 0 < v`, the latter is a quarter of a positive chart, with the number
given by the orientations of `φ` and of `(u, v)`. -/
theorem exists_lensCorner {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {φ : ℂ → S} {O : Set ℂ} (hO : IsOpen O) (hφ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ O)
    (hinj : InjOn φ O) {z₀ : ℂ} (hz₀ : z₀ ∈ O) {u v : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hu0 : u z₀ = 0) (hv0 : v z₀ = 0) {e : ℝ} (he : e = 1 ∨ e = -1)
    {q : ZMod 4} (hq : q = if e = 1 then 0 else 3)
    (hdet : 0 < e * ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z₀ : ℂ →L[ℝ] ℂ).det *
      (fderiv ℝ u z₀ 1 * fderiv ℝ v z₀ I - fderiv ℝ u z₀ I * fderiv ℝ v z₀ 1)))
    {A B R : Set S} (hnear : ∀ᶠ z in 𝓝 z₀, (φ z ∈ A ↔ u z = 0) ∧ (φ z ∈ B ↔ v z = 0) ∧
      (φ z ∈ R ↔ u z < 0 ∧ 0 < v z)) :
    IsCornerQuarter A B R (φ z₀) q := by
  set F : ℂ → ℂ := fun z => Complex.equivRealProdCLM.symm (v z, -(e * u z)) with hF
  have hFs : ContDiff ℝ ∞ F :=
    Complex.equivRealProdCLM.symm.contDiff.comp (hv.prodMk (contDiff_const.mul hu).neg)
  have hF0 : F z₀ = 0 := by simp [hF, hu0, hv0]
  have hd : HasFDerivAt F (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((fderiv ℝ v z₀).prod (-(e • fderiv ℝ u z₀)))) z₀ :=
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp z₀
      (((hv.differentiable (by simp)) z₀).hasFDerivAt.prodMk
        ((((hu.differentiable (by simp)) z₀).hasFDerivAt.const_mul e).neg))
  have hF' : (fderiv ℝ F z₀).det =
      e * (fderiv ℝ u z₀ 1 * fderiv ℝ v z₀ I - fderiv ℝ u z₀ I * fderiv ℝ v z₀ 1) := by
    rw [hd.fderiv, ModelDisk.clm_det]
    simp [ModelDisk.clmHol, ModelDisk.clmAnti, normSq_apply]
    ring
  obtain ⟨Ψ, r, hr, hΨ, hsrc⟩ := exists_straightening_coordinates hO hφ hinj hz₀ hFs hF0
    (by rw [hF', mul_left_comm]; exact hdet) hnear
  have hval : ∀ x ∈ Ψ.source, ∃ a b : ℝ, (x ∈ A ↔ a = 0) ∧ (x ∈ B ↔ b = 0) ∧
      (x ∈ R ↔ a < 0 ∧ 0 < b) ∧ (Ψ x).re = r⁻¹ * b ∧ (Ψ x).im = -(r⁻¹ * (e * a)) := by
    intro x hx
    obtain ⟨z, -, ⟨hA, hB, hR⟩, rfl, hΨx⟩ := hsrc x hx
    refine ⟨u z, v z, hA, hB, hR, ?_, ?_⟩ <;> rw [hΨx] <;> simp [hF]
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  refine ⟨Ψ, hΨ, fun x hx => ?_, fun k => ?_⟩
  · obtain ⟨a, b, hA, hB, -, hre, him⟩ := hval x hx
    simp [hA, hB, hre, him, hr.ne', he0]
  set w : ℂ := (1 + I) / 2 * I ^ k.val with hw
  have hwball : w ∈ Ψ.target := by
    rw [hΨ.target_eq]
    exact sector_subset_ball k (CornerChart.middle_mem_sector k)
  have hk : quadrantPoint (CornerChart.onUniv Ψ) k = Ψ.symm w :=
    CornerChart.onUniv_symm_apply Ψ _
  obtain ⟨a, b, -, -, hR, hre, him⟩ := hval _ (Ψ.map_target hwball)
  rw [Ψ.right_inv hwball] at hre him
  rw [hk, hR, hq]
  have ha : a = -(r * e * w.im) := by
    rw [him]
    rcases he with rfl | rfl <;> field_simp
  have hb : b = r * w.re := by
    rw [hre]
    field_simp
  rw [ha, hb]
  rcases quarter_cases k with rfl | rfl | rfl | rfl <;> rcases he with rfl | rfl <;>
    norm_num [hw, hr, show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
      show (3 : ZMod 4).val = 3 from rfl, pow_succ] <;>
    first
      | decide
      | exact iff_of_false (by linarith) (by decide)

variable {D : PointedDiagram}

/-- A function that is the indicator of regions is constant on the components. -/
theorem mem_region_iff_of_mem_component {R : Set D.Surface}
    (hR : R ∈ regions (range ∘ D.lower) (range ∘ D.upper)) {p q : D.Surface}
    (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hq : q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p) :
    q ∈ R ↔ p ∈ R := by
  obtain ⟨x, -, rfl⟩ := hR
  constructor <;> intro h
  · rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hq]
    exact mem_connectedComponentIn hp
  · rw [connectedComponentIn_eq h]
    exact hq

/-- A lens has no quarter at a crossing of other circles. -/
theorem IsLens.quadrantPoint_notMem {i j : Fin D.d} {R : Set D.Surface} {t b : D.Surface}
    (hL : IsLens D i R t b) (hij : i ≠ j)
    (hne : ∀ i j, i ≠ j → Disjoint (range (D.lower i)) (range (D.upper j))) {p : D.Surface}
    (hp : p ∈ range (D.lower j) ∩ range (D.upper j))
    {c : OpenPartialHomeomorph (univ : Set D.Surface) ℂ}
    (hc : IsCrossingChart univ (curveUnion (range ∘ D.lower)) (curveUnion (range ∘ D.upper)) p c)
    (k : ZMod 4) : quadrantPoint c k ∉ R := by
  classical
  have hpR : p ∉ closure R := by
    intro h
    obtain ⟨x, -, hx⟩ := hL.mem_regions
    rcases hL.closure_subset h with h' | h' | h'
    · rw [← hx] at h'
      exact connectedComponentIn_subset _ _ h' (Or.inl (mem_iUnion.2 ⟨j, hp.1⟩))
    · exact disjoint_left.1 (hne i j hij) h' hp.2
    · exact disjoint_left.1 (hne j i hij.symm) hp.1 h'
  have h0 : (0 : ℂ) ∈ c.target := by rw [hc.1]; simp
  have hcont : ContinuousAt (fun z => (c.symm z : D.Surface)) 0 :=
    continuous_subtype_val.continuousAt.comp (c.continuousAt_symm h0)
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds
    (isClosed_closure.isOpen_compl.mem_nhds (by rw [mem_compl_iff, hc.2.1]; exact hpR)))
  obtain ⟨z, hz, hzε⟩ := exists_mem_sector_inter_ball k hε
  intro hk
  have h := CornerChart.apply_eq_quadrantPoint
    (f := fun x => if x ∈ R then (1 : ℤ) else 0)
    (fun x hx y hy => by simp only [mem_region_iff_of_mem_component hL.mem_regions hx hy]) hc hz
  rw [if_pos hk, if_neg fun hm => hεs hzε (subset_closure hm)] at h
  exact zero_ne_one h

/-- **Classes from the first corners.**  When the circles meet only in pairs, in the corners of
lenses free of the basepoints, classes free of the basepoints and of index at least zero lead from
the generator of the first corners to every generator. -/
theorem exists_class_of_lenses (hd : 2 ≤ D.d)
    (hne : ∀ i j, i ≠ j → Disjoint (range (D.lower i)) (range (D.upper j)))
    {R : Fin D.d → Set D.Surface} {top bot : Fin D.d → D.Surface}
    (hR : ∀ i, IsLens D i (R i) (top i) (bot i)) (hw : ∀ m i, D.w m ∉ R i) {θ : D.Generator}
    (hθ : θ.1 = SymmetricProductSpace.mk top) (y : D.Generator) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) θ.1 y.1) (μ : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ∧
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧ 0 ≤ μ := by
  classical
  have hmemt : ∀ i, top i ∈ range (D.lower i) ∩ range (D.upper i) := fun i => by
    rw [(hR i).inter_eq]; exact mem_insert _ _
  have hmemb : ∀ i, bot i ∈ range (D.lower i) ∩ range (D.upper i) := fun i => by
    rw [(hR i).inter_eq]; exact mem_insert_of_mem _ rfl
  have hidx : ∀ {p i j}, p ∈ range (D.lower i) → p ∈ range (D.lower j) → i = j :=
    fun {p i j} hi hj => by
      by_contra h
      exact disjoint_left.1 (D.lower_disjoint h) hi hj
  -- the tuple of the other generator
  obtain ⟨P, hPy, hP⟩ : ∃ P : Fin D.d → D.Surface, y.1 = SymmetricProductSpace.mk P ∧
      ∀ i, P i = top i ∨ P i = bot i := by
    obtain ⟨⟨P, hP, hPy⟩, Q, hQ, hQy⟩ := y.2
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hQy.trans hPy.symm)
    refine ⟨P, hPy.symm, fun i => ?_⟩
    have hi : Q (σ i) = P i := (congrFun hσ i).symm
    have hmem : P i ∈ range (D.lower i) ∩ range (D.upper i) := by
      refine ⟨hP i, ?_⟩
      by_cases e : σ i = i
      · rw [← hi]
        simpa [e] using hQ (σ i)
      · exact absurd (hi ▸ hQ (σ i)) (disjoint_left.1 (hne i (σ i) (Ne.symm e)) (hP i))
    rw [(hR i).inter_eq] at hmem
    simpa using hmem
  have hPl : ∀ i, P i ∈ range (D.lower i) := fun i =>
    (hP i).elim (fun e => e ▸ (hmemt i).1) fun e => e ▸ (hmemb i).1
  -- how often a point occurs in a tuple
  have hcount : ∀ (Q : Fin D.d → D.Surface), (∀ i, Q i ∈ range (D.lower i)) →
      ∀ {i p}, p ∈ range (D.lower i) →
        ((SymmetricProductSpace.points (SymmetricProductSpace.mk Q)).count p : ℤ) =
          if Q i = p then 1 else 0 := by
    intro Q hQ i p hp
    rw [DomainBoundary.count_points_mk]
    split_ifs with h
    · rw [show (Finset.univ.filter fun k => Q k = p) = {i} by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun e => hidx (e ▸ hQ k) hp, fun e => e ▸ h⟩]
      simp
    · rw [show (Finset.univ.filter fun k => Q k = p) = ∅ by
        refine Finset.filter_eq_empty_iff.2 fun k _ e => h ?_
        obtain rfl := hidx (e ▸ hQ k) hp
        exact e]
      simp
  set T : Finset (Fin D.d) := Finset.univ.filter fun i => P i = bot i with hT
  set f : D.Surface → ℤ := fun x => ∑ i ∈ T, if x ∈ R i then 1 else 0 with hf
  have hfc : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p, f q = f p :=
    fun p hp q hq => by
      simp only [hf, mem_region_iff_of_mem_component (hR _).mem_regions hp hq]
  -- the values at the corners
  have hcorner : ∀ i s, ∃ Ψ : OpenPartialHomeomorph D.Surface ℂ,
      IsStraightening 1 (bif s then bot i else top i) Ψ ∧
      (∀ x ∈ Ψ.source, (x ∈ circleSet D.lower ↔ (Ψ x).im = 0) ∧
        (x ∈ circleSet D.upper ↔ (Ψ x).re = 0)) ∧
      ∀ k, f (quadrantPoint (CornerChart.onUniv Ψ) k) =
        if i ∈ T ∧ k = (bif s then 3 else 0) then 1 else 0 := by
    intro i s
    obtain ⟨Ψ, hΨ, hax, hk⟩ : IsCornerQuarter (circleSet D.lower) (circleSet D.upper) (R i)
        (bif s then bot i else top i) (bif s then 3 else 0) := by
      cases s
      exacts [(hR i).isCornerQuarter_top, (hR i).isCornerQuarter_bot]
    have hp : (bif s then bot i else top i) ∈ range (D.lower i) ∩ range (D.upper i) := by
      cases s
      exacts [hmemt i, hmemb i]
    have hc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
    refine ⟨Ψ, hΨ, hax, fun k => ?_⟩
    simp only [hf]
    by_cases hi : i ∈ T
    · rw [Finset.sum_eq_single i
        (fun j _ hj => if_neg ((hR j).quadrantPoint_notMem hj hne hp hc k))
        fun h => absurd hi h]
      simp [hi, hk]
    · rw [Finset.sum_eq_zero fun j hj => if_neg
        ((hR j).quadrantPoint_notMem (fun e => hi (by rwa [e] at hj)) hne hp hc k)]
      simp [hi]
  have hX : ∀ p, p ∈ Finset.univ.image top ∪ Finset.univ.image bot ↔
      IsCrossing (range ∘ D.lower) (range ∘ D.upper) p := by
    intro p
    rw [BP.isCrossing_iff]
    constructor
    · intro h
      rcases Finset.mem_union.1 h with h | h <;>
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exacts [⟨mem_iUnion.2 ⟨i, (hmemt i).1⟩, mem_iUnion.2 ⟨i, (hmemt i).2⟩⟩,
        ⟨mem_iUnion.2 ⟨i, (hmemb i).1⟩, mem_iUnion.2 ⟨i, (hmemb i).2⟩⟩]
    · rintro ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      obtain ⟨j, hj⟩ := mem_iUnion.1 h2
      obtain rfl : i = j := by
        by_contra h
        exact disjoint_left.1 (hne i j h) hi hj
      have : p ∈ range (D.lower i) ∩ range (D.upper i) := ⟨hi, hj⟩
      rw [(hR i).inter_eq] at this
      rcases this with rfl | rfl
      exacts [Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
  have hK : DomainBoundary.HasCorners (circleSet D.lower) (circleSet D.upper) f θ.1 y.1 := by
    intro p hp
    obtain ⟨i, s, rfl⟩ : ∃ i s, p = bif s then bot i else top i := by
      have h := (hX p).2 ((BP.isCrossing_iff D).2 hp)
      rcases Finset.mem_union.1 h with h | h <;>
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exacts [⟨i, false, rfl⟩, ⟨i, true, rfl⟩]
    obtain ⟨Ψ, hΨ, hax, hv⟩ := hcorner i s
    refine ⟨Ψ, hΨ, hax, ?_⟩
    have hl : (bif s then bot i else top i) ∈ range (D.lower i) := by
      cases s
      exacts [(hmemt i).1, (hmemb i).1]
    rw [hθ, hPy, hcount top (fun k => (hmemt k).1) hl, hcount P hPl hl,
      CornerChart.alternatingSum, hv, hv, hv, hv]
    have hne' := (hR i).ne
    cases s <;> rcases hP i with e | e <;>
      simp [hT, e, hne', hne'.symm] <;> decide
  obtain ⟨φ, hφ⟩ := PointedDiagram.exists_isDomain_of_hasCorners hd θ y hfc hK
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  refine ⟨φ, μ, hμ, fun m n => ?_, ?_⟩
  · rw [hφ _ (D.w_notMem m) n, show f (D.w m) = 0 from
      Finset.sum_eq_zero fun i _ => if_neg (hw m i)]
  -- the index
  have hmeas : ∀ i s, pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) f
      (bif s then bot i else top i) = if i ∈ T then 1 / 4 else 0 := by
    intro i s
    obtain ⟨Ψ, hΨ, hax, hv⟩ := hcorner i s
    rw [BP.pointMeasureAt_eq_of_chart hfc
      (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax)]
    simp only [hv]
    by_cases hi : i ∈ T <;> simp [hi, Finset.sum_ite_eq', apply_ite (Int.cast (R := ℚ))]
  have hmean : ∀ Q : Fin D.d → D.Surface, (∀ i, Q i = top i ∨ Q i = bot i) →
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) f (SymmetricProductSpace.mk Q) =
        T.card / 4 := by
    intro Q hQ
    rw [pointMeasure, SymmetricProductSpace.points_mk, ← Fin.univ_val_map, Multiset.map_map]
    show ∑ i, pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) f (Q i) = _
    have he : ∀ i, pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) f (Q i) =
        if i ∈ T then 1 / 4 else 0 := fun i => by
      rcases hQ i with e | e
      · exact e ▸ hmeas i false
      · exact e ▸ hmeas i true
    simp only [he, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hRinj : Function.Injective R := by
    intro i j e
    by_contra hij
    obtain ⟨Ψ, hΨ, hax, hk⟩ := (hR i).isCornerQuarter_top
    exact (hR j).quadrantPoint_notMem (fun h => hij h.symm) hne (hmemt i)
      (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax) 0
      (e ▸ (hk 0).2 rfl)
  have hval : ∀ i ∈ T, ∀ x ∈ R i, f x = 1 := by
    intro i hi x hx
    simp only [hf]
    rw [Finset.sum_eq_single i (fun j _ hj => if_neg fun hxj => hj (hRinj ?_))
      fun h => absurd hi h, if_pos hx]
    obtain ⟨a, -, ha⟩ := (hR i).mem_regions
    obtain ⟨b, -, hb⟩ := (hR j).mem_regions
    rw [← ha] at hx ⊢
    rw [← hb] at hxj ⊢
    exact (connectedComponentIn_eq hxj).trans (connectedComponentIn_eq hx).symm
  have hcover : ∀ x ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f x ≠ 0 →
      ∃ k : T, x ∈ R k := by
    intro x _ h
    obtain ⟨i, hi, hxi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨⟨i, hi⟩, by by_contra e; exact hxi (if_neg e)⟩
  have hsum : eulerMeasure (range ∘ D.lower) (range ∘ D.upper) f = (T.card : ℚ) / 2 := by
    rw [eulerMeasure_eq_sub_sum (R := fun k : T => R k) (fun k => (hR k).mem_regions)
      (hRinj.comp Subtype.val_injective) (v := fun _ => 1) (fun k => hval k k.2) hcover hX]
    have hinjt : Function.Injective top := fun i j e => hidx (hmemt i).1 (e ▸ (hmemt j).1)
    have hinjb : Function.Injective bot := fun i j e => hidx (hmemb i).1 (e ▸ (hmemb j).1)
    rw [Finset.sum_union ?_, Finset.sum_image fun i _ j _ e => hinjt e,
      Finset.sum_image fun i _ j _ e => hinjb e]
    · have ht := fun i => hmeas i false
      have hb := fun i => hmeas i true
      simp only [cond_false, cond_true] at ht hb
      simp only [(hR _).euler, ht, hb, Int.cast_one, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter]
      ring
    · rw [Finset.disjoint_left]
      intro p hp hp'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨j, -, e⟩ := Finset.mem_image.1 hp'
      obtain rfl := hidx (hmemb j).1 (e ▸ (hmemt i).1)
      exact (hR j).ne e.symm
  have h := D.maslovIndex_eq_measures θ y hμ hφ
  rw [hsum, hθ, hPy, hmean top fun i => Or.inl rfl, hmean P hP] at h
  have : (μ : ℚ) = (T.card : ℚ) := by rw [h]; ring
  exact_mod_cast this ▸ (Nat.cast_nonneg T.card : (0 : ℚ) ≤ _)

end FloerAnalysis.HS

end
