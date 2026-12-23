/-
The legs of one tetrahedron straightened, with the map of the graph kept.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.PartlyPieced
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.PortRows
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.SquareChart
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.WindowLeg

/-!
# One more tetrahedron shows a piece

In a graph that shows traces of legs in a tetrahedron the legs at its coupon can be straightened
in short windows in the chart around the square, with the same map; then the tetrahedron shows a
piece on the square with rows run anew, and outside the windows nothing changes.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.IsPartlyPieced.insert`: pieces in one more tetrahedron.
* `FieldTheoryResults.Orbifold.Rigidity.exists_pieced_step`: the graph with one more tetrahedron done.
-/

open Set Function Filter CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open DGGPR DGGPR.Spanning DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB
  BordismB
open DefectTQFT.SpecialOrbifoldDatum

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold.Rigidity

section Parts

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' : DecoratedSurface C} {W : BordismB R.surface R'.surface}
  {F F' : BordismB.ClosedOrientedManifold 2} {X : BordismB F F'} {τ : OrderedTriangulation F}
  {τ' : OrderedTriangulation F'} {t : BordismTriangulation X τ τ'}
  {G : CobordismGraph (S := R) (S' := R') W}
  {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
  {T : Fin (orbifoldSystem t).card → ℝ × ℝ × ℝ → W.carrier}
  {sew : Fin (orbifoldSystem t).card × Fin 4 → Fin (orbifoldSystem t).card × Fin 4 →
    ℝ × ℝ × ℝ → W.carrier}
  {κ : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ × ℝ × ℝ}
  {h : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ}
  {γ f : Fin (orbifoldSystem t).card → Fin 4 → ℝ → ℝ × ℝ × ℝ}
  {v : Fin (orbifoldSystem t).card × Fin 4 → ℝ}
  {done : Finset (Fin (orbifoldSystem t).card)} {a : Fin (orbifoldSystem t).card} {j : Fin 4}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The path to a port starts at its place. -/
theorem targetPath_level (h₁ : ℝ × ℝ → ℝ) (a : Fin (orbifoldSystem t).card × Fin 4) :
    targetPath h₁ ((orbifoldSystem t).positive a.1) a.2 (level ((orbifoldSystem t).outgoing a)) =
      h₁ (portPoint a.2) := by
  simp only [targetPath, portPoint, TetraSystem.outgoing]
  cases (orbifoldSystem t).positive a.1 <;> cases isUpper a.2 <;> simp [level]

/-- **A trace of a leg straightened in a short window** is read as a leg of a piece. -/
theorem exists_leg_window (hG : HasDualLegs G ribbonAt couponAt)
    (hs : IsPartlyPieced G ribbonAt couponAt T sew κ h γ f v done) (ha : a ∉ done)
    (hn : G.nhd.Nonempty) {h₁ : ℝ × ℝ → ℝ} (hrow : IsRowMap h₁) {O : Set (ℝ × ℝ × ℝ)}
    (hinj : InjOn (T a ∘ κ a) unitSquare) (hsqO : ∀ q ∈ unitSquare, (q.1, q.2, (0 : ℝ)) ∈ O)
    (hlocal : ∀ x ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (T a)
      (prism (κ a) (rowFlip ((orbifoldSystem t).positive a) x)))
    (hview : ∀ x ∈ O, ∀ q ∈ unitSquare,
      frontView (prism (κ a) (rowFlip ((orbifoldSystem t).positive a) x)) = frontView (κ a q) →
        q = ((rowFlip ((orbifoldSystem t).positive a) x).1,
          (rowFlip ((orbifoldSystem t).positive a) x).2.1))
    (hport : G.chart hn (G.diagram.strand (legRibbon G ribbonAt (a, j))
        (legParam G ribbonAt (a, j) 0)) =
      T a (prism (κ a) (rowFlip ((orbifoldSystem t).positive a)
        (targetPath h₁ ((orbifoldSystem t).positive a) j
          (level ((orbifoldSystem t).outgoing (a, j))),
          level ((orbifoldSystem t).outgoing (a, j)), 0))))
    {b ρ : ℝ} (hb : 0 < b)
    (htan : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart hn)
        (G.diagram.strand (legRibbon G ribbonAt (a, j)) (legParam G ribbonAt (a, j) 0))
        (deriv (fun l => G.diagram.strand (legRibbon G ribbonAt (a, j))
          (legParam G ribbonAt (a, j) l)) 0) : EuclideanSpace ℝ (Fin (2 + 1))) =
      b • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
        (fun x => T a (prism (κ a) (rowFlip ((orbifoldSystem t).positive a) x)))
        (targetPath h₁ ((orbifoldSystem t).positive a) j
            (level ((orbifoldSystem t).outgoing (a, j))),
          level ((orbifoldSystem t).outgoing (a, j)), 0)
        (outward ((orbifoldSystem t).outgoing (a, j)) *
            deriv (targetPath h₁ ((orbifoldSystem t).positive a) j)
              (level ((orbifoldSystem t).outgoing (a, j))),
          outward ((orbifoldSystem t).outgoing (a, j)), (0 : ℝ)) :
          EuclideanSpace ℝ (Fin (2 + 1))))
    (hρ : ∃ β > (0 : ℝ), ∃ c : ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart hn)
        (G.diagram.strand (legRibbon G ribbonAt (a, j)) (legParam G ribbonAt (a, j) 0))
        (G.diagram.framing (legRibbon G ribbonAt (a, j)) (legParam G ribbonAt (a, j) 0)) :
          EuclideanSpace ℝ (Fin (2 + 1))) =
      β • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
          (fun x => T a (prism (κ a) (rowFlip ((orbifoldSystem t).positive a) x)))
          (targetPath h₁ ((orbifoldSystem t).positive a) j
              (level ((orbifoldSystem t).outgoing (a, j))),
            level ((orbifoldSystem t).outgoing (a, j)), 0)
          (ρ, (0 : ℝ), (1 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) +
        c • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
          (fun x => T a (prism (κ a) (rowFlip ((orbifoldSystem t).positive a) x)))
          (targetPath h₁ ((orbifoldSystem t).positive a) j
              (level ((orbifoldSystem t).outgoing (a, j))),
            level ((orbifoldSystem t).outgoing (a, j)), 0)
          (outward ((orbifoldSystem t).outgoing (a, j)) *
              deriv (targetPath h₁ ((orbifoldSystem t).positive a) j)
                (level ((orbifoldSystem t).outgoing (a, j))),
            outward ((orbifoldSystem t).outgoing (a, j)), (0 : ℝ)) :
            EuclideanSpace ℝ (Fin (2 + 1)))) :
    ∃ ε > (0 : ℝ), ∀ (S₁ F₁ : ℝ → ℝ × ℝ × ℝ) (w : ℝ), ContDiff ℝ ∞ S₁ →
      ContDiff ℝ ∞ F₁ → w ∈ Ioo 0 ε →
      S₁ 0 = G.diagram.strand (legRibbon G ribbonAt (a, j)) (legParam G ribbonAt (a, j) 0) →
      (∀ l ∈ Icc 0 (v (a, j)), w < l → S₁ =ᶠ[𝓝 l]
          (fun l => G.diagram.strand (legRibbon G ribbonAt (a, j))
            (legParam G ribbonAt (a, j) l)) ∧
          F₁ =ᶠ[𝓝 l] fun l => G.diagram.framing (legRibbon G ribbonAt (a, j))
            (legParam G ribbonAt (a, j) l)) →
      (∀ l ∈ Icc 0 w, S₁ l ∈ G.nhd) →
      Germs.IsReadStraight (G.chart hn)
        (fun x => T a (prism (κ a) (rowFlip ((orbifoldSystem t).positive a) x))) O
        ((orbifoldSystem t).positive a == isUpper j)
        (targetPath h₁ ((orbifoldSystem t).positive a) j) b ρ ε w S₁ F₁ →
      ∃ (γ₁ f₁ : ℝ → ℝ × ℝ × ℝ) (θ₁ : ℝ → ℝ), IsPieceLeg (κ a ∘ rowMap h₁) j γ₁ f₁ ∧
        ContinuousOn θ₁ (Icc 0 1) ∧ StrictMonoOn θ₁ (Icc 0 1) ∧ θ₁ 0 = 0 ∧ θ₁ 1 = v (a, j) ∧
        ∀ u ∈ Ico (0 : ℝ) 1,
          pointRays (G.chart hn) (S₁ (θ₁ u))
              (outward ((orbifoldSystem t).positive a == isUpper j) • deriv S₁ (θ₁ u))
              (F₁ (θ₁ u)) () =
            pointRays (T a) (γ₁ u)
              (outward ((orbifoldSystem t).positive a == isUpper j) • deriv γ₁ u) (f₁ u) () ∧
          γ₁ u ∈ γ a j '' Ico 0 1 ∪
            (fun x => prism (κ a) (rowFlip ((orbifoldSystem t).positive a) x)) '' O := by
  set pos := (orbifoldSystem t).positive a with hpos
  set χ : ℝ × ℝ × ℝ → W.carrier := fun x => T a (prism (κ a) (rowFlip pos x)) with hχ
  set S₀ : ℝ → ℝ × ℝ × ℝ := fun l =>
    G.diagram.strand (legRibbon G ribbonAt (a, j)) (legParam G ribbonAt (a, j) l) with hS₀
  set F₀ : ℝ → ℝ × ℝ × ℝ := fun l =>
    G.diagram.framing (legRibbon G ribbonAt (a, j)) (legParam G ribbonAt (a, j) l) with hF₀
  have hη0 := targetPath_level h₁ (a, j)
  have hportI := hrow.mem _ (portPoint_mem j)
  have hS₀0 : S₀ 0 ∈ G.nhd := strand_mem_nhd G _ (legParam_mem _ (left_mem_Icc.2 zero_le_one))
    (strand_legParam_mem hG _ (left_mem_Icc.2 zero_le_one) fun _ => zero_lt_one)
  have hparam : ∀ b : Fin (orbifoldSystem t).card × Fin 4,
      ContDiff ℝ ∞ fun l => legParam G ribbonAt b l := fun b => by
    unfold legParam
    fun_prop
  obtain ⟨ϑ, hϑc, hϑm, hϑ0, hϑ1, hrays⟩ := hs.shown hn a j
  obtain ⟨htr, ⟨hγs, hfs⟩, hfin⟩ := hs.isLegTrace a ha j
  have hS : ContDiff ℝ ∞ (S₀) := (G.diagram.strand_contDiff _).comp (hparam _)
  have hγ0 : γ a j 0 = κ a (rowMap h₁ (portPoint j)) := by
    obtain ⟨q, hq, eq⟩ := htr.start
    have e0 := (exists_of_pointRays_eq (hrays 0 ⟨le_rfl, zero_lt_one⟩)).1
    rw [hϑ0] at e0
    have e2 : χ (targetPath h₁ pos j (level (pos == isUpper j)), level (pos == isUpper j), 0) =
        T a (κ a (rowMap h₁ (portPoint j))) := by
      show T a (prism (κ a) (rowFlip pos _)) = _
      rw [rowFlip_level, show targetPath h₁ pos j (level (pos == isUpper j)) = _ from hη0]
      simp [prism, rowMap, portPoint]
    have e4 : T a (κ a q) = T a (κ a (rowMap h₁ (portPoint j))) := by
      rw [eq, ← e0, ← e2]
      exact hport
    rw [← eq, hinj hq (hrow.rowMap_mem (portPoint_mem j)) e4]
  obtain ⟨ε, hε, hεw⟩ := exists_window_leg (φ := T a) (ψ := G.chart hn) (col := ())
    (S := S₀) (F := F₀) (θ := ϑ) (ρ₀ := ρ) (hs.upright a).contDiff hrow G.isOpen_nhd
    (G.contMDiffOn_chart hn)
    (hsqO (targetPath h₁ pos j (level (pos == isUpper j)), level (pos == isUpper j))
      ⟨by rw [show targetPath h₁ pos j (level (pos == isUpper j)) = _ from hη0]
          exact hportI, by cases (pos == isUpper j) <;> simp [level]⟩)
    hlocal hview hγs hfs htr hfin hγ0 hS hS₀0 hϑc hϑm hϑ0
    (fun u hu => by
      rw [show outward (pos == isUpper j) • deriv (S₀) (ϑ u) = _ from
        deriv_strand_legParam (a, j)
          ((G.diagram.strand_contDiff _).differentiable (by simp)) (ϑ u)]
      exact hrays u hu)
    hb htan hρ
  rw [hϑ1] at hεw
  exact ⟨ε, hε, hεw⟩

/-- Reading with a smaller bound is reading with a larger one. -/
theorem isReadStraight_mono {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {φ χ : ℝ × ℝ × ℝ → X} {O : Set (ℝ × ℝ × ℝ)}
    {top : Bool} {η : ℝ → ℝ} {b ρ ε ε' w : ℝ} {S F : ℝ → ℝ × ℝ × ℝ}
    (hr : Germs.IsReadStraight φ χ O top η b ρ ε w S F) (hle : ε ≤ ε') :
    Germs.IsReadStraight φ χ O top η b ρ ε' w S F := by
  obtain ⟨N, hN, hwN, hfr⟩ := hr
  refine ⟨N, hN, fun u hu => ?_, hfr⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, θ', hθ', r', hr', hrest⟩ := hwN u hu
  exact ⟨h1, h2, h3, h4.trans_le hle, h5.trans_le hle, h6, θ', hθ', r', hr'.trans_le hle, hrest⟩

/-- A curve read straight that starts on the line of the base starts at the port. -/
theorem apply_zero_of_isReadStraight {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {φ χ : ℝ × ℝ × ℝ → X} {O : Set (ℝ × ℝ × ℝ)}
    {top : Bool} {η : ℝ → ℝ} {b ρ ε w x : ℝ} {S F : ℝ → ℝ × ℝ × ℝ}
    (hr : Germs.IsReadStraight φ χ O top η b ρ ε w S F) (hw : 0 ≤ w) (hinj : InjOn χ O)
    (hx : (x, level top, (0 : ℝ)) ∈ O) (h0 : φ (S 0) = χ (x, level top, 0)) :
    φ (S 0) = χ (η (level top), level top, 0) := by
  obtain ⟨N, -, hwN, e, he, -, k', -, hfr⟩ := hr
  obtain ⟨hNO, hφ, -⟩ := hwN 0 ⟨le_rfl, hw⟩
  have hN0 := hinj hx hNO (h0.symm.trans hφ)
  have h1 := (hfr 0 ⟨le_rfl, he.le⟩).1
  rw [← hN0] at h1
  rw [h0, show x = η (level top) from h1]

/-- **Off the windows nothing changes** along the legs up to their crossings. -/
theorem eventuallyEq_legParam (hG : HasDualLegs G ribbonAt couponAt)
    (hv : ∀ a b, (orbifoldSystem t).mate a = some b → v a + v b = 1)
    (hv1 : ∀ a, v a ≤ 1) {c : Fin G.diagram.graph.coupons}
    {e : Fin 4 ≃ Germs.Place G.diagram.graph c}
    (hlegAt : ∀ j, Germs.legAt (e j) = (legRibbon G ribbonAt (a, j),
      G.diagram.graph.dir (legRibbon G ribbonAt (a, j)) == !(orbifoldSystem t).outgoing (a, j)))
    (hbefore : ∀ j l, Germs.before (Germs.legAt (e j)).2 l = legParam G ribbonAt (a, j) l)
    {w : Germs.Place G.diagram.graph c → ℝ} (hw : ∀ j, w (e j) < v (a, j))
    {S₁ F₁ : Fin G.diagram.graph.ribbons → ℝ → ℝ × ℝ × ℝ}
    (hagree : Germs.AgreesOff (D := G.diagram) w S₁ F₁) (a' : Fin (orbifoldSystem t).card × Fin 4)
    {l : ℝ} (hl : l ∈ Icc 0 (v a')) (hlt : ∀ j, a' = (a, j) → w (e j) < l) :
    S₁ (legRibbon G ribbonAt a') =ᶠ[𝓝 (legParam G ribbonAt a' l)]
        G.diagram.strand (legRibbon G ribbonAt a') ∧
      F₁ (legRibbon G ribbonAt a') =ᶠ[𝓝 (legParam G ribbonAt a' l)]
        G.diagram.framing (legRibbon G ribbonAt a') := by
  refine hagree _ _ (legParam_mem a' ⟨hl.1, hl.2.trans (hv1 a')⟩) fun p hp => ?_
  obtain ⟨j, rfl⟩ := e.surjective p
  rw [hlegAt j] at hp
  rcases (triangle_eq_iff a' (a, j)).1 (ribbonAt.symm.injective hp.symm) with rfl | hm
  · rw [← hbefore j l]
    simp only [Germs.before, toEnd_fromEnd, neg_neg]
    exact hlt j rfl
  · obtain ⟨-, hq⟩ := legParam_mate hG hm (1 - l)
    rw [sub_sub_cancel] at hq
    rw [← hq, ← hbefore]
    simp only [Germs.before, toEnd_fromEnd, neg_neg]
    linarith [hw j, hv _ _ hm, hl.2]

/-- A redrawn graph points along its ribbons as the new curves and framings do. -/
theorem pointRays_redraw {c : Fin G.diagram.graph.coupons} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {U : Set (ℝ × ℝ × ℝ)} {y : Germs.Place G.diagram.graph c → ℝ} {δ : ℝ}
    {P Q : Germs.Place G.diagram.graph c → ℝ → ℝ × ℝ × ℝ}
    {ψ : Germs.Place G.diagram.graph c → ℝ → ℝ} {w : Germs.Place G.diagram.graph c → ℝ}
    (hD : Germs.IsShown G.diagram c Φ y P ψ w) (hΦ : Germs.IsColumnMap Φ U)
    (hy : Germs.IsSpread y δ) (hP : Germs.IsProfile δ P) (hQ : Germs.IsProfile δ Q)
    (hN : Φ '' column ⊆ G.nhd) {G' : CobordismGraph (S := R) (S' := R') W}
    (e : G' = G.redraw (hD.reshaped hΦ hy hP hQ) (hD.reshaped_subset_nhd hΦ hy hP hQ hN))
    (hn : G.nhd.Nonempty) (hn' : G'.nhd.Nonempty) {ribbonAt' : Fin G'.diagram.graph.ribbons ≃
      t.toTriangulation.Simplex 2} (he : HEq ribbonAt' ribbonAt)
    (a : Fin (orbifoldSystem t).card × Fin 4) (l : ℝ) :
    pointRays (G'.chart hn') (G'.diagram.strand (legRibbon G' ribbonAt' a)
          (legParam G' ribbonAt' a l))
        (outward (G'.diagram.graph.dir (legRibbon G' ribbonAt' a)) •
          deriv (G'.diagram.strand (legRibbon G' ribbonAt' a)) (legParam G' ribbonAt' a l))
        (G'.diagram.framing (legRibbon G' ribbonAt' a) (legParam G' ribbonAt' a l)) () =
      pointRays (G.chart hn)
        (Germs.newStrand G.diagram Φ y Q ψ w (legRibbon G ribbonAt a) (legParam G ribbonAt a l))
        (outward (G.diagram.graph.dir (legRibbon G ribbonAt a)) •
          deriv (Germs.newStrand G.diagram Φ y Q ψ w (legRibbon G ribbonAt a))
            (legParam G ribbonAt a l))
        (Germs.newFraming G.diagram Φ y Q ψ w (legRibbon G ribbonAt a) (legParam G ribbonAt a l))
        () := by
  subst e
  obtain rfl := eq_of_heq he
  rfl

/-- **Pieces in one more tetrahedron**: a graph that shows a piece there, keeps the squares and
points as the old one wherever else the old one shows legs or crossings. -/
theorem IsPartlyPieced.insert (hs : IsPartlyPieced G ribbonAt couponAt T sew κ h γ f v done)
    {G' : CobordismGraph (S := R) (S' := R') W}
    {ribbonAt' : Fin G'.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
    {couponAt' : Fin G'.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
    (hn : G.nhd.Nonempty)
    (hcoupon : ∀ (hn' : G'.nhd.Nonempty) b, ∀ q ∈ unitSquare,
      G'.chart hn' (G'.diagram.plaque (couponAt'.symm (orbifoldTet t b)) q) =
        T b (κ b (q.1, if (orbifoldSystem t).positive b then q.2 else 1 - q.2)))
    (hkeep : ∀ (hn' : G'.nhd.Nonempty) b, ∀ l ∈ Icc 0 (v b), (b.1 = a → l = v b) →
      pointRays (G'.chart hn') (G'.diagram.strand (legRibbon G' ribbonAt' b)
            (legParam G' ribbonAt' b l))
          (outward (G'.diagram.graph.dir (legRibbon G' ribbonAt' b)) •
            deriv (G'.diagram.strand (legRibbon G' ribbonAt' b)) (legParam G' ribbonAt' b l))
          (G'.diagram.framing (legRibbon G' ribbonAt' b) (legParam G' ribbonAt' b l)) () =
        pointRays (G.chart hn) (G.diagram.strand (legRibbon G ribbonAt b)
              (legParam G ribbonAt b l))
            (outward (G.diagram.graph.dir (legRibbon G ribbonAt b)) •
              deriv (G.diagram.strand (legRibbon G ribbonAt b)) (legParam G ribbonAt b l))
            (G.diagram.framing (legRibbon G ribbonAt b) (legParam G ribbonAt b l)) ())
    {h₁ : ℝ × ℝ → ℝ} (hrow : IsRowMap h₁)
    (hends : ∀ x ∈ Icc (0 : ℝ) 1, h₁ (0, x) = 0 ∧ h₁ (1, x) = 1)
    {γ₁ f₁ : Fin 4 → ℝ → ℝ × ℝ × ℝ} (hleg : ∀ j, IsPieceLeg (κ a ∘ rowMap h₁) j (γ₁ j) (f₁ j))
    (hshown : ∀ (hn' : G'.nhd.Nonempty) j, ∃ ϑ : ℝ → ℝ, ContinuousOn ϑ (Icc 0 1) ∧
      StrictMonoOn ϑ (Icc 0 1) ∧ ϑ 0 = 0 ∧ ϑ 1 = v (a, j) ∧ ∀ u ∈ Ico (0 : ℝ) 1,
        pointRays (G'.chart hn') (G'.diagram.strand (legRibbon G' ribbonAt' (a, j))
              (legParam G' ribbonAt' (a, j) (ϑ u)))
            (outward (G'.diagram.graph.dir (legRibbon G' ribbonAt' (a, j))) •
              deriv (G'.diagram.strand (legRibbon G' ribbonAt' (a, j)))
                (legParam G' ribbonAt' (a, j) (ϑ u)))
            (G'.diagram.framing (legRibbon G' ribbonAt' (a, j))
              (legParam G' ribbonAt' (a, j) (ϑ u))) () =
          pointRays (T a) (γ₁ j u)
            (outward ((orbifoldSystem t).positive a == isUpper j) • deriv (γ₁ j) u) (f₁ j u) ())
    (hregular : ∀ j, ∀ u ∈ Ico (0 : ℝ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (T a) (γ₁ j u) ∧
        (if (orbifoldSystem t).positive a then
            Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
          else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
            W.orientation (T a) (γ₁ j u)) :
    IsPartlyPieced G' ribbonAt' couponAt' T sew κ (update h a h₁) (update γ a γ₁) (update f a f₁)
      v (Insert.insert a done) := by
  classical
  have hne : ∀ {b}, b ∈ Insert.insert a done → b ≠ a → b ∈ done := fun hb hne =>
    (Finset.mem_insert.1 hb).resolve_left hne
  refine ⟨hs.upright, hcoupon, hs.crossing, hs.free, fun hn' b j => ?_, fun b hb j => ?_,
    fun b hb => ?_, fun b => ?_, fun hn' a' b hm ho => ?_⟩
  · rcases eq_or_ne b a with rfl | hba
    · simp only [update_self]
      exact hshown hn' j
    · simp only [update_of_ne hba]
      obtain ⟨ϑ, hϑc, hϑm, hϑ0, hϑ1, hrays⟩ := hs.shown hn b j
      refine ⟨ϑ, hϑc, hϑm, hϑ0, hϑ1, fun u hu => ?_⟩
      rw [hkeep hn' (b, j) (ϑ u)
        ⟨hϑ0 ▸ hϑm.monotoneOn ⟨le_rfl, zero_le_one⟩ (Ico_subset_Icc_self hu) hu.1,
          hϑ1 ▸ hϑm.monotoneOn (Ico_subset_Icc_self hu) ⟨zero_le_one, le_rfl⟩ hu.2.le⟩
        fun e => absurd e hba]
      exact hrays u hu
  · have hba : b ≠ a := fun e => hb (e ▸ Finset.mem_insert_self a done)
    rw [update_of_ne hba, update_of_ne hba]
    exact hs.isLegTrace b (fun hm => hb (Finset.mem_insert_of_mem hm)) j
  · rcases eq_or_ne b a with rfl | hba
    · simp only [update_self]
      exact ⟨hrow, hends, hleg⟩
    · simp only [update_of_ne hba]
      exact hs.pieced b (hne hb hba)
  · rcases eq_or_ne b a with rfl | hba
    · simp only [update_self]
      rintro p (hp | hp)
      · exact hs.regular b p (Or.inl hp)
      · obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 hp
        exact hregular j u hu
    · simp only [update_of_ne hba]
      exact hs.regular b
  · rw [hkeep hn' a' (v a') ⟨(hs.crossing a').1.1.le, le_rfl⟩ fun _ => rfl]
    exact hs.crossed hn a' b hm ho

end Parts

/-- **One more tetrahedron shows a piece**: the legs at its coupon straightened give a graph with
the same colours and the same map that shows a piece there, and what it showed elsewhere. -/
theorem exists_pieced_step {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} (Z : RTTheory k θ r)
    (hθ : TensorCat.IsModular k θ) (hr : r ^ 2 = TensorCat.premodularDim k θ)
    {R R' : DecoratedSurface C} {W : BordismB R.surface R'.surface}
    {τ : OrderedTriangulation R.surface} {τ' : OrderedTriangulation R'.surface}
    {t : BordismTriangulation W τ τ'} {G : CobordismGraph (S := R) (S' := R') W}
    {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
    {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
    (hG : HasDualLegs G ribbonAt couponAt) {M : t.toTriangulation.Simplex 2 → C}
    (hM : ∀ ρ, G.diagram.colouring.ribbon ρ = M (ribbonAt ρ))
    {label : t.toTriangulation.Simplex 3 → Arrow C}
    (hlabel : ∀ c, Arrow.mk (G.diagram.colouring.coupon c) = label (couponAt c))
    {T : Fin (orbifoldSystem t).card → ℝ × ℝ × ℝ → W.carrier}
    {sew : Fin (orbifoldSystem t).card × Fin 4 → Fin (orbifoldSystem t).card × Fin 4 →
      ℝ × ℝ × ℝ → W.carrier}
    {κ : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ × ℝ × ℝ}
    {h : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ}
    {γ f : Fin (orbifoldSystem t).card → Fin 4 → ℝ → ℝ × ℝ × ℝ}
    {v : Fin (orbifoldSystem t).card × Fin 4 → ℝ}
    {done : Finset (Fin (orbifoldSystem t).card)}
    (hs : IsPartlyPieced G ribbonAt couponAt T sew κ h γ f v done)
    {a : Fin (orbifoldSystem t).card} (ha : a ∉ done) (n : ℤ) :
    ∃ (G' : CobordismGraph (S := R) (S' := R') W)
      (ribbonAt' : Fin G'.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
      (couponAt' : Fin G'.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3)
      (h' : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ)
      (γ' f' : Fin (orbifoldSystem t).card → Fin 4 → ℝ → ℝ × ℝ × ℝ),
      HasDualLegs G' ribbonAt' couponAt' ∧
      (∀ ρ, G'.diagram.colouring.ribbon ρ = M (ribbonAt' ρ)) ∧
      (∀ c, Arrow.mk (G'.diagram.colouring.coupon c) = label (couponAt' c)) ∧
      IsPartlyPieced G' ribbonAt' couponAt' T sew κ h' γ' f' v (insert a done) ∧
      Z.map (⟨W, G', n⟩ : DecoratedCobordism R R') =
        Z.map (⟨W, G, n⟩ : DecoratedCobordism R R') := by
  classical
  set pos := (orbifoldSystem t).positive a with hpos
  set c := couponAt.symm (orbifoldTet t a) with hc
  have hsq0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  have hn : G.nhd.Nonempty := ⟨_, plaque_mem_nhd G c hsq0⟩
  have hflip : ∀ q ∈ unitSquare, ((q.1, if pos then q.2 else 1 - q.2) : ℝ × ℝ) ∈ unitSquare :=
    fun q hq => ⟨hq.1, by
      cases pos <;> simp only [Bool.false_eq_true, if_false, if_true]
      · exact ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
      · exact hq.2⟩
  have hflip₂ : ∀ q : ℝ × ℝ,
      ((q.1, if pos then (if pos then q.2 else 1 - q.2) else 1 - (if pos then q.2 else 1 - q.2)) :
        ℝ × ℝ) = q := fun q => by cases pos <;> simp
  -- the square in the chart
  have hinj : InjOn (T a ∘ κ a) unitSquare := fun q hq q' hq' e => by
    have e1 := hs.coupon hn a _ (hflip q hq)
    have e2 := hs.coupon hn a _ (hflip q' hq')
    simp only [← hpos, hflip₂] at e1 e2
    have e3 := G.injOn_chart hn (plaque_mem_nhd G c (hflip q hq))
      (plaque_mem_nhd G c (hflip q' hq')) ((e1.trans e).trans e2.symm)
    have e4 := congrArg (fun p : ℝ × ℝ => ((p.1, if pos then p.2 else 1 - p.2) : ℝ × ℝ))
      (G.diagram.plaque_injective c c _ _ (hflip q hq) (hflip q' hq') e3).2
    simpa only [hflip₂] using e4
  obtain ⟨O, hO, hsqO, hOreg, -, hview⟩ := exists_squareChart (o := W.orientation) (hs.upright a)
    pos hinj fun q hq => hs.regular a _ (Or.inl ⟨q, hq, rfl⟩)
  let χ : ℝ × ℝ × ℝ → W.carrier := fun x => T a (prism (κ a) (rowFlip pos x))
  have hpl : ∀ q ∈ unitSquare, G.chart hn (G.diagram.plaque c q) = χ (q.1, q.2, 0) :=
    fun q hq => by
      rw [hs.coupon hn a q hq]
      simp [χ, prism, rowFlip, ← hpos]
  obtain ⟨e, he⟩ := exists_placeEquiv hG a
  obtain ⟨h₁, hrow, hends, hports⟩ := exists_portRows hG hn a hO hsqO hpl
  choose hportI hport b hb htan using hports
  have hηs : ∀ j, ContDiff ℝ ∞ (targetPath h₁ pos j) := fun j => by
    unfold targetPath
    refine hrow.contDiff.comp (contDiff_const.prodMk ?_)
    cases pos <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
  have hbefore : ∀ j l, Germs.before (Germs.legAt (e j)).2 l = legParam G ribbonAt (a, j) l :=
    fun j => (he j).2.2
  have hlevel : ∀ j, level (Germs.legAt (e j)).2 = legParam G ribbonAt (a, j) 0 := fun j => by
    rw [← hbefore, Germs.before_zero]
  have hη0 : ∀ j, targetPath h₁ pos j (level ((orbifoldSystem t).outgoing (a, j))) =
      h₁ (portPoint j) := fun j => targetPath_level h₁ (a, j)
  obtain ⟨ρ₀, hρ₀, hstep⟩ := Germs.exists_straightened_graph Z hθ hr G hn n hO hsqO hpl
    (η := fun p => targetPath h₁ pos (e.symm p)) (fun p => hηs _)
    (b := fun p => b (e.symm p)) (fun p => hb _)
    (fun p => by
      obtain ⟨j, rfl⟩ := e.surjective p
      rw [Equiv.symm_apply_apply, (he j).1, hlevel, (he j).2.1]
      exact ⟨hη0 j ▸ hportI j, hport j⟩)
    (fun p => by
      obtain ⟨j, rfl⟩ := e.surjective p
      rw [Equiv.symm_apply_apply, (he j).1, hlevel, funext (hbefore j), (he j).2.1]
      exact htan j)
  -- the legs read away from the coupon
  have hparam : ∀ b : Fin (orbifoldSystem t).card × Fin 4,
      ContDiff ℝ ∞ fun l => legParam G ribbonAt b l := fun b => by
    unfold legParam
    fun_prop
  have hS₀0 : ∀ j, G.diagram.strand (legRibbon G ribbonAt (a, j))
      (legParam G ribbonAt (a, j) 0) ∈ G.nhd := fun j => strand_mem_nhd G _
    (legParam_mem _ (left_mem_Icc.2 zero_le_one))
    (strand_legParam_mem hG _ (left_mem_Icc.2 zero_le_one) fun _ => zero_lt_one)
  have hwin := fun j => exists_leg_window hG hs ha hn hrow hinj hsqO
    (fun x hx => (hOreg x hx).1) hview (hport j) (hb j) (htan j) (ρ := ρ₀ (e j)) (by
      obtain ⟨β, hβ, c', hρ⟩ := hρ₀ (e j)
      rw [Equiv.symm_apply_apply, (he j).1, hlevel, (he j).2.1] at hρ
      exact ⟨β, hβ, c', hρ⟩)
  choose ε hε hεw using hwin
  obtain ⟨ε₀, hε₀, hε₀j⟩ : ∃ ε₀ > (0 : ℝ), ∀ j, ε₀ ≤ ε j ∧ ε₀ ≤ v (a, j) :=
    ⟨(Finset.univ : Finset (Fin 4)).inf' Finset.univ_nonempty fun j => min (ε j) (v (a, j)),
      (Finset.lt_inf'_iff _).2 fun j _ => lt_min (hε j) (hs.crossing (a, j)).1.1, fun j =>
      ⟨(Finset.inf'_le _ (Finset.mem_univ j)).trans (min_le_left _ _),
        (Finset.inf'_le _ (Finset.mem_univ j)).trans (min_le_right _ _)⟩⟩
  obtain ⟨Φ, U, y, δ, P, Q, ψ, w, hD, hΦ, hy, hP, hQ, hN, hmap, hagree, hw⟩ := hstep ε₀ hε₀
  let G' := G.redraw (hD.reshaped hΦ hy hP hQ) (hD.reshaped_subset_nhd hΦ hy hP hQ hN)
  have hG' : HasDualLegs G' ribbonAt couponAt := ⟨hG.annular_eq_false, hG.legs⟩
  let S₁ := Germs.newStrand G.diagram Φ y Q ψ w
  let F₁ := Germs.newFraming G.diagram Φ y Q ψ w
  -- away from the windows nothing changes
  have hoff := eventuallyEq_legParam hG (fun a b hm => (hs.crossing a).2 b hm)
    (fun a => (hs.crossing a).1.2) (fun j => (he j).2.1) hbefore
    (fun j => (hw (e j)).1.2.trans_le (hε₀j j).2) hagree
  have hnew : ∀ j, ∃ (γ₁ f₁ : ℝ → ℝ × ℝ × ℝ) (θ₁ : ℝ → ℝ),
      IsPieceLeg (κ a ∘ rowMap h₁) j γ₁ f₁ ∧
      ContinuousOn θ₁ (Icc 0 1) ∧ StrictMonoOn θ₁ (Icc 0 1) ∧ θ₁ 0 = 0 ∧ θ₁ 1 = v (a, j) ∧
      ∀ u ∈ Ico (0 : ℝ) 1,
        pointRays (G.chart hn) (S₁ (legRibbon G ribbonAt (a, j))
              (legParam G ribbonAt (a, j) (θ₁ u)))
            (outward (G.diagram.graph.dir (legRibbon G ribbonAt (a, j))) •
              deriv (S₁ (legRibbon G ribbonAt (a, j))) (legParam G ribbonAt (a, j) (θ₁ u)))
            (F₁ (legRibbon G ribbonAt (a, j)) (legParam G ribbonAt (a, j) (θ₁ u))) () =
          pointRays (T a) (γ₁ u) (outward (pos == isUpper j) • deriv γ₁ u) (f₁ u) () ∧
        γ₁ u ∈ γ a j '' Ico 0 1 ∪ (fun x => prism (κ a) (rowFlip pos x)) '' O := fun j => by
    let ρ := legRibbon G ribbonAt (a, j)
    let S₂ : ℝ → ℝ × ℝ × ℝ := fun l => S₁ ρ (legParam G ribbonAt (a, j) l)
    let F₂ : ℝ → ℝ × ℝ × ℝ := fun l => F₁ ρ (legParam G ribbonAt (a, j) l)
    obtain ⟨hwI, hread⟩ := hw (e j)
    rw [Equiv.symm_apply_apply, (he j).1, funext (hbefore j), (he j).2.1] at hread
    have hS₂ : ContDiff ℝ ∞ S₂ :=
      ((hD.reshaped hΦ hy hP hQ).strand_contDiff ρ).comp (hparam _)
    have hF₂ : ContDiff ℝ ∞ F₂ :=
      ((hD.reshaped hΦ hy hP hQ).framing_contDiff ρ).comp (hparam _)
    have hmem : ∀ l ∈ Icc 0 (w (e j)), S₂ l ∈ G.nhd := fun l hl => by
      have hl1 : l < 1 := lt_of_le_of_lt hl.2
        (lt_of_lt_of_le hwI.2 ((hε₀j j).2.trans (hs.crossing (a, j)).1.2))
      exact strand_mem_nhd G' ρ (legParam_mem (G := G) _ ⟨hl.1, hl1.le⟩)
        (strand_legParam_mem hG' (a, j) ⟨hl.1, hl1.le⟩ fun _ => hl1)
    obtain ⟨x', hx'I, -, hfeet⟩ := Germs.exists_feet (hD.reshaped hΦ hy hP hQ) c
    have hS20 : S₂ 0 = G.diagram.strand (legRibbon G ribbonAt (a, j))
        (legParam G ribbonAt (a, j) 0) := by
      have hq' : (x' (e j), level ((orbifoldSystem t).outgoing (a, j))) ∈ unitSquare :=
        ⟨Ioo_subset_Icc_self (hx'I _), by
          cases (orbifoldSystem t).outgoing (a, j) <;> simp [level]⟩
      have hf := (hfeet (e j)).1
      rw [hlevel, (he j).2.1, (he j).1] at hf
      exact G.injOn_chart hn (hmem 0 ⟨le_rfl, hwI.1.le⟩) (hS₀0 j)
        ((apply_zero_of_isReadStraight hread hwI.1.le hO.injOn (hsqO _ hq')
          ((congrArg (G.chart hn) hf).trans (hpl _ hq'))).trans (hport j).symm)
    obtain ⟨γ₁, f₁, θ₁, h1, h2, h3, h4, h5, h6⟩ := hεw j S₂ F₂ (w (e j)) hS₂ hF₂
      ⟨hwI.1, hwI.2.trans_le (hε₀j j).1⟩ hS20
      (fun l hl hlt => by
        obtain ⟨h1, h2⟩ := hoff (a, j) hl fun j' e' => by
          obtain rfl : j = j' := (Prod.ext_iff.1 e').2
          exact hlt
        have hc := ((hparam (a, j)).continuous.continuousAt (x := l))
        exact ⟨hc.eventually h1, hc.eventually h2⟩)
      hmem (isReadStraight_mono hread (hε₀j j).1)
    refine ⟨γ₁, f₁, θ₁, h1, h2, h3, h4, h5, fun u hu => ⟨?_, (h6 u hu).2⟩⟩
    rw [← deriv_strand_legParam (a, j)
      (((hD.reshaped hΦ hy hP hQ).strand_contDiff ρ).differentiable (by simp)) (θ₁ u)]
    exact (h6 u hu).1
  choose γ₁ f₁ θ₁ hleg hθ₁c hθ₁m hθ₁0 hθ₁1 hrays₁ using hnew
  have hdraw := fun hn' => pointRays_redraw (G' := G') (t := t) hD hΦ hy hP hQ hN rfl hn hn'
    (ribbonAt := ribbonAt) HEq.rfl
  refine ⟨G', ribbonAt, couponAt, update h a h₁, update γ a γ₁, update f a f₁, hG', hM, hlabel,
    hs.insert (G' := G') (ribbonAt' := ribbonAt) (couponAt' := couponAt) hn hs.coupon
      (fun hn' b l hl hb' => ?_) hrow hends hleg
      (fun hn' j => ⟨θ₁ j, hθ₁c j, hθ₁m j, hθ₁0 j, hθ₁1 j, fun u hu =>
        (hdraw hn' (a, j) (θ₁ j u)).trans (hrays₁ j u hu).1⟩)
      (fun j u hu => ?_), hmap⟩
  · obtain ⟨h1, h2⟩ := hoff b hl fun j e' => by
      rw [hb' (congrArg Prod.fst e'), e']
      exact (hw (e j)).1.2.trans_le (hε₀j j).2
    rw [hdraw hn' b l, h1.self_of_nhds, h1.deriv_eq, h2.self_of_nhds]
  · rcases (hrays₁ j u hu).2 with hm | ⟨x, hx, e'⟩
    · exact hs.regular a _ (Or.inr (mem_iUnion.2 ⟨j, hm⟩))
    · rw [← e']
      exact hOreg x hx

end FieldTheoryResults.Orbifold.Rigidity

end
