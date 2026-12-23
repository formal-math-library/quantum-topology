/-
A nonzero value of the pants on two unit balls.
-/
import Canon.Lemmas.CGP.EmptyEndChange
import Canon.Lemmas.CGP.GluingExists.Join
import Canon.Lemmas.CGP.RelabelEmpty
import Canon.Lemmas.CGP.Transport
import Canon.Lemmas.CGP.Union.Exists
import Canon.Lemmas.CGP.UnitBall.Witness
import Canon.Lemmas.CGP.UnitValue.PantsFigure
import Canon.Lemmas.CGP.UnitValue.Sphere
import Canon.Lemmas.CGP.ValueInvariant

/-!
# A value of the pants on two unit balls

At an odd level the composite of two unit balls and the pants glues with the unit ball read
backwards to the 3-sphere with the great circle and a square beside it, so a value of `Z` on it is
`η d(0)`, which is not zero.

## Main results

* `CGP.UnitValue.exists_isGluing_loopCobordism`: the gluing with the unit ball read backwards.
* `CGP.UnitValue.exists_isGluing_isValue_pants_eq`: the value `η d(0)`.
* `CGP.UnitValue.exists_isGluing_isValue_pants`: the nonzero value.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory
  MonoidalCategory Set

noncomputable section

namespace CGP.UnitValue

variable {r : ℕ} [NeZero r]

/-- The points of the loop and the square in the 3-sphere. -/
theorem mem_support_loopCobordism_iff (hr : Odd r) (x : (BordismB.sphere 2).carrier) :
    x ∈ (loopCobordism r hr).graph.support ↔
      (UnitBall.ballVal x 1 = 0 ∧ UnitBall.ballVal x 2 = 0) ∨
        UnitBall.ballVal x ∈ sphereSquare '' unitSquare := by
  refine (Set.ext_iff.1 ((CobordismGraph.support_ofDrawing (E := DecoratedSurface.empty r)
    (E' := DecoratedSurface.empty r) (BordismB.sphere 2) (loopDrawing r)).trans
      (loopDrawing r).support_graph) x).trans ?_
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases hp with hp | hp
    · obtain ⟨ρ, s, hs, rfl⟩ := mem_iUnion.1 hp
      refine Or.inl ?_
      show UnitBall.ballVal ((loopDrawing r).chart (loopAt 1 s)) 1 = 0 ∧
        UnitBall.ballVal ((loopDrawing r).chart (loopAt 1 s)) 2 = 0
      rw [ballVal_loopDrawing_loopAt]
      exact ⟨rfl, rfl⟩
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact Or.inr ⟨q, hq, (ballVal_loopDrawing_squareAt hq).symm⟩
  · rintro (⟨h1, h2⟩ | ⟨q, hq, he⟩)
    · have hv : UnitBall.ballVal x ∈ UnitBall.circlePoints ∩ univ := by
        refine ⟨⟨h1, h2, ?_⟩, mem_univ _⟩
        have h := Knot.norm_sq_eq_sum_four (UnitBall.ballVal x)
        rw [UnitBall.norm_ballVal, h1, h2] at h
        linarith
      rw [← image_loopAt_eq (r := r)] at hv
      obtain ⟨s, hs, he⟩ := hv
      exact ⟨loopAt 1 s, Or.inl (mem_iUnion.2 ⟨(0 : Fin 1), s, hs, rfl⟩),
        UnitBall.ballVal_injective he⟩
    · exact ⟨squareAt 1 q, Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), q, hq, rfl⟩),
        UnitBall.ballVal_injective ((ballVal_loopDrawing_squareAt hq).trans he)⟩

/-- The small square in the unit ball lies in the ball of radius `15/16`. -/
theorem smallSquare_le {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (smallSquare q).1 ^ 2 + (smallSquare q).2.1 ^ 2 + (smallSquare q).2.2 ^ 2 ≤ (15 / 16) ^ 2 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  change 0 ≤ q.1 at h1
  change q.1 ≤ 1 at h2
  change 0 ≤ q.2 at h3
  change q.2 ≤ 1 at h4
  simp only [smallSquare]
  nlinarith

omit [NeZero r] in
/-- The reflected lift carries the small square onto the square in `ℝ⁴`. -/
theorem ballVal_flipLift_smallSquare {φ : ℝ → ℝ} (hR : ∀ t, 1 / 16 ≤ t → φ t = t) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    UnitBall.ballVal (UnitBall.ballFlip (UnitBall.ballLift
      (UnitBall.radialTwist φ (smallSquare q)))) = sphereSquare q := by
  rw [UnitBall.radialTwist_of_le hR
      ((Real.sqrt_le_left (by norm_num)).2 (smallSquare_le hq)),
    UnitBall.ballVal_ballFlip, UnitBall.poleReflection_apply, UnitBall.ballVal_ballLift_eq,
    sphereSquare, smallSquare]
  ext i
  fin_cases i <;> simp
  ring

omit [NeZero r] in
/-- The lift of the closed unit ball misses the square. -/
theorem ballVal_ballLift_notMem {p : ℝ × ℝ × ℝ} (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1) :
    UnitBall.ballVal (UnitBall.ballLift p) ∉ sphereSquare '' unitSquare := by
  rintro ⟨q, hq, he⟩
  have h := smallSquare_le hq
  simp only [smallSquare] at h
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) he
  rw [UnitBall.ballVal_ballLift_eq, sphereSquare] at h3
  simp only [Matrix.cons_val] at h3
  have hl : 0 < (1 - ((2 * q.1 - 1) / 16) ^ 2 - ((2 + q.2) / 16) ^ 2) /
      (((2 * q.1 - 1) / 16) ^ 2 + ((2 + q.2) / 16) ^ 2 + 1) :=
    div_pos (by nlinarith) (by positivity)
  have hr' : (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 - 1) / (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 + 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

/-- **The closing of the pants on two unit balls.**  A cobordism from an empty surface to `Ŝ_0`
over the unit ball with the points, the band, the coupon, the class and the weight of the
composite of two unit balls and the pants glues with the unit ball read backwards to the loop
and the square. -/
theorem exists_isGluing_loopCobordism (hr : Odd r) {E : DecoratedSurface r}
    [IsEmpty E.surface.carrier] {B : UnitBall.Model} {φ : ℝ → ℝ}
    {j₁ : B.W.carrier → (BordismB.sphere 2).carrier}
    {j₂ : B.W.reverse.carrier → (BordismB.sphere 2).carrier} (hφ : ContDiff ℝ ∞ φ)
    (hd : ∀ t, 0 < deriv φ t) (hR : ∀ t, 1 / 16 ≤ t → φ t = t) (h0 : φ 0 = 0)
    (hglue : BordismB.IsGluing B.W B.W.reverse (BordismB.sphere 2) j₁ j₂)
    (hj₁ : j₁ = (fun p => UnitBall.ballFlip (UnitBall.ballLift (UnitBall.radialTwist φ p))) ∘ B.ι)
    (hj₂ : j₂ = UnitBall.ballLift ∘ B.ι)
    (hseam : ∀ x : (BordismB.sphere 2).carrier,
      x ∈ range (j₁ ∘ B.W.outEnd) ↔ UnitBall.ballVal x 3 = 0)
    (f : E.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (DecoratedSurface.empty r).surface.carrier)
    (hf : E.surface.orientation.Preserves (DecoratedSurface.empty r).surface.orientation f)
    (hm : MarkedPoint.map f '' E.marks = (DecoratedSurface.empty r).marks)
    (hb : ∀ i, f (E.base i) ∈ range (DecoratedSurface.empty r).base)
    (hc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      E.cohomologyClass (DecoratedSurface.empty r).cohomologyClass)
    {G : CobordismGraph (S := E) (S' := sphere r 0)
      ((B.cobordism r 0).toBordismB.relabelIn f hf)}
    (hsupp : ∀ w : B.W.carrier, w ∈ G.support ↔
      ((B.ι w).2.1 = 0 ∧ (B.ι w).2.2 = 0) ∨ B.ι w ∈ smallSquare '' unitSquare)
    (hfig₁ : G.figure.1 = (B.graph r).figure.1)
    (hfig₂ : (fun w => (B.ι ∘ w.1, w.2)) '' G.figure.2 =
      {(unitSquare.domRestrict smallSquare, Arrow.mk (𝟙 (𝟙_ (WeightModuleB r))))})
    {X : DecoratedCobordism E (sphere r 0)}
    (θ : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      ((B.cobordism r 0).toBordismB.relabelIn f hf).carrier)
    (hθ : IsBordismEquiv X.toBordismB ((B.cobordism r 0).toBordismB.relabelIn f hf) θ)
    (hG : X.graph.map θ hθ = G) (hX : X.cohomologyClass = 0) (hw : X.weight = 0) :
    (X.map ((B.cobordism r 0).toBordismB.relabelIn f hf) θ hθ).IsGluing (B.coCobordism r hr 0)
      ((loopCobordism r hr).relabelIn f hf hm hb hc) := by
  subst hG
  set M := X.map ((B.cobordism r 0).toBordismB.relabelIn f hf) θ hθ with hM
  have hM0 : M.cohomologyClass = 0 := by
    show relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (X.graph.complMapSymm θ hθ) (X.graph.mapsTo_complMapSymm θ hθ) X.cohomologyClass = 0
    rw [hX, map_zero]
  obtain ⟨-, -, hrange, -⟩ := B.isSpaceModel
  have hball : ∀ w : B.W.carrier, (B.ι w).1 ^ 2 + (B.ι w).2.1 ^ 2 + (B.ι w).2.2 ^ 2 ≤ 1 :=
    fun w => by
      have h : B.ι w ∈ range B.ι := mem_range_self w
      rw [hrange] at h
      exact h
  have hsZ : ((loopCobordism r hr).relabelIn f hf hm hb hc).graph.support =
      (loopCobordism r hr).graph.support :=
    (loopCobordism r hr).support_relabelInGraph f hf hm
  have hsq : ∀ {q : ℝ × ℝ}, q ∈ unitSquare →
      j₁ (B.σ (smallSquare q)) = UnitBall.ballFlip (UnitBall.ballLift
        (UnitBall.radialTwist φ (smallSquare q))) := fun hq => by
    rw [hj₁, Function.comp_apply, B.ι_σ ((smallSquare_le hq).trans (by norm_num))]
  -- the points
  have hs₁ : ∀ w : B.W.carrier, j₁ w ∈ (loopCobordism r hr).graph.support ↔
      w ∈ (X.graph.map θ hθ).support := fun w => by
    refine (mem_support_loopCobordism_iff hr _).trans (Iff.trans (or_congr ?_ ?_) (hsupp w).symm)
    · obtain ⟨c, hc', he⟩ := UnitBall.exists_radialTwist_eq_smul hd hR (B.ι w)
      rw [hj₁, Function.comp_apply, UnitBall.ballVal_ballFlip,
        UnitBall.poleReflection_apply_of_ne _ (by decide),
        UnitBall.poleReflection_apply_of_ne _ (by decide), he, UnitBall.ballVal_ballLift_eq]
      have hn : 0 < (c * (B.ι w).1) ^ 2 + (c * (B.ι w).2.1) ^ 2 + (c * (B.ι w).2.2) ^ 2 + 1 := by
        positivity
      simp [hc'.ne', hn.ne']
    · refine ⟨fun ⟨q, hq, he⟩ => ⟨q, hq, ?_⟩, fun ⟨q, hq, he⟩ => ⟨q, hq, ?_⟩⟩
      · have e : j₁ (B.σ (smallSquare q)) = j₁ w := UnitBall.ballVal_injective <| by
          rw [hsq hq, ballVal_flipLift_smallSquare hR hq, he]
        rw [← hglue.injective_left e, B.ι_σ ((smallSquare_le hq).trans (by norm_num))]
      · rw [hj₁, Function.comp_apply, ← he, ballVal_flipLift_smallSquare hR hq]
  have hs₂ : ∀ w : B.W.carrier, j₂ w ∈ (loopCobordism r hr).graph.support ↔
      w ∈ (B.coGraph r).support := fun w => by
    rw [B.support_coGraph]
    refine (mem_support_loopCobordism_iff hr _).trans (Iff.trans ?_ (B.mem_support_graph_iff w).symm)
    have hno : UnitBall.ballVal (j₂ w) ∉ sphereSquare '' unitSquare := by
      rw [hj₂]
      exact ballVal_ballLift_notMem (hball w)
    rw [or_iff_left hno, hj₂, Function.comp_apply, UnitBall.ballVal_ballLift_eq]
    have hn : 0 < (B.ι w).1 ^ 2 + (B.ι w).2.1 ^ 2 + (B.ι w).2.2 ^ 2 + 1 := by
      positivity
    simp [hn.ne']
  -- the figures
  have hne : (loopDrawing r).nhd.Nonempty :=
    ⟨_, (loopDrawing r).support_subset_nhd (Or.inl (mem_iUnion.2
      ⟨(0 : Fin 1), 0, ⟨le_rfl, zero_le_one⟩, rfl⟩))⟩
  have hZ : (loopCobordism r hr).graph.figure =
      ManifoldFigure.ofChart (loopDrawing r).chart (loopDrawing r).diagram.figure :=
    CobordismGraph.figure_ofDrawing _ _ hne
  have hB := B.image_figure_graph_flipLift (r := r) hφ hd hR h0 hj₁
  have hN := B.image_figure_coGraph_lift (r := r) hj₂
  have hcov := hglue.range_union
  have : Subsingleton (singularCohomologyB ℝ (sphere r 0).surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  obtain ⟨β, hβ', -⟩ := (sphere r 0).isLagrangian
  refine ⟨j₁, j₂, hglue.relabelIn f hf, ?_, ?_, ?_, ⟨0, ?_, ?_, ?_⟩, β, hβ', ?_⟩
  · refine hsZ.trans (Set.ext fun x => ⟨fun hx => ?_, ?_⟩)
    · rcases (hcov.symm ▸ mem_univ x : x ∈ range j₁ ∪ range j₂) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      exacts [Or.inl ⟨w, (hs₁ w).1 hx, rfl⟩, Or.inr ⟨w, (hs₂ w).1 hx, rfl⟩]
    · rintro (⟨w, hw', rfl⟩ | ⟨w, hw', rfl⟩)
      exacts [(hs₁ w).2 hw', (hs₂ w).2 hw']
  · refine UnitBall.injective_sphereLift.image_injective ?_
    have hB' : UnitBall.sphereLift '' (((B.graph r).figure.map j₁).1 ∪
        ((B.coGraph r).figure.map j₂).1) =
        UnitBall.circleBand r ({v | 0 < v 3} ∪ {v | v 3 < 0}) := by
      rw [UnitBall.circleBand_union, image_union]
      exact congrArg₂ (· ∪ ·) hB hN
    let T : ManifoldFigure r B.W.carrier := M.graph.figure
    have hM1 : (T.map j₁).1 =
        ((B.graph r).figure.map j₁).1 :=
      congrArg (fun S => (ManifoldFigure.map (r := r) (X := B.W.carrier) j₁ (S, ∅)).1) hfig₁
    refine Eq.trans ?_ (congrArg (fun S => UnitBall.sphereLift '' (S ∪
      ((B.coGraph r).figure.map j₂).1)) hM1).symm
    refine Eq.trans ?_ hB'.symm
    show UnitBall.sphereLift '' {z ∈ (loopCobordism r hr).graph.figure.1 |
      z.1 ∉ range (j₁ ∘ B.W.outEnd)} = _
    rw [hZ]
    ext y
    constructor
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      have h : UnitBall.sphereLift z ∈ UnitBall.circleBand r univ := by
        rw [← image_loopDrawing]
        exact mem_image_of_mem _ hz
      obtain ⟨v, ⟨hv, -⟩, a, ha', b, hb', c, he⟩ := h
      have hv3 : v 3 ≠ 0 := fun h3 => hz' ((hseam _).2 (by
        rw [show UnitBall.ballVal z.1 = v from congrArg Prod.fst he]
        exact h3))
      refine ⟨v, ⟨hv, ?_⟩, a, ha', b, hb', c, he⟩
      rcases lt_or_gt_of_ne hv3 with h | h
      exacts [Or.inr h, Or.inl h]
    · rintro ⟨v, ⟨hv, hv'⟩, a, ha', b, hb', c, rfl⟩
      obtain ⟨z, hz, he⟩ := (image_loopDrawing (r := r)).ge
        ⟨v, ⟨hv, mem_univ _⟩, a, ha', b, hb', c, rfl⟩
      refine ⟨z, ⟨hz, fun hz' => ?_⟩, he⟩
      have h3 := (hseam _).1 hz'
      rw [show UnitBall.ballVal z.1 = v from congrArg Prod.fst he] at h3
      rcases hv' with h | h
      · exact h.ne' h3
      · exact h.ne h3
  · have hn₂ : ((B.coGraph r).figure.map j₂).2 = ∅ :=
      (B.image_figure_snd (r := r) j₁ j₂).2
    refine Eq.trans ?_ (congrArg (fun S => _ ∪ S) hn₂).symm
    refine Eq.trans ?_ (union_empty _).symm
    show (loopCobordism r hr).graph.figure.2 = _
    rw [hZ]
    have hval : ∀ (w : (↥unitSquare → B.W.carrier) × Arrow (WeightModuleB r)),
        w ∈ (X.graph.map θ hθ).figure.2 →
        (j₁ ∘ w.1, w.2) = ((fun q : ↥unitSquare => (loopDrawing r).chart (squareAt 1 q.1)),
          Arrow.mk (𝟙 (𝟙_ (WeightModuleB r)))) := fun w hw' => by
      have h := hfig₂.subset (mem_image_of_mem _ hw')
      have h1 : B.ι ∘ w.1 = unitSquare.domRestrict smallSquare := congrArg Prod.fst h
      have h2 : w.2 = Arrow.mk (𝟙 (𝟙_ (WeightModuleB r))) := congrArg Prod.snd h
      refine Prod.ext (funext fun q => UnitBall.ballVal_injective ?_) h2
      show UnitBall.ballVal (j₁ (w.1 q)) = UnitBall.ballVal ((loopDrawing r).chart (squareAt 1 q.1))
      rw [ballVal_loopDrawing_squareAt q.2, hj₁, Function.comp_apply,
        show B.ι (w.1 q) = smallSquare q.1 from congrFun h1 q, ballVal_flipLift_smallSquare hR q.2]
    obtain ⟨w₀, hw₀, -⟩ := hfig₂.ge (mem_singleton _)
    refine Set.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨w₀, hw₀, (hval w₀ hw₀).trans rfl⟩
    · rintro ⟨w, hw', rfl⟩
      exact ⟨_, ⟨(0 : Fin 1), rfl⟩, (hval w hw').symm⟩
  · refine ⟨⟨fun x => ⟨j₁ x.1, fun hx => x.2 ((hs₁ x.1).1 (hsZ.le hx))⟩,
      (hglue.continuous_left.comp continuous_subtype_val).subtype_mk _⟩, fun x hx => ?_,
      fun _ => rfl, (map_zero _).trans hM0.symm⟩
    rcases hx with ⟨e, -, -⟩ | ⟨y, hy, he⟩
    · exact isEmptyElim e
    · exact Or.inr ⟨y, hy, congrArg j₁ he⟩
  · refine ⟨⟨fun x => ⟨j₂ x.1, fun hx => x.2 ((hs₂ x.1).1 (hsZ.le hx))⟩,
      (hglue.continuous_right.comp continuous_subtype_val).subtype_mk _⟩, fun x hx => ?_,
      fun _ => rfl, map_zero _⟩
    rcases hx with ⟨e, he', he⟩ | ⟨e, -, -⟩
    · exact Or.inr ⟨e, he', ((hglue.eq_iff _ _).2 ⟨e, rfl, rfl⟩).trans (congrArg j₂ he)⟩
    · exact isEmptyElim e
  · refine ⟨ContinuousMap.id _, fun x hx => Or.inl hx, fun _ => rfl, (map_zero _).trans ?_⟩
    exact (map_zero _).symm
  · rw [LinearMap.BilinForm.maslovIndex_of_subsingleton]
    show (0 : ℤ) = X.weight + 0 - 0
    rw [hw]
    rfl

/-- **The value of the pants on two unit balls.**  At an odd level `r ≥ 2` there are models
`B` of the unit ball and `P` of the pants, a disjoint union of two copies of the unit ball and a
closing of its composite with the pants by `B` read backwards on which `η d(0)` is a value of `Z`: as much as on the
gluing of the unit ball with itself read backwards. -/
theorem exists_isGluing_isValue_pants_eq (hr : Odd r) (hr2 : 2 ≤ r) :
    ∃ (B : UnitBall.Model) (P : Pants.Model)
      (U : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
        ((sphere r 0).sum (sphere r 0)))
      (X : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
        (sphere r 0))
      (Z : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
        (DecoratedSurface.empty r)),
      (B.cobordism r 0).IsDisjointUnion (B.cobordism r 0) U ∧ U.IsGluing (P.cobordism r 0) X ∧
        X.IsGluing (B.coCobordism r hr 0) Z ∧ Z.IsValue (eta r * modifiedDim r 0) := by
  obtain ⟨B, φ, j₁, j₂, hφ, hd, hR, h0, hglue, hj₁, hj₂, hseam⟩ := UnitBall.exists_model_halves
  obtain ⟨ψ, h⟩ := exists_isProfile
  have : IsEmpty ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)).surface.carrier :=
    inferInstanceAs (IsEmpty ((DecoratedSurface.empty r).surface.carrier ⊕
      (DecoratedSurface.empty r).surface.carrier))
  obtain ⟨f, hf, hm, hb, hc⟩ := DecoratedSurface.exists_relabelling_of_isEmpty
    ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)) (DecoratedSurface.empty r)
  obtain ⟨P, a₁, a₂, hA, hl, hrt, hP⟩ := exists_isGluing_pants B B f hf h
  obtain ⟨U, hU⟩ := DecoratedCobordism.exists_isDisjointUnion (M₁ := B.cobordism r 0)
    (M₂ := B.cobordism r 0)
  obtain ⟨X, hX⟩ := U.exists_isGluing (P.cobordism r 0)
  obtain ⟨θ, hθ, hsupp, hfig₁, hfig₂⟩ :=
    exists_isBordismEquiv_figure_eq h hA hl hrt hP hm hU hX
  obtain ⟨hX0, hw⟩ := cohomologyClass_eq_zero_of_pants hr hU hX
  have hg := exists_isGluing_loopCobordism hr hφ hd hR h0 hglue hj₁ hj₂ hseam f hf hm hb hc
    hsupp hfig₁ hfig₂ θ hθ rfl hX0 hw
  obtain ⟨Z, hZ⟩ := X.exists_isGluing (B.coCobordism r hr 0)
  have hv := (DecoratedCobordism.isValue_relabelIn_iff (X := loopCobordism r hr) f hf hm hb hc
    (eta r * modifiedDim r 0)).2 (isValue_loopCobordism hr hr2)
  exact ⟨B, P, U, X, Z, hU, hX, hZ, hv.of_isDiffeomorphic
    (hZ.isDiffeomorphic_congr (X.isDiffeomorphic_map _ θ hθ) (.refl _) hg).symm⟩

/-- **A nonzero value of the pants on two unit balls.**  At an odd level `r ≥ 2` there are models
`B` of the unit ball and `P` of the pants, a disjoint union of two copies of the unit ball and a
closing of its composite with the pants on which a value of `Z` is not zero. -/
theorem exists_isGluing_isValue_pants (hr : Odd r) (hr2 : 2 ≤ r) :
    ∃ (B : UnitBall.Model) (P : Pants.Model)
      (U : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
        ((sphere r 0).sum (sphere r 0)))
      (X : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
        (sphere r 0))
      (N : DecoratedCobordism (sphere r 0) (DecoratedSurface.empty r))
      (Z : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
        (DecoratedSurface.empty r)) (v : ℂ),
      (B.cobordism r 0).IsDisjointUnion (B.cobordism r 0) U ∧ U.IsGluing (P.cobordism r 0) X ∧
        X.IsGluing N Z ∧ Z.IsValue v ∧ v ≠ 0 := by
  obtain ⟨B, P, U, X, Z, hU, hX, hZ, hv⟩ := exists_isGluing_isValue_pants_eq hr hr2
  exact ⟨B, P, U, X, _, Z, _, hU, hX, hZ, hv, mul_ne_zero (UnitBall.eta_ne_zero_of_two_le hr2)
    (ModifiedDim.ne_zero (by omega) (Or.inr ⟨0, by simp⟩))⟩

end CGP.UnitValue
