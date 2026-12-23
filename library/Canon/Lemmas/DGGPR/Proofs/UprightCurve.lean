/-
The ribbons of a graph in a bordism as framed curves in their direction.
-/
import Canon.Lemmas.DGGPR.Proofs.RibbonCurve
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.DualRibbon

/-!
# The ribbons of a graph in a bordism, run in their direction

A ribbon that is no annulus is a smooth framed curve which runs in the direction of the ribbon, is
attached to coupons in the bordism as in the drawing, and runs into marked points evenly along the
collars.

## Main definitions

* `DGGPR.CobordismGraph.IsUprightCurve h ρ θ A`: a framed curve along a ribbon in its direction.

## Main results

* `DGGPR.CobordismGraph.exists_isUprightCurve`: the curve.
* `DGGPR.CobordismGraph.IsUprightCurve.isAttached`: it is attached as in the drawing.
-/

open BordismB CategoryTheory RibbonGraphB Set FieldTheoryResults.Orbifold.Dual
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DGGPR.CobordismGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  (G : CobordismGraph (S := S) (S' := S') W)

/-- The framed curve `A`, smooth up to the boundary and embedded, runs along the ribbon `ρ` in its
direction, at the time `u` past the parameter `θ u`, and at free ends evenly along the collar into a
marked point. -/
structure IsUprightCurve (h : G.nhd.Nonempty) (ρ : Fin G.diagram.graph.ribbons) (θ : ℝ → ℝ)
    (A : ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier) : Prop where
  /-- The curve is smooth, with its framing. -/
  smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞ A (Icc 0 1)
  /-- The framing is nowhere tangent, and the curve is regular. -/
  independent : ∀ u ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
    ![(mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun w => (A w).1) (Icc 0 1) u (1 : ℝ) :
      EuclideanSpace ℝ (Fin (2 + 1))), (A u).2]
  /-- The curve has no double point. -/
  injOn : InjOn (fun u => (A u).1) (Icc 0 1)
  /-- But for the free ends it runs along the ribbon, with its framing and in its direction. -/
  inside : ∀ u ∈ Icc (0 : ℝ) 1,
    (∀ e, G.diagram.graph.IsFree (ρ, e) → u ≠ level (e == G.diagram.graph.dir ρ)) →
    θ u ∈ G.inside ρ ∧ A u = G.framedRibbon h ρ (θ u) ∧ ∃ k > (0 : ℝ),
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun w => (A w).1) (Icc 0 1) u (1 : ℝ) :
        EuclideanSpace ℝ (Fin (2 + 1))) = (k * outward (G.diagram.graph.dir ρ)) •
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (G.diagram.strand ρ (θ u))
            (deriv (G.diagram.strand ρ) (θ u)) : EuclideanSpace ℝ (Fin (2 + 1)))
  /-- It reaches every point of the ribbon inside the bordism. -/
  surjective : ∀ v ∈ G.inside ρ, ∃ u ∈ Icc (0 : ℝ) 1,
    (∀ e, G.diagram.graph.IsFree (ρ, e) → u ≠ level (e == G.diagram.graph.dir ρ)) ∧ θ u = v
  /-- It keeps the ends at coupons. -/
  attached : ∀ e, ¬G.diagram.graph.IsFree (ρ, e) →
    θ (level (e == G.diagram.graph.dir ρ)) = level e
  /-- At a free end it runs evenly into a marked point. -/
  free : ∀ e, G.diagram.graph.IsFree (ρ, e) →
    (∃ p ∈ S.marks, RunsInto W.inCollar A (e == G.diagram.graph.dir ρ) p.pt p.vec) ∨
      ∃ p ∈ S'.marks, RunsInto W.outCollar A (e == G.diagram.graph.dir ρ) p.pt p.vec

variable {G}

/-- The velocity of a reversed curve. -/
theorem mfderivWithin_one_sub {X Y : BordismB.ClosedOrientedManifold 2} {V : BordismB X Y}
    {γ : ℝ → V.carrier}
    (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) γ (Icc 0 1)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun w => γ (1 - w)) (Icc 0 1) u (1 : ℝ) :
      EuclideanSpace ℝ (Fin (2 + 1))) =
        -(mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) γ (Icc 0 1) (1 - u) (1 : ℝ) :
          EuclideanSpace ℝ (Fin (2 + 1))) := by
  have hm : MapsTo (fun w : ℝ => 1 - w) (Icc 0 1) (Icc 0 1) := fun w hw =>
    ⟨by linarith [hw.2], by linarith [hw.1]⟩
  refine (DefectTQFT.velocity_eq (φ := fun w : ℝ => 1 - w) (v := -1) hu (hγ _ (hm hu))
    (by simpa using (hasDerivAt_id u).const_sub 1) hm Filter.EventuallyEq.rfl).trans ?_
  exact map_neg (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) γ (Icc 0 1) (1 - u) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) 1

/-- **A ribbon that is no annulus is a framed curve in its direction.** -/
theorem exists_isUprightCurve (h : G.nhd.Nonempty) {ρ : Fin G.diagram.graph.ribbons}
    (hann : G.diagram.graph.annular ρ = false) : ∃ θ A, G.IsUprightCurve h ρ θ A := by
  obtain ⟨θ, A, hA⟩ := exists_isRibbonCurve h hann
  cases hd : G.diagram.graph.dir ρ
  · have hm : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ∈ Icc (0 : ℝ) 1 := fun w hw =>
      ⟨by linarith [hw.2], by linarith [hw.1]⟩
    have hl : ∀ e : Bool, level (e == false) = 1 - level e := fun e => by cases e <;> simp [level]
    have hγ : MDifferentiableOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun w => (A w).1) (Icc 0 1) :=
      (contMDiffOn_proj hA.smooth).mdifferentiableOn (by simp)
    have hs : ∀ u ∈ Icc (0 : ℝ) 1,
        (∀ e, G.diagram.graph.IsFree (ρ, e) → u ≠ level (e == G.diagram.graph.dir ρ)) ↔
          1 - u ∈ G.inside ρ := fun u hu => by
      rw [mem_inside_iff (hm u hu), hd]
      refine forall₂_congr fun e _ => not_congr ?_
      rw [hl]
      constructor <;> intro h <;> linarith
    refine ⟨fun u => θ (1 - u), fun u => A (1 - u), ?_, fun u hu => ?_, fun u hu v hv e => ?_,
      fun u hu hf => ?_, fun v hv => ?_, fun e he => ?_, fun e he => ?_⟩
    · exact hA.smooth.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn hm
    · rw [mfderivWithin_one_sub hγ hu]
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      rw [smul_neg, ← neg_smul] at hab
      obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (hA.independent _ (hm u hu)) _ _ hab
      exact ⟨neg_eq_zero.1 h1, h2⟩
    · have := hA.injOn (hm u hu) (hm v hv) e
      linarith
    · have hu' := (hs u hu).1 hf
      obtain ⟨k, hk, hv⟩ := hA.velocity _ hu'
      have hneg : ∀ x : EuclideanSpace ℝ (Fin (2 + 1)), -(k • x) = (k * outward false) • x :=
        fun x => by simp [outward]
      refine ⟨hA.bijOn.mapsTo hu', hA.eq _ hu', k, hk, ?_⟩
      rw [mfderivWithin_one_sub hγ hu, hv, hd]
      exact hneg _
    · obtain ⟨u, hu, rfl⟩ := hA.bijOn.surjOn hv
      exact ⟨1 - u, hm u hu.1, (hs _ (hm u hu.1)).2 (by rwa [sub_sub_cancel]),
        congrArg θ (sub_sub_cancel 1 u)⟩
    · show θ (1 - level _) = _
      rw [hd, hl, sub_sub_cancel]
      exact hA.attached e he
    · have key : ∀ {Z : BordismB.ClosedOrientedManifold 2}
          {c : EuclideanHalfSpace 1 × Z.carrier → W.carrier} {x : Z.carrier}
          {v : TangentSpace (𝓡 2) x}, RunsInto c A e x v →
            RunsInto c (fun u => A (1 - u)) (e == false) x v := by
        rintro Z c x v ⟨h1, δ, hδ, k, hk, h2⟩
        have h3 : ∀ s, |1 - s - level e| = |s - level (e == false)| := fun s => by
          rw [hl, abs_sub_comm, show level e - (1 - s) = s - (1 - level e) by ring]
        refine ⟨?_, δ, hδ, k, hk, fun s hs hsδ => ?_⟩
        · show (A (1 - level _)).1 = _
          rw [hl, sub_sub_cancel]
          exact h1
        · show A (1 - s) = _
          rw [h2 _ (hm s hs) ((h3 s).trans_lt hsδ), h3]
      rw [hd]
      obtain ⟨_ | _, p, hp, -, -, h1⟩ := hA.free e he
      · exact Or.inl ⟨p, hp, key h1⟩
      · exact Or.inr ⟨p, hp, key h1⟩
  · have hs : ∀ u ∈ Icc (0 : ℝ) 1,
        (∀ e, G.diagram.graph.IsFree (ρ, e) → u ≠ level (e == G.diagram.graph.dir ρ)) ↔
          u ∈ G.inside ρ := fun u hu => by
      rw [mem_inside_iff hu, hd]
      simp only [beq_true]
    refine ⟨θ, A, hA.smooth, hA.independent, hA.injOn, fun u hu hf => ?_, fun v hv => ?_,
      fun e he => ?_, fun e he => ?_⟩
    · have hu' := (hs u hu).1 hf
      obtain ⟨k, hk, hv⟩ := hA.velocity _ hu'
      exact ⟨hA.bijOn.mapsTo hu', hA.eq _ hu', k, hk, by simpa [hd, outward] using hv⟩
    · obtain ⟨u, hu, rfl⟩ := hA.bijOn.surjOn hv
      exact ⟨u, hu.1, (hs u hu.1).2 hu, rfl⟩
    · rw [hd, beq_true]
      exact hA.attached e he
    · rw [hd, beq_true]
      obtain ⟨_ | _, p, hp, -, -, h1⟩ := hA.free e he
      · exact Or.inl ⟨p, hp, h1⟩
      · exact Or.inr ⟨p, hp, h1⟩

variable {h : G.nhd.Nonempty} {ρ : Fin G.diagram.graph.ribbons} {θ : ℝ → ℝ}
  {A : ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier}

/-- The end of the curve at a coupon. -/
theorem IsUprightCurve.inside_attached (hA : G.IsUprightCurve h ρ θ A) {e : Bool}
    (he : ¬G.diagram.graph.IsFree (ρ, e)) :
    level e ∈ G.inside ρ ∧ A (level (e == G.diagram.graph.dir ρ)) = G.framedRibbon h ρ (level e) ∧
      ∃ k > (0 : ℝ), (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun w => (A w).1) (Icc 0 1)
        (level (e == G.diagram.graph.dir ρ)) (1 : ℝ) : EuclideanSpace ℝ (Fin (2 + 1))) =
          (k * outward (G.diagram.graph.dir ρ)) •
            (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (G.diagram.strand ρ (level e))
              (deriv (G.diagram.strand ρ) (level e)) : EuclideanSpace ℝ (Fin (2 + 1))) := by
  have h1 := hA.inside _ (level_mem_Icc (e == G.diagram.graph.dir ρ)) fun e' he' hl => he ?_
  · rwa [hA.attached e he] at h1
  · have h2 := level_injective hl
    obtain rfl : e = e' := by
      revert h2
      cases e <;> cases e' <;> cases G.diagram.graph.dir ρ <;> simp
    exact he'

/-- **It is attached to a coupon in the bordism** as in the drawing. -/
theorem IsUprightCurve.isAttached (hA : G.IsUprightCurve h ρ θ A) {e top : Bool}
    {c : Fin G.diagram.graph.coupons} (hb : (ρ, e) ∈ G.diagram.graph.legs c top) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1)
    (hleg : IsLegAt (G.diagram.strand ρ) (G.diagram.framing ρ) (G.diagram.plaque c) e top x)
    {P : ℝ × ℝ → W.carrier}
    (hP : EqOn P (fun q => G.chart h (G.diagram.plaque c q)) unitSquare)
    (hPd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) P (x, level top)) :
    IsAttached P A (e == G.diagram.graph.dir ρ) top x := by
  have hq : (x, level top) ∈ unitSquare := ⟨hx, level_mem_Icc top⟩
  obtain ⟨hv, hAe, k, hk, hvel⟩ := hA.inside_attached fun hf => hf.2 _ _ hb
  obtain ⟨hp, ⟨a, b, hb0, hdir⟩, hdet⟩ := hleg
  have hn : G.diagram.strand ρ (level e) ∈ G.nhd :=
    G.support_subset_nhd ⟨G.diagram.strand_mem_support ρ hv.1, hv.2⟩
  set D : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (G.diagram.strand ρ (level e)) with hD
  have hPD : ∀ w, (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) P (x, level top) w :
      EuclideanSpace ℝ (Fin (2 + 1))) = D (fderiv ℝ (G.diagram.plaque c) (x, level top) w) := by
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) unitSquare (x, level top) :=
      (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) _ hq
        ).uniqueMDiffWithinAt
    have h1 := ((hp ▸ G.mdifferentiableAt_chart h hn).hasMFDerivAt.comp (x, level top)
      (((G.diagram.plaque_contDiff c).differentiable (by simp) (x, level top)).hasFDerivAt
        ).hasMFDerivAt).hasMFDerivWithinAt (s := unitSquare)
    have h2 := (h1.congr_of_eventuallyEq (Filter.eventually_of_mem self_mem_nhdsWithin hP) (hP hq))
    have h3 := hu.eq hPd.hasMFDerivAt.hasMFDerivWithinAt h2
    intro w
    rw [h3, hD, hp]
    rfl
  obtain ⟨φ, h0, h1, h2, h3, h4, h5⟩ := exists_frame (o := W.orientation) (ε := 1)
    (G.mdifferentiableAt_chart h hn) (by simpa using G.preservesAt_chart h _ hn)
    (by simpa using hdet)
  have h6 : -outward (e == G.diagram.graph.dir ρ) * (k * outward (G.diagram.graph.dir ρ)) =
      k * -outward e := by
    cases e <;> cases G.diagram.graph.dir ρ <;> simp [outward]
  have key : ∀ (L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) {g v w : ℝ × ℝ × ℝ},
      -outward e • g = a • v + (b * outward top) • w →
        -outward (e == G.diagram.graph.dir ρ) • (k * outward (G.diagram.graph.dir ρ)) • L g =
          (k * a) • L v + (k * b * outward top) • L w := fun L g v w hg => by
    have h7 := congrArg L hg
    rw [map_smul, map_add, map_smul, map_smul] at h7
    rw [smul_smul, h6, mul_smul, h7, smul_add, smul_smul, smul_smul, mul_assoc]
  refine ⟨?_, k * a, k * b, _, _, (hPD _).symm, (hPD _).symm, mul_pos hk hb0,
    (congrArg _ hvel).trans ?_, φ, ?_, h1, h2, h3, h4, ?_⟩
  · rw [hP hq, hAe]
    exact congrArg (G.chart h) hp
  · exact key D hdir
  · rw [h0, hAe]
    rfl
  · rw [h5, hAe]
    rfl

end DGGPR.CobordismGraph

end
