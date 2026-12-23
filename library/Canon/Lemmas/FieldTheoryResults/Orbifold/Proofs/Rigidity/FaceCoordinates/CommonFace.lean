/-
Coordinates at a common face made smooth.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.CrossingLift
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.SewnFace
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen
import Canon.Other.Proofs.Lemmas.Topology.Shrinking

/-!
# A change at a common face

A homeomorphism supported near the barycentre of a common face makes the two tetrahedra together
smooth there, keeps each once differentiable inside, and the traces to the face end as the axis
at the face with the first direction as framing, up to the velocity.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.IsEndTrace`: a trace in changed coordinates that ends on the axis.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_commonFace_change`
-/

open Set Filter Function Metric CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open DGGPR DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB
open DefectTQFT.SpecialOrbifoldDatum
open FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold.Rigidity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}
  (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W)
  (ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)

/-- The curve `z`, framed by `n`, is a trace from `K` to the face `c` in the chart `T`, shows the
ribbon of the face up to the crossing `l` at the parameters `μ` and ends as the axis at the face,
framed by the first direction up to the velocity. -/
structure IsEndTrace (hn : G.nhd.Nonempty) (c : Fin (orbifoldSystem t).card × Fin 4)
    (T : ℝ × ℝ × ℝ → W.carrier) (K : Set (ℝ × ℝ × ℝ)) (l : ℝ) (μ : ℝ → ℝ)
    (z n : ℝ → ℝ × ℝ × ℝ) : Prop where
  /-- The curve is a trace. -/
  isLegTrace : IsLegTrace K c.2 l z n
  /-- The points are those of the ribbon. -/
  point : ∀ u ∈ Icc 0 l, μ u < 1 → T (z u) =
    G.chart hn (G.diagram.strand (legRibbon G ribbonAt c) (legParam G ribbonAt c (μ u)))
  /-- The velocities point as those of the ribbon. -/
  velocity : ∀ u ∈ Ico 0 l, ∃ r > (0 : ℝ),
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (z u) (derivWithin z (Icc 0 l) u) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      r • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart hn)
        (G.diagram.strand (legRibbon G ribbonAt c) (legParam G ribbonAt c (μ u)))
        (deriv (fun s => G.diagram.strand (legRibbon G ribbonAt c) (legParam G ribbonAt c s))
          (μ u)) : EuclideanSpace ℝ (Fin (2 + 1)))
  /-- The framings are those of the ribbon. -/
  framing : ∀ u ∈ Ico 0 l,
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (z u) (n u) : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart hn)
        (G.diagram.strand (legRibbon G ribbonAt c) (legParam G ribbonAt c (μ u)))
        (G.diagram.framing (legRibbon G ribbonAt c) (legParam G ribbonAt c (μ u)))
  /-- Near the face the curve is the axis. -/
  finish : ∀ᶠ u in 𝓝[<] l, z u = faceDiffeo c.2 (0, 0, l - u) ∧
    ∃ q : ℝ, n u = faceVector c.2 (1, 0, q)
  /-- The curve reaches the barycentre. -/
  finish_eq : z l = faceDiffeo c.2 0

variable {G ribbonAt}

/-- The parameter across a common face of the parameter `u` of the trace to `l` on the side
`up`. -/
def sideParam (up : Bool) (l u : ℝ) : ℝ :=
  outward up * (l - u)

theorem abs_sideParam (up : Bool) {l u : ℝ} (h : u ≤ l) : |sideParam up l u| = l - u := by
  rw [sideParam, abs_mul, abs_of_nonneg (sub_nonneg.2 h)]
  cases up <;> simp [outward]

theorem hasDerivAt_sideParam (up : Bool) (l u : ℝ) :
    HasDerivAt (sideParam up l) (-outward up) u := by
  show HasDerivAt (fun u => outward up * (l - u)) _ u
  simpa using ((hasDerivAt_id u).const_sub l).const_mul (outward up)

/-- Near the face the parameters across it are inside the interval of the crossing. -/
theorem sideParam_mem (up : Bool) {l a u : ℝ} (ha : 0 < a) (hu : u ∈ Icc (l - a / 2) l) :
    sideParam up l u ∈ sideInterval up a ∧ sideParam up l u ∈ Ioo (-a) a ∧
      (u < l → sideParam up l u ≠ 0) := by
  obtain ⟨h1, h2⟩ := hu
  cases up <;> simp [sideParam, outward, sideInterval] <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intros <;> (try intro) <;> linarith

/-- The parameters of both traces across a face are those between their coupons. -/
theorem sideParam_mem_Icc (up : Bool) {va vb u : ℝ} (ha : 0 ≤ va) (hb : 0 ≤ vb)
    (hu : u ∈ Icc 0 (if up then vb else va)) :
    sideParam up (if up then vb else va) u ∈ Icc (-va) vb := by
  obtain ⟨h1, h2⟩ := hu
  cases up <;> simp [sideParam, outward] at * <;> constructor <;> linarith

/-- The two traces across a face read on their sides. -/
theorem sideEquiv_crossCoord (ja jb : Fin 4) (za zb : ℝ → ℝ × ℝ × ℝ) (va vb : ℝ) {u : ℝ} :
    (u ≤ va → sideEquiv false (crossCoord ja jb za zb va vb (sideParam false va u)) =
      (faceDiffeo ja).symm (za u)) ∧
    (u < vb → sideEquiv true (crossCoord ja jb za zb va vb (sideParam true vb u)) =
      (faceDiffeo jb).symm (zb u)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [crossCoord, sideParam, outward, sideEquiv_self, h]
  · simp [crossCoord, sideParam, outward, sideEquiv_self, not_le.2 h]

/-- **A trace changed by a lift at its face.** -/
theorem isEndTrace_of_lift {hn : G.nhd.Nonempty} {c : Fin (orbifoldSystem t).card × Fin 4}
    {T : ℝ × ℝ × ℝ → W.carrier} {e : W.carrier → W.carrier} {K : Set (ℝ × ℝ × ℝ)} {l : ℝ}
    {μ : ℝ → ℝ} {z n : ℝ → ℝ × ℝ × ℝ} (htr : IsLegTrace K c.2 l z n)
    (hμ : ∀ u ∈ Icc 0 l, μ u = u) (hl1 : l < 1) {R : ℝ} (hR : R ≤ 1 / 12)
    (hnear : ∀ w ∈ ball (0 : ℝ × ℝ × ℝ) R,
      faceDiffeo c.2 w ∈ quarterRegion c.2 ∧ ∀ p ∈ K, w.2.2 / 4 < (legCoord c.2 p).2.2)
    {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {S Fr w x : ℝ → ℝ × ℝ × ℝ} {a₀ a₁ : ℝ} {up : Bool}
    (hw : IsLift Φ R S Fr w x a₀) (ha₀ : 0 < a₀) (ha₁ : a₁ = a₀ / 2) (hlt : a₁ < l)
    (hpoint : ∀ u ∈ Icc 0 l, μ u < 1 → T (z u) =
      G.chart hn (G.diagram.strand (legRibbon G ribbonAt c) (legParam G ribbonAt c (μ u))))
    (hvelocity : ∀ u ∈ Ico 0 l, ∃ r > (0 : ℝ),
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (z u) (derivWithin z (Icc 0 l) u) :
          EuclideanSpace ℝ (Fin (2 + 1))) =
        r • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart hn)
          (G.diagram.strand (legRibbon G ribbonAt c) (legParam G ribbonAt c (μ u)))
          (deriv (fun s => G.diagram.strand (legRibbon G ribbonAt c) (legParam G ribbonAt c s))
            (μ u)) : EuclideanSpace ℝ (Fin (2 + 1))))
    (hframing : ∀ u ∈ Ico 0 l,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (z u) (n u) : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart hn)
          (G.diagram.strand (legRibbon G ribbonAt c) (legParam G ribbonAt c (μ u)))
          (G.diagram.framing (legRibbon G ribbonAt c) (legParam G ribbonAt c (μ u))))
    (hparam : ∀ u, G.diagram.strand (legRibbon G ribbonAt c) (legParam G ribbonAt c u) =
        S (sideParam up l u) ∧
      G.diagram.framing (legRibbon G ribbonAt c) (legParam G ribbonAt c u) =
        Fr (sideParam up l u))
    (hS : ContDiff ℝ ∞ S)
    (hwce : ∀ u ∈ Icc (l - a₁) (l - a₁ / 2),
      faceDiffeo c.2 (sideEquiv up (w (sideParam up l u))) = z u)
    (hold : ∀ u ∈ Ico 0 l, u ≤ l - a₁ / 2 → (e ∘ T) =ᶠ[𝓝 (z u)] T)
    (hinj : ∀ u ∈ Ico 0 l, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (z u)))
    (hread : ∀ y ∈ ball (0 : ℝ × ℝ × ℝ) R, 0 < (sideEquiv up y).2.2 →
      (e ∘ T) (faceDiffeo c.2 (sideEquiv up y)) = G.chart hn (Φ y) ∧
      ∀ q, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (e ∘ T) (faceDiffeo c.2 (sideEquiv up y))
          (faceVector c.2 (sideEquiv up q)) : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart hn) (Φ y) (fderiv ℝ Φ y q))
    (h0 : e (T (faceDiffeo c.2 0)) = G.chart hn (S 0)) :
    IsEndTrace G ribbonAt hn c (e ∘ T) K l μ
      (followedBy (l - a₁) z fun u => faceDiffeo c.2 (sideEquiv up (w (sideParam up l u))))
      (followedBy (l - a₁) n fun u => faceVector c.2 (sideEquiv up (x (sideParam up l u)))) := by
  set tc := sideParam up l
  set wc := fun u => sideEquiv up (w (tc u))
  set xc := fun u => sideEquiv up (x (tc u))
  set l₀ := l - a₁ with hl₀
  set m := l - a₁ / 2 with hm
  have ha0 : 0 < a₁ := by linarith
  have hl0 : (0 : ℝ) ≤ l₀ := by linarith [hl₀]
  have hl₀m : l₀ < m := by linarith [hl₀, hm]
  have hml : m < l := by linarith [hm]
  have hoo : outward up * outward up = 1 := by cases up <;> simp [outward]
  have htc : ∀ u ∈ Icc l₀ l, tc u ∈ sideInterval up a₀ ∧ tc u ∈ Ioo (-a₀) a₀ ∧
      (u < l → tc u ≠ 0) := fun u hu => sideParam_mem up ha₀ ⟨by linarith [hu.1], hu.2⟩
  have hat : ∀ u ∈ Ico l₀ l, w (tc u) ∈ ball (0 : ℝ × ℝ × ℝ) R ∧ 0 < (wc u).2.2 ∧
      Φ (w (tc u)) = S (tc u) := fun u hu => by
    obtain ⟨h1, h2, h3⟩ := htc u ⟨hu.1, hu.2.le⟩
    exact ⟨hw.mem _ h2, hw.side up _ h1 h2 (h3 hu.2), hw.apply_eq _ h2⟩
  have hframe : ∀ u ∈ Ico l₀ l,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (e ∘ T)
        (faceDiffeo c.2 (wc u)) (faceVector c.2 (xc u)) : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart hn) (S (tc u)) (Fr (tc u)) :=
    fun u hu => by
      obtain ⟨-, h2, h3⟩ := htc u ⟨hu.1, hu.2.le⟩
      obtain ⟨h4, h5, h6⟩ := hat u hu
      refine ((hread _ h4 h5).2 _).trans ?_
      rw [hw.framing _ h2 (h3 hu.2)]
      erw [h6]
  have hxe : ∀ u ∈ Icc l₀ m, faceVector c.2 (xc u) = n u := fun u hu => by
    have hu0 : u ∈ Ico 0 l := ⟨hl0.trans hu.1, hu.2.trans_lt hml⟩
    apply hinj u hu0
    have h2 := hframe u ⟨hu.1, hu0.2⟩
    rw [show faceDiffeo c.2 (wc u) = z u from hwce u hu, (hold u hu0 hu.2).mfderiv_eq] at h2
    refine h2.trans ?_
    have h3 := hframing u hu0
    rw [hμ u (Ico_subset_Icc_self hu0), (hparam u).1, (hparam u).2] at h3
    exact h3.symm
  have hwd : ∀ u ∈ Icc l₀ l, ContDiffAt ℝ 1 wc u ∧
      HasDerivAt wc (sideEquiv up (-outward up • deriv w (tc u))) u := fun u hu => by
    have h2 := (htc u hu).2.1
    exact ⟨(sideEquiv up).contDiff.contDiffAt.comp u
        ((hw.contDiffAt _ h2).comp u
          (show ContDiffAt ℝ 1 (fun u => outward up * (l - u)) u by fun_prop)),
      (sideEquiv up).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u
        (((hw.contDiffAt _ h2).differentiableAt one_ne_zero).hasDerivAt.scomp u
          (hasDerivAt_sideParam up l u))⟩
  have hwd' : ∀ u ∈ Icc l₀ l, derivWithin wc (Icc l₀ l) u =
      sideEquiv up (-outward up • deriv w (tc u)) := fun u hu =>
    (hwd u hu).2.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (hl₀m.trans hml) u hu)
  have htl : tc l = 0 := by simp [tc, sideParam]
  have hwl : faceDiffeo c.2 (wc l) = faceDiffeo c.2 0 := by
    show faceDiffeo _ (sideEquiv up (w (tc l))) = _
    rw [htl, hw.axis.self_of_nhds.1, show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl, map_zero]
  have htrace := htr.splice hl0 hl₀m hml hR hnear
    (w := wc) (x := xc) (fun u hu => (hwd u hu).1.contDiffWithinAt)
    (fun u hu => by
      obtain ⟨-, h2, h3⟩ := htc u ⟨hu.1, hu.2.le⟩
      exact ((sideEquiv up).continuous.continuousAt.comp ((hw.continuousAt _ h2 (h3 hu.2)).comp
        (hasDerivAt_sideParam up l u).continuousAt)).continuousWithinAt)
    (fun u hu => ⟨hwce u hu, hxe u hu⟩)
    (fun u hu => by
      rw [mem_ball_zero_iff, norm_sideEquiv, ← mem_ball_zero_iff]
      exact hw.mem _ (htc u hu).2.1)
    (fun u hu => (hat u hu).2.1)
    (by
      show (sideEquiv up (w (tc l))).2.2 = 0
      rw [htl, hw.axis.self_of_nhds.1, sideEquiv_depth]
      simp)
    (fun u hu => by
      rw [hwd' u hu, sideEquiv_depth, Prod.smul_snd, Prod.smul_snd, smul_eq_mul]
      nlinarith [hw.ascends _ (htc u hu).2.1])
    (fun u hu => by
      obtain ⟨-, h2, h3⟩ := htc u ⟨hu.1, hu.2.le⟩
      rw [hwd' u ⟨hu.1, hu.2.le⟩]
      show det3 _ _ (sideEquiv up _) < 0
      rw [det3_sideEquiv]
      have e : det3 (-outward up • deriv w (tc u)) FaceCoordinates.sheetDir (x (tc u)) =
          -outward up * det3 (deriv w (tc u)) FaceCoordinates.sheetDir (x (tc u)) := by
        simp [det3]
        ring
      rw [e]
      nlinarith [hw.framed _ h2 (h3 hu.2)])
  have happly : ∀ (f : ℝ × ℝ × ℝ → W.carrier) {p p' y y' : ℝ × ℝ × ℝ}, p = p' → y = y' →
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p y : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p' y' := by
    rintro f p p' y y' rfl rfl
    rfl
  refine ⟨htrace, fun u hu hμ1 => ?_, fun u hu => ?_, fun u hu => ?_, ?_, ?_⟩
  · rcases lt_or_ge u m with hum | hum
    · rw [(followedBy_eventuallyEq_left hwce hum).self_of_nhds]
      exact ((hold u ⟨hu.1, hum.trans hml⟩ hum.le).self_of_nhds).trans (hpoint u hu hμ1)
    · have hu' := hl₀m.trans_le hum
      rw [(followedBy_eventuallyEq_right hu').self_of_nhds, hμ u hu, (hparam u).1]
      rcases hu.2.lt_or_eq with hlt' | rfl
      · obtain ⟨h4, h5, h6⟩ := hat u ⟨hu'.le, hlt'⟩
        exact ((hread _ h4 h5).1).trans (congrArg _ h6)
      · show e (T (faceDiffeo c.2 (wc u))) = _
        rw [hwl, htl]
        exact h0
  · rcases lt_or_ge u m with hum | hum
    · obtain ⟨r', hr', e'⟩ := hvelocity u hu
      refine ⟨r', hr', ?_⟩
      have hz' := followedBy_eventuallyEq_left hwce hum
      refine (happly _ hz'.self_of_nhds
        ((hz'.filter_mono nhdsWithin_le_nhds).derivWithin_eq hz'.self_of_nhds)).trans ?_
      rw [(hold u hu hum.le).mfderiv_eq]
      exact e'
    · have hu' := hl₀m.trans_le hum
      have hu2 : u ∈ Icc l₀ l := ⟨hu'.le, hu.2.le⟩
      obtain ⟨-, h2, h3⟩ := htc u hu2
      obtain ⟨h4, h5, h6⟩ := hat u ⟨hu'.le, hu.2⟩
      have hr' := followedBy_eventuallyEq_right (z := z) (y := fun u => faceDiffeo c.2 (wc u)) hu'
      have hdS : deriv (fun s => G.diagram.strand (legRibbon G ribbonAt c)
          (legParam G ribbonAt c s)) u = -outward up • deriv S (tc u) := by
        rw [funext fun s => (hparam s).1]
        exact ((hS.differentiable (by simp) _).hasDerivAt.scomp u
          (hasDerivAt_sideParam up l u)).deriv
      refine ⟨1, one_pos, ?_⟩
      refine (happly _ hr'.self_of_nhds
        (((hr'.filter_mono nhdsWithin_le_nhds).derivWithin_eq hr'.self_of_nhds).trans
          (((hasFDerivAt_faceDiffeo _ _).comp_hasDerivAt u
            (hwd u hu2).2).hasDerivWithinAt.derivWithin
              (uniqueDiffOn_Icc htr.pos u (Ico_subset_Icc_self hu))))).trans ?_
      rw [one_smul, hμ u (Ico_subset_Icc_self hu), (hparam u).1]
      erw [hdS]
      refine ((hread _ h4 h5).2 _).trans ?_
      rw [map_smul, hw.velocity _ h2 (h3 hu.2)]
      erw [h6]
  · rcases lt_or_ge u m with hum | hum
    · rw [(followedBy_eventuallyEq_left hwce hum).self_of_nhds,
        (followedBy_eventuallyEq_left (fun u hu => hxe u hu) hum).self_of_nhds,
        (hold u hu hum.le).mfderiv_eq]
      exact hframing u hu
    · have hu' := hl₀m.trans_le hum
      rw [(followedBy_eventuallyEq_right hu').self_of_nhds,
        (followedBy_eventuallyEq_right hu').self_of_nhds, hμ u (Ico_subset_Icc_self hu),
        (hparam u).1, (hparam u).2]
      exact hframe u ⟨hu'.le, hu.2⟩
  · have ht : Tendsto tc (𝓝 l) (𝓝 0) := by
      rw [← htl]
      exact (hasDerivAt_sideParam up l l).continuousAt.tendsto
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (hl₀m.trans hml)), mem_nhdsWithin_of_mem_nhds (ht.eventually hw.axis)]
      with u hu hu' ⟨he, hq⟩
    refine ⟨?_, ?_⟩
    · rw [(followedBy_eventuallyEq_right hu').self_of_nhds]
      show faceDiffeo c.2 (sideEquiv up (w (tc u))) = _
      rw [he]
      congr 1
      cases up <;> simp [sideEquiv, reflectEquiv_apply, tc, sideParam, outward]
    · rw [(followedBy_eventuallyEq_right hu').self_of_nhds]
      obtain ⟨q, hq⟩ := hq ((htc u ⟨le_of_lt hu', le_of_lt hu⟩).2.2 hu)
      refine ⟨outward up * q, congrArg (faceVector c.2) ?_⟩
      show sideEquiv up (x (tc u)) = _
      rw [hq]
      cases up <;> simp [sideEquiv, reflectEquiv_apply, outward]
  · rw [(followedBy_eventuallyEq_right (hl₀m.trans hml)).self_of_nhds]
    exact hwl

variable {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
  {κ : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ × ℝ × ℝ}
  {z n : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ}
  {v : Fin (orbifoldSystem t).card × Fin 4 → ℝ}
  {μ : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ}
  {P : W.carrier ≃ₜ W.carrier}
  {hP : P '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W.carrier}

/-- A homeomorphism of space that is the identity off a compact subset of the domain of an open
embedding acts through it. -/
theorem exists_homeomorph_through_chart (hn : G.nhd.Nonempty) {U : Set (ℝ × ℝ × ℝ)}
    (hUc : IsCompact U) (hUN : U ⊆ G.nhd) (e₀ : (ℝ × ℝ × ℝ) ≃ₜ ℝ × ℝ × ℝ)
    (he₀ : ∀ x ∉ U, e₀ x = x) :
    ∃ e : W.carrier ≃ₜ W.carrier, IsClosed (G.chart hn '' U) ∧
      (∀ x ∈ G.nhd, e (G.chart hn x) = G.chart hn (e₀ x) ∧ e₀ x ∈ G.nhd) ∧
      ∀ x ∉ G.chart hn '' U, e x = x := by
  have hN : ∀ x, x ∈ G.nhd ↔ e₀ x ∈ G.nhd := fun x => by
    by_cases hx : x ∈ U
    · refine iff_of_true (hUN hx) (hUN ?_)
      by_contra hne
      exact hne (by rwa [e₀.injective (he₀ _ hne)])
    · rw [he₀ x hx]
  have hΓ := fun p (hp : p ∈ G.nhd) =>
    isLocalDiffeomorphAt_chart G.isOpen_nhd (G.contMDiffOn_chart hn) (G.preservesAt_chart hn) hp
  have hj : Topology.IsOpenEmbedding fun x : G.nhd => G.chart hn x := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((G.contMDiffOn_chart hn).continuousOn.domRestrict)
      (fun x y e => Subtype.ext (G.injOn_chart hn x.2 y.2 e)) (IsOpenMap.of_nhds_le fun x => ?_)
    rw [show (fun x : G.nhd => G.chart hn x) = G.chart hn ∘ Subtype.val from rfl,
      ← Filter.map_map, map_nhds_subtype_coe_eq_nhds x.2 (G.isOpen_nhd.mem_nhds x.2)]
    exact le_of_eq (Manifold.map_nhds_eq_of_surjective_mfderiv (J := 𝓡∂ (2 + 1))
      (((G.contMDiffOn_chart hn).contMDiffAt (G.isOpen_nhd.mem_nhds x.2)).of_le (by simp))
      ((hΓ _ x.2).1.mfderivToContinuousLinearEquiv (by simp)).surjective
      BoundarylessManifold.isInteriorPoint).symm
  obtain ⟨e, he, hoff⟩ := Canon.exists_homeomorph_extend hj (e₀.subtype hN)
    (K := Subtype.val ⁻¹' U)
    (Topology.IsInducing.subtypeVal.isCompact_preimage' hUc (by rwa [Subtype.range_coe]))
    fun x hx => Subtype.ext (he₀ x hx)
  refine ⟨e, (hUc.image_of_continuousOn
      ((G.contMDiffOn_chart hn).continuousOn.mono hUN)).isClosed,
    fun x hx => ⟨he ⟨x, hx⟩, (hN x).1 hx⟩, fun x hx => hoff x ?_⟩
  rintro ⟨y, hy, rfl⟩
  exact hx (mem_image_of_mem _ hy)

/-- The ribbon of a common face read from either side. -/
theorem crossStrand_side (hG : IsDualShape t G ribbonAt couponAt)
    {a b : Fin (orbifoldSystem t).card × Fin 4} (hab : (orbifoldSystem t).mate a = some b)
    {va vb : ℝ} (hsum : va + vb = 1) (up : Bool) (u : ℝ) :
    G.diagram.strand (legRibbon G ribbonAt (sideFace a b up))
        (legParam G ribbonAt (sideFace a b up) u) =
      crossStrand G ribbonAt a va (sideParam up (if up then vb else va) u) ∧
    G.diagram.framing (legRibbon G ribbonAt (sideFace a b up))
        (legParam G ribbonAt (sideFace a b up) u) =
      crossFraming G ribbonAt a va (sideParam up (if up then vb else va) u) := by
  cases up
  · simp [crossStrand, crossFraming, sideParam, sideFace, outward]
  · have e := legParam_mate hG.hasDualLegs hab u
    simp [crossStrand, crossFraming, sideParam, sideFace, outward, e.1, e.2,
      show va + (vb - u) = 1 - u by linarith]

/-- Away from the crossing the ribbon keeps away from the crossing. -/
theorem exists_closedBall_avoiding (a : Fin (orbifoldSystem t).card × Fin 4) {va vb : ℝ}
    (ha : 0 < va) (hb : 0 < vb) (hsum : va + vb = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ s ∈ Icc (-va) vb, ε ≤ |s| →
      crossStrand G ribbonAt a va s ∉ closedBall (crossStrand G ribbonAt a va 0) η := by
  set S := crossStrand G ribbonAt a va
  have hSinj : ∀ s ∈ Icc (-va) vb, S s = S 0 → s = 0 := fun s hs e => by
    obtain ⟨-, he⟩ := G.diagram.strand_injective _ _ _ _
      (legParam_mem a (l := va + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (legParam_mem a (l := va + 0) ⟨by linarith, by linarith⟩) e
    rcases he with he | ⟨-, he⟩
    · simp only [legParam] at he
      generalize (G.diagram.graph.dir (legRibbon G ribbonAt a) == !(orbifoldSystem t).outgoing a)
        = o at he
      cases o <;> simp [outward] at he <;> linarith
    · exfalso
      simp only [legParam] at he
      generalize (G.diagram.graph.dir (legRibbon G ribbonAt a) == !(orbifoldSystem t).outgoing a)
        = o at he
      cases o <;> simp [outward] at he <;> rw [abs_eq (by norm_num)] at he <;>
        rcases he with he | he <;> linarith [hs.1, hs.2]
  have hO : (S '' (Icc (-va) vb ∩ {s | ε ≤ |s|}))ᶜ ∈ 𝓝 (S 0) := by
    refine ((isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)).image
      (contDiff_crossStrand a va).1.continuous).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨s, ⟨hs, hs'⟩, e⟩
    have hs'' : ε ≤ |s| := hs'
    rw [hSinj s hs e, abs_zero] at hs''
    linarith
  obtain ⟨η, hη, hηO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hO
  exact ⟨η, hη, fun s hs hs' hmem => hηO hmem (mem_image_of_mem _ ⟨hs, hs'⟩)⟩

/-- The sewing fills a neighbourhood of the crossing in the coordinates of the graph. -/
theorem image_invFunOn_mem_nhds {T : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)}
    {a b : Fin T.card × Fin 4} (hn : G.nhd.Nonempty) (hab : T.mate a = some b) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 12) (h0 : T.sew a b 0 ∈ G.chart hn '' G.nhd) :
    invFunOn (G.chart hn) G.nhd ∘ T.sew a b '' closedBall 0 ρ ∈
      𝓝 (invFunOn (G.chart hn) G.nhd (T.sew a b 0)) := by
  have hX := image_sew_mem_nhds hab hρ hρ'
  obtain ⟨p, hp, he⟩ := h0
  rw [← he] at hX ⊢
  rw [(G.injOn_chart hn).leftInvOn_invFunOn hp]
  refine mem_of_superset ((((G.contMDiffOn_chart hn).continuousOn.continuousAt
    (G.isOpen_nhd.mem_nhds hp)).eventually_mem hX).and (G.isOpen_nhd.mem_nhds hp))
    fun y ⟨⟨q, hq, hqe⟩, hyN⟩ => ⟨q, hq, ?_⟩
  rw [Function.comp_apply, hqe]
  exact (G.injOn_chart hn).leftInvOn_invFunOn hyN

/-- **A change at a common face.** -/
theorem exists_commonFace_change (hG : IsDualShape t G ribbonAt couponAt)
    (hC1 : ∀ a, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1
      (((orbifoldSystem t).map P hP).chart a) closedTetrahedron)
    (hbij : ∀ a, ∀ p ∈ closedTetrahedron, Bijective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      (((orbifoldSystem t).map P hP).chart a) closedTetrahedron p))
    (hT : IsTracedBy G ribbonAt couponAt ((orbifoldSystem t).map P hP).chart κ z n v μ)
    (hend : ∀ a, z a (v a) = faceDiffeo a.2 0) (hn : G.nhd.Nonempty)
    {a b : Fin (orbifoldSystem t).card × Fin 4} (hab : (orbifoldSystem t).mate a = some b)
    {r : ℝ} (hr : 0 < r) :
    ∃ (e : W.carrier ≃ₜ W.carrier)
      (z' n' : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ),
      (∀ x ∉ ((orbifoldSystem t).map P hP).sew a b '' closedBall 0 r, e x = x) ∧
      (∀ k, ∀ p ∈ openTetrahedron,
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 (e ∘ ((orbifoldSystem t).map P hP).chart k) p ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
          (e ∘ ((orbifoldSystem t).map P hP).chart k) p)) ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
        (e ∘ ((orbifoldSystem t).map P hP).sew a b) 0 ∧
      ∀ c, c = a ∨ c = b → IsEndTrace G ribbonAt hn c
        (e ∘ ((orbifoldSystem t).map P hP).chart c.1) (κ c.1 '' unitSquare) (v c) (μ c)
        (z' c) (n' c) := by
  set T := (orbifoldSystem t).map P hP with hTdef
  set Γ := G.chart hn with hΓdef
  set N := G.nhd
  have hab' : T.mate a = some b := hab
  have hba := (orbifoldSystem t).mate_symm a b hab
  have hne : a ≠ b := fun e => (orbifoldSystem t).mate_ne a (e ▸ hab)
  have hK : ∀ k, IsCompact (κ k '' unitSquare) := fun k =>
    (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).image_of_continuousOn
      (hT.contDiffOn k).continuousOn
  obtain ⟨Ra, hRa0, -, hnearA⟩ := exists_nearFace (hK a.1) (image_subset_iff.2 (hT.mem a.1))
  obtain ⟨Rb, hRb0, -, hnearB⟩ := exists_nearFace (hK b.1) (image_subset_iff.2 (hT.mem b.1))
  obtain ⟨R, a₀, hR, hRr, hR12, ha₀a, ha₀b, hmaps, h⟩ :=
    exists_framedCrossing hG hC1 hbij hT hend hn hab (lt_min hr (lt_min hRa0 hRb0))
  set σ := invFunOn Γ N ∘ T.sew a b with hσ
  set S := crossStrand G ribbonAt a (v a) with hS
  set Fr := crossFraming G ribbonAt a (v a) with hFr
  set zz := crossCoord a.2 b.2 (z a) (z b) (v a) (v b) with hzz
  have ha₀ := h.length_pos
  set c : Bool → Fin (orbifoldSystem t).card × Fin 4 := sideFace a b with hc
  have hnear : ∀ up, ∀ w ∈ ball (0 : ℝ × ℝ × ℝ) R, faceDiffeo (c up).2 w ∈ quarterRegion (c up).2 ∧
      ∀ p ∈ κ (c up).1 '' unitSquare, w.2.2 / 4 < (legCoord (c up).2 p).2.2 := by
    rintro (_ | _) w hw
    · exact hnearA _ w
        (ball_subset_ball (hRr.trans ((min_le_right _ _).trans (min_le_left _ _))) hw)
    · exact hnearB _ w
        (ball_subset_ball (hRr.trans ((min_le_right _ _).trans (min_le_right _ _))) hw)
  obtain ⟨hsum, hva1⟩ := (hT.crossing a).2 b hab
  have hvb1 : v b < 1 := ((hT.crossing b).2 a hba).2
  have hva0 := (hT.isLegTrace a).pos
  have hvb0 := (hT.isLegTrace b).pos
  have hv : ∀ up, v (c up) < 1 ∧ a₀ < v (c up) := fun up => by
    cases up <;> exact ⟨by assumption, by assumption⟩
  have hμ : ∀ up, ∀ l ∈ Icc 0 (v (c up)), μ (c up) l = l := by
    rintro (_ | _)
    exacts [hT.parameter_eq a b hab, hT.parameter_eq b a hba]
  have hΓ := fun p (hp : p ∈ N) =>
    isLocalDiffeomorphAt_chart G.isOpen_nhd (G.contMDiffOn_chart hn) (G.preservesAt_chart hn) hp
  have hΓ1 : ∀ p ∈ N, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 Γ p ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) Γ p) := fun p hp =>
    ⟨((G.contMDiffOn_chart hn).contMDiffAt (G.isOpen_nhd.mem_nhds hp)).of_le (by simp),
      ((hΓ p hp).1.mfderivToContinuousLinearEquiv (by simp)).bijective⟩
  have hσΓ : ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) R, σ x ∈ N ∧ Γ (σ x) = T.sew a b x := fun x hx =>
    ⟨invFunOn_mem (hmaps hx), invFunOn_eq (hmaps hx)⟩
  have hstrand : ∀ s ∈ Icc (-v a) (v b), S s ∈ N := fun s hs =>
    have h01 : v a + s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    G.support_subset_nhd ⟨Or.inl (mem_iUnion.2 ⟨_, mem_image_of_mem _ (legParam_mem a h01)⟩),
      strand_legParam_mem hG.hasDualLegs a h01 fun h => by simp [h] at hab⟩
  -- a small compact set around the crossing that the rest of the ribbon avoids
  set a₁ := a₀ / 2 with ha₁
  obtain ⟨η, hη, hηO⟩ := exists_closedBall_avoiding (G := G) (ribbonAt := ribbonAt) a hva0 hvb0
    hsum (show 0 < a₁ / 2 by linarith)
  have hR2 : closedBall (0 : ℝ × ℝ × ℝ) (R / 2) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  have hσc : ContinuousOn σ (ball 0 R) := fun x hx => by
    obtain ⟨p, hp, he⟩ := hmaps hx
    have h1 : ContinuousAt (invFunOn Γ N) (T.sew a b x) :=
      he ▸ (Canon.contMDiffAt_invFunOn_of_injOn G.isOpen_nhd (G.injOn_chart hn) hp
        (hΓ p hp).1).1.continuousAt
    exact h1.comp_continuousWithinAt
      ((T.continuousOn_sew hab').mono (ball_subset_ball hR12) x hx)
  set U := σ '' closedBall 0 (R / 2) ∩ closedBall (S 0) η with hU
  have hUc : IsCompact U :=
    ((isCompact_closedBall _ _).image_of_continuousOn (hσc.mono hR2)).inter_right
      isClosed_closedBall
  have hUN : U ⊆ N := by
    rintro _ ⟨⟨x, hx, rfl⟩, -⟩
    exact (hσΓ x (hR2 hx)).1
  have hσ0 : σ 0 = S 0 := by
    conv_lhs => rw [← h.coord_zero]
    exact h.coord_apply 0 ⟨by linarith, ha₀.le⟩
  have hU0 : U ∈ 𝓝 (σ 0) :=
    inter_mem (image_invFunOn_mem_nhds hn hab' (half_pos hR) (by linarith)
      (hmaps (mem_ball_self hR))) (hσ0 ▸ closedBall_mem_nhds _ hη)
  have hzU : ∀ s ∈ Icc (-v a) (v b), a₁ / 2 ≤ |s| → S s ∉ U := fun s hs hs' hSU =>
    hηO s hs hs' hSU.2
  have hI₀ : Icc (-a₀) a₀ ⊆ Icc (-v a) (v b) := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨e₀, w, x, he₀, hoff, hsmooth, hw, hwz⟩ :=
    exists_crossing_lift h hU0 fun s hs => hzU s (hI₀ hs)
  obtain ⟨e, hC, heΓ, heoff⟩ := exists_homeomorph_through_chart hn hUc hUN e₀ he₀
  set Φ := ⇑e₀ ∘ σ with hΦ
  have hmove : ∀ q, q ∈ Γ '' U → ∃ y ∈ closedBall (0 : ℝ × ℝ × ℝ) (R / 2), T.sew a b y = q := by
    rintro _ ⟨_, ⟨⟨y, hy, rfl⟩, -⟩, rfl⟩
    exact ⟨y, hy, (hσΓ y (hR2 hy)).2.symm⟩
  have hesew : ∀ y ∈ ball (0 : ℝ × ℝ × ℝ) R, e (T.sew a b y) = Γ (Φ y) ∧ Φ y ∈ N := fun y hy => by
    rw [← (hσΓ y hy).2]
    exact heΓ _ (hσΓ y hy).1
  have hside := fun up (y : ℝ × ℝ × ℝ) (hy : y ∈ ball (0 : ℝ × ℝ × ℝ) R)
      (hpos : 0 < (sideEquiv up y).2.2) =>
    have hy3 : y.2.2 ≠ 0 := fun e => by simp [sideEquiv_depth, e] at hpos
    changed_chart (T' := T) hab' hR12 (fun q hq => (hesew q hq).1) up hy hpos (hoff y hy hy3).1
      (hoff y hy hy3).2 (hΓ1 _ (hesew y hy).2).1 (hΓ1 _ (hesew y hy).2).2
  have hsame : ∀ k, ∀ p ∈ openTetrahedron, T.chart k p ∉ Γ '' U →
      (e ∘ T.chart k) =ᶠ[𝓝 p] T.chart k ∧ closedTetrahedron ∈ 𝓝 p := fun k p hp hout => by
    have hnh : closedTetrahedron ∈ 𝓝 p := mem_of_superset (isOpen_openTetrahedron.mem_nhds hp)
      fun q hq => ⟨fun i => (hq i).le, sum_bary q⟩
    exact ⟨(((hC1 k).continuousOn.continuousAt hnh).eventually_mem
      (hC.isOpen_compl.mem_nhds hout)).mono fun y hy => heoff _ hy, hnh⟩
  let tc : Bool → ℝ → ℝ := fun up u => sideParam up (v (c up)) u
  let wc : Bool → ℝ → ℝ × ℝ × ℝ := fun up u => sideEquiv up (w (tc up u))
  let xc : Bool → ℝ → ℝ × ℝ × ℝ := fun up u => sideEquiv up (x (tc up u))
  have htc : ∀ up u, u ∈ Icc (v (c up) - a₁) (v (c up)) → tc up u ∈ sideInterval up a₀ ∧
      tc up u ∈ Ioo (-a₀) a₀ ∧ (u < v (c up) → tc up u ≠ 0) := fun up u hu =>
    sideParam_mem up ha₀ hu
  have hparam : ∀ up u,
      G.diagram.strand (legRibbon G ribbonAt (c up)) (legParam G ribbonAt (c up) u) =
        S (tc up u) ∧
      G.diagram.framing (legRibbon G ribbonAt (c up)) (legParam G ribbonAt (c up) u) =
        Fr (tc up u) := by
    rintro (_ | _) u
    exacts [crossStrand_side hG hab hsum false u, crossStrand_side hG hab hsum true u]
  let z' : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ := fun q =>
    followedBy (v q - a₁) (z q) fun u => faceDiffeo q.2 (wc (decide (q = b)) u)
  let n' : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ := fun q =>
    followedBy (v q - a₁) (n q) fun u => faceVector q.2 (xc (decide (q = b)) u)
  refine ⟨e, z', n', fun q hq => heoff q fun h' => ?_, fun k p hp => ?_, ?_, fun q hq => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hmove q h'
    exact hq (mem_image_of_mem _ (closedBall_subset_closedBall
      ((half_le_self hR.le).trans (hRr.trans (min_le_left _ _))) hy))
  · by_cases hout : T.chart k p ∈ Γ '' U
    · obtain ⟨y, hy, hye⟩ := hmove _ hout
      obtain ⟨up, hpos, rfl, rfl⟩ :=
        exists_side_of_chart_eq_sew hab' (ball_subset_ball hR12 (hR2 hy)) hp hye.symm
      exact ⟨(hside up y (hR2 hy) hpos).2.1, (hside up y (hR2 hy) hpos).2.2.1⟩
    · obtain ⟨hev, hnh⟩ := hsame k p hp hout
      refine ⟨((hC1 k).contMDiffAt hnh).congr_of_eventuallyEq hev, ?_⟩
      have hb := hbij k p ⟨fun i => (hp i).le, sum_bary p⟩
      rw [mfderivWithin_of_mem_nhds hnh] at hb
      rw [hev.mfderiv_eq]
      exact hb
  · have hev : (fun y => Γ (Φ y)) =ᶠ[𝓝 0] e ∘ T.sew a b :=
      eventually_of_mem (ball_mem_nhds 0 hR) fun y hy => ((hesew y hy).1).symm
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [hsmooth, ball_mem_nhds (0 : ℝ × ℝ × ℝ) hR, hev.eventuallyEq_nhds]
        with y hy hyR hye
      exact (((G.contMDiffOn_chart hn).contMDiffAt
        (G.isOpen_nhd.mem_nhds (hesew y hyR).2)).comp y hy.1.contMDiffAt).congr_of_eventuallyEq
          hye.symm
    · obtain ⟨hd, hb⟩ := hsmooth.self_of_nhds
      have hN := (hesew 0 (mem_ball_self hR)).2
      have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (e ∘ T.sew a b) 0 =
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) Γ (Φ 0)).comp (fderiv ℝ Φ 0) :=
        ((((hΓ1 _ hN).1.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp 0
          (hd.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq
            hev.symm).mfderiv
      rw [hcomp]
      exact (hΓ1 _ hN).2.comp hb
  obtain ⟨up, rfl⟩ : ∃ up, c up = q := by
    rcases hq with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  have hdec : decide (c up = b) = up := by cases up <;> simp [hc, sideFace, hne]
  have hI : ∀ u ∈ Icc 0 (v (c up)), tc up u ∈ Icc (-v a) (v b) ∧ |tc up u| = v (c up) - u :=
    fun u hu => by
      refine ⟨?_, abs_sideParam up hu.2⟩
      cases up
      exacts [sideParam_mem_Icc false hva0.le hvb0.le hu, sideParam_mem_Icc true hva0.le hvb0.le hu]
  have hlt : a₁ < v (c up) := by linarith [(hv up).2, ha₁]
  rw [show z' (c up) = followedBy (v (c up) - a₁) (z (c up))
      (fun u => faceDiffeo (c up).2 (wc up u)) by simp only [z', hdec],
    show n' (c up) = followedBy (v (c up) - a₁) (n (c up))
      (fun u => faceVector (c up).2 (xc up u)) by simp only [n', hdec]]
  refine isEndTrace_of_lift (T := T.chart (c up).1) (hT.isLegTrace (c up)) (hμ up) (hv up).1 hR12
    (hnear up) hw ha₀ ha₁ hlt (fun u hu => hT.point hn (c up) u hu)
    (fun u hu => hT.velocity hn (c up) u hu) (fun u hu => hT.framing hn (c up) u hu)
    (hparam up) h.contDiff_curve (fun u hu => ?_) (fun u hu hum => ?_) (fun u hu => ?_)
    (fun y hy hpos => ?_) ?_
  · obtain ⟨-, h2, -⟩ := htc up u ⟨hu.1, by linarith [hu.2]⟩
    obtain ⟨-, h3⟩ := hI u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    show faceDiffeo _ (sideEquiv up (w (tc up u))) = _
    rw [hwz _ (Ioo_subset_Icc_self h2) (h3 ▸ by linarith [hu.2])]
    have hu2 : u < v (c up) := by linarith [hu.2]
    refine (congrArg _ ?_).trans (Diffeomorph.apply_symm_apply _ _)
    cases up
    exacts [(sideEquiv_crossCoord a.2 b.2 (z a) (z b) (v a) (v b)).1 hu2.le,
      (sideEquiv_crossCoord a.2 b.2 (z a) (z b) (v a) (v b)).2 hu2]
  · refine (hsame _ _ ((hT.isLegTrace (c up)).mem u hu) ?_).1
    rintro ⟨q, hqU, hqe⟩
    have hμu := hμ up u (Ico_subset_Icc_self hu)
    have hs0 := hT.point hn (c up) u (Ico_subset_Icc_self hu)
      (by rw [hμu]; linarith [hu.2, (hv up).1])
    rw [hμu, (hparam up u).1] at hs0
    obtain ⟨h1, h2⟩ := hI u (Ico_subset_Icc_self hu)
    exact hzU _ h1 (by rw [h2]; linarith)
      (G.injOn_chart hn (hUN hqU) (hstrand _ h1) (hqe.trans hs0) ▸ hqU)
  · have hpo := (hT.isLegTrace (c up)).mem u hu
    have hnh : closedTetrahedron ∈ 𝓝 (z (c up) u) := mem_of_superset
      (isOpen_openTetrahedron.mem_nhds hpo) fun q hq => ⟨fun i => (hq i).le, sum_bary q⟩
    have hb := (hbij (c up).1 _ ⟨fun i => (hpo i).le, sum_bary _⟩).1
    rwa [mfderivWithin_of_mem_nhds hnh] at hb
  · obtain ⟨h1, -, -, h4⟩ := hside up y hy hpos
    exact ⟨h1, h4⟩
  · have h0 : (0 : ℝ × ℝ × ℝ) ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12) := mem_ball_self (by norm_num)
    have hs := sew_side hab' up h0 (by simp)
    rw [map_zero] at hs
    refine (congrArg e hs.symm).trans ((hesew 0 (mem_ball_self hR)).1.trans (congrArg Γ ?_))
    have := hw.apply_eq 0 ⟨by linarith, ha₀⟩
    rwa [hw.axis.self_of_nhds.1] at this

end FieldTheoryResults.Orbifold.Rigidity

end
