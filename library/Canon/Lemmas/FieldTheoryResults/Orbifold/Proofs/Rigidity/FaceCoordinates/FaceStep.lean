/-
The coordinates changed at all faces at once.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FaceSupports

/-!
# All faces at once

Once the crossings are at the barycentres, small changes at the common faces and given small
changes at the free faces combine into one.  It makes the sewn tetrahedra smooth at the common
faces and keeps the tetrahedra once differentiable with their signs inside, where all traces end
on the axes of their faces, at a common face with the distance to the crossing as depth.

Route: the supports are half balls at the faces that meet nothing else.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.IsAxisTrace`: a trace ending on the axis, at any speed.
* `FieldTheoryResults.Orbifold.Rigidity.IsFreeFaceChange`: a change at a free face.
* `FieldTheoryResults.Orbifold.Rigidity.IsFaceChange`: a change at any face.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_faceStep`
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

/-- The curve `z` with framing `n` is in the chart `T` the ribbon to the face `c` at the
parameters `μ` and at last runs on the axis of the face to the barycentre, at any speed. -/
structure IsAxisTrace
    (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W)
    (ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2) (hn : G.nhd.Nonempty)
    (c : Fin (orbifoldSystem t).card × Fin 4) (T : ℝ × ℝ × ℝ → W.carrier) (K : Set (ℝ × ℝ × ℝ))
    (l : ℝ) (μ : ℝ → ℝ) (z n : ℝ → ℝ × ℝ × ℝ) : Prop where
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
  /-- Near the face the curve is on the axis. -/
  axis : ∀ᶠ u in 𝓝[<] l, (∃ d : ℝ, z u = faceDiffeo c.2 (0, 0, d)) ∧
    ∃ q : ℝ, n u = faceVector c.2 (1, 0, q)
  /-- The curve reaches the barycentre. -/
  finish_eq : z l = faceDiffeo c.2 0

/-- The homeomorphism `e` changes the charts of `T` only in the half ball of radius `r` at the
face `a`, keeps the boundary and makes the tetrahedra once differentiable inside, where the trace
of the face is `z`, `n` at the parameters `μ`, ending on the axis. -/
structure IsFreeFaceChange
    (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W)
    (ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2) (hn : G.nhd.Nonempty)
    (T : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier))
    (c : Fin T.card × Fin 4) (a : Fin (orbifoldSystem t).card × Fin 4) (r : ℝ)
    (K : Set (ℝ × ℝ × ℝ)) (e : W.carrier ≃ₜ W.carrier) (z n : ℝ → ℝ × ℝ × ℝ) (μ : ℝ → ℝ) :
    Prop where
  /-- The change is supported at the face. -/
  off : ∀ x ∉ groupSupport T r c, e x = x
  /-- The change keeps the boundary. -/
  boundary : e '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W.carrier
  /-- The charts stay once differentiable inside. -/
  chart : ∀ k, ∀ p ∈ openTetrahedron,
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 (e ∘ T.chart k) p ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (e ∘ T.chart k) p)
  /-- The parameters run forwards to the end. -/
  parameter : ContinuousOn μ (Icc 0 1) ∧ StrictMonoOn μ (Icc 0 1) ∧ μ 0 = 0 ∧ μ 1 = 1
  /-- The trace ends on the axis. -/
  isAxisTrace : IsAxisTrace G ribbonAt hn a (e ∘ T.chart c.1) K 1 μ z n

variable {G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
  {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}

/-- An axis trace in a chart that agrees near it with the given one. -/
theorem IsAxisTrace.congr {hn : G.nhd.Nonempty} {c : Fin (orbifoldSystem t).card × Fin 4}
    {T T' : ℝ × ℝ × ℝ → W.carrier} {K : Set (ℝ × ℝ × ℝ)} {l : ℝ} {μ : ℝ → ℝ}
    {z n : ℝ → ℝ × ℝ × ℝ} (h : IsAxisTrace G ribbonAt hn c T K l μ z n)
    (h' : ∀ u ∈ Ico 0 l, T' =ᶠ[𝓝 (z u)] T) (hl : T' (z l) = T (z l)) :
    IsAxisTrace G ribbonAt hn c T' K l μ z n where
  isLegTrace := h.isLegTrace
  point u hu hμ := by
    rcases hu.2.lt_or_eq with hlt | rfl
    · rw [(h' u ⟨hu.1, hlt⟩).self_of_nhds]
      exact h.point u hu hμ
    · rw [hl]
      exact h.point u hu hμ
  velocity u hu := by
    obtain ⟨r, hr, e⟩ := h.velocity u hu
    exact ⟨r, hr, by rw [(h' u hu).mfderiv_eq]; exact e⟩
  framing u hu := by
    rw [(h' u hu).mfderiv_eq]
    exact h.framing u hu
  axis := h.axis
  finish_eq := h.finish_eq

/-- An end trace runs on the axis. -/
theorem IsEndTrace.isAxisTrace {hn : G.nhd.Nonempty} {c : Fin (orbifoldSystem t).card × Fin 4}
    {T : ℝ × ℝ × ℝ → W.carrier} {K : Set (ℝ × ℝ × ℝ)} {l : ℝ} {μ : ℝ → ℝ}
    {z n : ℝ → ℝ × ℝ × ℝ} (h : IsEndTrace G ribbonAt hn c T K l μ z n) :
    IsAxisTrace G ribbonAt hn c T K l μ z n :=
  ⟨h.isLegTrace, h.point, h.velocity, h.framing, h.finish.mono fun _ hu => ⟨⟨_, hu.1⟩, hu.2⟩,
    h.finish_eq⟩

variable {κ : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ × ℝ × ℝ}
  {z n : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ}
  {v : Fin (orbifoldSystem t).card × Fin 4 → ℝ}
  {μ : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ}
  {P : W.carrier ≃ₜ W.carrier}
  {hP : P '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W.carrier}

/-- The open tetrahedron is convex. -/
theorem convex_openTetrahedron : Convex ℝ openTetrahedron := by
  intro p hp q hq a b ha hb hab i
  have h : bary (a • p + b • q) i = a * bary p i + b * bary q i := by
    fin_cases i <;> simp [bary] <;> linear_combination (-1 / 4 : ℝ) * hab
  rw [h]
  rcases ha.eq_or_lt with rfl | ha'
  · simp [show b = 1 by linarith, hq i]
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hp i)) (mul_nonneg hb (hq i).le)

/-- The homeomorphism `e` is supported in the half balls at the face `a` and its mate, keeps the
boundary, makes the tetrahedra once differentiable inside and the sewing at the face smooth, and
the trace of the face is `z`, `n` in the changed chart, ending on the axis. -/
structure IsFaceChange
    (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W)
    (ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2) (hn : G.nhd.Nonempty)
    (P : W.carrier ≃ₜ W.carrier)
    (hP : P '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W.carrier)
    (r : ℝ) (K : Set (ℝ × ℝ × ℝ)) (a : Fin (orbifoldSystem t).card × Fin 4)
    (e : W.carrier ≃ₜ W.carrier) (l : ℝ) (μ : ℝ → ℝ) (z n : ℝ → ℝ × ℝ × ℝ) : Prop where
  /-- The change is supported at the face. -/
  off : ∀ x ∉ groupSupport ((orbifoldSystem t).map P hP) r a, e x = x
  /-- The change keeps the boundary. -/
  boundary : ∀ x, x ∈ (𝓡∂ (2 + 1)).boundary W.carrier ↔
    e x ∈ (𝓡∂ (2 + 1)).boundary W.carrier
  /-- At a common face the boundary is fixed. -/
  fixes : ∀ b, (orbifoldSystem t).mate a = some b →
    ∀ x ∈ (𝓡∂ (2 + 1)).boundary W.carrier, e x = x
  /-- The charts stay once differentiable inside. -/
  chart : ∀ k, ∀ p ∈ openTetrahedron,
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1
        (e ∘ ((orbifoldSystem t).map P hP).chart k) p ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
        (e ∘ ((orbifoldSystem t).map P hP).chart k) p)
  /-- A common face is smooth. -/
  sew : ∀ b, (orbifoldSystem t).mate a = some b →
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (e ∘ ((orbifoldSystem t).map P hP).sew a b) 0
  /-- The trace ends on the axis. -/
  isAxisTrace : IsAxisTrace G ribbonAt hn a (e ∘ ((orbifoldSystem t).map P hP).chart a.1) K l μ z n
  /-- At a common face the depth is the distance to the crossing. -/
  linear : ∀ b, (orbifoldSystem t).mate a = some b →
    ∀ᶠ u in 𝓝[<] l, z u = faceDiffeo a.2 (0, 0, l - u)

/-- Choices at the faces that agree on glued faces. -/
theorem exists_mate_family {α : Type*} [Nonempty α]
    (p : Fin (orbifoldSystem t).card × Fin 4 → α → Prop)
    (hcom : ∀ a b, (orbifoldSystem t).mate a = some b → ∃ x, p a x ∧ p b x)
    (hfree : ∀ a, (orbifoldSystem t).mate a = none → ∃ x, p a x) :
    ∃ f : Fin (orbifoldSystem t).card × Fin 4 → α,
      ∀ a, p a (f a) ∧ ∀ b, (orbifoldSystem t).mate a = some b → f a = f b := by
  classical
  let q : Option (Fin (orbifoldSystem t).card × Fin 4) →
      Fin (orbifoldSystem t).card × Fin 4 → α → Prop := fun o a x => p a x ∧ ∀ b ∈ o, p b x
  let g : Fin (orbifoldSystem t).card × Fin 4 → α := fun a =>
    Classical.epsilon (q ((orbifoldSystem t).mate a) a)
  let first : Fin (orbifoldSystem t).card × Fin 4 → Fin (orbifoldSystem t).card × Fin 4 :=
    fun a => ((orbifoldSystem t).mate a).elim a fun b => if toLex a < toLex b then a else b
  have hg : ∀ a, q ((orbifoldSystem t).mate a) a (g a) := fun a => by
    refine Classical.epsilon_spec (p := q ((orbifoldSystem t).mate a) a) ?_
    rcases Option.eq_none_or_eq_some ((orbifoldSystem t).mate a) with h | ⟨b, h⟩
    · obtain ⟨x, hx⟩ := hfree a h
      exact ⟨x, hx, by simp [h]⟩
    · obtain ⟨x, hx, hx'⟩ := hcom a b h
      exact ⟨x, hx, by simpa [h] using hx'⟩
  refine ⟨fun a => g (first a), fun a => ⟨?_, fun b hab => ?_⟩⟩
  · rcases Option.eq_none_or_eq_some ((orbifoldSystem t).mate a) with h | ⟨b, h⟩
    · simpa [first, h] using (hg a).1
    · by_cases hlt : toLex a < toLex b
      · simpa [first, h, hlt] using (hg a).1
      · simpa [first, h, hlt] using
          (hg b).2 a (show a ∈ (orbifoldSystem t).mate b from (orbifoldSystem t).mate_symm a b h)
  · have hba := (orbifoldSystem t).mate_symm a b hab
    have hne : toLex a ≠ toLex b := fun e =>
      (orbifoldSystem t).mate_ne a (hab.trans (congrArg some (toLex.injective e).symm))
    rcases lt_or_gt_of_ne hne with h | h
    · simp [first, hab, hba, h, lt_asymm h]
    · simp [first, hab, hba, h, lt_asymm h]

/-- **A common face changed**, read from both sides. -/
theorem exists_pairChange (hG : IsDualShape t G ribbonAt couponAt)
    (hC1 : ∀ a, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1
      (((orbifoldSystem t).map P hP).chart a) closedTetrahedron)
    (hbij : ∀ a, ∀ p ∈ closedTetrahedron, Bijective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      (((orbifoldSystem t).map P hP).chart a) closedTetrahedron p))
    (hT : IsTracedBy G ribbonAt couponAt ((orbifoldSystem t).map P hP).chart κ z n v μ)
    (hend : ∀ a, z a (v a) = faceDiffeo a.2 0) (hn : G.nhd.Nonempty)
    {a b : Fin (orbifoldSystem t).card × Fin 4} (hab : (orbifoldSystem t).mate a = some b)
    {r : ℝ} (hr : 0 < r) (hr12 : r < 1 / 12) :
    ∃ (e : W.carrier ≃ₜ W.carrier)
      (z' n' : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ),
      IsFaceChange G ribbonAt hn P hP r (κ a.1 '' unitSquare) a e (v a) (μ a) (z' a) (n' a) ∧
      IsFaceChange G ribbonAt hn P hP r (κ b.1 '' unitSquare) b e (v b) (μ b) (z' b) (n' b) := by
  set T := (orbifoldSystem t).map P hP with hTdef
  have hab' : T.mate a = some b := hab
  obtain ⟨e, z', n', hoff, hchart, hsew, htr⟩ :=
    exists_commonFace_change hG hC1 hbij hT hend hn hab hr
  have hsub : T.sew a b '' closedBall 0 r ⊆ groupSupport T r a := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨up, h0⟩ := exists_side y
    have hy' : sideEquiv up y ∈ closedBall (0 : ℝ × ℝ × ℝ) r := by
      rw [mem_closedBall_zero_iff, norm_sideEquiv, ← mem_closedBall_zero_iff]
      exact hy
    rw [sew_side hab' up (closedBall_subset_ball hr12 hy) h0]
    cases up
    · exact Or.inl ⟨_, ⟨hy', h0⟩, rfl⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨b, hab', _, ⟨hy', h0⟩, rfl⟩)
  have hoff' : ∀ x ∉ groupSupport T r a, e x = x := fun x hx => hoff x fun h => hx (hsub h)
  have hbd : ∀ x ∈ (𝓡∂ (2 + 1)).boundary W.carrier, e x = x := fun x hx =>
    hoff x fun ⟨y, hy, hyx⟩ => T.sew_notMem hab' (closedBall_subset_ball hr12 hy) (hyx ▸ hx)
  have hiff : ∀ x, x ∈ (𝓡∂ (2 + 1)).boundary W.carrier ↔
      e x ∈ (𝓡∂ (2 + 1)).boundary W.carrier := fun x => by
    refine ⟨fun h => by rwa [hbd x h], fun h => ?_⟩
    rwa [← e.injective (hbd _ h)]
  have h12 : (0 : ℝ × ℝ × ℝ) ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12) := mem_ball_self (by norm_num)
  have hsew' : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (e ∘ T.sew b a) 0 := by
    have hR : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ reflectEquiv 0 :=
      reflectEquiv.toDiffeomorph.isLocalDiffeomorph 0
    have hsew₀ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (e ∘ T.sew a b)
        (reflectEquiv 0) := by
      rw [map_zero]
      exact hsew
    have hev : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ × ℝ),
        (e ∘ T.sew b a) y = ((e ∘ T.sew a b) ∘ reflectEquiv) y :=
      eventually_of_mem (isOpen_ball.mem_nhds h12) fun y hy => congrArg e
        ((T.sew_symm (T.mate_symm a b hab') hy).symm.trans
          (congrArg (T.sew a b) (reflectEquiv_apply y).symm))
    exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (hR.comp (K := 𝓡∂ (2 + 1)) (P := W.carrier) hsew₀) (EventuallyEq.symm hev)
  refine ⟨e, z', n', ⟨hoff', hiff, fun _ _ => hbd, hchart, fun c hc => ?_,
      (htr a (Or.inl rfl)).isAxisTrace,
      fun _ _ => (htr a (Or.inl rfl)).finish.mono fun _ hu => hu.1⟩,
    ⟨?_, hiff, fun _ _ => hbd, hchart, fun c hc => ?_, (htr b (Or.inr rfl)).isAxisTrace,
      fun _ _ => (htr b (Or.inr rfl)).finish.mono fun _ hu => hu.1⟩⟩
  · obtain rfl : b = c := Option.some_injective _ (hab.symm.trans hc)
    exact hsew
  · rw [← mem_groupSupport_of_mate T hab']
    exact hoff'
  · obtain rfl : a = c :=
      Option.some_injective _ (((orbifoldSystem t).mate_symm a b hab).symm.trans hc)
    exact hsew'

/-- **All faces at once.**  For changes at the free faces in small half balls there is one change
of all charts that is each of them there, makes common faces smooth and keeps the signs, in
whose charts the graph is traced with all traces ending on the axes. -/
theorem exists_faceStep (hG : IsDualShape t G ribbonAt couponAt)
    (hC1 : ∀ a, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1
      (((orbifoldSystem t).map P hP).chart a) closedTetrahedron)
    (hbij : ∀ a, ∀ p ∈ closedTetrahedron, Bijective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      (((orbifoldSystem t).map P hP).chart a) closedTetrahedron p))
    (hsign : ∀ a, ∀ y ∈ openTetrahedron,
      (if (orbifoldSystem t).positive a then
          Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
        else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          W.orientation (((orbifoldSystem t).map P hP).chart a) y)
    (hT : IsTracedBy G ribbonAt couponAt ((orbifoldSystem t).map P hP).chart κ z n v μ)
    (hend : ∀ a, z a (v a) = faceDiffeo a.2 0) (hn : G.nhd.Nonempty) :
    ∃ r₀ > (0 : ℝ), r₀ < 1 / 12 ∧
      ∀ (e : Fin (orbifoldSystem t).card × Fin 4 → W.carrier ≃ₜ W.carrier)
        (z₀ n₀ : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ)
        (μ₀ : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ),
        (∀ a, (orbifoldSystem t).mate a = none →
          IsFreeFaceChange G ribbonAt hn ((orbifoldSystem t).map P hP) a a r₀
            (κ a.1 '' unitSquare) (e a) (z₀ a) (n₀ a) (μ₀ a)) →
        ∃ (E : W.carrier ≃ₜ W.carrier)
          (hE : E '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W.carrier)
          (z' n' : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ)
          (μ' : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ),
          (∀ a, (orbifoldSystem t).mate a = none →
            EqOn E (e a) (groupSupport ((orbifoldSystem t).map P hP) r₀ a)) ∧
          (∀ x ∈ (𝓡∂ (2 + 1)).boundary W.carrier,
            (∀ a, (orbifoldSystem t).mate a = none →
              x ∉ groupSupport ((orbifoldSystem t).map P hP) r₀ a) → E x = x) ∧
          (∀ a, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1
            ((((orbifoldSystem t).map P hP).map E hE).chart a) openTetrahedron) ∧
          (∀ a, ∀ y ∈ openTetrahedron, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
            ((((orbifoldSystem t).map P hP).map E hE).chart a) y) ∧
            (if (orbifoldSystem t).positive a then
                Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
              else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
                W.orientation ((((orbifoldSystem t).map P hP).map E hE).chart a) y) ∧
          (∀ a b, (orbifoldSystem t).mate a = some b →
            IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
              ((((orbifoldSystem t).map P hP).map E hE).sew a b) 0) ∧
          IsTracedBy G ribbonAt couponAt (((orbifoldSystem t).map P hP).map E hE).chart
            κ z' n' v μ' ∧
          ∀ a, IsAxisTrace G ribbonAt hn a ((((orbifoldSystem t).map P hP).map E hE).chart a.1)
            (κ a.1 '' unitSquare) (v a) (μ' a) (z' a) (n' a) ∧
            ∀ b, (orbifoldSystem t).mate a = some b →
              ∀ᶠ u in 𝓝[<] (v a), z' a u = faceDiffeo a.2 (0, 0, v a - u) := by
  classical
  set T := (orbifoldSystem t).map P hP with hTdef
  have hK : ∀ j, IsCompact (κ j '' unitSquare) := fun j =>
    (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).image_of_continuousOn
      (hT.contDiffOn j).continuousOn
  obtain ⟨r₀, hr₀, hr12, hq, hKout⟩ :=
    exists_supportRadius T hK fun j => image_subset_iff.2 (hT.mem j)
  refine ⟨r₀, hr₀, hr12, fun e z₀ n₀ μ₀ hfree => ?_⟩
  let μa : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ := fun a =>
    if (orbifoldSystem t).mate a = none then μ₀ a else μ a
  have : Nonempty ((W.carrier ≃ₜ W.carrier) × (Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ)
      × (Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ)) :=
    ⟨(.refl _, z, n)⟩
  obtain ⟨f, hf⟩ := exists_mate_family (t := t)
    (fun a (x : (W.carrier ≃ₜ W.carrier) × (Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ)
        × (Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ)) =>
      IsFaceChange G ribbonAt hn P hP r₀ (κ a.1 '' unitSquare) a x.1 (v a) (μa a) (x.2.1 a)
        (x.2.2 a) ∧ ((orbifoldSystem t).mate a = none → x.1 = e a))
    (fun a b hab => by
      obtain ⟨ec, zc, nc, hca, hcb⟩ := exists_pairChange hG hC1 hbij hT hend hn hab hr₀ hr12
      have hba := (orbifoldSystem t).mate_symm a b hab
      have h1 : μa a = μ a := if_neg (by simp [hab])
      have h2 : μa b = μ b := if_neg (by simp [hba])
      refine ⟨(ec, zc, nc), ⟨h1.symm ▸ hca, fun h => ?_⟩, h2.symm ▸ hcb, fun h => ?_⟩
      · simp [hab] at h
      · simp [hba] at h)
    (fun a ha => by
      have hf := hfree a ha
      have hμa : μa a = μ₀ a := if_pos ha
      refine ⟨(e a, z₀, n₀), ⟨hf.off, fun x => ?_, fun b hb => by simp [ha] at hb, hf.chart,
        fun b hb => by simp [ha] at hb, ?_, fun b hb => by simp [ha] at hb⟩, fun _ => rfl⟩
      · exact (e a).injective.mem_set_image.symm.trans (iff_of_eq (congrArg (_ ∈ ·) hf.boundary))
      · show IsAxisTrace G ribbonAt hn a _ _ (v a) (μa a) _ _
        rw [hμa, hT.free a ha]
        exact hf.isAxisTrace)
  set ea := fun a => (f a).1 with hea
  set za := fun a => (f a).2.1 a
  set na := fun a => (f a).2.2 a
  have hchg : ∀ a, IsFaceChange G ribbonAt hn P hP r₀ (κ a.1 '' unitSquare) a (ea a) (v a) (μa a)
      (za a) (na a) := fun a => (hf a).1.1
  have hmate : ∀ a b, T.mate a = some b → ea a = ea b := fun a b hab =>
    congrArg Prod.fst ((hf a).2 b hab)
  obtain ⟨E, hEeq, hEnear, hEout⟩ :=
    exists_combined_change T hr12 hq ea (fun a => (hchg a).off) hmate
  have hEB : ∀ x, x ∈ (𝓡∂ (2 + 1)).boundary W.carrier ↔ E x ∈ (𝓡∂ (2 + 1)).boundary W.carrier :=
    fun x => by
      by_cases h : ∃ a, x ∈ groupSupport T r₀ a
      · obtain ⟨a, ha⟩ := h
        rw [hEeq a ha]
        exact (hchg a).boundary x
      · rw [(hEout x (not_exists.1 h)).2]
  have hE : E '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W.carrier := by
    refine Set.ext fun x => ⟨?_, fun hx => ⟨E.symm x, (hEB _).2 (by rwa [E.apply_symm_apply]),
      E.apply_symm_apply x⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact (hEB y).1 hy
  have hchartE : ∀ a, (T.map E hE).chart a = E ∘ T.chart a := fun a => funext (T.chart_map E hE a)
  -- the charts inside
  have hreg : ∀ a, ∀ p ∈ openTetrahedron,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 (E ∘ T.chart a) p ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (E ∘ T.chart a) p) := fun a p hp => by
    have hnh : closedTetrahedron ∈ 𝓝 p := mem_of_superset (isOpen_openTetrahedron.mem_nhds hp)
      fun q hq => ⟨fun i => (hq i).le, sum_bary q⟩
    have hct := (hC1 a).continuousOn.continuousAt hnh
    by_cases hin : ∃ b, T.chart a p ∈ groupSupport T r₀ b
    · obtain ⟨b, hb⟩ := hin
      have hev : (E ∘ T.chart a) =ᶠ[𝓝 p] (ea b ∘ T.chart a) :=
        (hEnear b _ fun b' h1 h2 hb' =>
          (disjoint_groupSupport T hr12 hq ⟨_, hb, hb'⟩).elim h1 h2).comp_tendsto hct
      suffices h : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 (ea b ∘ T.chart a) p ∧
          Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ea b ∘ T.chart a) p) from
        ⟨h.1.congr_of_eventuallyEq hev, by rw [hev.mfderiv_eq]; exact h.2⟩
      exact (hchg b).chart a p hp
    · have hev : (E ∘ T.chart a) =ᶠ[𝓝 p] T.chart a :=
        (hEout _ (not_exists.1 hin)).1.comp_tendsto hct
      refine ⟨((hC1 a).contMDiffAt hnh).congr_of_eventuallyEq hev, ?_⟩
      have hb := hbij a p ⟨fun i => (hp i).le, sum_bary p⟩
      rw [mfderivWithin_of_mem_nhds hnh] at hb
      rw [hev.mfderiv_eq]
      exact hb
  -- the end traces
  have htr : ∀ a, IsAxisTrace G ribbonAt hn a (E ∘ T.chart a.1) (κ a.1 '' unitSquare) (v a)
      (μa a) (za a) (na a) := fun a => by
    have h := (hchg a).isAxisTrace
    have hfar : ∀ u ∈ Icc 0 (v a), za a u ∈ closedTetrahedron ∧
        E =ᶠ[𝓝 (T.chart a.1 (za a u))] ea a := fun u hu => by
      obtain ⟨hqu, hcl⟩ := h.isLegTrace.mem_quarterRegion (fun m => by
        rw [h.finish_eq]
        exact bary_faceDiffeo_succAbove_pos _ (mem_ball_self (by norm_num)) m) hu
      refine ⟨hcl, hEnear a _ fun b h1 h2 hb => ?_⟩
      have hp' : za a u ∈ openTetrahedron ∨ za a u = faceDiffeo a.2 0 := by
        rcases hu.2.lt_or_eq with h' | rfl
        exacts [Or.inl (h.isLegTrace.mem u ⟨hu.1, h'⟩), Or.inr h.finish_eq]
      rcases hb with hb | hb
      · exact (eq_or_mate_of_mem_faceSupport T hr12 hq hqu hp' hb).elim h1 h2
      · obtain ⟨d, hd, hbd⟩ := mem_iUnion₂.1 hb
        rcases eq_or_mate_of_mem_faceSupport T hr12 hq hqu hp' hbd with rfl | had
        · exact h2 (T.mate_symm _ _ hd)
        · exact h1 (Option.some_injective _
            ((T.mate_symm _ _ hd).symm.trans (T.mate_symm _ _ had)))
    refine h.congr (fun u hu => ?_) ((hfar _ ⟨h.isLegTrace.pos.le, le_rfl⟩).2.self_of_nhds)
    exact (hfar u (Ico_subset_Icc_self hu)).2.comp_tendsto ((hC1 a.1).continuousOn.continuousAt
      (mem_of_superset (isOpen_openTetrahedron.mem_nhds (h.isLegTrace.mem u hu))
        fun q hq => ⟨fun i => (hq i).le, sum_bary q⟩))
  refine ⟨E, hE, za, na, μa, fun a ha => (hf a).1.2 ha ▸ hEeq a, fun x hx hxa => ?_,
    fun a => ?_, fun a y hy => ?_, fun a b hab => ?_, ?_, fun a => ?_⟩
  · by_cases h : ∃ a, x ∈ groupSupport T r₀ a
    · obtain ⟨a, ha⟩ := h
      rw [hEeq a ha]
      rcases Option.eq_none_or_eq_some ((orbifoldSystem t).mate a) with ha' | ⟨b, hab⟩
      · exact absurd ha (hxa a ha')
      · exact (hchg a).fixes b hab x hx
    · exact (hEout x (not_exists.1 h)).2
  · rw [hchartE]
    exact fun p hp => (hreg a p hp).1.contMDiffWithinAt
  · rw [hchartE]
    refine ⟨(hreg a y hy).2, ?_⟩
    -- a point of the tetrahedron outside the supports keeps its sign
    obtain ⟨q, hqK⟩ : (κ a '' unitSquare).Nonempty :=
      ⟨_, mem_image_of_mem _ (show ((0 : ℝ), (0 : ℝ)) ∈ unitSquare from
        ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩)⟩
    have hqo : q ∈ openTetrahedron := by
      obtain ⟨s, hs, rfl⟩ := hqK
      exact hT.mem a s hs
    have hev : (E ∘ T.chart a) =ᶠ[𝓝 q] T.chart a :=
      (hEout _ fun b => hKout b a q hqK).1.comp_tendsto ((hC1 a).continuousOn.continuousAt
        (mem_of_superset (isOpen_openTetrahedron.mem_nhds hqo)
          fun p hp => ⟨fun i => (hp i).le, sum_bary p⟩))
    exact Manifold.Orientation.PreservesAt.of_isPreconnected
      convex_openTetrahedron.isPreconnected (fun p hp => (hreg a p hp).1)
      (fun p hp => (hreg a p hp).2) hqo ((hsign a q hqo).congr_of_eventuallyEq hev.symm) hy
  · have h12 : (0 : ℝ × ℝ × ℝ) ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12) := mem_ball_self (by norm_num)
    have h0 : T.sew a b 0 ∈ groupSupport T r₀ a := by
      rw [sew_side (show T.mate a = some b from hab) false h12 (by simp)]
      exact Or.inl ⟨0, ⟨mem_closedBall_self hr₀.le, le_refl (0 : ℝ)⟩,
        by simp [TetraSystem.faceMap, sideFace]⟩
    have hev : ((T.map E hE).sew a b) =ᶠ[𝓝 0] (ea a ∘ T.sew a b) := by
      rw [show (T.map E hE).sew a b = E ∘ T.sew a b from funext (T.sew_map E hE a b)]
      exact (hEnear a _ fun b' h1 h2 hb' =>
        (disjoint_groupSupport T hr12 hq ⟨_, h0, hb'⟩).elim h1 h2).comp_tendsto
          ((T.continuousOn_sew (show T.mate a = some b from hab)).continuousAt
            (isOpen_ball.mem_nhds h12))
    suffices h : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (ea a ∘ T.sew a b) 0 by
      exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h hev.symm
    exact (hchg a).sew b hab
  · refine ⟨hT.contDiffOn, hT.mem, hT.upright, fun h j q hq' => ?_, fun a => ?_, hT.crossing,
      hT.free, fun a => ?_, fun a b hab l hl => ?_, fun h a l hl hμ => ?_, fun h a l hl => ?_,
      fun h a l hl => ?_⟩
    · rw [hT.coupon h j q hq']
      refine Eq.trans ?_ (congrFun (hchartE j) _).symm
      refine ((hEout _ fun b => hKout b j _ (mem_image_of_mem (κ j)
        (show (q.1, if (orbifoldSystem t).positive j then q.2 else 1 - q.2) ∈ unitSquare from
          ⟨hq'.1, ?_⟩))).2).symm
      show (if (orbifoldSystem t).positive j then q.2 else 1 - q.2) ∈ Icc (0 : ℝ) 1
      split
      · exact hq'.2
      · exact ⟨by linarith [hq'.2.2], by linarith [hq'.2.1]⟩
    · exact (htr a).isLegTrace
    · rcases Option.eq_none_or_eq_some ((orbifoldSystem t).mate a) with ha | ⟨b, hab⟩
      · rw [show μa a = μ₀ a from if_pos ha, hT.free a ha]
        exact (hfree a ha).parameter
      · rw [show μa a = μ a from if_neg (by simp [hab])]
        exact hT.parameter a
    · rw [show μa a = μ a from if_neg (by simp [hab])]
      exact hT.parameter_eq a b hab l hl
    · exact (hchartE a.1).symm ▸ (htr a).point l hl hμ
    · exact (hchartE a.1).symm ▸ (htr a).velocity l hl
    · exact (hchartE a.1).symm ▸ (htr a).framing l hl
  · exact ⟨(hchartE a.1).symm ▸ htr a, (hchg a).linear⟩

end FieldTheoryResults.Orbifold.Rigidity

end
