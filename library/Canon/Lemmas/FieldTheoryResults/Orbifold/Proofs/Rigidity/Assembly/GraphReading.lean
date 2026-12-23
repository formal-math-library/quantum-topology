/-
Figures of graphs read point by point in the tetrahedra of a system.
-/
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.ShownPieces

/-!
# Graphs read in the tetrahedra of a system

The figure of a graph in a bordism records at each point of its ribbons the directions of the
ribbon and of its framing.  So the graph shows squares with framed legs in the tetrahedra of a
system when its coupons are those squares, its inner points are those of the legs and of the
crossings, and the directions there agree.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.pointRays`: the directions of a framed coloured point, carried.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.pointRays_eq`: when two points carry the same directions.
* `FieldTheoryResults.Orbifold.Rigidity.pointRays_recolour`: the colour does not matter.
* `FieldTheoryResults.Orbifold.Rigidity.figure_eq_shown`: the figure of a graph that shows pieces.
-/

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB DGGPR

noncomputable section

universe v u u'

namespace FieldTheoryResults.Orbifold.Rigidity

section Rays

variable {C : Type u} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

/-- The directions of a ribbon of the colour `col` through `p` along `v`, framed by `f`, carried
by `φ`. -/
def pointRays (φ : ℝ × ℝ × ℝ → X) (p v f : ℝ × ℝ × ℝ) (col : C) :
    Set (Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :=
  pushPoint φ '' {z | ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = (p, a • v, b • f + c • v, col)}

/-- **Carried directions agree** when the velocities agree up to a positive factor and the
framings up to one and a multiple of the velocity. -/
theorem pointRays_eq {φ φ' : ℝ × ℝ × ℝ → X} {p v f p' v' f' : ℝ × ℝ × ℝ} (col : C)
    {μ b c : ℝ} (hμ : 0 < μ) (hb : 0 < b) (hp : φ p = φ' p')
    (hv : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ p v : EuclideanSpace ℝ (Fin (2 + 1))) =
      μ • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ' p' v' : EuclideanSpace ℝ (Fin (2 + 1))))
    (hf : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ p f : EuclideanSpace ℝ (Fin (2 + 1))) =
      b • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ' p' f' : EuclideanSpace ℝ (Fin (2 + 1))) +
        c • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ' p' v' :
          EuclideanSpace ℝ (Fin (2 + 1)))) :
    pointRays φ p v f col = pointRays φ' p' v' f' col := by
  let D : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ p
  let D' : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ' p'
  change D v = μ • D' v' at hv
  change D f = b • D' f' + c • D' v' at hf
  have key : ∀ k l m k' l' m' : ℝ, k' = k * μ → l' = l * b → m' = l * c + m * μ →
      (pushPoint φ (p, k • v, l • f + m • v, col) :
        Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
        pushPoint φ' (p', k' • v', l' • f' + m' • v', col) := fun k l m k' l' m' hk hl hm => by
    refine Sigma.ext hp (heq_of_eq (Prod.ext ?_ (Prod.ext ?_ rfl)))
    · show D (k • v) = D' (k' • v')
      simp only [map_smul, hv, hk, smul_smul]
    · show D (l • f + m • v) = D' (l' • f' + m' • v')
      simp only [map_add, map_smul, hv, hf, hl, hm]
      module
  ext z
  constructor
  · rintro ⟨_, ⟨k, hk, l, hl, m, rfl⟩, rfl⟩
    exact ⟨_, ⟨k * μ, mul_pos hk hμ, l * b, mul_pos hl hb, l * c + m * μ, rfl⟩,
      (key k l m _ _ _ rfl rfl rfl).symm⟩
  · rintro ⟨_, ⟨k, hk, l, hl, m, rfl⟩, rfl⟩
    exact ⟨_, ⟨k / μ, div_pos hk hμ, l / b, div_pos hl hb, (m - l / b * c) / μ, rfl⟩,
      key _ _ _ k l m (div_mul_cancel₀ _ hμ.ne').symm (div_mul_cancel₀ _ hb.ne').symm
        (by field_simp; ring)⟩

/-- Directions that agree in one colour agree in every colour. -/
theorem pointRays_recolour {φ φ' : ℝ × ℝ × ℝ → X} {p v f p' v' f' : ℝ × ℝ × ℝ} {col : C}
    (h : pointRays φ p v f col = pointRays φ' p' v' f' col) {C' : Type u'} (col' : C') :
    pointRays φ p v f col' = pointRays φ' p' v' f' col' := by
  have key : ∀ (φ : ℝ × ℝ × ℝ → X) (p v f : ℝ × ℝ × ℝ), pointRays φ p v f col' =
      (fun z : Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C =>
        (⟨z.1, z.2.1, z.2.2.1, col'⟩ :
          Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C')) ''
        pointRays φ p v f col := fun φ p v f => by
    ext z
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, c, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨a, ha, b, hb, c, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨a, ha, b, hb, c, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, ha, b, hb, c, rfl⟩, rfl⟩
  rw [key, key, h]

end Rays

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {d : T.DualData C}

/-- **A graph that shows pieces has their figure**: its coupons are the squares, and at each of
its inner points it has the directions of a leg or of a crossing there, all of them taken. -/
theorem figure_eq_shown {G : CobordismGraph (S := S) (S' := S') V}
    {β : Fin T.card → ℝ × ℝ → ℝ × ℝ × ℝ} {γ f : Fin T.card → Fin 4 → ℝ → ℝ × ℝ × ℝ}
    (couponAt : Fin G.diagram.graph.coupons ≃ Fin T.card)
    (hcolour : ∀ c, Arrow.mk (G.diagram.colouring.coupon c) = Arrow.mk (d.coupon (couponAt c)))
    (hcpn : ∀ (h : G.nhd.Nonempty) c, IsSameCoupon
      (fun p : unitSquare => G.chart h (G.diagram.plaque c p))
      (fun p : unitSquare => T.chart (couponAt c) (β (couponAt c)
        ((p : ℝ × ℝ).1, if T.positive (couponAt c) then (p : ℝ × ℝ).2 else 1 - (p : ℝ × ℝ).2))))
    (hleg : ∀ t j, ∀ u ∈ Ico (0 : ℝ) 1, ∃ (h : G.nhd.Nonempty) (ρ : Fin G.diagram.graph.ribbons)
      (s : ℝ), s ∈ Icc (0 : ℝ) 1 ∧ G.diagram.strand ρ s ∈ openCube ∧
        pointRays (G.chart h) (G.diagram.strand ρ s)
            (outward (G.diagram.graph.dir ρ) • deriv (G.diagram.strand ρ) s)
            (G.diagram.framing ρ s) (G.diagram.colouring.ribbon ρ) =
          pointRays (T.chart t) (γ t j u)
            (outward (T.positive t == isUpper j) • deriv (γ t j) u) (f t j u) (d.obj (t, j)))
    (hcross : ∀ a b, T.mate a = some b → T.outgoing a = true →
      ∃ (h : G.nhd.Nonempty) (ρ : Fin G.diagram.graph.ribbons)
      (s : ℝ), s ∈ Icc (0 : ℝ) 1 ∧ G.diagram.strand ρ s ∈ openCube ∧
        pointRays (G.chart h) (G.diagram.strand ρ s)
            (outward (G.diagram.graph.dir ρ) • deriv (G.diagram.strand ρ) s)
            (G.diagram.framing ρ s) (G.diagram.colouring.ribbon ρ) =
          pointRays (T.sew a b) 0 (0, 0, 1) (1, 0, 0) (d.obj a))
    (hall : ∀ (h : G.nhd.Nonempty) (ρ : Fin G.diagram.graph.ribbons), ∀ s ∈ Icc (0 : ℝ) 1,
      G.diagram.strand ρ s ∈ openCube →
        (∃ t j, ∃ u ∈ Ico (0 : ℝ) 1, pointRays (G.chart h) (G.diagram.strand ρ s)
            (outward (G.diagram.graph.dir ρ) • deriv (G.diagram.strand ρ) s)
            (G.diagram.framing ρ s) (G.diagram.colouring.ribbon ρ) =
          pointRays (T.chart t) (γ t j u)
            (outward (T.positive t == isUpper j) • deriv (γ t j) u) (f t j u) (d.obj (t, j))) ∨
        ∃ a b, (T.mate a = some b ∧ T.outgoing a = true) ∧
          pointRays (G.chart h) (G.diagram.strand ρ s)
            (outward (G.diagram.graph.dir ρ) • deriv (G.diagram.strand ρ) s)
            (G.diagram.framing ρ s) (G.diagram.colouring.ribbon ρ) =
          pointRays (T.sew a b) 0 (0, 0, 1) (1, 0, 0) (d.obj a)) :
    G.figure =
      (⨆ t, Figure.image (𝓡∂ (2 + 1)) (T.chart t) (shownFigure (T.positive t)
        (fun j => d.obj (t, j)) (Arrow.mk (d.coupon t)) (β t) (γ t) (f t))) ⊔
      ⨆ (a) (b) (_ : T.mate a = some b ∧ T.outgoing a = true),
        Figure.image (𝓡∂ (2 + 1)) (T.sew a b) (crossFigure (d.obj a)) := by
  have hG : ∀ z, z ∈ G.figure.1 ↔ ∃ h, ∃ ρ : Fin G.diagram.graph.ribbons, ∃ s ∈ Icc (0 : ℝ) 1,
      G.diagram.strand ρ s ∈ openCube ∧ z ∈ pointRays (G.chart h) (G.diagram.strand ρ s)
        (outward (G.diagram.graph.dir ρ) • deriv (G.diagram.strand ρ) s)
        (G.diagram.framing ρ s) (G.diagram.colouring.ribbon ρ) := fun z => by
    rw [G.mem_figure_fst_iff]
    constructor
    · rintro ⟨h, _, ⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, hc, rfl⟩
      refine ⟨h, ρ, s, hs, hc, _, ⟨a, ha, b, hb, c * outward (G.diagram.graph.dir ρ), rfl⟩, ?_⟩
      have ho : outward (G.diagram.graph.dir ρ) * outward (G.diagram.graph.dir ρ) = 1 := by
        cases G.diagram.graph.dir ρ <;> simp [outward]
      simp only [smul_smul, mul_assoc, ho, mul_one]
    · rintro ⟨h, ρ, s, hs, hc, _, ⟨a, ha, b, hb, c, rfl⟩, rfl⟩
      refine ⟨h, _, ⟨ρ, s, hs, a, ha, b, hb, c * outward (G.diagram.graph.dir ρ), rfl⟩, hc, ?_⟩
      simp only [smul_smul]
  have hT : ∀ z, z ∈ ((⨆ t, Figure.image (𝓡∂ (2 + 1)) (T.chart t) (shownFigure (T.positive t)
        (fun j => d.obj (t, j)) (Arrow.mk (d.coupon t)) (β t) (γ t) (f t))) ⊔
      ⨆ (a) (b) (_ : T.mate a = some b ∧ T.outgoing a = true),
        Figure.image (𝓡∂ (2 + 1)) (T.sew a b) (crossFigure (d.obj a))).1 ↔
      (∃ t j, ∃ u ∈ Ico (0 : ℝ) 1, z ∈ pointRays (T.chart t) (γ t j u)
          (outward (T.positive t == isUpper j) • deriv (γ t j) u) (f t j u) (d.obj (t, j))) ∨
      ∃ a b, (T.mate a = some b ∧ T.outgoing a = true) ∧
        z ∈ pointRays (T.sew a b) 0 (0, 0, 1) (1, 0, 0) (d.obj a) := fun z => by
    simp only [Prod.fst_sup, Prod.fst_iSup, sup_eq_union, iSup_eq_iUnion, mem_union, mem_iUnion,
      exists_prop]
    refine or_congr (exists_congr fun t => ⟨?_, ?_⟩) Iff.rfl
    · rintro ⟨_, ⟨j, u, hu, a, ha, b, hb, c, rfl⟩, rfl⟩
      refine ⟨j, u, hu, _, ⟨a, ha, b, hb, c * outward (T.positive t == isUpper j), rfl⟩, ?_⟩
      have ho : outward (T.positive t == isUpper j) * outward (T.positive t == isUpper j) = 1 := by
        cases (T.positive t == isUpper j) <;> simp [outward]
      simp only [smul_smul, mul_assoc, ho, mul_one]
      rfl
    · rintro ⟨j, u, hu, _, ⟨a, ha, b, hb, c, rfl⟩, rfl⟩
      refine ⟨_, ⟨j, u, hu, a, ha, b, hb, c * outward (T.positive t == isUpper j), rfl⟩, ?_⟩
      simp only [smul_smul]
      rfl
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · rw [hG, hT]
    constructor
    · rintro ⟨h, ρ, s, hs, hc, hz⟩
      rcases hall h ρ s hs hc with ⟨t, j, u, hu, e⟩ | ⟨a, b, hab, e⟩
      · exact Or.inl ⟨t, j, u, hu, e ▸ hz⟩
      · exact Or.inr ⟨a, b, hab, e ▸ hz⟩
    · rintro (⟨t, j, u, hu, hz⟩ | ⟨a, b, hab, hz⟩)
      · obtain ⟨h, ρ, s, hs, hc, e⟩ := hleg t j u hu
        exact ⟨h, ρ, s, hs, hc, e.symm ▸ hz⟩
      · obtain ⟨h, ρ, s, hs, hc, e⟩ := hcross a b hab.1 hab.2
        exact ⟨h, ρ, s, hs, hc, e.symm ▸ hz⟩
  · rw [G.mem_figure_snd_iff]
    simp only [Prod.snd_sup, Prod.snd_iSup, sup_eq_union, iSup_eq_iUnion, mem_union, mem_iUnion,
      Figure.image, crossFigure, mem_empty_iff_false, false_and, exists_false, ofPred_false,
      or_false, shownFigure, mem_singleton_iff, exists_eq_left, mem_ofPred_eq]
    constructor
    · rintro ⟨h, _, ⟨c, rfl⟩, e, hs⟩
      exact ⟨couponAt c, e.trans (hcolour c), (hcpn h c).symm.trans hs⟩
    · rintro ⟨t, e, hs⟩
      obtain ⟨c, rfl⟩ := couponAt.surjective t
      have hm : G.diagram.plaque c (0, 0) ∈ G.nhd := by
        have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by
          exact ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
        exact G.support_subset_nhd ⟨Or.inr (mem_iUnion.2 ⟨c, _, h0, rfl⟩),
          G.diagram.plaque_mem_openCube c _ h0⟩
      exact ⟨⟨_, hm⟩, _, ⟨c, rfl⟩, e.trans (hcolour c).symm, (hcpn ⟨_, hm⟩ c).trans hs⟩

end FieldTheoryResults.Orbifold.Rigidity

end
