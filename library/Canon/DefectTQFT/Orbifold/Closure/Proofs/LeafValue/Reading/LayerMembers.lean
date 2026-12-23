/-
The members of the figure of the separated collar.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.UprightLegs
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.InnerFigure
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerData

/-!
# The figure of the separated collar

The figure of the double collar in a separated position consists of the legs with all their
scalings, the crossings at the common faces and the coupons.

## Main results

* `FurtherProofs.Orbifold.LayerSeparation.legMember_mem`, `sewMember_mem`, `plaqueMember_mem`:
  the members.
* `FurtherProofs.Orbifold.LayerSeparation.member_cases`, `coupon_cases`: there are no others.
* `FurtherProofs.Orbifold.LayerSeparation.legPlace_one_free`: a free end is on the boundary.
-/

open Set Filter Function Topology RibbonGraphB Manifold CategoryTheory MonoidalCategory DGGPR
open DefectTQFT FieldTheoryResults.Orbifold
open scoped Manifold ContDiff Topology

universe w v u

noncomputable section

namespace FurtherProofs.Orbifold

namespace LayerSeparation

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}
  {A : RegionCollar hδ hK} {Ks ε η r₀ d w₁ w₂ σ : ℝ} {P : LayerPosition A N Ks ε η r₀}
  (S : LayerSeparation P d w₁ w₂ σ)
  {k : Type w} [Field k] {Cat : Type u} [Category.{v} Cat] [Preadditive Cat] [Linear k Cat]
  [MonoidalCategory Cat] [BraidedCategory Cat] [RightRigidCategory Cat]
  [MonoidalPreadditive Cat] [MonoidalLinear k Cat] {θ : 𝟭 Cat ≅ 𝟭 Cat}
  (D : SpecialOrbifoldDatum k θ) (v : Fin A.system.card → Fin 4 → Fin 4 → ℕ)

theorem sew_separated (a b : Fin (doubleCollar hδ hK).card × Fin 4) :
    ((doubleCollar hδ hK).map S.map S.map_boundary).sew a b =
      fun y => S.move (P.map ((doubleCollar hδ hK).sew a b y)) :=
  funext fun y => (doubleCollar hδ hK).sew_map S.map S.map_boundary a b y

theorem chart_separated (t : Fin (doubleCollar hδ hK).card) :
    ((doubleCollar hδ hK).map S.map S.map_boundary).chart t =
      fun p => S.move (P.map ((doubleCollar hδ hK).chart t p)) :=
  funext fun p => (doubleCollar hδ hK).chart_map S.map S.map_boundary t p

/-- A place before the face is the separated chart at the leg. -/
theorem move_legPlace (a : Fin (doubleCollar hδ hK).card × Fin 4) {t : ℝ} (ht : t ≤ 1) :
    S.move (P.legPlace a t) =
      ((doubleCollar hδ hK).map S.map S.map_boundary).chart a.1 (DualModel.leg a.2 t) := by
  rw [P.legPlace_of_le a ht, chart_separated]
  rfl

/-- Near the face a place is the separated sewn chart on its axis. -/
theorem move_legPlace_sew {a b : Fin (doubleCollar hδ hK).card × Fin 4}
    (h : (doubleCollar hδ hK).mate a = some b) {t : ℝ} (h₁ : 4 / 5 ≤ t) (h₂ : t ≤ 6 / 5) :
    S.move (P.legPlace a t) =
      ((doubleCollar hδ hK).map S.map S.map_boundary).sew a b (0, 0, 17 / 20 * (t - 1)) := by
  rw [P.legPlace_eq_sew h h₁ h₂, sew_separated]

/-- **A leg with any scalings is a member.** -/
theorem legMember_mem (a : Fin (doubleCollar hδ hK).card × Fin 4) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m : ℝ) :
    let F := ((doubleCollar hδ hK).map S.map S.map_boundary).chart a.1
    (⟨F (DualModel.leg a.2 u),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) F (DualModel.leg a.2 u)
        ((α * outward ((doubleCollar hδ hK).positive a.1 == DualModel.isUpper a.2)) •
          deriv (DualModel.leg a.2) u),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) F (DualModel.leg a.2 u)
        (β • DualModel.legFraming a.2 u + m • deriv (DualModel.leg a.2) u), D.T⟩ :
      Σ x : (BordismB.cylinder (atomSurface g).surface).carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × Cat) ∈
      (datumData D ((doubleCollar hδ hK).map S.map S.map_boundary) v).innerFigure.1 :=
  TetraSystem.DualData.mem_innerFigure_fst.2 (Or.inl ⟨a.1, _,
    ⟨a.2, u, hu, α, hα, β, hβ, m, rfl⟩, rfl⟩)

/-- **A crossing with any scalings is a member.** -/
theorem sewMember_mem {a b : Fin (doubleCollar hδ hK).card × Fin 4}
    (h : (doubleCollar hδ hK).mate a = some b) (ho : (doubleCollar hδ hK).outgoing a = true)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (m : ℝ) :
    let F := ((doubleCollar hδ hK).map S.map S.map_boundary).sew a b
    (⟨F 0, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) F 0 (α • (((0, 0, 1)) : ℝ × ℝ × ℝ)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) F 0
        (β • (((1, 0, 0)) : ℝ × ℝ × ℝ) + m • ((0, 0, 1) : ℝ × ℝ × ℝ)), D.T⟩ :
      Σ x : (BordismB.cylinder (atomSurface g).surface).carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × Cat) ∈
      (datumData D ((doubleCollar hδ hK).map S.map S.map_boundary) v).innerFigure.1 :=
  TetraSystem.DualData.mem_innerFigure_fst.2 (Or.inr ⟨a, b, ⟨h, ho⟩, _,
    ⟨α, hα, β, hβ, m, rfl⟩, rfl⟩)

/-- **Every strand of the figure is on a leg.** -/
theorem member_cases {s : Σ x : (BordismB.cylinder (atomSurface g).surface).carrier,
    TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × Cat}
    (hs : s ∈ (datumData D ((doubleCollar hδ hK).map S.map S.map_boundary) v).innerFigure.1) :
    ∃ a u, u ∈ Icc (0 : ℝ) 1 ∧ s.1 = S.move (P.legPlace a u) := by
  rcases TetraSystem.DualData.mem_innerFigure_fst.1 hs with
    ⟨t, _, ⟨j, u, hu, -, -, -, -, -, rfl⟩, rfl⟩ | ⟨a, b, ⟨h, -⟩, _, ⟨-, -, -, -, -, rfl⟩, rfl⟩
  · exact ⟨(t, j), u, Ico_subset_Icc_self hu, (S.move_legPlace (t, j) hu.2.le).symm⟩
  · refine ⟨a, 1, right_mem_Icc.2 zero_le_one, ?_⟩
    rw [S.move_legPlace_sew (show (doubleCollar hδ hK).mate a = some b from h) (by norm_num)
      (by norm_num), sub_self, mul_zero]
    rfl

/-- **A free end is on the boundary.** -/
theorem legPlace_one_free {a : Fin (doubleCollar hδ hK).card × Fin 4}
    (h : (doubleCollar hδ hK).mate a = none) :
    S.move (P.legPlace a 1) ∈
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier := by
  have hT : (doubleCollar hδ hK).legPoint a 1 ∈
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier := by
    rw [TetraSystem.legPoint_one, TetraSystem.chart_inward_zero]
    exact ((doubleCollar hδ hK).mem_boundary a.1 _ (TetraSystem.card_zero_triangleCentre a.2)).2
      ⟨a.2, stdSimplex.map_succAbove_apply_self a.2 _, h⟩
  rw [← S.map_boundary]
  exact ⟨_, hT, by rw [P.legPlace_of_le a le_rfl]; rfl⟩

/-- **The coupon of a layer is a member.** -/
theorem plaqueMember_mem
    (hv : ∀ x c, v (layerTetrahedron hδ hK x c) = layerExponent x c) (x : RegionIndex g)
    (c : Bool) :
    ((fun p : unitSquare =>
        S.map ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) p)),
      Arrow.mk (datumCoupon D (layerPositive x c) (layerExponent x c))) ∈
      (datumData D ((doubleCollar hδ hK).map S.map S.map_boundary) v).innerFigure.2 := by
  simp only [TetraSystem.DualData.innerFigure, Prod.snd_sup, Prod.snd_iSup, sup_eq_union,
    iSup_eq_iUnion, mem_union, mem_iUnion]
  refine Or.inl ⟨layerTetrahedron hδ hK x c, _, rfl, ?_, ?_⟩
  · exact (congrArg Arrow.mk (coupon_layerTetrahedron hδ hK D S.map S.map_boundary v (hv x c))).symm
  · convert IsSameCoupon.refl _ using 1
    funext p
    exact (TetraSystem.chart_map _ _ _ _ _).symm

/-- **Every coupon is under the roofs or in a layer.** -/
theorem coupon_cases (hv : ∀ x c, v (layerTetrahedron hδ hK x c) = layerExponent x c)
    {q : (unitSquare → (BordismB.cylinder (atomSurface g).surface).carrier) × Arrow Cat}
    (hq : q ∈ (datumData D ((doubleCollar hδ hK).map S.map S.map_boundary) v).innerFigure.2) :
    (∀ p, ((BordismB.cylinderDiffeomorph (atomSurface g).surface (q.1 p)).1 : ℝ) < 1 / 2) ∨
      (∀ p, 1 / 2 < ((BordismB.cylinderDiffeomorph (atomSurface g).surface (q.1 p)).1 : ℝ)) ∧
      ∃ x c, q.2 = Arrow.mk (datumCoupon D (layerPositive x c) (layerExponent x c)) ∧
        IsSameCoupon (fun p : unitSquare =>
          S.map ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) p)) q.1 := by
  simp only [TetraSystem.DualData.innerFigure, Prod.snd_sup, Prod.snd_iSup, sup_eq_union,
    iSup_eq_iUnion, mem_union, mem_iUnion, Figure.image, DualModel.crossFigure,
    mem_empty_iff_false, false_and, exists_false, ofPred_false, or_false] at hq
  obtain ⟨t, _, rfl, hcol, hs⟩ := hq
  have hs' : IsSameCoupon (fun p : unitSquare => S.map ((doubleCollar hδ hK).plaque t p)) q.1 := by
    convert hs using 1
    funext p
    exact (TetraSystem.chart_map _ _ _ _ _).symm
  obtain ⟨ρ, hρ, -⟩ := id hs'
  by_cases ht : IsCollarCore hδ hK t
  · refine .inl fun p => ?_
    rw [hρ p]
    exact S.core_below t ht _ (ρ p).2
  obtain ⟨x, c, rfl⟩ := exists_layerTetrahedron_eq hδ hK t ht
  refine .inr ⟨fun p => ?_, x, c, ?_, hs'⟩
  · rw [hρ p]
    exact S.layer_above x c _ (ρ p).2
  · exact hcol.trans
      (congrArg Arrow.mk (coupon_layerTetrahedron hδ hK D S.map S.map_boundary v (hv x c)))

end LayerSeparation

end FurtherProofs.Orbifold

end
