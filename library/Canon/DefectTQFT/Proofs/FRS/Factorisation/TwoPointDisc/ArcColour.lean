/-
The vector of the straight arc is linear in the colour of its coupon.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CouponLinearity
import Canon.DefectTQFT.Proofs.FRS.Factorisation.TwoPointDisc.ArcNet
import Canon.DefectTQFT.Proofs.FRS.Filling.Compare

/-!
# The colour of the coupon of a straight arc

A filling which carries the straight arc over a two-point disc has one coupon.  Recolouring it
gives a filling with the arc of the new colour, and the vector is linear in the colour.

## Main results

* `DefectTQFT.FRS.TwoPointDisc.isCarried_recoloured`: the recoloured filling carries the arc.
* `DefectTQFT.FRS.TwoPointDisc.exists_isCarried_smul`: the multiple of a colour gives the multiple
  of the vector.
-/

open CategoryTheory MonoidalCategory MonObj DGGPR Set
open RibbonGraphB DefectTQFT.RT
open scoped Manifold ContDiff Topology

noncomputable section

universe v

namespace DefectTQFT.FRS.TwoPointDisc

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {A : C} [FrobeniusObj A] {M N : Mod C A} {U U' : C}
  {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  (T : TwoPointDisc A M N U U' ψ ψ') {D : Double T.sheet} {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
  {f g : U ⟶ U'ᘁ} {B : DecoratedCobordism DecoratedSurface.empty D.surface}

/-- A filling with the arc, its coupon recoloured, carries the arc of the new colour. -/
theorem isCarried_recoloured (hB : IsCarried D (T.arcNet hδ f) B)
    (c : Fin B.graph.diagram.graph.coupons)
    {g' : B.graph.diagram.graph.baseColour B.graph.diagram.colouring.ribbon c false ⟶
      B.graph.diagram.graph.baseColour B.graph.diagram.colouring.ribbon c true}
    (hg : Arrow.mk g' = Arrow.mk g) :
    IsCarried D (T.arcNet hδ g) (cobordismWithCoupon B c g') := by
  obtain ⟨hw, e, he, h1, h2⟩ := hB
  obtain ⟨z₀, hz₀, -, hr₀⟩ := exists_mem_figure_snd B.graph c
  have hrange : ∀ z ∈ B.graph.figure.2,
      e '' range z.1 = range fun q : unitSquare => (T.pt (arcSquare δ q), (0 : ℝ)) := by
    intro z hz
    obtain ⟨c', -, hs⟩ := h2.subset (mem_image_of_mem _ hz)
    rw [← range_comp]
    exact hs.range_eq
  have hK : ∀ z ∈ B.graph.figure.2, range z.1 = couponImage B.graph c := fun z hz =>
    hr₀ ▸ he.injective.image_injective ((hrange z hz).trans (hrange z₀ hz₀).symm)
  refine ⟨hw, e, he, ?_, ?_⟩
  · refine Eq.trans ?_ h1
    exact congrArg (Set.image _) (figure_fst_graphWithCoupon B.graph c g')
  · show _ '' (graphWithCoupon B.graph c g').figure.2 = _
    rw [figure_snd_graphWithCoupon]
    refine (image_image _ _ _).trans ?_
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨c', -, hs⟩ := h2.subset (mem_image_of_mem _ hz)
      refine ⟨c', ?_, ?_⟩
      · simp only [recolourSquare, if_pos (hK z hz)]
        exact hg
      · simp only [recolourSquare_fst]
        exact hs
    · rintro ⟨c', hc, hs⟩
      obtain ⟨z, hz, hzw⟩ := h2.superset
        (⟨c', rfl, hs⟩ : (w.1, Arrow.mk f) ∈ (T.arcNet hδ f).couponFigure)
      refine ⟨z, hz, ?_⟩
      simp only [recolourSquare, if_pos (hK z hz)]
      exact Prod.ext (congrArg Prod.fst hzw :) (hg.trans hc.symm)

/-- **The vector of the arc is linear in the colour.** -/
theorem exists_isCarried_smul {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
    (hB : IsCarried D (T.arcNet hδ f) B) (P : k) :
    ∃ B', IsCarried D (T.arcNet hδ (P • f)) B' ∧
      fillingVector Z.map Z.unit B' = P • fillingVector Z.map Z.unit B := by
  obtain ⟨z, hz, hzw⟩ := hB.2.choose_spec.2.2.superset
    (⟨(0 : Fin 1), rfl, IsSameCoupon.refl _⟩ :
      ((fun q : unitSquare => (T.pt (arcSquare δ q), (0 : ℝ))),
      Arrow.mk f) ∈ (T.arcNet hδ f).couponFigure)
  obtain ⟨c, hc, -⟩ := exists_coupon_of_mem B.graph hz
  obtain ⟨f', hf', hlin⟩ :=
    exists_castFamily (k := k) (hc.trans (congrArg Prod.snd hzw :)) ![f, P • f]
  have h0 := sum_smul_vector_withCoupon_eq_zero Z B c
    (hlin ![P, -1] (by simp [Fin.sum_univ_two]))
  refine ⟨cobordismWithCoupon B c (f' 1), T.isCarried_recoloured hδ hB c (hf' 1), ?_⟩
  rw [(T.isCarried_recoloured hδ hB c (hf' 0) : IsCarried D (T.arcNet hδ f) _).fillingVector_eq Z
    hB |>.symm]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_one_smul,
    add_neg_eq_zero] at h0
  exact h0.symm

end DefectTQFT.FRS.TwoPointDisc

end
