import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.BentColours
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.LowerBox
import Canon.Lemmas.TensorCat.RibbonDual
import Canon.Lemmas.TensorCat.SimpleClass

/-!
# The colours of the new core with their lower coupons

For a family `U` of representatives of the simple objects, the loop of colour `U (bar j)` along
the new core is broken on its lower half by the two coupons of the isomorphism of `U j` with the
dual of that colour.  So the vector of a filling with a line across the core is the combination,
with the squares of the dimensions as weights, of those of the bent arc beside these figures.

Everything here is a helper for the factorisation of the correlators.

## Main definitions

* `DefectTQFT.FRS.lowerFigure`: the core with the lower part and the two coupons.

## Main results

* `DefectTQFT.FRS.exists_coreColours`: the colours of the core with their lower coupons.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory BordismB DGGPR RibbonGraphB Set Real
open scoped Manifold ContDiff

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- The core of colour `x` with `y` in the place of its lower part, and the two coupons. -/
def lowerFigure {S : DecoratedSurface C}
    {W : BordismB (DecoratedSurface.empty (C := C)).surface S.surface}
    {τ : Circle × ℂ → W.carrier} (Sg : RT.TubeSurgery W τ) (R : ℝ) {x y : C} (e : y ≅ xᘁ)
    (d : k) (s δ w top bot : ℝ) : BordismFigure C Sg.manifold.carrier :=
  (RT.loopArc (Sg.tubeLoop R (π / 4)) (x, true)
      ((fun u : ℝ => ((u - π / 4 : ℝ) : Real.Angle)) '' Ioo top (3 * π / 2 + π * s / 2))ᶜ ∪
    RT.loopArc (Sg.tubeLoop R (π / 4)) (y, false)
      ((fun u : ℝ => ((u - π / 4 : ℝ) : Real.Angle)) '' Icc bot (3 * π / 2 - π * s / 2)),
    {z | z.2 = Arrow.mk (d⁻¹ • e.inv) ∧
        IsSameCoupon (fun q : unitSquare => Sg.newTube
          (Circle.exp (3 * π / 2 - π * (s * (2 * (q : ℝ × ℝ).2 - 1)) / 2),
            ((δ * ((q : ℝ × ℝ).1 - 1 / 2) / 16 : ℝ) : ℂ))) z.1 ∨
      z.2 = Arrow.mk e.hom ∧
        IsSameCoupon (fun q : unitSquare => Sg.newTube
          (Circle.exp (bot - (bot - top) * (q : ℝ × ℝ).2),
            ((w * ((q : ℝ × ℝ).1 - 1 / 2) : ℝ) : ℂ))) z.1})

/-- **The colours of the core with their lower coupons.** -/
theorem exists_coreColours (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) {I : Type} [Fintype I]
    (U : I → C) (bar : I → I) (e : ∀ i, U i ≅ (U (bar i))ᘁ) (hU : ∀ i, Simple (U i))
    (hall : ∀ S : C, Simple S → ∃! i, Nonempty (S ≅ U i)) {S : DecoratedSurface C}
    {W : BordismB (DecoratedSurface.empty (C := C)).surface S.surface}
    {τ : Circle × ℂ → W.carrier} (he : Topology.IsOpenEmbedding τ)
    (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ τ)
    (hint : ∀ q, (𝓡∂ (2 + 1)).IsInteriorPoint (τ q)) (Sg : RT.TubeSurgery W τ)
    (hax : Canon.relationPreimage (Sg.manifold.toOther.exteriorRelation
          Sg.isSurgery.gluing.link.isEmbeddedTubeFamily Sg.isSurgery.range_subset)
          S.toExtendedSurface.toOther.lagrangian =
        LinearMap.ker (LinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)) ∨
      Canon.relationPreimage (Sg.manifold.toOther.exteriorRelation
          Sg.isSurgery.gluing.link.isEmbeddedTubeFamily Sg.isSurgery.range_subset)
          S.toExtendedSurface.toOther.lagrangian =
        LinearMap.ker (LinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)))
    (T : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := S) W)
    {ρ : ℝ} (hρ : 0 < ρ) (A : C)
    (hline : {z ∈ T.figure.1 | z.1 ∈ τ '' (univ ×ˢ Metric.closedBall 0 ρ)} = piLine τ ρ A)
    (hcoupons : ∀ w ∈ T.figure.2, ∀ q, w.1 q ∉ τ '' (univ ×ˢ Metric.closedBall 0 ρ))
    (hends : Disjoint (τ '' (univ ×ˢ Metric.closedBall 0 ρ))
      (W.inEnd '' univ ∪ W.outEnd '' univ)) :
    ∃ R₀ > 0, ∀ R ∈ Ioc 0 R₀, ∀ {s δ w top bot : ℝ}, 0 < s → s < 1 → 0 < δ →
      δ / 16 < 3 / 5 * R → 0 < w → w < 3 / 5 * R → π < top → top < bot →
      bot < 3 * π / 2 - π * s / 2 → ∀ n : ℤ,
      ∃ M : I → CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := S)
          Sg.manifold,
        (∀ j, (M j).figure = BordismFigure.map Sg.carry ({z ∈ T.figure.1 |
              z.1 ∉ τ '' (univ ×ˢ Metric.closedBall 0 ρ)}, T.figure.2) ⊔
            (pushPoint (tubePlace Sg) '' arcPoints R ρ A, ∅) ⊔
            lowerFigure Sg R (e j) (TensorCat.ribbonScalarDim k θ (U j)) s δ w top bot) ∧
        fillingVector Z.map Z.unit (⟨W, T, n⟩ : DecoratedCobordism DecoratedSurface.empty S) =
          D⁻¹ • ∑ j, TensorCat.ribbonScalarDim k θ (U j) ^ 2 • fillingVector Z.map Z.unit
            (⟨Sg.manifold, M j, n⟩ : DecoratedCobordism DecoratedSurface.empty S) := by
  classical
  have := hθ.1.1
  have : HasFiniteBiproducts C := TensorCat.IsLocallyFinite.hasFiniteBiproducts k C
  -- the representatives are indexed by the classes
  have huniq : ∀ i i', Nonempty (U i ≅ U i') → i = i' := fun i i' h =>
    (hall (U i) (hU i)).unique ⟨Iso.refl _⟩ h
  have hbar : Function.Bijective bar := Finite.injective_iff_bijective.1 fun i i' h =>
    huniq i i' ⟨e i ≪≫ eqToIso (by rw [h]) ≪≫ (e i').symm⟩
  have hmk : Function.Bijective fun i => @TensorCat.SimpleClass.mk C _ _ (U i) (hU i) := by
    refine ⟨fun i i' h => ?_, fun c => ?_⟩
    · have := hU i
      have := hU i'
      exact huniq i i' ((TensorCat.SimpleClass.mk_eq_mk_iff _ _).1 h)
    · obtain ⟨i, ⟨f⟩, -⟩ := hall c.out inferInstance
      have := hU i
      refine ⟨i, ?_⟩
      rw [← TensorCat.SimpleClass.mk_out c]
      exact (TensorCat.SimpleClass.mk_eq_mk_iff _ _).2 ⟨f.symm⟩
  set g : I ≃ TensorCat.SimpleClass C := Equiv.ofBijective _ (hmk.comp hbar) with hg
  let := Fintype.ofEquiv I g
  have er : ∀ j, Nonempty ((g j).out ≅ U (bar j)) := fun j =>
    @TensorCat.SimpleClass.nonempty_out_mk_iso C _ _ (U (bar j)) (hU (bar j))
  -- the trade at every class
  obtain ⟨R₀, hR₀, hbent⟩ := exists_bentColours hθ hD Z
    (fun a : TensorCat.SimpleClass C => biproduct.π (fun a => a.out) a)
    (fun a => biproduct.ι (fun a => a.out) a) (fun a => biproduct.ι_π_self _ a)
    (fun c => U (bar (g.symm c)))
    (fun c => eqToIso (by rw [g.apply_symm_apply]) ≪≫ (er (g.symm c)).some)
    he hl hint Sg hax T hρ A hline hcoupons hends
  refine ⟨min R₀ (ρ / 2), lt_min hR₀ (half_pos hρ), ?_⟩
  intro R hR s δ w top bot hs hs1 hδ hδR hw hwR htop hbot hbot' n
  have hR0 : 0 < R := hR.1
  have hR2 : R ≤ ρ / 2 := hR.2.trans (min_le_right _ _)
  obtain ⟨M₀, hM₀, hv⟩ := hbent R ⟨hR0, hR.2.trans (min_le_left _ _)⟩ n
  set K := τ '' (univ ×ˢ Metric.closedBall (0 : ℂ) ρ)
  set F := BordismFigure.map Sg.carry
      (({z ∈ T.figure.1 | z.1 ∉ K}, T.figure.2) : BordismFigure C W.carrier) ⊔
    (pushPoint (tubePlace Sg) '' arcPoints R ρ A, ∅) with hF
  -- what is left avoids the lower half of the tube
  have hsmall : ∀ a : ℝ, |a| ≤ max (δ / 16) w → |a| < 3 / 5 * R := fun a ha =>
    ha.trans_lt (max_lt hδR hwR)
  have havoid : ∀ u a b : ℝ, u ∈ Icc π (2 * π) → |a| ≤ max (δ / 16) w →
      |b| ≤ max (δ / 16) w →
      (∀ z ∈ F.1, z.1 ≠ Sg.newTube (Circle.exp u, ⟨a, b⟩)) ∧
      ∀ z ∈ F.2, ∀ q, z.1 q ≠ Sg.newTube (Circle.exp u, ⟨a, b⟩) := by
    intro u a b _ ha hb
    have hn : ‖(⟨a, b⟩ : ℂ)‖ ≤ ρ := (Complex.norm_le_abs_re_add_abs_im _).trans
      (by linarith [hsmall a ha, hsmall b hb])
    have hout : ∀ y ∉ K, Sg.carry y ≠ Sg.newTube (Circle.exp u, ⟨a, b⟩) := fun y hy =>
      carry_ne_newTube Sg he.injective hρ hy hn
    refine ⟨?_, ?_⟩
    · rintro z (⟨z₀, ⟨-, h⟩, rfl⟩ | ⟨p, ⟨x, -, -, -, -, -, -, rfl⟩, rfl⟩)
      · exact hout _ h
      · intro h
        obtain ⟨-, h2⟩ := (tubePlace_eq_iff Sg (p' := (u, a, b))).1 h
        have h3 : -‖(⟨x, bendHeight R x⟩ : ℂ)‖ = a := congrArg Prod.fst h2
        linarith [hsmall a ha, le_norm_bendLine hR0 x, neg_abs_le a]
    · rintro z (⟨z₀, h, rfl⟩ | h) q
      · exact hout _ (hcoupons z₀ h q)
      · exact h.elim
  have hpair : ∀ j, ∃ M : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := S) Sg.manifold,
      M.figure = F ⊔ lowerFigure Sg R (e j) (TensorCat.ribbonScalarDim k θ (U j)) s δ w top bot ∧
      fillingVector Z.map Z.unit
          (⟨Sg.manifold, M₀ (g j), n⟩ : DecoratedCobordism DecoratedSurface.empty S) =
        TensorCat.ribbonScalarDim k θ (U j) • fillingVector Z.map Z.unit
          (⟨Sg.manifold, M, n⟩ : DecoratedCobordism DecoratedSurface.empty S) := fun j => by
    have := hU j
    exact exists_lowerPair hθ hD Z Sg hR0 (e j) (TensorCat.ribbonScalarDim_ne_zero k θ (U j))
      hs hs1 hδ hw htop hbot hbot' F havoid n (M₀ (g j)) (by rw [hM₀, g.symm_apply_apply])
  choose M hM hMv using hpair
  refine ⟨M, hM, hv.trans (congrArg (D⁻¹ • ·) ?_)⟩
  refine (g.sum_comp _).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [hMv j, smul_smul, sq, TensorCat.ribbonScalarDim_eq_of_iso k θ (er j).some,
    TensorCat.ribbonScalarDim_eq_of_iso k θ (e j)]
  exact congrArg (· • _) (congrArg (· * _)
    (congrArg (TensorCat.endScalar k) (TensorCat.ribbonDim_rightDual hθ.1.2 (U (bar j)))).symm)

end DefectTQFT.FRS

end
