/-
Two unit balls are diffeomorphic decorated cobordisms.
-/
import Canon.Lemmas.CGP.SpaceModel
import Canon.Lemmas.CGP.UnitBall.ClassUnique

/-!
# Uniqueness of the unit ball

The maps to space of two unit balls have the same image and are radial near the sphere, so the
diffeomorphism which commutes with them (`CGP.exists_isBordismEquiv_of_isSpaceModel`) carries the
graph to the graph.  It carries the class to a class for which the colour of the ribbon is
compatible, which is the class of the ball.

## Main results

* `CGP.DecoratedCobordism.IsUnitBall.isDiffeomorphic`: two unit balls are diffeomorphic.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set Filter

noncomputable section

namespace CGP

namespace DecoratedCobordism

variable {r : ℕ} [NeZero r] {M M' : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)}

/-- **Uniqueness of the unit ball.**  Two unit balls are diffeomorphic decorated cobordisms. -/
theorem IsUnitBall.isDiffeomorphic (h : M.IsUnitBall) (h' : M'.IsUnitBall) :
    M.IsDiffeomorphic M' := by
  have hM := h
  obtain ⟨ι, hι, ⟨ε, hε, hcol⟩, hfig, hw⟩ := h
  obtain ⟨ι', hι', ⟨ε', hε', hcol'⟩, hfig', hw'⟩ := h'
  obtain ⟨ψ, hψ, hψι⟩ := exists_isBordismEquiv_of_isSpaceModel hι hι' (lt_min hε hε')
    (fun p _ => isEmptyElim p.2)
    (fun p hp => (hcol p.1 (hp.trans_le (min_le_left _ _)) p.2).trans
      (hcol' p.1 (hp.trans_le (min_le_right _ _)) p.2).symm)
  have hsame : (M.graph.figure.map ψ).IsSame M'.graph.figure :=
    .of_eq (ManifoldFigure.map_eq_of_image_eq hι' (ψ.mdifferentiable (by simp)) hψι
      (hfig.trans hfig'.symm))
  -- the classes
  obtain ⟨-, hsupp, ℓ, f, K, hℓ, -, -, hdisc⟩ :=
    exists_retraction_of_isSpaceModel hι hε hcol hfig
  obtain ⟨hpos', hsupp', ℓ', f', K', hℓ', hK0', hK1', hdisc'⟩ :=
    exists_retraction_of_isSpaceModel hι' hε' hcol' hfig'
  let Q : C(↥(M.graph.support)ᶜ, ↥(M'.graph.support)ᶜ) :=
    ⟨fun q => ⟨ψ q, fun hq => q.2 ((hsupp _).2 (hψι q ▸ (hsupp' _).1 hq))⟩,
      (ψ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hQ : MapsTo Q M.graph.basePoints M'.graph.basePoints := by
    rintro q (⟨y, hy, hyq⟩ | ⟨y, hy, hyq⟩)
    · exact isEmptyElim y
    · exact Or.inr ⟨y, hy, (hψ.apply_outEnd y).symm.trans (congrArg ψ hyq)⟩
  have hℓQ : ∀ q, ℓ' (Q q) = ℓ q := fun q => Subtype.ext <| by
    have e : ι' (Q q : M'.toBordismB.carrier) = ι q := hψι q
    rw [hℓ, hℓ', e]
  refine ⟨ψ, hψ, hsame, ⟨Q, hQ, fun _ => rfl, ?_⟩, hw.trans hw'.symm⟩
  refine hM.cohomologyClass_eq _ fun ρ => ?_
  obtain ⟨hn, p, u, v, y, γ, h1, h2, h3, -⟩ := M.compatible ρ
  refine ⟨hn, p, u, v, y, γ, h1, h2, h3, ?_⟩
  obtain ⟨hn', p', u', v', y', γ', h1', h2', h3', hdeg⟩ := M'.compatible ⟨0, hpos'⟩
  obtain ⟨hcolρ, hwind⟩ := hdisc ρ
  obtain ⟨hcolρ', hwind'⟩ := hdisc' ⟨0, hpos'⟩
  rw [hcolρ', hasDegree_typicalModule_iff] at hdeg
  rw [hcolρ, hasDegree_typicalModule_iff, ← hdeg, neg_inj]
  -- both loops are carried to the circle, where they wind once
  have hret : ∀ {x : ↥(M'.graph.support)ᶜ} (δ : Path x x),
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) M'.graph.basePoints δ
          M'.cohomologyClass =
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
          ((δ.map ℓ'.continuous).map f'.continuous) M'.cohomologyClass := fun δ =>
    relativeCohomology.evalLoop_eq_of_freeHomotopy _
      ⟨fun q => K' (q.1, δ q.2), K'.continuous.comp (continuous_fst.prodMk
        (δ.continuous.comp continuous_snd))⟩
      (fun t => by
        show K' (t, δ 0) = K' (t, δ 1)
        rw [δ.source, δ.target])
      _ _ (fun s => (hK0' (δ s)).symm) (fun s => (hK1' (δ s)).symm) _
  rw [relativeCohomology.evalLoop_map Q hQ, hret, hret γ']
  refine puncturedDisc.evalLoop_map_circle_eq_of_winding_eq _ f' _ _ ?_ _
  refine Eq.trans ?_ ((hwind hn p u v y γ h1 h2 h3).trans
    (hwind' hn' p' u' v' y' γ' h1' h2' h3').symm)
  have e : ∀ {a b : Circle} (α : Path a a) (β : Path b b), (∀ t, α t = β t) →
      Circle.fundamentalGroupEquiv a (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α)) =
        Circle.fundamentalGroupEquiv b
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β)) := by
    intro a b α β hαβ
    obtain rfl : a = b := α.source.symm.trans ((hαβ 0).trans β.source)
    rw [Path.ext (funext hαβ)]
  exact e _ _ fun t => hℓQ (γ t)

end DecoratedCobordism

end CGP
