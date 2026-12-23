/-
Shapes determine the holonomy of their developing map.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.GaussianHolonomy
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.Local
import Canon.Lemmas.Links3.ThreeDIndex.IdealShapes

/-!
# The developing map of shapes has one holonomy

A developing map may be read on any lifts of the tetrahedra.  On the same lifts, two developing
maps of the same shapes differ by one Möbius transformation, as this holds for the two tetrahedra
at each face.  So their holonomies are conjugate, as the loops through the faces generate the
fundamental group.

## Main results

* `ComplementaryLemmas.DevelopingHolonomy.exists_positions`: any lifts will do.
* `ComplementaryLemmas.DevelopingHolonomy.conj`: conjugates of a holonomy are holonomies.
* `ComplementaryLemmas.DevelopingHolonomy.exists_eq_conj`: two holonomies of the same shapes are conjugate.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra Hyperbolic
open scoped MatrixGroups

namespace ComplementaryLemmas.DevelopingHolonomy

attribute [local instance] sphereMoebiusAction

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {x₀ : M} {z : T.Tet → ℂ}
  {ρ ρ' : FundamentalGroup M x₀ →* PSL(2, ℂ)}

/-- Other paths to the centres change the loop through a face by the loops between them. -/
theorem crossingLoop_eq (γ γ' : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (f : T.Face) :
    T.crossingLoop γ f =
      FundamentalGroup.fromPath ((γ' (T.side (f, true)).1).trans (γ (T.side (f, true)).1).symm) *
        T.crossingLoop γ' f *
        (FundamentalGroup.fromPath
          ((γ' (T.side (f, false)).1).trans (γ (T.side (f, false)).1).symm))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  have key {a b : M} (A A' : Path.Homotopic.Quotient x₀ a) (B B' : Path.Homotopic.Quotient x₀ b)
      (c : Path.Homotopic.Quotient a b) : (A'.trans A.symm).trans ((A.trans c).trans B.symm) =
        ((A'.trans c).trans B'.symm).trans (B'.trans B.symm) := by
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc A.symm, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc B'.symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  exact key _ _ _ _ _

/-- **Any lifts will do**: with each choice of paths to the centres, the tetrahedra have positions
that fit together across the faces. -/
theorem exists_positions (h : T.HasDevelopingHolonomy z ρ)
    (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) :
    ∃ g : T.Tet → PSL(2, ℂ), ∀ f, ∀ b ≠ (T.side (f, false)).2,
      (ρ (T.crossingLoop γ f) * g (T.side (f, false)).1) •
          idealVertices (z (T.side (f, false)).1) b =
        g (T.side (f, true)).1 • idealVertices (z (T.side (f, true)).1) (T.perm f b) := by
  obtain ⟨-, γ', g, hg⟩ := h
  refine ⟨fun t => ρ (FundamentalGroup.fromPath ((γ' t).trans (γ t).symm)) * (g t : PSL(2, ℂ)),
    fun f b hb => ?_⟩
  obtain ⟨A, hA, hv⟩ := hg f
  rw [crossingLoop_eq γ γ' f, map_mul, map_mul, map_inv, ← hA]
  have e := hv b hb
  change ((A : PSL(2, ℂ)) * (g (T.side (f, false)).1 : PSL(2, ℂ))) •
      idealVertices (z (T.side (f, false)).1) b = (g (T.side (f, true)).1 : PSL(2, ℂ)) •
      idealVertices (z (T.side (f, true)).1) (T.perm f b) at e
  rw [mul_assoc, inv_mul_cancel_left, mul_assoc, mul_smul, e, ← mul_smul]

/-- **Conjugates of a holonomy** of the developing map are holonomies. -/
theorem conj (h : T.HasDevelopingHolonomy z ρ) (C : PSL(2, ℂ)) :
    T.HasDevelopingHolonomy z ((MulAut.conj C).toMonoidHom.comp ρ) := by
  obtain ⟨hz, γ, g, hg⟩ := h
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective C
  refine ⟨hz, γ, fun t => c * g t, fun f => ?_⟩
  obtain ⟨A, hA, hv⟩ := hg f
  refine ⟨c * A * c⁻¹, ?_, fun b hb => ?_⟩
  · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← hA,
      ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
  · rw [show c * A * c⁻¹ * (c * g (T.side (f, false)).1) = c * (A * g (T.side (f, false)).1) by
      group, moebiusAtInfinity_mul, moebiusAtInfinity_mul c (g _), hv b hb]

/-- **Shapes determine their holonomy up to conjugation.** -/
theorem exists_eq_conj (h : T.HasDevelopingHolonomy z ρ) (h' : T.HasDevelopingHolonomy z ρ') :
    ∃ C : PSL(2, ℂ), ρ' = (MulAut.conj C).toMonoidHom.comp ρ := by
  obtain ⟨hz, γ, -, -⟩ := id h
  obtain ⟨g, hg⟩ := exists_positions h γ
  obtain ⟨g', hg'⟩ := exists_positions h' γ
  obtain ⟨t₀, -, -⟩ := T.exists_tetMap x₀
  have key := FundamentalShadowLink.IsOctahedralSplitting.exists_conj_mem (ρ.prod ρ')
    ((MonoidHom.id PSL(2, ℂ)).prod (MonoidHom.id PSL(2, ℂ))).range γ
    closure_range_crossingLoop (eqvGen_face γ) (fun t => (g t, g' t))
    (fun f => ⟨_, ⟨(g (T.side (f, true)).1)⁻¹ * (ρ (T.crossingLoop γ f) *
      g (T.side (f, false)).1), rfl⟩, Prod.ext (mul_inv_cancel_left _ _).symm ?_⟩) t₀
  · refine ⟨g' t₀ * (g t₀)⁻¹, MonoidHom.ext fun x => ?_⟩
    obtain ⟨n, hn⟩ := key x
    have h1 : n = (g t₀)⁻¹ * ρ x * g t₀ := congrArg Prod.fst hn
    have h2 : n = (g' t₀)⁻¹ * ρ' x * g' t₀ := congrArg Prod.snd hn
    have h3 : ρ' x = g' t₀ * n * (g' t₀)⁻¹ := by rw [h2]; group
    rw [h3, h1]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  · refine eq_of_smul_eq (a := fun i => idealVertices (z (T.side (f, false)).1)
      ((T.side (f, false)).2.succAbove i)) ((Published3.IdealShapes.injective_idealVertices
        (hz _)).comp Fin.succAbove_right_injective) fun i => ?_
    have hb := Fin.succAbove_ne (T.side (f, false)).2 i
    change (ρ' (T.crossingLoop γ f) * g' (T.side (f, false)).1) • _ =
      (g' (T.side (f, true)).1 * ((g (T.side (f, true)).1)⁻¹ * (ρ (T.crossingLoop γ f) *
        g (T.side (f, false)).1))) • _
    rw [hg' f _ hb, mul_smul, mul_smul, hg f _ hb, inv_smul_smul]

end ComplementaryLemmas.DevelopingHolonomy

end
