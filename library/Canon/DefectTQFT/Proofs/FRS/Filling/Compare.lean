/-
Comparison of fillings of a double which carry the same network.
-/
import Canon.DefectTQFT.Proofs.FRS.Transport.Cobordism
import Canon.Lemmas.DefectTQFT.Collar.Diffeomorphic
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Basic
import Canon.Lemmas.DefectTQFT.Manifold.RegionLift
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Fillings carrying the same network

The connecting manifold of a double is unique: two of them are diffeomorphic compatibly with their
embeddings in `X × ℝ`, hence with their ends.  So two fillings which carry one network, or two
networks which differ by a diffeomorphism of `X × ℝ` fixed on the double, have the same vector.

## Main results

* `DefectTQFT.FRS.Double.IsConnectingManifold.exists_diffeomorph`: uniqueness.
* `DefectTQFT.FRS.IsCarried.fillingVector_eq`: one network, one vector.
* `DefectTQFT.FRS.IsCarried.of_movePoint`: moving a carried network by a diffeomorphism.
-/

open CategoryTheory MonoidalCategory Set DGGPR Manifold
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C]

namespace Double.IsConnectingManifold

variable {A : C} [MonObj A] {X : WorldSheet k A} {D : Double X}
  {W W' : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {e : W.carrier → X.carrier × ℝ} {e' : W'.carrier → X.carrier × ℝ}

omit [RightRigidCategory C] in
/-- The differential of the embedding is bijective. -/
theorem bijective_mfderiv (he : D.IsConnectingManifold W e) (z : W.carrier) :
    Function.Bijective (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z) := by
  obtain ⟨A, hA, -⟩ := he.preserves z
  exact (funext hA : ⇑A = _) ▸ A.bijective

omit [RightRigidCategory C] in
/-- The connecting manifold is unique up to a diffeomorphism compatible with the embeddings. -/
theorem exists_diffeomorph (he : D.IsConnectingManifold W e)
    (he' : D.IsConnectingManifold W' e') :
    ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier,
      W.orientation.Preserves W'.orientation ψ ∧ (∀ z, e' (ψ z) = e z) ∧
        ∀ s, ψ (W.outEnd s) = W'.outEnd s := by
  obtain ⟨ψ, hψ⟩ := Manifold.exists_diffeomorph_comp_eq he.contMDiff he.injective
    (fun z => (he.bijective_mfderiv z).injective) he'.contMDiff he'.injective
    (fun z => (he'.bijective_mfderiv z).injective)
    (Diffeomorph.refl ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ) ∞)
    (by rw [Diffeomorph.coe_refl, image_id, he.range_eq, he'.range_eq])
  refine ⟨ψ, fun z => ?_, hψ, fun s => he'.injective ?_⟩
  · have hs : e' ∘ ψ = e := funext hψ
    have hp : W.orientation.PreservesAt (X.orientation.prod realLine) (e' ∘ ψ) z := by
      rw [hs]; exact he.preserves z
    refine (W.orientation.preservesAt_or_neg W'.orientation
      (ψ.mfderivToContinuousLinearEquiv (by simp) z).bijective).resolve_right fun hneg => ?_
    exact hp.not_neg ((Orientation.preservesAt_neg_neg_iff.2 (he'.preserves (ψ z))).comp hneg
      (he'.contMDiff.mdifferentiableAt (by simp)) (ψ.mdifferentiable (by simp) z))
  · rw [hψ, he.outEnd, he'.outEnd]
    rfl

end Double.IsConnectingManifold

variable {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {M M' : DecoratedCobordism DecoratedSurface.empty D.surface} {N N' : Network X}

/-- Fillings which carry the same figures are diffeomorphic. -/
theorem IsCarried.isDiffeomorphic (h : IsCarried D N M) (h' : IsCarried D N M') :
    M.IsDiffeomorphic M' := by
  obtain ⟨hw, e, he, h1, h2⟩ := h
  obtain ⟨hw', e', he', h1', h2'⟩ := h'
  obtain ⟨ψ, hψ, hψe, hout⟩ := he.exists_diffeomorph he'
  refine DefectTQFT.isDiffeomorphic_of_ends ψ hψ (fun x => isEmptyElim x) hout ?_
    (hw.trans hw'.symm)
  have hchain : ∀ (z : M.toBordismB.carrier) (v : TangentSpace (𝓡∂ (2 + 1)) z),
      mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e' (ψ z)
        (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ z v) =
      mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z v := fun z v => by
    rw [show e = e' ∘ ψ from (funext hψe).symm, mfderiv_comp z
      (he'.contMDiff.mdifferentiableAt (by simp)) (ψ.mdifferentiable (by simp) z)]
    rfl
  refine Prod.ext ?_ ?_
  · refine Function.Injective.image_injective ?_ ((?_ : _ = _).trans (h1.trans h1'.symm))
    · rintro ⟨z, a, b, c⟩ ⟨z', a', b', c'⟩ hzz
      have hz : z = z' := he'.injective (congrArg Sigma.fst hzz)
      subst hz
      have hp := eq_of_heq (Sigma.mk.inj_iff.1 hzz).2
      simp only [Prod.mk.injEq] at hp
      rw [(he'.bijective_mfderiv z).injective hp.1, (he'.bijective_mfderiv z).injective hp.2.1,
        hp.2.2]
    · simp only [BordismFigure.map, image_image]
      exact image_congr fun z _ =>
        Network.figurePoint_ext (hψe z.1) (hchain z.1 z.2.1) (hchain z.1 z.2.2.1)
  · refine Function.Injective.image_injective ?_ ((?_ : _ = _).trans (h2.trans h2'.symm))
    · rintro ⟨a, b⟩ ⟨a', b'⟩ hab
      obtain ⟨h₁, h₂⟩ := Prod.mk.injEq _ _ _ _ ▸ hab
      exact Prod.ext (he'.injective.comp_left h₁) h₂
    · simp only [BordismFigure.map, image_image]
      exact image_congr fun w _ => Prod.ext (funext fun q => hψe (w.1 q)) rfl

/-- A filling carrying `N`, read through a diffeomorphism of `X × ℝ` which keeps the region,
fixes the double and moves the figures of `N` onto those of `N'`, carries `N'`. -/
theorem IsCarried.of_movePoint (h : IsCarried D N M)
    (Φ : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X.carrier × ℝ))
    (hΦ : (X.orientation.prod realLine).Preserves (X.orientation.prod realLine) Φ)
    (hregion : Φ '' {p | p.2 ^ 2 ≤ D.height p.1} = {p | p.2 ^ 2 ≤ D.height p.1})
    (hfix : ∀ s, Φ (D.incl s) = D.incl s)
    (hstrand : movePoint Φ '' N.strandFigure D.height = N'.strandFigure D.height)
    (hcoupon : (fun w => (Φ ∘ w.1, w.2)) '' N.couponFigure = N'.couponFigure) :
    IsCarried D N' M := by
  obtain ⟨hw, e, he, h1, h2⟩ := h
  refine ⟨hw, Φ ∘ e, ⟨Φ.contMDiff.comp he.contMDiff, Φ.injective.comp he.injective,
    fun z => (hΦ (e z)).comp (he.preserves z) (Φ.mdifferentiable (by simp) _)
      (he.contMDiff.mdifferentiableAt (by simp)), ?_, fun s => ?_⟩, ?_, ?_⟩
  · rw [range_comp, he.range_eq, hregion]
  · show Φ (e (M.toBordismB.outEnd s)) = _
    rw [he.outEnd, hfix]
  · rw [← hstrand, ← h1, image_image]
    refine image_congr fun z _ => Network.figurePoint_ext rfl ?_ ?_ <;>
      (rw [mfderiv_comp z.1 (Φ.mdifferentiable (by simp) _)
        (he.contMDiff.mdifferentiableAt (by simp))]; rfl)
  · rw [← hcoupon, ← h2, image_image]
    rfl

end

section Vector

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {M M' : DecoratedCobordism DecoratedSurface.empty D.surface} {N N' : Network X}

/-- Two fillings which carry one network have one vector. -/
theorem IsCarried.fillingVector_eq (h : IsCarried D N M) (h' : IsCarried D N M') :
    fillingVector Z.map Z.unit M = fillingVector Z.map Z.unit M' := by
  exact congrArg (fun m => (Z.unit.hom ≫ m).hom (1 : k))
    (Z.isGraphTQFT.1.map_congr M M' (h.isDiffeomorphic h'))

/-- Two networks which differ by a diffeomorphism of `X × ℝ` which keeps the region and fixes the
double give one vector. -/
theorem IsCarried.fillingVector_eq_of_movePoint (h : IsCarried D N M) (h' : IsCarried D N' M')
    (Φ : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X.carrier × ℝ))
    (hΦ : (X.orientation.prod realLine).Preserves (X.orientation.prod realLine) Φ)
    (hregion : Φ '' {p | p.2 ^ 2 ≤ D.height p.1} = {p | p.2 ^ 2 ≤ D.height p.1})
    (hfix : ∀ s, Φ (D.incl s) = D.incl s)
    (hstrand : movePoint Φ '' N.strandFigure D.height = N'.strandFigure D.height)
    (hcoupon : (fun w => (Φ ∘ w.1, w.2)) '' N.couponFigure = N'.couponFigure) :
    fillingVector Z.map Z.unit M = fillingVector Z.map Z.unit M' :=
  (h.of_movePoint Φ hΦ hregion hfix hstrand hcoupon).fillingVector_eq Z h'

end Vector

end DefectTQFT.FRS

end
