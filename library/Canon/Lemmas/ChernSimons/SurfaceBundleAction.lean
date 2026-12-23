/-
The bundles of classical Chern–Simons theory over a surface are the free actions with the surface
as quotient.
-/
import Canon.ChernSimons.Classical.SurfaceBundle
import Canon.Lemmas.Gauge.FreeAction
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Bundles over surfaces as free actions

## Main results

* `ChernSimons.SurfaceBundle.exists_diffeomorph_iff`: a smooth map from a manifold with a smooth
  right action of the group to a closed oriented surface is a bundle exactly when it is a submersion
  onto the surface whose fibres are free orbits.
-/

open Bundle MulOpposite Function
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [FiniteDimensional ℝ EQ]
  {HQ : Type} [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ} [IQ.Boundaryless]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q]
  [MulAction Gᵐᵒᵖ Q] [ContinuousSMul Gᵐᵒᵖ Q] {S : BordismB.ClosedOrientedManifold 2}
  {f : Q → S.carrier}

/-- Let the Lie group `G` act smoothly on the right of a manifold `Q`.  A smooth map from `Q` to a
closed oriented surface is a `G`-bundle over the surface exactly when it is a submersion onto the
surface whose fibres are free orbits. -/
theorem exists_diffeomorph_iff
    (hs : ContMDiff (IQ.prod I) IQ ∞ fun x : Q × G => op x.2 • x.1)
    (hf : ContMDiff IQ (𝓡 2) ∞ f) :
    (∃ (P : SurfaceBundle I G) (b : S.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ P.surface.carrier)
      (e : Q ≃ₘ⟮IQ, P.IQ⟯ P.bundle.E), S.orientation.Preserves P.surface.orientation b ∧
        ∀ q, P.bundle.proj (e q) = b (f q) ∧ ∀ g : G, e (op g • q) = op g • e q) ↔
      Surjective f ∧ (∀ q, Surjective (mfderiv IQ (𝓡 2) f q)) ∧
        ∀ p q, f p = f q ↔ ∃! g : G, op g • p = q := by
  refine ⟨fun ⟨P, b, e, _, h⟩ => ?_, fun ⟨hsurj, hsub, horb⟩ => ?_⟩
  · have hb (q : Q) : b (f q) = P.bundle.proj (e q) := (h q).1.symm
    refine ⟨fun x => ?_, fun q v => ?_, fun p q => ?_⟩
    · obtain ⟨p, hp⟩ := P.bundle.surjective_proj (b x)
      obtain ⟨q, rfl⟩ := e.surjective p
      exact ⟨q, b.injective ((hb q).trans hp)⟩
    · have hq (w : EQ) := (mfderiv_comp_apply (I' := 𝓡 2) (I'' := 𝓡 2) (g := b) (f := f) q
        (b.contMDiff.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)) w).symm.trans
        ((congrArg (fun F : Q → P.surface.carrier => (mfderiv IQ (𝓡 2) F q w :
          EuclideanSpace ℝ (Fin 2))) (funext hb : b ∘ f = P.bundle.proj ∘ e)).trans
        (mfderiv_comp_apply (I' := P.IQ) (I'' := 𝓡 2) (g := P.bundle.proj) (f := e) q
          (P.isSmooth.contMDiff_proj.mdifferentiableAt (by simp))
          (e.contMDiff.mdifferentiableAt (by simp)) w))
      let B := b.mfderivToContinuousLinearEquiv (by simp) (f q)
      let A := e.mfderivToContinuousLinearEquiv (by simp) q
      obtain ⟨u, hu⟩ := P.isSmooth.surjective_mfderiv_proj (e q) (B v)
      refine ⟨A.symm u, B.injective ((hq _).trans (Eq.trans ?_ hu))⟩
      exact congrArg (mfderiv P.IQ (𝓡 2) P.bundle.proj (e q)) (A.apply_symm_apply u)
    · have hpq : f p = f q ↔ P.bundle.proj (e p) = P.bundle.proj (e q) := by
        rw [← hb, ← hb]
        exact b.injective.eq_iff.symm
      refine hpq.trans (P.bundle.proj_eq_iff_existsUnique.trans (existsUnique_congr fun g => ?_))
      rw [← (h p).2]
      exact e.injective.eq_iff
  · have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S.carrier
    obtain ⟨h, h', hP⟩ := (PrincipalBundle.exists_isSmooth_iff hs).2 ⟨hf, hsurj, hsub, horb⟩
    exact ⟨{ surface := S, EQ := EQ, HQ := HQ, IQ := IQ, bundle := PrincipalBundle.mk Q f h h'
             isSmooth := hP }, Diffeomorph.refl (𝓡 2) _ ∞, Diffeomorph.refl IQ Q ∞,
      Manifold.Orientation.Preserves.id _, fun q => ⟨rfl, fun g => rfl⟩⟩

end ChernSimons.SurfaceBundle
