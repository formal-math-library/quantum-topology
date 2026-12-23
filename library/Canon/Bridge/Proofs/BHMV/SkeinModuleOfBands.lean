/-
From skein modules of bands to skein modules of curves with vector fields, on compact manifolds.
-/
import Canon.Bridge.Proofs.Skein.InteriorClass
import Canon.Bridge.Proofs.Skein.SkeinEquiv
import Canon.Bridge.Proofs.Skein.Transfer

/-!
# Cores and widths on skein modules

On an oriented three-manifold, possibly with boundary, a link of bands has cores and widths, whose
isotopy class does not depend on the bands.  If skein triples and trivial unions come from the
relations of the other part of the library, this gives a linear map of skein modules, which is carried along
an orientation preserving diffeomorphism to any other model.

## Main results

* `Skein.OtherBridge.exists_hom_of_inverse`: the linear map.
* `Skein.OtherBridge.exists_hom_diffeomorph_of_inverse`: the map to a diffeomorphic manifold.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Cores and widths on skein modules**, given that the relations come from the other
part of the library's. -/
theorem exists_hom_of_inverse (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    (R : Type*) [CommRing R] (A : Rˣ)
    (hinvTriple : ∀ K K₀ K₁ : FramedLink I M, IsSkeinTriple o K K₀ K₁ →
      ∃ L LA LB : Canon.FramedLink I M, Canon.Skein.IsKauffmanTriple o.toOther L LA LB ∧
        (IsInterior L ∧ IsInterior LA ∧ IsInterior LB) ∧
        linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) K ∧
        linkClass LA = Quotient.mk (FramedLink.isotopySetoid I M) K₀ ∧
        linkClass LB = Quotient.mk (FramedLink.isotopySetoid I M) K₁)
    (hinvUnion : ∀ K K' : FramedLink I M, IsTrivialUnion o K K' →
      ∃ L L' : Canon.FramedLink I M, Canon.Skein.IsTrivialCircleExtension o.toOther L L' ∧
        (IsInterior L ∧ IsInterior L') ∧
        linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) K ∧
        linkClass L' = Quotient.mk (FramedLink.isotopySetoid I M) K') :
    ∃ G : SkeinModule o R A →ₗ[R] Canon.SkeinModule o.toOther R A,
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b) (K : FramedLink I M),
        (K : Set M) = bandSet b →
        G (SkeinModule.mk o R A K) = Canon.SkeinModule.mk o.toOther R A
          (bandLink hb.isBandGerm) := by
  let c : LinkClass I M → Canon.SkeinModule o.toOther R A := fun k =>
    Submodule.Quotient.mk (Finsupp.single (otherClass o.toOther hE k) 1)
  let f : (LinkClass I M →₀ R) →ₗ[R] Canon.SkeinModule o.toOther R A :=
    Finsupp.linearCombination R c
  have hc : ∀ {L : Canon.FramedLink I M} {K : FramedLink I M}, IsInterior L →
      linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) K →
      c (Quotient.mk (FramedLink.isotopySetoid I M) K) =
        Canon.SkeinModule.mk o.toOther R A L := by
    intro L K hL h
    rw [← h]
    show Submodule.Quotient.mk (Finsupp.single (otherClass o.toOther hE (linkClass L)) 1) = _
    rw [otherClass_linkClass_of_isInterior o.toOther hE hL]
    rfl
  have hf : ∀ k : LinkClass I M, f (Finsupp.single k 1) = c k := fun k => by
    simp [f]
  have hker : skeinSubmodule o R A ≤ LinearMap.ker f := by
    refine Submodule.span_le.2 ?_
    rintro x (⟨K, K₀, K₁, h, rfl⟩ | ⟨K, K', h, rfl⟩)
    · obtain ⟨L, LA, LB, hL, ⟨hi, hiA, hiB⟩, e, e₀, e₁⟩ := hinvTriple K K₀ K₁ h
      show f (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) K) 1 -
        (A : R) • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) K₀) 1 -
        (↑A⁻¹ : R) • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) K₁) 1) = 0
      erw [map_sub, map_sub, map_smul, map_smul, hf, hf, hf, hc hi e, hc hiA e₀, hc hiB e₁]
      rw [Canon.SkeinModule.mk_kauffmanTriple hL]
      abel
    · obtain ⟨L, L', hL, ⟨hi, hi'⟩, e, e'⟩ := hinvUnion K K' h
      show f (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) K') 1 +
        ((A : R) * (A : R) + (↑A⁻¹ : R) * (↑A⁻¹ : R)) •
          Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) K) 1) = 0
      erw [map_add, map_smul, hf, hf, hc hi e, hc hi' e']
      rw [Canon.SkeinModule.mk_trivialCircleExtension hL, neg_smul, sq, sq]
      abel
  refine ⟨(skeinSubmodule o R A).liftQ f hker, fun n b hb K hK => ?_⟩
  refine (hf _).trans ?_
  show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [otherClass_mk o.toOther hE hb K hK]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- An immersion carries the link along a germ to the link along the image of the germ. -/
theorem map_bandLink {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b)
    {f : M → N} (hf : ContMDiff I J ∞ f) (hi : Injective f)
    (hd : ∀ x, Injective (mfderiv I J f x)) (hfb : IsBandGerm J fun i => f ∘ b i) :
    (bandLink hb).map hf hi hd = bandLink hfb := by
  have key : (fun i t => tangentMap I J f ((bandLink hb).band i t)) =
      (bandLink hfb).band := by
    funext i t
    exact (congrFun (tangentMap_comp (hf.mdifferentiable (by simp))
      ((hb.1 i).mdifferentiable (by simp))) _).symm
  show (⟨n, fun i t => tangentMap I J f ((bandLink hb).band i t), _⟩ : Canon.FramedLink J N) = _
  congr

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- A diffeomorphism carries germs of bands to germs of bands. -/
theorem isBandGerm_comp_diffeomorph {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b) (Φ : M ≃ₘ^∞⟮I, J⟯ N) :
    IsBandGerm J fun i => Φ ∘ b i :=
  ⟨fun i => Φ.contMDiff.comp (hb.1 i), fun i s t => congrArg Φ (hb.2.1 i s t),
    fun i s => by
      rw [mfderiv_comp _ (Φ.mdifferentiable (by simp) _) ((hb.1 i).mdifferentiableAt (by simp))]
      exact (Φ.mfderivToContinuousLinearEquiv (by simp) _).injective.comp (hb.2.2.1 i s),
    fun i j s s' h => hb.2.2.2.1 i j s s' (Φ.injective h),
    fun i s => ((Φ.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1 (hb.2.2.2.2 i s)⟩

/-- **Cores and widths, seen in a diffeomorphic manifold.** -/
theorem exists_hom_diffeomorph_of_inverse (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ)
    (hinvTriple : ∀ K K₀ K₁ : FramedLink I M, IsSkeinTriple o K K₀ K₁ →
      ∃ L LA LB : Canon.FramedLink I M, Canon.Skein.IsKauffmanTriple o.toOther L LA LB ∧
        (IsInterior L ∧ IsInterior LA ∧ IsInterior LB) ∧
        linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) K ∧
        linkClass LA = Quotient.mk (FramedLink.isotopySetoid I M) K₀ ∧
        linkClass LB = Quotient.mk (FramedLink.isotopySetoid I M) K₁)
    (hinvUnion : ∀ K K' : FramedLink I M, IsTrivialUnion o K K' →
      ∃ L L' : Canon.FramedLink I M, Canon.Skein.IsTrivialCircleExtension o.toOther L L' ∧
        (IsInterior L ∧ IsInterior L') ∧
        linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) K ∧
        linkClass L' = Quotient.mk (FramedLink.isotopySetoid I M) K')
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] {o' : Canon.ManifoldOrientation J N}
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) (hΦ : Canon.IsOrientationPreserving o.toOther o' Φ) :
    ∃ G : SkeinModule o R A →ₗ[R] Canon.SkeinModule o' R A,
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b) (K : FramedLink I M),
        (K : Set M) = bandSet b →
        G (SkeinModule.mk o R A K) = Canon.SkeinModule.mk o' R A
          (bandLink (isBandGerm_comp_diffeomorph hb.isBandGerm Φ)) := by
  obtain ⟨G, hG⟩ := exists_hom_of_inverse o hE R A hinvTriple hinvUnion
  refine ⟨(Canon.SkeinModule.map R A Φ.contMDiff Φ.injective hΦ).comp G, fun n b hb K hK => ?_⟩
  rw [LinearMap.comp_apply, hG n b hb K hK, Canon.SkeinModule.map_mk]
  exact congrArg _ (map_bandLink hb.isBandGerm Φ.contMDiff Φ.injective _
    (isBandGerm_comp_diffeomorph hb.isBandGerm Φ))

end Skein.OtherBridge

end
