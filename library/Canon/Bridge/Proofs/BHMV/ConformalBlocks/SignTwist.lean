/-
Passing between the parameters `A` and `-A` in the handlebody pairings.
-/
import Canon.Bridge.Proofs.BHMV.EmbeddedDomain
import Canon.Other.Proofs.Lemmas.Skein.Spin.EmbeddingSign
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.RealValues

/-!
# The handlebody pairings at opposite parameters

A flip sign of the links of space identifies the skein modules at `A` and at `-A`, compatibly with
the pairing of every embedded manifold.

## Main results

* `Canon.Skein.IsFlipSign.exists_negHom`: the change of parameter;
* `Canon.Skein.IsFlipSign.mem_pairingRadical_negHom`: it carries the radicals into each other.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M} {ε : FramedLink I M → ℤˣ}
  {R : Type*} [CommRing R]

/-- A flip sign that trivial circles keep turns skeins at one parameter into skeins at the
opposite one. -/
theorem Skein.IsFlipSign.exists_negHom (hε : Skein.IsFlipSign o ε)
    (hcirc : ∀ L L', Skein.IsTrivialCircleExtension o L L' → ε L' = ε L) {A B : Rˣ}
    (hAB : B = -A) :
    ∃ T : SkeinModule o R A →ₗ[R] SkeinModule o R B,
      ∀ L, T (SkeinModule.mk o R A L) = ((ε L : ℤ) : R) • SkeinModule.mk o R B L := by
  subst hAB
  refine ⟨SkeinModule.lift (fun L => ((ε L : ℤ) : R) • SkeinModule.mk o R (-A) L)
    (fun L L' h => by rw [hε.isotopic (.rel _ _ h), SkeinModule.mk_eq_mk_of_isIsotopic
        (.rel _ _ h)])
    (fun L LA LB h => ?_) (fun L L' h => ?_), fun L => SkeinModule.lift_mk ..⟩
  · obtain ⟨ha, hb⟩ := hε.flip h
    simp only [ha, hb, Units.val_neg, Int.cast_neg]
    rw [SkeinModule.mk_kauffmanTriple h, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    simp only [Units.val_neg, inv_neg, mul_neg]
    rw [mul_comm (A : R), mul_comm (↑A⁻¹ : R)]
  · simp only [hcirc L L' h]
    rw [SkeinModule.mk_trivialCircleExtension h, smul_smul, smul_smul, mul_comm]
    simp only [Units.val_neg, inv_neg, neg_sq]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {o' : ManifoldOrientation J N}
  {δ : FramedLink J N → ℤˣ}

/-- The changes of parameter by a flip sign and by its pullback along an embedding carry the
radical at one parameter into the radical at the other. -/
theorem Skein.IsFlipSign.mem_pairingRadical_negHom (hδ : Skein.IsFlipSign o' δ) {A B : Rˣ}
    {T' : SkeinModule o' R A →ₗ[R] SkeinModule o' R B}
    (hT' : ∀ L, T' (SkeinModule.mk o' R A L) = ((δ L : ℤ) : R) • SkeinModule.mk o' R B L)
    {f : M → N} {hf : ContMDiff I J ∞ f} {hinj : Injective f}
    {ho : IsOrientationPreserving o o' f} {T : SkeinModule o R A →ₗ[R] SkeinModule o R B}
    (hT : ∀ L, T (SkeinModule.mk o R A L) =
      ((δ (L.map hf hinj ho.injective_mfderiv) : ℤ) : R) • SkeinModule.mk o R B L)
    {x : SkeinModule o R A} (hx : x ∈ pairingRadical R A hf hinj ho) :
    T x ∈ pairingRadical R B hf hinj ho := by
  refine mem_pairingRadical.2 fun K hK => ?_
  have h : (SkeinModule.unionMap R B hf hinj ho K hK).comp T =
      ((δ K : ℤ) : R) • T'.comp (SkeinModule.unionMap R A hf hinj ho K hK) := by
    refine SkeinModule.hom_ext fun L => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, hT, map_smul, SkeinModule.unionMap_mk,
      hT', smul_smul, hδ.union, Units.val_mul, Int.cast_mul]
    congr 1
    rw [mul_left_comm, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, mul_one]
  have := LinearMap.congr_fun h x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, mem_pairingRadical.1 hx K hK, map_zero,
    smul_zero] at this
  exact this

end Canon

end
