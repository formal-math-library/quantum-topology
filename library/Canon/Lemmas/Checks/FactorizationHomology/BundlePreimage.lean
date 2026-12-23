import Canon.FactorizationHomology.SurfacePreimage
import Canon.Lemmas.Checks.SmoothIntervalBundle

/-!
# Preimages of intervals under the projection of a smooth bundle

If a function on a surface with values in an interval is a smooth bundle over the interior of the
interval, then it is a product there, so that the preimage functor is locally constant.

## Main results

* `Checks.BundlePreimage.exists_diffeomorph`: the bundle is a product.
* `Checks.BundlePreimage.isLocallyConstant_preimage`: the preimage functor of a smooth bundle.
-/

open FactorizationHomology Set TopologicalSpace
open scoped ContDiff Manifold

universe u

namespace Checks.BundlePreimage

open SmoothBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]

/-- A trivialisation over an open set, as a diffeomorphism. -/
theorem exists_diffeomorph {p : C(M, ℝ)} {V : Opens ℝ}
    (hp : ContMDiffOn I 𝓘(ℝ) ∞ p (p ⁻¹' V)) {φ : Y × ℝ → M} {ψ : M → Y}
    (h : IsProductOver I J p V φ ψ) :
    ∃ e : Diffeomorph (J.prod 𝓘(ℝ)) I (Y × V) (⟨p ⁻¹' V, V.2.preimage p.continuous⟩ : Opens M) ∞,
      ∀ y, p (e y).1 = y.2.1 := by
  have hφ (q : Y × V) : p (φ (q.1, q.2.1)) = q.2.1 := h.map_apply _ _ q.2.2
  have hV (q : Y × V) : p (φ (q.1, q.2.1)) ∈ V := by
    rw [hφ]
    exact q.2.2
  have h₁ : ContMDiff (J.prod 𝓘(ℝ)) I ∞ fun q : Y × V => φ (q.1, q.2.1) := fun q =>
    (h.contMDiffAt V.2 (q := (q.1, q.2.1)) q.2.2).comp q
      (contMDiffAt_fst.prodMk (contMDiff_subtype_val.contMDiffAt.comp q contMDiffAt_snd))
  have h₂ (x : (⟨p ⁻¹' V, V.2.preimage p.continuous⟩ : Opens M)) :
      ContMDiffAt I 𝓘(ℝ) ∞ (fun x : (⟨p ⁻¹' V, V.2.preimage p.continuous⟩ : Opens M) => p x.1) x :=
    contMDiffAt_subtype_iff.2 (hp.contMDiffAt ((V.2.preimage p.continuous).mem_nhds x.2))
  exact ⟨{ toFun := fun q => ⟨φ (q.1, q.2.1), hV q⟩
           invFun := fun x => (ψ x.1, ⟨p x.1, x.2⟩)
           left_inv := fun q => Prod.ext (h.left_inv _ _ q.2.2) (Subtype.ext (hφ q))
           right_inv := fun x => Subtype.ext (h.right_inv x.1 x.2)
           contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).1 h₁
           contMDiff_invFun := fun x => ContMDiffAt.prodMk
             (contMDiffAt_subtype_iff.2 (h.contMDiffAt_inv V.2 p.continuous x.2))
             ((ContMDiffAt.subtypeVal_comp_iff _ _ _).1 (h₂ x)) }, hφ⟩

/-- **The preimage functor of a smooth bundle is locally constant.**  Let `p` be a function on a
surface with values in the interval `J`, and a smooth bundle over the interior of `J`.  Then the map
of the preimages of the disks in `J` carries isotopy equivalences to invertible edges. -/
theorem isLocallyConstant_preimage {s : Bool} (M : Surface.{u} s) {J : Set ℝ} (hJ : J.OrdConnected)
    (hne : (interior J).Nonempty) (p : C(M, ℝ)) (hp : ∀ x, p x ∈ J)
    (hs : ContMDiffOn M.corners 𝓘(ℝ) ∞ p (p ⁻¹' interior J)) {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 1) Y] [IsManifold (𝓡∂ 1) ∞ Y]
    (h : IsLocallyProduct M.corners (𝓡∂ 1) Y p (interior J)) :
    IntervalOp.IsLocallyConstant J (Mfld2Op.preimage M J p hp).1.1 := by
  obtain ⟨φ, ψ, hφ⟩ := h.exists_isProductOver p.continuous isOpen_interior
    hJ.convex.interior.ordConnected hne hs
  obtain ⟨e, he⟩ := exists_diffeomorph (V := ⟨interior J, isOpen_interior⟩) hs hφ
  exact (Mfld2Op.preimage M J p hp).1.2.2 Y e hJ he

end Checks.BundlePreimage
