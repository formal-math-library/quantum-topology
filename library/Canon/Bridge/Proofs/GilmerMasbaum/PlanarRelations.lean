/-
Relations of the Temperley-Lieb category among planar pieces of links.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PlanarMatchings
import Canon.Bridge.Proofs.GilmerMasbaum.PlanarPinned

/-!
# Planar relations in any three-manifold

Links that agree outside coordinates of space and are planar there along flat tangles with the
same straight tails satisfy every linear relation of their matchings in the Temperley-Lieb
category, each divided by its loop values.

## Main results

* `Canon.Skein.BoxAlgebra.sum_smul_mk_eq_zero`
* `Canon.Skein.BoxAlgebra.sum_smul_mk_eq_zero_of_comp`
-/

noncomputable section

open Set Function Module CategoryTheory
open scoped Manifold ContDiff

namespace Canon.Skein.BoxAlgebra

open LineKink (Space)
open TailEnds (stripTails)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {φ : Space → M} {K : Type*} [Field K] {A : Kˣ} {δ : K}
  {m n : ℕ} {x : Fin m → ℝ} {x' : Fin n → ℝ} {ι : Type*}
  (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0) (hE : finrank ℝ E = 3)
  (hφ : IsPositiveEmbedding o φ) (hx : ∀ i, |x i| < 1) (hx' : ∀ j, |x' j| < 1)
  (hxi : Injective x) (hxi' : Injective x') (t : Finset ι) (a : ι → K)
  {c : ι → ℕ} {T : ι → Set (ℝ × ℝ)} {L : ι → FramedLink I M}
  (hT1 : ∀ j ∈ t, ∀ z ∈ T j, |z.1| < 1)
  (hL : ∀ j ∈ t, IsPlanarOver φ (L j) (T j ∪ stripTails x x'))
  (hout : ∀ j ∈ t, ∀ k ∈ t, {z ∈ (L j).support | z.proj ∉ range φ} =
    {z ∈ (L k).support | z.proj ∉ range φ})
include hδA hδ hE hφ hx hx' hxi hxi' hT1 hL hout

open TL in
/-- **Planar relations.** A linear relation of the matchings in the Temperley-Lieb category holds
for the classes of links planar along them, each divided by its loop values. -/
theorem sum_smul_mk_eq_zero (D : ι → PlanarMatching m n)
    (hT : ∀ j ∈ t, IsPlanarTangle x x' (-1) 1 (T j) (D j) (c j))
    (hz : ∑ j ∈ t, a j • diagram δ (D j) = 0) :
    ∑ j ∈ t, (a j * (δ ^ c j)⁻¹) • SkeinModule.mk o K A (L j) = 0 := by
  classical
  let val : (TLCat.of δ m ⟶ TLCat.of δ n) →ₗ[K] SkeinModule o K A :=
    (basis δ m n).constr K fun D' => if h : ∃ k ∈ t, D k = D' then
      (δ ^ c h.choose)⁻¹ • SkeinModule.mk o K A (L h.choose) else 0
  have hval : ∀ j ∈ t, val (diagram δ (D j)) = (δ ^ c j)⁻¹ • SkeinModule.mk o K A (L j) := by
    intro j hj
    have hex : ∃ k ∈ t, D k = D j := ⟨j, hj, rfl⟩
    obtain ⟨hk, hkD⟩ := hex.choose_spec
    have e := IsPlanarOver.pow_smul_mk (R := K) (A := A) hE hφ hx hx' hxi hxi' (hkD ▸ hT _ hk)
      (hT1 _ hk) (hT j hj) (hT1 j hj) (hL _ hk) (hL j hj) (hout _ hk j hj)
    rw [show -((A : K) ^ 2 + ((A⁻¹ : Kˣ) : K) ^ 2) = δ by rw [hδA]; ring] at e
    simp only [val]
    rw [← basis_apply, Module.Basis.constr_basis, dif_pos hex]
    refine smul_right_injective _ (pow_ne_zero (c j) hδ) ?_
    show δ ^ c j • (δ ^ c hex.choose)⁻¹ • _ = δ ^ c j • (δ ^ c j)⁻¹ • _
    rw [smul_comm, e, inv_smul_smul₀ (pow_ne_zero _ hδ), smul_inv_smul₀ (pow_ne_zero _ hδ)]
  have h0 := congrArg val hz
  rw [map_sum, map_zero] at h0
  refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) h0
  rw [map_smul, hval j hj, smul_smul]

open TL in
/-- **Relations below a fixed content.** If a diagram followed by a combination is zero, then so
is the combination of the links planar along the stacks, each divided by the loop values of its
own content. -/
theorem sum_smul_mk_eq_zero_of_comp {k c₀ : ℕ} (D : PlanarMatching m k)
    (G : ι → PlanarMatching k n)
    (hT : ∀ j ∈ t, IsPlanarTangle x x' (-1) 1 (T j) (D.comp (G j))
      (c₀ + c j + PlanarMatching.loopCount D (G j)))
    (hz : diagram δ D ≫ ∑ j ∈ t, a j • diagram δ (G j) = 0) :
    ∑ j ∈ t, (a j * (δ ^ c j)⁻¹) • SkeinModule.mk o K A (L j) = 0 := by
  have h := sum_smul_mk_eq_zero hδA hδ hE hφ hx hx' hxi hxi' t
    (fun j => a j * δ ^ PlanarMatching.loopCount D (G j)) hT1 hL hout (fun j => D.comp (G j)) hT (by
      rw [← hz, Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Linear.comp_smul, diagram_comp, smul_smul])
  refine smul_right_injective _ (inv_ne_zero (pow_ne_zero c₀ hδ)) ?_
  show (δ ^ c₀)⁻¹ • (∑ j ∈ t, (a j * (δ ^ c j)⁻¹) • SkeinModule.mk o K A (L j)) = (δ ^ c₀)⁻¹ • 0
  rw [smul_zero, Finset.smul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
  rw [smul_smul]
  congr 1
  rw [pow_add, pow_add]
  field_simp

end Canon.Skein.BoxAlgebra

end
