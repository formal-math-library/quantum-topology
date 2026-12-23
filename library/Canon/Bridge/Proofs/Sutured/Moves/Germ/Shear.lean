/-
Maps of a product with the line that keep the base point and increase along the line.
-/
import Canon.Lemmas.Manifold.CornerInverse
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Shears along the line

A smooth function `G` on `N × ℝ` with positive derivative along the line and at bounded distance
from the second coordinate gives a diffeomorphism `(p, t) ↦ (p, G (p, t))`; corners of `N` are
allowed.  So `G` has one zero over each point, and it depends smoothly on the point.

## Main results

* `Sutured.Moves.bijective_shear`, `bijective_mfderiv_shear`: the shear.
* `Sutured.Moves.exists_smooth_root`: the zero.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.Moves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {G : N × ℝ → ℝ} {d : N × ℝ → ℝ} {B : ℝ}

omit [FiniteDimensional ℝ E] [TopologicalSpace N] [ChartedSpace H N] in
/-- The function is strictly increasing along each line. -/
theorem strictMono_of_hasDerivAt (hd : ∀ p t, HasDerivAt (fun s => G (p, s)) (d (p, t)) t)
    (hpos : ∀ q, 0 < d q) (p : N) : StrictMono fun s => G (p, s) :=
  strictMono_of_deriv_pos fun t => by
    rw [(hd p t).deriv]
    exact hpos _

omit [FiniteDimensional ℝ E] [TopologicalSpace N] [ChartedSpace H N] in
/-- The shear is bijective. -/
theorem bijective_shear (hd : ∀ p t, HasDerivAt (fun s => G (p, s)) (d (p, t)) t)
    (hpos : ∀ q, 0 < d q) (hB : ∀ q : N × ℝ, |G q - q.2| ≤ B) :
    Bijective fun q : N × ℝ => (q.1, G q) := by
  refine ⟨fun a b h => ?_, fun q => ?_⟩
  · obtain ⟨a₁, a₂⟩ := a
    obtain ⟨b₁, b₂⟩ := b
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    exact Prod.ext rfl ((strictMono_of_hasDerivAt hd hpos a₁).injective h)
  · obtain ⟨p, v⟩ := q
    have hc : Continuous fun s => G (p, s) :=
      continuous_iff_continuousAt.2 fun t => (hd p t).continuousAt
    have h0 := (abs_le.1 (hB (p, v - B))).2
    have h1 := (abs_le.1 (hB (p, v + B))).1
    obtain ⟨t, ht⟩ := intermediate_value_univ (v - B) (v + B) hc
      (show v ∈ Icc (G (p, v - B)) (G (p, v + B)) from
        ⟨by simp only at h0; linarith, by simp only at h1; linarith⟩)
    exact ⟨(p, t), Prod.ext rfl ht⟩

/-- The differential of the shear is bijective. -/
theorem bijective_mfderiv_shear (hG : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ G)
    (hd : ∀ p t, HasDerivAt (fun s => G (p, s)) (d (p, t)) t) (hpos : ∀ q, 0 < d q)
    (q : N × ℝ) :
    Bijective (mfderiv (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (fun q : N × ℝ => (q.1, G q)) q) := by
  refine Manifold.bijective_mfderiv_of_injective ((Manifold.injective_mfderiv_iff_of_fst_eq
    ((contMDiff_fst.prodMk hG) q |>.mdifferentiableAt (by simp)) fun _ => rfl).2 ?_)
  show Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => G (q.1, t)) q.2)
  rw [mfderiv_eq_fderiv]
  show Injective (fderiv ℝ (fun t => G (q.1, t)) q.2 : ℝ → ℝ)
  intro (a : ℝ) (b : ℝ) hab
  have h := (hd q.1 q.2).hasFDerivAt.fderiv
  rw [h, ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, smul_eq_mul] at hab
  exact mul_right_cancel₀ (hpos (q.1, q.2)).ne' hab

variable [IsManifold J ∞ N] [T2Space N] [WeaklyLocallyCompactSpace N]

/-- A smooth function that increases along the line and is at bounded distance from the second
coordinate vanishes on the graph of one smooth function. -/
theorem exists_smooth_root (hG : ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ G)
    (hd : ∀ p t, HasDerivAt (fun s => G (p, s)) (d (p, t)) t) (hpos : ∀ q, 0 < d q)
    (hB : ∀ q : N × ℝ, |G q - q.2| ≤ B) :
    ∃ φ : N → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ φ ∧
      ∀ p t, (G (p, t) < 0 ↔ t < φ p) ∧ (G (p, t) = 0 ↔ t = φ p) := by
  have hΦ : ContMDiff (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) ∞ fun q : N × ℝ => (q.1, G q) :=
    contMDiff_fst.prodMk hG
  have hprop : IsProperMap fun q : N × ℝ => (q.1, G q) := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hΦ.continuous, fun K hK => ?_⟩
    obtain ⟨R, hR⟩ := (hK.image continuous_snd).isBounded.exists_norm_le
    refine ((hK.image continuous_fst).prod
      (isCompact_Icc (a := -(R + B)) (b := R + B))).of_isClosed_subset
      (hK.isClosed.preimage hΦ.continuous) fun q hq => ⟨⟨_, hq, rfl⟩, ?_⟩
    have h1 : |G q| ≤ R := hR _ ⟨_, hq, rfl⟩
    have h2 := abs_le.1 (hB q)
    obtain ⟨h3, h4⟩ := abs_le.1 h1
    exact ⟨by linarith, by linarith⟩
  obtain ⟨e, he⟩ := Manifold.exists_diffeomorph_eq_of_isClosedMap hΦ (bijective_shear hd hpos hB)
    hprop.isClosedMap (bijective_mfderiv_shear hG hd hpos)
  refine ⟨fun p => (e.symm (p, 0)).2, contMDiff_snd.comp
    (e.symm.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)), fun p t => ?_⟩
  have h := e.apply_symm_apply (p, 0)
  rw [he] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hroot : G (p, (e.symm (p, 0)).2) = 0 := by
    have h3 : e.symm (p, 0) = (p, (e.symm (p, 0)).2) := Prod.ext h1 rfl
    rwa [← h3]
  have hm := strictMono_of_hasDerivAt hd hpos p
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← hroot]
    exact hm.lt_iff_lt
  · conv_lhs => rw [← hroot]
    exact hm.injective.eq_iff

end Sutured.Moves
