/-
Tame links of the 3-sphere and tame links of Euclidean 3-space.
-/
import Canon.Knot.TameLink
import Canon.Lemmas.Knot.PoleFixingIsotopy
import Canon.Lemmas.Knot.PolygonalLinkApproximation
import Canon.Lemmas.Knot.PolygonalLinkRounding

/-!
# Tame links in Euclidean 3-space

Hass, Lagarias and Pippenger take their links in `ℝ³`: a link is tame if an ambient isotopy of
`ℝ³` carries it to a polygonal link.  They also allow links in the one-point compactification
`S³` of `ℝ³`, the setting of `Knot.IsTameLink`.  The two agree: closed curves in `ℝ³` form a tame
link of `ℝ³` exactly if they form a tame link of `S³`.  An isotopy of the sphere may move the
point at infinity, so it has to be corrected before it can be read in `ℝ³`.

## Main results

* `Checks.exists_isPolygonalLink_ambientIsotopic`: smooth links of `ℝ³` are tame.
* `Checks.isTameLink_stereoInv_iff`: tameness in `ℝ³` is tameness in `S³`.
-/

open Knot Metric
open scoped Manifold ContDiff

namespace Checks

variable {l : ℕ}

/-- An ambient isotopy of `ℝ³` carries a smooth link with `l` components to a polygonal one: each
component is replaced by a polygon inscribed in it. -/
theorem exists_isPolygonalLink_ambientIsotopic (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l) :
    ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolygonalLink P l ∧ AmbientIsotopic K.carrier P := by
  obtain ⟨Ψ, hc, h0, -, hq⟩ := Homeomorph.exists_family_forall_image_of_relative
    (fun A : Set (EuclideanSpace ℝ (Fin 3)) => ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ 1 γ ∧ Function.Periodic γ (2 * Real.pi) ∧ (∀ t, deriv γ t ≠ 0) ∧
      (∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧ A = Set.range γ)
    IsPolygonal
    (by
      rintro A ⟨γ, hγ, hper, -, -, rfl⟩
      exact (hper.compact_of_continuous Real.two_pi_pos.ne' hγ.continuous).isClosed)
    (fun B hB => hB.isClosed)
    (by
      rintro A ⟨γ, hγ, hper, hd, hinj, rfl⟩ F hF hFA
      obtain ⟨n, v, Ψ, hv, hc, h0, hR, hfix, himg⟩ :=
        exists_family_image_range_eq_polygonPath_of_isClosed Real.two_pi_pos hγ hper hd hinj hF
          hFA
      exact ⟨Ψ, hc, h0, hR, hfix, n, v, hv, himg.symm⟩)
    (fun i => Set.range (K i))
    (fun i => ⟨K i, (K.contDiff i).of_le (by simp), K.periodic i, K.deriv_ne_zero i,
      fun s t h => (K.injective h).2, rfl⟩)
    (fun i j hij => Set.disjoint_left.2 <| by
      rintro x ⟨s, rfl⟩ ⟨t, h⟩
      exact hij (K.injective h).1.symm)
  refine ⟨Ψ 1 '' K.carrier, ⟨fun i => Ψ 1 '' Set.range (K i), hq, fun i j hij => ?_, ?_⟩,
    Ψ, hc, h0, rfl⟩
  · refine (Set.disjoint_image_iff (Ψ 1).injective).2 (Set.disjoint_left.2 ?_)
    rintro x ⟨s, rfl⟩ ⟨t, h⟩
    exact hij (K.injective h).1.symm
  · rw [Link.carrier, Set.image_iUnion]

/-- If the image in the 3-sphere of a subset `K` of `ℝ³` is ambient isotopic, in the sphere, to the
image of a polygonal link, then `K` is ambient isotopic in `ℝ³` to a polygonal link. -/
theorem exists_ambientIsotopic_of_image_stereoInv {K P₀ : Set (EuclideanSpace ℝ (Fin 3))}
    (hP₀ : IsPolygonalLink P₀ l) (h : AmbientIsotopic (stereoInv '' K) (stereoInv '' P₀)) :
    ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolygonalLink P l ∧ AmbientIsotopic K P := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hmissK : ∀ x : EuclideanSpace ℝ (Fin 3), stereoInv x ≠ spherePole := fun x hx => by
    have hmem : spherePole ∈ Set.range stereoInv := ⟨x, hx⟩
    rw [range_stereoInv_eq_compl_pole] at hmem
    exact hmem rfl
  -- an isotopy of the sphere from the image of `K` to a smooth link, made to fix the pole
  obtain ⟨k, hk⟩ := hP₀.exists_link_ambientIsotopic
  obtain ⟨f, fc, f0, f1⟩ := h.trans hk
  obtain ⟨A, g, gc, g0, gpole, g1⟩ := exists_family_fixing_pole f fc f0
  have hcar : (k.toSphere.rotate A).carrier = g 1 '' (stereoInv '' K) := by
    rw [Link.carrier_rotate, ← f1, Set.image_image]
    exact Set.image_congr fun x _ => Subtype.ext (g1 x).symm
  -- the turned link misses the pole, so it comes from a smooth link of `ℝ³`
  obtain ⟨k', hk', -⟩ := (k.toSphere.rotate A).exists_toSphere_eq fun i t hpole => by
    have hmem : spherePole ∈ (k.toSphere.rotate A).carrier :=
      hpole ▸ Link.mem_carrier.2 ⟨i, t, rfl⟩
    rw [hcar] at hmem
    obtain ⟨y, ⟨x, -, rfl⟩, hy⟩ := hmem
    exact hmissK x ((g 1).injective (hy.trans (gpole 1).symm))
  obtain ⟨P, hP, hiso⟩ := exists_isPolygonalLink_ambientIsotopic k'
  exact ⟨P, hP, (ambientIsotopic_of_family_fixing_pole g gc g0 gpole
    (by rw [← Link.carrier_toSphere, hk', hcar])).trans hiso⟩

/-- **Tameness in Euclidean 3-space.** Closed curves `γ i` in `ℝ³` form a tame link of the 3-sphere
exactly if they are disjoint embedded circles whose union is ambient isotopic, in `ℝ³`, to a
polygonal link. -/
theorem isTameLink_stereoInv_iff {γ : Fin l → ℝ → EuclideanSpace ℝ (Fin 3)} :
    (IsTameLink fun i t => stereoInv (γ i t)) ↔
      (∀ i, Continuous (γ i)) ∧ (∀ i, Function.Periodic (γ i) (2 * Real.pi)) ∧
        (∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
        ∃ P, IsPolygonalLink P l ∧ AmbientIsotopic (⋃ i, Set.range (γ i)) P := by
  have e : (⋃ i, Set.range fun t => stereoInv (γ i t)) = stereoInv '' ⋃ i, Set.range (γ i) := by
    rw [Set.image_iUnion]
    exact Set.iUnion_congr fun i => Set.range_comp stereoInv (γ i)
  refine and_congr (forall_congr' fun i =>
    (isOpenEmbedding_stereoInv.isEmbedding.isInducing.continuous_iff).symm) <|
    and_congr (forall_congr' fun i => forall_congr' fun t => stereoInv_injective.eq_iff) <|
    and_congr (forall_congr' fun i => forall_congr' fun j => forall_congr' fun s =>
      forall_congr' fun t => by rw [stereoInv_injective.eq_iff]) ?_
  rw [e]
  exact ⟨fun ⟨P, hP, h⟩ => exists_ambientIsotopic_of_image_stereoInv hP h,
    fun ⟨P, hP, h⟩ => ⟨P, hP, h.image_stereoInv⟩⟩

end Checks
