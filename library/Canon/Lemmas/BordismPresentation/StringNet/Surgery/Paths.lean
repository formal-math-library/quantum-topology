/-
Piecewise-linear maps cut and pasted.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Local.StarOrder
import Mathlib.Analysis.Convex.Segment
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Topology.Algebra.Affine

/-!
# Pasting piecewise-linear maps into a surface

A map which is piecewise linear on two closed sets is piecewise linear on their union, a
piecewise-linear map stays so after an affine change of parameter, and so a straight segment of an
embedded disc and a piece of a path, reparametrised affinely, are piecewise-linear paths.

## Main results

* `BordismPresentation.StringNets.isPLMap_union`: pasting.
* `BordismPresentation.StringNets.isPLMap_comp_affine`: affine changes of parameter.
* `BordismPresentation.StringNets.isPLMap_segment`: a straight segment of a disc.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology
open BordismPresentation.StringNet
open scoped Manifold

universe s

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A map which is piecewise linear on two closed sets is so on their union. -/
theorem isPLMap_union {P Q : Set V} (hP : IsClosed P) (hQ : IsClosed Q) {g : V → S}
    (hgP : PL.IsPLMap 𝓘(ℝ, ℂ) (P.domRestrict g)) (hgQ : PL.IsPLMap 𝓘(ℝ, ℂ) (Q.domRestrict g)) :
    PL.IsPLMap 𝓘(ℝ, ℂ) ((P ∪ Q).domRestrict g) := by
  classical
  refine ⟨continuousOn_iff_continuous_domRestrict.1
    ((continuousOn_iff_continuous_domRestrict.2 hgP.1).union_of_isClosed
      (continuousOn_iff_continuous_domRestrict.2 hgQ.1) hP hQ), fun e he p hp => ?_⟩
  -- on each of the two sets a selection near the point, if it is there
  have key : ∀ {R : Set V}, IsClosed R → PL.IsPLMap 𝓘(ℝ, ℂ) (R.domRestrict g) →
      ∃ u ∈ 𝓝 (p : V), ∃ A : Finset (V →ᵃ[ℝ] ℂ), ∀ y ∈ u, y ∈ R → ∃ a ∈ A, e (g y) = a y := by
    intro R hR hgR
    by_cases hpR : (p : V) ∈ R
    · obtain ⟨u, hu, A, hA⟩ := hgR.2 e he ⟨p, hpR⟩ hp
      obtain ⟨u', hu', hsub⟩ := (mem_nhds_subtype R ⟨p, hpR⟩ u).1 hu
      exact ⟨u', hu', A, fun y hy hyR => hA ⟨y, hyR⟩ (hsub hy)⟩
    · exact ⟨Rᶜ, hR.isOpen_compl.mem_nhds hpR, ∅, fun y hy hyR => absurd hyR hy⟩
  obtain ⟨u, hu, A, hA⟩ := key hP hgP
  obtain ⟨v, hv, B, hB⟩ := key hQ hgQ
  refine ⟨Subtype.val ⁻¹' (u ∩ v), continuous_subtype_val.continuousAt (inter_mem hu hv), A ∪ B,
    fun y hy => ?_⟩
  rcases y.2 with hyR | hyR
  · obtain ⟨a, ha, e⟩ := hA y hy.1 hyR
    exact ⟨a, Finset.mem_union_left _ ha, e⟩
  · obtain ⟨a, ha, e⟩ := hB y hy.2 hyR
    exact ⟨a, Finset.mem_union_right _ ha, e⟩

/-- An affine change of parameter keeps a map piecewise linear. -/
theorem isPLMap_comp_affine [FiniteDimensional ℝ W] {P : Set W} {Q : Set V} {g : V → S}
    (hg : PL.IsPLMap 𝓘(ℝ, ℂ) (Q.domRestrict g)) (A : W →ᵃ[ℝ] V) (hA : MapsTo A P Q) :
    PL.IsPLMap 𝓘(ℝ, ℂ) (P.domRestrict (g ∘ A)) := by
  classical
  have hc : Continuous fun q : P => (⟨A q, hA q.2⟩ : Q) :=
    (A.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
  refine ⟨hg.1.comp hc, fun e he p hp => ?_⟩
  obtain ⟨u, hu, B, hB⟩ := hg.2 e he ⟨A p, hA p.2⟩ hp
  refine ⟨(fun q : P => (⟨A q, hA q.2⟩ : Q)) ⁻¹' u, hc.continuousAt hu,
    B.image fun b => b.comp A, fun y hy => ?_⟩
  obtain ⟨b, hb, e⟩ := hB _ hy
  exact ⟨b.comp A, Finset.mem_image_of_mem _ hb, e⟩

/-- Maps which agree on the set are piecewise linear there together. -/
theorem isPLMap_congr {P : Set V} {f g : V → S} (hf : PL.IsPLMap 𝓘(ℝ, ℂ) (P.domRestrict f))
    (h : EqOn g f P) : PL.IsPLMap 𝓘(ℝ, ℂ) (P.domRestrict g) := by
  rwa [show P.domRestrict g = P.domRestrict f from funext fun x => h x.2]

/-- The affine map of the line into the plane with the given values at `0` and `1`. -/
theorem lineMap_eq_smul (m z : ℂ) (r : ℝ) :
    AffineMap.lineMap m z r = ((1 - r : ℝ) : ℂ) * m + (r : ℂ) * z := by
  simp [AffineMap.lineMap_apply_module, Complex.real_smul]

/-- A straight segment of a disc is a piecewise-linear path, in any affine parameter. -/
theorem isPLMap_segment {h : ℂ → S} (hd : IsEmbeddedDisc σ U h) {m z : ℂ}
    (hmz : segment ℝ m z ⊆ unitSquare) {P : Set ℝ} (A : ℝ →ᵃ[ℝ] ℝ)
    (hA : MapsTo A P (Icc 0 1)) :
    PL.IsPLMap 𝓘(ℝ, ℂ) (P.domRestrict fun x => h (((1 - A x : ℝ) : ℂ) * m + (A x : ℂ) * z)) := by
  refine isPLMap_congr (isPLMap_comp_affine hd.isPLMap
    ((AffineMap.lineMap m z).comp A) fun x hx => hmz ?_) fun x _ => by
      simp [lineMap_eq_smul]
  rw [segment_eq_image_lineMap]
  exact mem_image_of_mem _ (hA hx)

end BordismPresentation.StringNets
