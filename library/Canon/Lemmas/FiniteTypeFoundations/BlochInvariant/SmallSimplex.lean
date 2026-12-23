/-
Small tetrahedra around the points of a hyperbolic manifold.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.PointClass
import Canon.Lemmas.SingularHomology.SurfaceClass

/-!
# Small tetrahedra

Near each point of hyperbolic space the projection to the cusp compactification is an open
embedding, so a small affine tetrahedron around the point embeds there and its class generates
the local homology of the compactification at the image of the point.

## Main results

* `Hyperbolic.CompleteStructure.exists_smallSimplex`
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology Filter
open scoped MatrixGroups

namespace Hyperbolic.CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- **A small tetrahedron around a point.** Through each point `p` of hyperbolic space there is a
tetrahedron of hyperbolic space that has `p` at an interior point, embeds in the compactification
and whose class there is free on one generator of the local homology. -/
theorem exists_smallSimplex (hΓ : S.IsOriented) (p : UpperHalfSpace) :
    ∃ (s : C(stdSimplex ℝ (Fin 4), UpperHalfSpace)) (v : stdSimplex ℝ (Fin 4))
      (P : C(stdSimplex ℝ (Fin 4), CuspCompactification S.Γ)),
      (∀ i, 0 < v.1 i) ∧ s v = p ∧
      (∀ u, P u = CuspCompactification.mk (CuspidalHalfSpace.ofPoint (s u))) ∧
      Function.Injective P ∧
      Function.Bijective fun n : ℤ =>
        n • relativeHomology.ofSimplex ℤ Set.univ {P v}ᶜ (Set.subset_univ _) 3 P := by
  have := S.t1Space_cuspCompactification
  obtain ⟨b, hb, hbij⟩ := relativeHomology.exists_bijective_smul_ofSimplex_of_mem_nhds.{0} 2
  have hpos : ∀ k, 0 < b k := fun k => lt_of_le_of_ne (b.2.1 k) (Ne.symm (hb k))
  obtain ⟨u₀, hu₀, hru⟩ := exists_mem_openSimplex hpos
  -- the affine tetrahedron and a ball around its point `b`
  have hbar : ∀ u ∈ openSimplex, affineSimplex3 (simplexRetract u) = u := fun u hu => by
    ext k
    show simplexRetract u k.succ = u k
    rw [simplexRetract_apply (fun j => (mem_openSimplex_iff.1 hu j).le), bary, Fin.cons_succ]
  have he : affineSimplex3 b = u₀ := by rw [← hru, hbar u₀ hu₀]
  have hemb : IsEmbedding affineSimplex3 :=
    (affineSimplex3.continuous.isClosedEmbedding fun x y h => by
      rw [← simplexRetract_affineSimplex3 x, h, simplexRetract_affineSimplex3]).isEmbedding
  have hn : range affineSimplex3 ∈ 𝓝 u₀ :=
    mem_of_superset (isOpen_openSimplex.mem_nhds hu₀) fun u hu => ⟨_, hbar u hu⟩
  -- an open set of coordinates where the projection is an open embedding
  obtain ⟨U, hU, hpU, hUc, hf⟩ := AdmissibleData.exists_isOpenEmbedding_projCoord hΓ p
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU _ hpU
  obtain ⟨M, hM⟩ := ((isCompact_range affineSimplex3.continuous).image
    (continuous_id.sub continuous_const : Continuous fun u : E3 => u - u₀)).isBounded.exists_norm_le
  set δ := r / (max M 0 + 1)
  have hδ : 0 < δ := div_pos hr (by positivity)
  let A : E3 ≃ₜ E3 := ((Homeomorph.addRight (-u₀)).trans
    (Homeomorph.smulOfNeZero δ hδ.ne')).trans (Homeomorph.addLeft p.coordinates)
  have hA : ∀ u, A u = p.coordinates + δ • (u + -u₀) := fun u => rfl
  have hAb : A (affineSimplex3 b) = p.coordinates := by
    rw [hA, he, add_neg_cancel, smul_zero, add_zero]
  have hAU : ∀ x, A (affineSimplex3 x) ∈ U := fun x => hrU <| by
    have h1 := hM _ ⟨affineSimplex3 x, mem_range_self x, rfl⟩
    rw [Metric.mem_ball, hA, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hδ, ← sub_eq_add_neg, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (h1.trans (le_max_left M 0) |>.trans_lt (lt_add_one _)) hr
  let e : C(stdSimplex ℝ (Fin 4), U) :=
    ⟨fun x => ⟨A (affineSimplex3 x), hAU x⟩,
      (A.continuous.comp affineSimplex3.continuous).subtype_mk _⟩
  choose q hq using fun x => hUc (hAU x)
  have hqc : Continuous q := isOpenEmbedding_coordinates.isEmbedding.continuous_iff.2
    ((A.continuous.comp affineSimplex3.continuous).congr fun x => (hq x).symm)
  let P : C(stdSimplex ℝ (Fin 4), CuspCompactification S.Γ) :=
    ⟨fun x => U.domRestrict (AdmissibleData.projCoord S) (e x), hf.continuous.comp e.continuous⟩
  have hPq : ∀ x, P x = CuspCompactification.mk (CuspidalHalfSpace.ofPoint (q x)) := fun x =>
    (congrArg (AdmissibleData.projCoord S) (hq x)).symm.trans (AdmissibleData.projCoord_apply S _)
  have hPemb : IsEmbedding P :=
    hf.isEmbedding.comp ((A.isEmbedding.comp hemb).codRestrict U hAU)
  have hPn : range P ∈ 𝓝 (P b) := by
    refine mem_of_superset (hf.isOpenMap.image_mem_nhds
      (s := Subtype.val ⁻¹' (A '' range affineSimplex3)) (x := e b) ?_) ?_
    · refine continuous_subtype_val.continuousAt.preimage_mem_nhds ?_
      show A '' range affineSimplex3 ∈ 𝓝 (A (affineSimplex3 b))
      exact A.isOpenMap.image_mem_nhds (he ▸ hn)
    · rintro _ ⟨z, ⟨_, ⟨x, rfl⟩, hxz⟩, rfl⟩
      exact ⟨x, congrArg (U.domRestrict (AdmissibleData.projCoord S)) (Subtype.ext hxz)⟩
  exact ⟨⟨q, hqc⟩, b, P, hpos, coordinates_injective ((hq b).trans hAb), hPq, hPemb.injective,
    hbij P hPemb hPn⟩

end Hyperbolic.CompleteStructure

end
