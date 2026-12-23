/-
Patterns of discs whose rims stay in a band of the boundary.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PL.LoopTheorem
import Canon.Other.Proofs.Lemmas.Manifold.PL.SingularDisc
import Canon.Other.Proofs.Lemmas.Manifold.ProjectiveLine
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.DiscPattern
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc
import Mathlib.Analysis.Normed.Field.UnitBall

/-!
# A disc in a band gives a pattern in the band

In a triangulated polyhedral three-manifold let a loop in an open part `V` of the boundary be
null-homotopic in the manifold and let a zero-free function turn oddly along it.  The loop theorem
gives an embedded disc with rim in `V` along which the function has no square root, so cutting it
leaves an acyclic pattern with an odd count on the edges of the root cocycle, all whose boundary
points lie on edges that meet `V`.

## Main results

* `LowDimensionalTopology.exists_isOddSpanning_in`.

This file contains auxiliary lemmas only.
-/

open Set Metric Topology Canon
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology

variable {M : Type*} [TopologicalSpace M] {T : Triangulation M}

/-- A loop in an open part of the boundary which is null-homotopic and along which `θ` turns oddly
gives a pattern of odd count with its boundary points on edges that meet that part. -/
theorem exists_isOddSpanning_in (hX : IsPLManifoldSet 3 T.geometricComplex.space)
    {θ : (Fin T.numVertices → ℝ) → ℂ}
    (hθ : ContinuousOn θ (plBoundary 3 T.geometricComplex.space))
    (h0 : ∀ x ∈ plBoundary 3 T.geometricComplex.space, θ x ≠ 0)
    {w : Fin T.numVertices → Fin T.numVertices → ZMod 2} (hw : T.IsRootCocycle θ w)
    {V : Set (Fin T.numVertices → ℝ)} (hV : IsOpen V)
    {c : C(Circle, T.geometricComplex.space)}
    (hc : ∀ z, (c z : Fin T.numVertices → ℝ) ∈ plBoundary 3 T.geometricComplex.space ∩ V)
    (hnull : c.Nullhomotopic) {τ : C(Circle, Circle)}
    (hτ : ∀ z, θ (c z) = ‖θ (c z)‖ * (τ z : ℂ))
    (hturn : ¬ (RealProjectivePlane.line.comp τ).Nullhomotopic) :
    ∃ P : T.tetraComplex.Pattern, P.IsOddSpanning (T.tetraComplex.capEdges w) ∧
      ∀ x ∈ P.pts, T.tetraComplex.IsBoundaryEdge x.1 → ∃ z ∈ closedSimplex x.1, z ∈ V := by
  classical
  let X := T.geometricComplex.space
  let R := plBoundary 3 X
  -- the direction of `θ` on the band
  let u : C((R ∩ V : Set (Fin T.numVertices → ℝ)), Circle) :=
    ⟨fun x => ⟨θ x / ‖θ x‖, mem_sphere_zero_iff_norm.2 (by simp [h0 x x.2.1])⟩,
      Continuous.subtype_mk (by
        have h := (hθ.mono (inter_subset_left : R ∩ V ⊆ R)).domRestrict
        exact h.div₀ (Complex.continuous_ofReal.comp h.norm) fun x => by simp [h0 x x.2.1]) _⟩
  let ρ := RealProjectivePlane.line.comp u
  have huτ : ∀ z, u ⟨c z, hc z⟩ = τ z := fun z => Subtype.ext (by
    show θ (c z) / (‖θ (c z)‖ : ℂ) = τ z
    rw [div_eq_iff (by simp [h0 _ (hc z).1]), mul_comm]
    exact hτ z)
  -- the singular disc
  obtain ⟨F, hF⟩ := exists_disc_extension_of_nullhomotopic hnull
  obtain ⟨e, he, hes⟩ := exists_homeomorph_disc_plBall
  have hback : ∀ q ∈ plBall 2, e.symm q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun q hq => by
      obtain ⟨p, hp, rfl⟩ := he.symm ▸ hq
      rwa [e.symm_apply_apply]
  let f : (Fin 2 → ℝ) → Fin T.numVertices → ℝ := fun q =>
    if h : e.symm q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then F ⟨e.symm q, h⟩ else 0
  have hfeq : ∀ q (h : e.symm q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      f q = F ⟨e.symm q, h⟩ := fun q h => dif_pos h
  have hf : ContinuousOn f (plBall 2) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (F.continuous.comp
      ((e.symm.continuous.comp continuous_subtype_val).subtype_mk
        fun q : plBall 2 => hback q q.2))).congr fun q => (hfeq q (hback q q.2)).symm
  have hfX : MapsTo f (plBall 2) X := fun q hq => by
    rw [hfeq q (hback q hq)]
    exact Subtype.coe_prop _
  have hsph : ∀ z : Circle, e (Complex.orthonormalBasisOneI.repr (z : ℂ)) ∈ plSphere 1 :=
    fun z => hes ▸ mem_image_of_mem e (mem_sphere_zero_iff_norm.2
      ((LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe z)))
  let ι : C(Circle, plSphere 1) := ⟨fun z => ⟨_, hsph z⟩, by fun_prop⟩
  have hfι : ∀ z : Circle, f (ι z) = c z := fun z => by
    rw [hfeq _ (hback _ (plSphere_subset_plBall 1 (ι z).2))]
    simp only [ι, ContinuousMap.coe_mk, e.symm_apply_apply]
    rw [hF]
  have hfrim : MapsTo f (plSphere 1) (R ∩ V) := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := hes.symm ▸ hq
    obtain ⟨z, rfl⟩ : ∃ z : Circle, Complex.orthonormalBasisOneI.repr (z : ℂ) = p :=
      ⟨⟨Complex.orthonormalBasisOneI.repr.symm p, mem_sphere_zero_iff_norm.2
          ((LinearIsometryEquiv.norm_map _ p).trans (mem_sphere_zero_iff_norm.1 hp))⟩,
        Complex.orthonormalBasisOneI.repr.apply_symm_apply p⟩
    exact (hfι z).symm ▸ hc z
  obtain ⟨g, hg, hgX, hseg⟩ := exists_piecewiseAffine_singular_disc
    T.finite_faces_geometricComplex hX hV hf hfX hfrim
  have hgrim : ∀ q : plSphere 1, g q ∈ R ∩ V := fun q =>
    hseg q q.2 (right_mem_segment ℝ _ _)
  -- the loop theorem
  obtain ⟨j, hj, hess⟩ := exists_isPLDiscIn_isEssential T.finite_faces_geometricComplex hX hV ρ
    hg hgX hgrim fun δ hδ hδnull => hturn (by
      obtain ⟨y, hy⟩ := hδnull.comp_left ι
      refine ⟨y, ContinuousMap.Homotopic.trans ?_ hy⟩
      have hcseg : ∀ q : I × Circle,
          (1 - (q.1 : ℝ)) • f (ι q.2) + (q.1 : ℝ) • g (ι q.2) ∈ R ∩ V := fun q =>
        hseg _ (ι q.2).2 ⟨_, _, by linarith [q.1.2.2], q.1.2.1, by ring, rfl⟩
      have hcf : Continuous fun q : I × Circle => f (ι q.2) :=
        (hf.mono (plSphere_subset_plBall 1)).domRestrict.comp (ι.continuous.comp continuous_snd)
      have hcg : Continuous fun q : I × Circle => g (ι q.2) :=
        (hg.1.mono (plSphere_subset_plBall 1)).domRestrict.comp (ι.continuous.comp continuous_snd)
      exact ⟨{
        toFun := fun q => ρ ⟨_, hcseg q⟩
        continuous_toFun := ρ.continuous.comp (Continuous.subtype_mk
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul hcf).add
            ((continuous_subtype_val.comp continuous_fst).smul hcg)) _)
        map_zero_left := fun z => by
          show RealProjectivePlane.line (u ⟨_, _⟩) = RealProjectivePlane.line (τ z)
          rw [← huτ z]
          congr 2
          ext1
          simp [hfι]
        map_one_left := fun z => by
          show ρ ⟨_, _⟩ = δ (ι z)
          rw [hδ]
          congr 1
          ext1
          simp }⟩)
  -- cutting
  obtain ⟨K', h, j', hK', hsub, hne, hj', hess', U, hU, hD⟩ := exists_disc_eq_zero_set
    T.finite_faces_geometricComplex hX ⟨V, hV, rfl⟩ ρ hj hess
  set D := j' '' plBall 2 with hDdef
  have C : T.IsDiscCut K' h D := ⟨hX, hsub, hK', hne,
    (isCompact_plBall 2).image_of_continuousOn hj'.isPiecewiseAffineOn.1, U, hU,
    by rw [hsub.space_eq]; exact hD⟩
  have hconv := convex_plBall 2
  have : CompactSpace (plBall 2) := isCompact_iff_compactSpace.1 (isCompact_plBall 2)
  have : ContractibleSpace (plBall 2) := hconv.contractibleSpace ⟨0, by simp [plBall]⟩
  have : LocallyPathConnectedSpace (plBall 2) := hconv.locallyPathConnectedSpace
  let eD : plBall 2 ≃ₜ D := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn j' (plBall 2) hj'.injOn)
    ((continuousOn_iff_continuous_domRestrict.1 hj'.isPiecewiseAffineOn.1).subtype_mk _)
  have : ContractibleSpace D := eD.symm.contractibleSpace
  have : LocallyPathConnectedSpace D := eD.symm.isOpenEmbedding.locallyPathConnectedSpace
  refine ⟨C.pattern, ⟨C.isAcyclic_pattern, C.countOn_capEdges_eq_one hw hθ h0 ?_ ?_⟩,
    fun x hx hxb => ?_⟩
  · rw [hDdef, hj'.inter_plBoundary]
    obtain ⟨e₂, -, he₂⟩ := exists_homeomorph_disc_plBall
    rw [← he₂]
    refine (((isConnected_sphere ?_ 0 zero_le_one).image e₂ e₂.continuous.continuousOn).image j' ?_)
    · rw [← Module.finrank_eq_rank]
      simp
    · rw [he₂]
      exact hj'.isPiecewiseAffineOn.1.mono (plSphere_subset_plBall 1)
  · rw [hDdef, hj'.inter_plBoundary]
    rintro ⟨k, hk, hroot⟩
    obtain ⟨hS, hnS⟩ := hess'
    have hval : ∀ x : j' '' plSphere 1, k x ^ 2 = θ x := fun x => hroot x x.2
    have hk0 : ∀ x : j' '' plSphere 1, k x ≠ 0 := fun x hx =>
      h0 x (hS x.2).1 (by rw [← hval x, hx]; ring)
    let r : C(j' '' plSphere 1, Circle) :=
      ⟨fun x => ⟨k x / ‖k x‖, mem_sphere_zero_iff_norm.2 (by simp [hk0 x])⟩,
        Continuous.subtype_mk (by
          have h := hk.domRestrict
          exact h.div₀ (Complex.continuous_ofReal.comp h.norm) fun x => by simp [hk0 x]) _⟩
    refine hnS ?_
    convert RealProjectivePlane.nullhomotopic_line_comp_sq r using 1
    refine ContinuousMap.ext fun x => congrArg RealProjectivePlane.line (Subtype.ext ?_)
    show θ x / (‖θ x‖ : ℂ) = k x / (‖k x‖ : ℂ) * (k x / (‖k x‖ : ℂ))
    rw [← hval x, norm_pow, div_mul_div_comm, Complex.ofReal_pow]
    ring
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨haP, -, -⟩ := Finset.mem_filter.1 ha
    obtain ⟨hz, -, hzD⟩ := C.zeroPoint_spec haP
    have hzs : zeroPoint K' h a ∈ closedSimplex (T.carrier a) := by
      rw [← convexHull_map_unitVertex]
      exact openFace_subset_convexHull _ ((C.carrier_spec (C.piece.mem_faces.1 haP).1).2 hz)
    obtain ⟨F, hF, hFb⟩ := hxb
    have hzR : zeroPoint K' h a ∈ R := Triangulation.closedSimplex_subset_plBoundary hX hFb
      (closedSimplex_mono (Finset.mem_filter.1 hF).2 hzs)
    have hrim : zeroPoint K' h a ∈ j' '' plSphere 1 := hj'.inter_plBoundary ▸ ⟨hzD, hzR⟩
    exact ⟨_, hzs, (hj'.rim_subset hrim).2⟩

end LowDimensionalTopology
