/-
Ordered triangulations of a surface from flag complexes.
-/
import Canon.DefectTQFT.Orbifold.Triangulation
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.FanSmoothing
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.FlagTriangulation.Numbering
import Canon.Lemmas.Triangulation.Amalgam
import Canon.Lemmas.Triangulation.BoundarySigns

/-!
# Ordered triangulations from flag complexes

After an isotopy the triangles of a flag complex on a closed oriented surface are smooth.  With
its vertices numbered by decreasing colour it is then an ordered triangulation of class `C¹`.

## Main definitions

* `FieldTheoryResults.Orbifold.FlagComplex.HasSmoothTriangles`: smoothness of the triangles.

## Main results

* `FieldTheoryResults.Orbifold.FlagComplex.VertexNumbering.isOfClass`: the triangulation is of class `C¹`.
* `FieldTheoryResults.Orbifold.FlagComplex.exists_orderedTriangulation`: the moved complex is an ordered
  triangulation.
-/

open Set Function Filter AbstractSimplicialComplex
open scoped Manifold Topology ContDiff unitInterval

noncomputable section

namespace FieldTheoryResults.Orbifold.FlagComplex

variable {F : Type} {S : BordismB.ClosedOrientedManifold 2}

/-- Near each point a triangle is a local diffeomorphism of the weights at the colours `1`, `2`. -/
def HasSmoothTriangles (K : FlagComplex S.carrier F) : Prop :=
  ∀ (f : F) (y : stdSimplex ℝ (Fin 3)), ∃ g : ℝ × ℝ → S.carrier,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g (y 1, y 2) ∧
      ∀ᶠ y' in 𝓝 y, g (y' 1, y' 2) = K.tri f y'

namespace VertexNumbering

variable {K : FlagComplex S.carrier F} (N : K.VertexNumbering) [Finite F]

/-- On a simplex the triangulation extends to a map of class `C¹` with injective differential. -/
theorem exists_extension (hK : K.HasSmoothTriangles) {s : Finset (Fin N.count)}
    (hs : s ∈ N.simplices) :
    ∃ g : (Fin N.count → ℝ) → S.carrier,
      (∀ z : N.triangulation.complex.stdRealization,
        (z.1 : Fin N.count → ℝ) ∈ closedFace s → g z.1 = N.triangulation.toHomeomorph z) ∧
      ContMDiffOn 𝓘(ℝ, Fin N.count → ℝ) (𝓡 2) 1 g (closedFace s) ∧
      ∀ z ∈ closedFace s, ∀ L,
        HasMFDerivWithinAt 𝓘(ℝ, Fin N.count → ℝ) (𝓡 2) g (closedFace s) z L →
        ∀ v : Fin N.count → ℝ, (∀ i, i ∉ s → v i = 0) → ∑ i, v i = 0 → L v = 0 → v = 0 := by
  classical
  obtain ⟨-, f, hsf⟩ := hs
  let G : (Fin N.count → ℝ) → S.carrier := fun z =>
    if h : (fun c => z (N.number f c)) ∈ stdSimplex ℝ (Fin 3) then K.tri f ⟨_, h⟩
    else K.tri f (stdSimplex.vertex 0)
  let P : (Fin N.count → ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.proj (N.number f 1)).prod (ContinuousLinearMap.proj (N.number f 2))
  have hmaps : ∀ z ∈ closedFace s, (fun c => z (N.number f c)) ∈ stdSimplex ℝ (Fin 3) := by
    intro z hz
    obtain ⟨y, hy, -⟩ := N.exists_place_eq hsf hz
    rw [show (fun c => z (N.number f c)) = y from funext fun c => (hy c).symm]
    exact y.2
  have hG : ∀ (z) (hz : z ∈ closedFace s), G z = K.tri f ⟨_, hmaps z hz⟩ := fun z hz => dif_pos _
  have hgerm : ∀ z ∈ closedFace s, ∃ g : ℝ × ℝ → S.carrier,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g (P z) ∧ G =ᶠ[𝓝[closedFace s] z] g ∘ P := by
    intro z hz
    obtain ⟨g, hg, hev⟩ := hK f ⟨_, hmaps z hz⟩
    refine ⟨g, hg, ?_⟩
    obtain ⟨U, hU, hUS⟩ := (mem_nhds_induced Subtype.val _ _).1 hev
    have hc : Continuous fun w : Fin N.count → ℝ => fun c => w (N.number f c) :=
      continuous_pi fun c => continuous_apply _
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds hU)] with w hw hwU
    exact (hG w hw).trans (hUS (show (⟨_, hmaps w hw⟩ : stdSimplex ℝ (Fin 3)) ∈
      Subtype.val ⁻¹' U from hwU)).symm
  refine ⟨G, fun z hz => ?_, fun z hz => ?_, fun z hz L hL v hv hsum hLv => ?_⟩
  · obtain ⟨y, hy, hyz⟩ := N.exists_place_eq hsf hz
    rw [N.triangulation_apply z f y hyz]
    exact (hG _ hz).trans (congrArg (K.tri f) (Subtype.ext (funext fun c => (hy c).symm)))
  · obtain ⟨g, hg, heq⟩ := hgerm z hz
    refine ContMDiffWithinAt.congr_of_eventuallyEq ?_ heq (heq.self_of_nhdsWithin hz)
    exact ((hg.contMDiffAt.of_le (by simp)).comp z P.contMDiff.contMDiffAt).contMDiffWithinAt
  obtain ⟨g, hg, heq⟩ := hgerm z hz
  have hd := (hg.mdifferentiableAt (by simp)).hasMFDerivAt.comp z P.hasFDerivAt.hasMFDerivAt
  have hd' := hd.hasMFDerivWithinAt.congr_of_eventuallyEq (s := closedFace s) heq
    (heq.self_of_nhdsWithin hz)
  have hlin : L v = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (P z) (P v) :=
    TriangulationB.mfderivWithin_eq_on_directions hz hv hsum hL hd'
  have hPv : P v = 0 := (hg.mfderivToContinuousLinearEquiv (by simp)).injective
    ((hlin.symm.trans hLv).trans (map_zero _).symm)
  have h1 : v (N.number f 1) = 0 := congrArg Prod.fst hPv
  have h2 : v (N.number f 2) = 0 := congrArg Prod.snd hPv
  have h0 : v (N.number f 0) = 0 := by
    have h := hsum
    rw [← Finset.sum_subset (Finset.subset_univ (N.flagVertices f))
      fun a _ ha => hv a fun has => ha (hsf has), flagVertices,
      Finset.sum_image fun c _ c' _ h => N.number_injective f h, Fin.sum_univ_three, h1, h2] at h
    simpa using h
  refine funext fun a => ?_
  by_cases ha : a ∈ s
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (hsf ha)
    fin_cases c
    exacts [h0, h1, h2]
  · exact hv a ha

/-- A flag complex with smooth triangles is a triangulation of class `C¹`. -/
theorem isOfClass (hK : K.HasSmoothTriangles) : N.triangulation.IsOfClass (𝓡 2) 1 :=
  ⟨le_rfl, fun _ hs => N.exists_extension hK hs⟩

/-- The ordered triangulation of a smooth flag complex, with the signs of the orientation. -/
def orderedTriangulation (hK : K.HasSmoothTriangles) : DefectTQFT.OrderedTriangulation S where
  toTriangulation := N.triangulation
  isOfClass := N.isOfClass hK
  sign := ((N.isOfClass hK).exists_signedChain_isFundamentalCycle S.orientation
    (d := 1) finrank_euclideanSpace_fin).choose
  isFundamentalCycle := ((N.isOfClass hK).exists_signedChain_isFundamentalCycle S.orientation
    (d := 1) finrank_euclideanSpace_fin).choose_spec

end VertexNumbering

/-- **Flag complexes give ordered triangulations.**  A motion from the identity ends in a
homeomorphism `h` such that the moved complex has smooth triangles and a numbering by decreasing
colour; so it is an ordered triangulation. -/
theorem exists_orderedTriangulation [Finite F] (K : FlagComplex S.carrier F) :
    ∃ (H : C(I × S.carrier, S.carrier)) (h : S.carrier ≃ₜ S.carrier),
      (∀ x, H (0, x) = x) ∧ (∀ t, Bijective fun x => H (t, x)) ∧ (∀ x, H (1, x) = h x) ∧
        (K.map h).HasSmoothTriangles ∧ Nonempty (K.map h).VertexNumbering := by
  obtain ⟨H, h0, hb, hs⟩ := K.exists_smooth_motion
  let h : S.carrier ≃ₜ S.carrier := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (hb 1)) (H.continuous.comp (Continuous.prodMk_right 1))
  exact ⟨H, h, h0, hb, fun _ => rfl, hs, (K.map h).exists_vertexNumbering⟩

end FieldTheoryResults.Orbifold.FlagComplex
