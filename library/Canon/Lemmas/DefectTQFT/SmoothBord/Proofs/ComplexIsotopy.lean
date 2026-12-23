import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.ContDiff
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.C1Isotopy
import Canon.Lemmas.Triangulation.GeometricComplex
import Canon.Lemmas.Triangulation.SubdivisionClass

/-!
# Isotopies of complexes as isotopies of triangulations

An isotopy of class `C¹` of a complex in the interior charts of a manifold is one of each
triangulation of class `C¹` by faces of the complex.

## Main definition

* `TriangulationB.IsC1Step`: two homeomorphisms that carry a triangulation to the ends of an
  isotopy.

## Main results

* `TriangulationB.IsOfClass.mapHomeomorph_of_strictWithin`: a criterion for the class `C¹`.
* `TriangulationB.IsOfClass.isC1Isotopy`, `TriangulationB.IsOfClass.reflTransGen_isC1Step`: from
  complexes to triangulations.
-/

open Set AbstractSimplicialComplex Canon Geometry
open scoped Manifold Topology

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A homeomorphism that is the identity near the boundary and, in the interior, strictly
differentiable along the simplices with injective differentials carries a triangulation of class
`C¹` to one. -/
theorem IsOfClass.mapHomeomorph_of_strictWithin {T : TriangulationB M} (hT : T.IsOfClass I 1)
    {Q : M ≃ₜ M} {U : Set M} (hU : IsOpen U) (hbd : I.boundary M ⊆ U) (hQ : ∀ x ∈ U, Q x = x)
    {h : (Fin T.numVertices → ℝ) → M} (hh : ∀ y : T.complex.stdRealization, h y = T.toHomeomorph y)
    (hstrict : ∀ s ∈ T.faces, ∀ q, ∀ y ∈ closedFace s, Q (h y) ∈ (interiorExtChart I q).source →
      ∃ A : (Fin T.numVertices → ℝ) →L[ℝ] E,
        StrictWithin (fun z => extChartAt I q (Q (h z))) A (closedFace s) y ∧
          ∀ v, (∀ i, i ∉ s → v i = 0) → ∑ i, v i = 0 → A v = 0 → v = 0) :
    (T.mapHomeomorph Q).IsOfClass I 1 := by
  refine ⟨le_rfl, fun s hs => ?_⟩
  obtain ⟨g, hg, hgc, hginj⟩ := hT.2 s hs
  have hsR : closedFace s ⊆ T.complex.stdRealization := fun y hy => mem_iUnion₂.2 ⟨s, hs, hy⟩
  have hgh : ∀ y ∈ closedFace s, h y = g y := fun y hy =>
    (hh ⟨y, hsR hy⟩).trans (hg ⟨y, hsR hy⟩ hy).symm
  have hcont : ContinuousOn h (closedFace s) := hgc.continuousOn.congr hgh
  -- the points over the given set are fixed, the others go to inner points
  have hin : ∀ y, h y ∉ U → Q (h y) ∈ (interiorExtChart I (Q (h y))).source := fun y hy => by
    refine ⟨mem_extChartAt_source _, (I.isInteriorPoint_or_isBoundaryPoint _).resolve_right
      fun hb => hy ?_⟩
    have h1 := hbd hb
    rwa [Q.injective (hQ _ h1)] at h1
  have hfix : ∀ y ∈ closedFace s, h y ∈ U → ∀ᶠ z in 𝓝[closedFace s] y, Q (h z) = g z :=
    fun y hy hyU => by
      filter_upwards [hcont y hy (hU.mem_nhds hyU), self_mem_nhdsWithin] with z hz hzs
      rw [hQ _ hz, hgh z hzs]
  refine ⟨Q ∘ h, fun y _ => congrArg Q (hh y), fun y hy => ?_, fun y hy L hL v hv hv0 hLv => ?_⟩
  · by_cases hyU : h y ∈ U
    · exact (hgc y hy).congr_of_eventuallyEq (hfix y hy hyU) ((hQ _ hyU).trans (hgh y hy))
    rw [contMDiffWithinAt_iff_target]
    refine ⟨(Q.continuous.comp_continuousOn hcont) y hy, ?_⟩
    obtain ⟨O, hO, hyO, hOs⟩ := mem_nhdsWithin.1 ((Q.continuous.comp_continuousOn hcont) y hy
      ((interiorExtChart I (Q (h y))).open_source.mem_nhds (hin y hyU)))
    have h1 := contDiffOn_of_strictWithin (convex_closedFace s) inter_subset_left fun z hz =>
      (hstrict s hs (Q (h y)) z hz.1 (hOs ⟨hz.2, hz.1⟩)).imp fun _ h => h.1
    exact ((h1 y ⟨hy, hyO⟩).mono_of_mem_nhdsWithin (Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hyO)))).contMDiffWithinAt
  · by_cases hyU : h y ∈ U
    · exact hginj y hy L (hL.congr_of_eventuallyEq ((hfix y hy hyU).mono fun _ h => h.symm)
        ((hQ _ hyU).trans (hgh y hy)).symm) v hv hv0 hLv
    obtain ⟨A, hA, hAinj⟩ := hstrict s hs _ y hy (hin y hyU)
    refine hAinj v hv hv0 (Eq.trans ?_ hLv)
    have h1 : HasFDerivWithinAt (fun z => extChartAt I (Q (h y)) (Q (h z))) A (closedFace s) y :=
      HasFDerivAtFilter.mono hA (Filter.prod_mono le_rfl (pure_le_nhdsWithin hy))
    have h2 := hL.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, preimage_id, modelWithCornersSelf_coe, range_id, inter_univ,
      Function.comp_id, id_eq] at h2
    exact mfderivWithin_eq_on_directions hy hv hv0 (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 h1)
      (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 h2)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {L : SimplicialComplex ℝ E'}
  {h : E' → M} {O : Set M} {P : unitInterval → M ≃ₜ M}

/-- An isotopy of class `C¹` of a complex that moves only points of a closed set of inner points is
one of each triangulation of class `C¹` by faces of the complex. -/
theorem IsOfClass.isC1Isotopy [DecidableEq E'] {S : TriangulationB M} (hS : S.IsOfClass I 1)
    {p : Fin S.numVertices → E'} (hL : ∀ s ∈ S.faces, s.image p ∈ L.faces)
    (hh : ∀ y : S.complex.stdRealization, S.toHomeomorph y = h (∑ i, y.1 i • p i))
    (hO : IsClosed O) (hbd : Disjoint (I.boundary M) O)
    (hP : Canon.IsC1Isotopy (range (interiorExtChart I : M → OpenPartialHomeomorph M E)) L O h P) :
    S.IsC1Isotopy I P := by
  let ℓ : (Fin S.numVertices → ℝ) →L[ℝ] E' :=
    (Fintype.linearCombination ℝ p).toContinuousLinearMap
  have hℓ : ∀ y : S.complex.stdRealization, S.toHomeomorph y = h (ℓ y) := fun y =>
    (hh y).trans (congrArg h (Fintype.linearCombination_apply ℝ p _).symm)
  have hmaps : ∀ s, MapsTo ℓ (closedFace s) (convexHull ℝ (s.image p : Finset E')) := by
    intro s y hy
    rw [Finset.coe_image, ← linearCombination_image_closedFace]
    exact mem_image_of_mem _ hy
  have hsR : ∀ s ∈ S.faces, closedFace s ⊆ S.complex.stdRealization := fun s hs y hy =>
    mem_iUnion₂.2 ⟨s, hs, hy⟩
  refine ⟨hP.continuous, hP.zero_apply, ⟨Oᶜ, hO.isOpen_compl, hbd.subset_compl_right,
    fun t x hx => hP.apply_of_notMem t x hx⟩, fun t => ?_, fun s hs g hg q t y hy hyq => ?_⟩
  · refine hS.mapHomeomorph_of_strictWithin hO.isOpen_compl hbd.subset_compl_right
      (fun x hx => hP.apply_of_notMem t x hx) (h := fun y => h (ℓ y)) (fun y => (hℓ y).symm)
      fun s hs q y hy hyq => ?_
    obtain ⟨A, hA, hinj⟩ := (hP.isC1Complex t).strict _ (mem_range_self q) _ (hL s hs) (ℓ y)
      (hmaps s hy) hyq
    refine ⟨A.comp ℓ, ((UniformStrictWithin.of_strictWithin (t₀ := t) hA).comp_clm ℓ
      (hmaps s)).strictWithin, fun v hv hv0 hAv => ?_⟩
    obtain ⟨c, a, ha, b, hb, rfl⟩ :=
      exists_smul_sub_of_sum_eq_zero (S.nonempty_of_mem s hs) hv hv0
    have h0 : ℓ (c • (a - b)) = 0 := by
      refine hinj _ ?_ hAv
      rw [← vectorSpan_convexHull, map_smul, map_sub]
      exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (hmaps s ha) (hmaps s hb))
    rw [map_smul, smul_eq_zero, map_sub, sub_eq_zero] at h0
    rcases h0 with h0 | h0
    · rw [h0, zero_smul]
    have h1 : a = b := congrArg Subtype.val (S.toHomeomorph.injective
      (a₁ := ⟨a, hsR s hs ha⟩) (a₂ := ⟨b, hsR s hs hb⟩) (by rw [hℓ, hℓ]; exact congrArg h h0))
    rw [h1, sub_self, smul_zero]
  · have hgh : ∀ z ∈ closedFace s, g z = h (ℓ z) := fun z hz =>
      (hg ⟨z, hsR s hs hz⟩ hz).trans (hℓ ⟨z, hsR s hs hz⟩)
    obtain ⟨A, hA⟩ := hP.strict _ (mem_range_self q) _ (hL s hs) t (ℓ y) (hmaps s hy)
      (hgh y hy ▸ hyq)
    refine ⟨A.comp ℓ, (hA.comp_clm ℓ (hmaps s)).congr ?_⟩
    filter_upwards [Filter.tendsto_snd.eventually self_mem_nhdsWithin] with z hz
    exact congrArg (fun x => extChartAt I q (P z.1 x)) (hgh z.2 hz)

variable (I) in
/-- The homeomorphisms `Q` and `Q'` carry the triangulation `S` to two triangulations of class `C¹`
that are the ends of an isotopy which moves only points of `O`. -/
def IsC1Step (S : TriangulationB M) (O : Set M) (Q Q' : M ≃ₜ M) : Prop :=
  ∃ P, (S.mapHomeomorph Q).IsC1Isotopy I P ∧ (∀ t, ∀ x ∉ O, P t x = x) ∧ Q' = Q.trans (P 1)

/-- Isotopic maps of a complex carry a triangulation by faces of it to two triangulations joined by
isotopies. -/
theorem IsOfClass.reflTransGen_isC1Step [DecidableEq E'] {S : TriangulationB M}
    (hS : S.IsOfClass I 1) {p : Fin S.numVertices → E'} (hL : ∀ s ∈ S.faces, s.image p ∈ L.faces)
    (hh : ∀ y : S.complex.stdRealization, S.toHomeomorph y = h (∑ i, y.1 i • p i))
    (hO : IsClosed O) (hbd : Disjoint (I.boundary M) O) {Φ : M ≃ₜ M}
    (hΦ : Canon.IsC1Isotopic (range (interiorExtChart I : M → OpenPartialHomeomorph M E)) L O h
      (Φ ∘ h)) : Relation.ReflTransGen (S.IsC1Step I O) (Homeomorph.refl M) Φ := by
  suffices key : ∀ h', Canon.IsC1Isotopic
      (range (interiorExtChart I : M → OpenPartialHomeomorph M E)) L O h h' →
      ∃ Q : M ≃ₜ M, h' = Q ∘ h ∧ (S.mapHomeomorph Q).IsOfClass I 1 ∧
        Relation.ReflTransGen (S.IsC1Step I O) (Homeomorph.refl M) Q by
    obtain ⟨Q, hQ, -, hQS⟩ := key _ hΦ
    have he : Φ = Q := Homeomorph.ext fun x => by
      obtain ⟨y, rfl⟩ := S.toHomeomorph.surjective x
      rw [hh y]
      exact congrFun hQ _
    exact he ▸ hQS
  intro h' hh'
  induction hh' with
  | refl => exact ⟨Homeomorph.refl M, rfl, hS, .refl⟩
  | tail _ hP ih =>
    obtain ⟨P, hP, rfl⟩ := hP
    obtain ⟨Q, rfl, hQS, hQ⟩ := ih
    have h1 := hQS.isC1Isotopy (p := p) (h := Q ∘ h) hL (fun y => congrArg Q (hh y)) hO hbd hP
    exact ⟨Q.trans (P 1), rfl, h1.isOfClass 1, hQ.tail ⟨P, h1, hP.apply_of_notMem, rfl⟩⟩

end TriangulationB
