import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Bridge.Proofs.Knot.Link
import Canon.Bridge.Proofs.BarNatan.Exist.Presented
import Canon.Knot.IsotopyTrack
import Canon.Lemmas.BarNatan.CodeRecord
import Canon.Lemmas.Knot.Cobordism.PathTrack
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Other.Proofs.Lemmas.Knot.GenericProjection

/-!
# Every link is isotopic to the link of a drawn record

A small shear puts a link of `ℝ³` in general position, and the code of its diagram is the code of
a record of an oriented tangle diagram without ends.  A link of the sphere is first moved off the
north pole.

## Main results

* `Knot.Link.IsotopicB.exists_isotopy`: isotopic links are joined by an isotopy of oriented links.
* `Knot.Link.exists_frame_isotopy`: every link of `ℝ³` has an isotopy, with its track, to the
  link of a frame of a record.
* `Knot.Link.exists_frame_sphereIsotopy`: every link of `S³` has an isotopy to the link of the
  sphere associated to such a link.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Real

namespace Knot.Link

/-- Isotopic links are joined by an isotopy that arrives at the given parametrization. -/
theorem IsotopicB.exists_isotopy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {n : ℕ} {L L' : Link I M n} (h : L.IsotopicB L') :
    ∃ f : L.Isotopy L', f.toFun 1 = L' := by
  obtain ⟨F, hF, h0, h1⟩ := h
  let σ : ℝ → ℝ := fun t => smoothTransition (3 * t - 1)
  have hσ : ContDiff ℝ ∞ σ :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hσ0 : ∀ t < (1 / 3 : ℝ), σ t = 0 := fun t ht =>
    smoothTransition.zero_of_nonpos (by linarith)
  have hσ1 : ∀ t > (2 / 3 : ℝ), σ t = 1 := fun t ht =>
    smoothTransition.one_of_one_le (by linarith)
  have he : F (σ 1) = L' := by rw [hσ1 1 (by norm_num), h1]
  refine ⟨⟨fun t => F (σ t), fun i => ?_, ⟨1 / 3, by norm_num, fun t ht => by rw [hσ0 t ht, h0]⟩,
    ⟨1 / 3, by norm_num, fun t ht => by rw [hσ1 t (by linarith), hσ1 1 (by norm_num)]⟩,
    ⟨1, fun _ => id, fun i => ⟨contDiff_id, fun t => by simp, fun _ => rfl, fun t => ?_⟩⟩⟩, he⟩
  · exact (hF i).comp (((contMDiff_iff_contDiff.2 hσ).comp contMDiff_fst).prodMk contMDiff_snd)
  · exact congrArg (fun K : Link I M n => K i t) he

variable {n : ℕ}

/-- An isotopy of links of `ℝ³` that arrives at the given parametrization has a track. -/
theorem Isotopy.exists_isTrackOf_of_toFun_one {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (f : L.Isotopy L') (h : f.toFun 1 = L') :
    ∃ S : LinkCobordism L L', S.IsTrackOf f := by
  obtain ⟨ε, hε, h0⟩ := f.start'
  obtain ⟨ε', hε', h1⟩ := f.finish'
  refine ⟨LinkCobordism.track f.toFun
    ⟨fun i => contMDiff_prod_iff_contDiff.1 (f.contMDiff' i), min ε ε', lt_min hε hε',
      fun t ht => h0 t (ht.trans_le (min_le_left _ _)), fun t ht => ?_⟩,
    ⟨Equiv.refl _, fun _ _ => rfl⟩, fun t x => Iff.rfl⟩
  rw [h1 t (by linarith [min_le_right ε ε']), h]

/-- Every link of `ℝ³` is isotopic to the link of a frame of a record. -/
theorem exists_isotopicB_frame (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (X : BarNatan.OrientedTangleDiagram []) (F : Frame X.toCode) (h : F.n = n),
      L.IsotopicB (h ▸ F.link) := by
  obtain ⟨M, hM, hgen⟩ := L.toPeriodOne.exists_isIsotopic_isGeneric
  obtain ⟨e, hiso⟩ := exists_isotopicB_ofPeriodOne hM
  have hn : M.numComponents = n := by simpa using (Fintype.card_congr e).symm
  let K₁ := ofPeriodOne M (finCongr hn.symm)
  have hgen₁ : K₁.toPeriodOne.IsGeneric := by
    obtain ⟨m, c, p1, p2, p3, p4⟩ := M
    cases hn
    exact (toPeriodOne_ofPeriodOne (⟨m, c, p1, p2, p3, p4⟩ : Canon.Link)).symm ▸ hgen
  obtain ⟨D₁, hD₁⟩ := Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne hgen₁
  let σ : Equiv.Perm (Fin n) := e.trans (finCongr hn)
  have hK : ofPeriodOne M e = K₁.reindex σ := Link.ext fun i t => by
    show M.curve (e i) ((2 * π)⁻¹ * t) = M.curve (finCongr hn.symm (σ i)) ((2 * π)⁻¹ * t)
    simp [σ]
  obtain ⟨Q, o, comp, par, hm⟩ := Diagram.PD.exists_presents (D₁.reindex σ)
  let G : Frame ⟨Q, o⟩ := ⟨n, K₁.reindex σ, D₁.reindex σ, hD₁.reindex σ, comp, par, hm,
    (Finite.equivFinOfCardEq hm.2.2.2.2.2.2.symm).symm⟩
  obtain ⟨T, hT⟩ := BarNatan.OrientedTangleDiagram.exists_toCode_eq Q o
  suffices key : ∀ (C : Σ P : Diagram.PD, P.Orientation) (F : Frame C), C = T.toCode →
      ∀ h : F.n = n, L.IsotopicB (h ▸ F.link) →
        ∃ (F' : Frame T.toCode) (h' : F'.n = n), L.IsotopicB (h' ▸ F'.link) from
    ⟨T, key _ (BarNatan.normFrame G) hT.symm rfl (by rw [hK] at hiso; exact hiso)⟩
  intro C F hC h hF
  subst hC
  exact ⟨F, h, hF⟩

/-- **Every link of `ℝ³` has an isotopy, with its track, to the link of a drawn record.** -/
theorem exists_frame_isotopy (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (X : BarNatan.OrientedTangleDiagram []) (F : Frame X.toCode) (h : F.n = n)
      (f : L.Isotopy (h ▸ F.link)) (S : LinkCobordism L (h ▸ F.link)), S.IsTrackOf f := by
  obtain ⟨X, F, h, hiso⟩ := exists_isotopicB_frame L
  obtain ⟨f, hf⟩ := hiso.exists_isotopy
  exact ⟨X, F, h, f, f.exists_isTrackOf_of_toFun_one hf⟩

/-- **Every link of `S³` has an isotopy to the link of the sphere associated to a drawn record.** -/
theorem exists_frame_sphereIsotopy
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (X : BarNatan.OrientedTangleDiagram []) (F : Frame X.toCode) (h : F.n = n),
      Nonempty (L.Isotopy
        (h ▸ F.link : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n).associatedSphereLink) := by
  obtain ⟨k, hk⟩ := L.exists_isotopic_toSphere
  obtain ⟨X, F, h, hiso⟩ := exists_isotopicB_frame k
  have he : ∀ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, K.associatedSphereLink = K.toSphere :=
    fun K => Link.ext fun i t => by rw [Isotopy.associatedSphereLink_coe, Link.toSphere_apply]
  obtain ⟨f, -⟩ := (hk.trans hiso.toSphere).exists_isotopy
  exact ⟨X, F, h, ⟨(he _).symm ▸ f⟩⟩

end Knot.Link

end
