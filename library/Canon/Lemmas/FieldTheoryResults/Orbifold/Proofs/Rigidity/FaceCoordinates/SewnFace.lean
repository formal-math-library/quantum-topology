/-
Two tetrahedra sewn at a common face and changed near it.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.CommonCrossing

/-!
# A change near the barycentre of a common face

Two tetrahedra read together around the barycentre of their common face fill a neighbourhood of
it.  A map that is `Γ ∘ Φ` after the sewing is, in each of the two tetrahedra, `Φ` read in the
coordinates at the face.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.image_sew_mem_nhds`
* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_side_of_chart_eq_sew`
* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.changed_chart`
-/

open Set Filter Function Metric RibbonGraphB
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel
open scoped Topology ContDiff Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B}
  {a b : Fin T.card × Fin 4}

/-- The face of the side `up` of two sewn tetrahedra. -/
def sideFace {α : Type} (a b : α) (up : Bool) : α :=
  if up then b else a

/-- The sewing on either side. -/
theorem sew_side (hab : T.mate a = some b) (up : Bool) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12)) (h : 0 ≤ (sideEquiv up x).2.2) :
    T.sew a b x = T.chart (sideFace a b up).1
      (faceDiffeo (sideFace a b up).2 (sideEquiv up x)) := by
  cases up
  · exact T.sew_of_le a b (show x.2.2 ≤ 0 by simpa [sideEquiv, reflectEquiv_apply] using h)
  · rcases (show 0 ≤ x.2.2 by simpa [sideEquiv] using h).lt_or_eq with h' | h'
    · exact T.sew_of_lt a b h'
    · refine (T.sew_of_le a b h'.symm.le).trans ?_
      rw [show (x.1, x.2.1, -x.2.2) = x from Prod.ext rfl (Prod.ext rfl (by simp [← h']))]
      exact T.faceMap_mate hab hx h'.symm

/-- Each point is on one of the sides. -/
theorem exists_side (x : ℝ × ℝ × ℝ) : ∃ up, 0 ≤ (sideEquiv up x).2.2 := by
  rcases le_total 0 x.2.2 with h | h
  · exact ⟨true, by simpa [sideEquiv] using h⟩
  · exact ⟨false, by simpa [sideEquiv, reflectEquiv_apply] using h⟩

/-- A point inside a tetrahedron near a common face is on one side of it. -/
theorem exists_side_of_chart_eq_sew (hab : T.mate a = some b) {y p : ℝ × ℝ × ℝ} {k : Fin T.card}
    (hy : y ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12)) (hp : p ∈ openTetrahedron)
    (h : T.chart k p = T.sew a b y) :
    ∃ up, 0 < (sideEquiv up y).2.2 ∧ k = (sideFace a b up).1 ∧
      p = faceDiffeo (sideFace a b up).2 (sideEquiv up y) := by
  obtain ⟨up, h0⟩ := exists_side y
  have hmem := faceDiffeo_mem_openStar (sideFace a b up).2 (w := sideEquiv up y) (by
    rw [mem_ball_zero_iff, norm_sideEquiv, ← mem_ball_zero_iff]
    exact hy) h0
  rcases T.eq_of_chart_eq_chart (openTetrahedron_subset_openStar hp) hmem.1
      (h.trans (sew_side hab up hy h0)) with ⟨e1, e2⟩ | ⟨j, -, -, hj, -⟩
  · refine ⟨up, lt_of_le_of_ne h0 fun h0' => ?_, e1, e2⟩
    have := hp (sideFace a b up).2
    rw [e2, bary_faceDiffeo_self, ← h0', zero_div] at this
    exact lt_irrefl _ this
  · exact absurd hj (hp j).ne'

/-- The two tetrahedra fill a neighbourhood of the barycentre. -/
theorem image_sew_mem_nhds [T2Space W] (hab : T.mate a = some b) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 12) : T.sew a b '' closedBall 0 ρ ∈ 𝓝 (T.sew a b 0) := by
  have h12 : (0 : ℝ × ℝ × ℝ) ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12) := mem_ball_self (by norm_num)
  let X : Fin T.card → Set (ℝ × ℝ × ℝ) := fun k =>
    ⋃ (up : Bool) (_ : (sideFace a b up).1 = k),
      faceDiffeo (sideFace a b up).2 '' closedBall 0 ρ
  have hX : (⋃ k, T.chart k '' (X k ∩ closedTetrahedron)) ∈ 𝓝 (T.sew a b 0) := by
    refine exists_nhds_chart (T := T) X fun k p hp he => mem_nhdsWithin_of_mem_nhds ?_
    have hsew : T.sew a b 0 = T.chart a.1 (faceDiffeo a.2 0) := by
      have := sew_side hab false h12 (by simp)
      simpa [sideFace] using this
    have key : ∃ up, (sideFace a b up).1 = k ∧ p = faceDiffeo (sideFace a b up).2 0 := by
      rw [hsew] at he
      rcases T.eq_of_chart_eq_chart (faceDiffeo_mem_openStar a.2 h12 le_rfl) hp he.symm with
        ⟨e1, e2⟩ | ⟨j, j', hm, hj, hj', hb⟩
      · exact ⟨false, e1, e2.symm⟩
      · obtain ⟨rfl, -⟩ := eq_of_bary_faceDiffeo_eq_zero h12 hj
        obtain rfl : b = (k, j') := Option.some_injective _ (hab.symm.trans hm)
        refine ⟨true, rfl, bary_injective (funext fun i => ?_)⟩
        rcases Fin.eq_self_or_eq_succAbove j' i with rfl | ⟨m, rfl⟩
        · simp [sideFace, hj', bary_faceDiffeo_self]
        · rw [← hb m]
          simp [sideFace, bary_faceDiffeo_succAbove]
    obtain ⟨up, e1, rfl⟩ := key
    exact mem_of_superset ((faceDiffeo (sideFace a b up).2).toHomeomorph.isOpenMap.image_mem_nhds
      (closedBall_mem_nhds 0 hρ)) fun q hq => mem_iUnion.2 ⟨up, mem_iUnion.2 ⟨e1, hq⟩⟩
  refine mem_of_superset hX fun y hy => ?_
  obtain ⟨k, q, ⟨hqX, hq⟩, rfl⟩ := mem_iUnion.1 hy
  obtain ⟨up, hup⟩ := mem_iUnion.1 hqX
  obtain ⟨rfl, x, hx, rfl⟩ := mem_iUnion.1 hup
  have hx' : sideEquiv up x ∈ closedBall (0 : ℝ × ℝ × ℝ) ρ := by
    rw [mem_closedBall_zero_iff, norm_sideEquiv, ← mem_closedBall_zero_iff]
    exact hx
  refine ⟨sideEquiv up x, hx', ?_⟩
  rw [sew_side hab up (closedBall_subset_ball hρ' hx') ?_, sideEquiv_self]
  rw [sideEquiv_self]
  have := hq.1 (sideFace a b up).2
  rw [bary_faceDiffeo_self] at this
  linarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
  {B' : Set M} {T' : TetraSystem M B'} {a' b' : Fin T'.card × Fin 4}

/-- **The changed chart.**  Where `e ∘ sew` is `Γ ∘ Φ` the change is regular in a tetrahedron and
reads vectors at the face by `Φ`. -/
theorem changed_chart (hab : T'.mate a' = some b') {e : M → M}
    {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Ψ : ℝ × ℝ × ℝ → M} {R : ℝ} (hR : R ≤ 1 / 12)
    (heq : ∀ y ∈ ball (0 : ℝ × ℝ × ℝ) R, e (T'.sew a' b' y) = Ψ (Φ y)) (up : Bool)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ ball (0 : ℝ × ℝ × ℝ) R) (hpos : 0 < (sideEquiv up x).2.2)
    (hΦ : ContDiffAt ℝ 1 Φ x) (hΦb : Bijective (fderiv ℝ Φ x))
    (hΨ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 Ψ (Φ x))
    (hΨb : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) Ψ (Φ x))) :
    let p := faceDiffeo (sideFace a' b' up).2 (sideEquiv up x)
    (e ∘ T'.chart (sideFace a' b' up).1) p = Ψ (Φ x) ∧
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 (e ∘ T'.chart (sideFace a' b' up).1) p ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (e ∘ T'.chart (sideFace a' b' up).1) p) ∧
      ∀ y, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (e ∘ T'.chart (sideFace a' b' up).1) p
          (faceVector (sideFace a' b' up).2 (sideEquiv up y)) :
            EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) Ψ (Φ x) (fderiv ℝ Φ x y) := by
  intro p
  set c := sideFace a' b' up
  set A := fun q => sideEquiv up ((faceDiffeo c.2).symm q) with hA
  have hAp : A p = x := by simp [A, p, c, sideEquiv_self]
  have hev : (e ∘ T'.chart c.1) =ᶠ[𝓝 p] fun q => Ψ (Φ (A q)) := by
    have h1 : ∀ᶠ q in 𝓝 p, A q ∈ ball (0 : ℝ × ℝ × ℝ) R ∧ 0 < ((faceDiffeo c.2).symm q).2.2 :=
      (((sideEquiv up).continuous.comp (faceDiffeo c.2).symm.continuous).continuousAt
        |>.eventually_mem (isOpen_ball.mem_nhds (show A p ∈ ball _ R from hAp.symm ▸ hx))).and
      (((faceDiffeo c.2).symm.continuous.snd.snd).continuousAt.eventually_mem
        (isOpen_Ioi.mem_nhds (by simpa [p, c] using hpos)))
    filter_upwards [h1] with q ⟨hq, hq'⟩
    rw [← heq _ hq, Function.comp_apply, sew_side hab up (ball_subset_ball hR hq)
      (by rw [sideEquiv_self]; exact hq'.le), sideEquiv_self, Diffeomorph.apply_symm_apply]
  have hAd : HasFDerivAt A
      ((sideEquiv up : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).comp (faceInverse c.2)) p :=
    (sideEquiv up).hasFDerivAt.comp p (hasFDerivAt_faceDiffeo_symm _ p)
  have hΦA : HasFDerivAt (fun q => Φ (A q)) ((fderiv ℝ Φ x).comp
      ((sideEquiv up : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).comp (faceInverse c.2))) p := by
    have h1 := (hΦ.differentiableAt one_ne_zero).hasFDerivAt
    rw [← hAp] at h1
    have h2 := h1.comp p hAd
    rwa [hAp] at h2
  have hΦp : Φ (A p) = Φ x := congrArg Φ hAp
  have hmd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (fun q => Ψ (Φ (A q))) p
      ((mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) Ψ (Φ x)).comp ((fderiv ℝ Φ x).comp
        ((sideEquiv up : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).comp (faceInverse c.2)))) := by
    have h0 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) Ψ (Φ (A p)) := by
      rw [hΦp]
      exact hΨ.mdifferentiableAt one_ne_zero
    have h1 := h0.hasMFDerivAt.comp p hΦA.hasMFDerivAt
    rw [hΦp] at h1
    exact h1
  have hder := (hmd.congr_of_eventuallyEq hev).mfderiv
  refine ⟨hev.self_of_nhds.trans (congrArg Ψ hΦp), ?_, ?_, fun y => ?_⟩
  · refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    have h1 : ContDiffAt ℝ 1 (fun q => Φ (A q)) p := by
      rw [← hAp] at hΦ
      exact hΦ.comp p (((sideEquiv up).contDiff.comp
        (faceDiffeo c.2).symm.contMDiff.contDiff).of_le (by simp)).contDiffAt
    rw [← hΦp] at hΨ
    exact hΨ.comp p h1.contMDiffAt
  · rw [hder]
    exact hΨb.comp (hΦb.comp ((sideEquiv up).bijective.comp
      ⟨LeftInverse.injective (faceVector_faceInverse _),
        RightInverse.surjective (faceInverse_faceVector _)⟩))
  · rw [hder]
    show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) Ψ (Φ x) (fderiv ℝ Φ x (sideEquiv up
      (faceInverse c.2 (faceVector c.2 (sideEquiv up y))))) = _
    rw [faceInverse_faceVector, sideEquiv_self]

end FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

end
