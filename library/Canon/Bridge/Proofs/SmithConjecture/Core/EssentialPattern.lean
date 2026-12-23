/-
A disc pattern from a singular disc with essential rim.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.CutLabels
import Canon.Bridge.Proofs.SmithConjecture.Core.Numbering
import Canon.Bridge.Proofs.SmithConjecture.Core.RimLabels
import Canon.Bridge.Proofs.SmithConjecture.Exchange.DiscReduced
import Canon.Other.Proofs.Lemmas.Manifold.PL.LoopTheorem
import Canon.Other.Proofs.Lemmas.Manifold.PL.SingularDisc

/-!
# The class of disc patterns is not empty

A singular disc with rim not null-homotopic in the boundary gives by the loop theorem an embedded
one, whose pattern is acyclic and admits no labels in the fundamental groups of the translates of
the boundary; so one of its parts is a disc pattern.

## Main results

* `SmithConjecture.IsNumbering.exists_isDisc`: a disc pattern.
-/

open Set Function Topology

noncomputable section

namespace SmithConjecture

open Canon Exchange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → E} {p : ℕ} {W : Set E}
  {T : Triangulation W} {L : (Fin T.numVertices → ℝ) →L[ℝ] E}
  {σ : Equiv.Perm (Fin T.numVertices)}

/-- **A disc pattern**: a singular disc of `W` with rim not null-homotopic in the boundary gives
a disc pattern for the labels in the translates. -/
theorem IsNumbering.exists_isDisc (h : IsNumbering g p W T L σ)
    (φ : C(plBoundary 3 T.geometricComplex.space, plBoundary 3 T.geometricComplex.space))
    {f : (Fin 2 → ℝ) → E} (hf : ContinuousOn f (plBall 2)) (hfW : MapsTo f (plBall 2) W)
    (hrim : ∀ w : plSphere 1, f w ∈ plBoundary 3 W)
    (hne : ∀ δ : C(plSphere 1, plBoundary 3 W), (∀ w, (δ w : E) = f w) → ¬ δ.Nullhomotopic) :
    ∃ P : T.tetraComplex.Pattern,
      Exchange.IsDisc (fun a b ↦ translateLabel φ (unitVertex a) (unitVertex b)) P := by
  classical
  have hX := h.manifold
  -- pull the disc back to the realisation
  let f' : (Fin 2 → ℝ) → Fin T.numVertices → ℝ := fun q ↦
    if hq : f q ∈ W then T.spaceHomeo.symm ⟨f q, hq⟩ else 0
  have hf'X : MapsTo f' (plBall 2) T.geometricComplex.space := fun q hq ↦ by
    simp only [f', dif_pos (hfW hq)]
    exact Subtype.coe_prop _
  have hLf : ∀ q ∈ plBall 2, L (f' q) = f q := fun q hq ↦ by
    simp only [f', dif_pos (hfW hq), ← h.coe_spaceHomeo, Homeomorph.apply_symm_apply]
  have hf' : ContinuousOn f' (plBall 2) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (T.spaceHomeo.symm.continuous.comp
      (hf.domRestrict.subtype_mk fun q ↦ hfW q.2))).congr fun q ↦ by
        simp [f', Set.domRestrict, dif_pos (hfW q.2)]
  have hf'rim : MapsTo f' (plSphere 1) (plBoundary 3 T.geometricComplex.space ∩ univ) :=
    fun q hq ↦
    ⟨(h.mem_plBoundary_iff _ (hf'X (plSphere_subset_plBall 1 hq))).2
      (by rw [hLf q (plSphere_subset_plBall 1 hq)]; exact hrim ⟨q, hq⟩), mem_univ _⟩
  obtain ⟨f₁, hf₁, hf₁X, hseg⟩ := exists_piecewiseAffine_singular_disc
    T.finite_faces_geometricComplex hX isOpen_univ hf' hf'X hf'rim
  have hf₁rim : ∀ w : plSphere 1, f₁ w ∈ plBoundary 3 T.geometricComplex.space ∩ univ :=
    fun w ↦
    hseg w w.2 (right_mem_segment ℝ _ _)
  let ρ : C((plBoundary 3 T.geometricComplex.space ∩ univ : Set (Fin T.numVertices → ℝ)),
      plBoundary 3 T.geometricComplex.space) :=
    ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩
  obtain ⟨j, hj, hess⟩ := exists_isPLDiscIn_isEssential T.finite_faces_geometricComplex hX
    isOpen_univ ρ hf₁ hf₁X hf₁rim fun δ hδ hnull ↦ by
      -- the rims are homotopic in the boundary of `W`
      let toW : C(plBoundary 3 T.geometricComplex.space, plBoundary 3 W) :=
        ⟨fun x ↦ ⟨L x, (h.mem_plBoundary_iff _ x.2.1).1 x.2⟩,
          (L.continuous.comp continuous_subtype_val).subtype_mk _⟩
      have hc : Continuous fun w : plSphere 1 ↦ f w :=
        (hf.mono (plSphere_subset_plBall 1)).domRestrict
      refine hne ⟨fun w ↦ ⟨f w, hrim w⟩, hc.subtype_mk _⟩ (fun w ↦ rfl) ?_
      obtain ⟨c, hc'⟩ := hnull.comp_right toW
      refine ⟨c, ContinuousMap.Homotopic.trans ?_ hc'⟩
      have hmem : ∀ q : unitInterval × plSphere 1,
          (1 - (q.1 : ℝ)) • f' q.2 + (q.1 : ℝ) • f₁ q.2 ∈
            plBoundary 3 T.geometricComplex.space ∩ univ := fun q ↦
        hseg _ q.2.2 ⟨_, _, by linarith [q.1.2.2], q.1.2.1, by ring, rfl⟩
      have hcf' : Continuous fun q : unitInterval × plSphere 1 ↦ f' q.2 :=
        (hf'.mono (plSphere_subset_plBall 1)).domRestrict.comp continuous_snd
      have hcf₁ : Continuous fun q : unitInterval × plSphere 1 ↦ f₁ q.2 :=
        (hf₁.1.mono (plSphere_subset_plBall 1)).domRestrict.comp continuous_snd
      exact ⟨{
        toFun := fun q ↦ toW ⟨_, (hmem q).1⟩
        continuous_toFun := toW.continuous.comp
          ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul hcf').add
            ((continuous_subtype_val.comp continuous_fst).smul hcf₁)).subtype_mk _)
        map_zero_left := fun w ↦ Subtype.ext (by
          show L _ = f w
          simp [hLf _ (plSphere_subset_plBall 1 w.2)])
        map_one_left := fun w ↦ Subtype.ext (by
          show L _ = (toW (δ w) : E)
          rw [hδ w]
          show L ((1 - ((1 : unitInterval) : ℝ)) • f' w + ((1 : unitInterval) : ℝ) • f₁ w) =
            L (f₁ w)
          simp) }⟩
  rw [inter_univ] at hj
  have hess' : IsEssential (plBoundary 3 T.geometricComplex.space) (ContinuousMap.id _)
      (j '' plSphere 1) := by
    obtain ⟨hS, hn⟩ := hess
    exact ⟨hS.trans inter_subset_left, fun hn' ↦ hn hn'⟩
  obtain ⟨K', hh, j', hK', hsub, hne', hj', hess'', U, hU, hD⟩ := exists_disc_eq_zero_set
    T.finite_faces_geometricComplex hX ⟨univ, isOpen_univ, (inter_univ _).symm⟩ _ hj hess'
  set D := j' '' plBall 2 with hDdef
  have C : T.IsDiscCut K' hh D := ⟨hX, hsub, hK', hne',
    (isCompact_plBall 2).image_of_continuousOn hj'.isPiecewiseAffineOn.1, U, hU,
    by rw [hsub.space_eq]; exact hD⟩
  -- the disc is contractible
  have hconv := convex_plBall 2
  have : CompactSpace (plBall 2) := isCompact_iff_compactSpace.1 (isCompact_plBall 2)
  have : ContractibleSpace (plBall 2) := hconv.contractibleSpace ⟨0, by simp [plBall]⟩
  have : LocallyPathConnectedSpace (plBall 2) := hconv.locallyPathConnectedSpace
  let e : plBall 2 ≃ₜ D := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn j' (plBall 2) hj'.injOn)
    ((continuousOn_iff_continuous_domRestrict.1 hj'.isPiecewiseAffineOn.1).subtype_mk _)
  have : ContractibleSpace D := e.symm.contractibleSpace
  have : LocallyPathConnectedSpace D := e.symm.isOpenEmbedding.locallyPathConnectedSpace
  obtain ⟨y₀, hy₀⟩ := exists_forall_not_isRimLabel C hj' hDdef.symm hess''
  obtain ⟨Q, hQ, -⟩ := exists_isDisc_weight_le
    (g := fun a b ↦ translateLabel φ (unitVertex a) (unitVertex b)) C.isAcyclic_pattern
    fun l hl ↦ hy₀ (fun x ↦ l x 0 y₀) fun F x hi hb a b ha hb' ↦
      congrFun (congrFun (hl F x hi hb a b ha hb') 0) y₀
  exact ⟨Q, hQ⟩

end SmithConjecture
