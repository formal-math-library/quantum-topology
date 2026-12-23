/-
The Euler characteristic of interior sums.
-/
import Canon.Bordism.StablyDiffeomorphic
import Canon.Lemmas.Bordism.EulerChar
import Canon.Lemmas.Bordism.EulerCharExamples
import Canon.Lemmas.Bordism.GluckCriterion.SumExists
import Canon.Lemmas.Bordism.StableInvariance.Sum
import Canon.Lemmas.SingularHomology.EulerAdditivity
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.SingularHomology.EulerUnion

/-!
# The Euler characteristic of interior sums

Removing a point of a four-dimensional manifold which is the centre of a ball lowers the Euler
characteristic by one.  So an interior sum with `S` has the Euler characteristic of the bordism
plus that of `S` less two, and each sum with `S² × S²` adds two.

## Main results

* `BordismB.IsInteriorSum.eulerCharacteristic_add_two`.
* `BordismB.IsStablyDiffeomorphic.eulerCharacteristic_eq`: stably diffeomorphic bordisms have
  the same Euler characteristic.
* `BordismB.IsSphereProductSum.not_isStablyDiffeomorphic`: a bordism is not stably diffeomorphic
  to its sum with `S² × S²`.
-/

open Set Function Topology Metric Module AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace AlgebraicTopology

/-- The sphere of dimension `d` has Euler characteristic `1 + (-1) ^ d`. -/
theorem eulerCharacteristic_unitSphere (d : ℕ) :
    eulerCharacteristic (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) = 1 + (-1) ^ d := by
  rw [← eulerCharacteristic_eq_of_homeomorph (Homeomorph.punitProd.{0} _),
    ((isHomologyFinite_of_contractibleSpace (X := PUnit.{1})).prod_sphere d).2,
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace PUnit.{1}, one_mul]

end AlgebraicTopology

namespace BordismB

/-- The space `ℝ⁴` without the origin has homology of finite type and Euler characteristic
zero. -/
theorem isHomologyFinite_punctured :
    IsHomologyFinite ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) 5 ∧
      eulerCharacteristic ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) = 0 := by
  obtain ⟨e⟩ := Metric.nonempty_homotopyEquiv_compl_zero_sphere
    (F := EuclideanSpace ℝ (Fin 4))
  refine ⟨(isHomologyFinite_sphere 3).of_homotopyEquiv e, ?_⟩
  rw [eulerCharacteristic_eq_of_homotopyEquiv e, eulerCharacteristic_unitSphere]
  norm_num

/-- Removing the centre of an embedded ball from a space with homology of finite type lowers the
Euler characteristic by one and keeps the homology of finite type. -/
theorem eulerCharacteristic_puncture {X : Type} [TopologicalSpace X] [T2Space X] {N : ℕ}
    (hX : IsHomologyFinite X N) {i : EuclideanSpace ℝ (Fin 4) → X} (hi : IsOpenEmbedding i) :
    IsHomologyFinite ↥({i 0}ᶜ : Set X) (max N 5) ∧
      eulerCharacteristic X = eulerCharacteristic ↥({i 0}ᶜ : Set X) + 1 := by
  have hcov : interior ({i 0}ᶜ : Set X) ∪ interior (range i) = univ := by
    rw [isOpen_compl_singleton.interior_eq, hi.isOpen_range.interior_eq]
    exact eq_univ_of_forall fun x => (em (x = i 0)).symm.imp id fun e => ⟨0, e.symm⟩
  let eI : ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) ≃ₜ ↥(({i 0}ᶜ : Set X) ∩ range i) :=
    (hi.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph.trans (Homeomorph.setCongr (by
      rw [range_comp, Subtype.range_val, image_compl_eq_range_sdiff_image hi.injective,
        image_singleton, inter_comm]
      rfl))
  obtain ⟨hP, hP0⟩ := isHomologyFinite_punctured
  have hU := IsHomologyFinite.left_of_cover hcov (hX.mono (le_max_left N 5))
    ((hP.mono (le_max_right N 5)).of_homeomorph eI)
  have hB : IsHomologyFinite ↥(range i) 1 :=
    isHomologyFinite_of_contractibleSpace.of_homeomorph hi.isEmbedding.toHomeomorph
  refine ⟨hU, ?_⟩
  rw [(IsHomologyFinite.of_cover _ _ hcov hU (hB.mono (by omega))
      ((hP.mono (le_max_right N 5)).of_homeomorph eI)).2,
    ← eulerCharacteristic_eq_of_homeomorph hi.isEmbedding.toHomeomorph,
    ← eulerCharacteristic_eq_of_homeomorph eI, hP0,
    eulerCharacteristic_eq_one_of_contractibleSpace (EuclideanSpace ℝ (Fin 4))]
  ring

/-- A map which is a local diffeomorphism and injective off a point is an open embedding
there. -/
theorem isOpenEmbedding_off_point {E H M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T1Space M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    {j : M → N} {p : M} (hd : IsLocalDiffeomorphOn I I ∞ j {p}ᶜ) (hi : InjOn j {p}ᶜ) :
    IsOpenEmbedding fun x : ↥({p}ᶜ : Set M) => j x := by
  let P : TopologicalSpace.Opens M := ⟨{p}ᶜ, isOpen_compl_singleton⟩
  have h : IsLocalDiffeomorph I I ∞ fun x : P => j x := fun x =>
    IsLocalDiffeomorphAt.comp _ _ (Manifold.isLocalDiffeomorph_subtype_val P x) (hd x)
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap h.contMDiff.continuous
    (fun x y e => Subtype.ext (hi x.2 y.2 e)) h.isOpenMap

variable {A B : ClosedOrientedManifold 3}
  {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
  {W W' : BordismB A B}

/-- An interior sum with `S` has the Euler characteristic of the bordism plus that of `S`, less
two. -/
theorem IsInteriorSum.eulerCharacteristic_add_two (h : IsInteriorSum S W W') :
    eulerCharacteristic W'.carrier + 2 =
      eulerCharacteristic W.carrier + eulerCharacteristic S.carrier := by
  obtain ⟨o, i₁, i₂, j₁, j₂, hd⟩ := h.exists_sumData
  obtain ⟨N₁, f₁⟩ := W.exists_isHomologyFinite
  obtain ⟨N₂, f₂⟩ := S.exists_isHomologyFinite
  obtain ⟨g₁, e₁⟩ := eulerCharacteristic_puncture f₁
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hd.left.contMDiff.continuous hd.left_inj
      hd.left.isOpenMap)
  obtain ⟨g₂, e₂⟩ := eulerCharacteristic_puncture f₂
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hd.right.contMDiff.continuous hd.right_inj
      hd.right.isOpenMap)
  have hj₁ := isOpenEmbedding_off_point hd.smooth₁ hd.injOn₁
  have hj₂ := isOpenEmbedding_off_point hd.smooth₂ hd.injOn₂
  have hne : ∀ v : ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))), i₁ v ≠ i₁ 0 := fun v e =>
    v.2 (hd.left_inj e)
  have hneck : IsEmbedding fun v : ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) => j₁ (i₁ v) :=
    hj₁.isEmbedding.comp (IsEmbedding.codRestrict
      ((IsOpenEmbedding.of_continuous_injective_isOpenMap hd.left.contMDiff.continuous hd.left_inj
        hd.left.isOpenMap).isEmbedding.comp IsEmbedding.subtypeVal) _ hne)
  let eU := hj₁.isEmbedding.toHomeomorph
  let eV := hj₂.isEmbedding.toHomeomorph
  have hr₁ : range (fun x : ↥({i₁ 0}ᶜ : Set W.carrier) => j₁ x) = j₁ '' {i₁ 0}ᶜ :=
    (image_eq_range _ _).symm
  have hr₂ : range (fun x : ↥({i₂ 0}ᶜ : Set S.carrier) => j₂ x) = j₂ '' {i₂ 0}ᶜ :=
    (image_eq_range _ _).symm
  let eI : ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) ≃ₜ
      ↥(range (fun x : ↥({i₁ 0}ᶜ : Set W.carrier) => j₁ x) ∩
        range (fun x : ↥({i₂ 0}ᶜ : Set S.carrier) => j₂ x)) :=
    hneck.toHomeomorph.trans (Homeomorph.setCongr (by
      rw [hr₁, hr₂, hd.inter, ← image_comp]
      exact (image_eq_range (j₁ ∘ i₁) _).symm))
  obtain ⟨hP, hP0⟩ := isHomologyFinite_punctured
  let N := max (max N₁ 5) (max N₂ 5)
  have key := (IsHomologyFinite.of_cover _ _
    (by rw [hj₁.isOpen_range.interior_eq, hj₂.isOpen_range.interior_eq, hr₁, hr₂]; exact hd.cover)
    ((g₁.mono (le_max_left _ _ : _ ≤ N)).of_homeomorph eU)
    ((g₂.mono (le_max_right _ _ : _ ≤ N)).of_homeomorph eV)
    ((hP.mono (((le_max_right _ _).trans (le_max_left _ _)) : 5 ≤ N)).of_homeomorph eI)).2
  rw [← eulerCharacteristic_eq_of_homeomorph eU, ← eulerCharacteristic_eq_of_homeomorph eV,
    ← eulerCharacteristic_eq_of_homeomorph eI, hP0] at key
  rw [key, e₁, e₂]
  ring

/-- A sum with `S² × S²` adds two to the Euler characteristic. -/
theorem IsSphereProductSum.eulerCharacteristic_eq (h : W.IsSphereProductSum W') :
    eulerCharacteristic W'.carrier = eulerCharacteristic W.carrier + 2 := by
  obtain ⟨S, ψ, -, hs⟩ := h
  have := hs.eulerCharacteristic_add_two
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph ψ.toHomeomorph,
    ((isHomologyFinite_sphere 2).prod_sphere 2).2, eulerCharacteristic_unitSphere] at this
  norm_num at this
  linarith

/-- Stabilising `n` times adds `2 n` to the Euler characteristic. -/
theorem IsStabilisation.eulerCharacteristic_eq :
    ∀ {n : ℕ} {W V : BordismB A B}, IsStabilisation n W V →
      eulerCharacteristic V.carrier = eulerCharacteristic W.carrier + 2 * n
  | 0, _, _, h => by simp [Equiv.eulerCharacteristic_eq h]
  | n + 1, _, _, ⟨U, hU, hs⟩ => by
    rw [hs.eulerCharacteristic_eq, IsStabilisation.eulerCharacteristic_eq hU]
    push_cast
    ring

/-- Stably diffeomorphic bordisms have the same Euler characteristic. -/
theorem IsStablyDiffeomorphic.eulerCharacteristic_eq (h : W.IsStablyDiffeomorphic W') :
    eulerCharacteristic W.carrier = eulerCharacteristic W'.carrier := by
  obtain ⟨n, V, V', hV, hV', he⟩ := h
  linarith [hV.eulerCharacteristic_eq, hV'.eulerCharacteristic_eq,
    Equiv.eulerCharacteristic_eq he]

/-- A bordism is not stably diffeomorphic to its sum with `S² × S²`. -/
theorem IsSphereProductSum.not_isStablyDiffeomorphic (h : W.IsSphereProductSum W') :
    ¬ W.IsStablyDiffeomorphic W' := fun hs => by
  linarith [hs.eulerCharacteristic_eq, h.eulerCharacteristic_eq]

end BordismB
