/-
The Euler characteristic of a gluing of bordisms.
-/
import Canon.Lemmas.Bordism.GluingTransport
import Canon.Lemmas.Manifold.CompactHomologyFinite

/-!
# The Euler characteristic of a gluing of bordisms

Let `X` be a gluing of the bordisms `W₁` and `W₂` along the closed manifold `N`.  Then
`χ(X) + χ(N) = χ(W₁) + χ(W₂)` (`BordismB.IsGluing.eulerCharacteristic_add`), for the Euler
characteristic `AlgebraicTopology.eulerCharacteristic` of singular homology.

The proof is the Mayer–Vietoris sequence of the cover of `X` by the two open sets
`h.leftNhd` and `h.rightNhd`: the first piece with the near part of the collar of the second, and
the second piece with the near part of the collar of the first.  The collapse of the two collars
of the seam retracts the first set to `W₁`, the second to `W₂` and their intersection to `N`, so
the three sets are homotopy equivalent to `W₁`, `W₂` and `N`
(`ContinuousMap.Homotopy.equivOfEmbedding`), whose homology is of finite type since they are
compact manifolds (`BordismB.exists_isHomologyFinite`).
-/

open Set Function Manifold Topology AlgebraicTopology
open scoped unitInterval

noncomputable section

/-- Let `K` be a homotopy from the identity of `X` to a map `E`, and `U` a subset of `X` which
every stage of `K` maps into itself.  Let `j : Y → X` be an embedding into `U` whose range
contains `E U`, such that `K` moves the points `j y` as a homotopy `F` of the identity of `Y`
moves the points `y`.  Then `U` is homotopy equivalent to `Y`: the equivalence is `E`, read in
`Y`, and its inverse is `j`. -/
def ContinuousMap.Homotopy.equivOfEmbedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {E : C(X, X)} (K : (ContinuousMap.id X).Homotopy E) {U : Set X}
    (hU : ∀ τ, ∀ x ∈ U, K (τ, x) ∈ U) {j : C(Y, X)} (hj : IsEmbedding j) (hjU : ∀ y, j y ∈ U)
    (hE : ∀ x ∈ U, E x ∈ range j) {c : C(Y, Y)} (F : (ContinuousMap.id Y).Homotopy c)
    (hKF : ∀ τ y, K (τ, j y) = j (F (τ, y))) : ContinuousMap.HomotopyEquiv ↥U Y where
  toFun := (E.comp ⟨Subtype.val, continuous_subtype_val⟩).liftOfEmbedding hj fun x => hE x.1 x.2
  invFun := ⟨fun y => ⟨j y, hjU y⟩, j.continuous.subtype_mk _⟩
  left_inv := by
    refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun q => ⟨K (q.1, q.2.1), hU q.1 q.2.1 q.2.2⟩,
      (K.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩, fun x => ?_, fun x => ?_⟩⟩
    · exact Subtype.ext (K.apply_zero x.1)
    · refine Subtype.ext ?_
      change K (1, x.1) = j _
      rw [K.apply_one]
      exact (ContinuousMap.apply_liftOfEmbedding hj
        (E.comp ⟨Subtype.val, continuous_subtype_val⟩) (fun x => hE x.1 x.2) x).symm
  right_inv := by
    have hc : ((E.comp ⟨Subtype.val, continuous_subtype_val⟩).liftOfEmbedding hj
        fun x => hE x.1 x.2).comp ⟨fun y => ⟨j y, hjU y⟩, j.continuous.subtype_mk _⟩ = c := by
      ext y
      apply hj.injective
      refine (ContinuousMap.apply_liftOfEmbedding hj
        (E.comp ⟨Subtype.val, continuous_subtype_val⟩) (fun x => hE x.1 x.2) _).trans ?_
      change E (j y) = j (c y)
      rw [← K.apply_one, hKF, F.apply_one]
    rw [hc]
    exact ContinuousMap.Homotopic.symm ⟨F⟩

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- The integral homology of a closed manifold is of finite type. -/
theorem ClosedOrientedManifold.exists_isHomologyFinite (M : ClosedOrientedManifold m) :
    ∃ n, IsHomologyFinite M.carrier n :=
  exists_isHomologyFinite_of_compactSpace (𝓡 m) M.carrier

/-- The integral homology of a bordism is of finite type. -/
theorem exists_isHomologyFinite (W : BordismB M N) : ∃ n, IsHomologyFinite W.carrier n :=
  exists_isHomologyFinite_of_compactSpace (𝓡∂ (m + 1)) W.carrier

/-- The collapse profile keeps `[0, 1)` inside `[0, 1)` at the times of the unit interval. -/
theorem collapseProfile_lt_one {τ : ℝ} (h0 : 0 ≤ τ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    collapseProfile τ t < 1 := by
  have hmin : min (2 * t - 2) t ≤ 0 := (min_le_left _ _).trans (by linarith)
  rw [collapseProfile, max_eq_left hmin, mul_zero, add_zero]
  nlinarith

/-- The collapse of a collar keeps the near part `t < 1` of the collar inside itself. -/
theorem collarCollapse_mem_image {W : Type*} [TopologicalSpace W] [T2Space W] {L : Type*}
    [TopologicalSpace L] [CompactSpace L] {c : EuclideanHalfSpace 1 × L → W}
    (hc : IsOpenEmbedding c) (τ : I) {w : W} (hw : w ∈ c '' {q | halfLineCoord q.1 < 1}) :
    collarCollapse hc (τ, w) ∈ c '' {q | halfLineCoord q.1 < 1} := by
  obtain ⟨q, hq, rfl⟩ := hw
  rw [collarCollapse_apply]
  refine ⟨_, ?_, rfl⟩
  have h0 := collapseProfile_nonneg τ.2.1 τ.2.2 (halfLineCoord_nonneg q.1)
  change halfLineCoord (halfLineMap (collapseProfile τ) q.1) < 1
  rw [halfLineCoord_map h0]
  exact collapseProfile_lt_one τ.2.1 (halfLineCoord_nonneg q.1) hq

namespace IsGluing

variable {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂)

/-- The collapse of the two collars of the seam of a gluing, a homotopy of the identity. -/
def collapse :=
  h.homotopy (collarCollapse W₁.isOpenEmbedding_outCollar)
    (collarCollapse W₂.isOpenEmbedding_inCollar)
    (collarCollapse_apply_zero W₁.isOpenEmbedding_outCollar)
    (collarCollapse_apply_zero W₂.isOpenEmbedding_inCollar)

/-- The collapse moves the points of the first piece by the collapse of its out-collar. -/
theorem collapse_left (τ : I) (w : W₁.carrier) :
    h.collapse (τ, j₁ w) = j₁ (collarCollapse W₁.isOpenEmbedding_outCollar (τ, w)) :=
  h.homotopy_left _ _ _ _ τ w

/-- The collapse moves the points of the second piece by the collapse of its in-collar. -/
theorem collapse_right (τ : I) (w : W₂.carrier) :
    h.collapse (τ, j₂ w) = j₂ (collarCollapse W₂.isOpenEmbedding_inCollar (τ, w)) :=
  h.homotopy_right _ _ _ _ τ w

/-- The collapse keeps the neighbourhood of the first piece inside itself. -/
theorem collapse_mem_leftNhd (τ : I) {x : X.carrier} (hx : x ∈ h.leftNhd) :
    h.collapse (τ, x) ∈ h.leftNhd := by
  have hx' : x ∈ range j₁ ∪ range j₂ := h.range_union.symm ▸ mem_univ x
  rcases hx' with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [h.collapse_left]
    exact h.left_mem_leftNhd _
  · rw [h.collapse_right, h.right_mem_leftNhd_iff]
    exact collarCollapse_mem_image _ τ ((h.right_mem_leftNhd_iff w).1 hx)

/-- The collapse keeps the neighbourhood of the second piece inside itself. -/
theorem collapse_mem_rightNhd (τ : I) {x : X.carrier} (hx : x ∈ h.rightNhd) :
    h.collapse (τ, x) ∈ h.rightNhd := by
  have hx' : x ∈ range j₁ ∪ range j₂ := h.range_union.symm ▸ mem_univ x
  rcases hx' with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [h.collapse_left, h.left_mem_rightNhd_iff]
    exact collarCollapse_mem_image _ τ ((h.left_mem_rightNhd_iff w).1 hx)
  · rw [h.collapse_right]
    exact h.right_mem_rightNhd _

/-- The end of the collapse maps the neighbourhood of the first piece into the first piece. -/
theorem collapse_one_mem_range_left {x : X.carrier} (hx : x ∈ h.leftNhd) :
    h.collapse (1, x) ∈ range j₁ := by
  have hx' : x ∈ range j₁ ∪ range j₂ := h.range_union.symm ▸ mem_univ x
  rcases hx' with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [h.collapse_left]
    exact mem_range_self _
  · obtain ⟨q, hq, rfl⟩ := (h.right_mem_leftNhd_iff w).1 hx
    rw [h.collapse_right, collarCollapse_one_apply_of_le _ (le_of_lt hq), ← h.seam]
    exact mem_range_self _

/-- The end of the collapse maps the neighbourhood of the second piece into the second
piece. -/
theorem collapse_one_mem_range_right {x : X.carrier} (hx : x ∈ h.rightNhd) :
    h.collapse (1, x) ∈ range j₂ := by
  have hx' : x ∈ range j₁ ∪ range j₂ := h.range_union.symm ▸ mem_univ x
  rcases hx' with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := (h.left_mem_rightNhd_iff w).1 hx
    rw [h.collapse_left, collarCollapse_one_apply_of_le _ (le_of_lt hq), h.seam]
    exact mem_range_self _
  · rw [h.collapse_right]
    exact mem_range_self _

/-- The end of the collapse maps the intersection of the two neighbourhoods into the seam. -/
theorem collapse_one_mem_range_seam {x : X.carrier} (hx : x ∈ h.leftNhd ∩ h.rightNhd) :
    h.collapse (1, x) ∈ range (h.left.comp W₁.outEnd) := by
  have hx' : x ∈ range j₁ ∪ range j₂ := h.range_union.symm ▸ mem_univ x
  rcases hx' with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := (h.left_mem_rightNhd_iff w).1 hx.2
    rw [h.collapse_left, collarCollapse_one_apply_of_le _ (le_of_lt hq)]
    exact ⟨q.2, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := (h.right_mem_leftNhd_iff w).1 hx.1
    rw [h.collapse_right, collarCollapse_one_apply_of_le _ (le_of_lt hq), ← h.seam]
    exact ⟨q.2, rfl⟩

/-- The neighbourhood of the first piece in a gluing is homotopy equivalent to the first
piece. -/
def leftNhdEquiv : ContinuousMap.HomotopyEquiv ↥h.leftNhd W₁.carrier :=
  h.collapse.equivOfEmbedding (fun τ _ hx => h.collapse_mem_leftNhd τ hx) (j := h.left)
    h.isEmbedding_left h.left_mem_leftNhd
    (fun x hx => by
      rw [← h.collapse.apply_one]
      exact h.collapse_one_mem_range_left hx)
    (collarCollapse W₁.isOpenEmbedding_outCollar) h.collapse_left

/-- The neighbourhood of the second piece in a gluing is homotopy equivalent to the second
piece. -/
def rightNhdEquiv : ContinuousMap.HomotopyEquiv ↥h.rightNhd W₂.carrier :=
  h.collapse.equivOfEmbedding (fun τ _ hx => h.collapse_mem_rightNhd τ hx) (j := h.right)
    h.isEmbedding_right h.right_mem_rightNhd
    (fun x hx => by
      rw [← h.collapse.apply_one]
      exact h.collapse_one_mem_range_right hx)
    (collarCollapse W₂.isOpenEmbedding_inCollar) h.collapse_right

/-- The intersection of the neighbourhoods of the two pieces of a gluing is homotopy equivalent
to the seam. -/
def interNhdEquiv : ContinuousMap.HomotopyEquiv ↥(h.leftNhd ∩ h.rightNhd) N.carrier :=
  h.collapse.equivOfEmbedding
    (fun τ _ hx => ⟨h.collapse_mem_leftNhd τ hx.1, h.collapse_mem_rightNhd τ hx.2⟩)
    (j := h.left.comp W₁.outEnd)
    (h.isEmbedding_left.comp W₁.isClosedEmbedding_outCollar_zero.isEmbedding)
    (fun y => ⟨h.left_mem_leftNhd _, by
      change j₁ (W₁.outCollar (halfLineMk 0, y)) ∈ h.rightNhd
      rw [h.seam]
      exact h.right_mem_rightNhd _⟩)
    (fun x hx => by
      rw [← h.collapse.apply_one]
      exact h.collapse_one_mem_range_seam hx)
    (ContinuousMap.Homotopy.refl _)
    (fun τ y => by
      change h.collapse (τ, j₁ (W₁.outCollar (halfLineMk 0, y))) =
        j₁ (W₁.outCollar (halfLineMk 0, y))
      rw [h.collapse_left, collarCollapse_apply_zero])

/-- **The Euler characteristic of a gluing.**  If `X` is a gluing of the bordisms `W₁` and `W₂`
along `N`, then `χ(X) + χ(N) = χ(W₁) + χ(W₂)`. -/
theorem eulerCharacteristic_add (h : IsGluing W₁ W₂ X j₁ j₂) :
    eulerCharacteristic X.carrier + eulerCharacteristic N.carrier =
      eulerCharacteristic W₁.carrier + eulerCharacteristic W₂.carrier := by
  obtain ⟨n₁, f₁⟩ := W₁.exists_isHomologyFinite
  obtain ⟨n₂, f₂⟩ := W₂.exists_isHomologyFinite
  obtain ⟨n₃, f₃⟩ := N.exists_isHomologyFinite
  have key := (IsHomologyFinite.union_of_isOpen h.isOpen_leftNhd h.isOpen_rightNhd
    (N := max n₁ (max n₂ n₃))
    ((f₁.mono (le_max_left _ _)).of_homotopyEquiv h.leftNhdEquiv)
    ((f₂.mono ((le_max_left _ _).trans (le_max_right _ _))).of_homotopyEquiv h.rightNhdEquiv)
    ((f₃.mono ((le_max_right _ _).trans (le_max_right _ _))).of_homotopyEquiv
      h.interNhdEquiv)).2
  have hX : eulerCharacteristic X.carrier = eulerCharacteristic ↥(h.leftNhd ∪ h.rightNhd) := by
    rw [h.leftNhd_union_rightNhd]
    exact (eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ X.carrier)).symm
  rw [hX, key, eulerCharacteristic_eq_of_homotopyEquiv h.leftNhdEquiv,
    eulerCharacteristic_eq_of_homotopyEquiv h.rightNhdEquiv,
    eulerCharacteristic_eq_of_homotopyEquiv h.interNhdEquiv]
  ring

end IsGluing

end BordismB
