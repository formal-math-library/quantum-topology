/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.LatticeScattering.Scale
import Canon.Lemmas.Cluster.Scattering.Cells

/-!
# Walls and diagrams in the coordinates of the exponents and of the walls

The walls and scattering diagrams of `Cluster.LatticeWall` and `Cluster.LatticeDiagram`, in the
coordinates of the exponents, correspond to those of `Cluster.Wall` and `Cluster.ScatteringDiagram`
by the linear map `Cluster.wallPoint`. The correspondence keeps the singular locus, the paths in
general position and their crossings.

## Main definitions

* `Cluster.IsWallScaling`: the condition on the multipliers.
* `Cluster.latticeWallEquiv`, `Cluster.latticeDiagramEquiv`: the correspondence.

## Main statements

* `Cluster.isWallScaling_latticeMultiplier`: an exchange matrix of full rank has such multipliers.
* `Cluster.isAdmissiblePath_wallPoint`, `Cluster.isCrossingList_wallPoint`.
-/

open Matrix
open scoped ContDiff

noncomputable section

namespace Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- The multipliers `e` make the exchange matrix `B`, skew-symmetrised by `d`, the matrix of fixed
data in the coordinates of the walls. -/
structure IsWallScaling (d : ex → ℕ+) (e : ι → ℕ+) (B : Matrix ι ex ℤ) : Prop where
  exists_mul_eq : ∃ L : ℕ, ∀ j : ex, (d j : ℕ) * e j = L
  skew : ∀ i j : ex, scaledMatrix e B i j = -scaledMatrix e B j i
  injective : Function.Injective (scaledMatrix e B).mulVec
  hasMultipliers : HasMultipliers (scaledMatrix e B) e

variable {d : ex → ℕ+} {e : ι → ℕ+} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- An exchange matrix of full rank that is skew-symmetrised by `d` becomes the matrix of fixed
data. -/
theorem isWallScaling_latticeMultiplier [DecidableEq ι] (hrank : Function.Injective B.mulVec)
    (hB : ∀ i j : ex, ((d i : ℕ) : ℤ) * B i j = -(((d j : ℕ) : ℤ) * B j i)) :
    IsWallScaling d (latticeMultiplier d) B := by
  have hL (j : ex) := congrArg (Nat.cast : ℕ → ℤ) (mul_latticeMultiplier d j)
  push_cast at hL
  have hB' (i j : ex) : ((latticeMultiplier d (j : ι) : ℕ) : ℤ) * B i j =
      -(((latticeMultiplier d (i : ι) : ℕ) : ℤ) * B j i) := by
    refine mul_left_cancel₀ (show ((d i : ℕ) : ℤ) * (d j : ℕ) ≠ 0 by simp) ?_
    linear_combination (((d i : ℕ) : ℤ) * B i j) * hL j + (((d j : ℕ) : ℤ) * B j i) * hL i +
      ((Finset.univ.lcm fun l : ex => (d l : ℕ) : ℕ) : ℤ) * hB i j
  refine ⟨⟨_, mul_latticeMultiplier d⟩, scaledMatrix_skew hB', fun v w hvw => ?_,
    hasMultipliers_scaledMatrix (fun i hi => dif_neg hi) hB'⟩
  rw [scaledMatrix_mulVec, scaledMatrix_mulVec] at hvw
  exact hrank (dualBasisHom_injective _ hvw)

/-- Scaled points span a space of the same dimension. -/
theorem finrank_span_wallPoint_image (e : ι → ℕ+) (s : Set (ι → ℝ)) :
    Module.finrank ℝ (Submodule.span ℝ (wallPoint e '' s)) =
      Module.finrank ℝ (Submodule.span ℝ s) := by
  have h : Submodule.span ℝ (wallPoint e '' s) =
      (Submodule.span ℝ s).map (wallPoint e).toLinearEquiv.toLinearMap := by
    rw [Submodule.map_span]
    rfl
  rw [h]
  exact LinearEquiv.finrank_map_eq (wallPoint e).toLinearEquiv _

/-- A scaled point lies on the hyperplane of `n` if the point lies on that of the `n j * d j`. -/
theorem IsWallScaling.intPairing_eq_zero_iff (h : IsWallScaling d e B) {n : ex →₀ ℕ}
    (hn : Finset.univ.gcd n = 1) (x : ι → ℝ) :
    intPairing (wallNormal n) (wallPoint e x) = 0 ↔
      ∑ j : ex, (n j * (d j : ℕ) : ℝ) * x j = 0 := by
  obtain ⟨L, hL⟩ := h.exists_mul_eq
  obtain ⟨j, -⟩ := Finsupp.ne_iff.1 (ne_zero_of_gcd_eq_one hn)
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hL j ▸ mul_ne_zero (d j).ne_zero (e j).ne_zero)
  have hD : (multiplierLcm e : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (multiplierLcm_ne_zero e)
  rw [← mul_right_inj' hL0, mul_zero, mul_intPairing_wallNormal_wallPoint hL, mul_eq_zero,
    or_iff_right hD]

/-- The walls of the two coordinates correspond by scaling their supports. -/
def latticeWallEquiv (h : IsWallScaling d e B) : LatticeWall d k ≃ Wall (scaledMatrix e B) k where
  toFun W :=
    { support := wallPoint e '' W.support
      normal := W.exponent
      series := W.series
      skew := h.skew
      injective := h.injective
      normal_primitive := W.exponent_primitive
      series_constantCoeff := W.series_constantCoeff
      support_polyhedral := by
        classical
        obtain ⟨S, hS⟩ := W.support_polyhedral
        have hD : (0 : ℝ) < multiplierLcm e :=
          Nat.cast_pos.2 (Nat.pos_of_ne_zero (multiplierLcm_ne_zero e))
        refine ⟨S.image fun c i => ((e i : ℕ) : ℤ) * c i, Set.ext fun y => ?_⟩
        obtain ⟨x, rfl⟩ := (wallPoint e).surjective y
        rw [(wallPoint e).injective.mem_set_image]
        simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_image, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂, Set.mem_preimage, Set.mem_Ici,
          intPairing_mul_wallPoint, mul_nonneg_iff_of_pos_left hD]
        refine ⟨fun hx => ⟨(h.intPairing_eq_zero_iff W.exponent_primitive x).2
          (W.support_subset x hx), ?_⟩, fun hx => ?_⟩
        · rw [hS] at hx
          exact hx
        · rw [hS]
          exact hx.2
      support_dim := by rw [finrank_span_wallPoint_image, W.support_dim] }
  invFun V :=
    { support := wallPoint e ⁻¹' V.support
      exponent := V.normal
      series := V.series
      exponent_primitive := V.normal_primitive
      series_constantCoeff := V.series_constantCoeff
      support_subset := fun x hx => (h.intPairing_eq_zero_iff V.normal_primitive x).1
        (V.intPairing_eq_zero hx)
      support_polyhedral := by
        classical
        obtain ⟨S, hS⟩ := V.support_polyhedral
        refine ⟨(insert (wallNormal V.normal) (insert (-wallNormal V.normal) S)).image
          (dualBasisPoint e), Set.ext fun x => ?_⟩
        rw [hS]
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, Set.mem_Ici,
          Set.mem_ofPred_eq, Finset.forall_mem_image, Finset.forall_mem_insert,
          ← intPairing_wallPoint, intPairing_neg_left, wallHyperplane]
        constructor
        · rintro ⟨h0, h1⟩
          exact ⟨h0.ge, by rw [h0, neg_zero], h1⟩
        · rintro ⟨h0, h1, h2⟩
          exact ⟨le_antisymm (neg_nonneg.1 h1) h0, h2⟩
      support_dim := by
        rw [← finrank_span_wallPoint_image e, Set.image_preimage_eq _ (wallPoint e).surjective,
          V.support_dim] }
  left_inv W := by
    obtain ⟨s, a, f, h1, h2, h3, h4, h5⟩ := W
    simp only [LatticeWall.mk.injEq, and_true]
    exact Set.preimage_image_eq _ (wallPoint e).injective
  right_inv V := by
    obtain ⟨s, a, f, h1, h2, h3, h4, h5, h6⟩ := V
    simp only [Wall.mk.injEq, and_true]
    exact Set.image_preimage_eq _ (wallPoint e).surjective

/-- A wall has the same exponent in the two coordinates. -/
theorem latticeWallEquiv_normal (h : IsWallScaling d e B) (W : LatticeWall d k) :
    (latticeWallEquiv h W).normal = W.exponent := rfl

/-- A wall has the same function in the two coordinates. -/
theorem latticeWallEquiv_series (h : IsWallScaling d e B) (W : LatticeWall d k) :
    (latticeWallEquiv h W).series = W.series := rfl

/-- A scaled point lies on the scaled wall if the point lies on the wall. -/
theorem wallPoint_mem_wall (h : IsWallScaling d e B) (W : LatticeWall d k)
    (x : ι → ℝ) : wallPoint e x ∈ (latticeWallEquiv h W).support ↔ x ∈ W.support :=
  (wallPoint e).injective.mem_set_image

/-- The orders to which a wall is not trivial. -/
theorem nontrivialAt_latticeWallEquiv (h : IsWallScaling d e B) (W : LatticeWall d k) (N : ℕ) :
    (latticeWallEquiv h W).NontrivialAt N ↔ W.IsNontrivial (N + 1) := by
  simp only [Wall.NontrivialAt, LatticeWall.IsNontrivial, Nat.lt_succ_iff, latticeWallEquiv_normal,
    latticeWallEquiv_series]

/-- The diagrams of the two coordinates correspond by scaling the supports of their walls. -/
def latticeDiagramEquiv (h : IsWallScaling d e B) :
    LatticeDiagram d k ≃ ScatteringDiagram (scaledMatrix e B) k where
  toFun 𝔇 :=
    { walls := (latticeWallEquiv h).symm ⁻¹' 𝔇.walls
      finite_nontrivialAt := fun N => by
        refine ((𝔇.finite_isNontrivial (N + 1)).image (latticeWallEquiv h)).subset fun V hV => ?_
        refine ⟨(latticeWallEquiv h).symm V, ⟨hV.1, ?_⟩, (latticeWallEquiv h).apply_symm_apply V⟩
        rw [← nontrivialAt_latticeWallEquiv h, Equiv.apply_symm_apply]
        exact hV.2 }
  invFun 𝔇 :=
    { walls := latticeWallEquiv h ⁻¹' 𝔇.walls
      finite_isNontrivial := fun K => by
        refine ((𝔇.finite_nontrivialAt K).preimage (latticeWallEquiv h).injective.injOn).subset
          fun W hW => ⟨hW.1, (nontrivialAt_latticeWallEquiv h W K).2 ?_⟩
        obtain ⟨j, hj, hjK, hc⟩ := hW.2
        exact ⟨j, hj, hjK.trans (Nat.lt_succ_self K), hc⟩ }
  left_inv 𝔇 := by
    obtain ⟨w, hw⟩ := 𝔇
    simp only [LatticeDiagram.mk.injEq]
    exact (latticeWallEquiv h).preimage_symm_preimage w
  right_inv 𝔇 := by
    obtain ⟨w, hw⟩ := 𝔇
    simp only [ScatteringDiagram.mk.injEq]
    exact (latticeWallEquiv h).symm_preimage_preimage w

variable (h : IsWallScaling d e B) (𝔇 : LatticeDiagram d k)

/-- The walls of the scaled diagram. -/
theorem mem_scaled_walls (W : LatticeWall d k) :
    latticeWallEquiv h W ∈ (latticeDiagramEquiv h 𝔇).walls ↔ W ∈ 𝔇.walls := by
  change (latticeWallEquiv h).symm (latticeWallEquiv h W) ∈ 𝔇.walls ↔ _
  rw [Equiv.symm_apply_apply]

/-- A scaled point lies on the scaled diagram if the point lies on a wall. -/
theorem wallPoint_mem_support (x : ι → ℝ) :
    wallPoint e x ∈ (latticeDiagramEquiv h 𝔇).support ↔ ∃ W ∈ 𝔇.walls, x ∈ W.support := by
  simp only [ScatteringDiagram.support, Set.mem_iUnion₂, exists_prop,
    (latticeWallEquiv h).surjective.exists, mem_scaled_walls, wallPoint_mem_wall]

/-- A scaled point lies on the singular locus of the scaled diagram if the point lies on that of
the diagram. -/
theorem wallPoint_mem_singularLocus (x : ι → ℝ) :
    wallPoint e x ∈ (latticeDiagramEquiv h 𝔇).singularLocus ↔ x ∈ 𝔇.singularLocus := by
  have h1 (W : LatticeWall d k) :
      wallPoint e x ∈ intrinsicFrontier ℝ (latticeWallEquiv h W).support ↔
        x ∈ intrinsicFrontier ℝ W.support := by
    change wallPoint e x ∈ intrinsicFrontier ℝ
      ((wallPoint e).toContinuousAffineEquiv '' W.support) ↔ _
    rw [ContinuousAffineEquiv.intrinsicFrontier_image]
    exact (wallPoint e).injective.mem_set_image
  have h2 (W₁ W₂ : LatticeWall d k) :
      (latticeWallEquiv h W₁).support ∩ (latticeWallEquiv h W₂).support =
        wallPoint e '' (W₁.support ∩ W₂.support) := (Set.image_inter (wallPoint e).injective).symm
  have h3 (W₁ W₂ : LatticeWall d k) : Module.finrank ℝ
      (Submodule.span ℝ ((latticeWallEquiv h W₁).support ∩ (latticeWallEquiv h W₂).support)) =
      Module.finrank ℝ (Submodule.span ℝ (W₁.support ∩ W₂.support)) := by
    rw [h2, finrank_span_wallPoint_image]
  simp only [ScatteringDiagram.singularLocus, LatticeDiagram.singularLocus, Set.mem_union,
    Set.mem_iUnion₂, exists_prop, (latticeWallEquiv h).surjective.exists, mem_scaled_walls, h1, h3,
    Set.mem_ofPred_eq, Set.mem_inter_iff, wallPoint_mem_wall]

/-- The velocity of a scaled path. -/
theorem deriv_wallPoint_comp (e : ι → ℕ+) {γ : ℝ → ι → ℝ} (hγ : Differentiable ℝ γ) (t : ℝ) :
    deriv (fun s => wallPoint e (γ s)) t = wallPoint e (deriv γ t) :=
  ((wallPoint e).hasFDerivAt.comp_hasDerivAt t (hγ t).hasDerivAt).deriv

/-- Arcs in general position scale to the admissible paths. -/
theorem isAdmissiblePath_wallPoint (γ : ℝ → ι → ℝ) :
    (latticeDiagramEquiv h 𝔇).IsAdmissiblePath (fun t => wallPoint e (γ t)) ↔ 𝔇.IsGeneralArc γ := by
  obtain ⟨L, hL⟩ := h.exists_mul_eq
  have hs : ContDiff ℝ ∞ (fun t => wallPoint e (γ t)) ↔ ContDiff ℝ ∞ γ :=
    (wallPoint e).comp_contDiff_iff
  have hv (hγ : ContDiff ℝ ∞ γ) (t : ℝ) := deriv_wallPoint_comp e (hγ.differentiable (by simp)) t
  have hn (W : LatticeWall d k) (v : ι → ℝ) :
      intPairing (wallNormal W.exponent) (wallPoint e v) ≠ 0 ↔ intPairing W.normal v ≠ 0 := by
    rw [← sign_ne_zero, ← W.sign_intPairing_normal hL, sign_ne_zero]
  simp only [ScatteringDiagram.IsAdmissiblePath, hs, wallPoint_mem_singularLocus,
    wallPoint_mem_support, (latticeWallEquiv h).surjective.forall, mem_scaled_walls,
    wallPoint_mem_wall, latticeWallEquiv_normal, not_exists, not_and]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [hv h1, hn, map_ne_zero_iff _ (wallPoint e).injective] at h2 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [hv h1, hn, map_ne_zero_iff _ (wallPoint e).injective]
    exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- The crossings of an arc scale to those of the scaled path. -/
theorem isCrossingList_wallPoint (γ : ℝ → ι → ℝ) (N : ℕ) (l : List (ℝ × LatticeWall d k)) :
    (latticeDiagramEquiv h 𝔇).IsCrossingList (fun t => wallPoint e (γ t)) N
      (l.map fun x => (x.1, latticeWallEquiv h x.2)) ↔ 𝔇.IsCrossingList γ (N + 1) l := by
  have hinj : Function.Injective fun x : ℝ × LatticeWall d k => (x.1, latticeWallEquiv h x.2) :=
    fun x y hxy => Prod.ext (congrArg Prod.fst hxy :)
      ((latticeWallEquiv h).injective (congrArg Prod.snd hxy :))
  have hsurj : Function.Surjective fun x : ℝ × LatticeWall d k => (x.1, latticeWallEquiv h x.2) :=
    fun y => ⟨(y.1, (latticeWallEquiv h).symm y.2),
      Prod.ext rfl ((latticeWallEquiv h).apply_symm_apply y.2)⟩
  simp only [ScatteringDiagram.IsCrossingList, List.nodup_map_iff hinj, List.pairwise_map,
    hsurj.forall, List.mem_map_of_injective hinj, mem_scaled_walls, nontrivialAt_latticeWallEquiv,
    Set.mem_preimage, wallPoint_mem_wall]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun x => (h3 x).trans (by rw [Set.mem_Ioo, and_assoc])⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun x => (h3 x).trans (by rw [Set.mem_Ioo, and_assoc])⟩

end Cluster
