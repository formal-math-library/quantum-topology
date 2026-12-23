/-
The corners of a surface.
-/
import Canon.FactorizationHomology.Surface
import Canon.Lemmas.FactorizationHomology.OpensEmbedding
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The corners of a surface

Through a point of the interior of a surface pass curves in every direction, through a point of
a smooth boundary curve those along the boundary, and through a corner none: a differentiable
curve defined on both sides of the time at which it is at a corner stands still there.  This
describes the corners without charts, so that local diffeomorphisms keep them.

A model disk has at most one corner, so a surface covered by finitely many open subsets
diffeomorphic to model disks has finitely many.

## Main definitions and results

* `FactorizationHomology.Surface.IsCornerPoint M x`.
* `FactorizationHomology.Surface.IsCornerPoint.of_isLocalDiffeomorphAt`.
* `FactorizationHomology.Surface.IsCornerPoint.coord_eq_zero`: the corner of a model disk is
  the origin, and all coordinates are constrained there.
* `FactorizationHomology.Surface.isCornerPoint_disk_zero`: the origin of the quadrant is one.
* `FactorizationHomology.Surface.finite_setOf_isCornerPoint_of_cover`.
-/

universe u

open Set TopologicalSpace Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FactorizationHomology

namespace Surface

variable {s t : Bool}

/-- A point `x` of a surface is a *corner* when every differentiable curve in the surface that
is at `x` at time `0`, defined before and after, has velocity zero there. -/
def IsCornerPoint (M : Surface.{u} s) (x : M) : Prop :=
  ∀ c : ℝ → M, c 0 = x → MDifferentiableAt 𝓘(ℝ) M.corners c 0 →
    mfderiv 𝓘(ℝ) M.corners c 0 = 0

/-- A point that a local diffeomorphism sends to a corner is a corner: the differential is
injective. -/
theorem IsCornerPoint.of_isLocalDiffeomorphAt {M : Surface.{u} s} {N : Surface.{u} t}
    {f : N → M} {y : N} (h : M.IsCornerPoint (f y))
    (hf : IsLocalDiffeomorphAt N.corners M.corners ∞ f y) : N.IsCornerPoint y := by
  rintro c rfl hc
  have hd : MDifferentiableAt N.corners M.corners f (c 0) := hf.mdifferentiableAt (by simp)
  have h0 := h (f ∘ c) rfl (hd.comp 0 hc)
  rw [mfderiv_comp 0 hd hc] at h0
  refine ContinuousLinearMap.ext fun v => ?_
  apply (hf.mfderivToContinuousLinearEquiv (by simp)).injective
  exact (DFunLike.congr_fun h0 v).trans (map_zero (hf.mfderivToContinuousLinearEquiv _)).symm

/-- A corner of an open subset of a surface is a corner of the surface. -/
theorem IsCornerPoint.of_restrict {M : Surface.{u} s} {U : Opens M} {x : U}
    (h : (M.restrict U).IsCornerPoint x) : M.IsCornerPoint x.1 := by
  classical
  let j : M → U := fun y => if hy : y ∈ U then ⟨y, hy⟩ else x
  have hnhds : ∀ᶠ y in 𝓝 (x : M), (j y : M) = y := by
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    simp [j, show y ∈ U from hy]
  have hj : IsLocalDiffeomorphAt M.corners M.corners ∞ j x.1 := by
    refine Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (isLocalDiffeomorph_opens_val (I := M.corners) U (j x.1)) ?_ ?_
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl M.corners M ∞).isLocalDiffeomorph x.1) (hnhds.mono fun _ hy => hy.symm)
    · exact Topology.IsInducing.subtypeVal.continuousAt_iff.2
        (continuousAt_id.congr (hnhds.mono fun _ hy => hy.symm))
  have hjx : j x.1 = x := by simp [j, x.2]
  exact IsCornerPoint.of_isLocalDiffeomorphAt (M := M.restrict U) (N := M) (f := j)
    (hjx.symm ▸ h) hj

/-- At a corner of a model disk every coordinate is constrained and vanishes: along any other
coordinate axis a straight segment passes through the point. -/
theorem IsCornerPoint.coord_eq_zero {σ : Finset (Fin 2)} {p : disk.{u} t σ}
    (h : (disk.{u} t σ).IsCornerPoint p) (i : Fin 2) :
    i ∈ σ ∧ (ModelDisk.down p).val i = 0 := by
  by_contra hi
  let a : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun r => (ModelDisk.down p).val + r • EuclideanSpace.single i (1 : ℝ)
  have ha : HasDerivAt a (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa [a] using (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ))
      (EuclideanSpace.single i (1 : ℝ))).const_add (ModelDisk.down p).val
  have hmem : ∀ᶠ r in 𝓝 (0 : ℝ), a r ∈ range (orthantCorners σ) := by
    rw [range_orthantCorners]
    have : ∀ j : Fin 2, ∀ᶠ r in 𝓝 (0 : ℝ), j ∈ σ → 0 ≤ a r j := by
      intro j
      rcases eq_or_ne j i with rfl | hne
      · by_cases hj : j ∈ σ
        · have hpos : 0 < (ModelDisk.down p).val j :=
            ((ModelDisk.down p).2 j hj).lt_of_ne fun h0 => hi ⟨hj, h0.symm⟩
          have hc : ContinuousAt (fun r => a r j) 0 :=
            ((EuclideanSpace.proj j).continuous.continuousAt.comp ha.continuousAt :)
          filter_upwards [hc.eventually (lt_mem_nhds (show 0 < a 0 j by simpa [a] using hpos))]
            with r hr _ using hr.le
        · exact Eventually.of_forall fun _ h' => absurd h' hj
      · refine Eventually.of_forall fun r hj => ?_
        have : a r j = (ModelDisk.down p).val j := by
          simp [a, hne]
        exact this ▸ (ModelDisk.down p).2 j hj
    exact (eventually_all.2 this).mono fun r hr j hj => hr j hj
  let c : ℝ → disk.{u} t σ := fun r => ModelDisk.up ((orthantCorners σ).symm (a r))
  have hc0 : c 0 = p := by
    change ModelDisk.up ((orthantCorners σ).symm (a 0)) = p
    have : a 0 = orthantCorners σ (ModelDisk.down p) := by simp [a]
    rw [this, (orthantCorners σ).left_inv]
    exact ModelDisk.up_down p
  have hsymm : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (orthantCorners σ)
      (ModelDisk.up.{u} ∘ (orthantCorners σ).symm) (range (orthantCorners σ)) (a 0) :=
    ((ModelDisk.contMDiff_up.{u} (orthantCorners σ) 1) _).mdifferentiableAt
      one_ne_zero |>.comp_mdifferentiableWithinAt _
        ((orthantCorners σ).mdifferentiableWithinAt_symm hmem.self_of_nhds)
  have hc : MDifferentiableAt 𝓘(ℝ) (disk.{u} t σ).corners c 0 :=
    ((hsymm.comp_of_preimage_mem_nhdsWithin 0
      (ha.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt (s := univ))
      (by rw [nhdsWithin_univ]; exact hmem)).mdifferentiableAt univ_mem :)
  have h0 := h c hc0 hc
  let g : disk.{u} t σ → EuclideanSpace ℝ (Fin 2) := orthantCorners σ ∘ ModelDisk.down
  have hg : MDifferentiableAt (disk.{u} t σ).corners 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) g (c 0) :=
    ((orthantCorners σ).mdifferentiableAt).comp (c 0)
      (((ModelDisk.contMDiff_down.{u} (orthantCorners σ) 1) _).mdifferentiableAt one_ne_zero)
  have hga : g ∘ c =ᶠ[𝓝 0] a := hmem.mono fun r hr => (orthantCorners σ).right_inv hr
  have h1 := mfderiv_comp 0 hg hc
  rw [h0, ContinuousLinearMap.comp_zero, hga.mfderiv_eq, mfderiv_eq_fderiv] at h1
  have h2 : deriv a 0 = 0 := by
    rw [← fderiv_apply_one_eq_deriv]
    exact DFunLike.congr_fun h1 (1 : ℝ)
  rw [ha.deriv] at h2
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v i) h2

/-- The origin of the quadrant is a corner: along a differentiable curve both coordinates have a
minimum there. -/
theorem isCornerPoint_disk_zero :
    (disk.{u} t Finset.univ).IsCornerPoint (ModelDisk.up ⟨0, fun _ _ => le_rfl⟩) := by
  intro c hc0 hc
  let p₀ : ModelDisk.{u} (Orthant (Finset.univ : Finset (Fin 2))) := c 0
  let g : disk.{u} t Finset.univ → EuclideanSpace ℝ (Fin 2) :=
    orthantCorners Finset.univ ∘ ModelDisk.down
  have hg : HasMFDerivAt (disk.{u} t Finset.univ).corners 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) g (c 0)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
    have h1 : HasMFDerivAt (orthantCorners Finset.univ) (orthantCorners Finset.univ)
        (ModelDisk.down : ModelDisk.{u} (Orthant Finset.univ) → Orthant Finset.univ) p₀
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
      rw [← ModelDisk.mfderiv_down (orthantCorners Finset.univ) p₀]
      exact (((ModelDisk.contMDiff_down.{u} (orthantCorners Finset.univ) 1) _).mdifferentiableAt
        one_ne_zero).hasMFDerivAt
    exact ((orthantCorners Finset.univ).hasMFDerivAt.comp p₀ h1 :)
  have hγ := hg.comp 0 hc.hasMFDerivAt
  rw [hasMFDerivAt_iff_hasFDerivAt] at hγ
  let A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ) (disk.{u} t Finset.univ).corners c 0
  have hγ' : HasFDerivAt (g ∘ c) A 0 := hγ
  have hA : A 1 = 0 := PiLp.ext fun i => by
    have hi : HasDerivAt (fun r => g (c r) i) (A 1 i) 0 :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
        |>.comp_hasDerivAt 0 hγ'.hasDerivAt :)
    refine IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall fun r => ?_) hi
    have h0 : g (c 0) i = 0 := by rw [hc0]; rfl
    exact h0.le.trans ((ModelDisk.down (c r)).2 i (Finset.mem_univ i))
  exact (ContinuousLinearMap.ext_ring (by simpa using hA) : A = 0)

/-- A model disk has at most one corner. -/
theorem subsingleton_setOf_isCornerPoint_disk (σ : Finset (Fin 2)) :
    {p : disk.{u} t σ | (disk.{u} t σ).IsCornerPoint p}.Subsingleton := by
  intro p hp q hq
  have h : ModelDisk.down p = ModelDisk.down q :=
    Subtype.ext (PiLp.ext fun i => (hp.coord_eq_zero i).2.trans (hq.coord_eq_zero i).2.symm)
  exact congrArg ModelDisk.up h

/-- A surface covered by finitely many open subsets that are diffeomorphic to model disks has
finitely many corners. -/
theorem finite_setOf_isCornerPoint_of_cover (M : Surface.{u} s) {ι : Type*} [Finite ι]
    (U : ι → Opens M) (hU : ∀ x, ∃ i, x ∈ U i)
    (hd : ∀ i, (U i : Set M).Nonempty → ∃ σ : Finset (Fin 2),
      Nonempty (U i ≃ₘ^∞⟮M.corners, (disk.{u} t σ).corners⟯ disk.{u} t σ)) :
    {x : M | M.IsCornerPoint x}.Finite := by
  refine (finite_iUnion fun i => ?_).subset
    fun x hx => mem_iUnion.2 ((hU x).imp fun i hi => (⟨hi, hx⟩ : x ∈ (U i : Set M) ∩ _))
  rcases ((U i : Set M) ∩ {x | M.IsCornerPoint x}).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · exact finite_empty.subset h.subset
  obtain ⟨σ, ⟨Φ⟩⟩ := hd i ⟨y, hy.1⟩
  refine Set.Subsingleton.finite fun a ha b hb => ?_
  have key : ∀ x (hx : x ∈ U i), M.IsCornerPoint x →
      (disk.{u} t σ).IsCornerPoint (Φ ⟨x, hx⟩) := by
    intro x hx hc
    have h1 : (M.restrict (U i)).IsCornerPoint (⟨x, hx⟩ : U i) :=
      IsCornerPoint.of_isLocalDiffeomorphAt (f := (Subtype.val : U i → M))
        (N := M.restrict (U i)) (y := (⟨x, hx⟩ : U i)) hc
        (isLocalDiffeomorph_opens_val (I := M.corners) (U i) ⟨x, hx⟩)
    refine IsCornerPoint.of_isLocalDiffeomorphAt (M := M.restrict (U i)) (N := disk.{u} t σ)
      (f := Φ.symm) ?_ (Φ.symm.isLocalDiffeomorph _)
    exact (Φ.symm_apply_apply ⟨x, hx⟩).symm ▸ h1
  exact congrArg Subtype.val (Φ.injective (subsingleton_setOf_isCornerPoint_disk σ
    (key a ha.1 ha.2) (key b hb.1 hb.2)))

end Surface

end FactorizationHomology
