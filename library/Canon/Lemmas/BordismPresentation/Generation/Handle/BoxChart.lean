/-
The local sign of a cylinder over a disc near the collar.
-/
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.BordismPresentation.Generation.Handle.LocalSign
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Manifold.Orientation.Euclidean

/-!
# Cylinders over positive discs

Space is identified near a point with the product of the half line and the plane.  For a cylinder
on the incoming end of a bordism which starts as the collar, the maps of space which run up the
cylinder over positive discs then have one local sign.

## Main definitions

* `BordismPresentation.Handle.boxPoint`, `BordismPresentation.Handle.boxTail`: the point with
  given coordinates and the last two coordinates of a point.
* `BordismPresentation.Handle.boxChart`: the identification.

## Main results

* `BordismPresentation.Handle.exists_sign_box`: the common sign.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Filter Metric BordismB Manifold

noncomputable section

namespace BordismPresentation.Handle

/-- The point of space with first coordinate `t` and the others those of `z`. -/
def boxPoint (t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[t, z 0, z 1]

/-- The last two coordinates of a point of space. -/
def boxTail : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 1, x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }

@[simp] theorem boxTail_boxPoint (t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    boxTail (boxPoint t z) = z := by
  ext i; fin_cases i <;> simp [boxTail, boxPoint]

@[simp] theorem boxPoint_apply_zero (t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    boxPoint t z 0 = t := by
  simp [boxPoint]

/-- A point is given by its first coordinate and its last two. -/
@[simp] theorem boxPoint_boxTail (x : EuclideanSpace ℝ (Fin 3)) :
    boxPoint (x 0) (boxTail x) = x := by
  ext i; fin_cases i <;> simp [boxTail, boxPoint]

/-- The coordinate change of a half of space with the product of half line and plane. -/
def boxChart : PartialDiffeomorph (𝓡 3) ((𝓡∂ 1).prod (𝓡 2)) (EuclideanSpace ℝ (Fin 3))
    (EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 2)) ∞ where
  toFun x := (halfLineMk (x 0), boxTail x)
  invFun q := boxPoint (halfLineCoord q.1) q.2
  source := {x | 0 < x 0}
  target := {q | 0 < halfLineCoord q.1}
  map_source' x hx := by
    show 0 < halfLineCoord (halfLineMk (x 0))
    rwa [halfLineCoord_mk_of_nonneg (le_of_lt hx)]
  map_target' q hq := by simpa using hq
  left_inv' x hx := by
    simp [halfLineCoord_mk_of_nonneg (le_of_lt (show (0 : ℝ) < x 0 from hx))]
  right_inv' q hq := by simp
  open_source := isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 3)).continuous
  open_target := isOpen_lt continuous_const (continuous_halfLineCoord.comp continuous_fst)
  contMDiffOn_toFun := by
    refine ContMDiffOn.prodMk ?_ boxTail.contMDiff.contMDiffOn
    rw [contMDiffOn_iff_halfLineCoord_comp]
    refine ((EuclideanSpace.proj (0 : Fin 3)).contMDiff.contMDiffOn).congr fun x hx => ?_
    simp [le_of_lt (show (0 : ℝ) < x 0 from hx)]
  contMDiffOn_invFun := by
    refine ContMDiff.contMDiffOn ?_
    have h₀ : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ) ∞
        fun q : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 2) => halfLineCoord q.1 :=
      contMDiff_halfLineCoord.comp contMDiff_fst
    have hi : ∀ i : Fin 2, ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ) ∞
        fun q : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 2) => q.2 i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp contMDiff_snd
    have hg : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, Fin 3 → ℝ) ∞
        fun q : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 2) =>
          ![halfLineCoord q.1, q.2 0, q.2 1] := by
      refine contMDiff_pi_space.2 fun i => ?_
      fin_cases i
      exacts [h₀, hi 0, hi 1]
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contMDiff.comp hg

variable {L L' : ClosedOrientedManifold 2} {W : BordismB L L'}

/-- The maps of space which run up a collared cylinder over discs that are positive at their
centres have one sign, whatever the discs. -/
theorem exists_sign_box {c : L.carrier × I → W.carrier}
    (hcol : ∀ x (t : I), (t : ℝ) ≤ 1 / 2 → c (x, t) = W.inCollar (halfLineMk (t : ℝ), x)) :
    ∃ s : ℤ, ∀ e : EuclideanSpace ℝ (Fin 2) → L.carrier,
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e →
      (Manifold.Orientation.euclidean 2).PreservesAt L.orientation e 0 →
      W.orientation.HasLocalSign
        (fun x => c (e (boxTail x), projIcc 0 1 zero_le_one (x 0))) (boxPoint (1 / 4) 0) s := by
  set p := boxPoint (1 / 4) 0 with hp
  have hb : IsLocalDiffeomorphAt (𝓡 3) ((𝓡∂ 1).prod (𝓡 2)) ∞ boxChart p :=
    ⟨boxChart, by simp [boxChart, hp], fun _ _ => rfl⟩
  have hcd : MDifferentiableAt (𝓡 3) ((𝓡∂ 1).prod (𝓡 2)) boxChart p :=
    hb.mdifferentiableAt (by simp)
  have hid : (Manifold.Orientation.euclidean 3).HasLocalSign id p 1 := by
    refine ⟨LinearEquiv.refl ℝ _, Or.inl ⟨rfl, ?_⟩, ?_⟩
    · rw [_root_.Orientation.map_refl]
      rfl
    · exact (isOrientationPreservingAt_id p).congr
        (Eventually.of_forall fun z => by simp [chartAt_self_eq])
  -- the data of one disc
  have key : ∀ e : EuclideanSpace ℝ (Fin 2) → L.carrier,
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e →
      (Manifold.Orientation.euclidean 2).PreservesAt L.orientation e 0 →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ 3) ∞ ((W.inCollar ∘ Prod.map id e) ∘ boxChart) p ∧
      (BordismB.halfLine.prod (Manifold.Orientation.euclidean 2)).PreservesAt W.orientation
        (W.inCollar ∘ Prod.map id e) (boxChart p) ∧
      MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) (W.inCollar ∘ Prod.map id e) (boxChart p) ∧
      (fun x => c (e (boxTail x), projIcc 0 1 zero_le_one (x 0))) =ᶠ[𝓝 p]
        (W.inCollar ∘ Prod.map id e) ∘ boxChart := by
    intro e he heo
    have hprodd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2))
        (Prod.map id e) (boxChart p) :=
      mdifferentiableAt_id.prodMap ((he _).mdifferentiableAt (by simp))
    refine ⟨hb.comp (K := 𝓡∂ 3) (P := W.carrier)
        ((((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph.prodMap he) _).comp
          (K := 𝓡∂ 3) (P := W.carrier)
          (W.isLocalDiffeomorph_inCollar _)), ?_,
      ((W.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp)).comp _ hprodd, ?_⟩
    · have he0 : (boxChart p).2 = 0 := by simp [boxChart, hp]
      exact Manifold.Orientation.PreservesAt.comp (g := W.inCollar) (f := Prod.map id e)
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 W.preserves_inCollar _)
        ((BordismB.halfLine.preservesAt_id _).prodMap (he0 ▸ heo) mdifferentiableAt_id
          ((he _).mdifferentiableAt (by simp)))
        ((W.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp)) hprodd
    · have : ∀ᶠ x : EuclideanSpace ℝ (Fin 3) in 𝓝 p, x 0 ∈ Ioo (0 : ℝ) (1 / 2) :=
        (EuclideanSpace.proj (0 : Fin 3)).continuous.continuousAt.eventually
          (Ioo_mem_nhds (by simp [hp]) (by simp [hp]; norm_num))
      filter_upwards [this] with x hx
      have h01 : x 0 ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, by linarith [hx.2]⟩
      rw [hcol _ _ (by rw [projIcc_of_mem _ h01]; exact hx.2.le), projIcc_of_mem _ h01]
      rfl
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 3)
    (BordismB.halfLine.prod (Manifold.Orientation.euclidean 2))
    (hb.mfderivToContinuousLinearEquiv (by simp)).bijective with hP | hP
  · refine ⟨1, fun e he heo => ?_⟩
    obtain ⟨hl, hgo, hgd, hev⟩ := key e he heo
    exact (hid.comp_preservesAt isOpen_univ continuousOn_id injective_id.injOn trivial hl
      (Manifold.Orientation.PreservesAt.comp hgo hP hgd hcd)).congr hev.symm
  · refine ⟨-1, fun e he heo => ?_⟩
    obtain ⟨hl, hgo, hgd, hev⟩ := key e he heo
    have h := (hid.comp_preservesAt isOpen_univ continuousOn_id injective_id.injOn trivial hl
      (o' := -W.orientation) (Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preservesAt_neg_neg_iff.2 hgo) hP hgd hcd)).neg
    rw [Manifold.Orientation.neg_neg] at h
    exact h.congr hev.symm

end BordismPresentation.Handle

end
