/-
Multiplicities of discs under an orientation preserving diffeomorphism of the surface.
-/
import Canon.FloerAnalysis.Domain
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm
import Canon.Lemmas.HeegaardFloer.CapCount
import Canon.Lemmas.SymmetricProduct.Topology

/-!
# Multiplicities under a diffeomorphism of surfaces

An orientation preserving diffeomorphism `σ : S → S'` of Riemann surfaces, which need not be
holomorphic, acts on unordered tuples entrywise by a continuous map.  It carries transverse
crossings of the divisor of a point to crossings of the same sign of the divisor of its image, so
it keeps the multiplicities of discs and of their classes.

## Main results

* `FloerAnalysis.SymFamily.symmetricMap`: the map of unordered tuples.
* `FloerAnalysis.SymFamily.symmetricHomeomorph`: the same as a homeomorphism.
* `FloerAnalysis.SymFamily.hasMultiplicity_symmetricMap_iff`: multiplicities are kept.
* `FloerAnalysis.SymFamily.isClassMultiplicity_whitneyClassEquiv_iff`: so are those of classes.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer

namespace FloerAnalysis.SymFamily

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S'] {d : ℕ} (σ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')

/-- The map of unordered tuples given by a diffeomorphism of the surfaces. -/
def symmetricMap : C(SymmetricProductSpace S d, SymmetricProductSpace S' d) :=
  ⟨SymmetricProductSpace.map σ, continuousOn_univ.1 ((SymmetricProductSpace.continuousOn_map
    isOpen_univ σ.continuous.continuousOn).mono fun _ _ p _ => mem_univ p)⟩

theorem symmetricMap_mk (p : Fin d → S) :
    symmetricMap σ (SymmetricProductSpace.mk p) = SymmetricProductSpace.mk fun k => σ (p k) :=
  SymmetricProductSpace.map_mk σ p

theorem symmetricMap_symm_apply (x : SymmetricProductSpace S d) :
    symmetricMap σ.symm (symmetricMap σ x) = x := by
  show SymmetricProductSpace.map σ.symm (SymmetricProductSpace.map σ x) = x
  rw [SymmetricProductSpace.map_map, show ⇑σ.symm ∘ ⇑σ = fun p => p from
    funext σ.symm_apply_apply, SymmetricProductSpace.map_id']

theorem injective_symmetricMap : Injective (symmetricMap (d := d) σ) :=
  LeftInverse.injective (symmetricMap_symm_apply σ)

/-- A tuple over the image of a point contains the image of a point exactly when the tuple does
the point. -/
theorem exists_entry_symmetricMap_iff (x : SymmetricProductSpace S d) (w : S) :
    (∃ p, SymmetricProductSpace.mk p = symmetricMap σ x ∧ ∃ k, p k = σ w) ↔
      ∃ p, SymmetricProductSpace.mk p = x ∧ ∃ k, p k = w := by
  constructor
  · rintro ⟨p, hp, k, hk⟩
    refine ⟨fun k => σ.symm (p k), injective_symmetricMap σ ?_, k, by
      show σ.symm (p k) = w
      rw [hk, σ.symm_apply_apply]⟩
    rw [symmetricMap_mk, ← hp]
    exact congrArg SymmetricProductSpace.mk (funext fun k => σ.apply_symm_apply (p k))
  · rintro ⟨p, rfl, k, hk⟩
    exact ⟨fun k => σ (p k), (symmetricMap_mk σ p).symm, k, congrArg σ hk⟩

/-- The torus goes into the torus of the images. -/
theorem mapsTo_symmetricMap {a : Fin d → Set S} {a' : Fin d → Set S'}
    (ha : ∀ k, σ '' a k ⊆ a' k) : MapsTo (symmetricMap σ) (torus a) (torus a') := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨fun k => σ (p k), fun k => ha k (mem_image_of_mem σ (hp k)),
    (symmetricMap_mk σ p).symm⟩

/-- **Multiplicities are kept.** -/
theorem hasMultiplicity_symmetricMap (hσ : IsOrientationPreservingOn σ univ) {w : S}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {n : ℤ}
    (h : HasMultiplicity SymmetricProductSpace.mk w u n) :
    HasMultiplicity SymmetricProductSpace.mk (σ w) ((symmetricMap σ).comp u) n := by
  obtain ⟨Z, ε, hZ, hc, hn⟩ := h
  refine ⟨Z, ε, fun z hz => ?_, fun z₀ hz₀ => ⟨(hc z₀ hz₀).1, ?_⟩, hn⟩
  · rw [MaslovTransport.diskExtension_comp, exists_entry_symmetricMap_iff, hZ z hz]
  · obtain ⟨huniq, r, L, hr, hrc, hev, hL, hε, hpos⟩ := (hc z₀ hz₀).2
    set N : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ w with hN
    refine ⟨fun p hp => ?_, fun z => σ (r z), N.comp L, congrArg σ hr,
      σ.continuous.continuousAt.comp hrc, ?_, ?_, hε, ?_⟩
    · rw [MaslovTransport.diskExtension_comp] at hp
      have hq : SymmetricProductSpace.mk (fun k => σ.symm (p k)) = diskExtension u z₀ := by
        refine injective_symmetricMap σ ?_
        rw [symmetricMap_mk, ← hp]
        exact congrArg SymmetricProductSpace.mk (funext fun k => σ.apply_symm_apply (p k))
      obtain ⟨k, hk, hk'⟩ := huniq _ hq
      exact ⟨k, (σ.toEquiv.symm_apply_eq.1 hk : p k = σ w),
        fun j hj => hk' j (by simp [hj])⟩
    · filter_upwards [hev] with z hz
      obtain ⟨p, hp, k, hk⟩ := hz
      exact ⟨fun k => σ (p k), by rw [MaslovTransport.diskExtension_comp, ← hp, symmetricMap_mk],
        k, congrArg σ hk⟩
    · have hσ' : HasFDerivWithinAt
          (fun z => chartAt ℂ (σ w) (σ ((chartAt ℂ w).symm z))) N (range 𝓘(ℝ, ℂ))
          (chartAt ℂ w w) :=
        ((σ.contMDiff w).mdifferentiableAt (by simp)).hasMFDerivAt.2
      rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at hσ'
      have hcomp := hσ'
      rw [← show chartAt ℂ w (r z₀) = chartAt ℂ w w by rw [hr]] at hcomp
      refine (HasFDerivAt.comp (f := fun z => chartAt ℂ w (r z)) z₀ hcomp hL).congr_of_eventuallyEq
        ?_
      filter_upwards [hrc.preimage_mem_nhds ((chartAt ℂ w).open_source.mem_nhds
        (by rw [hr]; exact mem_chart_source ℂ w))] with z hz
      simp only [comp_apply]
      rw [(chartAt ℂ w).left_inv hz]
    · have hdet : (N.comp L).det = N.det * L.det :=
        LinearMap.det_comp N.toLinearMap L.toLinearMap
      rw [hdet, mul_left_comm]
      exact mul_pos (hσ w (mem_univ w)) hpos

/-- A disc and its image have the same multiplicities at corresponding points. -/
theorem hasMultiplicity_symmetricMap_iff (hσ : IsOrientationPreservingOn σ univ) (w : S)
    (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) (n : ℤ) :
    HasMultiplicity SymmetricProductSpace.mk (σ w) ((symmetricMap σ).comp u) n ↔
      HasMultiplicity SymmetricProductSpace.mk w u n := by
  refine ⟨fun h => ?_, hasMultiplicity_symmetricMap σ hσ⟩
  have h2 := hasMultiplicity_symmetricMap σ.symm (MOV.isOrientationPreservingOn_symm hσ) h
  rw [σ.symm_apply_apply] at h2
  exact (congrArg (HasMultiplicity SymmetricProductSpace.mk w · n)
    (ContinuousMap.ext fun z => symmetricMap_symm_apply σ (u z))).mp h2

/-- The homeomorphism of the symmetric products given by a diffeomorphism of the surfaces. -/
def symmetricHomeomorph : SymmetricProductSpace S d ≃ₜ SymmetricProductSpace S' d where
  toFun := symmetricMap σ
  invFun := symmetricMap σ.symm
  left_inv := symmetricMap_symm_apply σ
  right_inv := symmetricMap_symm_apply σ.symm
  continuous_toFun := (symmetricMap σ).continuous
  continuous_invFun := (symmetricMap σ.symm).continuous

/-- **Corresponding classes have the same multiplicities at corresponding points.** -/
theorem isClassMultiplicity_whitneyClassEquiv_iff (hσ : IsOrientationPreservingOn σ univ)
    {a b : Fin d → Set S} {a' b' : Fin d → Set S'} {x y : SymmetricProductSpace S d}
    {x' y' : SymmetricProductSpace S' d}
    (hA : MapsTo (symmetricHomeomorph σ) (torus a) (torus a'))
    (hB : MapsTo (symmetricHomeomorph σ) (torus b) (torus b'))
    (hA' : MapsTo (symmetricHomeomorph σ).symm (torus a') (torus a))
    (hB' : MapsTo (symmetricHomeomorph σ).symm (torus b') (torus b))
    (hx : symmetricHomeomorph σ x = x') (hy : symmetricHomeomorph σ y = y') (p : S)
    (φ : WhitneyClass (torus a) (torus b) x y) (n : ℤ) :
    IsClassMultiplicity a' b' (σ p)
        (PlaneModel.whitneyClassEquiv (symmetricHomeomorph σ) hA hB hA' hB' hx hy φ) n ↔
      IsClassMultiplicity a b p φ n := by
  set e := PlaneModel.whitneyClassEquiv (symmetricHomeomorph σ) hA hB hA' hB' hx hy with he
  induction φ using Quot.ind with
  | _ u =>
    constructor
    · rintro ⟨v', hv', hvu, hn⟩
      have hv : IsWhitneyDisk (torus a) (torus b) x y ((symmetricMap σ.symm).comp v') :=
        MaslovTransport.isWhitneyDisk_comp _ hA' hB'
          ((symmetricHomeomorph σ).symm_apply_eq.2 hx.symm)
          ((symmetricHomeomorph σ).symm_apply_eq.2 hy.symm) hv'
      refine ⟨_, hv, (congrArg e.symm hvu).trans (e.symm_apply_apply _), ?_⟩
      refine (hasMultiplicity_symmetricMap_iff σ hσ p _ n).1 ?_
      convert hn using 1
      exact ContinuousMap.ext fun z => symmetricMap_symm_apply σ.symm (v' z)
    · rintro ⟨v, hv, hvu, hn⟩
      exact ⟨_, _, congrArg e hvu, (hasMultiplicity_symmetricMap_iff σ hσ p v n).2 hn⟩

end FloerAnalysis.SymFamily
