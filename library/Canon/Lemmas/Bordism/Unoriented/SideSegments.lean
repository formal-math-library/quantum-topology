/-
Running the segment of a cylinder through a reparametrisation, along a collar.
-/
import Canon.Lemmas.Bordism.Unoriented.TwoPseudoIsotopy
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Reparametrisations of the segment of a cylinder

Let `ℓ` be a map of the segment `[0, 1]` given by a smooth function `L` with positive derivative
which is the identity near both ends.  The map `cylinderMap A ℓ : (u, x) ↦ (ℓ u, x)` of the
cylinder over a closed manifold `A` is a bijection, it is the identity on the collars of the two
ends of the cylinder near the ends, and the map `(t, c) ↦ (t, cylinderMap A ℓ c)` of the collar
domain `[0, ∞) × ([0, 1] × A)` is a local diffeomorphism.  So the collar of a side of a bordism
between bordisms may be run through it, and is again a collar of that side, compatible with the
collars of the source and of the target.

## Main results

* `Unoriented.BordismB.bijective_cylinderMap`: the map of the cylinder is a bijection.
* `Unoriented.BordismB.exists_cylinderMap_collar_eq`: it fixes the collars of the ends near the
  ends.
* `Unoriented.BordismB.isLocalDiffeomorph_prod_cylinderMap`: the map of the collar domain is a
  local diffeomorphism.
* `Unoriented.BordismB.image_comp_prod_eq`: running a collar through a surjection of its base
  does not change the face.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

namespace Unoriented

noncomputable section

namespace BordismB

variable {m : ℕ} (A : ClosedManifold m) {L : ℝ → ℝ} {δ : ℝ} {ℓ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}

/-- A map `ℓ` of the segment given by a smooth function with positive derivative which is the
identity near both ends is a bijection of the segment, and so is the map `(u, x) ↦ (ℓ u, x)` of
the cylinder over `A`. -/
theorem bijective_cylinderMap (hL : ContDiff ℝ ∞ L) (hL' : ∀ u, 0 < deriv L u) (hδ : 0 < δ)
    (h0 : ∀ u, u ≤ δ → L u = u) (h1 : ∀ u, 1 - δ ≤ u → L u = u) (hℓ : ∀ u, (ℓ u : ℝ) = L u) :
    Bijective (cylinderMap A ℓ) := by
  have hmono : StrictMono L := strictMono_of_deriv_pos hL'
  have hinj : Injective ℓ := fun u v h =>
    Subtype.ext (hmono.injective (((hℓ u).symm.trans (congrArg Subtype.val h)).trans (hℓ v)))
  have hsurj : Surjective ℓ := by
    intro v
    have hsub := intermediate_value_Icc (zero_le_one' ℝ) hL.continuous.continuousOn
    rw [h0 0 hδ.le, h1 1 (by linarith)] at hsub
    obtain ⟨u, hu, huv⟩ := hsub v.2
    exact ⟨⟨u, hu⟩, Subtype.ext ((hℓ _).trans huv)⟩
  constructor
  · intro c c' h
    have h' := congrArg (cylinderDiffeomorph A) h
    unfold cylinderMap at h'
    rw [Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply] at h'
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h'
    exact (cylinderDiffeomorph A).injective (Prod.ext (hinj h₁) h₂)
  · intro c
    obtain ⟨u, hu⟩ := hsurj (cylinderDiffeomorph A c).1
    refine ⟨(cylinderDiffeomorph A).symm (u, (cylinderDiffeomorph A c).2), ?_⟩
    unfold cylinderMap
    rw [Diffeomorph.apply_symm_apply, hu, Prod.mk.eta, Diffeomorph.symm_apply_apply]

/-- A reparametrisation of the segment which is the identity near both ends fixes the collars
of the two ends of the cylinder, near the ends. -/
theorem exists_cylinderMap_collar_eq (hL : ContDiff ℝ ∞ L) (hL' : ∀ u, 0 < deriv L u)
    (hδ : 0 < δ) (h0 : ∀ u, u ≤ δ → L u = u) (h1 : ∀ u, 1 - δ ≤ u → L u = u)
    (hℓ : ∀ u, (ℓ u : ℝ) = L u) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × A.carrier, p.1.1 0 < ε →
      cylinderMap A ℓ ((cylinder A).inCollar p) = (cylinder A).inCollar p ∧
        cylinderMap A ℓ ((cylinder A).outCollar p) = (cylinder A).outCollar p := by
  obtain ⟨F, ε, hε, hF₀, -, hFin, hFout⟩ := exists_pseudoIsotopy_cylinderMap A hL hL' hδ h0 h1 hℓ
  have hz : (halfLineMk 0).1 0 < ε := by
    change halfLineCoord (halfLineMk 0) < ε
    rw [halfLineCoord_mk_of_nonneg le_rfl]
    exact hε
  refine ⟨ε, hε, fun p hp => ⟨?_, ?_⟩⟩
  · exact (Prod.mk.inj ((hF₀ (halfLineMk 0, (cylinder A).inCollar p) hz).symm.trans
      (hFin (halfLineMk 0) p hp))).2
  · exact (Prod.mk.inj ((hF₀ (halfLineMk 0, (cylinder A).outCollar p) hz).symm.trans
      (hFout (halfLineMk 0) p hp))).2

/-- For a reparametrisation `ℓ` of the segment, the map `(t, c) ↦ (t, cylinderMap A ℓ c)` of
the collar domain `[0, ∞) × ([0, 1] × A)` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_prod_cylinderMap (hL : ContDiff ℝ ∞ L) (hL' : ∀ u, 0 < deriv L u)
    (hδ : 0 < δ) (h0 : ∀ u, u ≤ δ → L u = u) (h1 : ∀ u, 1 - δ ≤ u → L u = u)
    (hℓ : ∀ u, (ℓ u : ℝ) = L u) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      fun q : EuclideanHalfSpace 1 × (cylinder A).carrier => (q.1, cylinderMap A ℓ q.2) := by
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  intro q
  have hq := halfLineCoord_nonneg q.1
  obtain ⟨e, he, -⟩ := exists_segmentTwist_diffeomorph
    (X := EuclideanHalfSpace 1 × (cylinder A).carrier) (c := id)
    (Diffeomorph.refl ((𝓡∂ 1).prod (𝓡∂ (m + 1))) _ ∞).isLocalDiffeomorph injective_id hL hL'
    hδ.le h0 h1 hℓ (r := 2 * (halfLineCoord q.1 + 1)) (by positivity)
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq (e.isLocalDiffeomorph q) ?_
  have hopen : IsOpen {q' : EuclideanHalfSpace 1 × (cylinder A).carrier |
      halfLineCoord q'.1 < halfLineCoord q.1 + 1} :=
    isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  filter_upwards [hopen.mem_nhds (show halfLineCoord q.1 < halfLineCoord q.1 + 1 by linarith)]
    with q' hq'
  have hq'' : halfLineCoord q'.1 < halfLineCoord q.1 + 1 := hq'
  exact he q' (by linarith)

omit A in
/-- Running a collar `f : [0, ∞) × C → X` through a surjection `φ` of its base does not change
the face: the maps `(t, c) ↦ f (t, φ c)` and `f` have the same image of `{0} × C`. -/
theorem image_comp_prod_eq {C X : Type*} (f : EuclideanHalfSpace 1 × C → X) {φ : C → C}
    (hφ : Surjective φ) :
    (fun q : EuclideanHalfSpace 1 × C => f (q.1, φ q.2)) '' {p | p.1.1 0 = 0} =
      f '' {p | p.1.1 0 = 0} := by
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, φ p.2), hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨c, hc⟩ := hφ p.2
    exact ⟨(p.1, c), hp, congrArg f (Prod.ext rfl hc)⟩

end BordismB

end

end Unoriented
