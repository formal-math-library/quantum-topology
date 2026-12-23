/-
Isotopies away from a rectangle carry the homomorphisms that kill its loop.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.RectangleLoops
import Canon.Lemmas.FloerApplications.HaydenSundberg.SupportedRun
import Canon.Lemmas.Knot.IsotopyExtensionLink
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.LinkFilling

/-!
# Rectangle loops along isotopies

An isotopy of links that misses the boundary of a rectangle extends to the space, and the extended
map carries the loop of the rectangle to a loop homotopic to it off the final link: the inverse
motion keeps it off the moving link.  So a statement on homomorphisms of the group of the
complement that kill the loop passes from one end of the isotopy to the other.

## Main results

* `FarFloer.HaydenSundberg.IsotopicWithin.exists_transport`: the homeomorphism of space.
* `FarFloer.HaydenSundberg.exists_monoidHom_of_homotopic`: the transported homomorphism.
-/

open Set unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.HaydenSundberg

open FundamentalGroup

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L L' : Knot.Link (𝓡 3) E3 n} {x₀ x₁ y z₀ z₁ : ℝ}

/-- A link in the complement of a rectangle boundary leaves it in the complement of each part. -/
theorem rectBoundary_subset_complementOf_of_forall
    (h : ∀ i t, L i t ∈ (rectBoundary x₀ x₁ y z₀ z₁)ᶜ) (S : Finset (Fin n)) :
    rectBoundary x₀ x₁ y z₀ z₁ ⊆ (L.complementOf S : Set E3) := fun p hp => by
  rw [SetLike.mem_coe, Knot.Link.mem_complementOf]
  rintro i - t rfl
  exact h i t hp

/-- The homeomorphism of the complements of the components in `S` given by a map of space that
carries one link to the other. -/
def complementOfHomeomorph (φ : E3 ≃ₜ E3) (hφ : ∀ i t, φ (L i t) = L' i t)
    (S : Finset (Fin n)) : L.complementOf S ≃ₜ L'.complementOf S :=
  φ.subtype fun x => by
    simp [Knot.Link.mem_complementOf, ← hφ]

/-- **Isotopy extension off a rectangle.**  A homeomorphism of space carries the first link to
the last one and the loop of the rectangle to a loop homotopic to it off the last link. -/
theorem IsotopicWithin.exists_transport
    (h : IsotopicWithin (rectBoundary x₀ x₁ y z₀ z₁)ᶜ L L') :
    ∃ (φ : E3 ≃ₜ E3) (hφ : ∀ i t, φ (L i t) = L' i t),
      ∀ (S : Finset (Fin n)) (hL : rectBoundary x₀ x₁ y z₀ z₁ ⊆ (L.complementOf S : Set E3))
        (hL' : rectBoundary x₀ x₁ y z₀ z₁ ⊆ (L'.complementOf S : Set E3)),
        (ContinuousMap.comp (toContinuousMap (complementOfHomeomorph φ hφ S))
          (rectLoopIn hL)).Homotopic (rectLoopIn hL') := by
  obtain ⟨F, hF, rfl, rfl, hU⟩ := h
  have hF2 : ∀ i, ContDiff ℝ 2 fun p : ℝ × ℝ => F p.1 i p.2 := fun i =>
    (Knot.Link.contMDiff_prod_iff_contDiff.1 (hF i)).of_le (WithTop.coe_le_coe.2 le_top)
  have himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t,
      IsotopyTrack.velT (fun u i t => F u i t) u i t ≠ 0 := fun u _ i t => by
    rw [← (IsotopyTrack.hasDerivAt_velT (F := fun u i t => F u i t) hF2 u i t).deriv]
    exact (F u).deriv_ne_zero i t
  obtain ⟨H, hH, hH', hH0, hHF⟩ := IsotopyExtension.exists_homeomorph_family
    (F := fun u i t => F u i t) Real.two_pi_pos hF2 (fun u i t => (F u).periodic i t)
    (fun u _ i j s t hst => (F u).injective hst) himm
  have h1 : ∀ i t, H 1 (F 0 i t) = F 1 i t := hHF 1 (right_mem_Icc.2 zero_le_one)
  refine ⟨H 1, h1, fun S hL hL' => ?_⟩
  have hc : Continuous fun q : I × Circle => H 1 ((H q.1).symm (rectPoint x₀ x₁ y z₀ z₁ q.2)) :=
    (H 1).continuous.comp (hH'.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_rectPoint continuous_const continuous_const continuous_const continuous_const
        continuous_const (continuous_subtype_val.comp continuous_snd)
        fun q => Circle.coe_ne_zero q.2)))
  have hm : ∀ q : I × Circle,
      H 1 ((H q.1).symm (rectPoint x₀ x₁ y z₀ z₁ q.2)) ∈ (F 1).complementOf S := fun q => by
    rw [Knot.Link.mem_complementOf]
    intro i _ t he
    rw [← h1 i t, (H 1).injective.eq_iff, Homeomorph.eq_symm_apply, hHF q.1 q.1.2] at he
    exact hU q.1 i t (he ▸ rectPoint_mem (Circle.coe_ne_zero q.2))
  exact ⟨⟨⟨fun q => ⟨_, hm q⟩, hc.subtype_mk _⟩,
    fun z => Subtype.ext (congrArg (H 1) ((H 0).symm_apply_eq.2 (hH0 _).symm)),
    fun z => Subtype.ext ((H 1).apply_symm_apply _)⟩⟩

/-- **A homomorphism that kills a loop moves along a homeomorphism** that carries the loop to a
homotopic one. -/
theorem exists_monoidHom_of_homotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] (e : X ≃ₜ Y) {γ : C(Circle, X)} {γ' : C(Circle, Y)}
    (hγ : (ContinuousMap.comp (toContinuousMap e) γ).Homotopic γ') {G : Type*} [Group G] {p : X}
    (φ : FundamentalGroup X p →* G) (hk : KillsLoop φ γ) :
    ∃ ψ : FundamentalGroup Y (e p) →* G,
      φ = ψ.comp (FundamentalGroup.map (toContinuousMap e) p) ∧ KillsLoop ψ γ' := by
  let E := MulEquiv.ofBijective (FundamentalGroup.map (toContinuousMap e) p)
    (map_homeomorph_bijective e p)
  let ψ := φ.comp E.symm.toMonoidHom
  have hψ : φ = ψ.comp (FundamentalGroup.map (toContinuousMap e) p) :=
    MonoidHom.ext fun g => (congrArg φ (E.symm_apply_apply g)).symm
  refine ⟨ψ, hψ, (KillsLoop.of_comp_map (toContinuousMap e) ?_).of_homotopic hγ⟩
  rw [← hψ]
  exact hk

end FarFloer.HaydenSundberg

end
