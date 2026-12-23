/-
Families of homeomorphisms of the plane as homeomorphisms of the product with the line.
-/
import Canon.Lemmas.Topology.AlexanderStar
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Homeomorphisms of the plane as the ends of homeomorphisms of the cylinder

## Main results

* `BarNatan.exists_homeomorph_of_family`: a continuous family of homeomorphisms that move the points
  of a compact set only is a homeomorphism of the product with the space of parameters.
* `BarNatan.exists_track`: a homeomorphism of the plane that moves the points of a smaller disc only
  is the lower end of a homeomorphism of `ℂ × ℝ` whose upper end is the identity.
-/

open Set Metric Topology

namespace BarNatan

/-- A continuous family of bijections that move only points of an open set contained in a compact
set is a homeomorphism of the product. -/
theorem exists_homeomorph_of_family {X T : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace T] [T2Space T] {O K : Set X} (hO : IsOpen O) (hK : IsCompact K) (hOK : O ⊆ K)
    {f : X → T → X} (hf : Continuous fun p : X × T => f p.1 p.2)
    (hb : ∀ t, Function.Bijective fun x => f x t) (hfix : ∀ t, ∀ x ∉ O, f x t = x) :
    ∃ h : (X × T) ≃ₜ (X × T), ∀ x t, h (x, t) = (f x t, t) := by
  let F : X × T → X × T := fun p => (f p.1 p.2, p.2)
  have hF : Continuous F := hf.prodMk continuous_snd
  have hbij : Function.Bijective F := by
    constructor
    · rintro ⟨x, t⟩ ⟨y, s⟩ h
      obtain rfl : t = s := congrArg Prod.snd h
      exact Prod.ext ((hb t).1 (congrArg Prod.fst h)) rfl
    · rintro ⟨y, t⟩
      obtain ⟨x, hx⟩ := (hb t).2 y
      exact ⟨(x, t), Prod.ext hx rfl⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hprop : IsProperMap fun p : K × T => F (p.1, p.2) :=
    isProperMap_of_comp_of_t2 (hF.comp (by fun_prop)) continuous_snd
      (isProperMap_snd_of_compactSpace (X := K) (Y := T))
  have hclosed : IsClosedMap F := by
    intro A hA
    have : F '' A = (fun p : K × T => F (p.1, p.2)) '' {p | ((p.1 : X), p.2) ∈ A} ∪
        A ∩ Prod.fst ⁻¹' Oᶜ := by
      ext y
      constructor
      · rintro ⟨⟨x, t⟩, hx, rfl⟩
        by_cases hxO : x ∈ O
        · exact Or.inl ⟨(⟨x, hOK hxO⟩, t), hx, rfl⟩
        · refine Or.inr ?_
          have : F (x, t) = (x, t) := Prod.ext (hfix t x hxO) rfl
          rw [this]
          exact ⟨hx, hxO⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨hy, hyO⟩)
        · exact ⟨_, hx, rfl⟩
        · exact ⟨y, hy, Prod.ext (hfix y.2 y.1 hyO) rfl⟩
    rw [this]
    exact (hprop.isClosedMap _ (hA.preimage (by fun_prop))).union
      (hA.inter (hO.isClosed_compl.preimage continuous_fst))
  exact ⟨(isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hF, hclosed, hbij⟩).homeomorph,
    fun _ _ => rfl⟩

/-- A homeomorphism of the plane that moves only points of a disc of radius less than one is the
lower end of a homeomorphism of `ℂ × ℝ` whose upper end is the identity. -/
theorem exists_track (g : ℂ ≃ₜ ℂ) {r : ℝ} (hr : r < 1) (hg : ∀ z, r < ‖z‖ → g z = z) :
    ∃ (G : (ℂ × ℝ) ≃ₜ (ℂ × ℝ)) (r' : ℝ), r' < 1 ∧ (∀ z t, 2 / 3 ≤ t → G (z, t) = (z, t)) ∧
      (∀ z t, t ≤ 1 / 3 → G (z, t) = (g z, t)) ∧ ∀ z t, r' < ‖z‖ → G (z, t) = (z, t) := by
  have h0 : 0 ≤ max r 0 := le_max_right _ _
  have h1 : max r 0 < 1 := max_lt hr one_pos
  obtain ⟨F, hF0, hF1, hF, hfix⟩ := Homeomorph.exists_isotopy_of_starConvex
    ((convex_closedBall (0 : ℂ) (max r 0)).starConvex (mem_closedBall_self h0)) isBounded_closedBall
    g fun z hz => hg z
      ((le_max_left r 0).trans_lt (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)))
  let c : ℝ → unitInterval := fun t => projIcc 0 1 zero_le_one (2 - 3 * t)
  have hc : Continuous c := continuous_projIcc.comp (by fun_prop)
  obtain ⟨G, hG⟩ := exists_homeomorph_of_family (X := ℂ) (T := ℝ) (O := ball 0 ((max r 0 + 1) / 2))
    isOpen_ball (isCompact_closedBall 0 ((max r 0 + 1) / 2)) ball_subset_closedBall
    (f := fun z t => F (c t, z)) (by fun_prop) (fun t => (hF (c t)).bijective) fun t z hz =>
      hfix _ z fun h => hz (mem_ball_zero_iff.2
        ((mem_closedBall_zero_iff.1 h).trans_lt (by linarith)))
  refine ⟨G, max r 0, h1, fun z t ht => ?_, fun z t ht => ?_, fun z t hz => ?_⟩
  · have : c t = 0 := projIcc_of_le_left _ (by linarith)
    rw [hG, this, hF0]
  · have : c t = 1 := projIcc_of_right_le _ (by linarith)
    rw [hG, this, hF1]
  · rw [hG, hfix _ z fun h => absurd (mem_closedBall_zero_iff.1 h) (not_le.2 hz)]

end BarNatan
