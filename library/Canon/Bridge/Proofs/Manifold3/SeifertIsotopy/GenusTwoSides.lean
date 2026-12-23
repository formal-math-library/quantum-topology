/-
The closed sides of every level between the saddles.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.MiddleLevel
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Setting
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.ClosedSide
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.SideGroups
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.SideSurjectiveLower
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.SideSurjectiveUpper

/-!
# The two sides of a level between the saddles

A closed side is path connected with the group of the open side, free of rank two. An isotopy
carries the middle level with its sides onto any level between the saddles, so the group of each
of these levels maps onto those of its sides as soon as that of the middle level does.

## Main results

* `Manifold3.SeifertIsotopy.isPathConnected_closedSide`
* `Manifold3.SeifertBlocks.IsSweep.genusTwoSides_of_middle`
* `Manifold3.SeifertBlocks.IsSweep.genusTwoSides`: every level between the saddles has genus two
  with both sides.
-/

open Set Function Topology FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A closed side of a level with a band flow is path connected when the open side is. -/
theorem isPathConnected_closedSide {M : Type*} [TopologicalSpace M] {h : M → ℝ}
    {Θ : ℝ → M → M} {t δ : ℝ} (hΘ : Thin.IsBandFlow h Θ t δ)
    (hc : IsPathConnected {y | t < h y}) : IsPathConnected {y | t ≤ h y} := by
  obtain ⟨x₀, hx₀, hjoin⟩ := hc
  have sub : {y | t < h y} ⊆ {y | t ≤ h y} := fun y (hy : t < h y) => hy.le
  refine ⟨x₀, sub hx₀, fun {y} hy => ?_⟩
  rcases (show t ≤ h y from hy).lt_or_eq with h' | h'
  · exact (hjoin h').mono sub
  have hθ : ∀ s ∈ Icc (0 : ℝ) 1, h (Θ (s * δ) y) = t + s * δ := fun s hs => by
    rw [hΘ.height _ _ (by simp [← h', hΘ.pos.le]) ?_, ← h']
    rw [← h', abs_le]
    constructor <;> nlinarith [hΘ.pos, hs.1, hs.2]
  have j : JoinedIn {y | t ≤ h y} (Θ (1 * δ) y) y := by
    refine JoinedIn.symm
      ⟨⟨⟨fun s => Θ ((s : ℝ) * δ) y, ?_⟩, by simp [hΘ.map_zero], by simp⟩, fun s => ?_⟩
    · exact hΘ.continuous.comp (f := fun s : unitInterval => ((s : ℝ) * δ, y)) (by fun_prop)
    · show t ≤ h (Θ ((s : ℝ) * δ) y)
      rw [hθ _ s.2]
      nlinarith [s.2.1, hΘ.pos]
  refine ((hjoin (show t < h (Θ (1 * δ) y) from ?_)).mono sub).trans j
  rw [hθ 1 ⟨zero_le_one, le_rfl⟩]
  linarith [hΘ.pos]

end Manifold3.SeifertIsotopy

namespace Manifold3.SeifertBlocks.IsSweep

open SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {α β a b : Fin 3 → ℤ} {B : SeifertBlocks o α β a b} {ε t : ℝ}

/-- A homeomorphism carrying a set with a subset onto others carries surjectivity on groups. -/
private theorem surjective_map_image {N : Type} [TopologicalSpace N] (Φ : N ≃ₜ N)
    {L A L' A' : Set N} (hLA : L ⊆ A) (hLA' : L' ⊆ A') (hL : ∀ y, y ∈ L ↔ Φ y ∈ L')
    (hA : ∀ y, y ∈ A ↔ Φ y ∈ A')
    (h : ∀ x : L, Surjective (FundamentalGroup.map (ContinuousMap.inclusion hLA) x)) (x : L') :
    Surjective (FundamentalGroup.map (ContinuousMap.inclusion hLA') x) := by
  obtain ⟨y, rfl⟩ := (Φ.subtype hL).surjective x
  intro w
  obtain ⟨w', rfl⟩ :=
    (map_homeomorph_bijective (Φ.subtype hA) (ContinuousMap.inclusion hLA y)).2 w
  obtain ⟨v, rfl⟩ := h y w'
  refine ⟨FundamentalGroup.map (Φ.subtype hL : C(L, L')) y v, ?_⟩
  refine (map_comp_apply _ _ _ _).symm.trans (Eq.trans ?_
    (map_comp_apply (Φ.subtype hA : C(A, A')) (ContinuousMap.inclusion hLA) y v))
  rfl

variable (hB : B.IsSweep ε)
include hB

/-- **The sides of every level between the saddles**, from the middle one. -/
theorem genusTwoSides_of_middle (hε : ε ≤ 1 / 1000) (hg : IsSaddleProfile (Sweep.profile ε))
    (ht : t ∈ Ioo (Sweep.lowSaddle ε) (Sweep.highSaddle ε))
    (hup : ∀ x, Surjective (FundamentalGroup.map (ContinuousMap.inclusion
      (fun y (hy : B.height ε y = Sweep.potential Sweep.saddle) => hy.ge) :
        C({y | B.height ε y = Sweep.potential Sweep.saddle},
          {y | Sweep.potential Sweep.saddle ≤ B.height ε y})) x))
    (hlo : ∀ x, Surjective (FundamentalGroup.map (ContinuousMap.inclusion
      (fun y (hy : B.height ε y = Sweep.potential Sweep.saddle) => hy.le) :
        C({y | B.height ε y = Sweep.potential Sweep.saddle},
          {y | B.height ε y ≤ Sweep.potential Sweep.saddle})) x)) :
    GenusTwoSides (B.height ε) t := by
  obtain ⟨h1, -, h3⟩ := hB.values_ordered
  obtain ⟨δ, Θ, hΘ, -⟩ :=
    hB.exists_isBandFlow (t := t) ⟨h1.trans ht.1, ht.2.trans h3⟩ ht.1.ne' ht.2.ne
  have hh := (B.contMDiff_height ε).continuous
  obtain ⟨hcu, hfu⟩ := hB.exists_freeBasis_above hε hg ht
  obtain ⟨hcl, hfl⟩ := hB.exists_freeBasis_below hε hg ht
  have hPu : IsPathConnected {y | t ≤ B.height ε y} := isPathConnected_closedSide hΘ hcu
  have hPl : IsPathConnected {y | B.height ε y ≤ t} := by
    have := isPathConnected_closedSide hΘ.neg (by simpa using hcl)
    simpa using this
  obtain ⟨Φ, -, hΦ, -⟩ := hB.exists_middle_eq ht
  refine ⟨hB.isOfType_middle (hε.trans (by norm_num)) hg ht,
    surjective_map_image Φ.toHomeomorph _ _ (fun y => (hΦ y).2.symm) (fun y => (hΦ y).1.symm)
      hlo,
    surjective_map_image Φ.toHomeomorph _ _ (fun y => (hΦ y).2.symm) (fun y => ?_) hup,
    fun x => ?_, fun x => ?_⟩
  · show Sweep.potential Sweep.saddle ≤ B.height ε y ↔ t ≤ B.height ε (Φ y)
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, ← not_le, ← not_le, (hΦ y).1, eq_comm, ← (hΦ y).2,
      eq_comm]
  · obtain ⟨y, hy⟩ := hcl.nonempty
    obtain ⟨e⟩ := hfl ⟨y, hy⟩
    have := isPathConnected_iff_pathConnectedSpace.1 hPl
    exact ⟨(fundamentalGroupMulEquivOfPathConnected _ _).trans
      ((MulEquiv.ofBijective _ (bijective_map_lt_le hΘ hh ⟨y, hy⟩)).symm.trans e)⟩
  · obtain ⟨y, hy⟩ := hcu.nonempty
    obtain ⟨f, -⟩ := hfu ⟨y, hy⟩
    have := isPathConnected_iff_pathConnectedSpace.1 hPu
    exact ⟨(fundamentalGroupMulEquivOfPathConnected _ _).trans
      ((MulEquiv.ofBijective _ (bijective_map_gt_ge hΘ hh ⟨y, hy⟩)).symm.trans f)⟩

/-- **The sides of every level between the saddles**: each is a handlebody group of rank two onto
which the group of the level maps. -/
theorem genusTwoSides (hε : ε ≤ 1 / 1000) (hg : IsSaddleProfile (Sweep.profile ε))
    (ht : t ∈ Ioo (Sweep.lowSaddle ε) (Sweep.highSaddle ε)) : GenusTwoSides (B.height ε) t :=
  hB.genusTwoSides_of_middle hε hg ht (hB.surjective_map_middle_upper hε hg)
    (hB.surjective_map_middle_lower hε hg)

end Manifold3.SeifertBlocks.IsSweep

end
