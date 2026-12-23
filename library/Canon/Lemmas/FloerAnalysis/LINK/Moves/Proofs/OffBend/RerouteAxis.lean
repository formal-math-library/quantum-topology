/-
An axis led round a set which its neighbours cross at windows.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.AxesExist
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Windows

/-!
# Rerouted axes

Axes from `x` to `y` miss `G`, and those which meet a larger closed set `Z` with connected
complement lie in the boxes of windows of `Z`, each in its own box.  Then the complement of `Z`
stays connected without the axes other than a given one, so that one may be replaced by an axis
off `Z` and off the others.

## Main results

* `FloerAnalysis.Link.exists_rerouteAxis`: the new axis.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {k : ℕ}

/-- Removing the axes of windows with disjoint boxes keeps a connected open set connected. -/
private theorem isPreconnected_diff_windowAxes {Y : Set S} (hYo : IsOpen Y)
    (hY : IsPreconnected Y) {ψ : Fin k → ℂ → S} (J : Set (Fin k))
    (hψ : ∀ j ∈ J, ∃ O, BP.IsDisc (ψ j) O ∧ windowBox ⊆ O ∧
      ∀ z ∈ windowBox, ψ j z ∈ Y ↔ z.re ≠ 0)
    (hbox : J.Pairwise fun i j => Disjoint (ψ i '' windowBox) (ψ j '' windowBox)) :
    IsOpen (Y \ ⋃ j ∈ J, ψ j '' axisSeg) ∧ IsPreconnected (Y \ ⋃ j ∈ J, ψ j '' axisSeg) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  induction J, J.toFinite using Set.Finite.induction_on with
  | empty => simpa using ⟨hYo, hY⟩
  | @insert a t hat _ ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => hψ j (mem_insert_of_mem _ hj))
      (hbox.mono (subset_insert _ _))
    obtain ⟨O, hO, hwO, hwY⟩ := hψ a (mem_insert _ _)
    rw [biUnion_insert, union_comm, ← sdiff_sdiff]
    refine ⟨h1.sdiff (isCompact_image_axisSeg hO
      (axisSeg_subset_windowBox.trans hwO)).isClosed,
      isPreconnected_diff_image_axisSeg_of_window hO hwO h1 h2 fun z hz =>
        ⟨fun h => (hwY z hz).1 h.1, fun h => ⟨(hwY z hz).2 h, ?_⟩⟩⟩
    simp only [mem_iUnion, not_exists]
    exact fun j hj hzj => disjoint_left.1
      (hbox (mem_insert a t) (mem_insert_of_mem _ hj) fun e => hat (e ▸ hj))
      (mem_image_of_mem _ hz) (image_mono axisSeg_subset_windowBox hzj)

/-- **A rerouted axis.**  Axes off `G ⊆ Z` which meet the closed set `Z` with connected complement
only as the axes of windows of `Z` with disjoint boxes leave room for an axis off `Z` in place of
any one of these. -/
theorem exists_rerouteAxis {x y : Fin k → S} {G Z : Set S} (hGZ : G ⊆ Z) (hZ : IsClosed Z)
    (hY : IsPreconnected Zᶜ) {ξ : Fin k → ℂ → S} (hξ : IsAxes x y G ξ)
    (hxy : ∀ i, x i ∉ Z ∧ y i ∉ Z) {I : Set (Fin k)}
    (hoff : ∀ i ∉ I, Disjoint (ξ i '' axisSeg) Z) {ψ : Fin k → ℂ → S}
    (hψ : ∀ i ∈ I, ∃ O, BP.IsDisc (ψ i) O ∧ windowBox ⊆ O ∧
      (∀ z ∈ windowBox, ψ i z ∈ Z ↔ z.re = 0) ∧ ψ i '' axisSeg = ξ i '' axisSeg)
    (hbox : I.Pairwise fun i j => Disjoint (ψ i '' windowBox) (ψ j '' windowBox))
    {i : Fin k} (hi : i ∈ I) :
    ∃ ζ, IsAxes x y G (Function.update ξ i ζ) ∧ Disjoint (ζ '' axisSeg) Z := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  -- without the other axes the complement of `Z` stays connected
  obtain ⟨h1, h2⟩ := isPreconnected_diff_windowAxes hZ.isOpen_compl hY (I \ {i})
    (fun j hj => (hψ j hj.1).imp fun O ⟨hO, hwO, hwZ, _⟩ =>
      ⟨hO, hwO, fun z hz => (hwZ z hz).not⟩) (hbox.mono sdiff_subset)
  rw [iUnion₂_congr fun j (hj : j ∈ I \ {i}) => (hψ j hj.1).choose_spec.2.2.2] at h1 h2
  obtain ⟨h3, h4⟩ := isPreconnected_diff_axisSet (ξ := ξ) Iᶜ (fun j _ => hξ.isDisc j)
    (fun a _ b _ hab => hξ.disjoint hab) h1 h2 fun j hj p hp =>
      ⟨disjoint_left.1 (hoff j hj) hp, by
        simp only [mem_iUnion, not_exists]
        exact fun l hl hpl => disjoint_left.1 (hξ.disjoint fun e : j = l => hj (e ▸ hl.1)) hp hpl⟩
  have hmem : ∀ p ∈ ξ i '' axisSeg, p ∉ Z →
      p ∈ (Zᶜ \ ⋃ j ∈ I \ {i}, ξ j '' axisSeg) \ ⋃ j ∈ Iᶜ, ξ j '' axisSeg := fun p hp hpZ => by
    refine ⟨⟨hpZ, ?_⟩, ?_⟩ <;> simp only [mem_iUnion, not_exists]
    · exact fun j hj hpj => disjoint_left.1 (hξ.disjoint fun e : i = j => hj.2 e.symm) hp hpj
    · exact fun j hj hpj => disjoint_left.1 (hξ.disjoint fun e : i = j => hj (e ▸ hi)) hp hpj
  obtain ⟨O, hO, hsO⟩ := hξ.isDisc i
  have hl : (-1 : ℂ) ∈ axisSeg := ⟨-1, by norm_num, by simp⟩
  have hr : (1 : ℂ) ∈ axisSeg := ⟨1, by norm_num, by simp⟩
  have hne : x i ≠ y i := fun e => by
    rw [← hξ.left i, ← hξ.right i] at e
    have := congrArg Complex.re (hO.injOn (hsO hl) (hsO hr) e)
    norm_num at this
  obtain ⟨ζ, O', hζ, hζO, hζl, hζr, hζsub⟩ := exists_axis_of_isPreconnected h3 h4
    (hmem _ ⟨-1, hl, hξ.left i⟩ (hxy i).1) (hmem _ ⟨1, hr, hξ.right i⟩ (hxy i).2) hne
  have hZd : Disjoint (ζ '' axisSeg) Z := disjoint_left.2 fun p hp => (hζsub hp).1.1
  have hother : ∀ j, j ≠ i → Disjoint (ζ '' axisSeg) (ξ j '' axisSeg) := fun j hji =>
    disjoint_left.2 fun p hp hpj => by
      by_cases hjI : j ∈ I
      · exact (hζsub hp).1.2 (mem_biUnion (x := j) ⟨hjI, hji⟩ hpj)
      · exact (hζsub hp).2 (mem_biUnion (x := j) hjI hpj)
  refine ⟨ζ, ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun a b hab => ?_, fun j => ?_⟩, hZd⟩
  · rcases eq_or_ne j i with rfl | hji
    · exact ⟨O', by simpa using hζ, hζO⟩
    · simpa [update_of_ne hji] using hξ.isDisc j
  · rcases eq_or_ne j i with rfl | hji
    · simpa using hζl
    · simpa [update_of_ne hji] using hξ.left j
  · rcases eq_or_ne j i with rfl | hji
    · simpa using hζr
    · simpa [update_of_ne hji] using hξ.right j
  · by_cases ha : a = i <;> by_cases hb : b = i
    · exact absurd (ha.trans hb.symm) hab
    · simpa [ha, update_of_ne hb] using hother b hb
    · simpa [update_of_ne ha, hb] using (hother a ha).symm
    · simpa [update_of_ne ha, update_of_ne hb] using hξ.disjoint hab
  · rcases eq_or_ne j i with rfl | hji
    · simpa using hZd.mono_right hGZ
    · simpa [update_of_ne hji] using hξ.avoids j

end FloerAnalysis.Link

end
