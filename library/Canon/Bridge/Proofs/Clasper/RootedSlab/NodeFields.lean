/-
The position of the tubes and lines of a picture at a node.
-/
import Canon.Bridge.Proofs.Clasper.RootedSlab.Picture
import Canon.Lemmas.Clasper.RootedSlab.NodePicture
import Canon.Lemmas.Clasper.RootedSlab.NodeRegions
import Canon.Lemmas.Clasper.TreeSurgery.Tame

/-!
# The position of a picture at a node

In a picture at a node the tubes other than the root lie over the band, the lines are finitely
many points of the band, and no tube meets a line.

## Main results

* `Clasper.RootedSlab.eq_of_slotDir_mul`: discs and bands at different slots.
* `Clasper.RootedSlab.nodeTubes_mem_band`, `finite_nodeLines`, `nodeLines_subset_band`,
  `nodeTubes_notMem_nodeLines`: the position.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Clasper.RootedSlab

/-- A band at one slot misses the disc and the band at another. -/
theorem eq_of_slotDir_mul {j k : Fin 3} {u v : ℂ}
    (hu : u ∈ closedBall (1 : ℂ) (21 / 10) ∪ band) (hv : v ∈ band)
    (h : slotDir j * u = slotDir k * v) : j = k := by
  refine slot_eq_of_mem_overlap (p := ((0 : ℝ), u)) (q := ((0 : ℝ), v)) ?_
    ⟨by norm_num, hv.1, hv.2.1, hv.2.2⟩ (Prod.ext rfl h)
  rcases hu with hu | hu
  · exact Or.inl ⟨by norm_num, by simpa [dist_eq_norm] using hu⟩
  · exact Or.inr hu

/-- The standard tube lies over the disc of the root. -/
theorem stdTube_mem_disc (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (stdTube (t, w)).2 ∈ closedBall (1 : ℂ) (206 / 100) := by
  rw [mem_closedBall, dist_eq_norm]
  linarith [(TreeSurgery.tubeRegion_bounds
    (TreeSurgery.stdTube_mem_tubeRegion t (hw.trans (by norm_num)))).2.2]

/-- The tubes of a rooted picture lie over the disc of the root and its band. -/
theorem IsRootPicture.mem_disc_union_band {ι : Type*} {n : ℕ} {τ : ι → ℝ × ℂ → ℝ × ℂ} {r : ι}
    {Z : Set ℂ} {f : ℝ × ℂ → ℝ × ℂ} (h : IsRootPicture n τ r Z f) (x : ι) (t : ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : (τ x (t, w)).2 ∈ closedBall (1 : ℂ) (21 / 10) ∪ band := by
  rcases eq_or_ne x r with rfl | hx
  · rw [h.root]
    exact Or.inl (closedBall_subset_closedBall (by norm_num) (stdTube_mem_disc t hw))
  · exact Or.inr (h.branch x hx t w hw)

/-- The plane coordinate of a point carried from a slot of a node to the root. -/
theorem nodeMap_snd (σ : ℂ → ℂ) (tw : Bool) (k : Fin 3) (p : ℝ × ℂ) :
    (nodeMap σ tw k p).2 = σ (stdFlip tw (0, slotDir k * p.2)).2 :=
  congrArg σ (stdFlip_snd tw (slotRot k p))

/-- Flipping the plane is injective. -/
theorem injective_flip_snd (tw : Bool) : Injective fun u : ℂ => (stdFlip tw ((0 : ℝ), u)).2 :=
  fun u v e => by
    have := congrArg (fun z : ℂ => (stdFlip tw ((0 : ℝ), z)).2) e
    simp only at this
    rwa [← stdFlip_snd, ← stdFlip_snd, stdFlip_stdFlip, stdFlip_stdFlip] at this

variable {A B : Type*} {a b : ℕ} {τA : A → ℝ × ℂ → ℝ × ℂ} {rA : A} {ZA : Set ℂ}
  {fA : ℝ × ℂ → ℝ × ℂ} {τB : B → ℝ × ℂ → ℝ × ℂ} {rB : B} {ZB : Set ℂ} {fB : ℝ × ℂ → ℝ × ℂ}
  (hA : IsRootPicture a τA rA ZA fA) (hB : IsRootPicture b τB rB ZB fB) (tw : Bool) {σ : ℂ → ℂ}

include hA hB in
/-- Every tube at a node other than the root is carried from its content. -/
theorem exists_nodeTubes_snd {x : Option (Option (A ⊕ B))} (hx : x ≠ none) (t : ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ 1) :
    ∃ u ∈ slotContent, (nodeTubes σ tw τA τB x (t, w)).2 = σ (stdFlip tw (0, u)).2 := by
  rcases x with _ | _ | y | y
  · exact absurd rfl hx
  · refine ⟨(stdTube (t, w)).2,
      Or.inl (closedBall_subset_closedBall (by norm_num) (stdTube_mem_disc t hw)), ?_⟩
    rw [show nodeTubes σ tw τA τB (some none) (t, w) = nodeMap σ tw 0 (stdTube (t, w)) from rfl,
      nodeMap_snd, slotDir_zero, one_mul]
  · exact ⟨_, Or.inr (mem_iUnion₂.2 ⟨1, Or.inl rfl, _, hA.mem_disc_union_band y t hw, rfl⟩),
      nodeMap_snd σ tw 1 _⟩
  · exact ⟨_, Or.inr (mem_iUnion₂.2 ⟨2, Or.inr rfl, _, hB.mem_disc_union_band y t hw, rfl⟩),
      nodeMap_snd σ tw 2 _⟩

include hA hB in
/-- The tubes at a node other than the root lie over the band. -/
theorem nodeTubes_mem_band (hσ : MapsTo σ nodeContent band) {x : Option (Option (A ⊕ B))}
    (hx : x ≠ none) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (nodeTubes σ tw τA τB x (t, w)).2 ∈ band := by
  obtain ⟨u, hu, e⟩ := exists_nodeTubes_snd hA hB tw (σ := σ) hx t hw
  rw [e]
  exact hσ (flip_mem_nodeContent tw hu)

include hA hB in
/-- The lines at a node are finitely many. -/
theorem finite_nodeLines : (nodeLines σ tw ZA ZB).Finite :=
  (((hA.finite.image _).union (hB.finite.image _)).image _).image _

include hA hB in
/-- The lines at a node lie over the band. -/
theorem nodeLines_subset_band (hσ : MapsTo σ nodeContent band) :
    nodeLines σ tw ZA ZB ⊆ band := by
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  refine hσ (flip_mem_nodeContent tw (Or.inr ?_))
  rcases hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · exact mem_iUnion₂.2 ⟨1, Or.inl rfl, v, Or.inr (hA.subset_band hv), rfl⟩
  · exact mem_iUnion₂.2 ⟨2, Or.inr rfl, v, Or.inr (hB.subset_band hv), rfl⟩

include hA hB in
/-- No tube at a node meets a line there. -/
theorem nodeTubes_notMem_nodeLines (hσi : Injective σ)
    (hσid : ∀ z : ℂ, z.re ≤ 306 / 100 → σ z = z) (x : Option (Option (A ⊕ B))) (t : ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : (nodeTubes σ tw τA τB x (t, w)).2 ∉ nodeLines σ tw ZA ZB := by
  intro hmem
  have key : ∀ k u, u ∈ closedBall (1 : ℂ) (21 / 10) ∪ band →
      σ (stdFlip tw (0, slotDir k * u)).2 ∈ nodeLines σ tw ZA ZB →
      (k = 1 ∧ u ∈ ZA) ∨ k = 2 ∧ u ∈ ZB := by
    intro k u hu h
    rw [nodeLines, hσi.mem_set_image, (injective_flip_snd tw).mem_set_image (f := fun u : ℂ =>
      (stdFlip tw ((0 : ℝ), u)).2)] at h
    have hne : ∀ j : Fin 3, slotDir j ≠ 0 := fun j h0 => by
      simpa [h0] using norm_slotDir j
    rcases h with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
    · obtain rfl := eq_of_slotDir_mul hu (hA.subset_band hv) e.symm
      exact Or.inl ⟨rfl, mul_left_cancel₀ (hne 1) e ▸ hv⟩
    · obtain rfl := eq_of_slotDir_mul hu (hB.subset_band hv) e.symm
      exact Or.inr ⟨rfl, mul_left_cancel₀ (hne 2) e ▸ hv⟩
  rcases x with _ | _ | y | y
  · obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := hmem
    have h1 : (stdTube (t, w)).2.re ≤ 306 / 100 := by
      have := stdTube_mem_disc t hw
      rw [mem_closedBall, dist_eq_norm] at this
      have := (Complex.re_le_norm _).trans this
      simp only [Complex.sub_re, Complex.one_re] at this
      linarith
    have h2 := hσi (e.trans (hσid _ h1).symm)
    have hre : u.re < 6 / 5 := by
      rcases hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · exact re_slotDir_mul_lt (by decide) (hA.subset_band hv)
      · exact re_slotDir_mul_lt (by decide) (hB.subset_band hv)
    have h3 := congrArg Complex.re h2
    have h4 : (stdFlip tw ((0 : ℝ), u)).2.re = 26 / 5 - u.re := by
      cases tw <;> simp [stdFlip]
    linarith
  · rw [show nodeTubes σ tw τA τB (some none) (t, w) = nodeMap σ tw 0 (stdTube (t, w)) from rfl,
      nodeMap_snd] at hmem
    rcases key 0 _ (Or.inl (closedBall_subset_closedBall (by norm_num)
      (stdTube_mem_disc t hw))) hmem with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)
  · rw [show nodeTubes σ tw τA τB (some (some (.inl y))) (t, w) = nodeMap σ tw 1 (τA y (t, w))
      from rfl, nodeMap_snd] at hmem
    rcases key 1 _ (hA.mem_disc_union_band y t hw) hmem with ⟨-, h⟩ | ⟨h, -⟩
    · exact hA.avoid y t w hw h
    · exact absurd h (by decide)
  · rw [show nodeTubes σ tw τA τB (some (some (.inr y))) (t, w) = nodeMap σ tw 2 (τB y (t, w))
      from rfl, nodeMap_snd] at hmem
    rcases key 2 _ (hB.mem_disc_union_band y t hw) hmem with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h (by decide)
    · exact hB.avoid y t w hw h

end Clasper.RootedSlab
