/-
A short lower pair inserted in the square.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Insert
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareState

/-!
# Insertion in the square

The insertion of a short lower pair on an upper axis, read in the plane: the old axes keep their
images, the split axis is cut in two and the new lower axis is the part between.

## Main results

* `FloerAnalysis.Link.exists_planeAxes`: axes inside the square are read in the plane.
* `FloerAnalysis.Link.ReachesDrawing.insert`: the insertion.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff
open Canon

noncomputable section

namespace FloerAnalysis.Link

open MOV
open HeegaardFloer (AngleTorus)

/-- **Axes inside the image of a disc are read in the plane.** -/
theorem exists_planeAxes {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {k : ℕ} {c : ℂ → S} {V : Set ℂ} (hc : BP.IsDisc c V)
    {x y : Fin k → S} {A : Set S} {ξ : Fin k → ℂ → S} (hξ : IsAxes x y A ξ) {K : Fin k → Set ℂ}
    (hK : ∀ i, K i ⊆ V) (himg : ∀ i, ξ i '' axisSeg = c '' K i) :
    ∃ α : Fin k → ℂ → ℂ, IsAxes (fun i => α i (-1)) (fun i => α i 1) ∅ α ∧
      (∀ i, α i '' axisSeg = K i) ∧ (∀ i, c (α i (-1)) = x i ∧ c (α i 1) = y i) ∧
      IsAxes x y A fun i => c ∘ α i := by
  set α : Fin k → ℂ → ℂ := fun i => invFunOn c V ∘ ξ i with hα
  have hmem : ∀ i, ∀ z ∈ axisSeg, ξ i z ∈ c '' V := fun i z hz =>
    image_mono (hK i) (himg i ▸ mem_image_of_mem _ hz)
  have hcα : ∀ i, ∀ z ∈ axisSeg, c (α i z) = ξ i z := fun i z hz => invFunOn_eq (hmem i z hz)
  have himα : ∀ i, α i '' axisSeg = K i := fun i => by
    rw [image_comp, himg, hc.injOn.leftInvOn_invFunOn.image_image' (hK i)]
  have hend : ∀ i, c (α i (-1)) = x i ∧ c (α i 1) = y i := fun i =>
    ⟨(hcα i _ ⟨-1, by norm_num, by simp⟩).trans (hξ.left i),
      (hcα i _ ⟨1, by norm_num, by simp⟩).trans (hξ.right i)⟩
  have hd : ∀ i, ∃ O, BP.IsDisc (α i) O ∧ axisSeg ⊆ O := fun i => by
    obtain ⟨O, hO, hs⟩ := hξ.isDisc i
    exact ⟨_, isDisc_pullback hc hO, fun z hz => ⟨hs hz, hmem i z hz⟩⟩
  have hax : IsAxes (fun i => α i (-1)) (fun i => α i 1) ∅ α :=
    ⟨hd, fun _ => rfl, fun _ => rfl, fun i j hij => by
      show Disjoint (α i '' axisSeg) (α j '' axisSeg)
      rw [himα, himα]
      refine disjoint_left.2 fun z hzi hzj => disjoint_left.1 (hξ.disjoint hij)
        (himg i ▸ mem_image_of_mem c hzi) (himg j ▸ mem_image_of_mem c hzj),
      fun _ => disjoint_empty _⟩
  refine ⟨α, hax, himα, hend, ?_⟩
  have h := isAxes_comp hc hax (fun i => (himα i).le.trans (hK i)) (A := A) fun i => by
    rw [himα, ← himg]; exact hξ.avoids i
  rw [show x = c ∘ fun i => α i (-1) from funext fun i => (hend i).1.symm,
    show y = c ∘ fun i => α i 1 from funext fun i => (hend i).2.symm]
  exact h

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {N : SplittingNode M}
  {ι : AngleTorus → M.carrier} {s : OnComponents r} {L : Knot.Link (𝓡 3) M.carrier r}
  {comp : Fin k → Fin r} {π : Equiv.Perm (Fin k)} {α β : Fin k → ℂ → ℂ}

/-- **An insertion in the square.**  A short lower pair is put on the part of an upper axis between
`u` and `v`, which misses the lower axes. -/
theorem ReachesDrawing.insert (hι : IsTorusFrame N ι) (h : ReachesDrawing s L N ι comp π α β)
    (j : Fin k) {u v : ℝ} (hu : -1 < u) (huv : u < v) (hv : v < 1)
    (hoff : ∀ i, Disjoint (β j '' (((↑) : ℝ → ℂ) '' Icc u v)) (α i '' axisSeg)) {d : ℝ} (hd : d < 1)
    (hend : ∀ i, Disjoint (β j '' (((↑) : ℝ → ℂ) '' Ioo (max d v) 1)) (α i '' axisSeg)) :
    ∃ (π' : Equiv.Perm (Fin (k + 1))) (α' β' : Fin (k + 1) → ℂ → ℂ),
      ReachesDrawing s L N ι (Fin.snoc comp (comp (π j))) π' α' β' ∧
      (∀ i, π' i.castSucc = if i = j then Fin.last k else (π i).castSucc) ∧
      π' (Fin.last k) = (π j).castSucc ∧
      (∀ i, α' i.castSucc (-1) = α i (-1) ∧ α' i.castSucc 1 = α i 1 ∧
        α' i.castSucc '' axisSeg = α i '' axisSeg) ∧
      α' (Fin.last k) (-1) = β j u ∧ α' (Fin.last k) 1 = β j v ∧
      α' (Fin.last k) '' axisSeg = β j '' (((↑) : ℝ → ℂ) '' Icc u v) ∧
      (∀ i, i ≠ j → β' i.castSucc '' axisSeg = β i '' axisSeg) ∧
      β' j.castSucc '' axisSeg = β j '' (((↑) : ℝ → ℂ) '' Icc (-1) u) ∧
      β' (Fin.last k) '' axisSeg = β j '' (((↑) : ℝ → ℂ) '' Icc v 1) := by
  obtain ⟨hD, P, L', e, hs, hL, hP, hξ, hη⟩ := h
  obtain ⟨φ, hφ, hc, hdisc, -⟩ := hι.exists_identification hP.toIsPlaced
  set c := drawingChart e ι
  have hseg : ∀ {a b : ℝ}, -1 ≤ a → b ≤ 1 → ((↑) : ℝ → ℂ) '' Icc a b ⊆ axisSeg := fun ha hb =>
    image_mono (Icc_subset_Icc ha hb)
  have hdis : ∀ {T : Set ℂ}, T ⊆ axisSeg → ∀ i, Disjoint (β j '' T) (α i '' axisSeg) →
      Disjoint ((c ∘ β j) '' T) ((c ∘ α i) '' axisSeg) := fun {T} hT i hd => by
    rw [image_comp, image_comp]
    exact hd.image hdisc.injOn ((image_mono hT).trans (hD.upper_subset j)) (hD.lower_subset i)
  obtain ⟨Q, L'', e', π', ξ', η', hsteps, hiso, hQ, hξ', hη', hw, hwl, hz, hzl, hπ, hπl, hA, hAl,
    hB, hBj, hBl⟩ := hP.exists_insert_lower hξ hη j hu huv hv
    (fun i => hdis (hseg hu.le hv.le) i (hoff i)) (d := max d v) (max_lt hd hv)
    fun i => hdis (image_mono fun x hx =>
      ⟨by linarith [le_max_right d v, hx.1], hx.2.le⟩) i (hend i)
  obtain ⟨φ', hφ', hc', hdisc', -⟩ := hι.exists_identification hQ.toIsPlaced
  set c' := drawingChart e' ι
  have hread : ∀ z, e (c z) = ι (squareChart z) ∧ e' (c' z) = ι (squareChart z) := fun z => by
    refine ⟨?_, ?_⟩
    · rw [hc, ← hφ, comp_apply, φ.apply_symm_apply]
    · rw [hc', ← hφ', comp_apply, φ'.apply_symm_apply]
  have hpt : ∀ {q : Q.D.Surface} {z : ℂ}, e' q = e (c z) → c' z = q := fun {q z} hq =>
    hQ.isEmbedding.injective ((hread z).2.trans ((hread z).1.symm.trans hq.symm))
  have himage : ∀ {T : Set Q.D.Surface} {K : Set ℂ}, e' '' T = e '' (c '' K) → T = c' '' K :=
    fun {T K} hT => by
      refine hQ.isEmbedding.injective.image_injective (hT.trans ?_)
      rw [image_image, image_image]
      exact image_congr fun z _ => (hread z).1.trans (hread z).2.symm
  let KA : Fin (k + 1) → Set ℂ :=
    Fin.snoc (fun i => α i '' axisSeg) (β j '' (((↑) : ℝ → ℂ) '' Icc u v))
  let KB : Fin (k + 1) → Set ℂ :=
    Fin.snoc (update (fun i => β i '' axisSeg) j (β j '' (((↑) : ℝ → ℂ) '' Icc (-1) u)))
      (β j '' (((↑) : ℝ → ℂ) '' Icc v 1))
  have hKA : ∀ i : Fin k, KA i.castSucc = α i '' axisSeg := fun i => Fin.snoc_castSucc _ _ _
  have hKAl : KA (Fin.last k) = β j '' (((↑) : ℝ → ℂ) '' Icc u v) := Fin.snoc_last _ _
  have hKBl : KB (Fin.last k) = β j '' (((↑) : ℝ → ℂ) '' Icc v 1) := Fin.snoc_last _ _
  have hKBj : KB j.castSucc = β j '' (((↑) : ℝ → ℂ) '' Icc (-1) u) :=
    (Fin.snoc_castSucc _ _ _).trans (update_self _ _ _)
  have hKB : ∀ i : Fin k, i ≠ j → KB i.castSucc = β i '' axisSeg := fun i hi =>
    (Fin.snoc_castSucc _ _ _).trans (update_of_ne hi _ _)
  have hKAS : ∀ m, KA m ⊆ unitSquare := fun m => by
    induction m using Fin.lastCases with
    | last => exact hKAl ▸ (image_mono (hseg hu.le hv.le)).trans (hD.upper_subset j)
    | cast i => exact (hKA i).le.trans (hD.lower_subset i)
  have hKBS : ∀ m, KB m ⊆ unitSquare := fun m => by
    induction m using Fin.lastCases with
    | last => exact hKBl ▸ (image_mono (hseg (hu.trans huv).le le_rfl)).trans (hD.upper_subset j)
    | cast i =>
      rcases eq_or_ne i j with rfl | hij
      · exact hKBj ▸ (image_mono (hseg le_rfl (huv.trans hv).le)).trans (hD.upper_subset i)
      · exact (hKB i hij).le.trans (hD.upper_subset i)
  obtain ⟨α', hα', himA, hendA, hξc⟩ := exists_planeAxes hdisc' hξ' (K := KA) hKAS fun m =>
    himage (by
      induction m using Fin.lastCases with
      | last => rw [hKAl, ← image_comp c]; exact hAl
      | cast i => rw [hKA, ← image_comp c]; exact hA i)
  obtain ⟨β', hβ', himB, hendB, hηc⟩ := exists_planeAxes hdisc' hη' (K := KB) hKBS fun m =>
    himage (by
      induction m using Fin.lastCases with
      | last => rw [hKBl, ← image_comp c]; exact hBl
      | cast i =>
        rcases eq_or_ne i j with rfl | hij
        · rw [hKBj, ← image_comp c]; exact hBj
        · rw [hKB i hij, ← image_comp c]; exact hB i hij)
  have hmem : ∀ (m : Fin (k + 1)) (x : ℂ), x ∈ axisSeg → α' m x ∈ unitSquare := fun m x hx =>
    hKAS m (himA m ▸ mem_image_of_mem _ hx)
  have hmemB : ∀ m, β' m '' axisSeg ⊆ unitSquare := fun m => (himB m).le.trans (hKBS m)
  have h1m : (-1 : ℂ) ∈ axisSeg := ⟨-1, by norm_num, by simp⟩
  have h1 : (1 : ℂ) ∈ axisSeg := ⟨1, by norm_num, by simp⟩
  have hup : IsAxes (fun m => α' m 1) (fun m => α' (π' m) (-1)) ∅ β' := by
    refine ⟨hβ'.isDisc, fun m => ?_, fun m => ?_, hβ'.disjoint, hβ'.avoids⟩
    · exact hdisc'.injOn (hmemB m (mem_image_of_mem _ h1m)) (hmem m 1 h1)
        ((hendB m).1.trans (hendA m).2.symm)
    · exact hdisc'.injOn (hmemB m (mem_image_of_mem _ h1)) (hmem (π' m) (-1) h1m)
        ((hendB m).2.trans (hendA (π' m)).1.symm)
  have hsame : ∀ {m : Fin (k + 1)} {x y : ℂ}, x ∈ axisSeg → y ∈ unitSquare → c' (α' m x) = c' y →
      α' m x = y := fun hx hy he => hdisc'.injOn (hmem _ _ hx) hy he
  have hβu : ∀ {w : ℝ}, w ∈ Icc (-1 : ℝ) 1 → β j w ∈ unitSquare := fun {w} hw =>
    hD.upper_subset j ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  refine ⟨π', α', β', ⟨⟨hα', hup, fun m => by
    rintro _ ⟨x, hx, rfl⟩; exact hmem m x hx, hmemB⟩, Q, L'', e',
    hs.trans hsteps, hL.trans hiso, hQ, hξc, hηc⟩, hπ, hπl, fun i => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_,
    fun i hi => ?_, ?_, ?_⟩
  · refine hsame h1m (hD.lower_subset i (mem_image_of_mem _ h1m)) ?_
    rw [(hendA _).1, hpt]
    exact (hz i).trans (congrArg e (hξ.left i).symm)
  · refine hsame h1 (hD.lower_subset i (mem_image_of_mem _ h1)) ?_
    rw [(hendA _).2, hpt]
    exact (hw i).trans (congrArg e (hξ.right i).symm)
  · exact (himA _).trans (hKA i)
  · refine hsame h1m (hβu ⟨hu.le, (huv.trans hv).le⟩) ?_
    rw [(hendA _).1, hpt]
    exact hzl
  · refine hsame h1 (hβu ⟨(hu.trans huv).le, hv.le⟩) ?_
    rw [(hendA _).2, hpt]
    exact hwl
  · exact (himA _).trans hKAl
  · exact (himB _).trans (hKB i hi)
  · exact (himB _).trans hKBj
  · exact (himB _).trans hKBl

end FloerAnalysis.Link

end
