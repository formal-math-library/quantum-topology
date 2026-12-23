/-
Closed sliced words drawn as links in bridge position.
-/
import Canon.Bridge.Proofs.Knot.MorseWord.Maxima
import Canon.Bridge.Proofs.Knot.MorseWord.Reach
import Canon.Bridge.Proofs.Knot.MorseWord.Trace
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists
import Canon.Lemmas.Tangle.WordStack
import Canon.Other.Proofs.Lemmas.Knot.Tangle.TracedProjection

/-!
# A closed word gives a link in bridge position

A closed sliced word from whose minima strands climb to crossings is the diagram of a link in
space on which the height is a Morse function with one maximum for each maximum of the word.

## Main results

* `Canon.SlicedTangle.exists_isMorse_represents`
-/

noncomputable section

open Set Filter Topology Autonomous.WordCat
open scoped Manifold ContDiff Real

namespace Canon.SlicedTangle

/-- Whether a slice is a maximum. -/
def isCapSlice (x : Slice Unit (NoCoupon Unit)) : Bool :=
  match x.gen with
  | .cap _ => true
  | _ => false

theorem isCapSlab_slabOfSlice : ∀ x : Slice Unit (NoCoupon Unit),
    TangleB.isCapSlab (slabOfSlice x) = isCapSlice x
  | ⟨_, .crossing _ _ _, _⟩ | ⟨_, .cup _, _⟩ | ⟨_, .cap _, _⟩ => rfl
  | ⟨_, .coupon box, _⟩ => box.elim

/-- A closed curve of a tangle with a word has two critical heights. -/
theorem exists_two_critical {k : ℕ} {T : TangleB 0 k} {w : List (Slab TangleB.RibbonCat.sig)}
    (hW : T.IsMorseWord w) (i : Fin k) : ∃ u u', deriv (T.circleHeight i) u = 0 ∧
      deriv (T.circleHeight i) u' = 0 ∧ T.circleHeight i u < T.circleHeight i u' := by
  have hc := (T.contDiff_circleHeight i).continuous
  obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.2 zero_le_one) hc.continuousOn
  obtain ⟨b, -, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 zero_le_one) hc.continuousOn
  have hall : ∀ τ, T.circleHeight i τ ≤ T.circleHeight i a ∧
      T.circleHeight i b ≤ T.circleHeight i τ := fun τ => by
    obtain ⟨u, hu, e⟩ := (T.circleHeight_periodic i).exists_mem_Ico₀ zero_lt_one τ
    rw [e]
    exact ⟨ha (Ico_subset_Icc_self hu), hb (Ico_subset_Icc_self hu)⟩
  refine ⟨b, a, IsLocalMin.deriv_eq_zero (Eventually.of_forall fun τ => (hall τ).2),
    IsLocalMax.deriv_eq_zero (Eventually.of_forall fun τ => (hall τ).1),
    lt_of_le_of_ne (hall a).2 fun e => ?_⟩
  have hconst : T.circleHeight i = fun _ => T.circleHeight i a :=
    funext fun τ => le_antisymm (hall τ).1 (e ▸ (hall τ).2)
  have h0 : deriv (T.circleHeight i) 0 = 0 := by rw [hconst]; simp
  have h2 := hW.iteratedDeriv_two_ne_zero (κ := Sum.inr i) (t := 0) (mem_univ _) (by
    rw [TangleB.deriv_circleHeight] at h0
    exact h0)
  refine h2 ?_
  show iteratedDeriv 2 (T.circleHeight i) 0 = 0
  rw [hconst]
  simp [iteratedDeriv_succ]

/-- **A closed word in bridge position.** A closed sliced word in which every minimum has a strand
that climbs to a crossing is a diagram of a link in space whose height is Morse and has one local
maximum for each maximum of the word. -/
theorem exists_isMorse_represents (d : SlicedTangle Unit (NoCoupon Unit) [] [])
    (hd : UnorientedWord.CupsReachCrossings (d.slices.map (·.forgetDirections))) :
    ∃ (n : ℕ) (L : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n), L.IsMorse ∧
      (⋃ i, _root_.Knot.heightMaxima (L.component i)).encard = d.slices.countP isCapSlice ∧
      d.linkDiagram.Represents L.toPeriodOne := by
  obtain ⟨a, c, F, -, -, ⟨hbot, htop⟩, hW⟩ :=
    TangleB.exists_isMorseWord_of_isPath (v := []) (w := []) (d.slices.map slabOfSlice)
      (isPath_slabOfSlice d.isPath)
  obtain rfl : a = 0 := by
    have h : F.toTangleB.topWord.length + F.toTangleB.botWord.length = 2 * a :=
      F.toTangleB.length_topWord_add_length_botWord
    rw [hbot, htop] at h
    simp at h
    omega
  set T := F.toTangleB
  refine ⟨c, Kontsevich.circleLink3 T, hW.isMorse_circleLink3, ?_, ?_⟩
  · rw [hW.encard_heightMaxima_circleLink3, List.countP_map]
    congr 2
    funext x
    exact isCapSlab_slabOfSlice x
  refine ⟨TangleB.drawnLink T,
    (Kontsevich.circleLink3 T).toPeriodOne.isIsotopic_move _, ?_⟩
  obtain ⟨js₀, hjs₀⟩ := (hbot ▸ hW.isLevelWord_botWord :
    T.IsLevelWord 0 T.width 0 []).exists_isLevelList
  obtain ⟨js₁, hjs₁⟩ := (htop ▸ hW.isLevelWord_topWord :
    T.IsLevelWord 0 T.width T.height []).exists_isLevelList
  obtain rfl : js₀ = [] := List.eq_nil_of_length_eq_zero hjs₀.length_eq
  obtain rfl : js₁ = [] := List.eq_nil_of_length_eq_zero hjs₁.length_eq
  have himm : ∀ i t, deriv ((TangleB.drawnLink T).shadow i) t ≠ 0 := fun (i : Fin c) t => by
    rw [TangleB.deriv_drawnLink_shadow]
    exact hW.proj_ne_zero (j := (T.circle i t, deriv (T.circle i) t)) (Or.inr ⟨i, t, rfl⟩)
  rcases eq_or_ne d.slices [] with he | hne
  · have hc : c = 0 := Kontsevich.ParenthesizedDiagram.eq_zero_of_isMorseWord_nil
      (T := T) (by simpa [he] using hW)
    refine Traced.isProjectionOf (X := []) d (he ▸ Traced.nil []) himm List.nodup_nil ?_ ?_ <;>
      exact fun (i : Fin c) => (hc ▸ i).elim0
  obtain ⟨X, hT, hnd, -, hcov, hsep⟩ := TangleB.exists_traced d.slices hne d.isPath
    T.height_pos.le le_rfl le_rfl hW hjs₀ hjs₁
  have hmem : ∀ (i : Fin c) u, T.circleHeight i u ∈ Icc 0 T.height := fun i u =>
    ⟨(T.circle_mem_openBox i u).2.2.2.2.1.le, (T.circle_mem_openBox i u).2.2.2.2.2.le⟩
  refine Traced.isProjectionOf d hT himm hnd (fun (i : Fin c) u hdp => ?_) fun (i : Fin c) => ?_
  · obtain ⟨p, hp, h⟩ := hcov i u (hmem i u) hdp
    rw [← TangleB.drawnLink_curve] at h
    exact ⟨p, hp, h⟩
  · obtain ⟨u, u', hu, hu', hlt⟩ := exists_two_critical hW i
    obtain ⟨v₁, v₂, R, X₁, X₂, hv, h₁, h₂, w, hw⟩ :=
      hsep i u u' hu hu' (hmem i u).1 hlt (hmem i u').2
    refine Traced.hasDoublePoint h₁ h₂ (by simp [TangleB.levelPoints]) (hv ▸ hd) _ hw i w ?_
    exact TangleB.drawnLink_curve T i w

end Canon.SlicedTangle

end
