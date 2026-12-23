/-
Local lifts of functions that split along two families of cuts.
-/
import Canon.Lemmas.FloerAnalysis.ISO.CrossingSides
import Canon.Lemmas.FloerAnalysis.ISO.Witness
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain

/-!
# Local lifts of split functions

Near every point of a cut an integer function continuous off the cuts takes one value on each
side, so it becomes continuous when a multiple of the cut function is added.  So near every point
a function that splits along two families of cuts, as a periodic domain does, plus a combination
of the cut functions is continuous.  Conversely the values of a periodic lift split along the
two families.

## Main results

* `FloerAnalysis.Isotopy.exists_localLift`: the local lifts.
* `FloerAnalysis.Isotopy.IsPeriodicLift.exists_isSplit`: the values of a lift split.
-/

open Set Filter Topology

namespace FloerAnalysis.Isotopy

variable {X : Type*} [TopologicalSpace X] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Off the other cuts a point has a neighbourhood meeting one cut of the family only. -/
theorem CutFamily.others_compl_mem_nhds (F : CutFamily X ι) {p : X} {i : ι}
    (hp : p ∈ F.curve i) : (⋃ j ∈ ({i}ᶜ : Set ι), F.curve j)ᶜ ∈ 𝓝 p := by
  refine ((Set.toFinite _).isClosed_biUnion
    fun j _ => (F.isCut j).isClosed).isOpen_compl.mem_nhds fun h => ?_
  obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 h
  exact hj (F.eq_of_mem hpj hp)

/-- The combination with one coefficient. -/
theorem CutFamily.combo_single [DecidableEq ι] (F : CutFamily X ι) (i : ι) (k : ℤ) (x : X) :
    F.combo (Pi.single i k) x = k * F.cut i x := by
  rw [F.combo_eq_add _ i, Pi.single_eq_same,
    show Function.update (Pi.single i k) i 0 = (0 : ι → ℤ) from
      funext fun j => by rcases eq_or_ne j i with rfl | h <;> simp [*]]
  simp

/-- Near every point an integer function continuous off the cuts plus a combination of the cut
functions is continuous. -/
theorem CutFamily.exists_localLift (F : CutFamily X ι) {U : Set X} (hU : IsOpen U) {f : X → ℤ}
    (hf : ContinuousOn f (U \ F.union)) {p : X} (hp : p ∈ U) :
    ∃ (W : Set X) (n : ι → ℤ) (E : X → ℝ), IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ ContinuousOn E W ∧
      ∀ x ∈ W, x ∉ F.union → (f x : ℝ) + F.combo n x = E x := by
  classical
  by_cases hpF : p ∈ F.union
  · obtain ⟨i, hi⟩ := F.mem_union.1 hpF
    obtain ⟨W, Up, Um, g, hW, hpW, hWN, -, -, hcp, hcm, hd, hun, hclp, hclm, hg, hgp, hgm⟩ :=
      (F.isCut i).sides p hi _ (inter_mem (hU.mem_nhds hp) (F.others_compl_mem_nhds hi))
    have hoff : W \ F.curve i ⊆ U \ F.union := by
      rintro x ⟨hxW, hxi⟩
      refine ⟨(hWN hxW).1, fun hx => ?_⟩
      obtain ⟨j, hj⟩ := F.mem_union.1 hx
      rcases eq_or_ne j i with rfl | hne
      · exact hxi hj
      · exact (hWN hxW).2 (mem_iUnion₂.2 ⟨j, hne, hj⟩)
    obtain ⟨x₁, hx₁⟩ := Set.Nonempty.of_closure ⟨p, hclp⟩
    obtain ⟨x₀, hx₀⟩ := Set.Nonempty.of_closure ⟨p, hclm⟩
    refine ⟨W, Pi.single i (f x₁ - f x₀), fun x => f x₀ + (f x₁ - f x₀ : ℤ) * g x, hW, hpW,
      fun x hx => (hWN hx).1, continuousOn_const.add (continuousOn_const.mul hg),
      fun x hxW hxF => ?_⟩
    show (f x : ℝ) + _ = f x₀ + _ * g x
    rw [F.combo_single]
    rcases hun.symm.subset (show x ∈ W \ F.curve i from
      ⟨hxW, fun h => hxF (F.mem_union.2 ⟨i, h⟩)⟩) with h | h
    · rw [hcp.constant (hf.mono ((subset_union_left.trans hun.subset).trans hoff)) h hx₁,
        hgp x h]
      push_cast
      ring
    · rw [hcm.constant (hf.mono ((subset_union_right.trans hun.subset).trans hoff)) h hx₀,
        hgm x ⟨hxW, fun h' => disjoint_left.1 hd h' h⟩]
  · refine ⟨(U \ F.union) ∩ f ⁻¹' {f p}, 0, fun _ => f p,
      hf.isOpen_inter_preimage (hU.sdiff F.isClosed_union) (isOpen_discrete _), ⟨⟨hp, hpF⟩, rfl⟩,
      fun x hx => hx.1.1, continuousOn_const, fun x hx _ => ?_⟩
    simp [show f x = f p from hx.2]

/-- Near every point a combination of the cut functions is a continuous function less an integer
function continuous off the cuts. -/
theorem CutFamily.exists_combo_eq_sub (F : CutFamily X ι) (n : ι → ℤ) (p : X) :
    ∃ (W : Set X) (R : X → ℝ) (f : X → ℤ), IsOpen W ∧ p ∈ W ∧ ContinuousOn R W ∧
      ContinuousOn f (W \ F.union) ∧ ∀ x ∈ W, F.combo n x = R x - f x := by
  classical
  by_cases hpF : p ∈ F.union
  · obtain ⟨i, hi⟩ := F.mem_union.1 hpF
    obtain ⟨W, Up, Um, g, hW, hpW, hWN, hUp, hUm, -, -, hd, hun, -, -, hg, hgp, hgm⟩ :=
      (F.isCut i).sides p hi _ (F.others_compl_mem_nhds hi)
    refine ⟨W, fun x => n i * g x + F.combo (Function.update n i 0) x,
      fun x => if x ∈ Up then n i else 0, hW, hpW,
      (continuousOn_const.mul hg).add fun x hx =>
        (F.continuousAt_combo _ fun j hj => ?_).continuousWithinAt, ?_, fun x hx => ?_⟩
    · rcases eq_or_ne j i with rfl | hne
      · simp
      · exact absurd (mem_iUnion₂.2 ⟨j, hne, hj⟩) (hWN hx)
    · rintro x ⟨hxW, hxF⟩
      refine ContinuousAt.continuousWithinAt ?_
      rcases hun.symm.subset (show x ∈ W \ F.curve i from
        ⟨hxW, fun h => hxF (F.mem_union.2 ⟨i, h⟩)⟩) with h | h
      · exact (continuousAt_const (y := n i)).congr
          (eventually_of_mem (hUp.mem_nhds h) fun y hy => (if_pos hy).symm)
      · exact (continuousAt_const (y := (0 : ℤ))).congr
          (eventually_of_mem (hUm.mem_nhds h) fun y hy =>
            (if_neg fun h' => disjoint_left.1 hd h' hy).symm)
    · simp only [F.combo_eq_add n i x]
      split_ifs with h
      · rw [hgp x h]
        ring
      · rw [hgm x ⟨hx, h⟩]
        simp
  · exact ⟨F.unionᶜ, F.combo n, 0, F.isClosed_union.isOpen_compl, hpF,
      fun x hx => (F.continuousAt_combo_of_notMem n hx).continuousWithinAt,
      continuousOn_const, fun x _ => by simp⟩

variable {F : CutFamily X ι} {G : CutFamily X κ}

/-- The complement of two families is dense. -/
theorem dense_compl_unions : Dense (F.union ∪ G.union)ᶜ := by
  rw [compl_union]
  exact F.dense_compl_union.inter_of_isOpen_left G.dense_compl_union F.isClosed_union.isOpen_compl

/-- **Local lifts.**  Near every point a split function plus a combination of the cut functions is
continuous. -/
theorem exists_localLift {φ : X → ℤ} (hφ : IsSplit F.union G.union φ) (p : X) :
    ∃ (W : Set X) (n : ι → ℤ) (m : κ → ℤ) (E : X → ℝ), IsOpen W ∧ p ∈ W ∧ ContinuousOn E W ∧
      ∀ x ∈ W, x ∉ F.union ∪ G.union → (φ x : ℝ) + (F.combo n x + G.combo m x) = E x := by
  obtain ⟨U, hU, hpU, f, g, hf, hg, hfg⟩ := hφ p
  obtain ⟨W, n, E, hW, hpW, hWU, hE, h⟩ := F.exists_localLift hU hf hpU
  obtain ⟨W', m, E', hW', hpW', -, hE', h'⟩ := G.exists_localLift hU hg hpU
  refine ⟨W ∩ W', n, m, fun x => E x + E' x, hW.inter hW', ⟨hpW, hpW'⟩,
    (hE.mono inter_subset_left).add (hE'.mono inter_subset_right), fun x hx hxu => ?_⟩
  show _ = E x + E' x
  rw [hfg x ⟨hWU hx.1, hxu⟩, ← h x hx.1 fun h'' => hxu (Or.inl h''),
    ← h' x hx.2 fun h'' => hxu (Or.inr h'')]
  push_cast
  ring

/-- **The values of a periodic lift split** along the two families. -/
theorem IsPeriodicLift.exists_isSplit {b : Set X} {n : ι → ℤ} {m : κ → ℤ} {L : C(X, ℝ)}
    (hL : IsPeriodicLift F G b n m L) :
    ∃ φ : X → ℤ, IsSplit F.union G.union φ ∧ ∀ x, liftValue F G n m L x = φ x := by
  choose φ hφ using hL.exists_int
  refine ⟨φ, fun p => ?_, hφ⟩
  obtain ⟨W, R, f, hW, hpW, hR, hf, h⟩ := F.exists_combo_eq_sub n p
  obtain ⟨W', R', g, hW', hpW', hR', hg, h'⟩ := G.exists_combo_eq_sub m p
  set E : X → ℝ := fun x => L x - (R x + R' x) with hE
  have hEc : ContinuousOn E (W ∩ W') :=
    L.continuous.continuousOn.sub ((hR.mono inter_subset_left).add (hR'.mono inter_subset_right))
  have hEk : ∀ x ∈ W ∩ W', ((φ x - f x - g x : ℤ) : ℝ) = E x := fun x hx => by
    have := hφ x
    rw [liftValue, h x hx.1, h' x hx.2] at this
    push_cast
    linarith [show E x = L x - (R x + R' x) from rfl]
  refine ⟨W ∩ W', hW.inter hW', ⟨hpW, hpW'⟩, fun x => (φ x - f x - g x) + f x, g,
    ContinuousOn.add ?_ (hf.mono fun x hx => ⟨hx.1.1, hx.2⟩),
    hg.mono fun x hx => ⟨hx.1.2, hx.2⟩, fun x _ => by ring⟩
  exact (Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff.2 (hEc.congr hEk)).mono
    sdiff_subset

end FloerAnalysis.Isotopy
