/-
The axes of a placed diagram are moved off two systems of circles null on the two sides.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.GenericAxes
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.OffBend.InsertStep
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.OffBend.RerouteAxis
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.OffBend.RerouteStep
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.OffBend.Split

/-!
# Moving axes off a bend

Let `a` and `b` be crossing systems of circles of a placed diagram, null on the low and on the
high side.  A placed diagram that is reached has lower axes off the circles `a` and one circle
`b j₀`, and upper axes off the circles `b` and one circle `a j₀`, provided that the complements of
these circles are connected.

The marks are pushed off all the circles and the axes put in general position.  At the crossings
short pairs are inserted, so that each axis which meets the forbidden circles of its side does so
in the middle of a window of a single circle, off the system of its side.  Such an axis is
rerouted inside the connected complement.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_offBend`: the axes are moved off a bend.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open Canon MOV

section surface

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {k : ℕ} {x y : Fin k → S} {ξ η : Fin k → ℂ → S} {A : Set S}

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- Axes whose germs at the ends miss the other side are separated from it at the marks. -/
private theorem isSeparated_of_germs {π : Equiv.Perm (Fin k)} (hη : IsAxes y (x ∘ π) A η)
    (hger : ∀ i, (∀ᶠ t : ℝ in 𝓝[>] (-1), η i t ∉ axisSet ξ) ∧
      ∀ᶠ t : ℝ in 𝓝[<] 1, η i t ∉ axisSet ξ) : IsSeparated x y ξ η := by
  choose a ha hla using fun i => mem_nhdsGT_iff_exists_Ioo_subset.1 (hger i).1
  choose b hb hrb using fun i => mem_nhdsLT_iff_exists_Ioo_subset.1 (hger i).2
  replace ha : ∀ i, -1 < a i := ha
  replace hb : ∀ i, b i < 1 := hb
  set K : Set S := ⋃ i, (fun u : ℝ => η i u) '' Icc (a i) (b i) with hK
  have hKc : IsClosed K := isClosed_iUnion_of_finite fun i =>
    (isCompact_Icc.image_of_continuousOn
      ((hη.arc i).1.mono (Icc_subset_Icc (ha i).le (hb i).le))).isClosed
  intro p hp
  obtain ⟨i, s, hs, rfl⟩ : ∃ i, ∃ s : ℝ, (s = -1 ∨ s = 1) ∧ p = η i s := by
    rcases hp with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨π.symm i, 1, .inr rfl, by simpa using (hη.right (π.symm i)).symm⟩
    · exact ⟨i, -1, .inl rfl, by simpa using (hη.left i).symm⟩
  have hsI : s ∈ Icc (-1 : ℝ) 1 := by rcases hs with rfl | rfl <;> norm_num
  have hpK : η i s ∉ K := by
    intro hm
    obtain ⟨l, u, hu, hul⟩ := mem_iUnion.1 hm
    have huI : u ∈ Icc (-1 : ℝ) 1 := Icc_subset_Icc (ha l).le (hb l).le hu
    obtain rfl : l = i := by
      by_contra hne
      exact disjoint_left.1 (hη.disjoint hne) ⟨u, ⟨u, huI, rfl⟩, hul⟩ ⟨s, ⟨s, hsI, rfl⟩, rfl⟩
    obtain rfl := (hη.arc l).2 huI hsI hul
    rcases hs with rfl | rfl
    exacts [absurd (ha l) hu.1.not_gt, absurd (hb l) hu.2.not_gt]
  filter_upwards [nhdsWithin_le_nhds (hKc.isOpen_compl.mem_nhds hpK),
    nhdsWithin_le_nhds ((((finite_range x).union (finite_range y)).sdiff
      (t := {η i s})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl),
    self_mem_nhdsWithin] with q hqK hqM hqp
  rintro ⟨hqξ, hqη⟩
  obtain ⟨l, _, ⟨u, hu, rfl⟩, rfl⟩ := mem_iUnion.1 hqη
  rcases hu.1.eq_or_lt with rfl | h1
  · exact hqM ⟨.inr ⟨l, by simpa using (hη.left l).symm⟩, hqp⟩
  rcases hu.2.eq_or_lt with rfl | h2
  · exact hqM ⟨.inl ⟨π l, by simpa using (hη.right l).symm⟩, hqp⟩
  rcases lt_or_ge u (a l) with h | h
  · exact hla l ⟨h1, h⟩ hqξ
  rcases lt_or_ge (b l) u with h' | h'
  · exact hrb l ⟨h', h2⟩ hqξ
  exact hqK (mem_iUnion.2 ⟨l, u, ⟨h, h'⟩, rfl⟩)

variable {ι : Type*}

/-- The axes cross the circles in finitely many parameters, each of which has small windows. -/
private def HasWindows (ξ : Fin k → ℂ → S) (c : ι → Circle → S) : Prop :=
  ∀ i l, {s : ℝ | s ∈ Icc (-1) 1 ∧ ξ i s ∈ range (c l)}.Finite ∧
    ∀ s ∈ Icc (-1 : ℝ) 1, ξ i s ∈ range (c l) → ∀ W ∈ 𝓝 (ξ i s),
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ ψ, IsWindow ψ (range (c l)) ∧ ψ '' windowBox ⊆ W ∧
        ∀ u : ℝ, ψ u = ξ i ((s + δ * u : ℝ) : ℂ)

omit [T2Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- Axes in general position meet the circles in finitely many points. -/
private theorem finite_crossings_axes [Finite ι] {c : ι → Circle → S} (h : HasWindows ξ c) :
    (axisSet ξ ∩ ⋃ l, range (c l)).Finite := by
  refine (finite_iUnion fun il : Fin k × ι => (h il.1 il.2).1.image fun s : ℝ => ξ il.1 s).subset ?_
  rintro _ ⟨hq, hqc⟩
  obtain ⟨i, _, ⟨s, hs, rfl⟩, rfl⟩ := mem_iUnion.1 hq
  obtain ⟨l, hl⟩ := mem_iUnion.1 hqc
  exact mem_iUnion.2 ⟨(i, l), s, ⟨hs, hl⟩, rfl⟩

omit [T2Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- A crossing of an axis is the middle of a window inside the axes. -/
private theorem exists_window {c : ι → Circle → S} (h : HasWindows ξ c) (hξ : IsAxes x y A ξ)
    (hoff : Disjoint (range x ∪ range y) (⋃ l, range (c l))) {q : S} {l : ι}
    (hq : q ∈ axisSet ξ) (hl : q ∈ range (c l)) {W : Set S} (hW : W ∈ 𝓝 q) :
    ∃ ψ, IsWindow ψ (range (c l)) ∧ ψ '' windowBox ⊆ W ∧ ψ 0 = q ∧
      ψ '' axisSeg ⊆ axisSet ξ := by
  obtain ⟨i, _, ⟨s, hs, rfl⟩, rfl⟩ := mem_iUnion.1 hq
  have hs1 : -1 < s := hs.1.lt_of_ne fun e => disjoint_left.1 hoff (.inl ⟨i, rfl⟩)
    (mem_iUnion.2 ⟨l, by rw [← hξ.left i]; simpa [← e] using hl⟩)
  have hs2 : s < 1 := hs.2.lt_of_ne fun e => disjoint_left.1 hoff (.inr ⟨i, rfl⟩)
    (mem_iUnion.2 ⟨l, by rw [← hξ.right i]; simpa [e] using hl⟩)
  obtain ⟨δ, ⟨hδ0, hδ⟩, ψ, hψ, hbox, hψu⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT
    (lt_min (by linarith : 0 < 1 + s) (by linarith : 0 < 1 - s))) ((h i l).2 s hs hl W hW)).exists
  obtain ⟨hδ1, hδ2⟩ := lt_min_iff.1 hδ
  refine ⟨ψ, hψ, hbox, by simpa using hψu 0, ?_⟩
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  rw [hψu]
  exact mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨_, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, rfl⟩⟩

end surface

/-- Axes each of which meets a closed set in the middle of a window at most are rerouted one
after the other until all miss it, keeping what survives a single reroute. -/
private theorem exists_cleared {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {k : ℕ} {x y : Fin k → S} {ξ : Fin k → ℂ → S} {A G Z : Set S} (hGZ : G ⊆ Z)
    (hZ : IsClosed Z)
    (hY : IsPreconnected Zᶜ) (hxy : ∀ i, x i ∉ Z ∧ y i ∉ Z) {Q : (Fin k → ℂ → S) → Prop}
    (hstep : ∀ ξ i ζ, Q ξ → Disjoint (axisSet ξ) G → IsAxes x y G (update ξ i ζ) →
      Q (update ξ i ζ))
    (hQ : Q ξ) (hξ : IsAxes x y A ξ) {T : Finset S} {W : S → Set S}
    (hW : (T : Set S).Pairwise fun p q => Disjoint (W p) (W q))
    (hdone : ∀ q ∈ axisSet ξ, q ∈ Z → IsDone T W ξ Z G q) :
    ∃ ξ', Q ξ' ∧ Disjoint (axisSet ξ') Z := by
  classical
  have hG : IsAxes x y G ξ := ⟨hξ.isDisc, hξ.left, hξ.right, hξ.disjoint, fun i =>
    disjoint_left.2 fun q hq hqG => (hdone q (mem_iUnion.2 ⟨i, hq⟩) (hGZ hqG)).2.1 hqG⟩
  have hsel : ∀ i, ∃ ψ : ℂ → S, ¬ Disjoint (ξ i '' axisSeg) Z →
      ∃ q ∈ ξ i '' axisSeg, q ∈ T ∧ ψ '' windowBox ⊆ W q ∧ ∃ O, BP.IsDisc ψ O ∧ windowBox ⊆ O ∧
        (∀ z ∈ windowBox, ψ z ∈ Z ↔ z.re = 0) ∧ ψ '' axisSeg = ξ i '' axisSeg := fun i => by
    rcases em (Disjoint (ξ i '' axisSeg) Z) with hi | hi
    · exact ⟨ξ i, fun h => absurd hi h⟩
    obtain ⟨q, hq, hqZ⟩ := not_disjoint_iff.1 hi
    obtain ⟨hqT, -, j, ψ, O, h1, h2, h3, h4, h5, h6⟩ := hdone q (mem_iUnion.2 ⟨i, hq⟩) hqZ
    obtain rfl : j = i := by
      by_contra hne
      exact disjoint_left.1 (hξ.disjoint hne) (h6.le ⟨0, ⟨0, by norm_num, by simp⟩, h5⟩) hq
    exact ⟨ψ, fun _ => ⟨q, hq, hqT, h4, O, h1, h2, h3, h6⟩⟩
  choose ψ hψ using hsel
  suffices h : ∀ (I : Finset (Fin k)) (ξ' : Fin k → ℂ → S), Q ξ' → IsAxes x y G ξ' →
      (∀ i ∈ I, ξ' i = ξ i ∧ ¬ Disjoint (ξ i '' axisSeg) Z) →
      (∀ i ∉ I, Disjoint (ξ' i '' axisSeg) Z) → ∃ ξ', Q ξ' ∧ Disjoint (axisSet ξ') Z from
    h (Finset.univ.filter fun i => ¬ Disjoint (ξ i '' axisSeg) Z) ξ hQ hG
      (fun i hi => ⟨rfl, (Finset.mem_filter.1 hi).2⟩) (fun i hi => by simpa using hi)
  intro I
  induction I using Finset.strongInduction with
  | H I ih =>
    intro ξ' hQ' hξ' hI hoff
    rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨ξ', hQ', disjoint_iUnion_left.2 fun i => hoff i (Finset.notMem_empty i)⟩
    have hbox : (I : Set (Fin k)).Pairwise fun i j =>
        Disjoint (ψ i '' windowBox) (ψ j '' windowBox) := fun i hi j hj hij => by
      obtain ⟨p, hp, hpT, hpW, -⟩ := hψ i (hI i hi).2
      obtain ⟨q, hq, hqT, hqW, -⟩ := hψ j (hI j hj).2
      exact (hW hpT hqT fun e => disjoint_left.1 (hξ.disjoint hij) hp (e ▸ hq)).mono hpW hqW
    obtain ⟨ζ, hζ, hζZ⟩ := exists_rerouteAxis hGZ hZ hY hξ' hxy (I := (I : Set (Fin k)))
      (fun i hi => hoff i hi) (fun i hi => by
        obtain ⟨-, -, -, -, h⟩ := hψ i (hI i hi).2
        rwa [(hI i hi).1]) hbox hi
    refine ih _ (Finset.erase_ssubset hi) (update ξ' i ζ)
      (hstep ξ' i ζ hQ' (disjoint_iUnion_left.2 hξ'.avoids) hζ) hζ (fun j hj => ?_) fun j hj => ?_
    · rw [update_of_ne (Finset.ne_of_mem_erase hj)]
      exact hI j (Finset.mem_of_mem_erase hj)
    · rcases eq_or_ne j i with rfl | hne
      · rwa [update_self]
      · rw [update_of_ne hne]
        exact hoff j fun hm => hj (Finset.mem_erase.2 ⟨hne, hm⟩)

variable {M : Canon.ClosedOrientedManifold 3} {r : ℕ}

/-- Drawn axes are put in general position to circles off the marks. -/
private theorem IsDrawn.exists_generic {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {X : OnComponents r}
    {L₀ : Knot.Link (𝓡 3) M.carrier r} {U : Set M.carrier} {e₀ : S → M.carrier} {k : ℕ}
    {π : Equiv.Perm (Fin k)} {x y : Fin k → S} {ξ η : Fin k → ℂ → S}
    (h : IsDrawn X L₀ U e₀ π x y ξ η) {ι : Type*} [Finite ι] {c : ι → Circle → S}
    (hc : ∀ l, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c l)) (hci : ∀ l, Injective (c l))
    (hoff : Disjoint (range x ∪ range y) (⋃ l, range (c l))) {F : Set S} (hF : F.Finite)
    (hFc : F ⊆ ⋃ l, range (c l)) :
    ∃ ξ' η', IsDrawn X L₀ U e₀ π x y ξ' η' ∧ IsSeparated x y ξ' η' ∧ HasWindows ξ' c ∧
      HasWindows η' c ∧ Disjoint (axisSet ξ') F ∧ Disjoint (axisSet η') F ∧
      Disjoint (axisSet ξ' ∩ axisSet η') (⋃ l, range (c l)) := by
  obtain ⟨Q, comp, L, e, φ, hlead, hiso, hpl, hφ, hφe, hx, hy, hξ, hη⟩ := h
  have hs : IsOrientationPreservingOn φ.symm univ := fun q _ =>
    BP.det_mfderiv_symm_pos φ (fun p => hφ p (mem_univ p)) q
  have hx' : φ.symm ∘ Q.z = x := funext fun i => by
    rw [← hx, comp_apply, comp_apply, φ.symm_apply_apply]
  have hy' : φ.symm ∘ Q.w = y := funext fun i => by
    rw [← hy, comp_apply, comp_apply, φ.symm_apply_apply]
  have hc' : ∀ ζ : Fin k → ℂ → S, (fun i => φ.symm ∘ φ ∘ ζ i) = ζ := fun ζ =>
    funext fun i => funext fun z => φ.symm_apply_apply _
  have hAc : ∀ G : Fin Q.D.d → Circle → Q.D.Surface, (∀ j, Continuous (G j)) →
      IsClosed (φ.symm '' ⋃ j, range (G j)) := fun G hG =>
    ((isCompact_iUnion fun j => isCompact_range (hG j)).image φ.symm.contMDiff.continuous).isClosed
  have hξ₀ := hξ.map φ.symm hs
  have hη₀ := hη.map φ.symm hs
  rw [hx', hy', hc'] at hξ₀
  rw [hy', show φ.symm ∘ (Q.z ∘ π) = x ∘ π from congrArg (· ∘ π) hx', hc'] at hη₀
  have hend : ∀ {p : S}, p ∈ range x ∪ range y → ∀ l, p ∉ range (c l) := fun hp l hm =>
    disjoint_left.1 hoff hp (mem_iUnion.2 ⟨l, hm⟩)
  have hendF : ∀ {p : S}, p ∈ range x ∪ range y → p ∉ F := fun hp hm =>
    disjoint_left.1 hoff hp (hFc hm)
  obtain ⟨ξ', hξ', hξF, -, hwξ⟩ := hξ₀.exists_generic (hAc _ fun j =>
      (Q.D.lower_isSmoothEmbedding j).contMDiff.continuous) hc hci
    (fun i l => ⟨hend (.inl ⟨i, rfl⟩) l, hend (.inr ⟨i, rfl⟩) l⟩) hF
    (fun i => ⟨hendF (.inl ⟨i, rfl⟩), hendF (.inr ⟨i, rfl⟩)⟩) (ζ := ξ) hξ₀.isDisc
  have hfin := hF.union (finite_crossings_axes hwξ)
  have hendF' : ∀ {p : S}, p ∈ range x ∪ range y →
      p ∉ F ∪ axisSet ξ' ∩ ⋃ l, range (c l) := fun hp hm =>
    hm.elim (hendF hp) fun hm => disjoint_left.1 hoff hp hm.2
  obtain ⟨η', hη', hηF, hger, hwη⟩ := hη₀.exists_generic (hAc _ fun j =>
      (Q.D.upper_isSmoothEmbedding j).contMDiff.continuous) hc hci
    (fun i l => ⟨hend (.inr ⟨i, rfl⟩) l, hend (.inl ⟨π i, rfl⟩) l⟩) hfin
    (fun i => ⟨hendF' (.inr ⟨i, rfl⟩), hendF' (.inl ⟨π i, rfl⟩)⟩) (ζ := ξ') hξ'.isDisc
  have hback : ∀ G : Set Q.D.Surface, φ '' (φ.symm '' G) = G := fun G => by
    simp [image_image]
  have hξ₁ := hξ'.map φ hφ
  have hη₁ := hη'.map φ hφ
  rw [hback, hx, hy] at hξ₁
  rw [hback, hy, show φ ∘ (x ∘ π) = Q.z ∘ π from congrArg (· ∘ π) hx] at hη₁
  exact ⟨ξ', η', ⟨Q, comp, L, e, φ, hlead, hiso, hpl, hφ, hφe, hx, hy, hξ₁, hη₁⟩,
    isSeparated_of_germs hη' hger, hwξ, hwη, hξF, hηF.mono_right subset_union_left,
    disjoint_left.2 fun q hq hqc => disjoint_left.1 hηF hq.2 (.inr ⟨hq.1, hqc⟩)⟩

variable {k : ℕ} {P : LinkPointed k} {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r}
  {U : Set M.carrier} {e : P.D.Surface → M.carrier}

/-- The drawings reached from a state which are separated at the marks. -/
private def IsReached (X : OnComponents r) (L₀ : Knot.Link (𝓡 3) M.carrier r) (U : Set M.carrier)
    (e₀ : P.D.Surface → M.carrier) (d : Drawing P.D.Surface) : Prop :=
  ∃ (π : Equiv.Perm (Fin d.k)) (x y : Fin d.k → P.D.Surface),
    IsDrawn X L₀ U e₀ π x y d.lo d.up ∧ IsSeparated x y d.lo d.up ∧
      range x ∪ range y = d.marks

/-- The axes of a reached drawing end exactly at its marks. -/
private theorem IsReached.isAxesWith {X : OnComponents r} {d : Drawing P.D.Surface}
    (h : IsReached X L U e d) : IsAxesWith d.marks d.lo ∧ IsAxesWith d.marks d.up := by
  obtain ⟨π, x, y, hd, -, hm⟩ := h
  obtain ⟨hξ, hη⟩ := hd.isAxes
  exact ⟨⟨x, y, hξ, hm⟩, ⟨y, x ∘ π, hη, by rw [π.surjective.range_comp, union_comm, hm]⟩⟩

/-- **The windows.**  Axes in general position to two systems have a system of windows at their
crossings with the circles, inside the axes of one side. -/
private theorem exists_isWindowSystem {X : OnComponents r} {g : ℕ}
    {a b : Fin g → Circle → P.D.Surface}
    (hsm : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Sum.elim a b l))
    (ha : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hb : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    {π : Equiv.Perm (Fin k)} {x y : Fin k → P.D.Surface} {ξ η : Fin k → ℂ → P.D.Surface}
    (hdr : IsDrawn X L U e π x y ξ η)
    (hoffC : Disjoint (range x ∪ range y) (⋃ l, range (Sum.elim a b l)))
    (hwξ : HasWindows ξ (Sum.elim a b)) (hwη : HasWindows η (Sum.elim a b))
    (hξF : Disjoint (axisSet ξ) ((⋃ i, range (a i)) ∩ ⋃ i, range (b i)))
    (hηF : Disjoint (axisSet η) ((⋃ i, range (a i)) ∩ ⋃ i, range (b i)))
    (hξη : Disjoint (axisSet ξ ∩ axisSet η) (⋃ l, range (Sum.elim a b l))) (j₀ : Fin g) :
    ∃ (T : Finset P.D.Surface) (Ψ : P.D.Surface → ℂ → P.D.Surface)
      (W : P.D.Surface → Set P.D.Surface),
      IsWindowSystem T Ψ W (⋃ l, range (Sum.elim a b l)) (⋃ i, range (a i)) (⋃ i, range (b i))
          ((⋃ i, range (a i)) ∪ range (b j₀)) ((⋃ i, range (b i)) ∪ range (a j₀)) ∧
        (∀ p ∈ T, (Ψ p '' axisSeg ⊆ axisSet ξ ∧ Disjoint (Ψ p '' axisSeg) (axisSet η)) ∨
          (Ψ p '' axisSeg ⊆ axisSet η ∧ Disjoint (Ψ p '' axisSeg) (axisSet ξ))) ∧
        ∀ p, p ∈ axisSet ξ ∪ axisSet η → p ∈ (⋃ l, range (Sum.elim a b l)) → p ∈ T := by
  classical
  obtain ⟨hξa, hηa⟩ := hdr.isAxes
  set GA : Set P.D.Surface := ⋃ i, range (a i) with hGA
  set GB : Set P.D.Surface := ⋃ i, range (b i) with hGB
  set c : Fin g ⊕ Fin g → Circle → P.D.Surface := Sum.elim a b with hc
  set C : Set P.D.Surface := ⋃ l, range (c l) with hC
  have hCeq : C = GA ∪ GB := by ext; simp [hC, hGA, hGB, hc]
  have hcl : ∀ l, IsClosed (range (c l)) := fun l =>
    (isCompact_range (hsm l).contMDiff.continuous).isClosed
  have hTfin : ((axisSet ξ ∪ axisSet η) ∩ C).Finite := by
    rw [union_inter_distrib_right]
    exact (finite_crossings_axes hwξ).union (finite_crossings_axes hwη)
  set T := hTfin.toFinset with hT
  have hmemT : ∀ {p}, p ∈ T ↔ (p ∈ axisSet ξ ∪ axisSet η) ∧ p ∈ C := by simp [hT]
  -- a crossing lies on one circle only
  have huniq : ∀ p ∈ T, ∀ l l', p ∈ range (c l) → p ∈ range (c l') → l = l' := by
    intro p hp l l' hl hl'
    have hpF : p ∉ GA ∩ GB := fun hm => (hmemT.1 hp).1.elim
      (fun h' => disjoint_left.1 hξF h' hm) (fun h' => disjoint_left.1 hηF h' hm)
    rcases l with i | i <;> rcases l' with i' | i'
    · exact congrArg _ (by_contra fun hne => disjoint_left.1 (ha hne) hl hl')
    · exact absurd ⟨mem_iUnion.2 ⟨i, hl⟩, mem_iUnion.2 ⟨i', hl'⟩⟩ hpF
    · exact absurd ⟨mem_iUnion.2 ⟨i', hl'⟩, mem_iUnion.2 ⟨i, hl⟩⟩ hpF
    · exact congrArg _ (by_contra fun hne => disjoint_left.1 (hb hne) hl hl')
  -- the neighbourhoods of the crossings
  obtain ⟨N, hN, hNd⟩ := hTfin.t2_separation
  set W : P.D.Surface → Set P.D.Surface := fun p => N p ∩
    ((if p ∈ axisSet ξ then axisSet η else axisSet ξ) ∪
      ⋃ l : {l // p ∉ range (c l)}, range (c l))ᶜ with hW
  have hWn : ∀ p ∈ T, W p ∈ 𝓝 p := fun p hp => by
    refine inter_mem ((hN p).2.mem_nhds (hN p).1) (IsOpen.mem_nhds ?_ ?_)
    · refine (IsClosed.union ?_ (isClosed_iUnion_of_finite fun l => hcl _)).isOpen_compl
      split_ifs
      exacts [hηa.isCompact_axisSet.isClosed, hξa.isCompact_axisSet.isClosed]
    · rintro (hm | hm)
      · split_ifs at hm with hpξ
        · exact disjoint_left.1 hξη ⟨hpξ, hm⟩ (hmemT.1 hp).2
        · exact hpξ hm
      · obtain ⟨⟨l, hl⟩, hm⟩ := mem_iUnion.1 hm
        exact hl hm
  have hWC : ∀ p ∈ T, ∀ l, p ∈ range (c l) → W p ∩ C ⊆ range (c l) := by
    rintro p hp l hl q ⟨hqW, hqC⟩
    obtain ⟨l', hl'⟩ := mem_iUnion.1 hqC
    by_cases hpl' : p ∈ range (c l')
    · rwa [huniq p hp l l' hl hpl']
    · exact absurd (Or.inr (mem_iUnion.2 ⟨⟨l', hpl'⟩, hl'⟩)) hqW.2
  have huni : ∀ (Λ : Set (Fin g ⊕ Fin g)) (Z : Set P.D.Surface),
      Z = ⋃ l ∈ Λ, range (c l) →
        ∀ p ∈ T, (p ∈ Z → W p ∩ C ⊆ Z) ∧ (p ∉ Z → Disjoint (W p) Z) := by
    rintro Λ _ rfl p hp
    refine ⟨fun hm => ?_, fun hm => disjoint_left.2 fun q hqW hq => ?_⟩
    · obtain ⟨l, hlΛ, hl⟩ := mem_iUnion₂.1 hm
      exact (hWC p hp l hl).trans (subset_biUnion_of_mem (u := fun l => range (c l)) hlΛ)
    · obtain ⟨l, hlΛ, hl⟩ := mem_iUnion₂.1 hq
      exact hqW.2 (.inr (mem_iUnion.2 ⟨⟨l, fun h' => hm (mem_iUnion₂.2 ⟨l, hlΛ, h'⟩)⟩, hl⟩))
  -- the windows
  have hwin : ∀ p ∈ T, ∃ ψ, (∃ O, BP.IsDisc ψ O ∧ windowBox ⊆ O ∧
      ∀ z ∈ windowBox, ψ z ∈ C ↔ z.re = 0) ∧ ψ '' windowBox ⊆ W p ∧ ψ 0 = p ∧
        ((ψ '' axisSeg ⊆ axisSet ξ ∧ Disjoint (ψ '' axisSeg) (axisSet η)) ∨
          (ψ '' axisSeg ⊆ axisSet η ∧ Disjoint (ψ '' axisSeg) (axisSet ξ))) := fun p hp => by
    obtain ⟨hpax, hpC⟩ := hmemT.1 hp
    obtain ⟨l, hl⟩ := mem_iUnion.1 hpC
    obtain ⟨ψ, ⟨O, h1, h2, h3⟩, hbox, h0, hside⟩ : ∃ ψ, IsWindow ψ (range (c l)) ∧
        ψ '' windowBox ⊆ W p ∧ ψ 0 = p ∧
          ((p ∈ axisSet ξ ∧ ψ '' axisSeg ⊆ axisSet ξ) ∨
            (p ∉ axisSet ξ ∧ ψ '' axisSeg ⊆ axisSet η)) := by
      by_cases hpξ : p ∈ axisSet ξ
      · obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_window hwξ hξa hoffC hpξ hl (hWn p hp)
        exact ⟨ψ, h1, h2, h3, .inl ⟨hpξ, h4⟩⟩
      · obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_window hwη hηa
          (by rwa [π.surjective.range_comp, union_comm]) (hpax.resolve_left hpξ) hl (hWn p hp)
        exact ⟨ψ, h1, h2, h3, .inr ⟨hpξ, h4⟩⟩
    refine ⟨ψ, ⟨O, h1, h2, fun z hz => ⟨fun hm => (h3 z (h2 hz)).1
        (hWC p hp l hl ⟨hbox (mem_image_of_mem ψ hz), hm⟩),
      fun hm => mem_iUnion.2 ⟨l, (h3 z (h2 hz)).2 hm⟩⟩⟩, hbox, h0, ?_⟩
    have hsegW := (image_mono axisSeg_subset_windowBox).trans hbox
    rcases hside with ⟨hpξ, hs⟩ | ⟨hpξ, hs⟩
    · exact .inl ⟨hs, disjoint_left.2 fun q hq hq' =>
        (hsegW hq).2 (.inl (by rw [if_pos hpξ]; exact hq'))⟩
    · exact .inr ⟨hs, disjoint_left.2 fun q hq hq' =>
        (hsegW hq).2 (.inl (by rw [if_neg hpξ]; exact hq'))⟩
  choose! Ψ hΨ hΨW hΨ0 hΨside using hwin
  set ZA : Set P.D.Surface := GA ∪ range (b j₀) with hZA
  set ZB : Set P.D.Surface := GB ∪ range (a j₀) with hZB
  have hsys : IsWindowSystem T Ψ W C GA GB ZA ZB :=
    { window := hΨ
      centre := hΨ0
      box := hΨW
      disjoint := fun p hp q hq hpq => (hNd (by simpa [hT] using hp) (by simpa [hT] using hq)
        hpq).mono inter_subset_left inter_subset_left
      subsetA := ⟨subset_union_left, hCeq ▸ union_subset subset_union_left
        ((subset_iUnion (fun i => range (b i)) j₀).trans subset_union_right)⟩
      subsetB := ⟨subset_union_left, hCeq ▸ union_subset subset_union_right
        ((subset_iUnion (fun i => range (a i)) j₀).trans subset_union_left)⟩
      notBoth := fun p hp h1 h2 => (hmemT.1 hp).1.elim
        (fun h' => disjoint_left.1 hξF h' ⟨h1, h2⟩) (fun h' => disjoint_left.1 hηF h' ⟨h1, h2⟩)
      uniformA := huni (range Sum.inl ∪ {Sum.inr j₀}) _ (by ext; simp [hZA, hGA, hc, or_comm])
      uniformB := huni (range Sum.inr ∪ {Sum.inl j₀}) _ (by ext; simp [hZB, hGB, hc, or_comm]) }
  exact ⟨T, Ψ, W, hsys, hΨside, fun p h1 h2 => hmemT.2 ⟨h1, h2⟩⟩

/-- **Moving axes off a bend.**  A placed diagram leads to one whose lower axes miss a system null
on the low side and one circle of a system null on the high side, and dually. -/
theorem LinkPointed.IsPlacedFor.exists_offBend (h : P.IsPlacedFor L comp U e)
    {a b : Fin P.D.genus → Circle → P.D.Surface} (ha : IsSystem ∅ a) (hb : IsSystem ∅ b)
    (hanull : ∀ j, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure U ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (a j u))
    (hbnull : ∀ j, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ Uᶜ ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (b j u))
    (hab : HeegaardFloer.CurveFamily.Crosses a b) {j₀ : Fin P.D.genus}
    (hYa : IsPreconnected ((⋃ i, range (a i)) ∪ range (b j₀))ᶜ)
    (hYb : IsPreconnected ((⋃ i, range (b i)) ∪ range (a j₀))ᶜ) :
    ∃ (k' : ℕ) (Q : LinkPointed k') (comp' : Fin k' → Fin r) (L' : Knot.Link (𝓡 3) M.carrier r)
      (e' : Q.D.Surface → M.carrier) (π : Equiv.Perm (Fin k')) (ξ η : Fin k' → ℂ → Q.D.Surface),
      LeadsTo ⟨k, P, comp⟩ ⟨k', Q, comp'⟩ ∧ L.IsotopicB L' ∧ Q.IsPlacedFor L' comp' U e' ∧
      Q.D.genus = P.D.genus ∧
      IsAxes Q.z Q.w (⋃ i, range (Q.D.lower i)) ξ ∧
      IsAxes Q.w (Q.z ∘ π) (⋃ i, range (Q.D.upper i)) η ∧
      Disjoint (e' '' axisSet ξ) (e '' ((⋃ i, range (a i)) ∪ range (b j₀))) ∧
      Disjoint (e' '' axisSet η) (e '' ((⋃ i, range (b i)) ∪ range (a j₀))) := by
  classical
  have haC := Diag.isCurveFamily_of_isSmoothEmbedding ha.isSmoothEmbedding ha.disjoint
  have hbC := Diag.isCurveFamily_of_isSmoothEmbedding hb.isSmoothEmbedding hb.disjoint
  set GA : Set P.D.Surface := ⋃ i, range (a i) with hGA
  set GB : Set P.D.Surface := ⋃ i, range (b i) with hGB
  set c : Fin P.D.genus ⊕ Fin P.D.genus → Circle → P.D.Surface := Sum.elim a b with hc
  set C : Set P.D.Surface := ⋃ l, range (c l) with hC
  have hCeq : C = GA ∪ GB := by ext; simp [hC, hGA, hGB, hc]
  have hsm : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c l) := fun l => by
    rcases l with i | i
    exacts [ha.isSmoothEmbedding i, hb.isSmoothEmbedding i]
  have hcl : ∀ l, IsClosed (range (c l)) := fun l =>
    (isCompact_range (hsm l).contMDiff.continuous).isClosed
  have hd : Dense Cᶜ := by
    rw [hCeq, compl_union]
    exact (dense_compl_iUnion_range haC).inter_of_isOpen_left (dense_compl_iUnion_range hbC)
      (isClosed_iUnion_of_finite fun i => hcl (.inl i)).isOpen_compl
  -- the first drawing in general position
  obtain ⟨π, x, y, ξ₀, η₀, hdr₀, hoffC⟩ := exists_isDrawn h hd
  obtain ⟨ξ, η, hdr, hsep, hwξ, hwη, hξF, hηF, hξη⟩ := hdr₀.exists_generic
    (fun l => (hsm l).contMDiff) (fun l => (hsm l).isEmbedding.injective) hoffC
    (finite_curves_inter haC hbC hab) fun q hq => hCeq.ge (.inl hq.1)
  obtain ⟨hξa, hηa⟩ := hdr.isAxes
  obtain ⟨T, Ψ, W, hsys, hside, hT⟩ := exists_isWindowSystem hsm ha.disjoint hb.disjoint hdr
    hoffC hwξ hwη hξF hηF hξη j₀
  -- all crossings are split
  set R : Drawing P.D.Surface → Prop := IsReached ⟨k, P, comp⟩ L U e with hR
  have hins : CanInsert R := by
    rintro d ⟨π, x, y, hd, hs, hm⟩ ψ O hψ hO hsub hoff
    obtain ⟨π', x', y', ξ', η', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      hd.exists_insert_lower hs hψ hO hsub hoff
    exact ⟨⟨_, ξ', η', range x' ∪ range y'⟩, ⟨π', x', y', h1, h2, rfl⟩, hm ▸ h3, h4, h5, h6,
      h7, h8⟩
  have hins' : CanInsert fun d => R d.swap := by
    rintro d ⟨π, x, y, hd, hs, hm⟩ ψ O hψ hO hsub hoff
    obtain ⟨π', x', y', ξ', η', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      hd.exists_insert_upper hs hψ hO hsub hoff
    exact ⟨⟨_, η', ξ', range x' ∪ range y'⟩, ⟨π', x', y', h1, h2, rfl⟩, hm ▸ h3, h5, h4, h6,
      h7, h8⟩
  obtain ⟨d, hd'⟩ := exists_isPartlySplit_empty hins hins'
    (fun _ hd => IsReached.isAxesWith hd) hsys (rem := T) (d := ⟨k, ξ, η, range x ∪ range y⟩)
    ⟨⟨π, x, y, hdr, hsep, rfl⟩, subset_rfl, hoffC, hside,
      fun q hq hqZ => .inl (hT q (.inl hq) (hsys.subsetA.2 hqZ)),
      fun q hq hqZ => .inl (hT q (.inr hq) (hsys.subsetB.2 hqZ))⟩
  obtain ⟨π₁, x₁, y₁, hdr₁, -, hm₁⟩ := hd'.reached
  obtain ⟨hξ₁, hη₁⟩ := hdr₁.isAxes
  have hoff₁ : ∀ p ∈ range x₁ ∪ range y₁, p ∉ C := fun p hp hpC =>
    disjoint_left.1 hd'.marks (hm₁ ▸ hp) hpC
  -- the axes which are left are rerouted
  obtain ⟨ξ₂, hξ₂, hξZ⟩ := exists_cleared (Q := fun ξ => IsDrawn ⟨k, P, comp⟩ L U e π₁ x₁ y₁ ξ d.up)
    hsys.subsetA.1 ((isClosed_iUnion_of_finite fun i => hcl (.inl i)).union (hcl (.inr j₀))) hYa
    (fun i => ⟨fun hm => hoff₁ _ (.inl ⟨i, rfl⟩) (hsys.subsetA.2 hm),
      fun hm => hoff₁ _ (.inr ⟨i, rfl⟩) (hsys.subsetA.2 hm)⟩)
    (fun ξ i ζ hQ hG hζ => hQ.exists_reroute_lower ha hanull hG hζ) hdr₁ hξ₁
    hsys.disjoint (fun q hq hqZ => (hd'.lower q hq hqZ).resolve_left (Finset.notMem_empty q))
  obtain ⟨η₂, hη₂, hηZ⟩ := exists_cleared (Q := fun η => IsDrawn ⟨k, P, comp⟩ L U e π₁ x₁ y₁ ξ₂ η)
    hsys.subsetB.1 ((isClosed_iUnion_of_finite fun i => hcl (.inr i)).union (hcl (.inl j₀))) hYb
    (fun i => ⟨fun hm => hoff₁ _ (.inr ⟨i, rfl⟩) (hsys.subsetB.2 hm),
      fun hm => hoff₁ _ (.inl ⟨π₁ i, rfl⟩) (hsys.subsetB.2 hm)⟩)
    (fun η i ζ hQ hG hζ => hQ.exists_reroute_upper hb hbnull hG hζ) hξ₂ hη₁
    hsys.disjoint (fun q hq hqZ => (hd'.upper q hq hqZ).resolve_left (Finset.notMem_empty q))
  obtain ⟨Q, comp', L', e', φ, hlead, hiso, hpl, -, hφe, -, -, hξQ, hηQ⟩ := hη₂
  have himg : ∀ ζ : Fin d.k → ℂ → P.D.Surface,
      e' '' axisSet (fun i => φ ∘ ζ i) = e '' axisSet ζ := fun ζ => by
    rw [axisSet_comp, image_image]
    exact image_congr fun p _ => hφe p
  exact ⟨d.k, Q, comp', L', e', π₁, _, _, hlead, hiso, hpl,
    (P.D.isOfType.of_homeomorph φ.toHomeomorph).genus_unique Q.D.isOfType |>.symm, hξQ, hηQ,
    himg ξ₂ ▸ disjoint_image_of_injective h.isEmbedding.injective hξZ,
    himg η₂ ▸ disjoint_image_of_injective h.isEmbedding.injective hηZ⟩

end FloerAnalysis.Link

end
