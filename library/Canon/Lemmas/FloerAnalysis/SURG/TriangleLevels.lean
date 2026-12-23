/-
Levels go down strictly along maps between generators in different windows.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.HAT.DiagramLevels
import Canon.Lemmas.FloerAnalysis.HS.SmallTranslateIso

/-!
# Strict levels in a multi-diagram with far data

Let the first family of a multi-diagram have far data with an auxiliary picture `c`, let the other
families miss its compact set, and let the points `z` be far ones, one at least in every far
region.  A non-negative domain of a disc or of a triangle with an edge on the first family that
has total zero on `z` vanishes at all far points, so its ends along the first family lie in the
same windows.  Hence an entry of a differential or of a triangle map lowers levels compatible with
`z` strictly unless its two ends lie in the same windows.

## Main results

* `FloerAnalysis.Surgery.windowCount_eq_of_eq_zero`: a domain that vanishes at the far points.
* `FloerAnalysis.Surgery.level_lt_or_windows_of_triangle`: entries of a triangle map.
* `FloerAnalysis.Surgery.level_lt_or_windows_of_disc`: entries of a differential.
-/

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold TensorProduct

noncomputable section

namespace FloerAnalysis.Surgery

/-- The angles `s` and `s'` on the circles lie in the same windows of the crossings `P`. -/
def SameWindows {S : Type*} {d : ℕ} (P : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
    (s s' : Fin d → ℝ) : Prop :=
  ∀ p ∈ P, HS.windowCount (lo p) (hi p) (s (circ p)) =
    HS.windowCount (lo p) (hi p) (s' (circ p))

/-- Angles of one tuple lie in the same windows. -/
theorem sameWindows_of_exp_eq {S : Type*} {d : ℕ} {P : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
    {s s' : Fin d → ℝ} (h : ∀ k, Circle.exp (s k) = Circle.exp (s' k)) :
    SameWindows P circ lo hi s s' := fun _ _ => HS.windowCount_eq_of_exp_eq (h _)

section Far

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d e : ℕ} {a : Fin d → Circle → S}
  {c : Fin e → Circle → S} {Q K : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}

/-- A function on the regions that is non-negative with total zero at far points, one at least in
every far region, vanishes at all far points. -/
theorem eq_zero_on_far (hfar : HS.IsFarData a c Q K circ lo hi ch q) {z : Finset S}
    (hzQ : ↑z ⊆ Q)
    (hzmeet : ∀ x ∈ univ \ (circleSet a ∪ circleSet c), ∃ p ∈ z,
      p ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet c)) x)
    {D : Set S} (hD : Disjoint D K) {f : S → ℤ}
    (hconst : ∀ u ∈ (univ \ (circleSet a ∪ circleSet c)) \ D,
      ∀ v ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet c)) \ D) u, f v = f u)
    (hnn : ∀ p ∈ z, 0 ≤ f p) (hsum : ∑ p ∈ z, f p = 0) {x : S} (hx : x ∈ Q) : f x = 0 := by
  obtain ⟨g, hg, hgc, -⟩ := HS.exists_extension f hfar.meets hfar.off (hfar.join D hD) hconst
  obtain ⟨p, hp, hpx⟩ := hzmeet x (hfar.off hx)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum p hp
  rw [← hg hx, ← hgc x (hfar.off hx) p hpx, hg (hzQ hp), h0]

/-- **The same windows.**  A function that jumps along the circles by the passages from `s` to
`s'` and vanishes at the far points has them in the same windows. -/
theorem windowCount_eq_of_eq_zero (hfar : HS.IsFarData a c Q K circ lo hi ch q) {D : Set S}
    (hDc : IsClosed D) (hD : Disjoint D K) {f : S → ℤ}
    (hconst : ∀ u ∈ (univ \ (circleSet a ∪ circleSet c)) \ D,
      ∀ v ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet c)) \ D) u, f v = f u)
    {s s' : Fin d → ℝ}
    (hjump : ∀ k θ, a k (Circle.exp θ) ∉ D →
      a k (Circle.exp θ) ∉ circleSet c → HasJump f (a k) θ (crossCount θ (s k) (s' k)))
    (hzero : ∀ x ∈ Q, f x = 0) :
    SameWindows (circleSet a ∩ circleSet c) circ lo hi s s' := by
  intro p hp
  obtain ⟨hlo, hhi⟩ := hfar.ends p hp
  obtain ⟨h1, h2⟩ := hfar.passage D hDc hD f hconst p hp _ _
    (hjump _ _ (fun h => disjoint_left.1 hD h hhi) (disjoint_left.1 hfar.disjoint hhi))
    (hjump _ _ (fun h => disjoint_left.1 hD h hlo) (disjoint_left.1 hfar.disjoint hlo))
  have hq : ∀ j, f (q p j) = 0 := fun j => hzero _ (hfar.quarter p hp j).2
  have h := HS.crossCount_sub_crossCount (lo p) (hi p) (s (circ p)) (s' (circ p))
  rw [hq, hq, sub_zero] at h1 h2
  omega

end Far

variable {n : ℕ} [NeZero n] {M : MultiDiagram n} {e : ℕ} {c : Fin e → Circle → M.Surface}
  {Q K : Set M.Surface} {circ : M.Surface → Fin M.d} {lo hi : M.Surface → ℝ}
  {ch : M.Surface → OpenPartialHomeomorph (univ : Set M.Surface) ℂ}
  {q : M.Surface → ZMod 4 → M.Surface} {z : Finset M.Surface}
  {A : ∀ i j, M.Generator i j → ℚ}

omit [NeZero n] in
/-- The circles of a family form a closed set. -/
theorem isClosed_circleSet_curve (i : Fin n) : IsClosed (circleSet (M.curve i)) :=
  isClosed_iUnion_of_finite fun k =>
    (isCompact_range ((M.isCurveFamily_curve i).continuous k)).isClosed

/-- **Entries of a triangle map.**  An entry from `x` and `y` to `v` for the families `0, j, l`
lowers compatible levels strictly unless `x` and `v` lie in the same windows. -/
theorem level_lt_or_windows_of_triangle (Δ : MultiAnalyticData M)
    (hfar : HS.IsFarData (M.curve 0) c Q K circ lo hi ch q) (hzQ : ↑z ⊆ Q)
    (hzmeet : ∀ x ∈ univ \ (circleSet (M.curve 0) ∪ circleSet c), ∃ p ∈ z,
      p ∈ connectedComponentIn (univ \ (circleSet (M.curve 0) ∪ circleSet c)) x)
    (hz : ∀ p ∈ z, ∀ i, p ∉ circleSet (M.curve i)) {j l : Fin n} (hj : 0 < j) (hjl : j < l)
    (hKj : Disjoint (circleSet (M.curve j)) K) (hKl : Disjoint (circleSet (M.curve l)) K)
    (hA : M.IsLevelSystem z A)
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x}
    {T : ℝ} {L : ℂ → ∀ x : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x}
    (hfam : IsTriangleFamily (range ∘ M.curve 0) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T L)
    {x : M.Generator 0 j} {y : M.Generator j l} {v : M.Generator 0 l}
    (h : triangleMap (range ∘ M.curve 0) (range ∘ M.curve j) (range ∘ M.curve l) M.w L
      (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v ≠ 0) :
    A 0 l v < A 0 j x + A j l y ∨ ∃ s s' : Fin M.d → ℝ,
      SymmetricProductSpace.mk (fun k => M.curve 0 k (Circle.exp (s k))) = x.1 ∧
      SymmetricProductSpace.mk (fun k => M.curve 0 k (Circle.exp (s' k))) = v.1 ∧
      SameWindows (circleSet (M.curve 0) ∩ circleSet c) circ lo hi s s' := by
  have : Finite ↥(torus (range ∘ M.curve 0) ∩ torus (range ∘ M.curve l)) :=
    (M.pair 0 l (hj.trans hjl).ne).finite_generator
  rw [triangleMap_single_tmul_single_apply] at h
  obtain ⟨u, ψ, hψ, -, hu⟩ :=
    Set.nonempty_of_ncard_ne_zero fun h0 => h (by rw [h0, Nat.cast_zero])
  obtain ⟨f, hf, -, hnn, hmult⟩ := HS.exists_nonneg_domain_of_mem_moduli Δ hfam hψ hu
  have hlev := hA.2 0 j l hj hjl x y v ψ hψ f fun p hp =>
    (hmult p (hz p hp 0) (hz p hp j) (hz p hp l) _).2 rfl
  have hnn' : ∀ p ∈ z, 0 ≤ f p := fun p hp =>
    hnn p ⟨⟨trivial, fun h => h.elim (hz p hp 0) (hz p hp j)⟩, hz p hp l⟩
  rcases (Finset.sum_nonneg hnn').lt_or_eq with hpos | hzero
  · left
    have : (0 : ℚ) < ∑ p ∈ z, (f p : ℚ) := by exact_mod_cast hpos
    linarith
  right
  obtain ⟨s, s', hs, hs', hjump⟩ := hf.lower
  set D := circleSet (M.curve j) ∪ circleSet (M.curve l)
  have hDc : IsClosed D := (isClosed_circleSet_curve j).union (isClosed_circleSet_curve l)
  have hDK : Disjoint D K := hKj.union_left hKl
  have hconst : ∀ u ∈ (univ \ (circleSet (M.curve 0) ∪ circleSet c)) \ D,
      ∀ v ∈ connectedComponentIn ((univ \ (circleSet (M.curve 0) ∪ circleSet c)) \ D) u,
        f v = f u := by
    have hsub : (univ \ (circleSet (M.curve 0) ∪ circleSet c)) \ D ⊆
        (univ \ (circleSet (M.curve 0) ∪ circleSet (M.curve j))) \ circleSet (M.curve l) :=
      fun w hw => ⟨⟨trivial, fun h => h.elim (fun h => hw.1.2 (Or.inl h))
        fun h => hw.2 (Or.inl h)⟩, fun h => hw.2 (Or.inr h)⟩
    exact fun u hu v hv => hf.const u (hsub hu) v (connectedComponentIn_mono u hsub hv)
  exact ⟨s, s', hs, hs', windowCount_eq_of_eq_zero hfar hDc hDK hconst
    (fun k θ hD _ => hjump k θ hD)
    fun w hw => eq_zero_on_far hfar hzQ hzmeet hDK hconst hnn' hzero.symm hw⟩

/-- **Entries of a differential.**  An entry from `x` to `y` for the families `0, j` lowers
compatible levels strictly unless they lie in the same windows. -/
theorem level_lt_or_windows_of_disc (Δ : MultiAnalyticData M)
    (hfar : HS.IsFarData (M.curve 0) c Q K circ lo hi ch q) (hzQ : ↑z ⊆ Q)
    (hzmeet : ∀ x ∈ univ \ (circleSet (M.curve 0) ∪ circleSet c), ∃ p ∈ z,
      p ∈ connectedComponentIn (univ \ (circleSet (M.curve 0) ∪ circleSet c)) x)
    (hz : ∀ p ∈ z, ∀ i, p ∉ circleSet (M.curve i)) {j : Fin n} (hj : 0 < j)
    (hKj : Disjoint (circleSet (M.curve j)) K) (hA : M.IsLevelSystem z A)
    {J : ℝ → ∀ x : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x}
    (hJ : (Δ.pairData 0 j hj.ne).IsPath J) {x y : M.Generator 0 j}
    (h : (M.pair 0 j hj.ne).hatDifferential J (Finsupp.single x 1) y ≠ 0) :
    A 0 j y < A 0 j x ∨ ∃ s s' : Fin M.d → ℝ,
      SymmetricProductSpace.mk (fun k => M.curve 0 k (Circle.exp (s k))) = x.1 ∧
      SymmetricProductSpace.mk (fun k => M.curve 0 k (Circle.exp (s' k))) = y.1 ∧
      SameWindows (circleSet (M.curve 0) ∩ circleSet c) circ lo hi s s' := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ M.curve 0) ∩
      torus.model SymmetricProductSpace.mk (range ∘ M.curve j)) :=
    (M.pair 0 j hj.ne).finite_generator
  obtain ⟨φ, -, ⟨-, hw⟩, hne⟩ := HatDifferential.exists_class_of_diskCount_ne_zero
    ((HatDifferential.single_apply x y).symm.trans_ne h)
  obtain ⟨-, u, hu, -⟩ := hne
  have hfamily := M.isCurveFamily_curve
  have hac : ∀ (i : Fin n) k, IsClosed (range (M.curve i k)) := fun i k =>
    (isCompact_range ((hfamily i).continuous k)).isClosed
  set P := (Δ.pairData 0 j hj.ne).toNearlySymmetricData
  obtain ⟨J₀, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := P.exists_isNearlySymmetric
  obtain ⟨f, hf, hpos⟩ := exists_nonneg_isDomain (hac 0) (hac j) P.meetsEveryRegion hV hBV
    hJ.2.1 hu
  have hoff : ∀ p ∈ z, p ∈ offCurves (range ∘ M.curve 0) (range ∘ M.curve j) := fun p hp => by
    simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists,
      Function.comp_apply]
    exact ⟨fun k hk => hz p hp 0 (mem_iUnion.2 ⟨k, hk⟩),
      fun k hk => hz p hp j (mem_iUnion.2 ⟨k, hk⟩)⟩
  have hlev := hA.1 0 j hj x y φ hw f fun p hp => (hf p (hoff p hp) _).2 rfl
  have hnn' : ∀ p ∈ z, 0 ≤ f p := fun p hp => hpos p (hoff p hp)
  rcases (Finset.sum_nonneg hnn').lt_or_eq with hlt | hzero
  · left
    have : (0 : ℚ) < ∑ p ∈ z, (f p : ℚ) := by exact_mod_cast hlt
    linarith
  right
  obtain ⟨s, s', -, -, hs, hs', -, -, hjump, -⟩ :=
    exists_boundary_jumps (hfamily 0) (hfamily j) hf
  have hconst : ∀ u ∈ (univ \ (circleSet (M.curve 0) ∪ circleSet c)) \ circleSet (M.curve j),
      ∀ v ∈ connectedComponentIn ((univ \ (circleSet (M.curve 0) ∪ circleSet c)) \
        circleSet (M.curve j)) u, f v = f u := by
    intro u hu v hv
    refine hf.eq_of_mem_connectedComponentIn (hac 0) (hac j) (fun h => h.elim
      (fun h => hu.1.2 (Or.inl h)) hu.2) ?_
    refine connectedComponentIn_mono u (fun w hw => ?_) hv
    exact fun h => h.elim (fun h => hw.1.2 (Or.inl h)) hw.2
  exact ⟨s, s', hs, hs', windowCount_eq_of_eq_zero hfar (isClosed_circleSet_curve j) hKj hconst
    (fun k θ hD _ => hjump k θ fun i hi => hD (mem_iUnion.2 ⟨i, hi⟩))
    fun w hw => eq_zero_on_far hfar hzQ hzmeet hKj hconst hnn' hzero.symm hw⟩

end FloerAnalysis.Surgery
