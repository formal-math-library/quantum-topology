/-
Tangle codes over a disc with one or no double point.
-/
import Canon.Bridge.Proofs.BarNatan.CobordismValue

/-!
# Tangle codes over a disc with one or no double point

If no component of a link lies over a disc and at most one double point does, of two different
components, then the code of the tangle over the disc has at most one crossing, and each of its
smoothings consists of arcs alone.

## Main results

* `StatementNotions.exists_single_crossing`;
* `StatementNotions.isEmpty_crossings_of_simple`.
-/

noncomputable section

open Set Function Sum

namespace StatementNotions

open Canon
open UnorientedVirtualTangleDiagram (stateSmoothing)

variable {L : Link} {c : ℝ × ℝ} {r : ℝ} {b : ℕ} {e : Fin b → PictureEnd}
  {T : VirtualTangleDiagram b} {point : Fin T.numCrossings → ℝ × ℝ}
  {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
  {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- If every edge at a crossing leads to the rim, the smoothings of a tangle code without free
circles have no circles. -/
theorem isEmpty_circle_of_edge (hT : T.IsPlanar) [IsEmpty (Fin T.numFreeCircles)]
    (hedge : ∀ y, ∃ o, T.edge (inl y) = inr o) (B : Finset (Fin T.numCrossings)) :
    IsEmpty (stateSmoothing hT B).Circle := by
  refine ⟨?_⟩
  rintro (⟨S, hS⟩ | x)
  · obtain ⟨hS, hrim⟩ := Finset.mem_filter.1 hS
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hS
    rcases z with y | o
    · obtain ⟨o, ho⟩ := hedge y
      exact hrim o ((T.mem_stateClass_iff B).2 (.rel _ _ (.inl ho)))
    · exact hrim o ((T.mem_stateClass_iff B).2 (.refl _))
  · exact isEmptyElim x

/-- With no component over the open disc the code has no free circle. -/
theorem isEmpty_numFreeCircles (h : L.IsFilling (.disc c r) e T point ends circle)
    (hout : ∀ i, ∃ s, L.shadow i s ∉ openRoundDisc c r) : IsEmpty (Fin T.numFreeCircles) := by
  refine ⟨fun a => ?_⟩
  obtain ⟨i, -, hi⟩ := h.isPiece.range_circle.subset (mem_range_self a)
  obtain ⟨s, hs⟩ := hout i
  exact hs (hi s).1

/-- Over a disc without double points the code has no crossing and its smoothings no circle. -/
theorem isEmpty_crossings_of_simple (hT : T.IsPlanar)
    (h : L.IsFilling (.disc c r) e T point ends circle)
    (hsimple : ∀ i j s t, L.shadow i s ∈ openRoundDisc c r → L.shadow i s = L.shadow j t →
      L.curve i s = L.curve j t)
    (hout : ∀ i, ∃ s, L.shadow i s ∉ openRoundDisc c r) :
    IsEmpty (Fin T.numCrossings) ∧ ∀ B, IsEmpty (stateSmoothing hT B).Circle := by
  have hno : IsEmpty (Fin T.numCrossings) := ⟨fun x => by
    obtain ⟨-, u, w, -, hu, hw, hz, -⟩ := h.isPiece.isHoleList x
    refine hz.ne (congrArg (· 2) (hsimple w.1 u.1 w.2 u.2 ?_ (hw.trans hu.symm)))
    exact hw ▸ h.isPiece.proper.subset x (mem_singleton (point x))⟩
  have := isEmpty_numFreeCircles h hout
  exact ⟨hno, isEmpty_circle_of_edge hT fun y => isEmptyElim y.1⟩

/-- Over a disc with one double point, of two components neither of which lies over the disc, the
code has this one crossing, and its smoothings have no circles. -/
theorem exists_single_crossing (hT : T.IsPlanar)
    (h : L.IsFilling (.disc c r) e T point ends circle) {i₀ j₀ : Fin L.numComponents} {s₀ t₀ : ℝ}
    (hne : i₀ ≠ j₀) (hP : L.shadow i₀ s₀ = L.shadow j₀ t₀)
    (hin : L.shadow i₀ s₀ ∈ openRoundDisc c r) (hlow : L.curve j₀ t₀ 2 < L.curve i₀ s₀ 2)
    (honly : ∀ i j s t, L.shadow i s ∈ openRoundDisc c r → L.shadow i s = L.shadow j t →
      L.curve i s = L.curve j t ∨ L.shadow i s = L.shadow i₀ s₀)
    (hout : ∀ i, ∃ s, L.shadow i s ∉ openRoundDisc c r) :
    ∃ x₀ : Fin T.numCrossings, (∀ x, x = x₀) ∧ point x₀ = L.shadow i₀ s₀ ∧
      (T.isPositive x₀ = true ↔
        0 < Link.planeCross (deriv (L.shadow i₀) s₀) (deriv (L.shadow j₀) t₀)) ∧
      ∀ B, IsEmpty (stateSmoothing hT B).Circle := by
  have hPc := h.isPiece
  -- each crossing is the double point
  have hpoint : ∀ x, point x = L.shadow i₀ s₀ := fun x => by
    obtain ⟨-, u, w, -, hu, hw, hz, -⟩ := hPc.isHoleList x
    rw [← hw]
    refine (honly w.1 u.1 w.2 u.2 ?_ (hw.trans hu.symm)).resolve_left fun hcurve =>
      hz.ne (congrArg (· 2) hcurve)
    exact hw ▸ hPc.proper.subset x (mem_singleton (point x))
  obtain ⟨x₀, hx₀⟩ : ∃ x, L.shadow i₀ s₀ = point x := by
    by_contra hno
    refine hlow.ne' (congrArg (· 2) (hPc.simple i₀ j₀ s₀ t₀ ⟨hin, fun hmem => ?_⟩ hP))
    obtain ⟨x, hx⟩ := mem_iUnion.1 hmem
    exact hno ⟨x, hx⟩
  have huniq : ∀ x, x = x₀ := fun x => by
    by_contra hx
    exact Set.disjoint_left.1 (hPc.proper.disjoint hx)
      (show L.shadow i₀ s₀ ∈ ({point x} : Set (ℝ × ℝ)) from (hpoint x).symm) hx₀
  obtain ⟨h4, u, w, positive, hu, hw, hz, -, hpos, hcases, he⟩ := hPc.isHoleList x₀
  -- the two strands
  obtain ⟨hi₀, hj₀⟩ : L.curve i₀ s₀ = L.curve u.1 u.2 ∧ L.curve j₀ t₀ = L.curve w.1 w.2 := by
    rcases hcases i₀ s₀ hx₀ with h₁ | h₁ <;> rcases hcases j₀ t₀ (hP ▸ hx₀) with h₂ | h₂
    · exact absurd (congrArg (· 2) (h₁.trans h₂.symm)) hlow.ne'
    · exact ⟨h₁, h₂⟩
    · rw [h₁, h₂] at hlow
      exact absurd hz hlow.not_gt
    · exact absurd (congrArg (· 2) (h₁.trans h₂.symm)) hlow.ne'
  have hends : ∀ j, (ends x₀ j).1 = L.curve i₀ s₀ ∨ (ends x₀ j).1 = L.curve j₀ t₀ := fun j => by
    rw [he, hi₀, hj₀]
    fin_cases j <;> simp
  -- a component through the double point leaves the disc before it returns
  have hreturn : ∀ (i : Fin L.numComponents) (s δ : ℝ), 0 < δ → L.shadow i s ∈ openRoundDisc c r →
      L.curve i (s + δ) = L.curve i s → ¬ ∀ v ∈ Ioo s (s + δ), L.shadow i v ∈ openRoundDisc c r :=
    fun i s δ hδ hs hback hall => by
    obtain ⟨-, n, hn⟩ := L.eq_imp _ _ _ _ hback.symm
    have hn' : (1 : ℤ) ≤ n := by
      have : (0 : ℝ) < n := by linarith
      exact_mod_cast this
    have hn'' : (1 : ℝ) ≤ n := by exact_mod_cast hn'
    obtain ⟨v, hv⟩ := hout i
    refine hv ?_
    rw [← L.shadow_add_int i v (-⌊v - s⌋)]
    have h1 := Int.floor_le (v - s)
    have h2 := Int.lt_floor_add_one (v - s)
    rcases (show s ≤ v + ((-⌊v - s⌋ : ℤ) : ℝ) by push_cast; linarith).eq_or_lt with heq | hlt
    · rwa [← heq]
    · exact hall _ ⟨hlt, by push_cast; linarith⟩
  have hedge : ∀ y, ∃ o, T.edge (inl y) = inr o := by
    suffices key : ∀ j k, (ends x₀ j).2 = true → T.edge (inl (x₀, j)) ≠ inl (x₀, k) by
      rintro ⟨x, j⟩
      rw [huniq x]
      rcases hy : T.edge (inl (x₀, j)) with ⟨y, k⟩ | o
      · rw [huniq y] at hy
        have harc : tangleArc T (inl ⟨x₀, j⟩) = inl ⟨x₀, k⟩ := by
          simp [tangleArc, ArcCode.crossingPointEquiv, hy]
        have hflag := hPc.arc_flag (inl ⟨x₀, j⟩)
        rw [harc] at hflag
        simp only [setsOff, elim_inl] at hflag
        cases hj : (ends x₀ j).2
        · exact absurd (by rw [← hy, T.edge_edge]) (key k j (by rw [hflag, hj]; rfl))
        · exact absurd hy (key j k hj)
      · exact ⟨o, rfl⟩
    intro j k hj hjk
    have harc : tangleArc T (inl ⟨x₀, j⟩) = inl ⟨x₀, k⟩ := by
      simp [tangleArc, ArcCode.crossingPointEquiv, hjk]
    obtain ⟨i, s, δ, hδ, hs, hs', -, -, hrun⟩ := hPc.runsThrough (inl ⟨x₀, j⟩) hj
    rw [harc] at hs'
    simp only [setsOff, elim_inl] at hs hs'
    have hmem : L.shadow i s ∈ openRoundDisc c r := by
      have : L.shadow i s = L.shadow i₀ s₀ := by
        rcases hends j with h₁ | h₁
        · rw [Link.shadow, hs, h₁]; rfl
        · rw [Link.shadow, hs, h₁, hP]; rfl
      rwa [this]
    refine hreturn i s δ hδ hmem ?_ fun v hv => (hrun v hv).1
    rw [hs, hs']
    rcases hends j with h₁ | h₁ <;> rcases hends k with h₂ | h₂
    · rw [h₁, h₂]
    · exact absurd ((L.eq_imp _ _ _ _ (hs.trans h₁)).1.symm.trans
        (L.eq_imp _ _ _ _ (hs'.trans h₂)).1) hne
    · exact absurd ((L.eq_imp _ _ _ _ (hs'.trans h₂)).1.symm.trans
        (L.eq_imp _ _ _ _ (hs.trans h₁)).1) hne
    · rw [h₁, h₂]
  have := isEmpty_numFreeCircles h hout
  refine ⟨x₀, huniq, hx₀.symm, ?_, isEmpty_circle_of_edge hT hedge⟩
  have hsign : T.isPositive x₀ = positive := by rw [h.isPositive_eq, he]; rfl
  rw [hsign, hpos]
  obtain ⟨u₁, u₂⟩ := u
  obtain ⟨w₁, w₂⟩ := w
  obtain ⟨rfl, m, rfl⟩ := L.eq_imp _ _ _ _ hi₀
  obtain ⟨rfl, n, rfl⟩ := L.eq_imp _ _ _ _ hj₀
  rw [L.deriv_shadow_add_int, L.deriv_shadow_add_int]

end StatementNotions
