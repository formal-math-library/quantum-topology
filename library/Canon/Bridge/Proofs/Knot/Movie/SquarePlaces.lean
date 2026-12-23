import Canon.Bridge.Proofs.Knot.Movie.PlaceSets
import Canon.Bridge.Proofs.Knot.Movie.PlacesOver
import Canon.Bridge.Proofs.Knot.Movie.SaddleShape

/-!
# Two places over the square of a saddle

Away from the time of the change the level over the square consists of two arcs without
crossings, so at most two edges or free circles of a drawing of it have points there.

## Main results

* `Canon.LinkCobordism.IsSaddleShape.exists_two_places`.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.LinkCobordism.IsSaddleShape

variable {L₀ L₁ : Link} {S : LinkCobordism L₀ L₁} {e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ} {h τ σ : ℝ}
  {γ : ℝ → ℝ → ℝ}

/-- The level over an interval of coordinates with points, on one side of `p = 0`. -/
theorem isPreconnected_branch (hS : S.IsSaddleShape e h τ σ γ) {t a b ε : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hsub : Icc a b ⊆ Icc (-1 : ℝ) 1) (hnn : ∀ q ∈ Icc a b, 0 ≤ γ q t) :
    IsPreconnected ((fun q => flatPoint h (e (ε * Real.sqrt (γ q t), q))) '' Icc a b) := by
  refine isPreconnected_Icc.image _ ?_
  have hγ : ContinuousOn (fun q => γ q t) (Icc a b) :=
    hS.continuousOn_profile.2.comp (f := fun q : ℝ => (q, t)) (by fun_prop)
      fun q hq => ⟨hsub hq, ht, hnn q hq⟩
  exact ((contDiff_flatPoint h).continuous.comp e.continuous).comp_continuousOn
    ((continuousOn_const.mul hγ.sqrt).prodMk continuousOn_id)

/-- At most two places of a drawing of a level have points over the square. -/
theorem exists_two_places (hS : S.IsSaddleShape e h τ σ γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hne : t ≠ τ) {L : Link} (hL : ∀ x, x ∈ L.image ↔ (x, t) ∈ S.carrier) {D : LinkDiagram}
    (V : D.Drawing L) : ∃ R : Finset ((Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles),
      R.card ≤ 2 ∧ ∀ p, V.MeetsOver {z | e.symm z ∈ profileSquare} p →
        ∃ r ∈ R, D.SamePlace r p := by
  classical
  set A : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | x ∈ L.image ∧ e.symm (x 0, x 1) ∈ profileSquare}
  have hA : ∀ x ∈ A, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 ≤ γ (e.symm (x 0, x 1)).2 t ∧
      (e.symm (x 0, x 1)).2 ∈ Icc (-1 : ℝ) 1 ∧
      x = flatPoint h (e (ε * Real.sqrt (γ (e.symm (x 0, x 1)).2 t), (e.symm (x 0, x 1)).2)) := by
    rintro x ⟨hx, hsq⟩
    obtain ⟨hh, hq⟩ := (hS.inside t ht x hsq).1 ((hL x).1 hx)
    set z := e.symm (x 0, x 1) with hz
    have hxe : x = flatPoint h (e z) := by
      rw [hz, ContinuousAffineEquiv.apply_symm_apply]
      exact eq_flatPoint hh
    have hroot : Real.sqrt (γ z.2 t) = |z.1| := by rw [← hq, Real.sqrt_sq_eq_abs]
    rcases le_total 0 z.1 with h0 | h0
    · refine ⟨1, .inl rfl, hq ▸ sq_nonneg _, hsq.2, ?_⟩
      rw [hroot, one_mul, abs_of_nonneg h0]
      exact hxe
    · refine ⟨-1, .inr rfl, hq ▸ sq_nonneg _, hsq.2, ?_⟩
      rw [hroot, neg_one_mul, abs_of_nonpos h0, neg_neg]
      exact hxe
  have hin : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∀ q ∈ Icc (-1 : ℝ) 1, 0 ≤ γ q t →
      flatPoint h (e (ε * Real.sqrt (γ q t), q)) ∈ A := by
    intro ε hε q hq hnn
    have hroot : Real.sqrt (γ q t) ≤ 1 := Real.sqrt_le_one.2 (hS.lt_one t ht q hq).le
    have h0 := Real.sqrt_nonneg (γ q t)
    have hz : (ε * Real.sqrt (γ q t), q) ∈ profileSquare :=
      ⟨by rcases hε with rfl | rfl <;> constructor <;> linarith, hq⟩
    have hsym : e.symm (flatPoint h (e (ε * Real.sqrt (γ q t), q)) 0,
        flatPoint h (e (ε * Real.sqrt (γ q t), q)) 1) = (ε * Real.sqrt (γ q t), q) := by simp
    refine ⟨(hL _).2 ((hS.inside t ht _ (by rw [hsym]; exact hz)).2 ⟨by simp, ?_⟩),
      by rw [hsym]; exact hz⟩
    rw [hsym]
    rcases hε with rfl | rfl <;> simp [Real.sq_sqrt hnn]
  have hnd : ∀ i u, L.curve i u ∈ A → ¬ L.IsDoublePoint (i, u) := by
    rintro i u ⟨-, hsq⟩ ⟨⟨j, v⟩, -, hne', hshadow⟩
    have h01 : ((L.curve j v 0, L.curve j v 1) : ℝ × ℝ) = (L.curve i u 0, L.curve i u 1) :=
      hshadow
    have hh := fun (k : Fin L.numComponents) (w : ℝ)
        (hw : e.symm (L.curve k w 0, L.curve k w 1) ∈ profileSquare) =>
      ((hS.inside t ht _ hw).1 ((hL _).1 (mem_iUnion.2 ⟨k, w, rfl⟩))).1
    have hc : L.curve j v = L.curve i u := by
      rw [eq_flatPoint (hh j v (by rw [h01]; exact hsq)), eq_flatPoint (hh i u hsq), h01]
    obtain ⟨h₁, k, hk⟩ := L.eq_imp _ _ _ _ hc
    exact hne' ⟨h₁, k, hk⟩
  have key : ∀ P : Set (EuclideanSpace ℝ (Fin 3)), IsPreconnected P → P ⊆ A → P.Nonempty →
      ∃ r, ∀ i u, L.curve i u ∈ P → V.LiesOn r (i, u) := fun P hP hsub hne' =>
    V.exists_liesOn_of_isPreconnected hP hne' (fun x hx => (hsub hx).1)
      fun i u hu => hnd i u (hsub hu)
  suffices hcover : ∃ P₁ P₂ : Set (EuclideanSpace ℝ (Fin 3)), IsPreconnected P₁ ∧
      IsPreconnected P₂ ∧ P₁ ⊆ A ∧ P₂ ⊆ A ∧ P₁.Nonempty ∧ P₂.Nonempty ∧ A ⊆ P₁ ∪ P₂ by
    obtain ⟨P₁, P₂, h₁, h₂, s₁, s₂, n₁, n₂, hcov⟩ := hcover
    obtain ⟨r₁, hr₁⟩ := key P₁ h₁ s₁ n₁
    obtain ⟨r₂, hr₂⟩ := key P₂ h₂ s₂ n₂
    refine ⟨{r₁, r₂}, Finset.card_le_two, fun p ⟨q, hq, hqA⟩ => ?_⟩
    rcases hcov (show L.curve q.1 q.2 ∈ A from ⟨mem_iUnion.2 ⟨_, _, rfl⟩, hqA⟩) with hP | hP
    · exact ⟨r₁, by simp, V.samePlace_of_liesOn (hr₁ _ _ hP) hq⟩
    · exact ⟨r₂, by simp, V.samePlace_of_liesOn (hr₂ _ _ hP) hq⟩
  have hside : σ * (t - τ) < 0 ∨ 0 < σ * (t - τ) := by
    rcases hS.sign with rfl | rfl <;> rcases hne.lt_or_gt with hlt | hgt
    exacts [.inl (by linarith), .inr (by linarith), .inr (by linarith), .inl (by linarith)]
  rcases hside with hs | hs
  · have hnn : ∀ q ∈ Icc (-1 : ℝ) 1, 0 ≤ γ q t := fun q hq => (hS.through t ht hs q hq).le
    refine ⟨_, _, hS.isPreconnected_branch (ε := 1) ht subset_rfl hnn,
      hS.isPreconnected_branch (ε := -1) ht subset_rfl hnn, ?_, ?_,
      (nonempty_Icc.2 (by norm_num)).image _, (nonempty_Icc.2 (by norm_num)).image _,
      fun x hx => ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact hin 1 (.inl rfl) q hq (hnn q hq)
    · rintro _ ⟨q, hq, rfl⟩
      exact hin (-1) (.inr rfl) q hq (hnn q hq)
    · obtain ⟨ε, rfl | rfl, -, hq, he⟩ := hA x hx
      · exact .inl ⟨_, hq, he.symm⟩
      · exact .inr ⟨_, hq, he.symm⟩
  · obtain ⟨q₁, q₂, h1, h12, h2, hγ⟩ := hS.cut t ht hs
    have hlow : Icc (-1) q₁ ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc_right (by linarith)
    have hhigh : Icc q₂ 1 ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc_left (by linarith)
    have hnn : ∀ q ∈ Icc (-1 : ℝ) 1, q ≤ q₁ ∨ q₂ ≤ q → 0 ≤ γ q t := fun q hq ho =>
      not_lt.1 fun hn => by
        obtain ⟨l₁, l₂⟩ := (hγ q hq).1.1 hn
        rcases ho with ho | ho <;> linarith
    have hz : ∀ {q : ℝ}, q = q₁ ∨ q = q₂ → q ∈ Icc (-1 : ℝ) 1 → ∀ ε : ℝ,
        flatPoint h (e (ε * Real.sqrt (γ q t), q)) = flatPoint h (e (0, q)) := fun ho hq ε => by
      rw [(hγ _ hq).2.2 ho, Real.sqrt_zero, mul_zero]
    have hpc : ∀ {a b c : ℝ}, Icc a b ⊆ Icc (-1 : ℝ) 1 → c ∈ Icc a b → (c = q₁ ∨ c = q₂) →
        (∀ q ∈ Icc a b, 0 ≤ γ q t) → IsPreconnected
          ((fun q => flatPoint h (e (1 * Real.sqrt (γ q t), q))) '' Icc a b ∪
            (fun q => flatPoint h (e (-1 * Real.sqrt (γ q t), q))) '' Icc a b) :=
      fun {a b c} hsub hc ho hpos => IsPreconnected.union (flatPoint h (e (0, c)))
        ⟨c, hc, hz ho (hsub hc) 1⟩ ⟨c, hc, hz ho (hsub hc) (-1)⟩
        (hS.isPreconnected_branch ht hsub hpos) (hS.isPreconnected_branch ht hsub hpos)
    refine ⟨_, _, hpc hlow (right_mem_Icc.2 h1.le) (.inl rfl) (fun q hq => hnn q (hlow hq)
        (.inl hq.2)),
      hpc hhigh (left_mem_Icc.2 h2.le) (.inr rfl) (fun q hq => hnn q (hhigh hq) (.inr hq.1)),
      ?_, ?_, ((nonempty_Icc.2 h1.le).image _).mono subset_union_left,
      ((nonempty_Icc.2 h2.le).image _).mono subset_union_left, fun x hx => ?_⟩
    · rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact hin 1 (.inl rfl) q (hlow hq) (hnn q (hlow hq) (.inl hq.2))
      · exact hin (-1) (.inr rfl) q (hlow hq) (hnn q (hlow hq) (.inl hq.2))
    · rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact hin 1 (.inl rfl) q (hhigh hq) (hnn q (hhigh hq) (.inr hq.1))
      · exact hin (-1) (.inr rfl) q (hhigh hq) (hnn q (hhigh hq) (.inr hq.1))
    · obtain ⟨ε, hε, hpos, hq, he⟩ := hA x hx
      have ho : (e.symm (x 0, x 1)).2 ≤ q₁ ∨ q₂ ≤ (e.symm (x 0, x 1)).2 := by
        by_contra hc
        push Not at hc
        exact absurd ((hγ _ hq).1.2 hc) (not_lt.2 hpos)
      rcases ho with ho | ho <;> rcases hε with rfl | rfl
      exacts [.inl (.inl ⟨_, ⟨hq.1, ho⟩, he.symm⟩), .inl (.inr ⟨_, ⟨hq.1, ho⟩, he.symm⟩),
        .inr (.inl ⟨_, ⟨ho, hq.2⟩, he.symm⟩), .inr (.inr ⟨_, ⟨ho, hq.2⟩, he.symm⟩)]

end Canon.LinkCobordism.IsSaddleShape

end
