/-
Representations of the intervals of a segment and their implementers.
-/
import Canon.ConformalNet.Sector
import Canon.Lemmas.ConformalNet.Dual.CircleRep
import Canon.Lemmas.VonNeumann.AdjunctionExpectation

/-!
# Families of representations on the intervals of a segment

The white intervals of a bicoloured circle are the intervals of a segment, and so are the black
ones. A family of representations of these intervals that restrict to one another and are local
turns a diffeomorphism supported inside one of the intervals into conjugation by one unitary: the
unitary of inner covariance on that interval implements it on all the intervals of the segment.

## Main definitions

* `FieldTheoryResults.ConformalNets.chart`: the identity or a reflection, according to a bit.
* `FieldTheoryResults.ConformalNets.chartImage`: an interval read in a chart.
* `FieldTheoryResults.ConformalNets.IntervalRep`: families of representations on a segment.

## Main results

* `FieldTheoryResults.ConformalNets.comp_eq_of_cut`: an operator intertwines on an interval when it does on
  the subintervals that do not cross a given point.
* `FieldTheoryResults.ConformalNets.IntervalRep.implements`: the implementer of inner covariance works on
  the whole segment.
-/

open Set VonNeumannAlgebra ConformalNet
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

/-- The coordinate of a point of a segment seen from one of the two defect points: itself, or its
reflection `c - t`. -/
def chart (p : Bool) (c t : ℝ) : ℝ := if p then t else c - t

/-- A chart is its own inverse. -/
theorem chart_chart (p : Bool) (c t : ℝ) : chart p c (chart p c t) = t := by
  cases p <;> simp [chart]

/-- A chart is smooth. -/
theorem contDiff_chart (p : Bool) (c : ℝ) : ContDiff ℝ ∞ (chart p c) := by
  cases p
  · exact contDiff_const.sub contDiff_id
  · exact contDiff_id

/-- The derivative of a chart does not vanish. -/
theorem deriv_chart_ne_zero (p : Bool) (c t : ℝ) : deriv (chart p c) t ≠ 0 := by
  cases p
  · show deriv (fun s : ℝ => c - s) t ≠ 0
    simp
  · show deriv (fun s : ℝ => s) t ≠ 0
    simp

/-- The image of an interval under a chart. -/
def chartImage (p : Bool) (c : ℝ) (K : Interval) : Interval where
  lo := if p then K.lo else c - K.hi
  hi := if p then K.hi else c - K.lo
  lt := by cases p <;> simp [K.lt]

/-- A chart carries the points of the image back into the interval. -/
theorem chart_mem_carrier {p : Bool} {c t : ℝ} {K : Interval}
    (ht : t ∈ (chartImage p c K).carrier) : chart p c t ∈ K.carrier := by
  obtain ⟨h₁, h₂⟩ := ht
  cases p
  · have h₁' : c - K.hi ≤ t := h₁
    have h₂' : t ≤ c - K.lo := h₂
    exact ⟨show K.lo ≤ c - t by linarith, show c - t ≤ K.hi by linarith⟩
  · exact ⟨h₁, h₂⟩

/-- A chart carries the points of an interval into its image. -/
theorem chart_mem_chartImage {p : Bool} {c t : ℝ} {K : Interval} (ht : t ∈ K.carrier) :
    chart p c t ∈ (chartImage p c K).carrier := by
  obtain ⟨h₁, h₂⟩ := ht
  cases p
  · exact ⟨show c - K.hi ≤ c - t by linarith, show c - t ≤ c - K.lo by linarith⟩
  · exact ⟨h₁, h₂⟩

/-- An operator that intertwines two representations on every subinterval that does not cross a
point intertwines them on the whole interval. -/
theorem comp_eq_of_cut {A : Net} (hA : A.IsConformal) {W : Interval} {X Y : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {π : (A.alg W).Elements →⋆ₐ[ℂ] (X →L[ℂ] X)} {π' : (A.alg W).Elements →⋆ₐ[ℂ] (Y →L[ℂ] Y)}
    (hπ : IsNormalMap fun x => π x) (hπ' : IsNormalMap fun x => π' x) (T : X →L[ℂ] Y) (p : ℝ)
    (h : ∀ (P : Interval) (f : Interval.Emb P W), (∀ t, (f t : ℝ) = t) →
      (P.hi ≤ p ∨ p ≤ P.lo) → ∀ x, T ∘L π (A.map f x) = π' (A.map f x) ∘L T)
    (z : (A.alg W).Elements) : T ∘L π z = π' z ∘L T := by
  rcases le_or_gt W.hi p with hp | hp
  · rw [← A.map_id W z]; exact h W _ (fun _ => rfl) (.inl hp) z
  rcases le_or_gt p W.lo with hp' | hp'
  · rw [← A.map_id W z]; exact h W _ (fun _ => rfl) (.inr hp') z
  let f : Interval.Emb (W.initial hp') W :=
    Interval.Emb.incl (I := W.initial hp') (le_refl W.lo) hp.le
  let g : Interval.Emb (W.final hp) W :=
    Interval.Emb.incl (I := W.final hp) hp'.le (le_refl W.hi)
  refine IsNormalMap.comp_eq_comp_of_generators (hA.le_generated f g ?_) π π' hπ hπ' T ?_ z
  · rw [Net.range_eq_Icc_of_forall_eq f (fun _ => rfl),
      Net.range_eq_Icc_of_forall_eq g (fun _ => rfl)]
    exact Icc_union_Icc_eq_Icc hp'.le hp.le
  rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
  · exact ⟨A.map f x, rfl, h _ f (fun _ => rfl) (.inl le_rfl) x,
      A.map_star f x ▸ h _ f (fun _ => rfl) (.inl le_rfl) (star x)⟩
  · exact ⟨A.map g y, rfl, h _ g (fun _ => rfl) (.inr le_rfl) y,
      A.map_star g y ▸ h _ g (fun _ => rfl) (.inr le_rfl) (star y)⟩

/-- A family of normal representations of the intervals inside the open segment `(α, β)`, restricting
to one another along inclusions, with commuting values on intervals with disjoint interiors. -/
structure IntervalRep (A : Net) (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] (α β : ℝ) where
  /-- The representation of an interval. -/
  rep : ∀ J : Interval, α < J.lo ∧ J.hi < β → ((A.alg J).Elements →⋆ₐ[ℂ] (X →L[ℂ] X))
  /-- It is normal. -/
  normal : ∀ J h, IsNormalMap fun x => rep J h x
  /-- It restricts along inclusions. -/
  restrict : ∀ {J K : Interval} (hJ : α < J.lo ∧ J.hi < β) (hK : α < K.lo ∧ K.hi < β)
    (f : Interval.Emb J K), (∀ t, (f t : ℝ) = t) → ∀ x, rep K hK (A.map f x) = rep J hJ x
  /-- Intervals with disjoint interiors commute. -/
  comm : ∀ {J K : Interval} (hJ : α < J.lo ∧ J.hi < β) (hK : α < K.lo ∧ K.hi < β),
    J.hi ≤ K.lo → ∀ x y, Commute (rep J hJ x) (rep K hK y)

namespace IntervalRep

variable {A : Net} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  {α β : ℝ} (w : IntervalRep A X α β)

/-- **The implementer of a diffeomorphism supported in an interval of the segment implements it on
every interval of the segment.** -/
theorem implements (hA : A.IsConformal) {N : Interval} (hN : α < N.lo ∧ N.hi < β) {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hF' : ∀ t, 0 < deriv F t)
    (hfix : ∀ t, t ≤ N.lo ∨ N.hi ≤ t → F t = t) (φ : Interval.Emb N N)
    (hφ : ∀ t, (φ t : ℝ) = F t) (u : (A.alg N).Elements) (V : unitary (X →L[ℂ] X))
    (hV : (V : X →L[ℂ] X) = w.rep N hN u)
    (hVA : ∀ y, w.rep N hN (A.map φ y) =
      (V : X →L[ℂ] X) * w.rep N hN y * star (V : X →L[ℂ] X))
    {J K : Interval} (hJ : α < J.lo ∧ J.hi < β) (hK : α < K.lo ∧ K.hi < β)
    (ψ : Interval.Emb J K) (hψ : ∀ t, (ψ t : ℝ) = F t) (x : (A.alg J).Elements) :
    w.rep K hK (A.map ψ x) = (V : X →L[ℂ] X) * w.rep J hJ x * star (V : X →L[ℂ] X) := by
  have hmono : StrictMono F := strictMono_of_deriv_pos hF'
  let W : Interval := ⟨min (min J.lo K.lo) N.lo, max (max J.hi K.hi) N.hi,
    (min_le_right _ _).trans_lt (N.lt.trans_le (le_max_right _ _))⟩
  have hW : α < W.lo ∧ W.hi < β :=
    ⟨lt_min (lt_min hJ.1 hK.1) hN.1, max_lt (max_lt hJ.2 hK.2) hN.2⟩
  have hWlo : W.lo ≤ N.lo := min_le_right _ _
  have hWhi : N.hi ≤ W.hi := le_max_right _ _
  have hm : ∀ t ∈ W.carrier, F t ∈ W.carrier := fun t ht =>
    ⟨(hfix W.lo (.inl hWlo)).symm ▸ hmono.monotone ht.1,
      (hfix W.hi (.inr hWhi)).symm ▸ hmono.monotone ht.2⟩
  let Φ : Interval.Emb W W := Interval.Emb.ofFun F hF (fun t _ => (hF' t).ne') hm
  have hΦ : Φ.IsPreserving := fun a b h => hmono h
  obtain ⟨π, hπn, hπ⟩ := A.exists_conjugated_rep (Interval.Emb.id W)
    Interval.Emb.isPreserving_id (w.rep W hW) (w.normal W hW) (star V)
  have hπ' : ∀ z, π z = (V : X →L[ℂ] X) * w.rep W hW z * star (V : X →L[ℂ] X) := fun z => by
    rw [hπ, A.map_id, Unitary.coe_star, star_star]
  -- the unitary fixes what lies outside the support
  have outside : ∀ (P : Interval) (hP : α < P.lo ∧ P.hi < β), P.hi ≤ N.lo ∨ N.hi ≤ P.lo →
      ∀ y, (V : X →L[ℂ] X) * w.rep P hP y * star (V : X →L[ℂ] X) = w.rep P hP y := by
    intro P hP h y
    have hc : Commute (V : X →L[ℂ] X) (w.rep P hP y) := by
      rw [hV]
      exact h.elim (fun h => (w.comm hP hN h y u).symm) fun h => w.comm hN hP h u y
    rw [hc.eq, mul_assoc, Unitary.mul_star_self_of_mem V.2, mul_one]
  have key : ∀ z, w.rep W hW (A.map Φ z) = π z := by
    intro z
    have e := comp_eq_of_cut hA (π := (w.rep W hW).comp (A.mapHom Φ hΦ)) (π' := π)
      ((w.normal W hW).comp (A.normalMapHom Φ hΦ)) hπn (1 : X →L[ℂ] X) N.lo
      (fun P f hf hP y => ?_) z
    · exact (one_mul _).symm.trans (e.trans (mul_one _))
    -- the part right of the left end of the support is cut again at its right end
    have hPW := Net.bounds_of_forall_eq hf
    have hP' : α < P.lo ∧ P.hi < β := ⟨hW.1.trans_le hPW.1, hPW.2.trans_lt hW.2⟩
    suffices hs : w.rep W hW (A.map Φ (A.map f y)) = π (A.map f y) by
      exact (one_mul _).trans (hs.trans (mul_one _).symm)
    have hfp := Net.isPreserving_of_forall_eq hf
    have piece : ∀ (Q : Interval) (g : Interval.Emb Q P), (∀ t, (g t : ℝ) = t) →
        (Q.hi ≤ N.lo ∨ N.hi ≤ Q.lo ∨ (N.lo ≤ Q.lo ∧ Q.hi ≤ N.hi)) →
        ∀ q, w.rep W hW (A.map Φ (A.map f (A.map g q))) = π (A.map f (A.map g q)) := by
      intro Q g hg hQ q
      have hQP := Net.bounds_of_forall_eq hg
      have hQ' : α < Q.lo ∧ Q.hi < β :=
        ⟨hP'.1.trans_le hQP.1, hQP.2.trans_lt hP'.2⟩
      have hincl : ∀ t, ((f.comp g) t : ℝ) = t := fun t => (hf _).trans (hg t)
      rw [hπ', ← A.map_comp f g, w.restrict hQ' hW _ hincl, ← A.map_comp]
      rcases hQ with h | h | ⟨h₁, h₂⟩
      · rw [A.map_congr (g := f.comp g) (fun t => by
          show F ((f (g t)) : ℝ) = (f (g t) : ℝ)
          exact hfix _ (.inl (by rw [hf, hg]; exact t.2.2.trans h))) q,
          w.restrict hQ' hW _ hincl, outside Q hQ' (.inl h)]
      · rw [A.map_congr (g := f.comp g) (fun t => by
          show F ((f (g t)) : ℝ) = (f (g t) : ℝ)
          exact hfix _ (.inr (by rw [hf, hg]; exact h.trans t.2.1))) q,
          w.restrict hQ' hW _ hincl, outside Q hQ' (.inr h)]
      · let i : Interval.Emb Q N := Interval.Emb.incl h₁ h₂
        let j : Interval.Emb N W := Interval.Emb.incl hWlo hWhi
        rw [A.map_congr (g := j.comp (φ.comp i)) (fun t => by
          show F ((f (g t)) : ℝ) = (φ (i t) : ℝ)
          rw [hφ, hf, hg]; rfl) q, A.map_comp, A.map_comp, w.restrict hN hW j (fun _ => rfl), hVA,
          w.restrict hQ' hN i (fun _ => rfl)]
    rcases hP with h | h
    · have := piece P (Interval.Emb.id P) (fun _ => rfl) (.inl h) y
      rwa [A.map_id] at this
    · have e := comp_eq_of_cut hA
        (π := ((w.rep W hW).comp (A.mapHom Φ hΦ)).comp (A.mapHom f hfp))
        (π' := π.comp (A.mapHom f hfp))
        (((w.normal W hW).comp (A.normalMapHom Φ hΦ)).comp (A.normalMapHom f hfp))
        (hπn.comp (A.normalMapHom f hfp)) (1 : X →L[ℂ] X) N.hi (fun Q g hg hQ q => ?_) y
      · exact (one_mul _).symm.trans (e.trans (mul_one _))
      have hQP := Net.bounds_of_forall_eq hg
      have := piece Q g hg (hQ.elim (fun h' => .inr (.inr ⟨h.trans hQP.1, h'⟩))
        fun h' => .inr (.inl h')) q
      exact (one_mul _).trans (this.trans (mul_one _).symm)
  have hJlo : W.lo ≤ J.lo := (min_le_left _ _).trans (min_le_left _ _)
  have hJhi : J.hi ≤ W.hi := (le_max_left _ _).trans (le_max_left _ _)
  let iJ : Interval.Emb J W := Interval.Emb.incl hJlo hJhi
  let iK : Interval.Emb K W := Interval.Emb.incl ((min_le_left _ _).trans (min_le_right _ _))
    ((le_max_right _ _).trans (le_max_left _ _))
  have hk := key (A.map iJ x)
  rw [hπ', w.restrict hJ hW iJ (fun _ => rfl), ← A.map_comp,
    A.map_congr (g := iK.comp ψ) (fun t => by
      show F (t : ℝ) = (ψ t : ℝ)
      rw [hψ]) x, A.map_comp, w.restrict hK hW iK (fun _ => rfl)] at hk
  exact hk

end IntervalRep

end FieldTheoryResults.ConformalNets
