/-
From labels of pointed curves of a surface to labels of its essential curves.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.CurveLabels
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.NearLabels

/-!
# Labels of the essential curves of a surface

Flat labels of the moves of a surface whose markings have two curves give labels of the pairs of
pointed curves of one marking.  Choose a point on each essential curve.  Then all pairs of disjoint
essential curves have labels, which cancel round triangles.

## Main definitions

* `AdditionalLemmas.Lego.IsTwin I c d`: the curves are equal or parallel.
* `AdditionalLemmas.Lego.pairLabel I t q r`: the label of two pointed curves which are equal or disjoint.
* `AdditionalLemmas.Lego.pointed C`: an essential curve with a chosen point.

## Main results

* `AdditionalLemmas.Lego.IsCurveLabel.isCocycle`: the labels of disjoint essential curves are a cocycle.
-/

open scoped Manifold ContDiff
open Set Surface SimpleGraph BordismPresentation BordismPresentation.Markings
open BordismPresentation.CurveComplex BordismPresentation.FlagWalks Published2.Links.TwoComplex

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The curves are equal or parallel in the interior of the surface. -/
def IsTwin (I : ModelWithCorners ℝ E H) (c d : Set S) : Prop :=
  c = d ∨ IsParallelIn (I.interior S) c d

/-- Equal or parallel curves are so in both orders. -/
theorem IsTwin.symm {c d : Set S} (h : IsTwin I c d) : IsTwin I d c :=
  h.imp Eq.symm IsParallelIn.symm

/-- Disjoint curves are compatible or parallel. -/
theorem compat_or_isTwin {c d : Set S} (h : c = d ∨ Disjoint c d) :
    Compat (I.interior S) c d ∨ IsTwin I c d := by
  rcases h with rfl | h
  · exact .inr (.inl rfl)
  · by_cases hp : IsParallelIn (I.interior S) c d
    exacts [.inr (.inr hp), .inl ⟨h, hp⟩]

/-- Of three curves which are equal or disjoint let two be equal or parallel.  If the third one is
compatible with one of these, then also with the other one. -/
theorem IsTwin.compat [T2Space S] {c d z : Set S} (h : IsTwin I c d)
    (hc : Compat (I.interior S) c z) (hz : IsInnerCurve (I.interior S) z)
    (hd : d = z ∨ Disjoint d z) : Compat (I.interior S) d z := by
  rcases h with rfl | h
  · exact hc
  · rcases hd with rfl | hd
    exacts [absurd h hc.2, compat_of_isParallelIn h hz hc hd.symm]

/-- Equal or parallel curves are not compatible. -/
theorem IsTwin.not_compat {q : Set S × S} {d : Set S} (h : IsTwin I q.1 d)
    (hq : IsPointedCurve I q) : ¬ Compat (I.interior S) q.1 d :=
  fun hc => h.elim (fun e => disjoint_left.1 hc.1 hq.2 (e ▸ hq.2)) hc.2

variable [IsManifold I ∞ S] [FiniteDimensional ℝ E] {g n : ℕ}

section Compat

variable (X : ESurface I S) (hS : IsOfType S g n 0) (hk : 3 * g + n = 5) {c d e : Set S}
include X hS hk

/-- Three curves of a surface whose markings have two curves are not pairwise compatible. -/
theorem not_compat_triple (hc : IsInnerCurve (I.interior S) c) (hd : IsInnerCurve (I.interior S) d)
    (he : IsInnerCurve (I.interior S) e) (h1 : Compat (I.interior S) c d)
    (h2 : Compat (I.interior S) d e) : ¬ Compat (I.interior S) c e := by
  intro h3
  obtain ⟨M, -⟩ := exists_isStandard X hS (by omega)
  obtain ⟨N, hN⟩ := exists_marking (hasCompletion X hS)
    (isAdapted_interior (isConnected_interior X hS) M) (Q := {c, d, e}) (by simp)
    (by rintro _ (rfl | rfl | rfl) <;> assumption) (by
      rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hab
      exacts [absurd rfl hab, h1, h3, h1.symm, absurd rfl hab, h2, h3.symm, h2.symm,
        absurd rfl hab])
  have hne : ∀ {a b : Set S}, IsInnerCurve (I.interior S) a → Disjoint a b → a ≠ b := by
    rintro a _ ha hab rfl
    exact ha.isSimpleClosedCurve.isConnected.nonempty.ne_empty (disjoint_self.1 hab)
  have h := ncard_inner_interior hS N.1
  have := ncard_le_ncard hN (finite_inner N.1 _)
  rw [ncard_insert_of_notMem, ncard_pair (hne hd h2.1)] at this
  · omega
  · rintro (e | e)
    exacts [hne hc h1.1 e, hne hc h3.1 e]

/-- Every essential curve has a compatible one. -/
theorem exists_compat (hc : IsInnerCurve (I.interior S) c) :
    ∃ z, IsInnerCurve (I.interior S) z ∧ Compat (I.interior S) c z := by
  obtain ⟨M, -⟩ := exists_isStandard X hS (by omega)
  obtain ⟨C, hC⟩ := exists_compat_forall (hasCompletion X hS)
    (isAdapted_interior (isConnected_interior X hS) M) (isPieceCount X) (finite_singleton c)
    (by rintro _ rfl; exact hc) (pairwise_singleton _ _)
    (by have := ncard_inner_interior hS M; rw [ncard_singleton]; omega)
  exact ⟨_, isInnerCurve_image_val C.2, hC c rfl⟩

variable [T2Space S]

/-- Equal or parallel curves have a common compatible one. -/
theorem IsTwin.exists_common (h : IsTwin I c d) (hc : IsInnerCurve (I.interior S) c) :
    ∃ z, IsInnerCurve (I.interior S) z ∧ Compat (I.interior S) c z ∧ Compat (I.interior S) d z := by
  obtain ⟨z, hz, hcz⟩ := exists_compat X hS hk hc
  rcases h with rfl | h
  exacts [⟨z, hz, hcz, hcz⟩, exists_compat_of_isParallelIn h hz hcz]

/-- Three curves each two of which are equal or parallel have a common compatible one. -/
theorem exists_common_triple (hc : IsInnerCurve (I.interior S) c)
    (hd : IsInnerCurve (I.interior S) d) (he : IsInnerCurve (I.interior S) e)
    (h1 : IsTwin I c d) (h2 : IsTwin I c e) (h3 : c = d ∨ Disjoint c d) (h4 : c = e ∨ Disjoint c e)
    (h5 : d = e ∨ Disjoint d e) :
    ∃ z, IsInnerCurve (I.interior S) z ∧ Compat (I.interior S) c z ∧ Compat (I.interior S) d z ∧
      Compat (I.interior S) e z := by
  rcases h3 with rfl | h3
  · obtain ⟨z, hz, h, h'⟩ := h2.exists_common X hS hk hc
    exact ⟨z, hz, h, h, h'⟩
  rcases h4 with rfl | h4
  · obtain ⟨z, hz, h, h'⟩ := h1.exists_common X hS hk hc
    exact ⟨z, hz, h, h', h⟩
  rcases h5 with rfl | h5
  · obtain ⟨z, hz, h, h'⟩ := h1.exists_common X hS hk hc
    exact ⟨z, hz, h, h', h'⟩
  have hne : ∀ {b : Set S}, Disjoint c b → c ≠ b := by
    rintro _ hb rfl
    exact hc.isSimpleClosedCurve.isConnected.nonempty.ne_empty (disjoint_self.1 hb)
  obtain ⟨z, hz, hcz⟩ := exists_compat X hS hk hc
  exact exists_compat_triple hd he (h1.resolve_left (hne h3)) (h2.resolve_left (hne h4)) h3 h4 h5
    hz hcz

end Compat

variable [T2Space S] {X : ESurface I S} {Γ : Type*} [Group Γ]
  {θ : StandardMarkingClass X → StandardMarkingClass X → Γ}
  {F : Set S × S → StandardMarking X → Γ} {t : Set S × S → Set S × S → Γ} {q r s : Set S × S}

open Classical in
/-- The label of two pointed curves which are equal or disjoint: that of the pair, if they are
compatible, and the product of the labels over a curve compatible with both, if not. -/
def pairLabel (I : ModelWithCorners ℝ E H) (t : Set S × S → Set S × S → Γ) (q r : Set S × S) : Γ :=
  if Compat (I.interior S) q.1 r.1 then t q r
  else if h : ∃ s, IsPointedCurve I s ∧ Compat (I.interior S) q.1 s.1 ∧
    Compat (I.interior S) r.1 s.1 then t q h.choose * t h.choose r
  else 1

namespace IsCurveLabel

variable (hF : IsCurveLabel θ F t) (hS : IsOfType S g n 0) (hk : 3 * g + n = 5)
include hF

/-- The label of equal or parallel curves. -/
theorem pairLabel_of_isTwin (hq : IsPointedCurve I q) (hr : IsPointedCurve I r)
    (hs : IsPointedCurve I s) (h : IsTwin I q.1 r.1) (h1 : Compat (I.interior S) q.1 s.1)
    (h2 : Compat (I.interior S) r.1 s.1) : pairLabel I t q r = t q s * t s r := by
  have hex : ∃ s, IsPointedCurve I s ∧ Compat (I.interior S) q.1 s.1 ∧
    Compat (I.interior S) r.1 s.1 := ⟨s, hs, h1, h2⟩
  rw [pairLabel, if_neg (h.not_compat hq), dif_pos hex]
  obtain ⟨hs', h1', h2'⟩ := hex.choose_spec
  exact hF.parallel hq hr hs' hs h h1' h2' h1 h2

include hS hk

/-- The labels of compatible curves are inverse to each other. -/
theorem mul_symm (hq : IsPointedCurve I q) (hr : IsPointedCurve I r)
    (h : Compat (I.interior S) q.1 r.1) : t q r * t r q = 1 := by
  obtain ⟨M, hMq, hMr⟩ := exists_carries_pair X hS hk hq hr h
  have h1 := hF.transition hMq hMr
  rw [hF.transition hMr hMq, ← mul_assoc] at h1
  exact (right_eq_mul.1 h1)

/-- **The labels of three curves**, each two of them equal or disjoint. -/
theorem pairLabel_mul (hq : IsPointedCurve I q) (hr : IsPointedCurve I r)
    (hs : IsPointedCurve I s) (h1 : q.1 = r.1 ∨ Disjoint q.1 r.1)
    (h2 : r.1 = s.1 ∨ Disjoint r.1 s.1) (h3 : q.1 = s.1 ∨ Disjoint q.1 s.1) :
    pairLabel I t q r * pairLabel I t r s = pairLabel I t q s := by
  have hc : ∀ {a b : Set S × S}, Compat (I.interior S) a.1 b.1 → pairLabel I t a b = t a b :=
    fun h => if_pos h
  have hsymm : ∀ {a b : Set S}, a = b ∨ Disjoint a b → b = a ∨ Disjoint b a :=
    fun h => h.imp Eq.symm fun h => h.symm
  rcases compat_or_isTwin (I := I) h1 with hqr | hqr <;>
    rcases compat_or_isTwin (I := I) h2 with hrs | hrs
  · have hqs := (compat_or_isTwin (I := I) h3).resolve_left
      (not_compat_triple X hS hk hq.1 hr.1 hs.1 hqr hrs)
    rw [hc hqr, hc hrs, hF.pairLabel_of_isTwin hq hs hr hqs hqr hrs.symm]
  · have hsq := hrs.compat hqr.symm hq.1 (hsymm h3)
    rw [hc hqr, hc hsq.symm, hF.pairLabel_of_isTwin hr hs hq hrs hqr.symm hsq, ← mul_assoc,
      hF.mul_symm hS hk hq hr hqr, one_mul]
  · have hqs := hqr.symm.compat hrs hs.1 h3
    rw [hc hrs, hc hqs, hF.pairLabel_of_isTwin hq hr hs hqr hqs hrs, mul_assoc,
      hF.mul_symm hS hk hs hr hrs.symm, mul_one]
  · have hqs : IsTwin I q.1 s.1 := (compat_or_isTwin h3).resolve_left fun h =>
      hrs.not_compat hr (hqr.compat h hs.1 h2)
    obtain ⟨z, hz, h1', h2', h3'⟩ := exists_common_triple X hS hk hq.1 hr.1 hs.1 hqr hqs h1 h3 h2
    obtain ⟨x, hx⟩ := hz.isSimpleClosedCurve.isConnected.nonempty
    have hzx : IsPointedCurve I (z, x) := ⟨hz, hx⟩
    rw [hF.pairLabel_of_isTwin hq hr hzx hqr h1' h2', hF.pairLabel_of_isTwin hr hs hzx hrs h2' h3',
      hF.pairLabel_of_isTwin hq hs hzx hqs h1' h3', mul_assoc, ← mul_assoc (t (z, x) r),
      hF.mul_symm hS hk hzx hr h2'.symm, one_mul]

/-- A curve has the label `1` with itself. -/
theorem pairLabel_self (hq : IsPointedCurve I q) : pairLabel I t q q = 1 :=
  mul_left_cancel ((hF.pairLabel_mul hS hk hq hq hq (.inl rfl) (.inl rfl) (.inl rfl)).trans
    (mul_one _).symm)

end IsCurveLabel

/-- An essential curve of the interior with a point on it. -/
def pointed (C : {C : Set ↥(I.interior S) // IsEssentialCurve C}) : Set S × S :=
  (Subtype.val '' C.1, (isInnerCurve_image_val C.2).isSimpleClosedCurve.isConnected.nonempty.choose)

omit [IsManifold I ∞ S] [FiniteDimensional ℝ E] [T2Space S] in
/-- The point lies on the curve. -/
theorem isPointedCurve_pointed (C : {C : Set ↥(I.interior S) // IsEssentialCurve C}) :
    IsPointedCurve I (pointed C) :=
  ⟨isInnerCurve_image_val C.2, Exists.choose_spec _⟩

/-- **The labels of essential curves** cancel round triangles of disjoint curves. -/
theorem IsCurveLabel.isCocycle (hF : IsCurveLabel θ F t) (hS : IsOfType S g n 0)
    (hk : 3 * g + n = 5) : IsCocycle (curveComplex ↥(I.interior S))
      fun C D => pairLabel I t (pointed C) (pointed D) := by
  have hd : ∀ {C D}, (literalGraph ↥(I.interior S)).Adj C D →
      Disjoint (pointed C).1 (pointed D).1 := fun h =>
    (disjoint_image_iff Subtype.val_injective).2 h.2
  refine ⟨fun C D h => ?_, fun C p hp => ?_⟩
  · have hC := isPointedCurve_pointed C
    rw [hF.pairLabel_mul hS hk hC (isPointedCurve_pointed D) hC (.inr (hd h)) (.inr (hd h).symm)
      (.inl rfl), hF.pairLabel_self hS hk hC]
  · match p, hp with
    | .cons (v := D) h1 (.cons (v := G) h2 (.cons h3 .nil)), _ =>
      have hC := isPointedCurve_pointed C
      have hD := isPointedCurve_pointed D
      have hG := isPointedCurve_pointed G
      simp only [holonomy, mul_one]
      rw [hF.pairLabel_mul hS hk hD hG hC (.inr (hd h2)) (.inr (hd h3)) (.inr (hd h1).symm),
        hF.pairLabel_mul hS hk hC hD hC (.inr (hd h1)) (.inr (hd h1).symm) (.inl rfl),
        hF.pairLabel_self hS hk hC]

end AdditionalLemmas.Lego
