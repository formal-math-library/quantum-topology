/-
Transport between the members of a family of bordisms with constant intervals.
-/
import Canon.Bordism.Higher.VerticalSpace
import Canon.Lemmas.Analysis.LineTransportGerm
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.LevelConnection
import Canon.Lemmas.Bordism.Higher.TangentSpace

/-!
# Transport that keeps the heights over the intervals

A connection of a family of bordisms that keeps the heights over the intervals carries the members
of the family to each other.  Transport keeps the heights over the intervals and the sides of each
interval, and it leaves in place the parts of the family that do not depend on the parameter.

## Main definitions

* `HigherBord.movePoint O L s`: transport to the member at `s`.
* `HigherBord.moveVector O L s`: its derivative on the vectors along the members.

## Main results

* `HigherBord.IsLevelConnection.movePoint_movePoint`: transport back is the inverse.
* `HigherBord.IsLevelConnection.movePoint_height`: the heights over the intervals are kept.
* `HigherBord.IsLevelConnection.movePoint_of_const`: constant parts of the family are left in place.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- Transport along a connection to the member of a family at `s`, on the ambient space. -/
def transport (O : Set (Ambient r d l))
    (L : Ambient r d l → (Fin (l + 1) → ℝ) →L[ℝ] Ambient r d l) (s : ExtSimplex l)
    (e : Ambient r d l) : Ambient r d l :=
  LineTransport.endPoint O L e (s.1 - e.2.2)

/-- Transport of a point of a family to the member at `s`. -/
def movePoint (O : Set (Ambient r d l))
    (L : Ambient r d l → (Fin (l + 1) → ℝ) →L[ℝ] Ambient r d l) (s : ExtSimplex l)
    (x : Total r d l) : Total r d l :=
  ((transport O L s x.toAmbient).1, (transport O L s x.toAmbient).2.1, s)

/-- The derivative of transport to the member at `s`, on the vectors along the members. -/
def moveVector (O : Set (Ambient r d l))
    (L : Ambient r d l → (Fin (l + 1) → ℝ) →L[ℝ] Ambient r d l) (s : ExtSimplex l)
    (x : Total r d l) (v : (Fin r → ℝ) × (Fin d → ℝ)) : (Fin r → ℝ) × (Fin d → ℝ) :=
  ((fderiv ℝ (transport O L s) x.toAmbient (v.1, v.2, 0)).1,
    (fderiv ℝ (transport O L s) x.toAmbient (v.1, v.2, 0)).2.1)

namespace IsLevelConnection

variable {σ : PBordSimplex r n d k l} {A B : ∀ i, Fin (k i + 1) → ℝ} {O : Set (Ambient r d l)}
  {L : Ambient r d l → (Fin (l + 1) → ℝ) →L[ℝ] Ambient r d l} {x : Total r d l}

theorem sub_mem_simplexDirection (s s' : ExtSimplex l) : s.1 - s'.1 ∈ simplexDirection l := by
  simp [mem_simplexDirection, Finset.sum_sub_distrib, s.2, s'.2]

/-- Transport is a bijection between the members of the family. -/
theorem exists_eq (h : IsLevelConnection σ A B O L) (hx : x ∈ σ.M) (s : ExtSimplex l) :
    ∃ y ∈ σ.M, y.2.2 = s ∧ transport O L s x.toAmbient = y.toAmbient ∧
      transport O L x.2.2 y.toAmbient = x.toAmbient ∧
      ∀ i j, max (A i j) (min (B i j) (y.2.1 i)) = max (A i j) (min (B i j) (x.2.1 i)) := by
  obtain ⟨γ, hγ0, hγ, hγM⟩ := h.exists_curve x hx _ (sub_mem_simplexDirection s x.2.2)
  obtain ⟨⟨y, hy, hy1⟩, hys, hyc⟩ := hγM 1 (right_mem_Icc.2 zero_le_one)
  rw [← hy1] at hys hyc
  have hys' : y.2.2 = s := Subtype.ext (by simpa [Total.toAmbient] using hys)
  have he : transport O L s x.toAmbient = y.toAmbient :=
    (LineTransport.endPoint_eq h.isOpen h.contDiffOn hγ hγ0).trans hy1.symm
  refine ⟨y, hy, hys', he, ?_, hyc⟩
  have h' := LineTransport.endPoint_endPoint_neg h.isOpen h.contDiffOn hγ
  rw [hγ0, neg_sub] at h'
  subst hys'
  exact (congrArg (fun e => LineTransport.endPoint O L e (x.2.2.1 - y.2.2.1)) he.symm).trans h'

/-- Transport of points, as points of the ambient vector space. -/
theorem toAmbient_movePoint (h : IsLevelConnection σ A B O L) (hx : x ∈ σ.M) (s : ExtSimplex l) :
    (movePoint O L s x).toAmbient = transport O L s x.toAmbient := by
  obtain ⟨y, -, rfl, he, -⟩ := h.exists_eq hx s
  rw [he]
  exact congrArg (fun e : Ambient r d l => ((e.1, e.2.1, y.2.2.1) : Ambient r d l)) he

/-- Transport of points stays in the family. -/
theorem movePoint_mem (h : IsLevelConnection σ A B O L) (hx : x ∈ σ.M) (s : ExtSimplex l) :
    movePoint O L s x ∈ σ.M := by
  obtain ⟨y, hy, -, he, -⟩ := h.exists_eq hx s
  exact Total.toAmbient_injective ((h.toAmbient_movePoint hx s).trans he) ▸ hy

/-- Transport of points back to their member is the inverse. -/
theorem movePoint_movePoint (h : IsLevelConnection σ A B O L) (hx : x ∈ σ.M) (s : ExtSimplex l) :
    movePoint O L x.2.2 (movePoint O L s x) = x := by
  obtain ⟨y, hy, -, he, he', -⟩ := h.exists_eq hx s
  refine Total.toAmbient_injective ?_
  rw [h.toAmbient_movePoint (h.movePoint_mem hx s), h.toAmbient_movePoint hx, he, he']

/-- Transport keeps the point of an interval nearest to the height. -/
theorem movePoint_clamp (h : IsLevelConnection σ A B O L) (hx : x ∈ σ.M) (s : ExtSimplex l) (i j) :
    max (A i j) (min (B i j) ((movePoint O L s x).2.1 i)) =
      max (A i j) (min (B i j) (x.2.1 i)) := by
  obtain ⟨y, -, -, he, -, hc⟩ := h.exists_eq hx s
  rw [Total.toAmbient_injective ((h.toAmbient_movePoint hx s).trans he), hc]

/-- Near the family the ends of the transport curves are a smooth function. -/
theorem exists_endPoint_eq (h : IsLevelConnection σ A B O L) (hx : x ∈ σ.M) (s : ExtSimplex l) :
    ∃ G : Ambient r d l × (Fin (l + 1) → ℝ) → Ambient r d l, ContDiff ℝ ∞ G ∧
      (fun p : Ambient r d l × (Fin (l + 1) → ℝ) => LineTransport.endPoint O L p.1 p.2)
        =ᶠ[𝓝 (x.toAmbient, s.1 - x.2.2.1)] G := by
  obtain ⟨γ, hγ0, hγ, -⟩ := h.exists_curve x hx _ (sub_mem_simplexDirection s x.2.2)
  exact hγ0 ▸ LineTransport.exists_contDiff_eventuallyEq_endPoint h.isOpen h.contDiffOn hγ

/-- Transport is smooth near the family. -/
theorem exists_contDiff (h : IsLevelConnection σ A B O L) (hx : x ∈ σ.M) (s : ExtSimplex l) :
    ∃ G : Ambient r d l → Ambient r d l, ContDiff ℝ ∞ G ∧
      transport O L s =ᶠ[𝓝 x.toAmbient] G := by
  obtain ⟨G, hG, hGe⟩ := h.exists_endPoint_eq hx s
  have hc : ContDiff ℝ ∞ fun e : Ambient r d l => (e, s.1 - e.2.2) := by fun_prop
  exact ⟨fun e => G (e, s.1 - e.2.2), hG.comp hc,
    (hc.continuous.tendsto' x.toAmbient (x.toAmbient, s.1 - x.2.2.1) rfl).eventually hGe⟩

/-- The derivative of transport on the vectors along the members. -/
theorem fderiv_transport_eq {s : ExtSimplex l}
    {G : Ambient r d l × (Fin (l + 1) → ℝ) → Ambient r d l} (hG : ContDiff ℝ ∞ G)
    (hGe : (fun p : Ambient r d l × (Fin (l + 1) → ℝ) => LineTransport.endPoint O L p.1 p.2)
      =ᶠ[𝓝 (x.toAmbient, s.1 - x.2.2.1)] G) (v : (Fin r → ℝ) × (Fin d → ℝ)) :
    fderiv ℝ (transport O L s) x.toAmbient (v.1, v.2, 0) =
      fderiv ℝ G (x.toAmbient, s.1 - x.2.2.1) ((v.1, v.2, 0), 0) := by
  have hd : HasFDerivAt (fun e : Ambient r d l => (e, s.1 - e.2.2))
      ((ContinuousLinearMap.id ℝ _).prod (-((ContinuousLinearMap.snd ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))))) x.toAmbient :=
    (hasFDerivAt_id _).prodMk (((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))
        ).hasFDerivAt.const_sub _)
  have he : transport O L s =ᶠ[𝓝 x.toAmbient] G ∘ fun e => (e, s.1 - e.2.2) :=
    hd.continuousAt.tendsto.eventually hGe
  rw [(((hG.differentiable (by simp) _).hasFDerivAt.comp x.toAmbient hd
    ).congr_of_eventuallyEq he).fderiv]
  change fderiv ℝ G (x.toAmbient, s.1 - x.2.2.1) ((v.1, v.2, 0), -(0 : Fin (l + 1) → ℝ)) = _
  rw [neg_zero]

/-- The derivative of transport carries vectors along the members to such vectors. -/
theorem fderiv_transport (h : IsLevelConnection σ A B O L) (hx : x ∈ σ.M) (s : ExtSimplex l)
    {v : (Fin r → ℝ) × (Fin d → ℝ)} (hv : v ∈ verticalSpace σ.M x) :
    fderiv ℝ (transport O L s) x.toAmbient (v.1, v.2, 0) =
        ((moveVector O L s x v).1, (moveVector O L s x v).2, 0) ∧
      moveVector O L s x v ∈ verticalSpace σ.M (movePoint O L s x) ∧
      moveVector O L x.2.2 (movePoint O L s x) (moveVector O L s x v) = v := by
  obtain ⟨-, c, F, -, hF, -, -⟩ := σ.submersion x hx
  obtain ⟨γ, hγ, hγ0, hγM⟩ := hF.exists_curve ⟨x, hx, rfl⟩ (tangentSpace_le_ker hF hv)
  obtain ⟨G, hG, hGe⟩ := h.exists_contDiff hx s
  have hu : HasDerivAt (fun t => transport O L s (γ t))
      (fderiv ℝ (transport O L s) x.toAmbient (v.1, v.2, 0)) 0 :=
    ((hG.differentiable (by simp) _).congr_of_eventuallyEq hGe).hasFDerivAt.comp_hasDerivAt_of_eq 0
      hγ hγ0.symm
  have hs : HasDerivAt (fun t => (γ t).2.2 - s.1) 0 0 :=
    (((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))
      ).hasFDerivAt.comp_hasDerivAt 0 hγ).sub_const s.1
  have hM : ∀ᶠ t in 𝓝 (0 : ℝ), transport O L s (γ t) ∈ Total.toAmbient '' σ.M ∧
      (transport O L s (γ t)).2.2 = s.1 ∧
      LineTransport.endPoint O L (transport O L s (γ t)) ((γ t).2.2 - s.1) = γ t := by
    filter_upwards [hγM] with t ⟨z, hz, hzt⟩
    obtain ⟨y, hy, hys, h₃, h₄, -⟩ := h.exists_eq hz s
    rw [← hzt, h₃]
    subst hys
    exact ⟨⟨y, hy, rfl⟩, rfl, h₄⟩
  have h₀ : fderiv ℝ (transport O L s) x.toAmbient (v.1, v.2, 0) =
      ((moveVector O L s x v).1, (moveVector O L s x v).2, 0) := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    have h₃ := ((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))
      ).hasFDerivAt.comp_hasDerivAt 0 hu
    exact h₃.unique ((hasDerivAt_const (0 : ℝ) s.1).congr_of_eventuallyEq
      (hM.mono fun t ht => ht.2.1))
  have hy := (congrArg (transport O L s) hγ0).trans (h.toAmbient_movePoint hx s).symm
  rw [h₀] at hu
  refine ⟨h₀, mem_tangentSpace_of_hasDerivAt hu hy (hM.mono fun t ht => ht.1), ?_⟩
  -- transport along the curve and back
  obtain ⟨H, hH, hHe⟩ := h.exists_endPoint_eq (h.movePoint_mem hx s) x.2.2
  have h₁ : ((movePoint O L s x).toAmbient, x.2.2.1 - s.1) =
      (transport O L s (γ 0), (γ 0).2.2 - s.1) := by
    rw [hy, hγ0]
    rfl
  have h₂ := (hH.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hu.prodMk hs) h₁
  have h₃ : (fun t => H (transport O L s (γ t), (γ t).2.2 - s.1)) =ᶠ[𝓝 0] γ := by
    have hc := (hu.prodMk hs).continuousAt.tendsto
    rw [← h₁] at hc
    filter_upwards [hM, hc.eventually hHe] with t h₅ h₆
    exact h₆.symm.trans h₅.2.2
  have h₄ := (fderiv_transport_eq hH hHe (moveVector O L s x v)).trans
    (hγ.unique (h₂.congr_of_eventuallyEq h₃.symm)).symm
  exact congrArg (fun e : Ambient r d l => (e.1, e.2.1)) h₄

/-- The derivative of transport along the members is injective. -/
theorem eq_zero_of_moveVector (h : IsLevelConnection σ A B O L) (hx : x ∈ σ.M) {s : ExtSimplex l}
    {v : (Fin r → ℝ) × (Fin d → ℝ)} (hv : v ∈ verticalSpace σ.M x)
    (h0 : moveVector O L s x v = 0) : v = 0 := by
  have h₁ := (h.fderiv_transport hx s hv).2.2
  rw [h0] at h₁
  refine h₁.symm.trans ?_
  simp only [moveVector, Prod.fst_zero, Prod.snd_zero, Prod.mk_zero_zero, map_zero]

/-- Over the inner points of the intervals transport keeps the heights. -/
theorem height_eq_of_lt (h : IsLevelConnection σ A B O L) (hx : x ∈ σ.M) {i : Fin d}
    {j : Fin (k i + 1)} (h₁ : A i j < x.2.1 i) (h₂ : x.2.1 i < B i j) (s : ExtSimplex l) {b : Fin d}
    (hb : i ≤ b) : (transport O L s x.toAmbient).2.1 b = x.2.1 b := by
  have hv := sub_mem_simplexDirection s x.2.2
  obtain ⟨γ, hγ0, hγ, hγM⟩ := h.exists_curve x hx _ hv
  have hi : ∀ τ ∈ Icc (0 : ℝ) 1, A i j ≤ (γ τ).2.1 i ∧ (γ τ).2.1 i ≤ B i j := fun τ hτ => by
    have h₃ := (hγM τ hτ).2.2 i j
    rw [min_eq_right h₂.le, max_eq_right h₁.le] at h₃
    have h₄ : min (B i j) ((γ τ).2.1 i) = x.2.1 i := by
      rcases max_choice (A i j) (min (B i j) ((γ τ).2.1 i)) with h₅ | h₅
      · exact absurd (h₃.symm.trans h₅) h₁.ne'
      · exact h₅.symm.trans h₃
    have h₆ : (γ τ).2.1 i = x.2.1 i := by
      rcases min_choice (B i j) ((γ τ).2.1 i) with h₅ | h₅
      · exact absurd (h₄.symm.trans h₅) h₂.ne
      · exact h₅.symm.trans h₄
    exact h₆ ▸ ⟨h₁.le, h₂.le⟩
  have hd : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ => (γ τ).2.1 b) 0 τ := fun τ hτ =>
    (((ContinuousLinearMap.proj b).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ))))
      ).hasFDerivAt.comp_hasDerivAt τ (hγ τ hτ).2).congr_deriv
        (h.height i j _ (hγM τ hτ).1 (hi τ hτ).1 (hi τ hτ).2 _ hv b hb)
  have h₇ := constant_of_has_deriv_right_zero
    (fun τ hτ => (hd τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (hd τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  rw [transport, show (x.toAmbient).2.2 = x.2.2.1 from rfl,
    LineTransport.endPoint_eq h.isOpen h.contDiffOn hγ hγ0, h₇, hγ0]
  rfl

/-- A linear function that transport keeps over the inner points of an interval is kept over its end
points as well, with the derivative. -/
theorem apply_eq (h : IsLevelConnection σ A B O L) (hx : x ∈ σ.M) {i : Fin d}
    {j : Fin (k i + 1)} (h₁ : A i j ≤ x.2.1 i) (h₂ : x.2.1 i ≤ B i j) {s : ExtSimplex l}
    (p : Ambient r d l →L[ℝ] ℝ) (hp : ∀ y ∈ σ.M, A i j < y.2.1 i → y.2.1 i < B i j →
      p (transport O L s y.toAmbient) = p y.toAmbient) :
    p (transport O L s x.toAmbient) = p x.toAmbient ∧ ∀ v ∈ verticalSpace σ.M x,
      p (fderiv ℝ (transport O L s) x.toAmbient (v.1, v.2, 0)) = p (v.1, v.2, 0) := by
  obtain ⟨G, hG, hGe⟩ := h.exists_contDiff hx s
  have hd : DifferentiableAt ℝ (transport O L s) x.toAmbient :=
    (hG.differentiable (by simp) _).congr_of_eventuallyEq hGe
  have hd' := (p.hasFDerivAt.comp _ hd.hasFDerivAt).sub p.hasFDerivAt
  obtain ⟨h₃, h₄⟩ := σ.eq_zero_of_interval (h.a_eq i j) (h.b_eq i j) hx h₁ h₂
    hd'.differentiableAt fun y hy h₃ h₄ => sub_eq_zero.2 (hp y hy h₃ h₄)
  refine ⟨sub_eq_zero.1 h₃, fun v hv => sub_eq_zero.1 ?_⟩
  have h₅ := h₄ _ (mem_tangentSpace_iff.1 hv)
  rwa [hd'.fderiv] at h₅

/-- Over the intervals transport keeps the heights of points and vectors. -/
theorem movePoint_height (h : IsLevelConnection σ A B O L) (hx : x ∈ σ.M) {i : Fin d}
    {j : Fin (k i + 1)} (h₁ : A i j ≤ x.2.1 i) (h₂ : x.2.1 i ≤ B i j) (s : ExtSimplex l) {b : Fin d}
    (hb : i ≤ b) : (movePoint O L s x).2.1 b = x.2.1 b ∧
      ∀ v ∈ verticalSpace σ.M x, (moveVector O L s x v).2 b = v.2 b :=
  h.apply_eq hx h₁ h₂ ((ContinuousLinearMap.proj b).comp ((ContinuousLinearMap.fst ℝ _ _).comp
    (ContinuousLinearMap.snd ℝ _ _))) fun _ hy h₃ h₄ => h.height_eq_of_lt hy h₃ h₄ s hb

/-- Transport keeps the part of the family below an interval. -/
theorem movePoint_lt (h : IsLevelConnection σ A B O L) (hx : x ∈ σ.M) {i : Fin d}
    {j : Fin (k i + 1)} (h₁ : x.2.1 i < A i j) (s : ExtSimplex l) :
    (movePoint O L s x).2.1 i < A i j := by
  by_contra! h₂
  have hAB : A i j < B i j := h.a_eq i j s ▸ h.b_eq i j s ▸ (σ.I i).lt j s
  have h₃ : max (A i j) (min (B i j) ((movePoint O L s x).2.1 i)) = A i j :=
    (h.movePoint_clamp hx s i j).trans (max_eq_left ((min_le_right _ _).trans h₁.le))
  have h₄ : (movePoint O L s x).2.1 i ≤ A i j := by
    rcases min_choice (B i j) ((movePoint O L s x).2.1 i) with h₅ | h₅
    · rw [h₅] at h₃
      exact absurd (max_eq_left_iff.1 h₃) (not_le.2 hAB)
    · rw [h₅] at h₃
      exact max_eq_left_iff.1 h₃
  have h₅ := (h.movePoint_height (h.movePoint_mem hx s) h₂ (h₄.trans hAB.le) x.2.2 le_rfl).1
  rw [h.movePoint_movePoint hx] at h₅
  exact absurd (h₅.symm ▸ h₂ : A i j ≤ x.2.1 i) (not_le.2 h₁)

/-- Transport keeps the part of the family above an interval. -/
theorem lt_movePoint (h : IsLevelConnection σ A B O L) (hx : x ∈ σ.M) {i : Fin d}
    {j : Fin (k i + 1)} (h₁ : B i j < x.2.1 i) (s : ExtSimplex l) :
    B i j < (movePoint O L s x).2.1 i := by
  by_contra! h₂
  have hAB : A i j < B i j := h.a_eq i j s ▸ h.b_eq i j s ▸ (σ.I i).lt j s
  have h₃ := h.movePoint_clamp hx s i j
  rw [min_eq_left h₁.le, max_eq_right hAB.le, min_eq_right h₂] at h₃
  have h₄ : (movePoint O L s x).2.1 i = B i j := by
    rcases max_choice (A i j) ((movePoint O L s x).2.1 i) with h₅ | h₅
    · exact absurd (h₅.symm.trans h₃) hAB.ne
    · exact h₅.symm.trans h₃
  have h₅ := (h.movePoint_height (h.movePoint_mem hx s) (hAB.le.trans_eq h₄.symm) h₂ x.2.2 le_rfl).1
  rw [h.movePoint_movePoint hx] at h₅
  exact absurd (h₅.trans h₄) h₁.ne'

/-- Transport to the member in which a point lies does nothing. -/
theorem movePoint_self (h : IsLevelConnection σ A B O L) (hx : x ∈ σ.M) :
    movePoint O L x.2.2 x = x ∧
      ∀ v : (Fin r → ℝ) × (Fin d → ℝ), moveVector O L x.2.2 x v = v := by
  have hxO := h.subset ⟨x, hx, rfl⟩
  have h₀ : ∀ e ∈ O, LineTransport.endPoint O L e 0 = e := fun e he =>
    LineTransport.endPoint_zero h.isOpen h.contDiffOn he
  obtain ⟨G, hG, hGe⟩ := h.exists_endPoint_eq hx x.2.2
  refine ⟨Total.toAmbient_injective ((h.toAmbient_movePoint hx x.2.2).trans
    ((congrArg (LineTransport.endPoint O L x.toAmbient) (sub_self _)).trans (h₀ _ hxO))),
    fun v => ?_⟩
  have h₁ := fderiv_transport_eq hG hGe v
  rw [sub_self] at hGe h₁
  -- the derivative in the first variable is the identity
  have hd := (hG.differentiable (by simp) (x.toAmbient, 0)).hasFDerivAt.comp x.toAmbient
    ((hasFDerivAt_id (𝕜 := ℝ) x.toAmbient).prodMk (hasFDerivAt_const (0 : Fin (l + 1) → ℝ) _))
  have he : (G ∘ fun e => (id e, (0 : Fin (l + 1) → ℝ))) =ᶠ[𝓝 x.toAmbient] id := by
    have hc : Continuous fun e : Ambient r d l => (e, (0 : Fin (l + 1) → ℝ)) := by fun_prop
    filter_upwards [(hc.tendsto x.toAmbient).eventually hGe, h.isOpen.mem_nhds hxO] with e he heO
    exact he.symm.trans (h₀ e heO)
  have h₂ := h₁.trans (congrArg (fun f => f (v.1, v.2, 0))
    (hd.unique ((hasFDerivAt_id x.toAmbient).congr_of_eventuallyEq he)))
  exact congrArg (fun e : Ambient r d l => (e.1, e.2.1)) h₂

/-- Transport leaves the parts of the family over intervals in place that do not depend on the
parameter. -/
theorem movePoint_of_const (h : IsLevelConnection σ A B O L) {i : Fin d} {j : Fin (k i + 1)}
    (hM : ∀ x ∈ σ.M, A i j ≤ x.2.1 i → x.2.1 i ≤ B i j → ∀ s, (x.1, x.2.1, s) ∈ σ.M)
    (hx : x ∈ σ.M) (h₁ : A i j ≤ x.2.1 i) (h₂ : x.2.1 i ≤ B i j) (s : ExtSimplex l) :
    movePoint O L s x = (x.1, x.2.1, s) ∧
      ∀ v ∈ verticalSpace σ.M x, moveVector O L s x v = v := by
  have key : ∀ y ∈ σ.M, A i j ≤ y.2.1 i → y.2.1 i ≤ B i j →
      transport O L s y.toAmbient = (y.1, y.2.1, s.1) := by
    intro y hy h₃ h₄
    have hv := sub_mem_simplexDirection s y.2.2
    let γ : ℝ → Ambient r d l := fun τ => (y.1, y.2.1, y.2.2.1 + τ • (s.1 - y.2.2.1))
    have hγM : ∀ τ, γ τ ∈ Total.toAmbient '' σ.M := fun τ =>
      ⟨_, hM y hy h₃ h₄ ⟨y.2.2.1 + τ • (s.1 - y.2.2.1), by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, s.2, y.2.2.2]⟩, rfl⟩
    have hγ : ∀ τ, HasDerivAt γ (0, 0, s.1 - y.2.2.1) τ := fun τ =>
      (hasDerivAt_const τ y.1).prodMk ((hasDerivAt_const τ y.2.1).prodMk
        ((((hasDerivAt_id τ).smul_const (s.1 - y.2.2.1)).const_add y.2.2.1).congr_deriv
          (one_smul ℝ _)))
    have hc : LineTransport.IsCurve O L (s.1 - y.2.2.1) γ := fun τ _ => by
      refine ⟨h.subset (hγM τ), (hγ τ).congr_deriv (h.horizontal _ (hγM τ) _ hv ?_).symm⟩
      intro c F hF
      refine hF.fderiv_velocity_eq_zero (γ := fun t => γ (t + τ)) ?_ (congrArg γ (zero_add τ))
        (Eventually.of_forall fun t => hγM _)
      exact HasDerivAt.comp_add_const 0 τ ((zero_add τ).symm ▸ hγ τ)
    refine (LineTransport.endPoint_eq h.isOpen h.contDiffOn hc ?_).trans ?_
    · simp only [γ, zero_smul, add_zero]
      rfl
    · simp only [γ, one_smul, add_sub_cancel]
  refine ⟨congrArg (fun e : Ambient r d l => ((e.1, e.2.1, s) : Total r d l)) (key x hx h₁ h₂),
    fun v hv => Prod.ext (funext fun c => ?_) (funext fun b => ?_)⟩
  · exact (h.apply_eq hx h₁ h₂ ((ContinuousLinearMap.proj c).comp (ContinuousLinearMap.fst ℝ _ _))
      fun y hy h₃ h₄ => congrArg (fun e : Ambient r d l => e.1 c) (key y hy h₃.le h₄.le)).2 v hv
  · exact (h.apply_eq hx h₁ h₂ ((ContinuousLinearMap.proj b).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
      fun y hy h₃ h₄ => congrArg (fun e : Ambient r d l => e.2.1 b) (key y hy h₃.le h₄.le)).2 v hv

/-- Transport and its derivative along the members depend continuously on the member. -/
theorem continuous_movePoint (h : IsLevelConnection σ A B O L) (hx : x ∈ σ.M)
    (v : (Fin r → ℝ) × (Fin d → ℝ)) : Continuous fun s : ExtSimplex l =>
      (movePoint O L s x, moveVector O L s x v) := by
  have hc : Continuous fun s : ExtSimplex l =>
      (transport O L s x.toAmbient, fderiv ℝ (transport O L s) x.toAmbient (v.1, v.2, 0)) := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    obtain ⟨G, hG, hGe⟩ := h.exists_endPoint_eq hx s
    have hc : Continuous fun s : ExtSimplex l => (x.toAmbient, s.1 - x.2.2.1) := by fun_prop
    have hG' : ContinuousAt (fun s : ExtSimplex l => (G (x.toAmbient, s.1 - x.2.2.1),
        fderiv ℝ G (x.toAmbient, s.1 - x.2.2.1) ((v.1, v.2, 0), 0))) s :=
      ((hG.continuous.comp hc).prodMk (((hG.continuous_fderiv (by simp)).comp hc).clm_apply
        continuous_const)).continuousAt
    refine hG'.congr ?_
    filter_upwards [hc.continuousAt.eventually hGe.eventually_nhds] with t ht
    exact Prod.ext ht.self_of_nhds.symm (fderiv_transport_eq hG ht v).symm
  have h₁ := continuous_fst.comp hc
  have h₂ := continuous_snd.comp hc
  exact ((continuous_fst.comp h₁).prodMk ((continuous_fst.comp (continuous_snd.comp h₁)).prodMk
    continuous_id)).prodMk ((continuous_fst.comp h₂).prodMk
      (continuous_fst.comp (continuous_snd.comp h₂)))

end IsLevelConnection

end HigherBord
