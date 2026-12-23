/-
The signature of a symmetric bilinear form on a subspace.
-/
import Canon.Lemmas.Inertia.CommonPullback
import Canon.Lemmas.LinearAlgebra.LagrangianSignature
import Mathlib.Data.Sign.Basic

/-!
# The signature of a symmetric form on a subspace

* `LinearMap.BilinForm.signatureOn B A`: positive minus negative squares of `B` on `A`.
* `LinearMap.BilinForm.signatureOn_eq_of_pullback`: subspaces with a common pull-back.
* `LinearMap.BilinForm.signatureOn_smul_of_pos`: positive multiples.
* `LinearMap.BilinForm.signatureOn_sup`: additivity on orthogonal subspaces.
* `LinearMap.BilinForm.signatureOn_eq_top`: a subspace which contains its orthogonal carries the
  whole signature.
* `LinearMap.BilinForm.signatureOn_eq_zero_of_antiIsometry`: a symmetry which changes the sign of
  the form forces signature zero.
-/

open QuadraticMap Module

noncomputable section

namespace LinearMap.BilinForm

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {H H' : Type*} [AddCommGroup H] [Module 𝕜 H] [AddCommGroup H'] [Module 𝕜 H']

/-- The number of positive squares minus that of negative squares of `B` on the subspace `A`. -/
def signatureOn (B : LinearMap.BilinForm 𝕜 H) (A : Submodule 𝕜 H) : ℤ :=
  (sigPos (B.toQuadraticMap.restrict A) : ℤ) - sigNeg (B.toQuadraticMap.restrict A)

omit [IsStrictOrderedRing 𝕜] in
/-- Two subspaces onto which one space maps surjectively with the same values of the forms have
the same signature. -/
theorem signatureOn_eq_of_pullback [FiniteDimensional 𝕜 H] [FiniteDimensional 𝕜 H']
    {M : Type*} [AddCommGroup M] [Module 𝕜 M] (B : LinearMap.BilinForm 𝕜 H)
    (B' : LinearMap.BilinForm 𝕜 H') {A : Submodule 𝕜 H} {A' : Submodule 𝕜 H'}
    {p : M →ₗ[𝕜] H} {p' : M →ₗ[𝕜] H'} (hp : LinearMap.range p = A)
    (hp' : LinearMap.range p' = A') (h : ∀ x, B (p x) (p x) = B' (p' x) (p' x)) :
    B.signatureOn A = B'.signatureOn A' := by
  subst hp hp'
  have hcomp : (B.toQuadraticMap.restrict (LinearMap.range p)).comp p.rangeRestrict =
      (B'.toQuadraticMap.restrict (LinearMap.range p')).comp p'.rangeRestrict := by
    ext x
    exact h x
  have hs := p.surjective_rangeRestrict
  have hs' := p'.surjective_rangeRestrict
  rw [signatureOn, signatureOn, QuadraticForm.sigPos_eq_of_comp_eq hs hs' hcomp,
    QuadraticForm.sigNeg_eq_of_comp_eq hs hs' hcomp]

omit [IsStrictOrderedRing 𝕜] in
/-- The signature of the negative form. -/
theorem signatureOn_neg (B : LinearMap.BilinForm 𝕜 H) (A : Submodule 𝕜 H) :
    (-B).signatureOn A = -B.signatureOn A := by
  have h : (-B).toQuadraticMap.restrict A = -(B.toQuadraticMap.restrict A) := by
    ext x
    simp
  rw [signatureOn, signatureOn, h, sigPos_neg, sigNeg_neg, neg_sub]

omit [IsStrictOrderedRing 𝕜] in
/-- The number of positive squares only depends on where the form is positive. -/
theorem sigPos_eq_of_forall_pos_iff [FiniteDimensional 𝕜 H] {Q Q' : QuadraticForm 𝕜 H}
    (h : ∀ x, 0 < Q x ↔ 0 < Q' x) : sigPos Q = sigPos Q' := by
  refine (sigPos_isGreatest Q).unique ?_
  have hiff : ∀ V : Submodule 𝕜 H, (Q.restrict V).PosDef ↔ (Q'.restrict V).PosDef := fun V =>
    forall_congr' fun x => imp_congr_right fun _ => h x
  simp only [hiff]
  exact sigPos_isGreatest Q'

/-- A positive multiple of a form has the same signature. -/
theorem signatureOn_smul_of_pos [FiniteDimensional 𝕜 H] (B : LinearMap.BilinForm 𝕜 H)
    (A : Submodule 𝕜 H) {c : 𝕜} (hc : 0 < c) : (c • B).signatureOn A = B.signatureOn A := by
  have h : ∀ x : A, (c • B).toQuadraticMap.restrict A x = c * B.toQuadraticMap.restrict A x :=
    fun x => rfl
  rw [signatureOn, signatureOn,
    sigPos_eq_of_forall_pos_iff (Q' := B.toQuadraticMap.restrict A) fun x => by
      rw [h, mul_pos_iff_of_pos_left hc],
    ← sigPos_neg, ← sigPos_neg (Q := B.toQuadraticMap.restrict A),
    sigPos_eq_of_forall_pos_iff (Q := -(c • B).toQuadraticMap.restrict A)
      (Q' := -B.toQuadraticMap.restrict A) fun x => by
      rw [_root_.neg_apply, _root_.neg_apply, h, ← mul_neg, mul_pos_iff_of_pos_left hc]]

omit [IsStrictOrderedRing 𝕜] in
/-- The signature on the zero subspace is zero. -/
theorem signatureOn_bot (B : LinearMap.BilinForm 𝕜 H) : B.signatureOn ⊥ = 0 := by
  have h : ∀ Q : QuadraticForm 𝕜 (⊥ : Submodule 𝕜 H), sigPos Q = 0 := fun Q =>
    Nat.le_zero.1 ((sigPos_le_finrank Q).trans (finrank_bot 𝕜 H).le)
  rw [signatureOn, h, ← sigPos_neg, h]
  simp

/-- The signature is additive on orthogonal subspaces. -/
theorem signatureOn_sup [FiniteDimensional 𝕜 H] {B : LinearMap.BilinForm 𝕜 H} (hB : B.IsSymm)
    {A A' : Submodule 𝕜 H} (h : ∀ x ∈ A, ∀ y ∈ A', B x y = 0) :
    B.signatureOn (A ⊔ A') = B.signatureOn A + B.signatureOn A' := by
  obtain ⟨hp, hn⟩ := sigPos_restrict_sup B hB A A' h
  rw [signatureOn, signatureOn, signatureOn, hp, hn]
  push_cast
  ring

omit [IsStrictOrderedRing 𝕜] in
/-- An automorphism of a subspace which reverses the sign of the form forces signature zero. -/
theorem signatureOn_eq_zero_of_antiIsometry [FiniteDimensional 𝕜 H] (B : LinearMap.BilinForm 𝕜 H)
    {A : Submodule 𝕜 H} (r : H →ₗ[𝕜] H) (hr : A.map r = A)
    (h : ∀ x ∈ A, B (r x) (r x) = -B x x) : B.signatureOn A = 0 := by
  have h1 := signatureOn_eq_of_pullback B (-B) (p := r.comp A.subtype) (p' := A.subtype)
    (A := A) (A' := A) (by rw [LinearMap.range_comp, A.range_subtype, hr]) A.range_subtype
    fun x => by simpa using h x x.2
  rw [signatureOn_neg] at h1
  linarith

/-- A subspace of a nondegenerate form which contains its orthogonal carries the whole
signature. -/
theorem signatureOn_eq_top [FiniteDimensional 𝕜 H] {B : LinearMap.BilinForm 𝕜 H} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) {A : Submodule 𝕜 H} (hA : B.orthogonal A ≤ A) :
    B.signatureOn A = B.signatureOn ⊤ := by
  -- on two copies of the space with opposite forms the diagonal is Lagrangian
  let P : LinearMap.BilinForm 𝕜 (H × H) :=
    B.compl₁₂ (LinearMap.fst 𝕜 H H) (LinearMap.fst 𝕜 H H) -
      B.compl₁₂ (LinearMap.snd 𝕜 H H) (LinearMap.snd 𝕜 H H)
  have hPa : ∀ x y, P x y = B x.1 y.1 - B x.2 y.2 := fun x y => rfl
  have hP : P.IsSymm := ⟨fun x y => by rw [hPa, hPa, hB.eq, hB.eq x.2]⟩
  have hPnd : P.Nondegenerate :=
    (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hP.isRefl).2 fun x hx => by
      refine Prod.ext (hnd.1 x.1 fun y => ?_) (hnd.1 x.2 fun y => ?_)
      · simpa [hPa] using hx (y, 0)
      · simpa [hPa] using hx (0, y)
  let L : Submodule 𝕜 (H × H) := LinearMap.eqLocus (LinearMap.fst 𝕜 H H) (LinearMap.snd 𝕜 H H)
  have hL : P.orthogonal L = L := by
    refine le_antisymm (fun x hx => ?_) fun x (hx : x.1 = x.2) y (hy : y.1 = y.2) => ?_
    · show x.1 = x.2
      refine sub_eq_zero.1 (hnd.1 _ fun y => ?_)
      have h0 : B y x.1 - B y x.2 = 0 := hx (y, y) rfl
      rw [map_sub, LinearMap.sub_apply, hB.eq, hB.eq x.2]
      exact h0
    · rw [hPa, hx, hy, sub_self]
  let A' : Submodule 𝕜 (H × H) := A.prod ⊤
  have hA' : P.orthogonal A' ≤ A' := fun x hx => by
    refine ⟨hA fun a ha => ?_, Submodule.mem_top⟩
    simpa [hPa] using hx (a, 0) ⟨ha, Submodule.mem_top⟩
  have h0 := sigPos_eq_sigNeg_restrict P hP hPnd L A' hL hA'
  have hsplit : A' = A.map (LinearMap.inl 𝕜 H H) ⊔
      (⊤ : Submodule 𝕜 H).map (LinearMap.inr 𝕜 H H) := by
    rw [Submodule.map_inl, Submodule.map_inr, Submodule.prod_sup_prod, sup_bot_eq, bot_sup_eq]
  have horth : ∀ x ∈ A.map (LinearMap.inl 𝕜 H H),
      ∀ y ∈ (⊤ : Submodule 𝕜 H).map (LinearMap.inr 𝕜 H H), P x y = 0 := by
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
    simp [hPa]
  have h1 : P.signatureOn (A.map (LinearMap.inl 𝕜 H H)) = B.signatureOn A :=
    signatureOn_eq_of_pullback P B (p := (LinearMap.inl 𝕜 H H).comp A.subtype) (p' := A.subtype)
      (by rw [LinearMap.range_comp, A.range_subtype]) A.range_subtype fun x => by simp [hPa]
  have h2 : P.signatureOn ((⊤ : Submodule 𝕜 H).map (LinearMap.inr 𝕜 H H)) =
      (-B).signatureOn ⊤ :=
    signatureOn_eq_of_pullback P (-B) (p := LinearMap.inr 𝕜 H H) (p' := LinearMap.id)
      (LinearMap.range_eq_map _) LinearMap.range_id fun x => by simp [hPa]
  have h3 : P.signatureOn A' = 0 := by
    rw [signatureOn, h0, sub_self]
  rw [hsplit, signatureOn_sup hP horth, h1, h2, signatureOn_neg] at h3
  linarith

/-- The signature is the sum of the signs on an orthogonal spanning family. -/
theorem signatureOn_eq_sum_sign_of_span [FiniteDimensional 𝕜 H] (B : LinearMap.BilinForm 𝕜 H)
    (A : Submodule 𝕜 H) {ι : Type*} [Fintype ι] (e : ι → A)
    (he : ∀ i j, i ≠ j → polar (B.toQuadraticMap.restrict A) (e i) (e j) = 0)
    (hspan : ∀ x, ∃ c : ι → 𝕜, x - ∑ i, c i • e i ∈ (B.toQuadraticMap.restrict A).radical) :
    B.signatureOn A =
      ∑ i, ((SignType.sign (B.toQuadraticMap.restrict A (e i)) : SignType) : ℤ) := by
  classical
  rw [signatureOn, QuadraticForm.sigPos_eq_card_of_span e he hspan,
    QuadraticForm.sigNeg_eq_card_of_span e he hspan, Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize B.toQuadraticMap.restrict A (e i) = q
  rcases lt_trichotomy q 0 with h | rfl | h
  · rw [sign_neg h, if_neg h.not_gt, if_pos h]; rfl
  · rw [sign_zero, if_neg (lt_irrefl _)]; rfl
  · rw [sign_pos h, if_pos h, if_neg h.not_gt]; rfl

/-- The signature is the sum of the signs on a family spanning the subspace, orthogonal for the
form. -/
theorem signatureOn_eq_sum_sign [FiniteDimensional 𝕜 H] (B : LinearMap.BilinForm 𝕜 H)
    (hB : B.IsSymm) {A : Submodule 𝕜 H} {ι : Type*} [Fintype ι] (e : ι → A)
    (he : ∀ i j, i ≠ j → B (e i : H) (e j) = 0)
    (hspan : ∀ x, ∃ c : ι → 𝕜, ∑ i, c i • e i = x) :
    B.signatureOn A = ∑ i, ((SignType.sign (B (e i : H) (e i)) : SignType) : ℤ) := by
  refine signatureOn_eq_sum_sign_of_span B A e (fun i j hij => ?_) fun x => ?_
  · show B ((e i : H) + e j) ((e i : H) + e j) - B (e i : H) (e i) - B (e j : H) (e j) = 0
    simp [he i j hij, hB.eq (e j : H) (e i : H)]
  · obtain ⟨c, hc⟩ := hspan x
    exact ⟨c, by rw [hc, sub_self]; exact Submodule.zero_mem _⟩

end LinearMap.BilinForm
