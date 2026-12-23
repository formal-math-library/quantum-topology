/-
Tests for the Möbius representation on the vacuum sector.
-/
import Canon.FieldTheoryResults.ConformalNets.QuarterRotation.Moebius
import Canon.ConformalNet.Trivial
import Canon.Lemmas.FurtherNotions.ConformalNets.PairCircle
import Canon.Lemmas.FurtherNotions.FockNet.Noncentral
import Canon.Lemmas.FurtherNotions.FockNet.Net
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Moebius.Representation

/-!
# Tests for the Möbius representation on the vacuum sector

* The group contains the rotations and acts simply transitively on the triples of points of the
  circle in cyclic order.
* The upper half circle acts from the left and the lower half from the right. An interval placed on
  the circle has one action at most, which turns do not change.
* A conformal net has exactly one Möbius representation. It moves the actions of all intervals that
  are shorter than the circle, is natural in isomorphisms of nets, and acts by the canonical unitary
  of the standard form on what keeps the upper half. The modular conjugation acts as the reflection
  that exchanges the halves.
* It is strongly continuous. For conformal nets this follows from the law for the intervals.
* A vacuum vector makes the full turn trivial: then the Möbius group itself is represented.
* The representation is trivial for the trivial net and not trivial for the Fock net. The net of
  one-sided points has none: there the transformations move an orthonormal basis.
-/

noncomputable section

namespace FieldTheoryResults.ConformalNets.MoebiusTests

open ConformalNet VonNeumannAlgebra
open scoped ComplexConjugate Real

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {B : Net} {K : Interval} {T : StandardForm (B.alg upperHalf).alg}

/-! ### The group -/

/-- Rotations are Möbius transformations. -/
theorem rotation_mem (s : ℝ) : OrderIso.addRight s ∈ moebiusCover := addRight_mem_moebiusCover s

/-- Two numbers are the same point of the circle when they differ by turns. -/
theorem circleExp_eq_iff {s t : ℝ} :
    Circle.exp (π / 2 * s) = Circle.exp (π / 2 * t) ↔ ∃ n : ℤ, s = t + 4 * n := by
  rw [Circle.exp_eq_exp]
  constructor
  · rintro ⟨n, h⟩
    refine ⟨n, ?_⟩
    have := Real.pi_pos
    field_simp at h
    linarith
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩

/-- A Möbius transformation with three fixed points is the identity. -/
theorem eq_one_of_fixed {g : ℝ ≃o ℝ} (hg : g ∈ moebiusCover) {r s t : ℝ} (hrs : r < s)
    (hst : s < t) (htr : t < r + 4) (hr : g r = r) (hs : g s = s) (ht : g t = t) : g = 1 := by
  obtain ⟨a, b, hab, h⟩ := hg
  have hne : ∀ {x y : ℝ}, x < y → y < x + 4 →
      (Circle.exp (π / 2 * y) : ℂ) - Circle.exp (π / 2 * x) ≠ 0 := fun {x y} h₁ h₂ h₃ => by
    obtain ⟨n, hn⟩ := circleExp_eq_iff.1 (Subtype.ext (sub_eq_zero.1 h₃))
    have h₄ : (0 : ℝ) < n := by linarith
    have h₅ : (n : ℝ) < 1 := by linarith
    norm_cast at h₄ h₅
    omega
  have e₁ := h r
  have e₂ := h s
  have e₃ := h t
  rw [hr] at e₁
  rw [hs] at e₂
  rw [ht] at e₃
  set x := (Circle.exp (π / 2 * r) : ℂ)
  set y := (Circle.exp (π / 2 * s) : ℂ)
  set z := (Circle.exp (π / 2 * t) : ℂ)
  have h₁ : conj b * (y + x) + (conj a - a) = 0 :=
    mul_left_cancel₀ (hne hrs (by linarith)) (by linear_combination e₂ - e₁)
  have h₂ : conj b * (z + x) + (conj a - a) = 0 :=
    mul_left_cancel₀ (hne (hrs.trans hst) htr) (by linear_combination e₃ - e₁)
  have h₃ : conj b = 0 := mul_left_cancel₀ (hne hst (by linarith)) (by linear_combination h₂ - h₁)
  have h₄ : b = 0 := by simpa using congrArg conj h₃
  have h₅ : conj a = a := by linear_combination h₁ - (y + x) * h₃
  have ha : a ≠ 0 := fun ha => by simp [ha, h₄] at hab
  have key : ∀ u, ∃ n : ℤ, g u = u + 4 * n := fun u => by
    refine circleExp_eq_iff.1 (Subtype.ext (mul_right_cancel₀ ha ?_))
    have := h u
    rw [h₃, h₅, h₄] at this
    linear_combination this
  choose n hn using key
  have hc : Continuous fun u => (n u : ℝ) := by
    have : (fun u => (n u : ℝ)) = fun u => (g u - u) / 4 := funext fun u => by rw [hn]; ring
    rw [this]
    exact (g.continuous.sub continuous_id).div_const 4
  have hc' : Continuous n := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 hc
  have h0 : n r = 0 := by
    have := hn r
    rw [hr] at this
    exact_mod_cast (by linarith : (n r : ℝ) = 0)
  refine RelIso.ext fun u => ?_
  rw [hn, (PreconnectedSpace.constant inferInstance hc' : n u = n r), h0]
  simp

/-- The determinant of the vectors of two points. -/
theorem lineCos_mul_lineSin_sub (s t : ℝ) :
    lineCos s * lineSin t - lineSin s * lineCos t = Real.sin (π / 4 * (t - s)) := by
  rw [show π / 4 * (t - s) = π / 4 * (t + 1) - π / 4 * (s + 1) by ring, Real.sin_sub]
  simp only [lineCos, lineSin]
  ring

/-- It is positive for points in order. -/
theorem sin_pos {s t : ℝ} (h : s < t) (h' : t < s + 4) : 0 < Real.sin (π / 4 * (t - s)) := by
  have := Real.pi_pos
  exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)

/-- **The Möbius transformations act simply transitively on the triples of points in cyclic
order.** -/
theorem existsUnique_apply_eq {r s t r' s' t' : ℝ} (hrs : r < s) (hst : s < t) (htr : t < r + 4)
    (hrs' : r' < s') (hst' : s' < t') (htr' : t' < r' + 4) :
    ∃! g : moebiusCover, g.1 r = r' ∧ g.1 s = s' ∧ g.1 t = t' := by
  refine existsUnique_of_exists_of_unique ?_ fun g h ⟨g₁, g₂, g₃⟩ ⟨h₁, h₂, h₃⟩ => ?_
  · have d₁ := lineCos_mul_lineSin_sub r s
    have d₂ := lineCos_mul_lineSin_sub s t
    have d₃ := lineCos_mul_lineSin_sub r t
    have d₁' := lineCos_mul_lineSin_sub r' s'
    have d₂' := lineCos_mul_lineSin_sub s' t'
    have d₃' := lineCos_mul_lineSin_sub r' t'
    have p₁ := sin_pos hrs (by linarith)
    have p₂ := sin_pos hst (by linarith)
    have p₃ := sin_pos (hrs.trans hst) htr
    have p₁' := sin_pos hrs' (by linarith)
    have p₂' := sin_pos hst' (by linarith)
    have p₃' := sin_pos (hrs'.trans hst') htr'
    generalize Real.sin (π / 4 * (s - r)) = q at *
    generalize Real.sin (π / 4 * (t - s)) = p at *
    generalize Real.sin (π / 4 * (t - r)) = m at *
    generalize Real.sin (π / 4 * (s' - r')) = q' at *
    generalize Real.sin (π / 4 * (t' - s')) = p' at *
    generalize Real.sin (π / 4 * (t' - r')) = m' at *
    -- the matrix that carries the vectors of the one triple to multiples of those of the other
    have hdet : 0 < (q * p' * lineCos r' * lineSin t - p * q' * lineCos t' * lineSin r) *
        (p * q' * lineSin t' * lineCos r - q * p' * lineSin r' * lineCos t) -
        (p * q' * lineCos t' * lineCos r - q * p' * lineCos r' * lineCos t) *
        (q * p' * lineSin r' * lineSin t - p * q' * lineSin t' * lineSin r) := by
      refine lt_of_lt_of_eq (show 0 < q * p' * (p * q') * m * m' by positivity) ?_
      rw [← d₃, ← d₃']
      ring
    obtain ⟨g, hg⟩ := exists_isMoebiusLift hdet
    have key : ∀ {x x' c : ℝ}, 0 < c →
        (q * p' * lineCos r' * lineSin t - p * q' * lineCos t' * lineSin r) * lineCos x +
          (p * q' * lineCos t' * lineCos r - q * p' * lineCos r' * lineCos t) * lineSin x =
            c * lineCos x' →
        (q * p' * lineSin r' * lineSin t - p * q' * lineSin t' * lineSin r) * lineCos x +
          (p * q' * lineSin t' * lineCos r - q * p' * lineSin r' * lineCos t) * lineSin x =
            c * lineSin x' → ∃ k : ℤ, g x - x' = 8 * k := fun {x x' c} hc e₁ e₂ => by
      obtain ⟨ρ, hρ, h₁, h₂⟩ := hg.exists_scale x
      exact exists_sub_eq hρ hc (h₁.symm.trans e₁) (h₂.symm.trans e₂)
    obtain ⟨k, hk⟩ := key (x := r) (x' := r') (c := q * p' * m) (by positivity)
      (by rw [← d₃]; ring) (by rw [← d₃]; ring)
    obtain ⟨k₂, hk₂⟩ := key (x := s) (x' := s') (c := p * q * m') (by positivity)
      (by rw [← d₁, ← d₂, ← d₁', ← d₂', ← d₃']; ring)
      (by rw [← d₁, ← d₂, ← d₁', ← d₂', ← d₃']; ring)
    obtain ⟨k₃, hk₃⟩ := key (x := t) (x' := t') (c := p * q' * m) (by positivity)
      (by rw [← d₃]; ring) (by rw [← d₃]; ring)
    have hd := hg.isCircleDiffeo
    have l₁ := hd.strictMono hrs
    have l₂ := hd.strictMono hst
    have l₃ := (hd.strictMono htr).trans_eq (hd.map_add_four r)
    have hk₂' : k₂ = k := by
      have l₁ : (k₂ : ℝ) < k + 1 := by linarith
      have l₂ : (k : ℝ) < k₂ + 1 := by linarith
      norm_cast at l₁ l₂
      omega
    have hk₃' : k₃ = k := by
      have l₁ : (k₃ : ℝ) < k + 1 := by linarith
      have l₂ : (k : ℝ) < k₃ + 1 := by linarith
      norm_cast at l₁ l₂
      omega
    subst hk₂' hk₃'
    obtain ⟨σ, hσ⟩ := (hg.add_eight (-k₃)).exists_eq hdet
    refine ⟨σ, ?_, ?_, ?_⟩
    all_goals
      rw [hσ]
      push_cast
      linarith
  · have := eq_one_of_fixed (g := (h⁻¹ * g).1) (h⁻¹ * g).2 hrs hst htr ?_ ?_ ?_
    · exact (inv_mul_eq_one.1 (Subtype.ext this)).symm
    all_goals
      refine h.1.injective ((h.1.apply_symm_apply _).trans ?_)
      first | exact g₁.trans h₁.symm | exact g₂.trans h₂.symm | exact g₃.trans h₃.symm

/-! ### The action of an interval -/

/-- **The upper half circle acts from the left.** -/
theorem isArcAction_upperHalf (x : (B.alg upperHalf).Elements) : IsArcAction T id x (T.rep x) :=
  ⟨Interval.Emb.id _, 0, .inl ⟨fun t => by simp [Interval.Emb.id], by rw [B.map_id]⟩⟩

/-- **The lower half circle acts from the right,** through the reflection that exchanges the
halves. -/
theorem isArcAction_lowerHalf (x : (B.alg upperHalf).Elements)
    (r : Interval.Emb upperHalf upperHalf) (hr : ∀ t, (r t : ℝ) = -t) :
    IsArcAction T (fun t => t + 2) x (T.right (B.map r x)).unop :=
  ⟨r, 0, .inr ⟨fun t => by rw [hr]; push_cast; ring, rfl⟩⟩

/-- **A turn does not change the action.** -/
theorem isArcAction_add_four {f : ℝ → ℝ} {x : (B.alg K).Elements} {a : T.space →L[ℂ] T.space} :
    IsArcAction T (fun t => f t + 4) x a ↔ IsArcAction T f x a := by
  constructor
  · rintro ⟨k, n, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩
    · exact ⟨k, n + 1, .inl ⟨fun t => by rw [hk]; push_cast; ring, rfl⟩⟩
    · exact ⟨k, n - 1, .inr ⟨fun t => by rw [hk]; push_cast; ring, rfl⟩⟩
  · rintro ⟨k, n, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩
    · exact ⟨k, n - 1, .inl ⟨fun t => by rw [hk]; push_cast; ring, rfl⟩⟩
    · exact ⟨k, n + 1, .inr ⟨fun t => by rw [hk]; push_cast; ring, rfl⟩⟩

/-- Two embeddings into the upper half do not add up to a reflection. -/
theorem not_forall_add_eq (k l : Interval.Emb K upperHalf) (n : ℤ) :
    ¬ ∀ t, (k t : ℝ) + l t = 2 + 4 * n := fun h => by
  have h₁ := h ⟨K.lo, K.lo_mem⟩
  have h₂ := h ⟨K.hi, K.hi_mem⟩
  obtain ⟨a₁, a₂⟩ := (k ⟨K.lo, K.lo_mem⟩).2
  obtain ⟨b₁, b₂⟩ := (l ⟨K.lo, K.lo_mem⟩).2
  obtain ⟨c₁, c₂⟩ := (k ⟨K.hi, K.hi_mem⟩).2
  obtain ⟨d₁, d₂⟩ := (l ⟨K.hi, K.hi_mem⟩).2
  simp only [upperHalf] at a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂
  have hk : (k ⟨K.lo, K.lo_mem⟩ : ℝ) ≠ k ⟨K.hi, K.hi_mem⟩ := by
    rcases k.isPreserving_or_strictAnti with hk | hk
    · exact (show (k ⟨K.lo, K.lo_mem⟩ : ℝ) < _ from hk (Interval.Emb.lo_lt_hi K)).ne
    · exact (show (k ⟨K.hi, K.hi_mem⟩ : ℝ) < _ from hk (Interval.Emb.lo_lt_hi K)).ne'
  have h₃ : (-2 : ℝ) < n := by linarith
  have h₄ : (n : ℝ) < 1 := by linarith
  norm_cast at h₃ h₄
  obtain rfl | rfl : n = 0 ∨ n = -1 := by omega
  all_goals exact hk (by push_cast at h₁ h₂; linarith)

/-- Embeddings into the upper half that differ by turns are equal. -/
theorem emb_eq {k l : Interval.Emb K upperHalf} {n : ℤ} (h : ∀ t, (k t : ℝ) = l t + 4 * n) :
    k = l := by
  have hn : n = 0 := by
    have h₁ := h ⟨K.lo, K.lo_mem⟩
    obtain ⟨a₁, a₂⟩ := (k ⟨K.lo, K.lo_mem⟩).2
    obtain ⟨b₁, b₂⟩ := (l ⟨K.lo, K.lo_mem⟩).2
    simp only [upperHalf] at a₁ a₂ b₁ b₂
    have h₃ : (-1 : ℝ) < n := by linarith
    have h₄ : (n : ℝ) < 1 := by linarith
    norm_cast at h₃ h₄
    omega
  exact Interval.Emb.ext (funext fun t => Subtype.ext (by simpa [hn] using h t))

/-- **An interval placed on the circle has one action at most.** -/
theorem isArcAction_unique {f : ℝ → ℝ} {x : (B.alg K).Elements} {a b : T.space →L[ℂ] T.space}
    (ha : IsArcAction T f x a) (hb : IsArcAction T f x b) : a = b := by
  obtain ⟨k, n, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩ := ha <;> obtain ⟨l, m, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩ := hb
  · rw [emb_eq (k := k) (l := l) (n := n - m) fun t => by rw [hk, hl]; push_cast; ring]
  · exact absurd (fun t => by rw [hk, hl]; push_cast; ring) (not_forall_add_eq k l (n + m))
  · exact absurd (fun t => by rw [hk, hl]; push_cast; ring) (not_forall_add_eq k l (n + m))
  · rw [emb_eq (k := k) (l := l) (n := n - m) fun t => by rw [hk, hl]; push_cast; ring]

/-! ### The representation -/

/-- **A conformal net has exactly one Möbius representation.** -/
theorem existsUnique_isMoebiusRepresentation (hB : B.IsConformal)
    (T : StandardForm (B.alg upperHalf).alg) : ∃! U, IsMoebiusRepresentation T U :=
  existsUnique_of_exists_of_unique (exists_isMoebiusRepresentation hB T)
    fun _ _ h h' => h.unique hB h'

/-- **It is strongly continuous.** -/
theorem tendsto_apply {U : moebiusCover →* (T.space ≃ₗᵢ[ℂ] T.space)}
    (h : IsMoebiusRepresentation T U) {ι : Type*} {l : Filter ι} {g : ι → moebiusCover}
    {g₀ : moebiusCover} (hg : ∀ t, Filter.Tendsto (fun i => (g i).1 t) l (nhds (g₀.1 t)))
    (v : T.space) : Filter.Tendsto (fun i => U (g i) v) l (nhds (U g₀ v)) := by
  let t : TopologicalSpace moebiusCover := .induced (fun g t => g.1 t) inferInstance
  refine ((h.1 v).tendsto g₀).comp ?_
  rw [nhds_induced, Filter.tendsto_comap_iff]
  exact tendsto_pi_nhds.2 hg

/-- **For a conformal net the law for the intervals is enough.** -/
theorem isMoebiusRepresentation_iff_of_isConformal (hB : B.IsConformal)
    {U : moebiusCover →* (T.space ≃ₗᵢ[ℂ] T.space)} : IsMoebiusRepresentation T U ↔
      ∀ (g : moebiusCover) {K : Interval} (x : (B.alg K).Elements) (a b : T.space →L[ℂ] T.space),
        IsArcAction T id x a → IsArcAction T g.1 x b → ∀ v, U g (a v) = b (U g v) :=
  ⟨fun h => h.2, isMoebiusRepresentation_of_apply hB⟩

/-- **It moves the actions of all intervals that are shorter than the circle**, on a vacuum
representation `C` of the circle. -/
theorem apply_act (hB : B.IsConformal) {C : Net.CircleRep B} {R : T.space ≃ₗᵢ[ℂ] C.space}
    (hR : IsVacuumCircle C T R) {U : moebiusCover →* (T.space ≃ₗᵢ[ℂ] T.space)}
    (h : IsMoebiusRepresentation T U) (g : moebiusCover) {J : Interval} (hJ : J.hi - J.lo < 4)
    (hK : K.hi - K.lo < 4) (k : Interval.Emb J K) (hk : ∀ t, (k t : ℝ) = g.1 t)
    (x : (B.alg J).Elements) (v : C.space) :
    R (U g (R.symm (C.act J hJ x v))) = C.act K hK (B.map k x) (R (U g (R.symm v))) :=
  DFunLike.congr_fun (implements_mul ((isMoebiusRepresentation_iff hB hR).1 h g) hJ hK k hk x) v

/-- **It acts by the canonical unitary on what keeps the upper half.** -/
theorem isCanonicalUnitary_apply (hB : B.IsConformal)
    {U : moebiusCover →* (T.space ≃ₗᵢ[ℂ] T.space)} (h : IsMoebiusRepresentation T U)
    {g : moebiusCover} (h₁ : g.1 (-1) = -1) (h₂ : g.1 1 = 1) {k : Interval.Emb upperHalf upperHalf}
    (hk : ∀ t, (k t : ℝ) = g.1 t) {σ : NormalStarAlgHom (B.alg upperHalf).alg (B.alg upperHalf).alg}
    (hσ : ∀ x, σ x = B.map k x) : IsCanonicalUnitary T T σ (U g) :=
  ⟨fun x v => h.2 g x _ _ (isArcAction_upperHalf x)
    ⟨k, 0, .inl ⟨fun t => by rw [hk]; simp, by rw [hσ]⟩⟩ v, h.mem_cone_iff hB h₁ h₂⟩

/-- **It is natural in isomorphisms of nets.** -/
theorem natural {A : Net} (hA : A.IsConformal) {S : StandardForm (A.alg upperHalf).alg}
    {U : moebiusCover →* (S.space ≃ₗᵢ[ℂ] S.space)} (h : IsMoebiusRepresentation S U)
    {U' : moebiusCover →* (T.space ≃ₗᵢ[ℂ] T.space)} (h' : IsMoebiusRepresentation T U')
    {α : NetIso A B} {W : S.space ≃ₗᵢ[ℂ] T.space}
    (hW : IsCanonicalUnitary S T (α.hom upperHalf) W) (g : moebiusCover) (v : S.space) :
    W (U g v) = U' g (W v) :=
  h.natural hA h' hW g v

/-- A Möbius transformation, seen in the mirror `t ↦ 2 - t`. -/
def mirror : moebiusCover →* moebiusCover :=
  MonoidHom.mk' (fun g => ⟨⟨(Equiv.subLeft 2).trans (g.1.toEquiv.trans (Equiv.subLeft 2)),
    fun {s t} => by
      show 2 - g.1 (2 - s) ≤ 2 - g.1 (2 - t) ↔ s ≤ t
      rw [sub_le_sub_iff_left, g.1.le_iff_le, sub_le_sub_iff_left]⟩, by
    obtain ⟨a, b, hab, h⟩ := g.2
    refine ⟨conj a, -conj b, by simpa using hab, fun t => ?_⟩
    have e : ∀ s : ℝ, (Circle.exp (π / 2 * (2 - s)) : ℂ) = -conj (Circle.exp (π / 2 * s) : ℂ) :=
      fun s => by
        rw [← Circle.coe_inv_eq_conj, ← Circle.exp_neg, mul_sub, sub_eq_add_neg, Circle.exp_add,
          div_mul_cancel₀ _ two_ne_zero, Circle.coe_mul, Circle.coe_exp π, Complex.exp_pi_mul_I,
          neg_one_mul]
    have := h (2 - t)
    show (Circle.exp (π / 2 * (2 - g.1 (2 - t))) : ℂ) * _ = _
    rw [e] at this ⊢
    have := congrArg conj this
    simp only [map_mul, map_add, map_neg, Complex.conj_conj] at this ⊢
    linear_combination -this⟩)
  fun g h => Subtype.ext (RelIso.ext fun t => by
    show 2 - g.1 (h.1 (2 - t)) = 2 - g.1 (2 - (2 - h.1 (2 - t)))
    rw [sub_sub_cancel])

/-- The value of the mirror image. -/
theorem mirror_apply (g : moebiusCover) (t : ℝ) : (mirror g).1 t = 2 - g.1 (2 - t) := rfl

/-- The modular conjugation turns the action of an interval into that of its mirror image. -/
theorem exists_mirror {x : (B.alg K).Elements} : ∃ (K' : Interval) (x' : (B.alg K').Elements),
    ∀ (f : ℝ → ℝ) (a : T.space →L[ℂ] T.space), IsArcAction T f x a →
      ∃ a', IsArcAction T (fun t => 2 - f (2 - t)) x' a' ∧ ∀ v, a' v = T.J (a (T.J v)) := by
  let K' : Interval := ⟨2 - K.hi, 2 - K.lo, by linarith [K.lt]⟩
  let r : Interval.Emb K K' := Interval.Emb.reflect 2 le_rfl le_rfl
  let r' : Interval.Emb K' K := Interval.Emb.reflect 2 (by simp [K']) (by simp [K'])
  have hr : ∀ {L : Interval} (k : Interval.Emb K L), (k.comp r').comp r = k := fun k =>
    Interval.Emb.ext (funext fun t => congrArg k.toFun (Subtype.ext (sub_sub_cancel 2 (t : ℝ))))
  refine ⟨K', B.map r (star x), ?_⟩
  rintro f a ⟨k, n, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩
  · refine ⟨_, ⟨k.comp r', n, .inr ⟨fun t => ?_, rfl⟩⟩, fun v => ?_⟩
    · show (k _ : ℝ) = _
      rw [hk]
      show f (2 - t) + _ = _
      ring
    · rw [← B.map_comp, hr, B.map_star, T.right_apply, star_star]
  · refine ⟨_, ⟨k.comp r', n, .inl ⟨fun t => ?_, rfl⟩⟩, fun v => ?_⟩
    · show (k _ : ℝ) = _
      rw [hk]
      rfl
    · rw [← B.map_comp, hr, B.map_star, T.right_apply, T.J_J, T.J_J]

/-- **The modular conjugation acts as the reflection of the circle.** -/
theorem conj_apply (hB : B.IsConformal) {U : moebiusCover →* (T.space ≃ₗᵢ[ℂ] T.space)}
    (h : IsMoebiusRepresentation T U) (g : moebiusCover) (v : T.space) :
    T.J (U g (T.J v)) = U (mirror g) v := by
  let U' : moebiusCover →* (T.space ≃ₗᵢ[ℂ] T.space) :=
    MonoidHom.mk' (fun g => T.J.trans ((U (mirror g)).trans T.J)) fun g h =>
      LinearIsometryEquiv.ext fun v => by
        show T.J (U (mirror (g * h)) (T.J v)) =
          T.J (U (mirror g) (T.J (T.J (U (mirror h) (T.J v)))))
        rw [T.J_J, map_mul, map_mul]
        rfl
  have h' : IsMoebiusRepresentation T U' := by
    refine isMoebiusRepresentation_of_apply hB fun g K x a b ha hb v => ?_
    obtain ⟨K', x', hx⟩ := exists_mirror (T := T) (x := x)
    obtain ⟨a', ha', hv⟩ := hx _ _ ha
    obtain ⟨b', hb', hw⟩ := hx _ _ hb
    show T.J (U (mirror g) (T.J (a v))) = b (T.J (U (mirror g) (T.J v)))
    rw [show (fun t : ℝ => 2 - id (2 - t)) = id from funext (sub_sub_cancel 2)] at ha'
    have e := h.2 (mirror g) x' a' b' ha' hb' (T.J v)
    rw [hv, hw, T.J_J] at e
    rw [e, T.J_J]
  have hm : mirror (mirror g) = g := Subtype.ext (RelIso.ext fun t => by
    rw [mirror_apply, mirror_apply, sub_sub_cancel, sub_sub_cancel])
  rw [show U (mirror g) v = U' (mirror g) v by rw [← h.unique hB h']]
  show _ = T.J (U (mirror (mirror g)) (T.J v))
  rw [hm]

/-- **A vacuum vector makes the full turn trivial**, so that the Möbius group itself acts. -/
theorem map_turn_eq_one {U : moebiusCover →* (T.space ≃ₗᵢ[ℂ] T.space)}
    (h : IsMoebiusRepresentation T U) {v : T.space} (hv : ∀ g, U g v = v)
    (hd : Dense (Set.range fun x => T.rep x v)) {z : moebiusCover} (hz : ∀ t, z.1 t = t + 4) :
    U z = 1 := by
  refine LinearIsometryEquiv.ext
    (congrFun ((U z).continuous.ext_on hd continuous_id ?_))
  rintro _ ⟨x, rfl⟩
  exact (h.2 z x _ _ (isArcAction_upperHalf x) ((funext hz : ⇑z.1 = fun t => id t + 4) ▸
    isArcAction_add_four.2 (isArcAction_upperHalf x)) v).trans (congrArg _ (hv z))

/-- On the trivial net the representation is trivial. -/
theorem isMoebiusRepresentation_trivial (T : StandardForm (Net.trivial.alg upperHalf).alg) :
    IsMoebiusRepresentation T 1 := by
  have key : ∀ x : scalarAlgebra.Elements, ∃ c : ℂ, x = c • 1 := fun x => by
    let f : ℂ →L[ℂ] ℂ := x.1
    exact ⟨f 1, Subtype.ext (show f = f 1 • (1 : ℂ →L[ℂ] ℂ) from
      ContinuousLinearMap.ext_ring (by simp))⟩
  have h : ∀ {K : Interval} {x : (Net.trivial.alg K).Elements} {f : ℝ → ℝ}
      {a : T.space →L[ℂ] T.space} {c : ℂ}, x = c • 1 → IsArcAction T f x a → a = c • 1 := by
    rintro K x f a c rfl ⟨k, n, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · rw [map_smul, Net.map_one, map_smul, map_one]
    · rw [map_smul, Net.map_one, map_smul, map_one]
      rfl
  refine ⟨fun v => @continuous_const _ _ (_) _ _, fun g K x a b ha hb v => ?_⟩
  obtain ⟨c, hc⟩ := key x
  rw [h hc ha, h hc hb]
  rfl

/-- **The trivial representation is not the Möbius representation of the Fock net.** -/
theorem not_isMoebiusRepresentation_one
    (T : StandardForm (FurtherNotions.FockNet.net.alg upperHalf).alg) :
    ¬ IsMoebiusRepresentation T 1 := fun h => by
  obtain ⟨x, y, hxy⟩ := FurtherNotions.FockNet.exists_map_mul_ne (Interval.Emb.id upperHalf)
  let r : Interval.Emb upperHalf upperHalf :=
    Interval.Emb.reflect 0 (by norm_num [upperHalf]) (by norm_num [upperHalf])
  have e : T.rep x = (T.right (FurtherNotions.FockNet.net.map r x)).unop :=
    ContinuousLinearMap.ext (h.2 ⟨OrderIso.addRight 2, addRight_mem_moebiusCover 2⟩ x _ _
      (isArcAction_upperHalf x) (isArcAction_lowerHalf x r fun t => zero_sub (t : ℝ)))
  refine hxy (T.rep_injective ?_)
  rw [FurtherNotions.FockNet.net.map_id, map_mul, map_mul, e]
  exact (T.toBimodule.left_right_comm y _).symm

/-- **A real example: the Fock net has a Möbius representation, which is not trivial.** -/
theorem exists_isMoebiusRepresentation_fockNet
    (T : StandardForm (FurtherNotions.FockNet.net.alg upperHalf).alg) :
    ∃ U, IsMoebiusRepresentation T U ∧ U ≠ 1 := by
  obtain ⟨U, h⟩ := exists_isMoebiusRepresentation FurtherNotions.FockNet.isConformal T
  exact ⟨U, h, fun hU => not_isMoebiusRepresentation_one T (hU ▸ h)⟩

/-! ### A net without a Möbius representation -/

section OneSidedPoints

open GroupVonNeumann EllTwo PairNet
open scoped Classical InnerProductSpace

/-- The projection to the sets with a given part in an interval. -/
theorem amp_split_rankOne {S T : Type} {φ : S → T} (hφ : Function.Injective φ) (s : Finset S)
    (t : Finset T) :
    amp (split φ hφ) (InnerProductSpace.rankOne ℂ (delta s) (delta s)) (delta t) =
      if pull φ hφ t = s then delta t else 0 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (split φ hφ).surjective t
  have e : pull φ hφ (split φ hφ (a, b)) = a :=
    congrArg Prod.fst ((split φ hφ).symm_apply_apply (a, b))
  rw [e, ← pairing_delta, amp_pairing, InnerProductSpace.rankOne_apply,
    orthonormal_iff_ite.1 orthonormal_delta]
  split_ifs with h₁ h₂ h₂
  · rw [one_smul, h₁]
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · simp

/-- **The net of one-sided points has no Möbius representation**: small rotations would carry a vector
to orthogonal ones, which strong continuity excludes. -/
theorem not_isMoebiusRepresentation_oneSidedPoints
    (T : StandardForm (PairNet.net.alg upperHalf).alg)
    (U : moebiusCover →* (T.space ≃ₗᵢ[ℂ] T.space)) : ¬ IsMoebiusRepresentation T U := fun h => by
  -- the projection to the sets that have, in an interval, its first point alone
  let K : Interval := ⟨0, 1 / 2, by norm_num⟩
  let p : Site K := FurtherNotions.PairSector.rightSide le_rfl K.lt
  let q : Space K →L[ℂ] Space K := InnerProductSpace.rankOne ℂ (delta {p}) (delta {p})
  have hq : IsStarProjection q := InnerProductSpace.isStarProjection_rankOne_self (norm_delta _)
  let x : (PairNet.net.alg K).Elements := ⟨q, mem_allOperators _⟩
  -- the interval, moved
  let k : ∀ s : Set.Icc (0 : ℝ) (1 / 2), Interval.Emb K upperHalf := fun s =>
    Interval.Emb.shift s (show (-1 : ℝ) ≤ 0 + s by linarith [s.2.1])
      (show 1 / 2 + (s : ℝ) ≤ 1 by linarith [s.2.2])
  let P := fun s => PairNet.net.map (k s) x
  have hk : ∀ s, (k s).IsPreserving := fun s => Interval.Emb.isPreserving_shift _ _ _
  have hP : ∀ s, P s * P s = P s := fun s => by
    show PairNet.net.map (k s) x * PairNet.net.map (k s) x = PairNet.net.map (k s) x
    rw [← PairNet.net.map_mul _ (hk s)]
    exact congrArg _ (Subtype.ext hq.isIdempotentElem)
  have hP' : ∀ s, star (P s) = P s := fun s =>
    (PairNet.net.map_star _ _).symm.trans (congrArg _ (Subtype.ext hq.isSelfAdjoint))
  let A : ∀ _ : Set.Icc (0 : ℝ) (1 / 2), Space upperHalf →L[ℂ] Space upperHalf := fun s =>
    amp (split (site (k s)) (site_injective _)) q
  have hPA : ∀ s, (P s).1 = A s := fun s => by
    show amp _ (orient (SmallNets.reverses (k s)) q) = _
    rw [SmallNets.reverses_eq_false (hk s)]
    rfl
  let o : Set.Icc (0 : ℝ) (1 / 2) := ⟨0, by norm_num⟩
  -- the sets whose first point there is another are orthogonal
  have hA : ∀ s : Set.Icc (0 : ℝ) (1 / 2), (s : ℝ) ∈ Set.Ioo 0 (1 / 2) → A s * A o = 0 :=
    fun s hs => ext_delta fun t => by
      show A s (amp _ _ (delta t)) = 0
      rw [amp_split_rankOne]
      split_ifs with h₁
      · refine (amp_split_rankOne _ _ _).trans (if_neg fun h₂ => ?_)
        have h₃ : site (k s) p ∈ t := by
          have : p ∈ pull (site (k s)) (site_injective _) t := h₂ ▸ Finset.mem_singleton_self p
          simpa [pull] using this
        let r : Site K := FurtherNotions.PairSector.rightSide hs.1.le hs.2
        have h₄ : r ∈ pull (site (k o)) (site_injective _) t := by
          rw [pull, Finset.mem_preimage]
          convert h₃ using 1
          refine Site.ext ?_ ?_
          · show (s : ℝ) + 0 = 0 + s
            ring
          · show xor true (SmallNets.reverses (k o)) = xor true (SmallNets.reverses (k s))
            rw [SmallNets.reverses_eq_false (hk s), SmallNets.reverses_eq_false (hk o)]
        rw [h₁, Finset.mem_singleton] at h₄
        exact hs.1.ne' (congrArg (fun r : Site K => (r.1.1 : ℝ)) h₄)
      · exact map_zero _
  have hPo : ∀ s : Set.Icc (0 : ℝ) (1 / 2), (s : ℝ) ∈ Set.Ioo 0 (1 / 2) → P s * P o = 0 :=
    fun s hs => Subtype.ext ((congrArg₂ (· * ·) (hPA s) (hPA o)).trans (hA s hs))
  obtain ⟨w, hw⟩ : ∃ w, T.rep (P o) w ≠ 0 := by
    by_contra! hw
    have h₁ : x = 0 := PairNet.net.map_injective (k o)
      ((T.rep_injective ((ContinuousLinearMap.ext hw).trans (map_zero _).symm)).trans
        (map_zero _).symm)
    have h₂ : q = 0 := congrArg Subtype.val h₁
    rw [InnerProductSpace.rankOne_eq_zero, or_self, ← norm_eq_zero, norm_delta] at h₂
    exact one_ne_zero h₂
  have hv : T.rep (P o) (T.rep (P o) w) = T.rep (P o) w :=
    (DFunLike.congr_fun (map_mul T.rep (P o) (P o)) w).symm.trans (by rw [hP])
  generalize T.rep (P o) w = v at hw hv
  -- so the vector is orthogonal to its images
  have hU : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2), ⟪v, U ⟨_, rotation_mem s⟩ v⟫_ℂ = 0 := fun s hs => by
    let s' : Set.Icc (0 : ℝ) (1 / 2) := ⟨s, hs.1.le, hs.2.le⟩
    have e := h.2 ⟨_, rotation_mem s⟩ x (T.rep (P o)) (T.rep (P s'))
      ⟨k o, 0, .inl ⟨fun t => by
        show (t : ℝ) + 0 = t + 4 * ((0 : ℤ) : ℝ)
        simp, rfl⟩⟩
      ⟨k s', 0, .inl ⟨fun t => by
        show (t : ℝ) + s = t + s + 4 * ((0 : ℤ) : ℝ)
        simp, rfl⟩⟩ v
    rw [hv] at e
    rw [e, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, hP']
    have : T.rep (P s') v = 0 := by
      rw [← hv]
      exact (DFunLike.congr_fun (map_mul T.rep (P s') (P o)) v).symm.trans (by
        rw [hPo s' hs, map_zero]
        rfl)
    rw [this, inner_zero_left]
  have ht := tendsto_apply h (g := fun s : ℝ => ⟨_, rotation_mem s⟩) (g₀ := 1)
    (l := nhdsWithin 0 (Set.Ioi 0))
    (fun t => by simpa using ((continuous_const_add t).tendsto 0).mono_left nhdsWithin_le_nhds) v
  rw [map_one] at ht
  refine hw (inner_self_eq_zero (𝕜 := ℂ).1 (tendsto_nhds_unique
    ((tendsto_const_nhds (x := v)).inner ht) (tendsto_const_nhds.congr' ?_)))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs using (hU s hs).symm

end OneSidedPoints

end FieldTheoryResults.ConformalNets.MoebiusTests

end
