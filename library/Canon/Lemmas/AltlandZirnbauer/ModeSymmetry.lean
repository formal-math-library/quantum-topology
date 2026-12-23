import Canon.AltlandZirnbauer.MomentumPhases
import Canon.Lemmas.FreeFermion.Symm
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Hilbert spaces with an antiunitary and Clifford generators

An antiunitary `J` of a complex Hilbert space and anticommuting self-adjoint involutions, with the
gapped families of operators that have these symmetries.  Two involutions can be removed: such
families are the extensions of families on half of the space with the other generators.

## Main definitions

* `AltlandZirnbauer.ModeSymm`: the symmetries.
* `AltlandZirnbauer.ModeSymm.IsGapped`: the gapped families.

## Main results

* `AltlandZirnbauer.ModeSymm.exists_extension`: the families on the whole and on half of the space.
* `AltlandZirnbauer.ModeSymm.exists_cut`, `exists_double`: passing to the half and to the double.
-/

noncomputable section

namespace AltlandZirnbauer

open FreeFermion
open scoped InnerProductSpace

/-- Symmetries on a complex Hilbert space `E`: antiunitaries `J t` of square `a` and anticommuting
self-adjoint involutions `f i`, which pass every `J t` with the signs `s i`.  There is one
antiunitary in the real classes and none in the complex ones. -/
structure ModeSymm (κ E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (a : ℤˣ) {m : ℕ}
    (s : Fin m → ℤˣ) where
  /-- The antiunitaries. -/
  J : κ → E →ₛₗ[starRingEnd ℂ] E
  /-- The involutions. -/
  f : Fin m → E →ₗ[ℂ] E
  /-- `J t` is antiunitary. -/
  inner_J : ∀ t x y, ⟪J t x, J t y⟫_ℂ = ⟪y, x⟫_ℂ
  /-- The square of `J t`. -/
  J_J : ∀ t x, J t (J t x) = sgn a • x
  /-- The involutions are self-adjoint. -/
  inner_f : ∀ i x y, ⟪f i x, y⟫_ℂ = ⟪x, f i y⟫_ℂ
  /-- They are involutions. -/
  f_f : ∀ i x, f i (f i x) = x
  /-- They anticommute. -/
  f_anti : ∀ i l, i ≠ l → ∀ x, f i (f l x) = -f l (f i x)
  /-- The exchange with `J t`. -/
  f_J : ∀ i t x, f i (J t x) = sgn (s i) • J t (f i x)

namespace ModeSymm

variable {κ E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup E']
  [InnerProductSpace ℂ E'] {a : ℤˣ} {m : ℕ}

/-- The gapped families with the symmetries: the operators `H k` are self-adjoint and invertible,
`J t H(k) = c H(-k) J t`, and they anticommute with the involutions. -/
def IsGapped {s : Fin m → ℤˣ} (D : ModeSymm κ E a s) (c : ℤˣ) {K : Type} [Neg K]
    (H : K → (E →L[ℂ] E)) : Prop :=
  (∀ k, (H k : E →ₗ[ℂ] E).IsSymmetric ∧ Function.Bijective (H k)) ∧
    (∀ t k x, D.J t (H k x) = sgn c • H (-k) (D.J t x)) ∧ ∀ i k x, D.f i (H k x) = -H k (D.f i x)

/-- The gapped families are those of a system of a class on a subspace, extended by a linear map of
operators. -/
def Extends {s : Fin m → ℤˣ} (D : ModeSymm κ E a s) (c : ℤˣ) {L : CartanLabel} (V : ClassSpace L) :
    Prop :=
  ∃ (j : V.carrier →ₗᵢ[ℂ] E) (φ : (V.carrier →L[ℂ] V.carrier) →ₗ[ℂ] (E →L[ℂ] E)),
    (∀ B v, φ B (j v) = j (B v)) ∧ ∀ {K : Type} [Neg K] (A : K → (E →L[ℂ] E)),
      D.IsGapped c A ↔ ∃ H, V.IsAdmissible H ∧ ∀ k, A k = φ (H k)

/-- The antiunitary may be multiplied by an involution: the families are the same, with the
opposite sign `c`. -/
theorem exists_turn {s s' : Fin m → ℤˣ} {a' : ℤˣ} (D : ModeSymm κ E a s) (i : Fin m)
    (ha : a' = s i * a) (hi : s' i = s i) (hs : ∀ l ≠ i, s' l = -s l) :
    ∃ D' : ModeSymm κ E a' s', ∀ (c : ℤˣ) {K : Type} [Neg K] (H : K → (E →L[ℂ] E)),
      D.IsGapped c H ↔ D'.IsGapped (-c) H := by
  refine ⟨
    { J := fun t => (D.J t).comp (D.f i)
      f := D.f
      inner_J := fun t x y => by
        simp only [LinearMap.comp_apply]
        rw [D.inner_J, D.inner_f, D.f_f]
      J_J := fun t x => by
        simp only [LinearMap.comp_apply, D.f_J, LinearMap.map_smulₛₗ, D.f_f, D.J_J, conj_sgn,
          smul_smul, ha, sgn_mul]
      inner_f := D.inner_f
      f_f := D.f_f
      f_anti := D.f_anti
      f_J := fun l t x => by
        simp only [LinearMap.comp_apply, D.f_J]
        rcases eq_or_ne l i with rfl | h
        · rw [hi]
        · rw [hs l h, D.f_anti l i h, map_neg, smul_neg, ← neg_smul]
          simp [sgn] }, fun c {K} _ H => ⟨fun h => ⟨h.1, fun t k x => ?_, h.2.2⟩,
      fun h => ⟨h.1, fun t k x => ?_, h.2.2⟩⟩⟩
  · have := h.2.1 t k (D.f i x)
    simp only [LinearMap.comp_apply, h.2.2 i k x, map_neg, this]
    simp [sgn]
  · have := h.2.1 t k (D.f i x)
    simp only [LinearMap.comp_apply, h.2.2 i k, D.f_f, map_neg] at this
    rw [neg_eq_iff_eq_neg.1 this]
    simp [sgn]

/-- The families on `E` are the extensions of those on the part of `E` where `f 0 f 1 = i`. -/
theorem exists_extension [FiniteDimensional ℂ E] [FiniteDimensional ℂ E'] {s : Fin (m + 2) → ℤˣ}
    (D : ModeSymm κ E a s) (D' : ModeSymm κ E' a fun i => s i.succ.succ) (ι : E' →ₗᵢ[ℂ] E)
    (hr : ∀ x, x ∈ Set.range ι ↔ D.f 0 (D.f 1 x) = Complex.I • x)
    (hJ : ∀ t y, ι (D'.J t y) = D.J t (ι y)) (hf : ∀ i y, ι (D'.f i y) = D.f i.succ.succ (ι y)) :
    ∃ φ : (E' →L[ℂ] E') →ₗ[ℂ] (E →L[ℂ] E), (∀ B y, φ B (ι y) = ι (B y)) ∧
      ∀ (c : ℤˣ) {K : Type} [Neg K] (A : K → (E →L[ℂ] E)),
        D.IsGapped c A ↔ ∃ H, D'.IsGapped c H ∧ ∀ k, A k = φ (H k) := by
  have := FiniteDimensional.complete ℂ E
  have := FiniteDimensional.complete ℂ E'
  have h10 : ∀ x, D.f 1 (D.f 0 x) = -D.f 0 (D.f 1 x) := D.f_anti 1 0 (by simp)
  have hI : ∀ y, D.f 0 (D.f 1 (ι y)) = Complex.I • ι y := fun y => (hr _).1 ⟨y, rfl⟩
  have h1 : ∀ y, D.f 1 (ι y) = Complex.I • D.f 0 (ι y) := fun y => by
    rw [← D.f_f 0 (D.f 1 (ι y)), hI, map_smul]
  -- the two halves span
  have hdec : ∀ x, ∃ y z, x = ι y + D.f 0 (ι z) := fun x => by
    obtain ⟨y, hy⟩ := (hr ((2⁻¹ : ℂ) • (x - Complex.I • D.f 0 (D.f 1 x)))).2 (by
      simp only [map_smul, map_sub, h10, map_neg, D.f_f]
      rw [smul_comm Complex.I (2⁻¹ : ℂ), smul_sub Complex.I x, smul_smul Complex.I Complex.I,
        Complex.I_mul_I]
      module)
    obtain ⟨z, hz⟩ := (hr ((2⁻¹ : ℂ) • D.f 0 (x + Complex.I • D.f 0 (D.f 1 x)))).2 (by
      simp only [map_smul, map_add, h10, map_neg, D.f_f]
      rw [smul_comm Complex.I (2⁻¹ : ℂ), smul_add Complex.I (D.f 0 x),
        smul_smul Complex.I Complex.I, Complex.I_mul_I]
      module)
    refine ⟨y, z, ?_⟩
    rw [hy, hz, map_smul, D.f_f]
    module
  -- they are orthogonal
  have horth : ∀ y z, ⟪ι y, D.f 0 (ι z)⟫_ℂ = 0 := fun y z => by
    have h : ⟪D.f 0 (D.f 1 (ι y)), D.f 0 (ι z)⟫_ℂ = ⟪ι y, D.f 1 (D.f 0 (D.f 0 (ι z)))⟫_ℂ := by
      rw [D.inner_f, D.inner_f]
    rw [hI, D.f_f, h1, inner_smul_left, inner_smul_right, Complex.conj_I] at h
    have h2 : (2 * Complex.I) * ⟪ι y, D.f 0 (ι z)⟫_ℂ = 0 := by linear_combination -h
    simpa using h2
  set T : E' →L[ℂ] E := ι.toContinuousLinearMap with hT
  set γ : E →L[ℂ] E := LinearMap.toContinuousLinearMap (D.f 0) with hγ
  have hTι : ∀ y, ContinuousLinearMap.adjoint T (ι y) = y := fun y =>
    ext_inner_right ℂ fun z => by
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact ι.inner_map_map y z
  have hTγ : ∀ y, ContinuousLinearMap.adjoint T (D.f 0 (ι y)) = 0 := fun y =>
    ext_inner_left ℂ fun z => by
      rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
      exact horth z y
  let φ : (E' →L[ℂ] E') →ₗ[ℂ] (E →L[ℂ] E) :=
    { toFun := fun B => T ∘L B ∘L ContinuousLinearMap.adjoint T -
        γ ∘L T ∘L B ∘L ContinuousLinearMap.adjoint T ∘L γ
      map_add' := fun B C => by ext x; simp; abel
      map_smul' := fun r B => by ext x; simp [smul_sub] }
  have hφ : ∀ B y z, φ B (ι y + D.f 0 (ι z)) = ι (B y) - D.f 0 (ι (B z)) := fun B y z => by
    show ι (B (ContinuousLinearMap.adjoint T (ι y + D.f 0 (ι z)))) -
      D.f 0 (ι (B (ContinuousLinearMap.adjoint T (D.f 0 (ι y + D.f 0 (ι z)))))) = _
    rw [map_add, hTι, hTγ, add_zero, map_add, D.f_f, map_add, hTι, hTγ, zero_add]
  have hφι : ∀ B y, φ B (ι y) = ι (B y) := fun B y => by simpa using hφ B y 0
  refine ⟨φ, hφι, fun c K _ A => ⟨fun h => ?_, ?_⟩⟩
  · have hr' : ∀ k y, ∃ w, ι w = A k (ι y) := fun k y => (hr _).2 (by
      have e : ∀ i x, D.f i (A k x) = -A k (D.f i x) := fun i x => h.2.2 i k x
      rw [e, map_neg, e, neg_neg, hI, map_smul])
    let H : K → (E' →L[ℂ] E') := fun k => ContinuousLinearMap.adjoint T ∘L A k ∘L T
    have hH : ∀ k y, ι (H k y) = A k (ι y) := fun k y => by
      obtain ⟨w, hw⟩ := hr' k y
      show ι (ContinuousLinearMap.adjoint T (A k (ι y))) = _
      rw [← hw, hTι]
    refine ⟨H, ⟨fun k => ⟨fun y z => ?_, ?_⟩, fun t k y => ι.injective ?_,
      fun i k y => ι.injective ?_⟩, fun k => ContinuousLinearMap.ext fun x => ?_⟩
    · show ⟪H k y, z⟫_ℂ = ⟪y, H k z⟫_ℂ
      rw [← ι.inner_map_map, ← ι.inner_map_map, hH, hH]
      exact (h.1 k).1 _ _
    · have hi : Function.Injective (H k) := fun y z hyz => ι.injective ((h.1 k).2.1 (by
        rw [← hH, ← hH, hyz]))
      exact ⟨hi, LinearMap.surjective_of_injective (f := (H k).toLinearMap) hi⟩
    · rw [hJ, hH, h.2.1, map_smul, hH, hJ]
    · rw [hf, hH, h.2.2, map_neg, hH, hf]
    · obtain ⟨y, z, rfl⟩ := hdec x
      rw [hφ, hH, hH, h.2.2, map_add]
      abel
  · rintro ⟨H, h, hA⟩
    have hφγ : ∀ B z, φ B (D.f 0 (ι z)) = -D.f 0 (ι (B z)) := fun B z => by simpa using hφ B 0 z
    refine ⟨fun k => ⟨fun x x' => ?_, ?_⟩, fun t k x => ?_, fun i k x => ?_⟩
    · obtain ⟨y, z, rfl⟩ := hdec x
      obtain ⟨y', z', rfl⟩ := hdec x'
      have e : ∀ y z, ⟪D.f 0 (ι z), ι y⟫_ℂ = 0 := fun y z => inner_eq_zero_symm.1 (horth y z)
      have e' : ∀ y z, ⟪D.f 0 (ι y), D.f 0 (ι z)⟫_ℂ = ⟪y, z⟫_ℂ := fun y z => by
        rw [D.inner_f, D.f_f, ι.inner_map_map]
      have h1 := (h.1 k).1 y y'
      have h2 := (h.1 k).1 z z'
      simp only [ContinuousLinearMap.coe_coe] at h1 h2 ⊢
      rw [hA, hφ, hφ]
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, horth, e, e',
        ι.inner_map_map, h1, h2]
      ring
    · have hi : Function.Injective (A k) := (injective_iff_map_eq_zero _).2 fun x hx => by
        obtain ⟨y, z, rfl⟩ := hdec x
        rw [hA, hφ] at hx
        have h1 := congrArg (ContinuousLinearMap.adjoint T) hx
        have h2 := congrArg (fun x => ContinuousLinearMap.adjoint T (D.f 0 x)) hx
        simp only [map_sub, hTι, hTγ, D.f_f, map_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h2
        rw [(h.1 k).2.1 (h1.trans (map_zero _).symm), (h.1 k).2.1 (h2.trans (map_zero _).symm)]
        simp
      exact ⟨hi, LinearMap.surjective_of_injective (f := (A k).toLinearMap) hi⟩
    · obtain ⟨y, z, rfl⟩ := hdec x
      have hJf : ∀ x, D.J t (D.f 0 x) = sgn (s 0) • D.f 0 (D.J t x) := fun x => by
        rw [D.f_J, smul_smul, sgn_mul_self, one_smul]
      have e := fun y => congrArg ι (h.2.1 t k y)
      simp only [hJ, map_smul] at e
      simp only [hA, map_add, map_neg, hφι, hφγ, hJf, ← hJ, map_smul]
      simp only [hJ, e, map_smul]
      module
    · obtain ⟨y, z, rfl⟩ := hdec x
      rw [hA]
      refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) i
      · simp only [map_add, map_neg, hφι, hφγ, D.f_f]
        abel
      · simp only [Fin.succ_zero_eq_one, map_add, map_neg, hφι, hφγ, h10, h1, map_smul, D.f_f]
        module
      · have e := fun y => congrArg ι (h.2.2 i k y)
        simp only [hf, map_neg] at e
        have hfa : ∀ x, D.f i.succ.succ (D.f 0 x) = -D.f 0 (D.f i.succ.succ x) :=
          D.f_anti _ _ (Fin.succ_ne_zero _)
        simp only [map_add, map_neg, hφι, hφγ, hfa, e, ← hf]
        abel

/-- The part of `E` where `f 0 f 1 = i` has the other symmetries. -/
theorem exists_cut [FiniteDimensional ℂ E] {s : Fin (m + 2) → ℤˣ} (hs : κ → s 1 = -s 0)
    (D : ModeSymm κ E a s) :
    ∃ (E' : Type) (_ : NormedAddCommGroup E') (_ : InnerProductSpace ℂ E')
      (_ : FiniteDimensional ℂ E') (D' : ModeSymm κ E' a fun i => s i.succ.succ) (ι : E' →ₗᵢ[ℂ] E),
      (∀ x, x ∈ Set.range ι ↔ D.f 0 (D.f 1 x) = Complex.I • x) ∧
        (∀ t y, ι (D'.J t y) = D.J t (ι y)) ∧ ∀ i y, ι (D'.f i y) = D.f i.succ.succ (ι y) := by
  let W : Submodule ℂ E := LinearMap.ker (D.f 0 ∘ₗ D.f 1 - Complex.I • LinearMap.id)
  have hW (x : E) : x ∈ W ↔ D.f 0 (D.f 1 x) = Complex.I • x := by
    simp [W, LinearMap.mem_ker, sub_eq_zero]
  have hJ (t : κ) (x : W) : D.J t x ∈ W := by
    rw [hW, D.f_J, map_smul, D.f_J, hs t, (hW x).1 x.2, map_smulₛₗ, smul_smul, smul_smul]
    congr 1
    rcases Int.units_eq_one_or (s 0) with h | h <;> simp [h, sgn]
  have hf (i : Fin m) (x : W) : D.f i.succ.succ x ∈ W := by
    rw [hW, D.f_anti 1 _ (by simp [Fin.ext_iff]), map_neg, D.f_anti 0 _ (by simp [Fin.ext_iff]),
      neg_neg, (hW x).1 x.2, map_smul]
  refine ⟨W, inferInstance, inferInstance, inferInstance,
    { J := fun t => ((D.J t).domRestrict W).codRestrict W (hJ t)
      f := fun i => ((D.f i.succ.succ).domRestrict W).codRestrict W (hf i)
      inner_J := fun t x y => D.inner_J t x y
      J_J := fun t x => Subtype.ext (D.J_J t x)
      inner_f := fun i x y => D.inner_f _ x y
      f_f := fun i x => Subtype.ext (D.f_f _ x)
      f_anti := fun i l h x => Subtype.ext (D.f_anti _ _ (by simpa using h) x)
      f_J := fun i t x => Subtype.ext (D.f_J _ t x) },
    W.subtypeₗᵢ, fun x => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  rw [← hW]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- Every space is such a part of its double. -/
theorem exists_double [FiniteDimensional ℂ E'] {s : Fin (m + 2) → ℤˣ} (hs : κ → s 1 = -s 0)
    (D' : ModeSymm κ E' a fun i => s i.succ.succ) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : FiniteDimensional ℂ E) (D : ModeSymm κ E a s) (ι : E' →ₗᵢ[ℂ] E),
      (∀ x, x ∈ Set.range ι ↔ D.f 0 (D.f 1 x) = Complex.I • x) ∧
        (∀ t y, ι (D'.J t y) = D.J t (ι y)) ∧ ∀ i y, ι (D'.f i y) = D.f i.succ.succ (ι y) := by
  have hext : ∀ {v w : WithLp 2 (E' × E')}, v.fst = w.fst → v.snd = w.snd → v = w :=
    fun h h' => WithLp.ofLp_injective 2 (Prod.ext h h')
  -- the matrices `(0, 1; 1, 0)`, `(0, -i; i, 0)` and `(f, 0; 0, -f)`
  let f₀ : WithLp 2 (E' × E') →ₗ[ℂ] WithLp 2 (E' × E') :=
    { toFun := fun v => WithLp.toLp 2 (v.snd, v.fst)
      map_add' := fun v w => rfl
      map_smul' := fun c v => rfl }
  let f₁ : WithLp 2 (E' × E') →ₗ[ℂ] WithLp 2 (E' × E') :=
    { toFun := fun v => WithLp.toLp 2 (-(Complex.I • v.snd), Complex.I • v.fst)
      map_add' := fun v w => hext (by simp [add_comm]) (by simp)
      map_smul' := fun c v => hext (by simp [smul_comm c]) (by simp [smul_comm c]) }
  let f₂ : Fin m → WithLp 2 (E' × E') →ₗ[ℂ] WithLp 2 (E' × E') := fun i =>
    { toFun := fun v => WithLp.toLp 2 (D'.f i v.fst, -D'.f i v.snd)
      map_add' := fun v w => hext (by simp) (by simp [add_comm])
      map_smul' := fun c v => hext (by simp) (by simp) }
  let J : κ → WithLp 2 (E' × E') →ₛₗ[starRingEnd ℂ] WithLp 2 (E' × E') := fun t =>
    { toFun := fun v => WithLp.toLp 2 (D'.J t v.fst, sgn (s 0) • D'.J t v.snd)
      map_add' := fun v w => hext (by simp) (by simp)
      map_smul' := fun c v => hext (by simp) (by simp [smul_comm (sgn (s 0))]) }
  let ι : E' →ₗᵢ[ℂ] WithLp 2 (E' × E') :=
    { toFun := fun x => WithLp.toLp 2 (x, 0)
      map_add' := fun v w => hext (by simp) (by simp)
      map_smul' := fun c v => hext (by simp) (by simp)
      norm_map' := fun v => by simp }
  have hI : ∀ x : E', Complex.I • Complex.I • x = -x := fun x => by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hJs : ∀ t (c : ℤˣ) (x : E'), D'.J t (sgn c • x) = sgn c • D'.J t x := fun t c x => by
    rw [map_smulₛₗ, conj_sgn]
  refine ⟨WithLp 2 (E' × E'), inferInstance, inferInstance, inferInstance,
    ⟨J, Fin.cons f₀ (Fin.cons f₁ f₂), fun t v w => ?_, fun t v => ?_, fun i v w => ?_,
      fun i v => ?_, fun i l hil v => ?_, fun i t v => ?_⟩, ι, fun v => ?_, fun t y => ?_,
    fun i y => ?_⟩
  · have h : ⟪sgn (s 0) • D'.J t v.snd, sgn (s 0) • D'.J t w.snd⟫_ℂ = ⟪w.snd, v.snd⟫_ℂ := by
      rw [inner_smul_left, inner_smul_right, D'.inner_J, ← mul_assoc, conj_sgn, sgn_mul_self,
        one_mul]
    exact congrArg₂ (· + ·) (D'.inner_J t v.fst w.fst) h
  · refine hext (D'.J_J t v.fst) ?_
    show sgn (s 0) • D'.J t (sgn (s 0) • D'.J t v.snd) = sgn a • v.snd
    rw [hJs, smul_smul, sgn_mul_self, one_smul, D'.J_J]
  · refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) i
    · exact add_comm _ _
    · show ⟪-(Complex.I • v.snd), w.fst⟫_ℂ + ⟪Complex.I • v.fst, w.snd⟫_ℂ =
        ⟪v.fst, -(Complex.I • w.snd)⟫_ℂ + ⟪v.snd, Complex.I • w.fst⟫_ℂ
      simp only [inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right,
        Complex.conj_I]
      ring
    · show ⟪D'.f i v.fst, w.fst⟫_ℂ + ⟪-D'.f i v.snd, w.snd⟫_ℂ =
        ⟪v.fst, D'.f i w.fst⟫_ℂ + ⟪v.snd, -D'.f i w.snd⟫_ℂ
      rw [inner_neg_left, inner_neg_right, D'.inner_f, D'.inner_f]
  · refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) i
    · rfl
    · refine hext ?_ ?_
      · show -(Complex.I • Complex.I • v.fst) = v.fst
        rw [hI, neg_neg]
      · show Complex.I • -(Complex.I • v.snd) = v.snd
        rw [smul_neg, hI, neg_neg]
    · refine hext (D'.f_f i v.fst) ?_
      show -D'.f i (-D'.f i v.snd) = v.snd
      rw [map_neg, neg_neg, D'.f_f]
  · have h01 : ∀ v, f₀ (f₁ v) = -f₁ (f₀ v) := fun v => hext (neg_neg _).symm rfl
    have h02 : ∀ i v, f₀ (f₂ i v) = -f₂ i (f₀ v) := fun i v => hext rfl (neg_neg _).symm
    have h12 : ∀ i v, f₁ (f₂ i v) = -f₂ i (f₁ v) := fun i v => by
      refine hext ?_ ?_
      · show -(Complex.I • -D'.f i v.snd) = -D'.f i (-(Complex.I • v.snd))
        rw [smul_neg, map_neg, map_smul]
      · show Complex.I • D'.f i v.fst = - -D'.f i (Complex.I • v.fst)
        rw [neg_neg, map_smul]
    revert hil
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) i <;>
      refine Fin.cases ?_ (Fin.cases ?_ fun l => ?_) l <;> intro hil
    · exact absurd rfl hil
    · exact h01 v
    · exact h02 l v
    · exact neg_eq_iff_eq_neg.1 (h01 v).symm
    · exact absurd rfl hil
    · exact h12 l v
    · exact neg_eq_iff_eq_neg.1 (h02 i v).symm
    · exact neg_eq_iff_eq_neg.1 (h12 i v).symm
    · have hil' : i ≠ l := fun h => hil (by rw [h])
      refine hext (D'.f_anti i l hil' v.fst) ?_
      show -D'.f i (-D'.f l v.snd) = - -D'.f l (-D'.f i v.snd)
      rw [map_neg, map_neg, neg_neg, neg_neg, D'.f_anti i l hil']
  · refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) i
    · refine hext rfl ?_
      show D'.J t v.fst = sgn (s 0) • sgn (s 0) • D'.J t v.fst
      rw [smul_smul, sgn_mul_self, one_smul]
    · have h1 : sgn (s 1) = -sgn (s 0) := by rw [hs t]; simp [sgn]
      refine hext ?_ ?_
      · show -(Complex.I • sgn (s 0) • D'.J t v.snd) = sgn (s 1) • D'.J t (-(Complex.I • v.snd))
        rw [h1, map_neg, map_smulₛₗ, Complex.conj_I]
        module
      · show Complex.I • D'.J t v.fst = sgn (s 1) • sgn (s 0) • D'.J t (Complex.I • v.fst)
        rw [h1, map_smulₛₗ, Complex.conj_I, neg_smul, smul_smul, sgn_mul_self, one_smul, neg_smul,
          neg_neg]
    · refine hext (D'.f_J i t v.fst) ?_
      show -D'.f i (sgn (s 0) • D'.J t v.snd) =
        sgn (s i.succ.succ) • sgn (s 0) • D'.J t (-D'.f i v.snd)
      rw [map_smul, D'.f_J, map_neg, smul_neg, smul_neg, smul_comm]
  · constructor
    · rintro ⟨x, rfl⟩
      refine hext rfl ?_
      show -(Complex.I • (0 : E')) = Complex.I • 0
      rw [smul_zero, neg_zero]
    · intro h
      have h2 : -(Complex.I • v.snd) = Complex.I • v.snd := congrArg WithLp.snd h
      have h3 : (2 * Complex.I) • v.snd = 0 := by
        rw [mul_smul, two_smul]
        nth_rewrite 1 [← h2]
        exact neg_add_cancel _
      exact ⟨v.fst, hext rfl ((smul_eq_zero.1 h3).resolve_left (by simp)).symm⟩
  · refine hext rfl ?_
    show 0 = sgn (s 0) • D'.J t 0
    rw [map_zero, smul_zero]
  · refine hext rfl ?_
    show 0 = -D'.f i 0
    rw [map_zero, neg_zero]

end ModeSymm

end AltlandZirnbauer

end
