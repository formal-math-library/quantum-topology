import Canon.AlgebraicTopology.SteenrodAlgebra.Basic.Sanity
import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.Sphere
import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.SteenrodOperation.Sanity
import Canon.Lemmas.ComplementaryLemmas.MasseyProduct
import Canon.Lemmas.ComplementaryLemmas.Steenrod.OddFirstLine
import Canon.Lemmas.ComplementaryLemmas.TruncatedPolynomial

open Finsupp SteenrodAlgebra MinimalFreeResolution

namespace SteenrodAlgebra.SphereSanity

section general

variable {k : Type*} [CommRing k] {R : Type*} [Ring R] [Algebra k R] {ε : R →ₐ[k] k}
  {𝒜 : ℕ → Submodule k R} (P : MinimalFreeResolution k R ε 𝒜)

/-- `ε` vanishes on the ideal `R·ker ε` defining `𝔽`. -/
theorem aug_ideal_apply {r : R} (hr : r ∈ (⊤ : Subalgebra k R).hopfQuotientIdeal ε) :
    ε r = 0 := by
  induction hr using Submodule.span_induction with
  | mem x hx => exact hx.2
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

/-- `[1] ≠ 0` in `𝔽 = R//R` over a nontrivial `k`. -/
theorem mk_one_ne_zero [Nontrivial k] :
    (Submodule.Quotient.mk 1 : (⊤ : Subalgebra k R).HopfQuotient ε) ≠ 0 := by
  intro h
  have := aug_ideal_apply ((Submodule.Quotient.mk_eq_zero _).mp h)
  simp at this

/-- The generator class of degree `t` is `[1]` on a generator of internal degree `t`, `0` on the
others.
Catalogue: ht-not-adams-element-h-i-2. -/
theorem degreeClass_single (s t : ℕ) (g : {g : ℕ // (g : ℕ∞) < P.rank s}) :
    P.degreeClass s t (single g 1) = if P.deg s g = t then Submodule.Quotient.mk 1 else 0 := by
  simp [MinimalFreeResolution.degreeClass]

/-- The internal-degree-`t` component on a generator. -/
theorem degreePart_single (s t : ℕ)
    (φ : ({g : ℕ // (g : ℕ∞) < P.rank s} →₀ R) →ₗ[R] (⊤ : Subalgebra k R).HopfQuotient ε)
    (g : {g : ℕ // (g : ℕ∞) < P.rank s}) :
    P.degreePart s t φ (single g 1) = if P.deg s g = t then φ (single g 1) else 0 := by
  simp [MinimalFreeResolution.degreePart]

/-- The internal-degree-`t` component is additive. -/
theorem degreePart_add (s t : ℕ)
    (φ ψ : ({g : ℕ // (g : ℕ∞) < P.rank s} →₀ R) →ₗ[R] (⊤ : Subalgebra k R).HopfQuotient ε) :
    P.degreePart s t (φ + ψ) = P.degreePart s t φ + P.degreePart s t ψ := by
  refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply, degreePart_single]
  split_ifs
  · rfl
  · rw [add_zero]

end general

end SteenrodAlgebra.SphereSanity

namespace ComplementaryLemmas.SphereSanity

open MasseyProduct

section general

variable {k : Type*} [CommRing k] {R : Type*} [Ring R] [Algebra k R] {ε : R →ₐ[k] k}
  {𝒜 : ℕ → Submodule k R}

section Triple

variable {P : MinimalFreeResolution k R ε 𝒜} {s₁ s₂ : ℕ}
  {y : Cochain P s₁} {z : Cochain P s₂}

/-- The composite of two lifts is null-homotopic exactly when the product of the
classes is zero.
Catalogue: ht-con-the-massey-product-classes-c-i-on-the-3-line. -/
theorem nonempty_liftNullHomotopy_iff (yl : P.CocycleLift s₁ y) (zl : P.CocycleLift s₂ z) :
    Nonempty (P.LiftNullHomotopy yl zl) ↔ P.yonedaProduct y zl = 0 := by
  constructor
  · rintro ⟨H⟩
    refine LinearMap.ext fun c => ?_
    have h := congrArg P.aug (LinearMap.congr_fun H.zero c)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add] at h
    rw [aug_d, zero_add] at h
    have hb := LinearMap.congr_fun (comp_boundaryFrom P (s₂ + (s₁ + 0)) (P.aug ∘ₗ H.base)) c
    have hy := LinearMap.congr_fun yl.aug_comp (zl.f s₁ c)
    exact hy.symm.trans (h.symm.trans hb)
  · intro h
    obtain ⟨V₀, h₀⟩ := exists_comp_eq (P.d 0) (yl.f 0 ∘ₗ zl.f s₁) fun c => by
      rw [← P.ker_aug]
      exact (LinearMap.congr_fun yl.aug_comp (zl.f s₁ c)).trans (LinearMap.congr_fun h c)
    obtain ⟨H, -⟩ := exists_liftNullHomotopy_extending yl zl V₀ 0
      (LinearMap.ext fun c => (add_zero _).trans (LinearMap.congr_fun h₀ c))
    exact ⟨H⟩

/-- The Massey product `⟨x, y, z⟩` is defined exactly when `x · y = 0` and `y · z = 0`.
Catalogue: ht-con-the-massey-product-classes-c-i-on-the-3-line. -/
theorem nonempty_masseyTriple_iff {r : ℕ} (x : Cochain P (r + 1))
    (yl : P.CocycleLift s₁ y) (zl : P.CocycleLift s₂ z) :
    Nonempty (P.MasseyTriple x yl zl) ↔
      P.yonedaProduct x yl = 0 ∧ P.yonedaProduct y zl = 0 := by
  constructor
  · rintro ⟨M⟩
    exact ⟨M.left.trans (P.minimal (s₁ + r) M.u),
      (nonempty_liftNullHomotopy_iff yl zl).1 ⟨M.toLiftNullHomotopy⟩⟩
  · rintro ⟨hx, hz⟩
    obtain ⟨H⟩ := (nonempty_liftNullHomotopy_iff yl zl).2 hz
    exact ⟨{ H with u := 0, left := hx.trans (LinearMap.zero_comp _).symm }⟩

end Triple

/-- **Indeterminacy.** For `x` of degree `1` and `y` of degree `m + 1`, the values of `⟨x, y, z⟩` on
fixed lifts are the elements `v + x · a + b · z`, for `v` one of them and all classes `a`, `b`.
Catalogue: ht-con-the-massey-product-classes-c-i-on-the-3-line. -/
theorem exists_masseyTriple_value_iff {P : MinimalFreeResolution k R ε 𝒜} {m s₂ : ℕ}
    {x : Cochain P (0 + 1)} {y : Cochain P (m + 1)} {z : Cochain P s₂}
    {yl : P.CocycleLift (m + 1) y} {zl : P.CocycleLift s₂ z} (M : P.MasseyTriple x yl zl)
    (v : Cochain P (s₂ + (m + 1))) :
    (∃ M' : P.MasseyTriple x yl zl, M'.value = v) ↔
      ∃ (a : Cochain P (s₂ + m)) (al : P.CocycleLift (s₂ + m) a)
        (b : Cochain P (m + 1)),
        v = M.value + P.yonedaProduct x al + P.yonedaProduct b zl := by
  constructor
  · rintro ⟨M', rfl⟩
    obtain ⟨al, -, h1⟩ := exists_cocycleLift_extending (P := P) (s := s₂ + m)
      (M.base - M'.base) rfl (M'.V 0 - M.V 0) (LinearMap.ext fun c => by
        have e : P.d 0 (M'.V 0 c) + M'.base (P.d (s₂ + m) c) =
            P.d 0 (M.V 0 c) + M.base (P.d (s₂ + m) c) :=
          LinearMap.congr_fun (M'.zero.trans M.zero.symm) c
        have e' : P.d 0 (M'.V 0 c) - P.d 0 (M.V 0 c) =
            M.base (P.d (s₂ + m) c) - M'.base (P.d (s₂ + m) c) := by
          rw [sub_eq_sub_iff_add_eq_add, e, add_comm]
        exact (map_sub (P.d 0) _ _).trans e')
    refine ⟨_, al, M.u - M'.u, LinearMap.ext fun c => ?_⟩
    have h1' : x (al.f (0 + 1) c) = x (M'.V 0 c) - x (M.V 0 c) :=
      (congrArg x (LinearMap.congr_fun h1 c)).trans (map_sub x _ _)
    change x (M'.V 0 c) - M'.u (zl.f (m + 1) c) = x (M.V 0 c) - M.u (zl.f (m + 1) c) +
      x (al.f (0 + 1) c) + (M.u (zl.f (m + 1) c) - M'.u (zl.f (m + 1) c))
    rw [h1']
    abel
  · rintro ⟨a, al, b, rfl⟩
    let a₁ : Chain P (s₂ + (m + 1 + 0)) →ₗ[R] Chain P (0 + 1) := al.f (0 + 1)
    let a₀ : Chain P (s₂ + (m + 1 + 0) - 1) →ₗ[R] Chain P 0 := al.f 0
    obtain ⟨H, h1, -⟩ := exists_liftNullHomotopy_extending yl zl (M.V 0 + a₁) (M.base - a₀)
      (LinearMap.ext fun c => by
        have e : P.d 0 (M.V 0 c) + M.base (P.d (s₂ + m) c) = yl.f 0 (zl.f (m + 1) c) :=
          LinearMap.congr_fun M.zero c
        have e' : P.d 0 (a₁ c) = a₀ (P.d (s₂ + m) c) := LinearMap.congr_fun (al.comm 0) c
        change P.d 0 (M.V 0 c + a₁ c) + (M.base (P.d (s₂ + m) c) - a₀ (P.d (s₂ + m) c)) = _
        rw [map_add, e', LinearMap.comp_apply, ← e]
        abel)
    refine ⟨{ H with
      u := M.u - b
      left := LinearMap.ext fun c => (LinearMap.congr_fun M.left c).trans
        (sub_eq_self.2 (comp_d P (m + 1) b c)).symm }, LinearMap.ext fun c => ?_⟩
    have h1' : x (H.V 0 c) = x (M.V 0 c) + x (a₁ c) :=
      (congrArg x (LinearMap.congr_fun h1 c)).trans (map_add x _ _)
    change x (H.V 0 c) - (M.u (zl.f (m + 1) c) - b (zl.f (m + 1) c)) =
      x (M.V 0 c) - M.u (zl.f (m + 1) c) + x (a₁ c) + b (zl.f (m + 1) c)
    rw [h1']
    abel

/-- For `x` of degree `1` and `y` of degree `m + 1`, the set of values of `⟨x, y, z⟩` does not
depend on the lifts of `y` and `z`.
Catalogue: ht-con-the-massey-product-classes-c-i-on-the-3-line. -/
theorem exists_masseyTriple_value_congr {P : MinimalFreeResolution k R ε 𝒜} {m s₂ : ℕ}
    {x : Cochain P (0 + 1)} {y : Cochain P (m + 1)} {z : Cochain P s₂}
    {yl yl' : P.CocycleLift (m + 1) y} {zl zl' : P.CocycleLift s₂ z} (M : P.MasseyTriple x yl zl) :
    ∃ M' : P.MasseyTriple x yl' zl', M'.value = M.value := by
  obtain ⟨K, hK⟩ := exists_homotopy_zero yl yl'
  obtain ⟨L, L', hL⟩ := exists_homotopy_succ zl zl' m
  have hK' (c) : P.d 0 (K c) = yl'.f 0 c - yl.f 0 c := LinearMap.congr_fun hK c
  have hL' (c) : P.d (m + 1) (L' c) + L (P.d (s₂ + m) c) = zl'.f (m + 1) c - zl.f (m + 1) c :=
    LinearMap.congr_fun hL c
  let V₀ : Chain P (s₂ + (m + 1 + 0)) →ₗ[R] Chain P (0 + 1) :=
    M.V 0 + K ∘ₗ zl.f (m + 1) + yl'.f (0 + 1) ∘ₗ L'
  let L₀ : Chain P (s₂ + (m + 1 + 0) - 1) →ₗ[R] Chain P (m + 1) := L
  let b : Chain P (s₂ + (m + 1 + 0) - 1) →ₗ[R] Chain P 0 := M.base + yl'.f 0 ∘ₗ L₀
  obtain ⟨H, h1, -⟩ := exists_liftNullHomotopy_extending yl' zl' V₀ b (LinearMap.ext fun c => by
    have e : P.d 0 (M.V 0 c) + M.base (P.d (s₂ + m) c) = yl.f 0 (zl.f (m + 1) c) :=
      LinearMap.congr_fun M.zero c
    change P.d 0 (M.V 0 c + K (zl.f (m + 1) c) + yl'.f (0 + 1) (L' c)) +
      (M.base (P.d (s₂ + m) c) + yl'.f 0 (L (P.d (s₂ + m) c))) = yl'.f 0 (zl'.f (m + 1) c)
    have e' : P.d 0 (yl'.f (0 + 1) (L' c)) = yl'.f 0 (P.d (m + 1) (L' c)) := lift_d yl' 0 (L' c)
    have e'' : yl'.f 0 (P.d (m + 1) (L' c)) + yl'.f 0 (L (P.d (s₂ + m) c)) =
        yl'.f 0 (zl'.f (m + 1) c) - yl'.f 0 (zl.f (m + 1) c) := by
      rw [← map_sub, ← hL', map_add]
    rw [map_add, map_add, e', hK', ← e]
    have := congrArg (· + yl'.f 0 (zl.f (m + 1) c)) e''
    simp only [sub_add_cancel] at this
    rw [← this]
    abel)
  have hx (c) : x (yl'.f (0 + 1) c) = 0 := by
    have h := LinearMap.congr_fun (yonedaProduct_congr yl' yl x) c
    exact h.trans ((LinearMap.congr_fun M.left c).trans (comp_d P (m + 1) M.u c))
  refine ⟨{ H with
    u := M.u + x ∘ₗ K
    left := LinearMap.ext fun c => (hx c).trans (comp_d P (m + 1) (M.u + x ∘ₗ K) c).symm },
    LinearMap.ext fun c => ?_⟩
  have h1' : x (H.V 0 c) = x (M.V 0 c) + x (K (zl.f (m + 1) c)) := by
    refine (congrArg x (LinearMap.congr_fun h1 c)).trans ?_
    change x (M.V 0 c + K (zl.f (m + 1) c) + yl'.f (0 + 1) (L' c)) = _
    rw [map_add, map_add, hx, add_zero]
  have h2 (φ : Cochain P (m + 1)) : φ (zl'.f (m + 1) c) = φ (zl.f (m + 1) c) :=
    LinearMap.congr_fun (yonedaProduct_congr zl' zl φ) c
  change x (H.V 0 c) - (M.u + x ∘ₗ K) (zl'.f (m + 1) c) = x (M.V 0 c) - M.u (zl.f (m + 1) c)
  rw [h2, h1', LinearMap.add_apply, LinearMap.comp_apply]
  abel

section Quadruple

variable {P : MinimalFreeResolution k R ε 𝒜} {a s₁ s₂ : ℕ}
  {w : ({g : ℕ // (g : ℕ∞) < P.rank 1} →₀ R) →ₗ[R] (⊤ : Subalgebra k R).HopfQuotient ε}
  {x : Cochain P (a + 1)}
  {xl : P.CocycleLift (a + 1) x}
  {y : Cochain P s₁}
  {yl : P.CocycleLift s₁ y}
  {z : Cochain P s₂}
  {zl : P.CocycleLift s₂ z}

/-- If `⟨w, x, y, z⟩` is defined, then `⟨w, x, y⟩` and `⟨x, y, z⟩` are defined and contain `0`.
Catalogue: ht-con-the-massey-product-class-d0-and-the-family-d-i-on-the-4-line. -/
theorem exists_masseyTriple_value_eq_zero (M : P.MasseyQuadruple w xl yl zl) :
    (∃ L : P.MasseyTriple (r := 0) w xl yl, L.value = 0) ∧
      ∃ L : P.MasseyTriple x yl zl, L.value = 0 := by
  constructor
  · exact ⟨{ M.U with
      u := M.u
      left := M.left }, M.left_massey.trans (P.minimal (s₁ + a) M.t)⟩
  · let b : Chain P (s₁ + a) →ₗ[R] Chain P 0 := M.U.base
    have h (c : Chain P (s₁ + a + 1)) : x (yl.f (a + 1) c) = P.aug (b (P.d (s₁ + a) c)) := by
      have e := congrArg P.aug (LinearMap.congr_fun M.U.zero c)
      have e' : P.aug (xl.f 0 (yl.f (a + 1) c)) = x (yl.f (a + 1) c) :=
        LinearMap.congr_fun xl.aug_comp _
      refine e'.symm.trans (e.symm.trans ?_)
      refine (map_add P.aug _ _).trans ?_
      rw [LinearMap.comp_apply, aug_d, zero_add]
      rfl
    refine ⟨{ M.V with
      u := P.aug ∘ₗ b
      left := LinearMap.ext h }, LinearMap.ext fun c => ?_⟩
    have e := congrArg P.aug (LinearMap.congr_fun M.W_zero c)
    have e' : P.aug (xl.f 0 (M.V.V a c)) = x (M.V.V a c) := LinearMap.congr_fun xl.aug_comp _
    have e'' := LinearMap.congr_fun (comp_boundaryFrom P (s₂ + (s₁ + a)) (P.aug ∘ₗ M.base)) c
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub] at e e''
    rw [aug_d, e'', LinearMap.zero_apply, sub_zero, e'] at e
    exact e.symm

end Quadruple

/-- For `w` and `x` of degree `1` and `y` of degree `m + 1`, the values of `⟨w, x, y, z⟩` may be
changed by `w · a` and by `b · z`, for all classes `a` and `b`.
Catalogue: ht-con-the-massey-product-class-d0-and-the-family-d-i-on-the-4-line. -/
theorem exists_masseyQuadruple_value_add {P : MinimalFreeResolution k R ε 𝒜} {m s₂ : ℕ}
    {w : Cochain P 1} {x : Cochain P (0 + 1)} {xl : P.CocycleLift (0 + 1) x}
    {y : Cochain P (m + 1)} {yl : P.CocycleLift (m + 1) y} {z : Cochain P s₂}
    {zl : P.CocycleLift s₂ z} (M : P.MasseyQuadruple w xl yl zl)
    {a : Cochain P (s₂ + m)} (al : P.CocycleLift (s₂ + m) a)
    (b : Cochain P (m + 1)) :
    ∃ M' : P.MasseyQuadruple w xl yl zl,
      M'.value = M.value + P.yonedaProduct w al + P.yonedaProduct b zl := by
  let a₁ : Chain P (s₂ + (m + 1 + 0)) →ₗ[R] Chain P (0 + 1) := al.f (0 + 1)
  let a₀ : Chain P (s₂ + (m + 1 + 0) - 1) →ₗ[R] Chain P 0 := al.f 0
  refine ⟨{ M with
    t := M.t - b
    left_massey := LinearMap.ext fun c => (LinearMap.congr_fun M.left_massey c).trans
      (sub_eq_self.2 (comp_d P (m + 1) b c)).symm
    W := M.W + a₁
    base := M.base + a₀
    W_zero := LinearMap.ext fun c => ?_ }, LinearMap.ext fun c => ?_⟩
  · have e' : P.d 0 (a₁ c) = a₀ (P.d (s₂ + m) c) := LinearMap.congr_fun (al.comm 0) c
    refine Eq.trans ?_ (LinearMap.congr_fun M.W_zero c)
    change P.d 0 (M.W c + a₁ c) - (M.base (P.d (s₂ + m) c) + a₀ (P.d (s₂ + m) c)) =
      P.d 0 (M.W c) - M.base (P.d (s₂ + m) c)
    rw [map_add, e']
    abel
  · change w (M.W c + a₁ c) - M.u (M.V.V 0 c) - (M.t (zl.f (m + 1) c) - b (zl.f (m + 1) c)) =
      w (M.W c) - M.u (M.V.V 0 c) - M.t (zl.f (m + 1) c) + w (a₁ c) + b (zl.f (m + 1) c)
    rw [map_add]
    abel

/-- The zero map lifts the zero class. -/
noncomputable def zeroLift (P : MinimalFreeResolution k R ε 𝒜) (s : ℕ) : P.CocycleLift s 0 where
  f _ := 0
  aug_comp := LinearMap.comp_zero _
  comm _ := by rw [LinearMap.comp_zero, LinearMap.zero_comp]

/-- The defining system of zeros for `⟨x, 0, z⟩`. -/
noncomputable def zeroSystem {P : MinimalFreeResolution k R ε 𝒜}
    (x : Cochain P (0 + 1)) (s₁ : ℕ) {s₂ : ℕ} {z : Cochain P s₂}
    (zl : P.CocycleLift s₂ z) :
    P.MasseyTriple (r := 0) x (zeroLift P s₁) zl where
  V _ := 0
  base := 0
  zero := LinearMap.ext fun _ => (add_zero _).trans (map_zero (P.d 0))
  succ n := LinearMap.ext fun _ => (add_zero _).trans (map_zero (P.d (n + 1)))
  u := 0
  left := LinearMap.ext fun _ => map_zero x

/-- `⟨x, 0, z⟩` contains `x · a + b · z` for all classes `a` and `b`, on all lifts.
Catalogue: ht-con-the-massey-product-classes-c-i-on-the-3-line. -/
theorem exists_masseyTriple_zero_value_eq {P : MinimalFreeResolution k R ε 𝒜} {m s₂ : ℕ}
    (x : Cochain P (0 + 1)) (yl : P.CocycleLift (m + 1) 0) {z : Cochain P s₂}
    (zl : P.CocycleLift s₂ z) {a : Cochain P (s₂ + m)} (al : P.CocycleLift (s₂ + m) a)
    (b : Cochain P (m + 1)) :
    ∃ M : P.MasseyTriple x yl zl, M.value = P.yonedaProduct x al + P.yonedaProduct b zl := by
  obtain ⟨M, hM⟩ := (exists_masseyTriple_value_iff (zeroSystem x (m + 1) zl) _).2 ⟨a, al, b, rfl⟩
  obtain ⟨M', hM'⟩ := exists_masseyTriple_value_congr (yl' := yl) (zl' := zl) M
  refine ⟨M', hM'.trans (hM.trans (LinearMap.ext fun c => ?_))⟩
  change x 0 - 0 + x (al.f (0 + 1) c) + b (zl.f (m + 1) c) = x (al.f (0 + 1) c) + b (zl.f (m + 1) c)
  rw [map_zero, sub_zero, zero_add]

/-- The defining system of zeros for `⟨w, 0, 0, 0⟩`. -/
noncomputable def zeroQuadruple {P : MinimalFreeResolution k R ε 𝒜}
    (w : Cochain P 1) (s₁ s₂ : ℕ) :
    P.MasseyQuadruple w (a := 0) (zeroLift P 1) (zeroLift P s₁) (zeroLift P s₂) where
  U := (zeroSystem 0 1 (zeroLift P s₁)).toLiftNullHomotopy
  V := (zeroSystem 0 s₁ (zeroLift P s₂)).toLiftNullHomotopy
  u := 0
  left := LinearMap.ext fun _ => map_zero w
  t := 0
  left_massey := LinearMap.ext fun _ => (sub_zero _).trans (map_zero w)
  W := 0
  base := 0
  W_zero := by rw [LinearMap.comp_zero, LinearMap.zero_comp]; rfl

/-- `⟨w, 0, 0, 0⟩` contains `w · a` for all classes `a`, on the lifts `0`.
Catalogue: ht-con-the-massey-product-class-d0-and-the-family-d-i-on-the-4-line. -/
theorem exists_masseyQuadruple_zero_value_eq {P : MinimalFreeResolution k R ε 𝒜} {m s₂ : ℕ}
    (w : Cochain P 1) {a : Cochain P (s₂ + m)} (al : P.CocycleLift (s₂ + m) a) :
    ∃ M : P.MasseyQuadruple w (a := 0) (zeroLift P 1) (zeroLift P (m + 1)) (zeroLift P s₂),
      M.value = P.yonedaProduct w al := by
  obtain ⟨M, hM⟩ := exists_masseyQuadruple_value_add (zeroQuadruple w (m + 1) s₂) al 0
  refine ⟨M, hM.trans (LinearMap.ext fun c => ?_)⟩
  change w 0 - 0 - 0 + w (al.f (0 + 1) c) + 0 = w (al.f (0 + 1) c)
  rw [map_zero, sub_zero, sub_zero, zero_add, add_zero]

end general

section Exterior

open TruncatedPolynomial

/-- Over the exterior algebra `𝔽₂[x]/(x²)` (the subalgebra `⟨Sq¹⟩` of `A` is one), the
generator `h` of `Ext¹` has `h² ≠ 0`. -/
theorem exterior_sq (hl : (res 0).CocycleLift 1 ((res 0).dualCocycle 1 0)) :
    (res 0).yonedaProduct ((res 0).dualCocycle 1 0) hl ≠ 0 := by
  have h : (res 0).yonedaProduct ((res 0).dualCocycle 1 0) hl = (res 0).dualCocycle 2 0 :=
    (yonedaProduct_congr hl (generatorLift 0) _).trans (LinearMap.ext fun f => by
      change (res 0).dualCocycle 1 0 (x 0 ^ 0 • f) = _
      rw [pow_zero, one_smul]
      exact (dualCocycle_apply 1 f).trans (dualCocycle_apply 2 f).symm)
  rw [h]
  exact dualCocycle_ne_zero 0 2

/-- Over `𝔽₂[x]/(x²)`, `⟨h, 0, 0⟩` contains `h² ≠ 0`.
Catalogue: ht-con-the-massey-product-classes-c-i-on-the-3-line. -/
theorem exists_masseyTriple_h_zero_zero (hl : (res 0).CocycleLift 1 ((res 0).dualCocycle 1 0))
    (yl zl : (res 0).CocycleLift 1 0) :
    ∃ M : (res 0).MasseyTriple (r := 0) ((res 0).dualCocycle 1 0) yl zl,
      M.value = (res 0).yonedaProduct ((res 0).dualCocycle 1 0) hl ∧ M.value ≠ 0 := by
  obtain ⟨M, hM⟩ := exists_masseyTriple_zero_value_eq (m := 0) ((res 0).dualCocycle 1 0) yl zl hl 0
  have h : M.value = (res 0).yonedaProduct ((res 0).dualCocycle 1 0) hl :=
    hM.trans ((congrArg (_ + ·) (LinearMap.zero_comp _)).trans (add_zero _))
  exact ⟨M, h, h ▸ exterior_sq hl⟩

/-- Over `𝔽₂[x]/(x²)`, `⟨0, 0, h⟩` contains `h² ≠ 0`.
Catalogue: ht-con-the-massey-product-classes-c-i-on-the-3-line. -/
theorem exists_masseyTriple_zero_zero_h (hl : (res 0).CocycleLift 1 ((res 0).dualCocycle 1 0))
    (yl : (res 0).CocycleLift 1 0) :
    ∃ M : (res 0).MasseyTriple (r := 0) 0 yl hl,
      M.value = (res 0).yonedaProduct ((res 0).dualCocycle 1 0) hl ∧ M.value ≠ 0 := by
  obtain ⟨M, hM⟩ := exists_masseyTriple_zero_value_eq (m := 0) 0 yl hl hl ((res 0).dualCocycle 1 0)
  have h : M.value = (res 0).yonedaProduct ((res 0).dualCocycle 1 0) hl :=
    hM.trans ((congrArg (· + _) (LinearMap.zero_comp _)).trans (zero_add _))
  exact ⟨M, h, h ▸ exterior_sq hl⟩

/-- Over `𝔽₂[x]/(x²)`, `⟨h, 0, 0, 0⟩` contains `h² ≠ 0`.
Catalogue: ht-con-the-massey-product-class-d0-and-the-family-d-i-on-the-4-line. -/
theorem exists_masseyQuadruple_h_zero (hl : (res 0).CocycleLift 1 ((res 0).dualCocycle 1 0))
    (l : (res 0).CocycleLift 1 0) (h0 : ∀ n, l.f n = 0) :
    ∃ M : (res 0).MasseyQuadruple ((res 0).dualCocycle 1 0) (a := 0) l l l,
      M.value = (res 0).yonedaProduct ((res 0).dualCocycle 1 0) hl ∧ M.value ≠ 0 := by
  obtain rfl : l = zeroLift (res 0) 1 := by
    obtain ⟨f, h₁, h₂⟩ := l
    obtain rfl : f = fun _ => 0 := funext h0
    rfl
  obtain ⟨M, h⟩ := exists_masseyQuadruple_zero_value_eq (m := 0) ((res 0).dualCocycle 1 0) hl
  exact ⟨M, h, h ▸ exterior_sq hl⟩

end Exterior

section Truncated

open TruncatedPolynomial

/-- Over `𝔽₂[x]/(xᴺ)`, `N = m + 3`, the maps `xᴺ⁻³` and `0` in turn are a null-homotopy of
the composite of the lift of `h` with itself. -/
noncomputable def truncatedNullHomotopy (m : ℕ) :
    (res (m + 1)).LiftNullHomotopy (generatorLift (m + 1)) (generatorLift (m + 1)) where
  V n := if n % 2 = 0 then x (m + 1) ^ m • LinearMap.id else 0
  base := 0
  zero := by
    rw [LinearMap.zero_comp]
    exact (add_zero _).trans (smul_comp_smul (m + 1) (exponent (m + 1) 0) m ((m + 1) * (0 % 2))
      ((m + 1) * (1 % 2)) (by unfold exponent; omega))
  succ n := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [if_neg (by omega), if_pos h, LinearMap.comp_zero]
      refine (zero_add _).trans (smul_comp_smul (m + 1) m (exponent (m + 1) (1 + (1 + n)))
        ((m + 1) * ((n + 1) % 2)) ((m + 1) * ((1 + (n + 1)) % 2)) ?_)
      unfold exponent
      rw [show (1 + (1 + n)) % 2 = 0 by omega, show (n + 1) % 2 = 1 by omega,
        show (1 + (n + 1)) % 2 = 0 by omega]
      omega
    · rw [if_pos (by omega), if_neg (by omega), LinearMap.zero_comp]
      refine (add_zero _).trans (smul_comp_smul (m + 1) (exponent (m + 1) (n + 1)) m
        ((m + 1) * ((n + 1) % 2)) ((m + 1) * ((1 + (n + 1)) % 2)) ?_)
      unfold exponent
      rw [show (n + 1) % 2 = 0 by omega, show (1 + (n + 1)) % 2 = 1 by omega]
      omega

/-- Over `𝔽₂[x]/(xᴺ)`, `N ≥ 3`, every class of `Ext¹` has product `0` with `h`. -/
theorem truncated_comp_eq_zero (m : ℕ) (φ : Cochain (res (m + 1)) 1) :
    φ ∘ₗ (generatorLift (m + 1)).f 1 = 0 :=
  LinearMap.ext fun c => apply_smul_eq_zero (i := (m + 1) * (1 % 2)) (by omega) φ c

/-- Over `𝔽₂[x]/(xᴺ)`, `N ≥ 3`, `h` has product `0` with every class of `Ext¹`. -/
theorem truncated_comp_eq_zero' (m : ℕ) {a : Cochain (res (m + 1)) 1}
    (al : (res (m + 1)).CocycleLift 1 a) :
    (res (m + 1)).dualCocycle 1 0 ∘ₗ al.f 1 = 0 := by
  refine LinearMap.ext fun c => (dualCocycle_apply 1 (al.f 1 c)).trans ?_
  have h : ((res (m + 1)).d 0 (al.f 1 c)) gen = (x (m + 1) ^ exponent (m + 1) 1 • al.f 0 c :
      {g : ℕ // (g : ℕ∞) < 1} →₀ TruncatedRing (m + 1)) gen :=
    (DFunLike.congr_fun (LinearMap.congr_fun (al.comm 0) c) gen).trans
      (DFunLike.congr_fun (map_smul (al.f 0) (x (m + 1) ^ exponent (m + 1) 1) c) gen)
  exact (Submodule.Quotient.mk_eq_zero _).2 ((mem_hopfQuotientIdeal_iff _).2
    (aug_eq_zero_of_mul_eq (i := m) (t := al.f 0 c gen) (by
      refine Eq.trans h ?_
      rw [show m + 2 = exponent (m + 1) 1 by unfold exponent; omega]
      rfl)))

/-- Over `𝔽₂[x]/(x³)`, `⟨h, h, h⟩` is the one class dual to the generator of `C_2`, not zero.
Catalogue: ht-con-the-massey-product-classes-c-i-on-the-3-line. -/
theorem masseyTriple_truncated (v : Cochain (res 1) 2) :
    (∃ M : (res 1).MasseyTriple (r := 0) ((res 1).dualCocycle 1 0) (generatorLift 1)
      (generatorLift 1), M.value = v) ↔ v = (res 1).dualCocycle 2 0 := by
  let M : (res 1).MasseyTriple (r := 0) ((res 1).dualCocycle 1 0) (generatorLift 1)
      (generatorLift 1) :=
    { truncatedNullHomotopy 0 with
      u := 0
      left := (truncated_comp_eq_zero 0 _).trans (LinearMap.zero_comp _).symm }
  have hM : M.value = (res 1).dualCocycle 2 0 := by
    refine LinearMap.ext fun c => ?_
    change (res 1).dualCocycle 1 0 (x 1 ^ 0 • c) - 0 = _
    rw [sub_zero, pow_zero, one_smul]
    exact (dualCocycle_apply 1 c).trans (dualCocycle_apply 2 c).symm
  have key (a : Cochain (res 1) 1) (al : (res 1).CocycleLift 1 a)
      (b : Cochain (res 1) 1) : M.value + (res 1).yonedaProduct
        ((res 1).dualCocycle 1 0) al + (res 1).yonedaProduct b (generatorLift 1) =
          (res 1).dualCocycle 2 0 :=
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) hM (truncated_comp_eq_zero' 0 al))
      (truncated_comp_eq_zero 0 b)).trans ((add_zero _).trans (add_zero _))
  refine (exists_masseyTriple_value_iff (m := 0) M v).trans ⟨?_, fun h => ?_⟩
  · rintro ⟨a, al, b, rfl⟩
    exact key a al b
  · exact ⟨_, generatorLift 1, 0, h.trans (key _ (generatorLift 1) 0).symm⟩

/-- Over `𝔽₂[x]/(x⁴)`, `⟨h, h, h, h⟩` contains the class dual to the generator of `C_2`.
Catalogue: ht-con-the-massey-product-class-d0-and-the-family-d-i-on-the-4-line. -/
theorem exists_masseyQuadruple_truncated :
    ∃ M : (res 2).MasseyQuadruple ((res 2).dualCocycle 1 0) (a := 0) (generatorLift 2)
      (generatorLift 2) (generatorLift 2), M.value = (res 2).dualCocycle 2 0 := by
  refine ⟨{
    U := truncatedNullHomotopy 1
    V := truncatedNullHomotopy 1
    u := 0
    left := (truncated_comp_eq_zero 1 _).trans (LinearMap.zero_comp _).symm
    t := 0
    left_massey := LinearMap.ext fun c => ?_
    W := x 2 ^ 0 • LinearMap.id
    base := 0
    W_zero := congrArg₂ (· - ·) (smul_comp_smul 2 (exponent 2 0) 0 (2 * (0 % 2)) 1 rfl)
      ((LinearMap.zero_comp _).trans (LinearMap.zero_comp _).symm) }, LinearMap.ext fun c => ?_⟩
  · change (res 2).dualCocycle 1 0 (x 2 ^ 1 • c) - 0 = 0
    rw [sub_zero]
    exact apply_smul_eq_zero one_ne_zero _ c
  · change (res 2).dualCocycle 1 0 (x 2 ^ 0 • c) - 0 - 0 = _
    rw [sub_zero, sub_zero, pow_zero, one_smul]
    exact (dualCocycle_apply 1 c).trans (dualCocycle_apply 2 c).symm

end Truncated

end ComplementaryLemmas.SphereSanity

namespace SteenrodAlgebra.SphereSanity

section two

variable (P : SteenrodAlgebra.MinimalResolution)

/-- `h_j` is `[1]` on every generator of `C_1` of internal degree `2^j`.
Catalogue: ht-not-adams-element-h-i-2. -/
theorem adamsH_single_of_deg (j : ℕ) (g : {g : ℕ // (g : ℕ∞) < P.rank 1}) (h : P.deg 1 g = 2 ^ j) :
    P.adamsH j (single g 1) = Submodule.Quotient.mk 1 := by
  rw [MinimalResolution.adamsH, degreeClass_single, if_pos h]

/-- `h_j` vanishes on every generator of `C_1` of internal degree other than `2^j`.
Catalogue: ht-not-adams-element-h-i-2. -/
theorem adamsH_single_of_ne (j : ℕ) (g : {g : ℕ // (g : ℕ∞) < P.rank 1}) (h : P.deg 1 g ≠ 2 ^ j) :
    P.adamsH j (single g 1) = 0 := by
  rw [MinimalResolution.adamsH, degreeClass_single, if_neg h]

/-- On a generator of degree `1` (dual to `Sq¹`), `h_0` is nonzero and `h_1` vanishes: `h_0` lives
in `Ext^{1,1}`, not `Ext^{1,2}`.
Catalogue: ht-not-adams-element-h-i-2. -/
theorem adamsH_zero_ne_zero (g : {g : ℕ // (g : ℕ∞) < P.rank 1}) (h : P.deg 1 g = 1) :
    P.adamsH 0 (single g 1) ≠ 0 ∧ P.adamsH 1 (single g 1) = 0 := by
  refine ⟨?_, adamsH_single_of_ne P 1 g (by rw [h]; decide)⟩
  rw [adamsH_single_of_deg P 0 g (by rw [h]; rfl)]
  exact mk_one_ne_zero

/-- A defining system for `c_i = ⟨h_{i+1}, h_i, h_{i+2}²⟩` exists exactly when `h_{i+1} h_i = 0` and
`h_i h_{i+2}² = 0`.
Catalogue: ht-con-the-massey-product-classes-c-i-on-the-3-line. -/
theorem adamsC_relations (i : ℕ) (yl : P.CocycleLift 1 (P.adamsH i))
    {l : P.CocycleLift 1 (P.adamsH (i + 2))}
    (zl : P.CocycleLift (1 + 1) (P.yonedaProduct (P.adamsH (i + 2)) l)) :
    Nonempty (P.MasseyTriple (r := 0) (P.adamsH (i + 1)) yl zl) ↔
      P.yonedaProduct (P.adamsH (i + 1)) yl = 0 ∧ P.yonedaProduct (P.adamsH i) zl = 0 :=
  ComplementaryLemmas.SphereSanity.nonempty_masseyTriple_iff _ yl zl

/-- `c_i` does not depend on the defining system, nor on the lifts of `h_i` and `h_{i+2}²`, if
`h_{i+1} · Ext²` and `Ext¹ · h_{i+2}²` are zero in internal degree `11·2^i`.
Catalogue: ht-con-the-massey-product-classes-c-i-on-the-3-line. -/
theorem adamsC_eq (i : ℕ) {yl yl' : P.CocycleLift 1 (P.adamsH i)}
    {l : P.CocycleLift 1 (P.adamsH (i + 2))}
    {zl zl' : P.CocycleLift (1 + 1) (P.yonedaProduct (P.adamsH (i + 2)) l)}
    (hx : ∀ a (al : P.CocycleLift 2 a),
      P.degreePart 3 (11 * 2 ^ i) (P.yonedaProduct (P.adamsH (i + 1)) al) = 0)
    (hz : ∀ b : ComplementaryLemmas.MasseyProduct.Cochain P 1, P.degreePart 3 (11 * 2 ^ i) (P.yonedaProduct b zl') = 0)
    (M : P.MasseyTriple (P.adamsH (i + 1)) yl zl) (M' : P.MasseyTriple (P.adamsH (i + 1)) yl' zl') :
    P.adamsC i M = P.adamsC i M' := by
  obtain ⟨N, hN⟩ := ComplementaryLemmas.SphereSanity.exists_masseyTriple_value_congr (m := 0) (yl' := yl')
    (zl' := zl') M
  obtain ⟨a, al, b, hv⟩ :=
    (ComplementaryLemmas.SphereSanity.exists_masseyTriple_value_iff (m := 0) M' N.value).1 ⟨N, rfl⟩
  refine (congrArg (P.degreePart 3 (11 * 2 ^ i)) (hN.symm.trans hv)).trans
    ((degreePart_add P 3 _ _ _).trans (((congrArg₂ (· + ·) (degreePart_add P 3 _ _ _)
      (hz b)).trans (add_zero _)).trans ?_))
  exact (congrArg (_ + ·) (hx a al)).trans (add_zero _)

/-- On a generator of internal degree `11·2^i`, `c_i` is the value of the Massey product
`⟨h_{i+1}, h_i, h_{i+2}²⟩` on the defining system, not a product of the entries.
Catalogue: ht-con-the-massey-product-classes-c-i-on-the-3-line. -/
theorem adamsC_single_of_deg (i : ℕ) {yl : P.CocycleLift 1 (P.adamsH i)}
    {l : P.CocycleLift 1 (P.adamsH (i + 2))}
    {zl : P.CocycleLift (1 + 1) (P.yonedaProduct (P.adamsH (i + 2)) l)}
    (M : P.MasseyTriple (P.adamsH (i + 1)) yl zl) (g : {g : ℕ // (g : ℕ∞) < P.rank 3})
    (hg : P.deg 3 g = 11 * 2 ^ i) :
    P.adamsC i M (single g 1) = (P.adamsH (i + 1) ∘ₗ M.V 0 - M.u ∘ₗ zl.f 1) (single g 1) := by
  rw [MinimalResolution.adamsC, degreePart_single, if_pos hg]
  rfl

/-- `c_i ∈ Ext^{3,11·2^i}`: it vanishes on every generator of `C_3` of another internal degree.
Catalogue: ht-con-the-massey-product-classes-c-i-on-the-3-line. -/
theorem adamsC_single_of_ne (i : ℕ) {yl : P.CocycleLift 1 (P.adamsH i)}
    {l : P.CocycleLift 1 (P.adamsH (i + 2))}
    {zl : P.CocycleLift (1 + 1) (P.yonedaProduct (P.adamsH (i + 2)) l)}
    (M : P.MasseyTriple (P.adamsH (i + 1)) yl zl) (g : {g : ℕ // (g : ℕ∞) < P.rank 3})
    (hg : P.deg 3 g ≠ 11 * 2 ^ i) : P.adamsC i M (single g 1) = 0 := by
  rw [MinimalResolution.adamsC, degreePart_single, if_neg hg]

/-- A defining system for `d_i = ⟨h_i, h_{i+1}, h_{i+2}, c_i⟩` forces `⟨h_i, h_{i+1}, h_{i+2}⟩` and
`⟨h_{i+1}, h_{i+2}, c_i⟩` to be defined and to contain `0`.
Catalogue: ht-con-the-massey-product-class-d0-and-the-family-d-i-on-the-4-line. -/
theorem adamsD_relations (i : ℕ) {yl : P.CocycleLift 1 (P.adamsH i)}
    {l : P.CocycleLift 1 (P.adamsH (i + 2))}
    {zl : P.CocycleLift (1 + 1) (P.yonedaProduct (P.adamsH (i + 2)) l)}
    {Mc : P.MasseyTriple (P.adamsH (i + 1)) yl zl} {xl : P.CocycleLift 1 (P.adamsH (i + 1))}
    {yl' : P.CocycleLift 1 (P.adamsH (i + 2))} {cl : P.CocycleLift 3 (P.adamsC i Mc)}
    (M : P.MasseyQuadruple (P.adamsH i) xl yl' cl) :
    (∃ L : P.MasseyTriple (r := 0) (P.adamsH i) xl yl', L.value = 0) ∧
      ∃ L : P.MasseyTriple (r := 0) (P.adamsH (i + 1)) yl' cl, L.value = 0 :=
  ComplementaryLemmas.SphereSanity.exists_masseyTriple_value_eq_zero M

/-- `d_i ∈ Ext^{4,18·2^i}`: it vanishes on every generator of `C_4` of another internal degree,
and on one of degree `18·2^i` it is the value of the fourfold Massey product.
Catalogue: ht-con-the-massey-product-class-d0-and-the-family-d-i-on-the-4-line. -/
theorem adamsD_single (i : ℕ) {yl : P.CocycleLift 1 (P.adamsH i)}
    {l : P.CocycleLift 1 (P.adamsH (i + 2))}
    {zl : P.CocycleLift (1 + 1) (P.yonedaProduct (P.adamsH (i + 2)) l)}
    {Mc : P.MasseyTriple (P.adamsH (i + 1)) yl zl} {xl : P.CocycleLift 1 (P.adamsH (i + 1))}
    {yl' : P.CocycleLift 1 (P.adamsH (i + 2))} {cl : P.CocycleLift 3 (P.adamsC i Mc)}
    (M : P.MasseyQuadruple (P.adamsH i) xl yl' cl) (g : {g : ℕ // (g : ℕ∞) < P.rank 4}) :
    (P.deg 4 g ≠ 18 * 2 ^ i → P.adamsD i M (single g 1) = 0) ∧
      (P.deg 4 g = 18 * 2 ^ i → P.adamsD i M (single g 1) =
        (P.adamsH i ∘ₗ M.W - M.u ∘ₗ M.V.V 0 - M.t ∘ₗ cl.f 1) (single g 1)) := by
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · rw [MinimalResolution.adamsD, degreePart_single, if_neg hg]
  · rw [MinimalResolution.adamsD, degreePart_single, if_pos hg]
    rfl

end two

section odd

variable {p : ℕ} [Fact p.Prime]
  (P : MinimalFreeResolution (ZMod p) (SteenrodAlgebra p) (augmentation p) (homogeneous p))
  (hp : p ≠ 2) (hP : IsNormalized P)

/-- `q = 2p - 2 ≥ 2`. -/
theorem two_le_q : 2 ≤ 2 * p - 2 := by
  have := (Fact.out : p.Prime).two_le; omega

/-- `a` is nonzero on a generator of `C_1` of degree `1` and vanishes on every generator of
degree `pⁱq`: `a = [τ₀]` is not any `h_i`.
Catalogue: ht-not-adams-element-h-i. -/
theorem adamsA_single (g : {g : ℕ // (g : ℕ∞) < P.rank 1}) :
    (P.deg 1 g = 1 → adamsA P hp hP (single g 1) ≠ 0) ∧
      ∀ i, P.deg 1 g = p ^ i * (2 * p - 2) → adamsA P hp hP (single g 1) = 0 := by
  refine ⟨fun h => ?_, fun i h => ?_⟩
  · rw [adamsA, degreeClass_single, if_pos h]; exact mk_one_ne_zero
  · rw [adamsA, degreeClass_single, if_neg]
    rw [h]
    have := Nat.mul_le_mul (Nat.one_le_pow i p (Fact.out : p.Prime).pos) (two_le_q (p := p))
    omega

/-- `h_i` is nonzero on a generator of degree `pⁱq`, and vanishes on one of degree `pʲq`, `j ≠ i`
(so `h_0` and `h_1` are distinct, `h_0 ∈ Ext^{1,q}`).
Catalogue: ht-not-adams-element-h-i. -/
theorem adamsHOdd_single (i j : ℕ) (g : {g : ℕ // (g : ℕ∞) < P.rank 1})
    (h : P.deg 1 g = p ^ j * (2 * p - 2)) :
    (i = j → adamsHOdd P hp hP i (single g 1) ≠ 0) ∧
      (i ≠ j → adamsHOdd P hp hP i (single g 1) = 0) := by
  refine ⟨fun hij => ?_, fun hij => ?_⟩
  · rw [adamsHOdd, degreeClass_single, if_pos (hij ▸ h)]; exact mk_one_ne_zero
  · rw [adamsHOdd, degreeClass_single, if_neg]; rw [h]
    intro he
    have hq : 0 < 2 * p - 2 := lt_of_lt_of_le two_pos (two_le_q (p := p))
    exact hij (Nat.pow_right_injective (Fact.out : p.Prime).two_le
      (Nat.eq_of_mul_eq_mul_right hq he)).symm

/-- `b_i` is nonzero on a generator of `C_2` of degree `p^{i+1}q` and vanishes on one of degree
`pⁱq`.
Catalogue: ht-con-the-class-b-i-on-the-2-line-of-the-odd-primary-adams-e2-page. -/
theorem adamsB_single (i : ℕ) (g : {g : ℕ // (g : ℕ∞) < P.rank 2}) :
    (P.deg 2 g = p ^ (i + 1) * (2 * p - 2) → adamsB P hp hP i (single g 1) ≠ 0) ∧
      (P.deg 2 g = p ^ i * (2 * p - 2) → adamsB P hp hP i (single g 1) = 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [adamsB, degreeClass_single, if_pos h]; exact mk_one_ne_zero
  · rw [adamsB, degreeClass_single, if_neg]; rw [h]
    intro he
    have hq : 0 < 2 * p - 2 := lt_of_lt_of_le two_pos (two_le_q (p := p))
    have := Nat.pow_right_injective (Fact.out : p.Prime).two_le
      (Nat.eq_of_mul_eq_mul_right hq he)
    omega

/-- Normalised value: `a` is `1` (not a unit multiple) on every generator it does not kill, and
the boundary of such a generator is `β s*_0` modulo decomposables.
Catalogue: ht-not-adams-element-h-i. -/
theorem adamsA_normalized (g : {g : ℕ // (g : ℕ∞) < P.rank 1})
    (h : adamsA P hp hP (single g 1) ≠ 0) :
    adamsA P hp hP (single g 1) = Submodule.Quotient.mk 1 ∧ ∀ g₀, P.d 0 (single g 1) g₀ -
      (if (g₀ : ℕ) = 0 then bockstein p else 0) ∈
        LinearMap.ker (augmentation p).toLinearMap ^ 2 := by
  rw [adamsA, degreeClass_single] at h ⊢
  split_ifs at h ⊢ with hg
  · exact ⟨rfl, hP.2.1 g hg⟩
  · exact absurd rfl h

/-- Normalised value: `h_i` is `1` on every generator it does not kill, and the boundary of such a
generator is `P^{pⁱ} s*_0` modulo decomposables.
Catalogue: ht-not-adams-element-h-i. -/
theorem adamsHOdd_normalized (i : ℕ) (g : {g : ℕ // (g : ℕ∞) < P.rank 1})
    (h : adamsHOdd P hp hP i (single g 1) ≠ 0) :
    adamsHOdd P hp hP i (single g 1) = Submodule.Quotient.mk 1 ∧ ∀ g₀, P.d 0 (single g 1) g₀ -
      (if (g₀ : ℕ) = 0 then power p (p ^ i) else 0) ∈
        LinearMap.ker (augmentation p).toLinearMap ^ 2 := by
  rw [adamsHOdd, degreeClass_single] at h ⊢
  split_ifs at h ⊢ with hg
  · exact ⟨rfl, hP.2.2.1 i g hg⟩
  · exact absurd rfl h

/-- `a` and every `h_i` are disjointly supported: no generator of `C_1` is seen by both.
Catalogue: ht-not-adams-element-h-i. -/
theorem adamsA_adamsHOdd_disjoint (i : ℕ) (g : {g : ℕ // (g : ℕ∞) < P.rank 1}) :
    adamsA P hp hP (single g 1) = 0 ∨ adamsHOdd P hp hP i (single g 1) = 0 := by
  by_cases hg : P.deg 1 g = 1
  · right
    rw [adamsHOdd, degreeClass_single, if_neg]
    rw [hg]
    have := Nat.mul_le_mul (Nat.one_le_pow i p (Fact.out : p.Prime).pos) (two_le_q (p := p))
    omega
  · left
    rw [adamsA, degreeClass_single, if_neg hg]

/-- Normalised value: `b_i` is `1` on every generator of `C_2` it does not kill, and the boundary
of such a generator has coefficient `P^{pⁱ(p-1)}` modulo `I^p` on each `h_i`-generator of `C_1`.
Catalogue: ht-con-the-class-b-i-on-the-2-line-of-the-odd-primary-adams-e2-page. -/
theorem adamsB_normalized (i : ℕ) (g : {g : ℕ // (g : ℕ∞) < P.rank 2})
    (h : adamsB P hp hP i (single g 1) ≠ 0) :
    adamsB P hp hP i (single g 1) = Submodule.Quotient.mk 1 ∧
      ∀ g' : {g : ℕ // (g : ℕ∞) < P.rank 1}, P.deg 1 g' = p ^ i * (2 * p - 2) →
        P.d 1 (single g 1) g' - power p (p ^ i * (p - 1)) ∈
          LinearMap.ker (augmentation p).toLinearMap ^ p := by
  rw [adamsB, degreeClass_single] at h ⊢
  split_ifs at h ⊢ with hg
  · exact ⟨rfl, hP.2.2.2 i g hg⟩
  · exact absurd rfl h

/-- `b_i ∈ Ext^{2,p^{i+1}q}`: it vanishes on every generator of `C_2` of another internal degree;
degenerate case: if `C_2` has no generator of that degree, `b_i = 0`.
Catalogue: ht-con-the-class-b-i-on-the-2-line-of-the-odd-primary-adams-e2-page. -/
theorem adamsB_single_of_ne (i : ℕ) :
    (∀ g : {g : ℕ // (g : ℕ∞) < P.rank 2}, P.deg 2 g ≠ p ^ (i + 1) * (2 * p - 2) →
      adamsB P hp hP i (single g 1) = 0) ∧
    ((∀ g : {g : ℕ // (g : ℕ∞) < P.rank 2}, P.deg 2 g ≠ p ^ (i + 1) * (2 * p - 2)) →
      adamsB P hp hP i = 0) := by
  have h₁ : ∀ g : {g : ℕ // (g : ℕ∞) < P.rank 2}, P.deg 2 g ≠ p ^ (i + 1) * (2 * p - 2) →
      adamsB P hp hP i (single g 1) = 0 := fun g hg => by
    rw [adamsB, degreeClass_single, if_neg hg]
  refine ⟨h₁, fun h => Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_⟩
  simpa using h₁ g (h g)

/-- The augmentation is part of the normalisation: when it is multiplied by an element of `𝔽_p`
other than `1`, the resolution is no longer normalised.
Catalogue: ht-not-adams-element-h-i. -/
theorem not_isNormalized_of_aug (hP : IsNormalized P)
    (Q : MinimalFreeResolution (ZMod p) (SteenrodAlgebra p) (augmentation p) (homogeneous p))
    (h : P.rank 0 = Q.rank 0) (c : ZMod p) (hc : c ≠ 1)
    (haug : ∀ g : {g : ℕ // (g : ℕ∞) < P.rank 0}, Q.aug (single ⟨g, g.2.trans_eq h⟩ 1) =
      algebraMap (ZMod p) (SteenrodAlgebra p) c • P.aug (single g 1)) : ¬ IsNormalized Q := by
  intro hQ
  obtain ⟨g, hg⟩ := ComplementaryLemmas.SteenrodOdd.exists_bottom P
  have h1 := (hQ.1 ⟨g, g.2.trans_eq h⟩ hg).symm.trans (haug g)
  rw [hP.1 g hg, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at h1
  have h2 := aug_ideal_apply h1
  rw [smul_eq_mul, mul_one, map_sub, map_one, AlgHom.commutes, sub_eq_zero] at h2
  exact hc h2.symm

/-- The functional `τ₀`, the coefficient of `β`, is primitive of degree `1`. -/
theorem isPrimitive_bq (hp : p ≠ 2) : ComplementaryLemmas.SteenrodOdd.IsPrimitive (Sanity.bq p) 1 :=
  .of_generators (by simp [Sanity.bq_bockstein]) (fun h => absurd rfl h)
    (fun n => by rw [Sanity.bq_power, Sanity.bqGen_odd hp]; split_ifs <;> simp)
    fun n h => by rw [Sanity.bq_power, Sanity.bqGen_odd hp]; split_ifs <;> simp

/-- `a` is the class of `τ₀`: on `c ∈ C_1` with `∂c = Σ r_g s*_g` its value is `Σ τ₀(r_g) ε(s*_g)`,
where `τ₀` takes the coefficient of `β`.
Catalogue: ht-not-adams-element-h-i. -/
theorem adamsA_apply (c : ComplementaryLemmas.MasseyProduct.Chain P 1) :
    adamsA P hp hP c = ComplementaryLemmas.SteenrodOdd.evalBottom P (Sanity.bq p) (P.d 0 c) :=
  ComplementaryLemmas.SteenrodOdd.degreeClass_eq P (isPrimitive_bq hp)
    (by simp [Sanity.bq_bockstein]) hP.1 hP.2.1 c

/-- `h_i` is the class of `ξ₁^{pⁱ}`: on `c ∈ C_1` with `∂c = Σ r_g s*_g` its value is
`Σ ξ₁^{pⁱ}(r_g) ε(s*_g)`, where `ξ₁^{pⁱ}` takes the coefficient of `P^{pⁱ}`.
Catalogue: ht-not-adams-element-h-i. -/
theorem adamsHOdd_apply (i : ℕ) (c : ComplementaryLemmas.MasseyProduct.Chain P 1) :
    adamsHOdd P hp hP i c =
      ComplementaryLemmas.SteenrodOdd.evalBottom P (ComplementaryLemmas.SteenrodOdd.powerHom hp i) (P.d 0 c) :=
  ComplementaryLemmas.SteenrodOdd.degreeClass_eq P (ComplementaryLemmas.SteenrodOdd.isPrimitive_powerHom hp i)
    (by simp [ComplementaryLemmas.SteenrodOdd.powerHom_power, ComplementaryLemmas.SteenrodOdd.powerGen,
      (Fact.out : p.Prime).ne_zero]) hP.1 (hP.2.2.1 i) c

/-- **The classes `a` and `h_i` do not depend on the normalised resolution**: a chain map over the
identity of `𝔽_p` takes those of one to those of the other.
Catalogue: ht-not-adams-element-h-i. -/
theorem adamsA_adamsHOdd_comp
    {Q : MinimalFreeResolution (ZMod p) (SteenrodAlgebra p) (augmentation p) (homogeneous p)}
    (hQ : IsNormalized Q) (f : ∀ n, ComplementaryLemmas.MasseyProduct.Chain Q n →ₗ[SteenrodAlgebra p]
      ComplementaryLemmas.MasseyProduct.Chain P n) (haug : P.aug ∘ₗ f 0 = Q.aug)
    (hd : P.d 0 ∘ₗ f 1 = f 0 ∘ₗ Q.d 0) :
    adamsA P hp hP ∘ₗ f 1 = adamsA Q hp hQ ∧
      ∀ i, adamsHOdd P hp hP i ∘ₗ f 1 = adamsHOdd Q hp hQ i := by
  have hd' (c) : P.d 0 (f 1 c) = f 0 (Q.d 0 c) := LinearMap.congr_fun hd c
  refine ⟨LinearMap.ext fun c => ?_, fun i => LinearMap.ext fun c => ?_⟩
  · rw [LinearMap.comp_apply, adamsA_apply, adamsA_apply, hd']
    exact ComplementaryLemmas.SteenrodOdd.evalBottom_map P Q (isPrimitive_bq hp) _
      haug _ (ComplementaryLemmas.SteenrodOdd.augmentation_d Q 0 c)
  · rw [LinearMap.comp_apply, adamsHOdd_apply, adamsHOdd_apply, hd']
    exact ComplementaryLemmas.SteenrodOdd.evalBottom_map P Q
      (ComplementaryLemmas.SteenrodOdd.isPrimitive_powerHom hp i) _ haug _
      (ComplementaryLemmas.SteenrodOdd.augmentation_d Q 0 c)

end odd

section translate

variable {Γ : Type*} [Ring Γ] [Bialgebra (ZMod 2) Γ] [Coalgebra.IsCocomm (ZMod 2) Γ]
  {𝒜 : ℕ → Submodule (ZMod 2) Γ} {C : ℕ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, Module Γ (C n)]
  [∀ n, Module (ZMod 2) (C n)] [∀ n, IsScalarTower (ZMod 2) Γ (C n)]
  (S : Bialgebra.ExtSquaring 𝒜 C) {s : ℕ} (a : C s →ₗ[ZMod 2] ZMod 2)

/-- Degenerate: `a_0 = a`.
Catalogue: ht-def-sq-0-translated-classes-a-i-for-a-in-r-m-t-x-y. -/
theorem sqZeroTranslate_zero : S.sqZeroTranslate a 0 = a := rfl

/-- `a_{i+1} = Sq⁰(a_i)`.
Catalogue: ht-def-sq-0-translated-classes-a-i-for-a-in-r-m-t-x-y. -/
theorem sqZeroTranslate_succ (i : ℕ) :
    S.sqZeroTranslate a (i + 1) = S.diagonal.sq 0 (S.sqZeroTranslate a i) :=
  Function.iterate_succ_apply' _ i a

/-- The translates of the zero cocycle are zero: `Sq⁰ 0 = 0`.
Catalogue: ht-def-sq-0-translated-classes-a-i-for-a-in-r-m-t-x-y. -/
theorem sqZeroTranslate_zero_class (i : ℕ) :
    S.sqZeroTranslate (0 : C s →ₗ[ZMod 2] ZMod 2) i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [sqZeroTranslate_succ, ih]
    simp [Bialgebra.SquaringDiagonal.sq]

/-- Degree doubling: if `a` has internal degree `t` (it vanishes on `gr s t'`, `t' ≠ t`), then `a_i`
has internal degree `2^i t`.
Catalogue: ht-def-sq-0-translated-classes-a-i-for-a-in-r-m-t-x-y. -/
theorem sqZeroTranslate_degree {t : ℕ} (ha : ∀ t', t' ≠ t → ∀ c ∈ S.gr s t', a c = 0) (i : ℕ) :
    ∀ t', t' ≠ 2 ^ i * t → ∀ c ∈ S.gr s t', S.sqZeroTranslate a i c = 0 := by
  induction i with
  | zero => simpa [sqZeroTranslate_zero] using ha
  | succ i ih =>
    intro t' ht' c hc
    rw [sqZeroTranslate_succ]
    have h2 : 2 ^ (i + 1) * t = 2 * (2 ^ i * t) := by ring
    rw [h2] at ht'
    set b := S.sqZeroTranslate a i
    let F := LinearMap.mul' (ZMod 2) (ZMod 2) ∘ₗ TensorProduct.map b b
    have key : (⨆ u ∈ Finset.antidiagonal t', Submodule.map₂
        (TensorProduct.mk (ZMod 2) (C s) (C s)) (S.gr s u.1) (S.gr s u.2)) ≤ LinearMap.ker F := by
      refine iSup₂_le fun u hu => Submodule.map₂_le.2 fun m hm n hn => ?_
      rw [Finset.mem_antidiagonal] at hu
      simp only [LinearMap.mem_ker, F, LinearMap.comp_apply, TensorProduct.mk_apply,
        TensorProduct.map_tmul, LinearMap.mul'_apply]
      by_cases h1 : u.1 = 2 ^ i * t
      · rw [ih u.2 (by generalize 2 ^ i * t = m at *; omega) n hn, mul_zero]
      · rw [ih u.1 h1 m hm, zero_mul]
    exact key (S.diagonal.D_mem_gr (s - 0) (s + 0) s s t' c hc)

/-- `Sq⁰`-translates of a `Γ`-linear cochain stay `Γ`-linear, so the translates of a cocycle of
`Hom_Γ(C_s, 𝔽₂)` are again classes in `Ext`.
Catalogue: ht-def-sq-0-translated-classes-a-i-for-a-in-r-m-t-x-y. -/
theorem sqZeroTranslate_mem_equivariantCochains (ha : a ∈ Bialgebra.equivariantCochains Γ (C s))
    (i : ℕ) : S.sqZeroTranslate a i ∈ Bialgebra.equivariantCochains Γ (C s) := by
  induction i with
  | zero => exact ha
  | succ i ih =>
    rw [sqZeroTranslate_succ]
    exact Bialgebra.SteenrodOperationSanity.sq_mem_equivariantCochains S.diagonal 0 ih

end translate

end SteenrodAlgebra.SphereSanity
