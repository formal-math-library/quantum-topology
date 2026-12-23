/-
Stability of a subspace of a module under the rank-one Demazure–Lusztig operators at a classical
parameter.
-/
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Tower
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Rank-one Demazure–Lusztig operators at `q ^ 2 = 1`

Let `V` be a module over a commutative algebra that contains `X ^ ±1`, `Y ^ ±1` and the inverse of
`δ = X - X⁻¹`, with a map `s` that inverts `X` and `Y` semilinearly, and let `I` be a subspace of
vectors fixed by `s` that is stable under `X + X⁻¹`, `Y + Y⁻¹` and `(Y - Y⁻¹) / δ`. Then `X ^ ±1`,
`s` and the operators `v ↦ c • v + (t - c) • Y⁻¹ • s v`, for `c = (τ X + κ) / δ`, keep a subspace
`N ⊇ I` whose symmetrisation lies in `I`: it is `I + δ I + (2 - Y - Y⁻¹) / δ I`.

## Main results

* `DAHA.RankOne.exists_submodule_classical_stable`
* `DAHA.RankOne.symmetrized_smul_mem`: for elements of an algebra with the relations of the
  classical crossed product, the symmetrised operators keep `I`.
-/

namespace DAHA.RankOne

/-- A subspace above `I`, stable under `X ^ ±1`, the involution and the classical Demazure–Lusztig
operators, with symmetrisation inside `I`, when `I` is stable under `X + X⁻¹`, `Y + Y⁻¹` and
`(Y - Y⁻¹) / (X - X⁻¹)`. -/
theorem exists_submodule_classical_stable {R L V : Type*} [CommRing R] [Invertible (2 : R)]
    [CommRing L] [Algebra R L] [AddCommGroup V] [Module R V] [Module L V] [IsScalarTower R L V]
    (s : V →ₗ[R] V) {X Xi Y Yi di : L} (hX : X * Xi = 1) (hY : Y * Yi = 1)
    (hdi : di * (X - Xi) = 1) (hsX : ∀ v, s (X • v) = Xi • s v) (hsXi : ∀ v, s (Xi • v) = X • s v)
    (hsY : ∀ v, s (Y • v) = Yi • s v) (hsYi : ∀ v, s (Yi • v) = Y • s v)
    (hsdi : ∀ v, s (di • v) = -(di • s v))
    (I : Submodule R V) (hI : ∀ v ∈ I, s v = v) (hx : ∀ v ∈ I, (X + Xi) • v ∈ I)
    (hy : ∀ v ∈ I, (Y + Yi) • v ∈ I) (hw : ∀ v ∈ I, ((Y - Yi) * di) • v ∈ I) :
    ∃ N : Submodule R V, I ≤ N ∧ ∀ v ∈ N, X • v ∈ N ∧ Xi • v ∈ N ∧ s v ∈ N ∧
      (∀ t τ κ : R, ((τ • X + κ • 1) * di) • v +
        (t • 1 - (τ • X + κ • 1) * di) • Yi • s v ∈ N) ∧ v + s v ∈ I := by
  set δ := X - Xi with hδ
  set w := (Y - Yi) * di with hw'
  set η := Y + Yi with hη
  set h : L := algebraMap R L ⅟2 with hh
  have h2 : 2 * h = 1 := by
    rw [hh, ← map_ofNat (algebraMap R L) 2, ← map_mul, mul_invOf_self, map_one]
  have hhI : ∀ v ∈ I, h • v ∈ I := fun v hv => by
    rw [hh, algebraMap_smul]
    exact I.smul_mem _ hv
  have htwo : ∀ v ∈ I, (2 : L) • v ∈ I := fun v hv => by
    rw [two_smul]
    exact add_mem hv hv
  have hηI : ∀ v ∈ I, (2 - η) • v ∈ I := fun v hv => by
    rw [sub_smul]
    exact sub_mem (htwo v hv) (hy v hv)
  have hd : ∀ v ∈ I, δ ^ 2 • v ∈ I := fun v hv => by
    rw [show δ ^ 2 • v = (X + Xi) • (X + Xi) • v - (2 : L) • (2 : L) • v by
      rw [hδ, smul_smul, smul_smul, ← sub_smul]
      congr 1
      linear_combination -4 * hX]
    exact sub_mem (hx _ (hx v hv)) (htwo _ (htwo v hv))
  have hsδ : ∀ v, s (δ • v) = -(δ • s v) := fun v => by
    rw [hδ, sub_smul, map_sub, hsX, hsXi, sub_smul, neg_sub]
  let N : Submodule R V :=
    { carrier := {v | ∃ a ∈ I, ∃ b ∈ I, ∃ c ∈ I, v = a + δ • b + ((2 - η) * di) • c}
      zero_mem' := ⟨0, I.zero_mem, 0, I.zero_mem, 0, I.zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, c, hc, rfl⟩ ⟨a', ha', b', hb', c', hc', rfl⟩
        exact ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', c + c', add_mem hc hc', by module⟩
      smul_mem' := by
        rintro r _ ⟨a, ha, b, hb, c, hc, rfl⟩
        exact ⟨r • a, I.smul_mem r ha, r • b, I.smul_mem r hb, r • c, I.smul_mem r hc, by
          simp [smul_add, smul_comm r]⟩ }
  have hX' : ∀ v ∈ N, X • v ∈ N := by
    rintro _ ⟨a, ha, b, hb, c, hc, rfl⟩
    refine ⟨h • ((X + Xi) • a + δ ^ 2 • b + (2 - η) • c), ?_, h • ((X + Xi) • b + a), ?_,
      h • (X + Xi) • c, ?_, ?_⟩
    · exact hhI _ (add_mem (add_mem (hx _ ha) (hd _ hb)) (hηI _ hc))
    · exact hhI _ (add_mem (hx _ hb) ha)
    · exact hhI _ (hx _ hc)
    · match_scalars
      · linear_combination -X * h2
      · linear_combination -X * δ * h2
      · linear_combination (h * (2 - η)) * hdi - X * (2 - η) * di * h2
  have hXi' : ∀ v ∈ N, Xi • v ∈ N := by
    rintro _ ⟨a, ha, b, hb, c, hc, rfl⟩
    refine ⟨h • ((X + Xi) • a - δ ^ 2 • b - (2 - η) • c), ?_, h • ((X + Xi) • b - a), ?_,
      h • (X + Xi) • c, ?_, ?_⟩
    · exact hhI _ (sub_mem (sub_mem (hx _ ha) (hd _ hb)) (hηI _ hc))
    · exact hhI _ (sub_mem (hx _ hb) ha)
    · exact hhI _ (hx _ hc)
    · match_scalars
      · linear_combination -Xi * h2
      · linear_combination -Xi * δ * h2
      · linear_combination -(h * (2 - η)) * hdi - Xi * (2 - η) * di * h2
  have hsN : ∀ v ∈ N, s v ∈ N ∧ v + s v ∈ I ∧ Yi • s v ∈ N ∧ di • (v - Yi • s v) ∈ N := by
    rintro _ ⟨a, ha, b, hb, c, hc, rfl⟩
    have hsc : s (((2 - η) * di) • c) = -(((2 - η) * di) • c) := by
      rw [mul_comm, mul_smul, hsdi, hη, sub_smul, map_sub, two_smul, map_add, add_smul, map_add,
        hsY, hsYi, hI c hc]
      module
    have hsv : s (a + δ • b + ((2 - η) * di) • c) =
        a + δ • -b + ((2 - η) * di) • -c := by
      rw [map_add, map_add, hsδ, hsc, hI a ha, hI b hb, smul_neg, smul_neg]
    refine ⟨⟨a, ha, -b, neg_mem hb, -c, neg_mem hc, hsv⟩, ?_,
      ⟨h • (η • a + δ ^ 2 • w • b + w • (2 - η) • c), ?_, h • (-(η • b) - w • a), ?_,
        h • -(η • c), ?_, ?_⟩,
      ⟨h • (w • a + (2 : L) • b + η • b - w • w • c), ?_, h • -(w • b), ?_,
        h • (a - w • c), ?_, ?_⟩⟩
    · rw [hsv]
      convert add_mem ha ha using 1
      module
    · exact hhI _ (add_mem (add_mem (hy _ ha) (hd _ (hw _ hb))) (hw _ (hηI _ hc)))
    · exact hhI _ (sub_mem (neg_mem (hy _ hb)) (hw _ ha))
    · exact hhI _ (neg_mem (hy _ hc))
    · rw [hsv]
      match_scalars
      · linear_combination -Yi * h2 + h * (Y - Yi) * hdi
      · linear_combination Yi * δ * h2 - h * (Y - Yi) * δ * hdi
      · linear_combination Yi * (2 - η) * di * h2
    · exact hhI _ (sub_mem (add_mem (add_mem (hw _ ha) (htwo _ hb)) (hy _ hb)) (hw _ (hw _ hc)))
    · exact hhI _ (neg_mem (hw _ hb))
    · exact hhI _ (sub_mem ha (hw _ hc))
    · rw [hsv]
      match_scalars
      · linear_combination -(di * (1 - Yi)) * h2
      · linear_combination -(1 + Yi) * h2 + ((1 + Yi) + h * (Y - Yi)) * hdi
      · linear_combination di ^ 2 * (Y - Yi) * (1 - Yi) * h2 - 2 * di ^ 2 * hY
  refine ⟨N, fun v hv => ⟨v, hv, 0, I.zero_mem, 0, I.zero_mem, by simp⟩, fun v hv => ⟨hX' v hv,
    hXi' v hv, (hsN v hv).1, fun t τ κ => ?_, (hsN v hv).2.1⟩⟩
  have hg := (hsN v hv).2.2.2
  convert add_mem (N.smul_mem t (hsN v hv).2.2.1)
    (add_mem (N.smul_mem τ (hX' _ hg)) (N.smul_mem κ hg)) using 1
  rw [← algebraMap_smul L t (Yi • s v), ← algebraMap_smul L τ (X • _),
    ← algebraMap_smul L κ (di • _),
    Algebra.smul_def τ X, Algebra.smul_def κ (1 : L), Algebra.smul_def t (1 : L)]
  module

/-- The classical Demazure–Lusztig element written with the inverse of `X - X⁻¹`: if the
denominator is `-q (X - X⁻¹)` and the numerator `q m`, the operator is `t g + m δ⁻¹ (1 - g)`. -/
theorem smul_sub_mul_eq {R D : Type*} [CommRing R] [Ring D] [Algebra R D] {q t : R} {g n m u : D}
    (hn : n = q • m) : t • g - n * u * (1 - g) = t • g + m * ((-q) • u) * (1 - g) := by
  rw [hn, neg_smul, mul_neg, neg_mul, ← sub_eq_add_neg, smul_mul_assoc, mul_smul_comm]

/-- In an algebra with commuting `X ^ ±1`, `Y ^ ±1`, `di = 1 / (X - X⁻¹)` and an element `s` that
inverts `X` and `Y`, every symmetrised element of the algebra generated by `X ^ ±1`, `s` and a
Demazure–Lusztig element keeps a subspace `I` of vectors fixed by `s`, stable under `X + X⁻¹`
and `Y + Y⁻¹`, on which `(Y - Y⁻¹) (X - X⁻¹)` has values in the multiples of `(X - X⁻¹) ^ 2`. -/
theorem symmetrized_smul_mem {R D V : Type*} [CommRing R] [Invertible (2 : R)] [Ring D]
    [Algebra R D] [AddCommGroup V] [Module R V] [Module D V] [IsScalarTower R D V]
    {X Xi Y Yi di s : D}
    (hcomm : ∀ a ∈ ({X, Xi, Y, Yi, di} : Set D), ∀ b ∈ ({X, Xi, Y, Yi, di} : Set D),
      a * b = b * a)
    (hX : X * Xi = 1) (hY : Y * Yi = 1) (hdi : di * (X - Xi) = 1)
    (hsX : s * X = Xi * s) (hsXi : s * Xi = X * s) (hsY : s * Y = Yi * s) (hsYi : s * Yi = Y * s)
    (hsdi : s * di = -(di * s)) (I : Submodule R V) (hI : ∀ v ∈ I, s • v = v)
    (hx : ∀ v ∈ I, (X + Xi) • v ∈ I) (hy : ∀ v ∈ I, (Y + Yi) • v ∈ I)
    (hdiv : ∀ v ∈ I, ∃ v' ∈ I, ((X - Xi) ^ 2) • v' = ((Y - Yi) * (X - Xi)) • v)
    (t τ κ : R) {b : D}
    (hb : b ∈ Algebra.adjoin R
      ({X, Xi, s, t • (Yi * s) + (τ • X + κ • 1) * di * (1 - Yi * s)} : Set D))
    {h : R} (hh : h * 2 = 1) {v : V} (hv : v ∈ I) :
    (h • (1 + s) * b * (h • (1 + s))) • v ∈ I := by
  let L := Algebra.adjoin R ({X, Xi, Y, Yi, di} : Set D)
  let : CommRing L :=
    { (inferInstance : Ring L) with
      mul_comm := (Algebra.isMulCommutative_adjoin R hcomm).is_comm.comm }
  let X' : L := ⟨X, Algebra.subset_adjoin (by simp)⟩
  let Xi' : L := ⟨Xi, Algebra.subset_adjoin (by simp)⟩
  let Y' : L := ⟨Y, Algebra.subset_adjoin (by simp)⟩
  let Yi' : L := ⟨Yi, Algebra.subset_adjoin (by simp)⟩
  let di' : L := ⟨di, Algebra.subset_adjoin (by simp)⟩
  have hdi' : di' * (X' - Xi') = 1 := Subtype.ext hdi
  obtain ⟨N, hIN, hN⟩ := exists_submodule_classical_stable (L := L) (Algebra.lsmul R R V s)
    (X := X') (Xi := Xi') (Y := Y') (Yi := Yi') (di := di') (Subtype.ext hX) (Subtype.ext hY) hdi'
    (fun v => show s • X • v = Xi • s • v by rw [smul_smul, hsX, mul_smul])
    (fun v => show s • Xi • v = X • s • v by rw [smul_smul, hsXi, mul_smul])
    (fun v => show s • Y • v = Yi • s • v by rw [smul_smul, hsY, mul_smul])
    (fun v => show s • Yi • v = Y • s • v by rw [smul_smul, hsYi, mul_smul])
    (fun v => show s • di • v = -(di • s • v) by rw [smul_smul, hsdi, neg_smul, mul_smul])
    I hI hx hy (fun v hv => by
      obtain ⟨v', hv', e⟩ := hdiv v hv
      replace e : (X' - Xi') ^ 2 • v' = ((Y' - Yi') * (X' - Xi')) • v := e
      have e' := congrArg (fun v => (di' ^ 2) • v) e
      simp only [smul_smul] at e'
      convert hv' using 1
      calc ((Y' - Yi') * di') • v
          = (di' ^ 2 * ((Y' - Yi') * (X' - Xi'))) • v := by
            congr 1
            linear_combination -(di' * (Y' - Yi')) * hdi'
        _ = (di' ^ 2 * (X' - Xi') ^ 2) • v' := e'.symm
        _ = v' := by rw [← mul_pow, hdi', one_pow, one_smul])
  have hstab : ∀ v ∈ N, b • v ∈ N := by
    induction hb using Algebra.adjoin_induction with
    | mem b hb =>
      intro v hv
      obtain ⟨h₁, h₂, h₃, h₄, -⟩ := hN v hv
      rcases hb with rfl | rfl | rfl | rfl
      · exact h₁
      · exact h₂
      · exact h₃
      · convert h₄ t τ κ using 1
        show _ = ((τ • X' + κ • 1) * di') • v + ((t • 1 - (τ • X' + κ • 1) * di') • Yi' • s • v)
        rw [add_smul, mul_smul _ (1 - _), sub_smul, one_smul, smul_assoc, mul_smul, smul_sub,
          sub_smul, smul_one_smul]
        show _ = ((τ • X + κ • 1) * di) • v +
          (t • (Yi • s • v) - ((τ • X + κ • 1) * di) • Yi • s • v)
        abel
    | algebraMap r =>
      intro v hv
      rw [algebraMap_smul]
      exact N.smul_mem r hv
    | add b c _ _ hb hc =>
      intro v hv
      rw [add_smul]
      exact add_mem (hb v hv) (hc v hv)
    | mul b c _ _ hb hc =>
      intro v hv
      rw [mul_smul]
      exact hb _ (hc v hv)
  have he : ∀ u : V, (h • (1 + s)) • u = h • (u + s • u) := fun u => by
    rw [smul_assoc, add_smul, one_smul]
  rw [mul_assoc, mul_smul, mul_smul, he v, hI v hv, ← two_smul R v, smul_smul h 2 v, hh, one_smul,
    he]
  exact I.smul_mem h (hN _ (hstab v (hIN hv))).2.2.2.2

end DAHA.RankOne
