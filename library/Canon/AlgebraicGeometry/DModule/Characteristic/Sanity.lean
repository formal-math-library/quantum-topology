import Canon.AlgebraicGeometry.DModule.Characteristic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.NoZeroSMulDivisors.Basic
import Mathlib.Algebra.Ring.CharZero

namespace LieAlgebra

variable {R n : Type*} [CommRing R] [LieRing n] [LieAlgebra R n]

section heartGrading

/-- Characterisation: the bracket of `n_♥` is graded, `[n_♥^i, n_♥^j] ⊆ n_♥^{i+j}`.
Catalogue: rt-def-lie-dg-algebra-n-canonical-morphism-brst-algebra. -/
theorem heartBracket_mem_heartGrading {i j : ℤ} {a b : n × n × R}
    (ha : a ∈ heartGrading R n i) (hb : b ∈ heartGrading R n j) :
    heartBracket R n a b ∈ heartGrading R n (i + j) := by
  obtain ⟨x, y, c⟩ := a
  obtain ⟨x', y', c'⟩ := b
  simp only [heartGrading, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq] at ha hb ⊢
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  simp only [heartBracket, LinearMap.mk₂_apply]
  refine ⟨fun h => ?_, fun h => ?_, fun _ => trivial⟩
  · have e1 : ⁅y, x'⁆ = 0 := by
      by_cases hi : i = 0
      · rw [hb1 (by omega), lie_zero]
      · rw [ha2 hi, zero_lie]
    have e2 : ⁅x, y'⁆ = 0 := by
      by_cases hi : i = -1
      · rw [hb2 (by omega), lie_zero]
      · rw [ha1 hi, zero_lie]
    rw [e1, e2, add_zero]
  · have e1 : ⁅y, y'⁆ = 0 := by
      by_cases hi : i = 0
      · rw [hb2 (by omega), lie_zero]
      · rw [ha2 hi, zero_lie]
    have e2 : c • x' = 0 := by
      by_cases hi : i = 1
      · rw [hb1 (by omega), smul_zero]
      · rw [ha3 hi, zero_smul]
    have e3 : c' • x = 0 := by
      by_cases hi : i = -1
      · rw [hb3 (by omega), zero_smul]
      · rw [ha1 hi, smul_zero]
    rw [e1, e2, e3, add_zero, add_zero]

/-- Degenerate case: `n_♥` is concentrated in degrees `-1, 0, 1`.
Catalogue: rt-def-lie-dg-algebra-n-canonical-morphism-brst-algebra. -/
theorem heartGrading_eq_bot {i : ℤ} (h1 : i ≠ -1) (h0 : i ≠ 0) (hp : i ≠ 1) :
    heartGrading R n i = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨x, y, c⟩ hv
  simp only [heartGrading, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq] at hv
  simp [hv.1 h1, hv.2.1 h0, hv.2.2 hp]

/-- Characterisation: the grading exhausts `n_♥ = n_♥^{-1} ⊕ n_♥^0 ⊕ n_♥^1`; in particular the
line `R·Q` is part of `n_♥` (`n_♥ ≠ n_Ω = n_♥ / n_♥^1`).
Catalogue: rt-def-lie-dg-algebra-n-canonical-morphism-brst-algebra. -/
theorem iSup_heartGrading : ⨆ i, heartGrading R n i = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, y, c⟩ -
  have e : ((x, y, c) : n × n × R) = (x, 0, 0) + ((0, y, 0) + (0, 0, c)) := by simp
  rw [e]
  refine add_mem (Submodule.mem_iSup_of_mem (-1) ?_)
    (add_mem (Submodule.mem_iSup_of_mem 0 ?_) (Submodule.mem_iSup_of_mem 1 ?_)) <;>
    simp [heartGrading, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk]

end heartGrading

section heartBracket

/-- Characterisation: `n_♥^0` acts on `n_♥^{-1}` by the adjoint action, `[L_y, ι_x] = ι_[y,x]`.
Catalogue: rt-def-lie-dg-algebra-n-canonical-morphism-brst-algebra. -/
theorem heartBracket_lie_iota (x y : n) :
    heartBracket R n (0, y, 0) (x, 0, 0) = (⁅y, x⁆, 0, 0) := by
  ext <;> simp [heartBracket]

/-- Characterisation: `[Q, ι_x] = [ι_x, Q] = L_x`; the bracket of the two odd elements is
symmetric, and `Ad_Q` restricted to `n_♥^{-1}` is `id_n`.
Catalogue: rt-def-lie-dg-algebra-n-canonical-morphism-brst-algebra. -/
theorem heartBracket_iota_charge (x : n) :
    heartBracket R n (x, 0, 0) (0, 0, 1) = (0, x, 0) ∧
      heartBracket R n (0, 0, 1) (x, 0, 0) = (0, x, 0) := by
  constructor <;> ext <;> simp [heartBracket]

/-- Non-instance: the bracket `heartBracket` on `n_♥` is not alternating. For `x ≠ 0`, the
bracket of `(x, 0, 1)` with itself is nonzero.
Catalogue: rt-def-lie-dg-algebra-n-canonical-morphism-brst-algebra. -/
theorem heartBracket_self_ne_zero {k L : Type*} [Field k] [CharZero k] [LieRing L]
    [LieAlgebra k L] (x : L) (hx : x ≠ 0) :
    heartBracket k L (x, 0, 1) (x, 0, 1) ≠ 0 := by
  intro h
  have h2 : x + x = 0 := by simpa [heartBracket] using congrArg (fun v => v.2.1) h
  rw [← two_smul k x, smul_eq_zero] at h2
  exact hx (h2.resolve_left two_ne_zero)

/-- Characterisation: super-antisymmetry of the bracket of `n_♥`,
`[a, b] = -(-1)^{|a||b|} [b, a]` for homogeneous `a`, `b`.
Catalogue: rt-def-lie-dg-algebra-n-canonical-morphism-brst-algebra. -/
theorem heartBracket_superAntisymm {i j : ℤ} {a b : n × n × R}
    (ha : a ∈ heartGrading R n i) (hb : b ∈ heartGrading R n j) :
    heartBracket R n a b = -((-1 : R) ^ (i * j).natAbs • heartBracket R n b a) := by
  obtain ⟨x, y, c⟩ := a
  obtain ⟨x', y', c'⟩ := b
  simp only [heartGrading, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq] at ha hb
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  rcases (show i = -1 ∨ i = 0 ∨ i = 1 ∨ (i ≠ -1 ∧ i ≠ 0 ∧ i ≠ 1) by omega) with
    rfl | rfl | rfl | ⟨hi1, hi0, hip⟩ <;>
  rcases (show j = -1 ∨ j = 0 ∨ j = 1 ∨ (j ≠ -1 ∧ j ≠ 0 ∧ j ≠ 1) by omega) with
    rfl | rfl | rfl | ⟨hj1, hj0, hjp⟩ <;>
  simp only [ne_eq, not_true_eq_false, not_false_eq_true, forall_const, IsEmpty.forall_iff,
    reduceCtorEq] at ha1 ha2 ha3 hb1 hb2 hb3 <;>
  simp_all [heartBracket]

/-- Characterisation: the super Jacobi identity, `n_♥` is a graded Lie superalgebra:
`[a, [b, c]] = [[a, b], c] + (-1)^{|a||b|} [b, [a, c]]` for homogeneous `a`, `b`.
Catalogue: rt-def-lie-dg-algebra-n-canonical-morphism-brst-algebra. -/
theorem heartBracket_superJacobi {i j : ℤ} {a b : n × n × R} (c : n × n × R)
    (ha : a ∈ heartGrading R n i) (hb : b ∈ heartGrading R n j) :
    heartBracket R n a (heartBracket R n b c) =
      heartBracket R n (heartBracket R n a b) c +
        (-1 : R) ^ (i * j).natAbs • heartBracket R n b (heartBracket R n a c) := by
  have key : ∀ {k : ℤ} {v : n × n × R}, v ∈ heartGrading R n k →
      (k = -1 ∧ v.2.1 = 0 ∧ v.2.2 = 0) ∨ (k = 0 ∧ v.1 = 0 ∧ v.2.2 = 0) ∨
        (k = 1 ∧ v.1 = 0 ∧ v.2.1 = 0) ∨ (v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 = 0) := by
    intro k v hv
    simp only [heartGrading, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    by_cases hm : k = -1
    · exact Or.inl ⟨hm, h2 (by omega), h3 (by omega)⟩
    by_cases h0 : k = 0
    · exact Or.inr (Or.inl ⟨h0, h1 (by omega), h3 (by omega)⟩)
    by_cases hp : k = 1
    · exact Or.inr (Or.inr (Or.inl ⟨hp, h1 (by omega), h2 (by omega)⟩))
    exact Or.inr (Or.inr (Or.inr ⟨h1 hm, h2 h0, h3 hp⟩))
  obtain ⟨x, y, s⟩ := a
  obtain ⟨x', y', t⟩ := b
  obtain ⟨x'', y'', u⟩ := c
  rcases key ha with ⟨rfl, ha2, ha3⟩ | ⟨rfl, ha1, ha3⟩ | ⟨rfl, ha1, ha2⟩ | ⟨ha1, ha2, ha3⟩ <;>
  rcases key hb with ⟨rfl, hb2, hb3⟩ | ⟨rfl, hb1, hb3⟩ | ⟨rfl, hb1, hb2⟩ | ⟨hb1, hb2, hb3⟩ <;>
  dsimp only at * <;> subst_vars <;>
  ext <;> simp [heartBracket]
  all_goals rw [← lie_skew]; module

/-- Degenerate case: for `n = 0`, `n_♥ = R·Q` and its bracket is zero.
Catalogue: rt-def-lie-dg-algebra-n-canonical-morphism-brst-algebra. -/
theorem heartBracket_subsingleton [Subsingleton n] (a b : n × n × R) :
    heartBracket R n a b = 0 := by
  ext <;> simp [heartBracket, Subsingleton.elim _ (0 : n)]

open SpecialLinear in
/-- The bracket table of `sl₂(ℚ)_♥` on the standard basis `e`, `f`, `h`:
`[L_h, ι_e] = ι_{2e}`, `[L_h, L_e] = L_{2e}`, `[ι_e, Q] = [Q, ι_e] = L_e` and `[ι_e, ι_f] = 0`.
Catalogue: rt-def-lie-dg-algebra-n-canonical-morphism-brst-algebra. -/
theorem heartBracket_sl2 :
    let e : sl (Fin 2) ℚ := single 0 1 (by decide) 1
    let f : sl (Fin 2) ℚ := single 1 0 (by decide) 1
    let h : sl (Fin 2) ℚ := singleSubSingle 0 1 1
    heartBracket ℚ (sl (Fin 2) ℚ) (0, h, 0) (e, 0, 0) = ((2 : ℚ) • e, 0, 0) ∧
      heartBracket ℚ (sl (Fin 2) ℚ) (0, h, 0) (0, e, 0) = (0, (2 : ℚ) • e, 0) ∧
      heartBracket ℚ (sl (Fin 2) ℚ) (e, 0, 0) (0, 0, 1) = (0, e, 0) ∧
      heartBracket ℚ (sl (Fin 2) ℚ) (0, 0, 1) (e, 0, 0) = (0, e, 0) ∧
      heartBracket ℚ (sl (Fin 2) ℚ) (e, 0, 0) (f, 0, 0) = 0 := by
  intro e f h
  have he : ⁅h, e⁆ = (2 : ℚ) • e := by
    apply Subtype.ext
    rw [sl_bracket]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h, e, Matrix.mul_apply, Matrix.single_apply]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [heartBracket, he]

end heartBracket

section heartDifferential

/-- Characterisation: `d = Ad_Q` is `(x, y, c) ↦ (0, x, 0)`: `ι_x ↦ L_x` (`Ad_Q = id_n` on
`n_♥^{-1}`), `L_y ↦ 0`, `Q ↦ 0`.
Catalogue: rt-def-lie-dg-algebra-n-canonical-morphism-brst-algebra. -/
theorem heartDifferential_apply (x y : n) (c : R) :
    heartDifferential R n (x, y, c) = (0, x, 0) := by
  ext <;> simp [heartDifferential, heartBracket]

/-- Characterisation: `d² = 0`.
Catalogue: rt-def-lie-dg-algebra-n-canonical-morphism-brst-algebra. -/
theorem heartDifferential_heartDifferential (v : n × n × R) :
    heartDifferential R n (heartDifferential R n v) = 0 := by
  ext <;> simp [heartDifferential, heartBracket]

/-- Characterisation: `d` is a graded derivation of the bracket (`n_♥` is a Lie DG algebra):
`d[a, b] = [da, b] + (-1)^{|a|} [a, db]` for homogeneous `a`.
Catalogue: rt-def-lie-dg-algebra-n-canonical-morphism-brst-algebra. -/
theorem heartDifferential_heartBracket {i : ℤ} {a : n × n × R} (ha : a ∈ heartGrading R n i)
    (b : n × n × R) :
    heartDifferential R n (heartBracket R n a b) =
      heartBracket R n (heartDifferential R n a) b +
        (-1 : R) ^ i.natAbs • heartBracket R n a (heartDifferential R n b) := by
  obtain ⟨x, y, c⟩ := a
  obtain ⟨x', y', c'⟩ := b
  simp only [heartGrading, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq] at ha
  obtain ⟨h1, h2, h3⟩ := ha
  by_cases hm : i = -1
  · subst hm
    rw [h2 (by omega), h3 (by omega)]
    ext <;> simp [heartDifferential, heartBracket, -lie_skew]
  by_cases h0 : i = 0
  · subst h0
    rw [h1 (by omega), h3 (by omega)]
    ext <;> simp [heartDifferential, heartBracket]
  by_cases hp : i = 1
  · subst hp
    rw [h1 (by omega), h2 (by omega)]
    ext <;> simp [heartDifferential, heartBracket]
  rw [h1 hm, h2 h0, h3 hp]
  ext <;> simp [heartDifferential, heartBracket]

end heartDifferential

section HeartHom

variable {V : Type*} [AddCommGroup V] [Module R V] {𝒱 : ℤ → Submodule R V}

/-- Non-instance: a morphism out of `n_♥` into a target with zero bracket kills `n_♥^0`, since
`L_y = [Q, ι_y]`. A degree-preserving linear map alone need not.
Catalogue: rt-def-lie-dg-algebra-n-canonical-morphism-brst-algebra. -/
theorem HeartHom.map_lie_eq_zero (f : HeartHom R n V 𝒱 0) (y : n) :
    f.toLinearMap (0, y, 0) = 0 := by
  have e : ((0 : n), y, (0 : R)) = heartBracket R n (0, 0, 1) (y, 0, 0) := by
    ext <;> simp [heartBracket]
  rw [e, f.map_bracket']
  simp

/-- Characterisation: a morphism intertwines `d = Ad_Q` with `Ad_{f(Q)}`.
Catalogue: rt-def-lie-dg-algebra-n-canonical-morphism-brst-algebra. -/
theorem HeartHom.map_heartDifferential {β : V →ₗ[R] V →ₗ[R] V} (f : HeartHom R n V 𝒱 β)
    (v : n × n × R) :
    f.toLinearMap (heartDifferential R n v) = β (f.toLinearMap (0, 0, 1)) (f.toLinearMap v) :=
  f.map_bracket' _ _

/-- Characterisation: a morphism sends `Q` into degree `1` of the target.
Catalogue: rt-def-lie-dg-algebra-n-canonical-morphism-brst-algebra. -/
theorem HeartHom.map_charge_mem {β : V →ₗ[R] V →ₗ[R] V} (f : HeartHom R n V 𝒱 β) :
    f.toLinearMap (0, 0, 1) ∈ 𝒱 1 :=
  f.map_mem' 1 _ (by simp [heartGrading, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk])

end HeartHom

section brstLieMap

/-- Characterisation (the remark after Lemma 7.13.3): when `ic`, `Lie`, `Q^c` have degrees
`-1, 0, 1` and satisfy the bracket relations of the classical BRST setup and Lemma 7.13.3, the
linear map `(x, y, c) ↦ ic_x + Lie_y + c·Q^c` is a morphism of graded Lie algebras `n_♥ → A·`.
Catalogue: rt-def-lie-dg-algebra-n-canonical-morphism-brst-algebra. -/
theorem brstLieMap_isHeartHom {V : Type*} [AddCommGroup V] [Module R V]
    {𝒱 : ℤ → Submodule R V} {β : V →ₗ[R] V →ₗ[R] V} (ic lie : n →ₗ[R] V) (Qc : V)
    (hic : ∀ x, ic x ∈ 𝒱 (-1)) (hlie : ∀ y, lie y ∈ 𝒱 0) (hQ : Qc ∈ 𝒱 1)
    (hii : ∀ x x', β (ic x) (ic x') = 0) (hli : ∀ y x, β (lie y) (ic x) = ic ⁅y, x⁆)
    (hil : ∀ x y, β (ic x) (lie y) = ic ⁅x, y⁆) (hll : ∀ y y', β (lie y) (lie y') = lie ⁅y, y'⁆)
    (hQi : ∀ x, β Qc (ic x) = lie x) (hiQ : ∀ x, β (ic x) Qc = lie x)
    (hQl : ∀ y, β Qc (lie y) = 0) (hlQ : ∀ y, β (lie y) Qc = 0) (hQQ : β Qc Qc = 0) :
    ∃ f : HeartHom R n V 𝒱 β, f.toLinearMap =
      LinearMap.coprod ic (LinearMap.coprod lie (LinearMap.toSpanSingleton R V Qc)) :=
  ⟨{ toLinearMap := LinearMap.coprod ic (LinearMap.coprod lie (LinearMap.toSpanSingleton R V Qc))
     map_mem' := fun i v hv => by
       obtain ⟨x, y, c⟩ := v
       simp only [heartGrading, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
         Set.mem_ofPred_eq] at hv
       obtain ⟨h1, h2, h3⟩ := hv
       simp only [LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply]
       refine add_mem ?_ (add_mem ?_ ?_)
       · by_cases hm : i = -1
         · subst hm; exact hic x
         · rw [h1 hm, map_zero]; exact zero_mem _
       · by_cases h0 : i = 0
         · subst h0; exact hlie y
         · rw [h2 h0, map_zero]; exact zero_mem _
       · by_cases hp : i = 1
         · subst hp; exact Submodule.smul_mem _ c hQ
         · rw [h3 hp, zero_smul]; exact zero_mem _
     map_bracket' := fun a b => by
       obtain ⟨x, y, c⟩ := a
       obtain ⟨x', y', c'⟩ := b
       simp only [heartBracket, LinearMap.mk₂_apply, LinearMap.coprod_apply,
         LinearMap.toSpanSingleton_apply, map_add, map_smul, LinearMap.add_apply,
         LinearMap.smul_apply, hii, hli, hil, hll, hQi, hiQ, hQl, hlQ, hQQ, zero_smul, smul_zero,
         add_zero, zero_add]
       module }, rfl⟩

end brstLieMap

end LieAlgebra
