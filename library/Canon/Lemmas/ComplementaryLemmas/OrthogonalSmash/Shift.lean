import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.Blocks

/-!
# Bimorphisms to a shifted spectrum

The left multiplication of a ring spectrum by an element `x ∈ E_a` is a family of maps
`E_n → E_{a+n}`. Two families of this kind before a bimorphism give a bimorphism to a shifted
spectrum.

## Main definitions

* `leftShift a Z`: the shift of a spectrum by `a` coordinates in front.
* `ShiftMap X Y a`: maps `X_n → Y_{a+n}`.
* `shiftPairing`: the bimorphism `(x, y) ↦ b(f(x), g(y))`, up to the order of the coordinates.
-/

universe u

open Matrix OrthogonalSpectrum Topology

namespace ComplementaryLemmas.OrthogonalSmash

/-- The shift of a spectrum by `a` coordinates in front. Its level `j` is `Z_{a+j}`. -/
def leftShift (a : ℕ) (Z : OrthogonalSpectrum.{u}) : OrthogonalSpectrum.{u} where
  X j := Z.X (a + j)
  base j := Z.base (a + j)
  act j A := Z.act (a + j) (blockSum rfl 1 A)
  σ n m k h := Z.σ (a + n) m (a + k) (by omega)
  act_one j x := by rw [blockSum_one, Z.act_one]
  act_mul j A B x := by rw [← Z.act_mul, ← blockSum_mul, one_mul]
  act_base j A := Z.act_base _ _
  continuous_act j := (Z.continuous_act _).comp (((continuous_blockSum rfl).comp
    (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
  continuous_σ n m k h := Z.continuous_σ _ _ _ _
  σ_base n m k h := Z.σ_base _ _ _ _
  σ_infty n m k h := Z.σ_infty _ _ _ _
  σ_zero n := Z.σ_zero _
  σ_assoc n m p k l h₁ h₂ := Z.σ_assoc _ _ _ _ _ _ _
  σ_equivariant n m k h A B C hC x v := by
    obtain rfl : C = blockSum h A B := Subtype.ext hC
    exact Z.σ_equivariant (a + n) m (a + k) _ _ B _
      (congrArg Subtype.val (blockSum_blockSum rfl (by omega) h rfl 1 A B).symm) x v

theorem hasConvenientLevels_leftShift {Z : OrthogonalSpectrum.{u}} (hZ : HasConvenientLevels Z)
    (a : ℕ) : HasConvenientLevels (leftShift a Z) :=
  fun n => hZ (a + n)

/-- Maps `X_n → Y_{a+n}` with the laws of a map of spectra. They are continuous along maps from
compact Hausdorff spaces. -/
structure ShiftMap (X Y : OrthogonalSpectrum.{u}) (a : ℕ) where
  /-- The map `X_n → Y_{a+n}`. -/
  f : ∀ n, X.X n → Y.X (a + n)
  kContinuous_f : ∀ n, KContinuous.{u} (f n)
  f_base : ∀ n, f n (X.base n) = Y.base (a + n)
  f_act : ∀ n A x, f n (X.act n A x) = Y.act (a + n) (blockSum rfl 1 A) (f n x)
  f_σ : ∀ n m k (h : n + m = k) x v,
    f k (X.σ n m k h x v) = Y.σ (a + n) m (a + k) (by omega) (f n x) v

variable {X Y Z X' Y' : OrthogonalSpectrum.{u}}

/-- The bimorphism `(x, y) ↦ b(f(x), g(y))`, up to the order of the coordinates, for maps
`f : X'_n → X_{a+n}` and `g : Y'_m → Y_{c+m}`. -/
def shiftPairing (b : Bimorphism X Y Z) {a c e : ℕ} (h : a + c = e) (f : ShiftMap X' X a)
    (g : ShiftMap Y' Y c) : Bimorphism X' Y' (leftShift e Z) where
  map n m k hk x y := Z.act (e + k) (exchange a n c (by omega))
    (b.map (a + n) (c + m) (e + k) (by omega) (f.f n x) (g.f m y))
  continuous_map n m k hk K φ := by
    have h₁ : Continuous fun t => (f.f n (φ t).1, g.f m (φ t).2) :=
      (f.kContinuous_f n ⟨fun t => (φ t).1, φ.continuous.fst⟩).prodMk
        (g.kContinuous_f m ⟨fun t => (φ t).2, φ.continuous.snd⟩)
    exact (Z.continuous_act (e + k)).comp (continuous_const.prodMk
      (b.continuous_map (a + n) (c + m) (e + k) (by omega) ⟨_, h₁⟩))
  map_base n m k hk x y := by
    constructor
    · rw [f.f_base, (b.map_base _ _ _ _ (X.base _) (g.f m y)).1]
      exact Z.act_base _ _
    · rw [g.f_base, (b.map_base _ _ _ _ (f.f n x) (Y.base _)).2]
      exact Z.act_base _ _
  map_equivariant n m k hk A B C hC x y := by
    obtain rfl : C = blockSum hk A B := Subtype.ext hC
    rw [f.f_act, g.f_act, b.map_equivariant _ _ _ _ _ _
      (blockSum (by omega) (blockSum rfl 1 A) (blockSum rfl 1 B)) rfl, ← Z.act_mul,
      exchange_mul_blockSum rfl rfl _ h hk rfl, blockSum_one, Z.act_mul]
    rfl
  map_σ_right n m p q k l h₁ h₂ h₃ h₄ x y v := by
    rw [g.f_σ m p q h₁, b.map_σ_right (a + n) (c + m) p (c + q) (e + k) (e + l) _ _ (by omega)
      (by omega)]
    change _ = Z.σ (e + k) p (e + l) _ (Z.act (e + k) _ _) v
    rw [σ_act, extend_exchange]
  map_σ_left n m p q k l h₁ h₂ h₃ h₄ C hC x y v := by
    have e₁ : a + n + (c + m) = e + k := by omega
    have e₂ : e + k + p = e + l := by omega
    have e₃ : a + n + p = a + q := by omega
    have e₄ : a + q + (c + m) = e + l := by omega
    have hC' : exchange a q c (by omega) * exchange (a + n) (c + m) p (by omega) =
        blockSum rfl 1 C * extend e₂ (exchange a n c (by omega)) := orthogonal_ext fun w => by
      obtain ⟨w, z, rfl⟩ := exists_join e₂ w
      obtain ⟨s, t, rfl⟩ := exists_join e₁ w
      obtain ⟨s, u, rfl⟩ := exists_join rfl s
      obtain ⟨t, v, rfl⟩ := exists_join rfl t
      rw [mul_mulVec, mul_mulVec, exchange_join e₁ e₂ e₃ e₄, join_join rfl e₃ h₁ rfl,
        exchange_join_join rfl rfl e₄ h h₂ rfl, extend, blockSum_join,
        exchange_join_join rfl rfl e₁ h h₃ rfl, join_join rfl e₂ h₄ rfl, blockSum_join,
        OneMemClass.coe_one, OneMemClass.coe_one, one_mulVec, one_mulVec]
      exact congrArg (join rfl _) (hC u v z).symm
    rw [f.f_σ n p q h₁, b.map_σ_left (a + n) (c + m) p (a + q) (e + k) (e + l) e₃ e₄ e₁ e₂ _
      (exchange_join e₁ e₂ e₃ e₄), ← Z.act_mul, hC', Z.act_mul, ← σ_act]
    rfl

end ComplementaryLemmas.OrthogonalSmash
