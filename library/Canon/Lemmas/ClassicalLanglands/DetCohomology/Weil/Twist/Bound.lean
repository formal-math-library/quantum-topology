import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Twist
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Twist.Vanishing

/-!
# A bound for the twists read off a resolution

The twist of a line bundle used in the Weil formula depends only on the Euler characteristic of a
resolution of its complex, so it is the same after a change of resolution or of base.

## Main definitions

* `DetCohomology.Weil.Twisted.SplitsAt`, `DetCohomology.Weil.Charts.HasTwistBound`.
* `DetCohomology.Weil.twistBound`.

## Main statements

* `DetCohomology.Weil.Charts.exists_hasTwistBound`, `DetCohomology.Weil.twistBound_eq`.
-/

open Module TensorProduct

universe u

namespace DetCohomology.Weil

variable {R P : Type u} [CommRing R] [CommRing P] [Algebra R P] {r : ℕ} {Q : Charts R P}
  {E : Bundle Q r}

/-- The overlap is the sum of the sections on the first chart and of `t ^ m` times those on the
second. -/
def Twisted.SplitsAt (L : Twisted E) (m : ℕ) : Prop :=
  ∀ y : L.T.Y.carrier, ∃ y₀ ∈ L.Y₀, ∃ y₁ ∈ L.Y₁, y = y₀ + (Q.t : P) ^ m • y₁

/-- The number read off a resolution beyond which the twists split. -/
def twistBound (m₀ : ℕ) {L : Twisted E} (a : Res L.dY) : ℕ :=
  m₀ + ((a.1.cx.rk₀ : ℤ) - a.1.cx.rk₁).natAbs + 1

/-- Every line bundle on the charts splits at the bound read off a resolution. -/
def Charts.HasTwistBound (Q : Charts R P) (m₀ : ℕ) : Prop :=
  ∀ {r : ℕ} {E : Bundle Q r} (L : Twisted E) (a : Res L.dY), L.SplitsAt (twistBound m₀ a)

/-- Charts over a field with a geometrically integral overlap give a bound for all changes of
base. -/
theorem Charts.exists_hasTwistBound {k P₀ : Type u} [Field k] [CommRing P₀] [Algebra k P₀]
    (hP : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsDomain (κ ⊗[k] P₀)) (Q₀ : Charts k P₀) :
    ∃ m₀ : ℕ, ∀ (R P : Type u) [CommRing R] [Algebra k R] [CommRing P] [Algebra R P] [Algebra k P]
      [IsScalarTower k R P] (Q : Charts R P) (_ : Q₀.Hom R Q), Q.HasTwistBound m₀ := by
  obtain ⟨m₀, h⟩ := Charts.exists_bound hP Q₀
  exact ⟨m₀, fun R P _ _ _ _ _ _ Q h₀ _ _ L a ↦ h R P Q h₀ L a _ le_rfl⟩

/-- Over a nontrivial ring the bound does not depend on the resolution. -/
theorem twistBound_eq [Nontrivial R] (m₀ : ℕ) {L : Twisted E} (a b : Res L.dY) :
    twistBound m₀ a = twistBound m₀ b := by
  obtain ⟨f, h, hf⟩ := Approx.exists_lift a.1 b.1 b.2
  obtain ⟨s⟩ := Approx.isQuis_of_isLift a.2 b.2 hf
  have := s.rank_eq
  simp only [twistBound]
  omega

variable {S : Type u} [CommRing S] [Algebra R S] {P' : Type u} [CommRing P'] [Algebra S P']
  [Algebra R P'] [IsScalarTower R S P'] {Q' : Charts S P'} {h : Q.Hom S Q'} {E' : Bundle Q' r}
  {g : Bundle.Hom h E E'} {L : Twisted E} {L' : Twisted E'}

theorem twistBound_resY (m₀ : ℕ) (m : Twisted.Hom g L L') (a : Res L.dY) :
    twistBound m₀ (m.resY a) = twistBound m₀ a :=
  rfl

/-- Splitting is stable under change of base. -/
theorem Twisted.SplitsAt.map {n : ℕ} (hn : L.SplitsAt n) (m : Twisted.Hom g L L') :
    L'.SplitsAt n := fun y ↦ by
  induction y using m.mapY.isBaseChange.inductionOn with
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | tmul x =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hn x
    exact ⟨_, m.zero.mapsTo a ha, _, m.infty.mapsTo b hb, by
      rw [map_add, m.map_t_pow_smul]⟩
  | smul c x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨c • a, (L'.Y₀.restrictScalars S).smul_mem c ha, c • b,
      (L'.Y₁.restrictScalars S).smul_mem c hb, by rw [smul_add, smul_comm]⟩
  | add x y hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    exact ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', by rw [smul_add]; abel⟩

end DetCohomology.Weil
