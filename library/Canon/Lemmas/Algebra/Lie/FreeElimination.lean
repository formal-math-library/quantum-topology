import Canon.Lemmas.Algebra.Lie.FreeGraded
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.SemiDirect
import Mathlib.Algebra.DualNumber

/-!
# Free Lie algebras over a commutative ring have no torsion

Lazard elimination shows that the homogeneous parts of a free Lie algebra over any commutative
ring have no torsion: if `c` is not a zero divisor and `c • a = 0` for a homogeneous element `a`,
then `a = 0`.

For a generator `x`, the map that sends `x` to the generator of a free Lie algebra on one letter
and every other generator `y` to the letter `(0, y)` identifies the free Lie algebra with the
semidirect sum of the free Lie algebra on the letters `(i, y)` and the free Lie algebra on one
letter; here `(i, y)` stands for `(ad x)ⁱ y`. The map is injective, and on a homogeneous element
it lowers the number of generators of least weight, so an induction on weights ends at a free
Lie algebra on one letter.

Over a domain of characteristic zero the map to the noncommutative polynomials is then injective,
by the Dynkin–Specht–Wever identity.

## Main results

* `FreeLieAlgebra.eq_zero_of_smul_eq_zero`: no torsion in each weight part.
* `FreeLieAlgebra.eq_zero_of_toFreeAlgebra_eq_zero_of_charZero`: homogeneous injectivity over a
  domain of characteristic zero.
-/

noncomputable section

open scoped TensorProduct

universe u

namespace FreeLieAlgebra

variable {R : Type*} [CommRing R] {Y : Type*}

/-! ### Weights -/

/-- The weight of a bracketing pattern: the sum of the weights of its letters. -/
def weight (w : Y → ℕ) : FreeMagma Y → ℕ
  | .of y => w y
  | .mul a b => weight w a + weight w b

/-- The span of the Lie monomials of weight `n`. -/
def weightPart (R : Type*) [CommRing R] {Y : Type*} (w : Y → ℕ) (n : ℕ) :
    Submodule R (FreeLieAlgebra R Y) :=
  Submodule.span R (monomial R Y '' {m | weight w m = n})

/-- With all weights one the weight is the number of letters. -/
theorem weight_one (m : FreeMagma Y) : weight (fun _ => 1) m = m.length := by
  induction m with
  | ih1 y => rfl
  | ih2 a b ha hb => exact congrArg₂ (· + ·) ha hb

/-- With all weights one the weight parts are the homogeneous parts. -/
theorem weightPart_one (n : ℕ) :
    weightPart R (fun _ : Y => 1) n = gradedPart R Y n := by
  simp only [weightPart, gradedPart, weight_one]

/-- A monomial lies in the part of its weight. -/
theorem monomial_mem_weightPart (w : Y → ℕ) (m : FreeMagma Y) :
    monomial R Y m ∈ weightPart R w (weight w m) :=
  Submodule.subset_span ⟨m, rfl, rfl⟩

/-- A generator lies in the part of its weight. -/
theorem of_mem_weightPart (w : Y → ℕ) (y : Y) : of R y ∈ weightPart R w (w y) :=
  monomial_mem_weightPart w (FreeMagma.of y)

/-- The bracket adds weights. -/
theorem lie_mem_weightPart {w : Y → ℕ} {p q : ℕ} {a b : FreeLieAlgebra R Y}
    (ha : a ∈ weightPart R w p) (hb : b ∈ weightPart R w q) :
    ⁅a, b⁆ ∈ weightPart R w (p + q) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨m, hm, rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨m', hm', rfl⟩ := hb
      exact Submodule.subset_span ⟨m * m', congrArg₂ (· + ·) hm hm', rfl⟩
    | zero => rw [lie_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [lie_add]; exact add_mem hx hy
    | smul r x _ hx => rw [lie_smul]; exact Submodule.smul_mem _ r hx
  | zero => rw [zero_lie]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_lie]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_lie]; exact Submodule.smul_mem _ r hx

/-- A homomorphism of Lie algebras that sends each generator into the member of its weight of a
family of submodules closed under the bracket does the same with every weight part. -/
theorem map_mem_of_mem_weightPart {w : Y → ℕ} {M : Type*} [LieRing M] [LieAlgebra R M]
    (φ : FreeLieAlgebra R Y →ₗ⁅R⁆ M) {N : ℕ → Submodule R M}
    (hlie : ∀ p q, ∀ a ∈ N p, ∀ b ∈ N q, ⁅a, b⁆ ∈ N (p + q))
    (hof : ∀ y, φ (of R y) ∈ N (w y)) {n : ℕ} {a : FreeLieAlgebra R Y}
    (ha : a ∈ weightPart R w n) : φ a ∈ N n := by
  have h : ∀ m, φ (monomial R Y m) ∈ N (weight w m) := by
    intro m
    induction m with
    | ih1 y => exact hof y
    | ih2 a b ha hb =>
      rw [monomial_mul, LieHom.map_lie]
      exact hlie _ _ _ ha _ hb
  induction ha using Submodule.span_induction with
  | mem a ha => obtain ⟨m, rfl, rfl⟩ := ha; exact h m
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- Every element is a linear combination of monomials. -/
theorem mem_span_range_monomial (a : FreeLieAlgebra R Y) :
    a ∈ Submodule.span R (Set.range (monomial R Y)) := by
  have h : (⨆ n, gradedPart R Y n) ≤ Submodule.span R (Set.range (monomial R Y)) :=
    iSup_le fun n => Submodule.span_mono (Set.image_subset_range _ _)
  rw [iSup_gradedPart] at h
  exact h Submodule.mem_top

/-! ### Restricting to some of the generators -/

open scoped Classical in
/-- The homomorphism to the free Lie algebra on some of the generators that kills the others. -/
def restrictLetters (R : Type*) [CommRing R] {Y : Type*} (P : Set Y) :
    FreeLieAlgebra R Y →ₗ⁅R⁆ FreeLieAlgebra R P :=
  lift R fun y => if h : y ∈ P then of R (⟨y, h⟩ : P) else 0

/-- The homomorphism from the free Lie algebra on some of the generators to that on all. -/
def includeLetters (R : Type*) [CommRing R] {Y : Type*} (P : Set Y) :
    FreeLieAlgebra R P →ₗ⁅R⁆ FreeLieAlgebra R Y :=
  lift R fun p => of R (p : Y)

/-- An element is supported on the generators in `P` when restriction to `P` loses nothing. -/
def IsSupportedOn (P : Set Y) (a : FreeLieAlgebra R Y) : Prop :=
  includeLetters R P (restrictLetters R P a) = a

/-- A generator in `P` is supported on `P`. -/
theorem isSupportedOn_of {P : Set Y} {y : Y} (hy : y ∈ P) :
    IsSupportedOn P (of R y) := by
  simp [IsSupportedOn, includeLetters, restrictLetters, hy]

/-- The elements supported on `P` are closed under the bracket. -/
theorem IsSupportedOn.lie {P : Set Y} {a b : FreeLieAlgebra R Y} (ha : IsSupportedOn P a)
    (hb : IsSupportedOn P b) : IsSupportedOn P ⁅a, b⁆ := by
  rw [IsSupportedOn, LieHom.map_lie, LieHom.map_lie, ha, hb]

/-- What is supported on `P` is supported on every larger set. -/
theorem IsSupportedOn.mono {P Q : Set Y} (hPQ : P ⊆ Q) {a : FreeLieAlgebra R Y}
    (ha : IsSupportedOn P a) : IsSupportedOn Q a := by
  have h : ((includeLetters R Q).comp (restrictLetters R Q)).comp (includeLetters R P) =
      includeLetters R P := hom_ext fun p => by
    simp [includeLetters, restrictLetters, hPQ p.2]
  rw [IsSupportedOn, ← ha]
  exact LieHom.congr_fun h _

/-- Every element is supported on a finite set of generators. -/
theorem exists_finite_isSupportedOn (a : FreeLieAlgebra R Y) :
    ∃ P : Set Y, P.Finite ∧ IsSupportedOn P a := by
  have h : ∀ m, ∃ P : Set Y, P.Finite ∧ IsSupportedOn P (monomial R Y m) := by
    intro m
    induction m with
    | ih1 y => exact ⟨{y}, Set.finite_singleton y, isSupportedOn_of rfl⟩
    | ih2 a b ha hb =>
      obtain ⟨P, hP, ha⟩ := ha
      obtain ⟨Q, hQ, hb⟩ := hb
      exact ⟨P ∪ Q, hP.union hQ,
        (ha.mono Set.subset_union_left).lie (hb.mono Set.subset_union_right)⟩
  induction mem_span_range_monomial a using Submodule.span_induction with
  | mem a ha => obtain ⟨m, rfl⟩ := ha; exact h m
  | zero => exact ⟨∅, Set.finite_empty, by rw [IsSupportedOn, map_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, hx⟩ := hx
    obtain ⟨Q, hQ, hy⟩ := hy
    refine ⟨P ∪ Q, hP.union hQ, ?_⟩
    rw [IsSupportedOn, map_add, map_add, hx.mono Set.subset_union_left,
      hy.mono Set.subset_union_right]
  | smul r x _ hx =>
    obtain ⟨P, hP, hx⟩ := hx
    exact ⟨P, hP, by rw [IsSupportedOn, map_smul, map_smul, hx]⟩

/-- An element of weight `n` is supported on the generators of weight at most `n`. -/
theorem isSupportedOn_of_mem_weightPart {w : Y → ℕ} {n : ℕ} {a : FreeLieAlgebra R Y}
    (ha : a ∈ weightPart R w n) : IsSupportedOn {y | w y ≤ n} a := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨m, hm, rfl⟩ := ha
    have h : ∀ m, weight w m ≤ n → IsSupportedOn {y | w y ≤ n} (monomial R Y m) := by
      intro m
      induction m with
      | ih1 y => exact fun hy => isSupportedOn_of hy
      | ih2 a b ha hb =>
        intro hab
        have hab' : weight w a + weight w b ≤ n := hab
        exact (ha (by omega)).lie (hb (by omega))
    exact h m (le_of_eq hm)
  | zero => rw [IsSupportedOn, map_zero, map_zero]
  | add x y _ _ hx hy => rw [IsSupportedOn, map_add, map_add, hx, hy]
  | smul r x _ hx => rw [IsSupportedOn, map_smul, map_smul, hx]

/-- Restriction to some of the generators respects weights. -/
theorem restrictLetters_mem_weightPart {w : Y → ℕ} (P : Set Y) {n : ℕ}
    {a : FreeLieAlgebra R Y} (ha : a ∈ weightPart R w n) :
    restrictLetters R P a ∈ weightPart R (fun p : P => w p) n := by
  refine map_mem_of_mem_weightPart _ (fun p q u hu v hv => lie_mem_weightPart hu hv)
    (fun y => ?_) ha
  by_cases h : y ∈ P
  · simpa [restrictLetters, h] using of_mem_weightPart (R := R) (fun p : P => w p) ⟨y, h⟩
  · simp [restrictLetters, h]

/-! ### A derivation from its values on the generators -/

/-- The first term of a dual number with Lie algebra coefficients. -/
def dualFst (R : Type*) [CommRing R] (L : Type*) [LieRing L] [LieAlgebra R L] :
    DualNumber R ⊗[R] L →ₗ[R] L :=
  TensorProduct.lift ((LinearMap.lsmul R L).comp (TrivSqZeroExt.fstHom R R R).toLinearMap)

/-- The second term of a dual number with Lie algebra coefficients. -/
def dualSnd (R : Type*) [CommRing R] (L : Type*) [LieRing L] [LieAlgebra R L] :
    DualNumber R ⊗[R] L →ₗ[R] L :=
  TensorProduct.lift ((LinearMap.lsmul R L).comp (TrivSqZeroExt.sndHom R R))

/-- First term of a pure tensor of a dual number and an element. -/
theorem dualFst_tmul {L : Type*} [LieRing L] [LieAlgebra R L] (s : DualNumber R) (l : L) :
    dualFst R L (s ⊗ₜ l) = TrivSqZeroExt.fst s • l :=
  rfl

/-- Second term of a pure tensor of a dual number and an element. -/
theorem dualSnd_tmul {L : Type*} [LieRing L] [LieAlgebra R L] (s : DualNumber R) (l : L) :
    dualSnd R L (s ⊗ₜ l) = TrivSqZeroExt.snd s • l :=
  rfl

/-- The first term respects brackets, and the second term is a derivation along it. -/
theorem dualFst_lie_and_dualSnd_lie {L : Type*} [LieRing L] [LieAlgebra R L]
    (u v : DualNumber R ⊗[R] L) :
    dualFst R L ⁅u, v⁆ = ⁅dualFst R L u, dualFst R L v⁆ ∧
      dualSnd R L ⁅u, v⁆ =
        ⁅dualFst R L u, dualSnd R L v⁆ + ⁅dualSnd R L u, dualFst R L v⁆ := by
  induction u using TensorProduct.induction_on with
  | zero =>
    have h : ⁅(0 : DualNumber R ⊗[R] L), v⁆ = 0 := by
      exact zero_lie (L := DualNumber R ⊗[R] L) (M := DualNumber R ⊗[R] L) v
    rw [h]
    simp
  | add u u' hu hu' =>
    have h : ⁅u + u', v⁆ = ⁅u, v⁆ + ⁅u', v⁆ := by
      exact add_lie (L := DualNumber R ⊗[R] L) (M := DualNumber R ⊗[R] L) u u' v
    rw [h]
    simp only [map_add, hu.1, hu.2, hu'.1, hu'.2, add_lie]
    exact ⟨trivial, by abel⟩
  | tmul s a =>
    induction v using TensorProduct.induction_on with
    | zero =>
      have h : ⁅s ⊗ₜ[R] a, (0 : DualNumber R ⊗[R] L)⁆ = 0 := by
        exact lie_zero (L := DualNumber R ⊗[R] L) (M := DualNumber R ⊗[R] L) (s ⊗ₜ[R] a)
      rw [h]
      simp
    | add v v' hv hv' =>
      have h : ⁅s ⊗ₜ[R] a, v + v'⁆ = ⁅s ⊗ₜ[R] a, v⁆ + ⁅s ⊗ₜ[R] a, v'⁆ := by
        exact lie_add (L := DualNumber R ⊗[R] L) (M := DualNumber R ⊗[R] L) _ v v'
      rw [h]
      simp only [map_add, hv.1, hv.2, hv'.1, hv'.2, lie_add]
      exact ⟨trivial, by abel⟩
    | tmul t b =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul]
      simp only [dualFst_tmul, dualSnd_tmul, DualNumber.snd_mul, TrivSqZeroExt.fst_mul, smul_lie,
        lie_smul, smul_smul, add_smul]
      exact ⟨by rw [mul_comm], by rw [mul_comm (TrivSqZeroExt.fst s), mul_comm
        (TrivSqZeroExt.snd s)]⟩

/-- Prescribed values on the generators extend to a derivation of a free Lie algebra. -/
theorem exists_derivation (f : Y → FreeLieAlgebra R Y) :
    ∃ D : LieDerivation R (FreeLieAlgebra R Y) (FreeLieAlgebra R Y),
      ∀ y, D (of R y) = f y := by
  set F : FreeLieAlgebra R Y →ₗ⁅R⁆ DualNumber R ⊗[R] FreeLieAlgebra R Y :=
    lift R fun y => 1 ⊗ₜ of R y + DualNumber.eps ⊗ₜ f y with hF
  have hfst : ∀ a, dualFst R _ (F a) = a := by
    intro a
    let G : FreeLieAlgebra R Y →ₗ⁅R⁆ FreeLieAlgebra R Y :=
      { (dualFst R (FreeLieAlgebra R Y)).comp (F : FreeLieAlgebra R Y →ₗ[R] _) with
        map_lie' := fun {a b} => by
          change dualFst R _ (F ⁅a, b⁆) = _
          rw [LieHom.map_lie, (dualFst_lie_and_dualSnd_lie _ _).1]
          rfl }
    have h : G = LieHom.id := hom_ext fun y => by
      change dualFst R _ (F (of R y)) = of R y
      simp [hF, dualFst_tmul]
    exact LieHom.congr_fun h a
  refine ⟨⟨(dualSnd R (FreeLieAlgebra R Y)).comp (F : FreeLieAlgebra R Y →ₗ[R] _), ?_⟩, ?_⟩
  · intro a b
    change dualSnd R _ (F ⁅a, b⁆) = ⁅a, dualSnd R _ (F b)⁆ - ⁅b, dualSnd R _ (F a)⁆
    rw [LieHom.map_lie, (dualFst_lie_and_dualSnd_lie _ _).2, hfst, hfst, sub_eq_add_neg, lie_skew]
  · intro y
    change dualSnd R _ (F (of R y)) = f y
    simp [hF, dualSnd_tmul]

/-- A derivation that raises the weight of every generator by `d` raises every weight by `d`. -/
theorem derivation_mem_weightPart {w : Y → ℕ} {d : ℕ}
    (D : LieDerivation R (FreeLieAlgebra R Y) (FreeLieAlgebra R Y))
    (hD : ∀ y, D (of R y) ∈ weightPart R w (w y + d)) {n : ℕ} {a : FreeLieAlgebra R Y}
    (ha : a ∈ weightPart R w n) : D a ∈ weightPart R w (n + d) := by
  have h : ∀ m, D (monomial R Y m) ∈ weightPart R w (weight w m + d) := by
    intro m
    induction m with
    | ih1 y => exact hD y
    | ih2 a b ha hb =>
      rw [monomial_mul, LieDerivation.apply_lie_eq_sub]
      refine sub_mem ?_ ?_
      · have := lie_mem_weightPart (monomial_mem_weightPart (R := R) w a) hb
        rwa [← add_assoc] at this
      · have := lie_mem_weightPart (monomial_mem_weightPart (R := R) w b) ha
        rwa [← add_assoc, add_comm (weight w b)] at this
  induction ha using Submodule.span_induction with
  | mem a ha => obtain ⟨m, rfl, rfl⟩ := ha; exact h m
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-! ### One generator -/

/-- The free Lie algebra on one generator is spanned by it. -/
theorem exists_eq_smul_of_unit (u : FreeLieAlgebra R Unit) : ∃ r : R, u = r • of R () := by
  have h : ∀ m, ∃ r : R, monomial R Unit m = r • of R () := by
    intro m
    induction m with
    | ih1 y => exact ⟨1, (one_smul _ _).symm⟩
    | ih2 a b ha hb =>
      obtain ⟨r, hr⟩ := ha
      obtain ⟨s, hs⟩ := hb
      exact ⟨0, by rw [monomial_mul, hr, hs, smul_lie, lie_smul, lie_self, smul_zero, smul_zero,
        zero_smul]⟩
  induction mem_span_range_monomial u using Submodule.span_induction with
  | mem a ha => obtain ⟨m, rfl⟩ := ha; exact h m
  | zero => exact ⟨0, (zero_smul _ _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨s, rfl⟩ := hy
    exact ⟨r + s, (add_smul _ _ _).symm⟩
  | smul t x _ hx => obtain ⟨r, rfl⟩ := hx; exact ⟨t * r, smul_smul _ _ _⟩

/-- The free Lie algebra on one generator is abelian. -/
theorem lie_eq_zero_of_unit (u v : FreeLieAlgebra R Unit) : ⁅u, v⁆ = 0 := by
  obtain ⟨r, rfl⟩ := exists_eq_smul_of_unit u
  obtain ⟨s, rfl⟩ := exists_eq_smul_of_unit v
  rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- The free Lie algebra on one generator has no torsion. -/
theorem eq_zero_of_smul_eq_zero_of_unit {c : R} (hc : ∀ r, c * r = 0 → r = 0)
    {u : FreeLieAlgebra R Unit} (h : c • u = 0) : u = 0 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Module.subsingleton R (FreeLieAlgebra R Unit) |>.elim u 0
  obtain ⟨r, rfl⟩ := exists_eq_smul_of_unit u
  rw [smul_smul] at h
  have h0 : c * r = 0 := by
    simpa using linearIndependent_iff.mp (linearIndependent_of (R := R) (X := Unit))
      (Finsupp.single () (c * r)) (by simpa using h)
  rw [hc r h0, zero_smul]

/-! ### Elimination of one generator -/

open scoped Classical in
/-- **Lazard elimination.** To an element `a` of weight `n` it attaches an element `b` of weight
`n` in the letters `(i, y)`, with `y ≠ x` and `(i, y)` of weight `i * w x + w y`, and an element
`u` of the free Lie algebra on one letter; `c • a = 0` forces `c • b = 0` and `c • u = 0`, and
`a` vanishes when both do. -/
theorem exists_elimination (w : Y → ℕ) (x : Y) {n : ℕ} {a : FreeLieAlgebra R Y}
    (ha : a ∈ weightPart R w n) :
    ∃ (b : FreeLieAlgebra R (ℕ × {y // y ≠ x})) (u : FreeLieAlgebra R Unit),
      b ∈ weightPart R (fun p => p.1 * w x + w p.2) n ∧
      (∀ c : R, c • a = 0 → c • b = 0 ∧ c • u = 0) ∧ (b = 0 → u = 0 → a = 0) := by
  obtain ⟨δ, hδ⟩ := exists_derivation (R := R)
    (Y := ℕ × {y // y ≠ x}) fun p => of R (p.1 + 1, p.2)
  let w' : ℕ × {y // y ≠ x} → ℕ := fun p => p.1 * w x + w p.2
  let ψ := lift R fun _ : Unit => δ
  let Φ : FreeLieAlgebra R Y →ₗ⁅R⁆
      (FreeLieAlgebra R (ℕ × {y // y ≠ x}) ⋊⁅ψ⁆ FreeLieAlgebra R Unit) :=
    lift R fun y => if h : y = x then ⟨0, of R ()⟩ else ⟨of R (0, ⟨y, h⟩), 0⟩
  let η : FreeLieAlgebra R (ℕ × {y // y ≠ x}) →ₗ⁅R⁆ FreeLieAlgebra R Y :=
    lift R fun p => (fun t => ⁅of R x, t⁆)^[p.1] (of R (p.2 : Y))
  let θ : FreeLieAlgebra R Unit →ₗ⁅R⁆ FreeLieAlgebra R Y := lift R fun _ => of R x
  have hψ : ∀ r : R, ∀ k, ψ (r • of R ()) k = r • δ k := fun r k => by
    rw [map_smul, LieDerivation.smul_apply, show ψ (of R ()) = δ from lift_of_apply _ _]
  have hηδ : ∀ k, η (δ k) = ⁅of R x, η k⁆ := by
    intro k
    induction mem_span_range_monomial k using Submodule.span_induction with
    | mem k hk =>
      obtain ⟨m, rfl⟩ := hk
      induction m with
      | ih1 p =>
        rw [monomial_of, hδ]
        simp only [η, lift_of_apply, Function.iterate_succ_apply']
      | ih2 a b ha hb =>
        rw [monomial_mul, LieDerivation.apply_lie_eq_sub, map_sub, LieHom.map_lie,
          LieHom.map_lie, LieHom.map_lie, ha, hb, leibniz_lie (of R x), sub_eq_add_neg,
          lie_skew, add_comm]
    | zero => rw [map_zero, map_zero, lie_zero]
    | add u v _ _ hu hv => rw [map_add, map_add, map_add, lie_add, hu, hv]
    | smul r u _ hu => rw [map_smul, map_smul, map_smul, lie_smul, hu]
  have hηψ : ∀ u k, η (ψ u k) = ⁅θ u, η k⁆ := by
    intro u k
    obtain ⟨r, rfl⟩ := exists_eq_smul_of_unit u
    rw [hψ, map_smul, hηδ, map_smul, smul_lie]
    simp [θ]
  let Ψ : (FreeLieAlgebra R (ℕ × {y // y ≠ x}) ⋊⁅ψ⁆ FreeLieAlgebra R Unit) →ₗ⁅R⁆
      FreeLieAlgebra R Y :=
    { toFun := fun s => η s.left + θ s.right
      map_add' := fun s t => by
        simp only [LieAlgebra.SemiDirectSum.add_eq_mk, map_add]
        abel
      map_smul' := fun r s => by
        simp only [LieAlgebra.SemiDirectSum.smul_eq_mk, map_smul, smul_add, RingHom.id_apply]
      map_lie' := fun {s t} => by
        simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, map_add, map_sub, LieHom.map_lie, hηψ,
          lie_add, add_lie]
        rw [← lie_skew (η s.left) (θ t.right)]
        abel }
  have hΨΦ : ∀ t, Ψ (Φ t) = t := LieHom.congr_fun
    (show Ψ.comp Φ = LieHom.id from hom_ext fun y => by
      rw [LieHom.comp_apply]
      change η (Φ (of R y)).left + θ (Φ (of R y)).right = of R y
      by_cases h : y = x
      · simp [Φ, θ, h]
      · simp [Φ, η, h])
  let N : ℕ → Submodule R
      (FreeLieAlgebra R (ℕ × {y // y ≠ x}) ⋊⁅ψ⁆ FreeLieAlgebra R Unit) := fun k =>
    { carrier := {s | s.left ∈ weightPart R w' k ∧ (k ≠ w x → s.right = 0)}
      zero_mem' := ⟨zero_mem _, fun _ => rfl⟩
      add_mem' := fun {s t} hs ht => ⟨add_mem hs.1 ht.1, fun hk => by
        simp [LieAlgebra.SemiDirectSum.add_eq_mk, hs.2 hk, ht.2 hk]⟩
      smul_mem' := fun r s hs => ⟨Submodule.smul_mem _ r hs.1, fun hk => by
        simp [LieAlgebra.SemiDirectSum.smul_eq_mk, hs.2 hk]⟩ }
  have hψmem : ∀ p q : ℕ, ∀ u : FreeLieAlgebra R Unit, (p ≠ w x → u = 0) →
      ∀ k ∈ weightPart R w' q, ψ u k ∈ weightPart R w' (p + q) := by
    intro p q u hu k hk
    by_cases hp : p = w x
    · obtain ⟨r, rfl⟩ := exists_eq_smul_of_unit u
      rw [hψ, hp, add_comm]
      refine Submodule.smul_mem _ r (derivation_mem_weightPart δ (fun z => ?_) hk)
      rw [hδ]
      have h := of_mem_weightPart (R := R) w' (z.1 + 1, z.2)
      rwa [show w' (z.1 + 1, z.2) = w' z + w x from by
        change (z.1 + 1) * w x + w z.2 = z.1 * w x + w z.2 + w x
        rw [Nat.succ_mul, add_right_comm]] at h
    · rw [hu hp, map_zero]
      exact zero_mem _
  have hmem : Φ a ∈ N n := by
    refine map_mem_of_mem_weightPart (N := N) Φ (fun p q s hs t ht => ?_) (fun y => ?_) ha
    · refine And.intro ?_ fun _ => lie_eq_zero_of_unit _ _
      refine sub_mem (add_mem (lie_mem_weightPart hs.1 ht.1) (hψmem p q _ hs.2 _ ht.1)) ?_
      rw [add_comm p q]
      exact hψmem q p _ ht.2 _ hs.1
    · by_cases h : y = x
      · simp [N, Φ, h]
      · simpa [N, Φ, h, w'] using of_mem_weightPart (R := R) w' (0, ⟨y, h⟩)
  refine ⟨(Φ a).left, (Φ a).right, hmem.1, fun c hc => ?_, fun hb hu => ?_⟩
  · have h : c • Φ a = 0 := by rw [← map_smul, hc, map_zero]
    exact ⟨congrArg LieAlgebra.SemiDirectSum.left h, congrArg LieAlgebra.SemiDirectSum.right h⟩
  · rw [← hΨΦ a]
    change η (Φ a).left + θ (Φ a).right = 0
    rw [hb, hu, map_zero, map_zero, add_zero]

/-! ### No torsion -/

/-- No torsion in weight `n` for finitely many generators with weights between a positive `d`
and `n`. -/
theorem eq_zero_of_smul_eq_zero_of_finite {c : R} (hc : ∀ r, c * r = 0 → r = 0) (n : ℕ) :
    ∀ (j d k : ℕ), 0 < d → n < d + j →
      ∀ (Y : Type u) [Finite Y] (w : Y → ℕ), (∀ y, d ≤ w y ∧ w y ≤ n) →
        Nat.card {y // w y = d} = k → ∀ a ∈ weightPart R w n, c • a = 0 → a = 0 := by
  intro j
  induction j with
  | zero =>
    intro d k hd hj Y _ w hw _ a ha _
    have h := isSupportedOn_of_mem_weightPart ha
    have he : ∀ y : Y, False := fun y => by have := hw y; omega
    have hi : includeLetters R {y | w y ≤ n} = 0 := hom_ext fun p => (he p).elim
    rw [IsSupportedOn, hi] at h
    exact h.symm
  | succ j ihj =>
    intro d k
    induction k with
    | zero =>
      intro hd hj Y _ w hw hcard
      have hne : ∀ y, w y ≠ d := fun y hy => by
        have : Nonempty {y // w y = d} := ⟨⟨y, hy⟩⟩
        exact Nat.card_pos.ne' hcard
      exact ihj (d + 1) _ (Nat.succ_pos d) (by omega) Y w
        (fun y => ⟨by have := hw y; have := hne y; omega, (hw y).2⟩) rfl
    | succ k ihk =>
      intro hd hj Y _ w hw hcard a ha hca
      obtain ⟨⟨x, hx⟩⟩ : Nonempty {y // w y = d} := (Nat.card_pos_iff.mp (by omega)).1
      obtain ⟨b, u, hb, hsmul, hzero⟩ := exists_elimination w x ha
      obtain ⟨hcb, hcu⟩ := hsmul c hca
      refine hzero ?_ (eq_zero_of_smul_eq_zero_of_unit hc hcu)
      set w' : ℕ × {y // y ≠ x} → ℕ := fun p => p.1 * w x + w p.2
      set P : Set (ℕ × {y // y ≠ x}) := {p | w' p ≤ n}
      have : Finite P := by
        refine Set.Finite.to_subtype (Set.Finite.subset
          ((Set.finite_Iic n).prod Set.finite_univ) fun p hp => ⟨?_, Set.mem_univ _⟩)
        have hp' : p.1 * w x + w p.2 ≤ n := hp
        have := Nat.le_mul_of_pos_right p.1 (hx.symm ▸ hd : 0 < w x)
        exact Set.mem_Iic.mpr (by omega)
      have hP : ∀ p : P, d ≤ w' p ∧ w' p ≤ n := fun p =>
        ⟨((hw (p.1.2 : Y)).1).trans (Nat.le_add_left _ _), p.2⟩
      have hcard' : Nat.card {p : P // w' p = d} = k := by
        let e : {p : P // w' p = d} ≃ {y : {y // w y = d} // y ≠ ⟨x, hx⟩} :=
          { toFun := fun p => ⟨⟨p.1.1.2, by
                have h : p.1.1.1 * w x + w p.1.1.2 = d := p.2
                have := (hw (p.1.1.2 : Y)).1
                omega⟩, fun h => p.1.1.2.2 (congrArg Subtype.val h)⟩
            invFun := fun y => ⟨⟨(0, ⟨y.1.1, fun h => y.2 (Subtype.ext h)⟩), by
                change 0 * w x + w y.1.1 ≤ n
                rw [zero_mul, zero_add]
                exact (hw _).2⟩, by
              change 0 * w x + w y.1.1 = d
              rw [zero_mul, zero_add]
              exact y.1.2⟩
            left_inv := fun p => by
              have h : p.1.1.1 * w x + w p.1.1.2 = d := p.2
              have h1 := (hw (p.1.1.2 : Y)).1
              have h2 : p.1.1.1 * w x = 0 := by omega
              have h3 : p.1.1.1 = 0 := (Nat.mul_eq_zero.mp h2).resolve_right (by omega)
              exact Subtype.ext (Subtype.ext (Prod.ext h3.symm rfl))
            right_inv := fun y => rfl }
        have := Fintype.ofFinite {y // w y = d}
        classical
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
          Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, hcard, Nat.add_sub_cancel]
      have h0 := ihk hd hj P (fun p => w' p) hP hcard' _ (restrictLetters_mem_weightPart P hb)
        (by rw [← map_smul, hcb, map_zero])
      have := isSupportedOn_of_mem_weightPart hb
      rw [IsSupportedOn, h0, map_zero] at this
      exact this.symm

/-- **No torsion in free Lie algebras.** An element of weight `n`, for positive weights, that a
non-zero-divisor annihilates is zero. -/
theorem eq_zero_of_smul_eq_zero {c : R} (hc : ∀ r, c * r = 0 → r = 0) {w : Y → ℕ}
    (hw : ∀ y, 0 < w y) {n : ℕ} {a : FreeLieAlgebra R Y} (ha : a ∈ weightPart R w n)
    (h : c • a = 0) : a = 0 := by
  obtain ⟨P, hP, hsupp⟩ := exists_finite_isSupportedOn a
  have h1 := restrictLetters_mem_weightPart P ha
  set a' : FreeLieAlgebra R P := restrictLetters R P a with ha'
  set Q : Set P := {p | w (p : Y) ≤ n} with hQ
  have h2 : IsSupportedOn Q a' := isSupportedOn_of_mem_weightPart h1
  have h3 := restrictLetters_mem_weightPart Q h1
  set a'' : FreeLieAlgebra R Q := restrictLetters R Q a' with ha''
  have h4 : c • a'' = 0 := by rw [ha'', ha', ← map_smul, ← map_smul, h, map_zero, map_zero]
  have hwQ : ∀ q : Q, 1 ≤ w ((q : P) : Y) ∧ w ((q : P) : Y) ≤ n := fun q => ⟨hw _, q.2⟩
  have : Finite P := hP.to_subtype
  have h0 : a'' = 0 := eq_zero_of_smul_eq_zero_of_finite hc n (n + 1) 1
    (Nat.card {q : Q // w ((q : P) : Y) = 1}) Nat.one_pos (Nat.lt_add_left 1 (Nat.lt_succ_self n))
    Q (fun q => w ((q : P) : Y)) hwQ rfl a'' h3 h4
  rw [IsSupportedOn, ← ha'', h0, map_zero] at h2
  rw [IsSupportedOn, ← ha', ← h2, map_zero] at hsupp
  exact hsupp.symm

/-- Over a domain of characteristic zero a homogeneous Lie element with zero noncommutative
polynomial is zero. -/
theorem eq_zero_of_toFreeAlgebra_eq_zero_of_charZero [IsDomain R] [CharZero R] {n : ℕ}
    {a : FreeLieAlgebra R Y} (ha : a ∈ gradedPart R Y n) (h : toFreeAlgebra R Y a = 0) :
    a = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rwa [gradedPart_zero, Submodule.mem_bot] at ha
  have h1 := dynkin_toFreeAlgebra_of_mem ha
  rw [h, map_zero, ← Nat.cast_smul_eq_nsmul R] at h1
  exact eq_zero_of_smul_eq_zero
    (fun r hr => (mul_eq_zero.mp hr).resolve_left (Nat.cast_ne_zero.mpr hn.ne'))
    (fun _ => Nat.one_pos) (by rwa [weightPart_one]) h1.symm

/-- Over a domain of characteristic zero homogeneous Lie elements of one degree are determined by
their noncommutative polynomials. -/
theorem eq_of_toFreeAlgebra_eq_of_charZero [IsDomain R] [CharZero R] {n : ℕ}
    {a b : FreeLieAlgebra R Y} (ha : a ∈ gradedPart R Y n) (hb : b ∈ gradedPart R Y n)
    (h : toFreeAlgebra R Y a = toFreeAlgebra R Y b) : a = b :=
  sub_eq_zero.mp (eq_zero_of_toFreeAlgebra_eq_zero_of_charZero (sub_mem ha hb)
    (by rw [map_sub, h, sub_self]))

end FreeLieAlgebra

end
