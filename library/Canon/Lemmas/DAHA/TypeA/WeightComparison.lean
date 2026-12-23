/-
The values in the form of GL_N and on the weight lattice differ by a power of q.
-/
import Canon.Lemmas.DAHA.TypeA.WeightFaithful
import Canon.Lemmas.DAHA.TypeA.WeightWord

/-!
# From the form of `GL_N` to the weight lattice

The algebra with `π X_1 = X_2 π` and the one with `π X_1 = u² X_2 π`, both for `q = u^(2N)`, differ
on homogeneous elements by powers of `u`.  An element of bidegree `(a, b)`, the degrees in `X` and
in `π`, acts on polynomials of degree `d` in the second algebra as `u^(2 b d + k)` times the
corresponding element of the first, and both `τ₊` and `τ₋` keep `k - a b`.  So a word with first
column `(m, l)` has at a polynomial of degree `d` the values that differ by `u^(m l d²)`.

## Main results

* `DAHA.TypeA.weightEvaluation_tauWord_eq`: the evaluations of the two forms.
* `DAHA.TypeA.weightQuotient_eq_smul_jonesValue`: the two DAHA-Jones values.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ}

/-- The algebra of `GL_N` with `q = u^(2N)`. -/
abbrev GlAlgebra (n : ℕ) (u v : Kˣ) : Type _ := ScaledAlgebra n ((u ^ (n + 1)) ^ 2) 1 v

/-- The algebra with `π X_1 = u² X_2 π` and `q = u^(2N)`. -/
abbrev RootAlgebra (n : ℕ) (u v : Kˣ) : Type _ := ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v

variable {u v : Kˣ}

/-- Corresponding elements of bidegree `(a, b)` of the two algebras, with the power `k` of `u`
between them. -/
inductive Twist (n : ℕ) (u v : Kˣ) :
    ℤ → ℤ → ℤ → GlAlgebra n u v → RootAlgebra n u v → Prop
  | scalar (c : Kˣ) (k : ℤ) :
      Twist n u v 0 0 k (scalar _ c : (GlAlgebra n u v)ˣ)
        (scalar _ (c * u ^ k) : (RootAlgebra n u v)ˣ)
  | hecke (i : ℕ) (hi : i < n) :
      Twist n u v 0 0 0 (tUnit i : (GlAlgebra n u v)ˣ) (tUnit i : (RootAlgebra n u v)ˣ)
  | heckeInv (i : ℕ) (hi : i < n) :
      Twist n u v 0 0 0 (↑(tUnit i : (GlAlgebra n u v)ˣ)⁻¹)
        (↑(tUnit i : (RootAlgebra n u v)ˣ)⁻¹)
  | x : Twist n u v 1 0 0 (xUnit : (GlAlgebra n u v)ˣ) (xUnit : (RootAlgebra n u v)ˣ)
  | xInv : Twist n u v (-1) 0 0 (↑(xUnit : (GlAlgebra n u v)ˣ)⁻¹)
      (↑(xUnit : (RootAlgebra n u v)ˣ)⁻¹)
  | pi : Twist n u v 0 1 0 (piUnit : (GlAlgebra n u v)ˣ) (piUnit : (RootAlgebra n u v)ˣ)
  | piInv : Twist n u v 0 (-1) 0 (↑(piUnit : (GlAlgebra n u v)ˣ)⁻¹)
      (↑(piUnit : (RootAlgebra n u v)ˣ)⁻¹)
  | zero (a b k : ℤ) : Twist n u v a b k 0 0
  | add {a b k : ℤ} {H J : GlAlgebra n u v} {H' J' : RootAlgebra n u v} :
      Twist n u v a b k H H' → Twist n u v a b k J J' → Twist n u v a b k (H + J) (H' + J')
  | smul {a b k : ℤ} (c : K) {H : GlAlgebra n u v} {H' : RootAlgebra n u v} :
      Twist n u v a b k H H' → Twist n u v a b k (c • H) (c • H')
  | mul {a₁ b₁ k₁ a₂ b₂ k₂ : ℤ} {H J : GlAlgebra n u v} {H' J' : RootAlgebra n u v} :
      Twist n u v a₁ b₁ k₁ H H' → Twist n u v a₂ b₂ k₂ J J' →
        Twist n u v (a₁ + a₂) (b₁ + b₂) (k₁ + k₂ + 2 * b₁ * a₂) (H * J) (H' * J')

/-- The values of an algebra map on an invertible element and on its inverse. -/
theorem map_unit_values {A B : Type*} [Ring A] [Ring B] [_root_.Algebra K A] [_root_.Algebra K B]
    {f : A →ₐ[K] B} {w : Aˣ} {w' : Bˣ} (h : Units.map (f : A →* B) w = w') :
    f w = w' ∧ f ↑w⁻¹ = ↑w'⁻¹ :=
  ⟨congrArg Units.val h, congrArg Units.inv h⟩

namespace Twist

/-- The degrees may be rewritten. -/
theorem of_eq {a b k a' b' k' : ℤ} {H : GlAlgebra n u v} {H' : RootAlgebra n u v}
    (h : Twist n u v a b k H H') (ha : a = a') (hb : b = b') (hk : k = k') :
    Twist n u v a' b' k' H H' := ha ▸ hb ▸ hk ▸ h

/-- A product of elements of degree `b = 0` on the left adds the powers. -/
theorem mul_zero_left {a k a₂ b₂ k₂ : ℤ} {H J : GlAlgebra n u v} {H' J' : RootAlgebra n u v}
    (h : Twist n u v a 0 k H H') (h₂ : Twist n u v a₂ b₂ k₂ J J') :
    Twist n u v (a + a₂) b₂ (k + k₂) (H * J) (H' * J') :=
  (h.mul h₂).of_eq rfl (zero_add _) (by ring)

/-- The products of the `T_i`, and their inverses, correspond. -/
theorem down (k : ℕ) (hk : k ≤ n) :
    Twist n u v 0 0 0 (Words.down tUnit k : (GlAlgebra n u v)ˣ)
        (Words.down tUnit k : (RootAlgebra n u v)ˣ) ∧
      Twist n u v 0 0 0 (↑(Words.down tUnit k : (GlAlgebra n u v)ˣ)⁻¹)
        (↑(Words.down tUnit k : (RootAlgebra n u v)ˣ)⁻¹) := by
  induction k with
  | zero =>
    have h := Twist.scalar (n := n) (u := u) (v := v) 1 0
    refine ⟨?_, ?_⟩ <;> simpa [Words.down, DAHA.TypeA.scalar] using h
  | succ k ih =>
    obtain ⟨h, h'⟩ := ih (by omega)
    refine ⟨?_, ?_⟩
    · simpa [Words.down] using (Twist.hecke k hk).mul_zero_left h
    · simpa [Words.down, mul_inv_rev] using h'.mul_zero_left (Twist.heckeInv k hk)

/-- `Y_1` and its inverse correspond. -/
theorem yZero :
    Twist n u v 0 1 0 (y 0 : (GlAlgebra n u v)ˣ) (y 0 : (RootAlgebra n u v)ˣ) ∧
      Twist n u v 0 (-1) 0 (↑(y 0 : (GlAlgebra n u v)ˣ)⁻¹)
        (↑(y 0 : (RootAlgebra n u v)ˣ)⁻¹) := by
  obtain ⟨h, h'⟩ := down (n := n) (u := u) (v := v) n le_rfl
  refine ⟨?_, ?_⟩
  · simpa [y] using Twist.pi.mul h
  · simpa [y, mul_inv_rev] using h'.mul Twist.piInv

/-- A product with scalars in front. -/
theorem scalar_mul {a b k : ℤ} {H : GlAlgebra n u v} {H' : RootAlgebra n u v}
    (h : Twist n u v a b k H H') (c c' : Kˣ) (j : ℤ) (hc : c' = c * u ^ j) :
    Twist n u v a b (j + k) ((DAHA.TypeA.scalar _ c : (GlAlgebra n u v)ˣ) * H)
      ((DAHA.TypeA.scalar _ c' : (RootAlgebra n u v)ˣ) * H') :=
  hc ▸ ((Twist.scalar c j).mul_zero_left h).of_eq (zero_add _) rfl rfl

end Twist

/-- The monomials in the `X_j` correspond. -/
theorem twist_xMonomial (a : Exponent n) :
    Twist n u v (∑ j, a j) 0 0 (xMonomial (Multiplicative.ofAdd a) : (GlAlgebra n u v)ˣ)
      (xMonomial (Multiplicative.ofAdd a) : (RootAlgebra n u v)ˣ) := by
  let X : Exponent n → (GlAlgebra n u v)ˣ := fun a => xMonomial (Multiplicative.ofAdd a)
  let X' : Exponent n → (RootAlgebra n u v)ˣ := fun a => xMonomial (Multiplicative.ofAdd a)
  let H : AddSubgroup (Exponent n) :=
    { carrier := {a | Twist n u v (∑ j, a j) 0 0 (X a) (X' a) ∧
        Twist n u v (∑ j, (-a) j) 0 0 (X (-a)) (X' (-a))}
      zero_mem' := by
        have h := Twist.scalar (n := n) (u := u) (v := v) 1 0
        simpa [X, X', scalar] using h
      add_mem' := fun {a b} ha hb => by
        refine ⟨?_, ?_⟩
        · simpa [X, X', ofAdd_add, Finset.sum_add_distrib] using ha.1.mul_zero_left hb.1
        · simpa [X, X', neg_add, ofAdd_add, Finset.sum_add_distrib] using
            hb.2.mul_zero_left ha.2
      neg_mem' := fun {a} ha => ⟨ha.2, by simpa [X, X'] using ha.1⟩ }
  suffices h : a ∈ H from h.1
  rw [show a = ∑ j, a j • eps j from funext fun k => by simp [eps, Pi.single_apply]]
  refine AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ ?_ _
  have key : ∀ k ≤ n,
      Twist n u v 1 0 0 (x k : (GlAlgebra n u v)ˣ) (x k : (RootAlgebra n u v)ˣ) ∧
        Twist n u v (-1) 0 0 (↑(x k : (GlAlgebra n u v)ˣ)⁻¹)
          (↑(x k : (RootAlgebra n u v)ˣ)⁻¹) := fun k hk => by
    induction k with
    | zero =>
      simp only [x, Words.lift_zero]
      exact ⟨Twist.x, Twist.xInv⟩
    | succ k ih =>
      obtain ⟨h, h'⟩ := ih (by omega)
      refine ⟨?_, ?_⟩
      · simpa [x, Words.lift_succ] using
          ((Twist.hecke k hk).mul_zero_left h).mul_zero_left (Twist.hecke k hk)
      · simpa [x, Words.lift_succ, mul_inv_rev, mul_assoc] using
          (Twist.heckeInv k hk).mul_zero_left (h'.mul_zero_left (Twist.heckeInv k hk))
  have he : ∀ {q e : Kˣ}, (xMonomial (Multiplicative.ofAdd (eps j)) : (ScaledAlgebra n q e v)ˣ) = x j :=
    fun {q e} => Units.ext (by
      simpa [scaledOfLaurent, mon] using ofLaurent_mon_eps (q := q) (e := e) (v := v) j)
  have hs : ∑ k, eps j k = 1 := by simp [eps]
  obtain ⟨h, h'⟩ := key j (Nat.le_of_lt_succ j.2)
  refine ⟨?_, ?_⟩
  · simpa [X, X', he, hs] using h
  · simpa [X, X', ofAdd_neg, he, hs] using h'

/-- A homogeneous polynomial in the `X_j` corresponds to itself. -/
theorem twist_ofLaurent {P : Laurent K n} {d : ℤ} (hP : P ∈ degreePart K n d) :
    Twist n u v d 0 0 (scaledOfLaurent P) (scaledOfLaurent P) := by
  induction hP using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    rw [Set.mem_ofPred_eq] at ha
    subst ha
    simpa [scaledOfLaurent, mon] using twist_xMonomial (u := u) (v := v) a
  | zero => simpa using Twist.zero d 0 0
  | add p p' _ _ hp hp' => simpa using hp.add hp'
  | smul c p _ hp => simpa using hp.smul c

/-- Algebra maps that send the generators to corresponding elements, the bidegree `(a, b)` to
`(α a + β b, γ a + δ b)`, and keep `k - a b`, do so for all elements. -/
theorem Twist.map (α β γ δ : ℤ) (hdet : α * δ - β * γ = 1)
    (f : GlAlgebra n u v →ₐ[K] GlAlgebra n u v) (f' : RootAlgebra n u v →ₐ[K] RootAlgebra n u v)
    (ht : ∀ i, Units.map (f : GlAlgebra n u v →* GlAlgebra n u v) (tUnit i) = tUnit i)
    (ht' : ∀ i, Units.map (f' : RootAlgebra n u v →* RootAlgebra n u v) (tUnit i) = tUnit i)
    (hx : Twist n u v α γ (α * γ) (f (xUnit : (GlAlgebra n u v)ˣ))
      (f' (xUnit : (RootAlgebra n u v)ˣ)))
    (hx' : Twist n u v (-α) (-γ) (α * γ) (f (↑(xUnit : (GlAlgebra n u v)ˣ)⁻¹))
      (f' (↑(xUnit : (RootAlgebra n u v)ˣ)⁻¹)))
    (hp : Twist n u v β δ (β * δ) (f (piUnit : (GlAlgebra n u v)ˣ))
      (f' (piUnit : (RootAlgebra n u v)ˣ)))
    (hp' : Twist n u v (-β) (-δ) (β * δ) (f (↑(piUnit : (GlAlgebra n u v)ˣ)⁻¹))
      (f' (↑(piUnit : (RootAlgebra n u v)ˣ)⁻¹)))
    {a b k : ℤ} {H : GlAlgebra n u v} {H' : RootAlgebra n u v} (h : Twist n u v a b k H H') :
    Twist n u v (α * a + β * b) (γ * a + δ * b)
      (k + (α * a + β * b) * (γ * a + δ * b) - a * b) (f H) (f' H') := by
  induction h with
  | scalar c k =>
    simp only [DAHA.TypeA.scalar, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      AlgHom.commutes]
    exact (Twist.scalar c k).of_eq (by ring) (by ring) (by ring)
  | hecke i hi =>
    rw [(map_unit_values (ht i)).1, (map_unit_values (ht' i)).1]
    exact (Twist.hecke i hi).of_eq (by ring) (by ring) (by ring)
  | heckeInv i hi =>
    rw [(map_unit_values (ht i)).2, (map_unit_values (ht' i)).2]
    exact (Twist.heckeInv i hi).of_eq (by ring) (by ring) (by ring)
  | x => exact hx.of_eq (by ring) (by ring) (by ring)
  | xInv => exact hx'.of_eq (by ring) (by ring) (by ring)
  | pi => exact hp.of_eq (by ring) (by ring) (by ring)
  | piInv => exact hp'.of_eq (by ring) (by ring) (by ring)
  | zero a b k => simpa using Twist.zero _ _ _
  | add _ _ ih ih' => simpa using ih.add ih'
  | smul c _ ih => simpa using ih.smul c
  | @mul a₁ b₁ k₁ a₂ b₂ k₂ _ _ _ _ _ _ ih ih' =>
    rw [map_mul, map_mul]
    exact (ih.mul ih').of_eq (by ring) (by ring)
      (by linear_combination (-(a₁ * b₂ - a₂ * b₁)) * hdet)

/-- A scalar of the weight lattice is that of `GL_N` times a power of `u`. -/
theorem weight_scalar_eq (n : ℕ) (u : Kˣ) :
    (u ^ n)⁻¹ = (u ^ (n + 1))⁻¹ * u ^ (1 : ℤ) ∧ u ^ n = u ^ (n + 1) * u ^ (-1 : ℤ) := by
  constructor <;> rw [pow_succ] <;> simp

/-- `τ₊` and its inverse keep `k - a b`. -/
theorem Twist.plus {a b k : ℤ} {H : GlAlgebra n u v} {H' : RootAlgebra n u v}
    (h : Twist n u v a b k H H') :
    Twist n u v (a + b) b (k + (a + b) * b - a * b) (tauPlus (u ^ (n + 1)) H)
        (plusEquiv (u ^ n)⁻¹ H') ∧
      Twist n u v (a - b) b (k + (a - b) * b - a * b) ((tauPlus (u ^ (n + 1))).symm H)
        ((plusEquiv (u ^ n)⁻¹).symm H') := by
  obtain ⟨hc, hc'⟩ := weight_scalar_eq n u
  obtain ⟨fx, fp, ft⟩ := piHom_apply (n := n) (q := (u ^ (n + 1)) ^ 2) (e := 1) (v := v)
    (u ^ (n + 1))⁻¹
  obtain ⟨gx, gp, gt⟩ := piHom_apply (n := n) (q := u ^ (2 * (n + 1))) (e := u ^ 2) (v := v)
    (u ^ n)⁻¹
  obtain ⟨ix, ip, it⟩ := piInvHom_apply (n := n) (q := (u ^ (n + 1)) ^ 2) (e := 1) (v := v)
    (u ^ (n + 1))⁻¹⁻¹
  obtain ⟨jx, jp, jt⟩ := piInvHom_apply (n := n) (q := u ^ (2 * (n + 1))) (e := u ^ 2) (v := v)
    (u ^ n)⁻¹⁻¹
  refine ⟨?_, ?_⟩
  · refine (Twist.map 1 1 0 1 (by ring) (piHom _) (piHom _) ft gt ?_ ?_ ?_ ?_ h).of_eq (by ring)
      (by ring) (by ring)
    · rw [(map_unit_values fx).1, (map_unit_values gx).1]
      exact Twist.x.of_eq rfl rfl (by ring)
    · rw [(map_unit_values fx).2, (map_unit_values gx).2]
      exact Twist.xInv.of_eq rfl rfl (by ring)
    · rw [(map_unit_values fp).1, (map_unit_values gp).1]
      simpa [mul_assoc] using (Twist.x.mul Twist.pi).scalar_mul _ _ 1 hc
    · rw [(map_unit_values fp).2, (map_unit_values gp).2]
      have h' := (Twist.piInv.mul Twist.xInv (n := n) (u := u) (v := v)).mul
        (Twist.scalar (u ^ (n + 1)) (-1))
      rw [← hc'] at h'
      simpa [mul_inv_rev, mul_assoc, DAHA.TypeA.scalar_inv] using h'
  · refine (Twist.map 1 (-1) 0 1 (by ring) (piInvHom _) (piInvHom _) it jt ?_ ?_ ?_ ?_ h).of_eq
      (by ring) (by ring) (by ring)
    · rw [(map_unit_values ix).1, (map_unit_values jx).1]
      exact Twist.x.of_eq rfl rfl (by ring)
    · rw [(map_unit_values ix).2, (map_unit_values jx).2]
      exact Twist.xInv.of_eq rfl rfl (by ring)
    · rw [(map_unit_values ip).1, (map_unit_values jp).1]
      simpa [mul_assoc] using (Twist.xInv.mul Twist.pi).scalar_mul
        (u ^ (n + 1))⁻¹⁻¹ (u ^ n)⁻¹⁻¹ (-1) (by simpa using hc')
    · rw [(map_unit_values ip).2, (map_unit_values jp).2]
      have h' := (Twist.piInv.mul Twist.x (n := n) (u := u) (v := v)).mul
        (Twist.scalar (u ^ (n + 1))⁻¹ 1)
      rw [← hc] at h'
      simpa [mul_inv_rev, mul_assoc, DAHA.TypeA.scalar_inv] using h'

/-- `τ₋` and its inverse keep `k - a b`. -/
theorem Twist.minus {a b k : ℤ} {H : GlAlgebra n u v} {H' : RootAlgebra n u v}
    (h : Twist n u v a b k H H') :
    Twist n u v a (a + b) (k + a * (a + b) - a * b) (tauMinus (u ^ (n + 1)) H)
        (minusEquiv (u ^ n) H') ∧
      Twist n u v a (b - a) (k + a * (b - a) - a * b) ((tauMinus (u ^ (n + 1))).symm H)
        ((minusEquiv (u ^ n)).symm H') := by
  obtain ⟨hc, hc'⟩ := weight_scalar_eq n u
  obtain ⟨fx, fp, ft⟩ := xHom_apply (n := n) (q := (u ^ (n + 1)) ^ 2) (e := 1) (v := v)
    (u ^ (n + 1))
  obtain ⟨gx, gp, gt⟩ := xHom_apply (n := n) (q := u ^ (2 * (n + 1))) (e := u ^ 2) (v := v)
    (u ^ n)
  obtain ⟨ix, ip, it⟩ := xInvHom_apply (n := n) (q := (u ^ (n + 1)) ^ 2) (e := 1) (v := v)
    (u ^ (n + 1))⁻¹
  obtain ⟨jx, jp, jt⟩ := xInvHom_apply (n := n) (q := u ^ (2 * (n + 1))) (e := u ^ 2) (v := v)
    (u ^ n)⁻¹
  obtain ⟨hy, hy'⟩ := Twist.yZero (n := n) (u := u) (v := v)
  refine ⟨?_, ?_⟩
  · refine (Twist.map 1 0 1 1 (by ring) (xHom _) (xHom _) ft gt ?_ ?_ ?_ ?_ h).of_eq (by ring)
      (by ring) (by ring)
    · rw [(map_unit_values fx).1, (map_unit_values gx).1]
      simpa [mul_assoc] using (hy.mul Twist.x).scalar_mul _ _ (-1) hc'
    · rw [(map_unit_values fx).2, (map_unit_values gx).2]
      have h' := (Twist.xInv.mul hy').mul (Twist.scalar (u ^ (n + 1))⁻¹ 1)
      rw [← hc] at h'
      simpa [mul_inv_rev, mul_assoc, DAHA.TypeA.scalar_inv] using h'
    · rw [(map_unit_values fp).1, (map_unit_values gp).1]
      exact Twist.pi.of_eq rfl rfl (by ring)
    · rw [(map_unit_values fp).2, (map_unit_values gp).2]
      exact Twist.piInv.of_eq rfl rfl (by ring)
  · refine (Twist.map 1 0 (-1) 1 (by ring) (xInvHom _) (xInvHom _) it jt ?_ ?_ ?_ ?_ h).of_eq
      (by ring) (by ring) (by ring)
    · rw [(map_unit_values ix).1, (map_unit_values jx).1]
      simpa [mul_assoc] using (hy'.mul Twist.x).scalar_mul _ _ 1 hc
    · rw [(map_unit_values ix).2, (map_unit_values jx).2]
      have h' := (Twist.xInv.mul hy).mul (Twist.scalar (u ^ (n + 1)) (-1))
      rw [← hc'] at h'
      simpa [mul_inv_rev, mul_assoc, DAHA.TypeA.scalar_inv] using h'
    · rw [(map_unit_values ip).1, (map_unit_values jp).1]
      exact Twist.pi.of_eq rfl rfl (by ring)
    · rw [(map_unit_values ip).2, (map_unit_values jp).2]
      exact Twist.piInv.of_eq rfl rfl (by ring)

/-- A word keeps `k - a b` and acts on the bidegree by its matrix. -/
theorem Twist.word (g : FreeGroup (Fin 2)) :
    ∀ {a b k : ℤ} {H : GlAlgebra n u v} {H' : RootAlgebra n u v}, Twist n u v a b k H H' →
      let M := (modularImage g).1
      Twist n u v (M 0 0 * a + M 0 1 * b) (M 1 0 * a + M 1 1 * b)
        (k + (M 0 0 * a + M 0 1 * b) * (M 1 0 * a + M 1 1 * b) - a * b)
        (tauWord n (u ^ (n + 1)) v g H)
        (scalarTauWord n (u ^ (2 * (n + 1))) (u ^ 2) v (u ^ n) g H') := by
  induction g using FreeGroup.induction_on with
  | C1 => intro a b k H H' h; simpa using h
  | of j =>
    intro a b k H H' h
    fin_cases j
    · simpa [modularImage, tauWord, scalarTauWord, upperLetter] using h.plus.1
    · simpa [modularImage, tauWord, scalarTauWord, lowerLetter] using h.minus.1
  | inv_of j _ =>
    intro a b k H H' h
    have hu : (upperLetter⁻¹).1 = !![1, -1; 0, 1] := by decide
    have hl : (lowerLetter⁻¹).1 = !![1, 0; -1, 1] := by decide
    fin_cases j
    · simpa [modularImage, tauWord, scalarTauWord, hu, AlgEquiv.aut_inv, sub_eq_add_neg] using
        h.plus.2
    · simpa [modularImage, tauWord, scalarTauWord, hl, AlgEquiv.aut_inv, sub_eq_add_neg,
        add_comm] using h.minus.2
  | mul g g' hg hg' =>
    intro a b k H H' h
    have h' := hg (hg' h)
    simp only [map_mul, AlgEquiv.mul_apply, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two] at h' ⊢
    exact h'.of_eq (by ring) (by ring) (by ring)

/-- The element and its correspondent act on polynomials of degree `d` with the factor
`u^(2 b d + k)` between them, and raise the degree by `a`. -/
theorem Twist.apply {a b k : ℤ} {H : GlAlgebra n u v} {H' : RootAlgebra n u v}
    (h : Twist n u v a b k H H') :
    ∀ {d : ℤ} {f : Laurent K n}, f ∈ degreePart K n d →
      scaledRep n ((u ^ (n + 1)) ^ 2) 1 v H f ∈ degreePart K n (a + d) ∧
        scaledRep n (u ^ (2 * (n + 1))) (u ^ 2) v H' f =
          ((u ^ (2 * b * d + k) : Kˣ) : K) • scaledRep n ((u ^ (n + 1)) ^ 2) 1 v H f := by
  obtain ⟨fx, fp, ft⟩ := polynomialRep_units n ((u ^ (n + 1)) ^ 2) 1 v
  obtain ⟨gx, gp, gt⟩ := polynomialRep_units n (u ^ (2 * (n + 1))) (u ^ 2) v
  induction h with
  | scalar c k =>
    intro d f hf
    simp only [DAHA.TypeA.scalar, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      AlgHom.commutes, Module.algebraMap_end_apply]
    refine ⟨(zero_add d).symm ▸ Submodule.smul_mem _ (c : K) hf, ?_⟩
    rw [smul_smul, ← Units.val_mul]
    congr 2
    simp [mul_comm]
  | hecke i hi =>
    intro d f hf
    rw [(map_unit_values (ft i)).1, (map_unit_values (gt i)).1, heckeUnit_apply v hi]
    exact ⟨by simpa using demazureLusztig_mem_degreePart v ⟨i, hi⟩ hf, by simp⟩
  | heckeInv i hi =>
    intro d f hf
    rw [(map_unit_values (ft i)).2, (map_unit_values (gt i)).2, heckeUnit_inv_apply v hi]
    exact ⟨(zero_add d).symm ▸ sub_mem (demazureLusztig_mem_degreePart v ⟨i, hi⟩ hf)
      (Submodule.smul_mem _ _ hf), by simp⟩
  | x =>
    intro d f hf
    rw [(map_unit_values fx).1, (map_unit_values gx).1, monUnit_apply]
    exact ⟨by simpa [eps] using mon_mul_mem_degreePart (eps 0) hf, by simp⟩
  | xInv =>
    intro d f hf
    rw [(map_unit_values fx).2, (map_unit_values gx).2]
    refine ⟨?_, by simp⟩
    show mon (-eps 0) * f ∈ _
    simpa [eps, Pi.single_apply, Finset.sum_neg_distrib] using mon_mul_mem_degreePart (-eps 0) hf
  | pi =>
    intro d f hf
    rw [(map_unit_values fp).1, (map_unit_values gp).1, shiftUnit_apply, shiftUnit_apply]
    refine ⟨by simpa using shift_mem_degreePart _ _ hf, ?_⟩
    have hq : (u ^ (n + 1)) ^ 2 = u ^ (2 * (n + 1)) := by rw [← pow_mul, mul_comm]
    rw [hq, shift_eq_smul _ (u ^ 2) hf, shift_eq_smul _ 1 hf, smul_smul, ← Units.val_mul]
    congr 2
    rw [← zpow_natCast u 2, one_mul, mul_zpow, ← zpow_mul]
    congr 2
    push_cast
    ring
  | piInv =>
    intro d f hf
    rw [(map_unit_values fp).2, (map_unit_values gp).2]
    show (scaledShift ((u ^ (n + 1)) ^ 2) 1).symm f ∈ _ ∧
      (scaledShift (u ^ (2 * (n + 1))) (u ^ 2)).symm f = _ • (scaledShift ((u ^ (n + 1)) ^ 2) 1).symm f
    have hg := shift_symm_mem_degreePart ((u ^ (n + 1)) ^ 2) 1 hf
    refine ⟨by simpa using hg, ?_⟩
    have hq : (u ^ (n + 1)) ^ 2 = u ^ (2 * (n + 1)) := by rw [← pow_mul, mul_comm]
    rw [hq] at hg ⊢
    generalize hgdef : (scaledShift (u ^ (2 * (n + 1))) (1 : Kˣ)).symm f = g at hg ⊢
    have hfg : f = scaledShift (u ^ (2 * (n + 1))) 1 g := by rw [← hgdef, AlgEquiv.apply_symm_apply]
    rw [AlgEquiv.symm_apply_eq, map_smul, hfg, shift_eq_smul _ 1 hg, shift_eq_smul _ (u ^ 2) hg,
      smul_smul, ← Units.val_mul]
    congr 2
    rw [← zpow_natCast u 2, one_mul, mul_zpow, ← zpow_mul, ← mul_assoc, ← zpow_add]
    simp only [show 2 * (-1) * d + 0 + ((2 : ℕ) : ℤ) * d = 0 by push_cast; ring, zpow_zero,
      one_mul]
  | zero a b k => intro d f hf; simp
  | add _ _ ih ih' =>
    intro d f hf
    obtain ⟨h1, h2⟩ := ih hf
    obtain ⟨h3, h4⟩ := ih' hf
    simp only [map_add, LinearMap.add_apply, smul_add]
    exact ⟨add_mem h1 h3, by rw [h2, h4]⟩
  | smul c _ ih =>
    intro d f hf
    obtain ⟨h1, h2⟩ := ih hf
    simp only [map_smul, LinearMap.smul_apply]
    exact ⟨Submodule.smul_mem _ _ h1, by rw [h2, smul_comm]⟩
  | @mul a₁ b₁ k₁ a₂ b₂ k₂ _ _ _ _ _ _ ih ih' =>
    intro d f hf
    obtain ⟨h1, h2⟩ := ih' hf
    obtain ⟨h3, h4⟩ := ih h1
    simp only [map_mul, Module.End.mul_apply, h2, map_smul, h4, smul_smul, ← Units.val_mul]
    refine ⟨by simpa [add_assoc] using h3, ?_⟩
    rw [← zpow_add]
    congr 3
    ring

/-- On a homogeneous polynomial of degree `d` the evaluation of a word on the weight lattice is
`u^(m l d²)` times that in the form of `GL_N`, `(m, l)` the first column of the matrix. -/
theorem weightEvaluation_tauWord_eq {P : Laurent K n} {d : ℤ} (hP : P ∈ degreePart K n d)
    (g : FreeGroup (Fin 2)) :
    weightEvaluation n u v (weightTauWord n u v g (toWeight n u v (scaledOfLaurent P))) =
      ((u ^ ((modularImage g).1 0 0 * (modularImage g).1 1 0 * d ^ 2) : Kˣ) : K) *
        scaledEvaluation n ((u ^ (n + 1)) ^ 2) 1 v (tauWord n (u ^ (n + 1)) v g (scaledOfLaurent P)) := by
  have h := ((twist_ofLaurent (u := u) (v := v) hP).word g).apply (d := 0) (f := 1)
    (by rw [← mon_zero]; exact mon_mem_degreePart (by simp))
  rw [weightTauWord_toWeight, weightEvaluation_toWeight]
  simp only [scaledEvaluation, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
    AlgHom.toLinearMap_apply, h.2, map_smul, smul_eq_mul]
  congr 3
  ring

/-- The DAHA-Jones values of `A_n` and of `GL_N` at a homogeneous polynomial of degree `d` differ by
the power `u^(m l d²) = q^(m l d² / (2N))`, `(m, l)` the first column of the word. -/
theorem weightQuotient_eq_smul_jonesValue {P : Laurent K n} {d : ℤ}
    (hP : P ∈ degreePart K n d) (g : FreeGroup (Fin 2)) :
    weightEvaluation n u v (weightTauWord n u v g (toWeight n u v (scaledOfLaurent P))) /
        evalRho v P =
      ((u ^ ((modularImage g).1 0 0 * (modularImage g).1 1 0 * d ^ 2) : Kˣ) : K) *
        (evaluation n ((u ^ (n + 1)) ^ 2) v (tauWord n (u ^ (n + 1)) v g (ofLaurent P)) /
        evalRho v P) := by
  rw [weightEvaluation_tauWord_eq hP, mul_div_assoc]

end DAHA.TypeA
