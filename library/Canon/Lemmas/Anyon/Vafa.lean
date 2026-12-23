/-
Vafa's theorem for braided fusion theories in the F- and R-symbol form.
-/
import Canon.Lemmas.Anyon.Spin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# Vafa's theorem

In a braided fusion theory with duality in the F- and R-symbol form, with fusion spaces of
dimension at most one, the topological spins are roots of unity, of an order bounded in terms of
the fusion rules alone (`Anyon.exists_pow_topologicalSpin_eq_one`, Kitaev's Theorem E.10).

The proof is Kitaev's. For labels `x y z` with total charge `u`, the two hexagon equations say
that the double exchange of `x` with the pair `y z` is conjugate, by unitary F-moves, to the
double exchange of `x` with `y` followed by that of `x` with `z`. The three double exchanges are
diagonal in the inner labels `r` of the trees `x (y z)`, `p` of the trees `(x y) z` and `q` of
the trees `y (z x)`, with the scalars `θ_u / (θ_x θ_r)`, `θ_p / (θ_x θ_y)` and
`θ_q / (θ_x θ_z)` of Kitaev's (216), so the determinants give

`∏_p θ_p * ∏_q θ_q * ∏_r θ_r = (θ_x θ_y θ_z θ_u) ^ n`,

where `n` is the number of trees of each kind (`Anyon.prod_topologicalSpin_mul`). For the labels
`a, a, ā` with total charge `a` this is a relation `∏_b θ_b ^ X a b = 1` with an integer matrix
`X` that depends on the fusion rules only and is strictly diagonally dominant
(`Anyon.vafaMatrix`, `Anyon.det_vafaMatrix_ne_zero`); multiplying the relations with the entries
of the adjugate matrix as exponents gives `θ_a ^ det X = 1`.
-/

namespace Anyon

open Matrix

variable {M : Type*} [Fintype M] {N : M → M → M → Prop} [∀ a b c, Decidable (N a b c)]
  {F : M → M → M → M → M → M → ℂ} {R : M → M → M → ℂ} {one : M} {dual : M → M}

/-- Two matrix identities `D₁ C D₂ = A D₃ B` and `E₁ C E₂ = A E₃ B` between unitary matrices
`A`, `B`, `C` and diagonal matrices: the determinant of `D₃ E₃ᴴ` is that of `D₁ E₁ᴴ` times that
of `D₂ E₂ᴴ`. -/
theorem prod_mul_star_of_conj {P Q S : Type*} [Fintype P] [Fintype Q] [Fintype S]
    [DecidableEq P] [DecidableEq Q] [DecidableEq S]
    {A : Matrix P S ℂ} {B : Matrix S Q ℂ} {C : Matrix P Q ℂ}
    (hA : A * Aᴴ = 1) (hA' : Aᴴ * A = 1) (hB : B * Bᴴ = 1) (hC : C * Cᴴ = 1) (hC' : Cᴴ * C = 1)
    {d₁ e₁ : P → ℂ} {d₂ e₂ : Q → ℂ} {d₃ e₃ : S → ℂ}
    (h₁ : diagonal d₁ * C * diagonal d₂ = A * diagonal d₃ * B)
    (h₂ : diagonal e₁ * C * diagonal e₂ = A * diagonal e₃ * B) :
    ∏ r, d₃ r * star (e₃ r) = (∏ p, d₁ p * star (e₁ p)) * ∏ q, d₂ q * star (e₂ q) := by
  have h₂' := congrArg conjTranspose h₂
  simp only [conjTranspose_mul, diagonal_conjTranspose, Matrix.mul_assoc] at h₂'
  have key : A * diagonal (fun r => d₃ r * star (e₃ r)) * Aᴴ =
      diagonal d₁ * (C * diagonal (fun q => d₂ q * star (e₂ q)) * Cᴴ) * diagonal (star e₁) := by
    calc A * diagonal (fun r => d₃ r * star (e₃ r)) * Aᴴ
        = A * diagonal d₃ * B * (Bᴴ * (diagonal (star e₃) * Aᴴ)) := by
          rw [Matrix.mul_assoc (A * diagonal d₃) B, ← Matrix.mul_assoc B, hB, Matrix.one_mul,
            Matrix.mul_assoc A (diagonal d₃), ← Matrix.mul_assoc (diagonal d₃),
            diagonal_mul_diagonal, Matrix.mul_assoc]
          rfl
      _ = diagonal d₁ * C * diagonal d₂ * (diagonal (star e₂) * (Cᴴ * diagonal (star e₁))) := by
          rw [h₁, h₂']
      _ = _ := by
          rw [Matrix.mul_assoc (diagonal d₁ * C), ← Matrix.mul_assoc (diagonal d₂),
            diagonal_mul_diagonal]
          simp only [Matrix.mul_assoc]
          rfl
  have hdet := congrArg det key
  rw [det_conj_of_mul_eq_one hA hA', det_mul, det_mul, det_conj_of_mul_eq_one hC hC',
    det_diagonal, det_diagonal, det_diagonal, det_diagonal] at hdet
  rw [hdet, Finset.prod_mul_distrib (f := d₁)]
  simp only [Pi.star_apply]
  ring

/-- The matrix of an F-move of unitary F-symbols, with rows the inner labels of the trees
`(a b) c` and columns the inner labels of the trees `a (b c)`, is a unitary matrix. The two sets
of inner labels may be given by any predicates equivalent to the fusion rules. -/
theorem fSymbol_matrix_unitary [DecidableEq M] (hU : Unitary N F) (a b c u : M)
    {p q : M → Prop} [DecidablePred p] [DecidablePred q] (hp : ∀ e, p e ↔ N a b e ∧ N e c u)
    (hq : ∀ f, q f ↔ N a f u ∧ N b c f) :
    (of fun (e : {e // p e}) (f : {f // q f}) => F a b c u e f) *
        (of fun (e : {e // p e}) (f : {f // q f}) => F a b c u e f)ᴴ = 1 ∧
      (of fun (e : {e // p e}) (f : {f // q f}) => F a b c u e f)ᴴ *
        (of fun (e : {e // p e}) (f : {f // q f}) => F a b c u e f) = 1 := by
  constructor
  · ext e e'
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, of_apply]
    rw [← Finset.sum_subtype (Finset.univ.filter q) (by simp)
      (fun f => F a b c u e f * star (F a b c u e' f)), Finset.sum_filter,
      Finset.sum_congr rfl fun f _ => if_congr (hq f) rfl rfl]
    by_cases hee : e = e'
    · subst hee
      rw [one_apply_eq]
      exact hU.1 a b c u e ((hp e).1 e.2).1 ((hp e).1 e.2).2
    · rw [one_apply_ne hee]
      exact hU.2.1 a b c u e e' (fun h => hee (Subtype.ext h)) ((hp e).1 e.2).1 ((hp e).1 e.2).2
        ((hp e').1 e'.2).1 ((hp e').1 e'.2).2
  · ext f f'
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, of_apply]
    rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp)
      (fun e => star (F a b c u e f) * F a b c u e f'), Finset.sum_filter,
      Finset.sum_congr rfl fun e _ => if_congr (hp e) rfl rfl]
    by_cases hff : f = f'
    · subst hff
      rw [one_apply_eq]
      exact hU.2.2.1 a b c u f ((hq f).1 f.2).1 ((hq f).1 f.2).2
    · rw [one_apply_ne hff]
      exact hU.2.2.2 a b c u f f' (fun h => hff (Subtype.ext h)) ((hq f).1 f.2).1
        ((hq f).1 f.2).2 ((hq f').1 f'.2).1 ((hq f').1 f'.2).2

/-- The fusion rules are associative: for unitary F-symbols, the trees `(a b) c` and the trees
`a (b c)` with total charge `u` have the same number of inner labels. -/
theorem card_filter_fusion (hU : Unitary N F) (a b c u : M) :
    (Finset.univ.filter fun e => N a b e ∧ N e c u).card =
      (Finset.univ.filter fun f => N a f u ∧ N b c f).card := by
  classical
  obtain ⟨h1, h2⟩ := fSymbol_matrix_unitary hU a b c u (p := fun e => N a b e ∧ N e c u)
    (q := fun f => N a f u ∧ N b c f) (fun _ => Iff.rfl) fun _ => Iff.rfl
  have h := Matrix.square_of_invertible _ _ h1 h2
  rwa [Fintype.card_subtype, Fintype.card_subtype] at h

/-- The determinant of the hexagon equations. For labels `x y z` with total charge `u`, the
double exchange of `x` with the inner label `r` of `y z` is conjugate to the double exchange of
`x` with `y` followed by the double exchange of `x` with `z`; the three are diagonal in the
inner labels `r` of the trees `x (y z)`, `p` of the trees `(x y) z` and `q` of the trees
`y (z x)`, so their scalars have the same product. -/
theorem prod_exchange_mul_exchange (hU : Unitary N F)
    (hR : ∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) (hH : Hexagon N F R) (x y z u : M) :
    ∏ r ∈ Finset.univ.filter (fun r => N y z r ∧ N x r u), R x r u * R r x u =
      (∏ p ∈ Finset.univ.filter (fun p => N x y p ∧ N p z u), R x y p * R y x p) *
        ∏ q ∈ Finset.univ.filter (fun q => N z x q ∧ N y q u), R x z q * R z x q := by
  classical
  have hs : ∀ {a b c : M}, N a b c ↔ N b a c := fun {a b c} =>
    ⟨fun h => (hR a b c h).1, fun h => (hR b a c h).1⟩
  have hstar : ∀ {a b c : M}, N a b c → star (R a b c)⁻¹ = R a b c := fun {a b c} h => by
    rw [star_inv₀]
    exact inv_eq_of_mul_eq_one_left
      (by rw [mul_comm]; exact star_mul_self_of_norm_eq_one (hR a b c h).2)
  obtain ⟨hA, hA'⟩ := fSymbol_matrix_unitary hU x y z u (p := fun p => N x y p ∧ N p z u)
    (q := fun r => N y z r ∧ N x r u) (fun _ => Iff.rfl) fun _ => and_comm
  obtain ⟨hB, -⟩ := fSymbol_matrix_unitary hU y z x u (p := fun r => N y z r ∧ N x r u)
    (q := fun q => N z x q ∧ N y q u) (fun _ => and_congr_right fun _ => hs) fun _ => and_comm
  obtain ⟨hC, hC'⟩ := fSymbol_matrix_unitary hU y x z u (p := fun p => N x y p ∧ N p z u)
    (q := fun q => N z x q ∧ N y q u) (fun _ => and_congr_left fun _ => hs)
    fun _ => and_comm.trans (and_congr_right fun _ => hs)
  have key := prod_mul_star_of_conj hA hA' hB hC hC'
    (d₁ := fun p => R x y p) (e₁ := fun p => (R y x p)⁻¹) (d₂ := fun q => R x z q)
    (e₂ := fun q => (R z x q)⁻¹) (d₃ := fun r => R x r u) (e₃ := fun r => (R r x u)⁻¹)
    (by
      ext ⟨p, hp⟩ ⟨q, hq⟩
      rw [mul_diagonal, diagonal_mul, Matrix.mul_apply]
      simp only [mul_diagonal, of_apply]
      rw [← Finset.sum_subtype (Finset.univ.filter fun r => N y z r ∧ N x r u) (by simp)
        (fun r => F x y z u p r * R x r u * F y z x u r q), Finset.sum_filter]
      have h := hH.2.1 x y z u p q hp.1 hp.2 hq.1 hq.2
      rw [show R x y p * F y x z u p q * R x z q = R x z q * F y x z u p q * R x y p by ring, h]
      exact Finset.sum_congr rfl fun r _ => by split_ifs <;> ring)
    (by
      ext ⟨p, hp⟩ ⟨q, hq⟩
      rw [mul_diagonal, diagonal_mul, Matrix.mul_apply]
      simp only [mul_diagonal, of_apply]
      rw [← Finset.sum_subtype (Finset.univ.filter fun r => N y z r ∧ N x r u) (by simp)
        (fun r => F x y z u p r * (R r x u)⁻¹ * F y z x u r q), Finset.sum_filter]
      have h := hH.2.2 x y z u p q hp.1 hp.2 hq.1 hq.2
      rw [show (R y x p)⁻¹ * F y x z u p q * (R z x q)⁻¹ =
        (R z x q)⁻¹ * F y x z u p q * (R y x p)⁻¹ by ring, h]
      exact Finset.sum_congr rfl fun r _ => by split_ifs <;> ring)
  rw [Fintype.prod_congr _ _ fun r : {r // N y z r ∧ N x r u} =>
      congrArg (R x r u * ·) (hstar (hs.1 r.2.2)),
    Fintype.prod_congr _ _ fun p : {p // N x y p ∧ N p z u} =>
      congrArg (R x y p * ·) (hstar (hs.1 p.2.1)),
    Fintype.prod_congr _ _ fun q : {q // N z x q ∧ N y q u} =>
      congrArg (R x z q * ·) (hstar q.2.1)] at key
  rw [Finset.prod_subtype (p := fun r => N y z r ∧ N x r u) (Finset.univ.filter _) (by simp)
      fun r => R x r u * R r x u,
    Finset.prod_subtype (p := fun p => N x y p ∧ N p z u) (Finset.univ.filter _) (by simp)
      fun p => R x y p * R y x p,
    Finset.prod_subtype (p := fun q => N z x q ∧ N y q u) (Finset.univ.filter _) (by simp)
      fun q => R x z q * R z x q]
  exact key

/-- The relation between the topological spins behind Vafa's theorem. For labels `x y z` with
total charge `u`, the topological spins of the inner labels of the trees `(x y) z`, `y (z x)`
and `x (y z)` multiply to `(θ_x θ_y θ_z θ_u) ^ n`, where `n` is the number of trees of each
kind. -/
theorem prod_topologicalSpin_mul (hP : Pentagon N F) (hU : Unitary N F)
    (hT : Triangle N F one) (hD : Duality N F one dual)
    (hR : ∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) (hH : Hexagon N F R) (x y z u : M) :
    (∏ p ∈ Finset.univ.filter (fun p => N x y p ∧ N p z u), topologicalSpin N F one dual R p) *
        (∏ q ∈ Finset.univ.filter (fun q => N z x q ∧ N y q u),
          topologicalSpin N F one dual R q) *
        ∏ r ∈ Finset.univ.filter (fun r => N y z r ∧ N x r u),
          topologicalSpin N F one dual R r =
      (topologicalSpin N F one dual R x * topologicalSpin N F one dual R y *
        topologicalSpin N F one dual R z * topologicalSpin N F one dual R u) ^
          (Finset.univ.filter fun p => N x y p ∧ N p z u).card := by
  have hs : ∀ {a b c : M}, N a b c ↔ N b a c := fun {a b c} =>
    ⟨fun h => (hR a b c h).1, fun h => (hR b a c h).1⟩
  have hne : ∀ a, topologicalSpin N F one dual R a ≠ 0 := fun a h0 => by
    have hn := norm_topologicalSpin hP hU hT hD hR hH a
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have hSP : (Finset.univ.filter fun r => N y z r ∧ N x r u).card =
      (Finset.univ.filter fun p => N x y p ∧ N p z u).card := by
    rw [card_filter_fusion hU x y z u]
    exact congrArg Finset.card (Finset.filter_congr fun r _ => and_comm)
  have hQP : (Finset.univ.filter fun q => N z x q ∧ N y q u).card =
      (Finset.univ.filter fun p => N x y p ∧ N p z u).card := by
    rw [← hSP, Finset.filter_congr (q := fun r => N y z r ∧ N r x u) fun r _ =>
      and_congr_right fun _ => hs, card_filter_fusion hU y z x u]
    exact congrArg Finset.card (Finset.filter_congr fun r _ => and_comm)
  have key := prod_exchange_mul_exchange hU hR hH x y z u
  rw [Finset.prod_congr rfl fun r hr => exchange_mul_exchange hP hU hT hD hR hH
      (hs.1 (Finset.mem_filter.1 hr).2.2),
    Finset.prod_congr rfl fun p hp => exchange_mul_exchange hP hU hT hD hR hH
      (hs.1 (Finset.mem_filter.1 hp).2.1),
    Finset.prod_congr rfl fun q hq => exchange_mul_exchange hP hU hT hD hR hH
      (Finset.mem_filter.1 hq).2.1] at key
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, hSP, hQP]
    at key
  have h1 := pow_ne_zero (Finset.univ.filter fun p => N x y p ∧ N p z u).card (hne x)
  have h2 := pow_ne_zero (Finset.univ.filter fun p => N x y p ∧ N p z u).card (hne y)
  have h3 := pow_ne_zero (Finset.univ.filter fun p => N x y p ∧ N p z u).card (hne z)
  have h4 : ∏ r ∈ Finset.univ.filter (fun r => N y z r ∧ N x r u),
      topologicalSpin N F one dual R r ≠ 0 := Finset.prod_ne_zero_iff.2 fun r _ => hne r
  field_simp at key
  rw [mul_pow, mul_pow, mul_pow]
  linear_combination -key

/-- The relation of Vafa's theorem for a label `a`: the labels `r` with `N a r a` are as many
as the labels `p` occurring in `a × a`, say `n`, and the topological spins of the latter times
the squares of the topological spins of the former multiply to `θ_a ^ (4 n)`. This is
`Anyon.prod_topologicalSpin_mul` for the labels `a, a, ā` with total charge `a`. -/
theorem prod_topologicalSpin_self (hP : Pentagon N F) (hU : Unitary N F)
    (hT : Triangle N F one) (hD : Duality N F one dual)
    (hR : ∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) (hH : Hexagon N F R) (a : M) :
    (Finset.univ.filter fun r => N a r a).card = (Finset.univ.filter fun p => N a a p).card ∧
      (∏ p ∈ Finset.univ.filter (fun p => N a a p), topologicalSpin N F one dual R p) *
          (∏ r ∈ Finset.univ.filter (fun r => N a r a), topologicalSpin N F one dual R r) ^ 2 =
        topologicalSpin N F one dual R a ^ (4 * (Finset.univ.filter fun p => N a a p).card) := by
  have e1 : (Finset.univ.filter fun p => N a a p ∧ N p (dual a) a) =
      Finset.univ.filter fun p => N a a p :=
    Finset.filter_congr fun p _ => ⟨And.left, fun h => ⟨h, fusion_dual_right hP hU hD h⟩⟩
  have e2 : (Finset.univ.filter fun q => N (dual a) a q ∧ N a q a) =
      Finset.univ.filter fun r => N a r a :=
    Finset.filter_congr fun q _ => ⟨And.right, fun h => ⟨fusion_dual_left hP hU hD h, h⟩⟩
  have e3 : (Finset.univ.filter fun r => N a (dual a) r ∧ N a r a) =
      Finset.univ.filter fun r => N a r a :=
    Finset.filter_congr fun r _ =>
      ⟨And.right, fun h => ⟨fusion_dual_right hP hU hD (hR a r a h).1, h⟩⟩
  have e4 : (Finset.univ.filter fun r => N a r a ∧ N a (dual a) r) =
      Finset.univ.filter fun r => N a r a :=
    Finset.filter_congr fun r _ =>
      ⟨And.left, fun h => ⟨h, fusion_dual_right hP hU hD (hR a r a h).1⟩⟩
  have hc := card_filter_fusion hU a a (dual a) a
  have key := prod_topologicalSpin_mul hP hU hT hD hR hH a a (dual a) a
  rw [e1, e4] at hc
  rw [e1, e2, e3, topologicalSpin_dual] at key
  refine ⟨hc.symm, ?_⟩
  rw [pow_mul, show topologicalSpin N F one dual R a ^ 4 = topologicalSpin N F one dual R a *
    topologicalSpin N F one dual R a * topologicalSpin N F one dual R a *
    topologicalSpin N F one dual R a by ring, ← key]
  ring

/-- Elements `g b` of a commutative group that satisfy the relations `∏ b, g b ^ X a b = 1`
given by the rows of a square integer matrix `X` satisfy `g c ^ det X = 1`. -/
theorem zpow_det_eq_one_of_prod_zpow_eq_one {G ι : Type*} [CommGroup G] [Fintype ι]
    [DecidableEq ι] (g : ι → G) (X : Matrix ι ι ℤ) (h : ∀ a, ∏ b, g b ^ X a b = 1) (c : ι) :
    g c ^ X.det = 1 := by
  have hsum : ∀ (x : G) (f : ι → ℤ) (s : Finset ι), ∏ a ∈ s, x ^ f a = x ^ ∑ a ∈ s, f a := by
    intro x f s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add, ih]
  have key : ∏ a, (∏ b, g b ^ X a b) ^ X.adjugate c a = g c ^ X.det := by
    simp_rw [← Finset.prod_zpow, ← zpow_mul]
    rw [Finset.prod_comm]
    have hb : ∀ b, ∏ a, g b ^ (X a b * X.adjugate c a) = if c = b then g b ^ X.det else 1 := by
      intro b
      have e := congrFun (congrFun (adjugate_mul X) c) b
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at e
      rw [hsum, Finset.sum_congr rfl fun a _ => mul_comm (X a b) (X.adjugate c a), e]
      split_ifs <;> simp
    rw [Finset.prod_congr rfl fun b _ => hb b, Finset.prod_ite_eq, if_pos (Finset.mem_univ c)]
  rw [← key]
  exact Finset.prod_eq_one fun a _ => by rw [h a, one_zpow]

/-- The integer matrix of the relations between the topological spins behind Vafa's theorem,
for fusion rules `N`: the row of a label `a` has the entry `4 n` at `a`, where `n` is the
number of labels occurring in `a × a`, minus `2` at every label `b` with `N a b a` and minus `1`
at every label `b` occurring in `a × a`. -/
def vafaMatrix (N : M → M → M → Prop) [∀ a b c, Decidable (N a b c)] [DecidableEq M] :
    Matrix M M ℤ :=
  of fun a b => (if a = b then 4 * ((Finset.univ.filter fun p => N a a p).card : ℤ) else 0) -
    2 * (if N a b a then 1 else 0) - if N a a b then 1 else 0

/-- The matrix of Vafa's relations is strictly diagonally dominant, so its determinant is not
zero, when for every label `a` some label occurs in `a × a` and the labels `r` with `N a r a`
are as many as the labels occurring in `a × a`. -/
theorem det_vafaMatrix_ne_zero [DecidableEq M]
    (h : ∀ a, (Finset.univ.filter fun r => N a r a).card =
      (Finset.univ.filter fun p => N a a p).card)
    (h0 : ∀ a, 0 < (Finset.univ.filter fun p => N a a p).card) : (vafaMatrix N).det ≠ 0 := by
  have hdet : ((vafaMatrix N).map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    apply det_ne_zero_of_sum_row_lt_diag
    intro k
    simp only [map_apply, Real.norm_eq_abs, ← Int.cast_abs]
    rw [← Int.cast_sum, Int.cast_lt]
    have hoff : ∀ j ∈ Finset.univ.erase k, |vafaMatrix N k j| =
        2 * (if N k j k then 1 else 0) + if N k k j then 1 else 0 := by
      intro j hj
      simp only [vafaMatrix, of_apply, if_neg (Finset.ne_of_mem_erase hj).symm]
      split_ifs <;> rfl
    rw [Finset.sum_congr rfl hoff, Finset.sum_erase_eq_sub (Finset.mem_univ k),
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole, h k]
    have hn : (0 : ℤ) < ((Finset.univ.filter fun p => N k k p).card : ℤ) := by
      exact_mod_cast h0 k
    simp only [vafaMatrix, of_apply]
    split_ifs <;> rw [abs_of_pos (by omega)] <;> omega
  intro h0
  rw [← Int.cast_det, h0, Int.cast_zero] at hdet
  exact hdet rfl

/-- In a braided fusion theory with duality, the determinant of the matrix of Vafa's relations
is not zero, and the topological spin of every label, raised to this determinant, is `1`. -/
theorem topologicalSpin_zpow_det_vafaMatrix [DecidableEq M] (hP : Pentagon N F)
    (hU : Unitary N F) (hT : Triangle N F one) (hD : Duality N F one dual)
    (hR : ∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) (hH : Hexagon N F R) (a : M) :
    (vafaMatrix N).det ≠ 0 ∧ topologicalSpin N F one dual R a ^ (vafaMatrix N).det = 1 := by
  have hne : ∀ a, topologicalSpin N F one dual R a ≠ 0 := fun a h0 => by
    have hn := norm_topologicalSpin hP hU hT hD hR hH a
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  refine ⟨det_vafaMatrix_ne_zero (fun a => (prod_topologicalSpin_self hP hU hT hD hR hH a).1)
    fun a => ?_, ?_⟩
  · rw [← (prod_topologicalSpin_self hP hU hT hD hR hH a).1]
    exact Finset.card_pos.2 ⟨one, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hD.2 a).2.2.1⟩⟩
  let g : M → ℂˣ := fun b => Units.mk0 (topologicalSpin N F one dual R b) (hne b)
  have hrel : ∀ a, ∏ b, g b ^ vafaMatrix N a b = 1 := by
    intro a
    obtain ⟨-, h3⟩ := prod_topologicalSpin_self hP hU hT hD hR hH a
    have h3' : (∏ p ∈ Finset.univ.filter (fun p => N a a p), g p) *
        (∏ r ∈ Finset.univ.filter (fun r => N a r a), g r) ^ 2 =
          g a ^ (4 * (Finset.univ.filter fun p => N a a p).card) := by
      apply Units.ext
      simpa [g, Units.coe_prod] using h3
    have e : ∀ b, g b ^ vafaMatrix N a b =
        (if a = b then g b ^ (4 * (Finset.univ.filter fun p => N a a p).card) else 1) /
          ((if N a b a then g b else 1) ^ 2 * if N a a b then g b else 1) := by
      intro b
      simp only [vafaMatrix, of_apply]
      rw [zpow_sub, zpow_sub, mul_comm (2 : ℤ), zpow_mul, div_eq_mul_inv, mul_inv, ← mul_assoc]
      congr 1
      · congr 1
        · split_ifs
          · rw [← zpow_natCast]
            push_cast
            rfl
          · exact zpow_zero _
        · split_ifs <;> simp
      · split_ifs <;> simp
    rw [Finset.prod_congr rfl fun b _ => e b, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow, Finset.prod_ite_eq, if_pos (Finset.mem_univ a), ← Finset.prod_filter,
      ← Finset.prod_filter, div_eq_one, ← h3', mul_comm]
  have key := congrArg Units.val (zpow_det_eq_one_of_prod_zpow_eq_one g (vafaMatrix N) hrel a)
  rwa [Units.val_zpow_eq_zpow_val, Units.val_one] at key

/-- **Vafa's theorem** (Kitaev's Theorem E.10) for fusion spaces of dimension at most one: the
topological spins are roots of unity, of an order that divides a positive number `n` depending
on the fusion rules only. The spin `0`, the value where the data are not a braided fusion
theory with duality, is excluded. -/
theorem exists_pow_topologicalSpin_eq_one (N : M → M → M → Prop)
    [∀ a b c, Decidable (N a b c)] :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M)
      (R : M → M → M → ℂ) (a : M), topologicalSpin N F one dual R a ≠ 0 →
        topologicalSpin N F one dual R a ^ n = 1 := by
  classical
  by_cases hX : (vafaMatrix N).det = 0
  · refine ⟨1, one_ne_zero, fun F one dual R a h => ?_⟩
    obtain ⟨hP, hU, hT, hD, -, hR, hH⟩ := guard_of_topologicalSpin_ne_zero h
    exact absurd hX (topologicalSpin_zpow_det_vafaMatrix hP hU hT hD hR hH a).1
  · refine ⟨(vafaMatrix N).det.natAbs, Int.natAbs_ne_zero.2 hX, fun F one dual R a h => ?_⟩
    obtain ⟨hP, hU, hT, hD, -, hR, hH⟩ := guard_of_topologicalSpin_ne_zero h
    have key := (topologicalSpin_zpow_det_vafaMatrix hP hU hT hD hR hH a).2
    rcases Int.natAbs_eq (vafaMatrix N).det with e | e
    · rwa [e, zpow_natCast] at key
    · rwa [e, zpow_neg, zpow_natCast, inv_eq_one] at key

end Anyon
