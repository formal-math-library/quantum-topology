/-
Tests of the framed knot DGA and of the DGA of a link.
-/
import Canon.KnotContact.BraidAction.Sanity
import Canon.KnotContact.DGA
import Canon.KnotContact.StableTameIsomorphism
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.FurtherTheory.LinkAugmentation.Invariance
import Canon.Lemmas.FurtherTheory.LinkAugmentation.Trefoil
import Canon.Lemmas.FurtherTheory.LinkAugmentation.TwoStrands
import Canon.Lemmas.KnotContact.ReducibleAugmentation
import Canon.Lemmas.NgDGA.GeneratorCount
import Canon.Lemmas.NgDGA.Invariance
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Tests of the framed knot DGA

The degrees and numbers of generators, the signed Leibniz rule, that the differential lowers the
degree and squares to zero for every word, the four values for the unknot on one strand, and the
values that fix `A`, `Â` and the monomial in `Λ` for `σ₁`, `σ₁⁻¹` and `σ₁³` on two strands. The
generators `c` and `d` give all relations of the homology of degree `0`. At `μ = -1` the algebra is
Ng's modified knot DGA, and in degree `0` it is his first framed algebra up to a change of spin
structure. Words that close to the same knot have stable tame isomorphic algebras. The right-handed
trefoil has augmentations exactly at the zeros of the polynomial that Aganagic, Ekholm, Ng and Vafa
print, and at `λ = U = V = 1` every knot has one.

The DGA of a link is a differential graded algebra with two variables for each component and `Q`.
For a knot it is the knot DGA at `V = 1`, and for the Hopf link it has the printed differential, up
to the sign of one generator and the order of one product, which is forced, and the printed
augmentation variety. Braids that close to one link have augmentations for the same variables. The
abelian augmentations of a link show that its longitudes have framing `0`.
-/

namespace KnotContact

open FreeAlgebra FurtherTheory.BraidConvention FurtherTheory.LinkAugmentation
open scoped Manifold

variable {R : Type*} [CommRing R] (lam μ U V : Rˣ)

theorem degree_values :
    let a : {p : Fin 2 × Fin 2 // p.1 ≠ p.2} := ⟨(0, 1), by decide⟩
    (Generator.a a).degree = 0 ∧ (Generator.b a).degree = 1 ∧
      (Generator.c (0 : Fin 2) 1).degree = 1 ∧ (Generator.d (0 : Fin 2) 1).degree = 1 ∧
      (Generator.e (0 : Fin 2) 1).degree = 2 ∧ (Generator.f (0 : Fin 2) 1).degree = 2 := by decide

/-- The generators are two families on the pairs of different strands and four on all pairs. -/
theorem generator_exhaust {ι : Type*} (g : Generator ι) :
    (∃ p, g = .a p ∨ g = .b p) ∨ ∃ i j, g = .c i j ∨ g = .d i j ∨ g = .e i j ∨ g = .f i j := by
  cases g with
  | a p => exact .inl ⟨p, .inl rfl⟩
  | b p => exact .inl ⟨p, .inr rfl⟩
  | c i j => exact .inr ⟨i, j, .inl rfl⟩
  | d i j => exact .inr ⟨i, j, .inr (.inl rfl)⟩
  | e i j => exact .inr ⟨i, j, .inr (.inr (.inl rfl))⟩
  | f i j => exact .inr ⟨i, j, .inr (.inr (.inr rfl))⟩

/-- On `n` strands there are `n (n - 1)` generators of degree `0`, `n (3 n - 1)` of degree `1` and
`2 n ^ 2` of degree `2`, and no others. -/
theorem card_generator_degree (n : ℕ) :
    Nat.card {g : Generator (Fin n) // g.degree = 0} = n * (n - 1) ∧
      Nat.card {g : Generator (Fin n) // g.degree = 1} = n * (3 * n - 1) ∧
      Nat.card {g : Generator (Fin n) // g.degree = 2} = 2 * n ^ 2 ∧
      ∀ g : Generator (Fin n), g.degree ≤ 2 := by
  refine ⟨?_, ?_, ?_, Generator.degree_le_two⟩
  · simpa using Generator.natCard_degree_zero (ι := Fin n)
  · simpa using Generator.natCard_degree_one (ι := Fin n)
  · simpa using Generator.natCard_degree_two (ι := Fin n)

/-- For the Hopf link on two strands the generators of degree `0` are `a₁₂`, `a₂₁`, and those of
degree `1` are `b₁₂`, `b₂₁`, the four `c` and the four `d`. -/
theorem generator_hopf (g : Generator (Fin 2)) :
    (g.degree = 0 ↔ g = .a ⟨(0, 1), by decide⟩ ∨ g = .a ⟨(1, 0), by decide⟩) ∧
      (g.degree = 1 ↔ g = .b ⟨(0, 1), by decide⟩ ∨ g = .b ⟨(1, 0), by decide⟩ ∨
        g = .c 0 0 ∨ g = .c 0 1 ∨ g = .c 1 0 ∨ g = .c 1 1 ∨
        g = .d 0 0 ∨ g = .d 0 1 ∨ g = .d 1 0 ∨ g = .d 1 1) :=
  Generator.two_strand_lists g

/-- On one strand there is no cord, hence no generator of degree zero. -/
theorem degree_ne_zero_one_strand (g : Generator (Fin 1)) : g.degree ≠ 0 := by
  cases g with
  | a p => exact absurd (Subsingleton.elim _ _) p.2
  | _ => simp [Generator.degree]

theorem differential_leibniz {n : ℕ} (w : List (Fin (n - 1) × Bool)) (g : Generator (Fin n))
    (q : FreeAlgebra R (Generator (Fin n))) :
    differential n lam μ U V w (ι R g * q) =
      (-1 : R) ^ g.degree • (ι R g * differential n lam μ U V w q) +
        differential n lam μ U V w (ι R g) * q := by
  rw [differential, NgDGA.signedDer_mul_of_mem (NgDGA.ι_mem_homog _ g)]

theorem differential_a_one {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (p : {p : Fin n × Fin n // p.1 ≠ p.2}) :
    differential n lam μ U V w (ι R (.a p)) = 0 ∧ differential n lam μ U V w 1 = 0 := by
  refine ⟨by simp [differential, differentialGen], ?_⟩
  simpa [differential] using NgDGA.signedDer_algebraMap (R := R) Generator.degree
    (differentialGen n lam μ U V w) 1

/-- The differential squares to zero, for every word. -/
theorem differential_differential {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (p : FreeAlgebra R (Generator (Fin n))) :
    differential n lam μ U V w (differential n lam μ U V w p) = 0 := by
  obtain ⟨e, he, F, hF, hd⟩ := chainEquiv_differentialGen n lam μ U V w
  obtain ⟨G, -, -, hGF⟩ := NgDGA.exists_tame_inverse hF
  have hΦ := NgDGA.chainEquiv_apply he hF hd
  have h := hΦ (differential n lam μ U V w p)
  rw [differential] at h ⊢
  rw [← hΦ p] at h
  have hv := ((NgDGA.braidTwist_isValid (R := R) ((1 : Rˣ) : R) ((-(V * μ) : Rˣ) : R) (U : R)
    ((-μ : Rˣ) : R) (Braid.BraidGroup.mk n (FreeGroup.mk w))).mul
      (NgDGA.scaleTwist_isValid _ (NgDGA.firstScale (longitudeUnit lam μ U V n
        (Multiplicative.toAdd (Braid.BraidGroup.exponentSum n
          (Braid.BraidGroup.mk n (FreeGroup.mk w))))))))
  have h0 := NgDGA.Twist.diff_diff hv (F (NgDGA.rename R e.symm p))
  unfold NgDGA.Twist.diff at h0
  rw [NgDGA.knotGen, NgDGA.braidGen] at h
  rw [h0] at h
  have := congrArg G h.symm
  rw [map_zero, ← AlgHom.mul_apply, hGF, AlgHom.one_apply] at this
  simpa using congrArg (NgDGA.rename R e) this

/-- The differential lowers degrees by one. -/
theorem differential_lowers {n : ℕ} (w : List (Fin (n - 1) × Bool)) (g : Generator (Fin n)) :
    differential n lam μ U V w (ι R g) ∈
      NgDGA.homog R Generator.degree (g.degree - 1) := by
  rw [differential, NgDGA.signedDer_ι]
  have hcord := ofCord_mem_homog (R := R) (n := n)
  have htri : ∀ (x y z : R) (v : {p : Fin n × Fin n // p.1 ≠ p.2} → Generator (Fin n)) (k : ℕ),
      (∀ p, (v p).degree = k) → (k ≠ 0 → z = 0) → ∀ i j,
      triangleMatrix x y z (fun p => ι R (v p)) i j ∈ NgDGA.homog R Generator.degree k := by
    intro x y z v k hv hz i j
    simp only [triangleMatrix]
    split_ifs with h
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact NgDGA.algebraMap_mem_homog z
      · simp [hz hk.ne']
    all_goals exact Submodule.smul_mem _ _ (hv _ ▸ NgDGA.ι_mem_homog Generator.degree _)
  have hdiag : ∀ (f : Fin n → R) i j, (Matrix.diagonal fun k =>
      algebraMap R (FreeAlgebra R (Generator (Fin n))) (f k)) i j ∈
        NgDGA.homog R Generator.degree 0 := by
    intro f i j
    by_cases h : i = j
    · subst h; simpa using NgDGA.algebraMap_mem_homog (f i)
    · simp [h]
  have hmul : ∀ {k l : ℕ} {M N : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n)))},
      (∀ i j, M i j ∈ NgDGA.homog R Generator.degree k) →
      (∀ i j, N i j ∈ NgDGA.homog R Generator.degree l) → ∀ i j,
      (M * N) i j ∈ NgDGA.homog R Generator.degree (k + l) := fun hM hN i j => by
    rw [Matrix.mul_apply]
    exact Submodule.sum_mem _ fun m _ => NgDGA.mul_mem_homog (hM i m) (hN m j)
  cases g with
  | a p => exact zero_mem _
  | b p =>
    exact sub_mem (NgDGA.ι_mem_homog (R := R) Generator.degree (Generator.a p))
      (Submodule.smul_mem _ _ (hcord _))
  | c i j =>
    exact sub_mem (htri _ _ _ _ 0 (fun _ => rfl) (by simp) i j)
      (hmul (hmul (hdiag _) (fun _ _ => hcord _)) (htri _ _ _ _ 0 (fun _ => rfl) (by simp)) i j)
  | d i j =>
    exact sub_mem (htri _ _ _ _ 0 (fun _ => rfl) (by simp) i j)
      (hmul (htri _ _ _ _ 0 (fun _ => rfl) (by simp))
        (hmul (fun _ _ => hcord _) (hdiag _)) i j)
  | e i j =>
    exact sub_mem (sub_mem (htri _ _ _ _ 1 (fun _ => rfl) (fun _ => rfl) i j)
      (NgDGA.ι_mem_homog (R := R) Generator.degree (Generator.c i j)))
      (hmul (hmul (hdiag _) (fun _ _ => hcord _))
        (fun i j => NgDGA.ι_mem_homog (R := R) Generator.degree (Generator.d i j)) i j)
  | f i j =>
    exact sub_mem (sub_mem (htri _ _ _ _ 1 (fun _ => rfl) (fun _ => rfl) i j)
      (NgDGA.ι_mem_homog (R := R) Generator.degree (Generator.d i j)))
      (hmul (fun i j => NgDGA.ι_mem_homog (R := R) Generator.degree (Generator.c i j))
        (hmul (fun _ _ => hcord _) (hdiag _)) i j)

/-- The homology of degree `0` is presented by the values on the generators `c` and `d`, the entries
of two matrices: a map of algebras that kills these kills the values on `b`. -/
theorem map_differential_b {n : ℕ} (w : List (Fin (n - 1) × Bool)) {S : Type*} [Ring S]
    [Algebra R S] (ε : FreeAlgebra R (Generator (Fin n)) →ₐ[R] S)
    (hc : ∀ i j, ε (differential n lam μ U V w (ι R (.c i j))) = 0)
    (hd : ∀ i j, ε (differential n lam μ U V w (ι R (.d i j))) = 0)
    (p : {p : Fin n × Fin n // p.1 ≠ p.2}) :
    ε (differential n lam μ U V w (ι R (.b p))) = 0 := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  set D := differential n lam μ U V w with hD
  obtain ⟨L, hL, he⟩ : ∃ L : Fin n → FreeAlgebra R (Generator (Fin n)), (∀ k, L k ∈
      NgDGA.homog R Generator.degree 0) ∧ D (ι R (.e i j)) =
        ((if i < j then U else -μ : Rˣ) : R) • ι R (.b ⟨(i, j), hij⟩) - ι R (.c i j) -
          ∑ k, L k * ι R (.d k j) := by
    refine ⟨fun k => algebraMap R _ (longitudeDiagonal n lam μ U V w i : R) *
      ofCord (leftMatrix R n w i k), fun k => ?_, ?_⟩
    · exact NgDGA.mul_mem_homog (k := 0) (l := 0) (NgDGA.algebraMap_mem_homog _)
        (ofCord_mem_homog _)
    · simp only [D, differential, NgDGA.signedDer_ι, differentialGen]
      erw [Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply]
      simp only [triangleMatrix, hij, dif_neg, not_false_eq_true, Matrix.diagonal_mul,
        Matrix.map_apply]
      split_ifs <;> simp
  have h := differential_differential lam μ U V w (ι R (.e i j))
  have hm : ∀ k, D (L k * ι R (.d k j)) = L k * D (ι R (.d k j)) := by
    intro k
    rw [hD, differential, NgDGA.signedDer_mul_of_mem (hL k),
      NgDGA.signedDer_eq_zero_of_mem_homog_zero _ (hL k)]
    · simp
    · rintro (_ | _ | _ | _ | _ | _) h0 <;> simp [Generator.degree] at h0
      rfl
  rw [← hD, he, map_sub, map_sub, map_sum, map_smul] at h
  simp only [hm] at h
  have h' := congrArg ε h
  simp only [map_sub, map_sum, map_mul, map_smul, hc, hd, mul_zero, Finset.sum_const_zero, sub_zero,
    map_zero] at h'
  exact (Units.isUnit _).smul_eq_zero.1 h'

/-- At `U = V = 1`, `μ = -1` and the `λ` at which `Λ` is the identity the algebra is Ng's modified
knot DGA, in the signs of his later papers and with the two families of degree `2` exchanged. -/
theorem differential_modified {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    let e : ℤ := Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))
    let D := fun g => differential n ((-1) ^ e) (-1) 1 1 w (ι R g)
    let A : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n))) := fun i j =>
      if h : i = j then 2 else ι R (.a ⟨(i, j), h⟩)
    let B : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n))) := fun i j =>
      if h : i = j then 0 else ι R (.b ⟨(i, j), h⟩)
    let C := Matrix.of fun i j => ι R (.c i j)
    let C' := Matrix.of fun i j => ι R (.d i j)
    let L := (leftMatrix R n w).map ofCord
    let L' := (rightMatrix R n w).map ofCord
    (∀ p, D (.b p) = ι R (.a p) - ofCord (braidAction R n w (ι R p))) ∧
      Matrix.of (fun i j => D (.c i j)) = (1 - L) * A ∧
      Matrix.of (fun i j => D (.d i j)) = A * (1 - L') ∧
      Matrix.of (fun i j => D (.e i j)) = B - C - L * C' ∧
      Matrix.of (fun i j => D (.f i j)) = B - C' - C * L' := by
  intro e D A B C C' L L'
  have hc : longitudeDiagonal (R := R) n ((-1) ^ e) (-1) 1 1 w = 1 := by
    funext i
    simp only [longitudeDiagonal]
    split_ifs
    · simp [e, ← mul_zpow]
    · rfl
  have h2 : algebraMap R (FreeAlgebra R (Generator (Fin n))) 2 = 2 := map_ofNat _ 2
  have hT : ∀ (z : R) (v : {p : Fin n × Fin n // p.1 ≠ p.2} → FreeAlgebra R (Generator (Fin n))),
      triangleMatrix 1 1 z v =
        fun i j => if h : i = j then algebraMap R _ z else v ⟨(i, j), h⟩ := by
    intro z v
    funext i j
    by_cases h : i = j <;> simp [triangleMatrix, h]
  refine ⟨fun p => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [D, differential, NgDGA.signedDer_ι, differentialGen, hc]
    simp
  all_goals
    funext i j
    simp only [D, differential, NgDGA.signedDer_ι, differentialGen, hc, Matrix.of_apply,
      Units.val_one, Units.val_neg, one_mul, neg_neg, Pi.one_apply, inv_one, map_one,
      sub_neg_eq_add, one_add_one_eq_two, hT, h2, map_zero, Matrix.diagonal_one, mul_one]
  · rw [sub_mul, one_mul]
  · rw [mul_sub, mul_one]
  · rfl
  · rfl

/-- The signs of the strands of a braid word have the product `(-1) ^ e`. -/
private theorem exists_wordSigns {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    ∃ ε : Fin n → ℤˣ, (∀ i, wordSigns R n w i = ((ε i : ℤ) : R)) ∧
      (∀ (s : Fin n → R) i, pushSigns w s i =
        s (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) i)) ∧
      ∏ i, ε i = (-1) ^ Multiplicative.toAdd
        (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) := by
  induction w with
  | nil => exact ⟨1, by simp [wordSigns], by simp [pushSigns, ← FreeGroup.one_eq_mk],
      by simp [← FreeGroup.one_eq_mk]⟩
  | cons g w ih =>
    obtain ⟨ε, h1, h2, h3⟩ := ih
    set π := Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) with hπ
    let c : Fin n := if g.2 then letterFst g.1 else letterSnd g.1
    refine ⟨fun i => (if π i = c then -1 else 1) * ε i, fun i => ?_, fun s i => ?_, ?_⟩
    · rw [wordSigns, Pi.mul_apply, h1, h2, letterSigns]
      split_ifs <;> simp_all [c]
    · rw [pushSigns, h2]
      congr 1
      have : FreeGroup.mk (g :: w) = (if g.2 then FreeGroup.of g.1 else (FreeGroup.of g.1)⁻¹) *
          FreeGroup.mk w := by
        obtain ⟨k, b⟩ := g
        cases b <;> rfl
      obtain ⟨k, b⟩ := g
      rw [this]
      cases b <;> simp [hπ, letterFst, letterSnd] <;> rfl
    · rw [Finset.prod_mul_distrib, h3, Equiv.prod_comp π fun i => if i = c then (-1 : ℤˣ) else 1,
        Finset.prod_ite_eq' Finset.univ c fun _ => (-1 : ℤˣ), if_pos (Finset.mem_univ _),
        Braid.BraidGroup.toAdd_exponentSum_mk, Braid.BraidGroup.toAdd_exponentSum_mk]
      obtain ⟨k, b⟩ := g
      cases b <;> simp [zpow_add, zpow_sub, add_sub_right_comm, ← sub_sub]

/-- Ng's first framed algebra has other signs. Its relations in degree `0`, with framing `0`, are
those here at `-μ⁻¹`, up to signs of the cords and units: the sign of `μ` is that of a spin
structure. -/
theorem differential_ngSigns {n : ℕ} {w : List (Fin (n - 1) × Bool)} (hw : IsKnotWord n w)
    (l m : Rˣ) :
    let e : ℤ := Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))
    let A : Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n)) := fun i j =>
      if i = j then algebraMap R _ (-1 - m) else (if i < j then m else 1 : R) • cord R i j
    let Λ : Fin n → Rˣ := fun i => if (i : ℕ) = 0 then l * m ^ (-e) else 1
    let L := ngLeftMatrix R n w
    let L' := ngRightMatrix R n w
    let D := differential n l (-m⁻¹) 1 1 w
    ∃ τ : CordAlgebra R (Fin n) →ₐ[R] FreeAlgebra R (Generator (Fin n)),
      (∀ p, τ (ι R p) = ι R (.a p) ∨ τ (ι R p) = -ι R (.a p)) ∧ ∀ i j, ∃ u : Rˣ,
        D (ι R (.c i j)) = u • τ (A i j - Λ i • (L * A) i j) ∧
        D (ι R (.d i j)) = u • τ (A i j - (Λ j)⁻¹ • (A * L') i j) := by
  intro e A Λ L L' D
  obtain ⟨ε, h1, h2, h3⟩ := exists_wordSigns (R := R) w
  let c : Fin n → ℤˣ := fun i => if (i : ℕ) = 0 then (-1) ^ e else 1
  obtain ⟨v, hv⟩ := NgDGA.exists_coboundary _ hw.2 (fun i => ε i * c i) (by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.1.ne'
    rw [Finset.prod_mul_distrib, h3, Fin.prod_univ_succ]
    simp [c, e, ← mul_zpow])
  let S : Fin n → Rˣ := fun i => Units.map (Int.castRingHom R : ℤ →* R) (v i)
  have hS : ∀ i, (S i : R) * S i = 1 := fun i => by
    simp only [S, Units.coe_map, MonoidHom.coe_coe, ← map_mul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, map_one]
  have hSπ : ∀ i, (S (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) i) : R) =
      S i * (ε i : ℤ) * (c i : ℤ) := fun i => by
    simp only [S, hv i, Units.coe_map, MonoidHom.coe_coe, Units.val_mul, map_mul, eq_intCast,
      mul_assoc]
  let B : Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n)) := fun i j =>
    if i = j then algebraMap R _ (1 + (m⁻¹ : Rˣ))
    else (if i < j then 1 else (m⁻¹ : Rˣ) : R) • cord R i j
  let σ := (negCords R n).comp (strandSigns fun i => (S i : R))
  let τ : CordAlgebra R (Fin n) →ₐ[R] FreeAlgebra R (Generator (Fin n)) :=
    FreeAlgebra.lift R fun p => -((S p.1.1 : R) * S p.1.2) • ι R (.a p)
  have hτ : ∀ x, ofCord x = τ (σ x) := fun x => by
    refine AlgHom.congr_fun (FreeAlgebra.hom_ext (funext fun p => ?_) : ofCord = τ.comp σ) x
    have : (S p.1.1 : R) * S p.1.2 * (S p.1.1 * S p.1.2) = 1 := by
      rw [mul_mul_mul_comm, hS, hS, one_mul]
    simp [ofCord, τ, σ, strandSigns, negCords, smul_smul, this]
  have hB : ∀ i j, σ (B i j) = (-(m⁻¹ : Rˣ) * S i * S j : R) • A i j := fun i j => by
    have hm : ((m⁻¹ : Rˣ) : R) * m = 1 := m.inv_mul
    by_cases h : i = j
    · subst h
      simp only [B, A, if_true, Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_smul]
      congr 1
      linear_combination -hm - ((m⁻¹ : Rˣ) : R) * (1 + (m : R)) * hS i
    · simp only [B, A, σ, h, if_false, map_smul, AlgHom.comp_apply, strandSigns_cord, negCords_cord]
      split_ifs
      · match_scalars
        linear_combination (S i * S j : R) * hm
      · module
  have hL : ∀ i j, σ (leftMatrix R n w i j) = ((c i : ℤ) * S i * S j : R) • L i j := by
    intro i j
    have h := leftMatrix_signs w hS i j
    rw [h2] at h
    have h' : strandSigns (fun i => (S i : R)) (leftMatrix R n w i j) =
        (S j * S (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) i) : R) •
          leftMatrix R n w i j := by
      rw [mul_smul, ← h, smul_smul, hS, one_smul]
    simp only [L, (oldMatrices_eq w i j).1, h1, σ, AlgHom.comp_apply, h', map_smul, smul_smul, hSπ]
    congr 1
    ring
  have hR : ∀ i j, σ (rightMatrix R n w i j) = ((c j : ℤ) * S i * S j : R) • L' i j := by
    intro i j
    have h := rightMatrix_signs w hS i j
    rw [h2] at h
    have h' : strandSigns (fun i => (S i : R)) (rightMatrix R n w i j) =
        (S i * S (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) j) : R) •
          rightMatrix R n w i j := by
      rw [mul_smul, ← h, smul_smul, hS, one_smul]
    simp only [L', (oldMatrices_eq w i j).2, h1, σ, AlgHom.comp_apply, h', map_smul, smul_smul, hSπ]
    congr 1
    ring
  have hc : ∀ i, longitudeDiagonal n l (-m⁻¹) 1 1 w i =
      Units.map (Int.castRingHom R : ℤ →* R) (c i) * Λ i := fun i => by
    simp only [longitudeDiagonal, c, Λ]
    split_ifs
    · have : (-m⁻¹) ^ e = (-1) ^ e * m ^ (-e) := by
        rw [neg_eq_neg_one_mul, mul_zpow, inv_zpow']
      simp only [e] at this
      rw [this]
      simp only [map_zpow, e]
      have h' : Units.map (Int.castRingHom R : ℤ →* R) (-1) = -1 := by ext; simp
      rw [h', inv_one, mul_one, one_zpow, mul_one, mul_left_comm]
    · simp
  have hcc : ∀ i, ((c i : ℤ) : R) * (c i : ℤ) = 1 := fun i => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hT : ∀ x y z : R, x = 1 → y = (m⁻¹ : Rˣ) → z = 1 + (m⁻¹ : Rˣ) →
      triangleMatrix x y z (fun p : {p : Fin n × Fin n // p.1 ≠ p.2} => ι R (Generator.a p)) =
        B.map ofCord := by
    rintro _ _ _ rfl rfl rfl
    ext1 i j
    rw [Matrix.map_apply]
    by_cases h : i = j <;> simp [triangleMatrix, B, h, cord, ofCord]
    split_ifs <;> simp
  refine ⟨τ, fun p => ?_, fun i j => ⟨-m⁻¹ * S i * S j, ?_, ?_⟩⟩
  · rcases Int.units_eq_one_or (v p.1.1) with h | h <;>
      rcases Int.units_eq_one_or (v p.1.2) with h' | h' <;> simp [τ, S, h, h']
  · simp only [D, differential, NgDGA.signedDer_ι, differentialGen]
    rw [hT _ _ _ (by simp) (by simp) (by simp), hT _ _ _ (by simp) (by simp) (by simp)]
    erw [Matrix.sub_apply, Matrix.mul_apply]
    simp only [Matrix.diagonal_mul, Matrix.map_apply, hc]
    simp only [hτ, hB, hL, Units.smul_def, map_sub, map_smul, map_sum, map_mul, Matrix.mul_apply]
    rw [smul_sub, smul_smul, Finset.smul_sum]
    refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun x _ => ?_)
    rw [← Algebra.smul_def, smul_smul, smul_mul_smul_comm]
    congr 1
    simp only [Units.val_mul, Units.val_neg, Units.coe_map, MonoidHom.coe_coe, eq_intCast]
    linear_combination (-((m⁻¹ : Rˣ) : R) * S i * S j * Λ i) * (((c i : ℤ) : R) ^ 2 * hS x + hcc i)
  · simp only [D, differential, NgDGA.signedDer_ι, differentialGen]
    rw [hT _ _ _ (by simp) (by simp) (by simp), hT _ _ _ (by simp) (by simp) (by simp)]
    erw [Matrix.sub_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.map_apply, hc]
    simp only [hτ, hB, hR, Units.smul_def, map_sub, map_smul, map_sum, map_mul, Matrix.mul_apply]
    rw [smul_sub, smul_smul, Finset.smul_sum]
    refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun x _ => ?_)
    rw [← Algebra.commutes, ← Algebra.smul_def, smul_smul, smul_mul_smul_comm]
    congr 1
    simp only [mul_inv, ← map_inv, Int.units_inv_eq_self, Units.val_mul, Units.val_neg,
      Units.coe_map, MonoidHom.coe_coe, eq_intCast]
    linear_combination (-((m⁻¹ : Rˣ) : R) * S i * S j * ((Λ j)⁻¹ : Rˣ)) *
      (((c j : ℤ) : R) ^ 2 * hS x + hcc j)

theorem differential_unknot :
    let D := differential 1 lam μ U V []
    D (ι R (.c 0 0)) = algebraMap R _ ((U - μ : R) - lam * (1 - V * μ)) ∧
      D (ι R (.d 0 0)) = algebraMap R _ ((1 - V * μ : R) - (U - μ) * (lam⁻¹ : Rˣ)) ∧
      D (ι R (.e 0 0)) = -ι R (.c 0 0) - (lam : R) • ι R (.d 0 0) ∧
      D (ι R (.f 0 0)) = -ι R (.d 0 0) - ((lam⁻¹ : Rˣ) : R) • ι R (.c 0 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [differential, differentialGen, triangleMatrix, leftMatrix, longitudeDiagonal,
      ← FreeGroup.one_eq_mk]
  · simp [differential, differentialGen, triangleMatrix, rightMatrix, longitudeDiagonal,
      ← FreeGroup.one_eq_mk]
  · rw [differential, NgDGA.signedDer_ι]
    simp only [differentialGen]
    erw [Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply]
    simp [triangleMatrix, leftMatrix, longitudeDiagonal, ← FreeGroup.one_eq_mk, Algebra.smul_def]
  · rw [differential, NgDGA.signedDer_ι]
    simp only [differentialGen]
    erw [Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply]
    simp [triangleMatrix, rightMatrix, longitudeDiagonal, ← FreeGroup.one_eq_mk, Algebra.smul_def,
      Algebra.commutes]

private def wordPos : List (Fin (2 - 1) × Bool) := [(0, true)]

private theorem longitudeDiagonal_pos (i : Fin 2) :
    longitudeDiagonal 2 lam μ U V wordPos i = if i = 0 then lam * μ else 1 := by
  have he : Multiplicative.toAdd (Braid.BraidGroup.exponentSum 2
      (Braid.BraidGroup.mk 2 (FreeGroup.mk wordPos))) = 1 := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]; decide
  fin_cases i <;> simp [longitudeDiagonal, he]

/-- The values that fix the weights of `A` and `Â`. -/
theorem differential_σ :
    let D := differential 2 lam μ U V [(0, true)]
    let a := ι R (Generator.a (⟨((0 : Fin 2), (1 : Fin 2)), by decide⟩ :
      {p : Fin 2 × Fin 2 // p.1 ≠ p.2}))
    let a' := ι R (Generator.a (⟨((1 : Fin 2), (0 : Fin 2)), by decide⟩ :
      {p : Fin 2 × Fin 2 // p.1 ≠ p.2}))
    D (ι R (.b ⟨(0, 1), by decide⟩)) = a + (lam * μ : R) • a' ∧
      D (ι R (.c 0 0)) = algebraMap R _ (U - μ : R) + (lam * μ : R) • a' ∧
      D (ι R (.c 1 1)) = algebraMap R _ (U - μ : R) - a ∧
      D (ι R (.c 1 0)) = -(μ : R) • a' - algebraMap R _ (1 - V * μ : R) := by
  intro D a a'
  simp only [D, show ([(0, true)] : List (Fin (2 - 1) × Bool)) = wordPos from rfl]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [differential, NgDGA.signedDer_ι, differentialGen, longitudeDiagonal_pos]
    simp [a, a', wordPos, braidAction, letterAction, crossingImage, cord, leftMatrix, letterLeft,
      blockMatrix, letterFst, letterSnd, Matrix.mul_apply, Fin.sum_univ_two, triangleMatrix,
      ofCord]
  simp only [← map_mul, mul_sub, mul_one, mul_assoc]
  rw [← Algebra.commutes ((V : R) * μ)]
  simp only [← Algebra.smul_def, smul_smul]
  module

/-- The monomial of `Λ`: `λ μ^e (U/V)^(-(e-n+1)/2)`, on two strands with `e = 3` and `e = -1`. -/
theorem longitudeDiagonal_values :
    longitudeDiagonal 2 lam μ U V [(0, true), (0, true), (0, true)] 0 = lam * μ ^ 3 * (V * U⁻¹) ∧
      longitudeDiagonal 2 lam μ U V [(0, false)] 0 = lam * μ⁻¹ * (U * V⁻¹) ∧
      longitudeDiagonal 2 lam μ U V [(0, false)] 1 = 1 := by
  have h3 : ∀ w : List (Fin (2 - 1) × Bool), w = [(0, true), (0, true), (0, true)] →
      Multiplicative.toAdd (Braid.BraidGroup.exponentSum 2
        (Braid.BraidGroup.mk 2 (FreeGroup.mk w))) = 3 := by
    rintro w rfl
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]; decide
  have h1 : ∀ w : List (Fin (2 - 1) × Bool), w = [(0, false)] →
      Multiplicative.toAdd (Braid.BraidGroup.exponentSum 2
        (Braid.BraidGroup.mk 2 (FreeGroup.mk w))) = -1 := by
    rintro w rfl
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]; decide
  refine ⟨?_, ?_, ?_⟩
  · simp only [longitudeDiagonal, h3 _ rfl, Fin.val_zero, if_true]
    norm_num [mul_comm]
  · simp only [longitudeDiagonal, h1 _ rfl, Fin.val_zero, if_true]
    norm_num
  · simp [longitudeDiagonal]

theorem differential_b_trefoil :
    differential 2 lam μ U V [(0, true), (0, true), (0, true)]
        (ι R (.b ⟨(0, 1), by decide⟩)) =
      ι R (Generator.a (⟨((0 : Fin 2), (1 : Fin 2)), by decide⟩ :
        {p : Fin 2 × Fin 2 // p.1 ≠ p.2})) +
        ((lam * μ ^ 3 * (V * U⁻¹) : Rˣ) : R) • ι R (Generator.a (⟨((1 : Fin 2), (0 : Fin 2)),
          by decide⟩ : {p : Fin 2 × Fin 2 // p.1 ≠ p.2})) := by
  rw [← (longitudeDiagonal_values lam μ U V).1]
  have h1 : ∀ w : List (Fin (2 - 1) × Bool), longitudeDiagonal 2 lam μ U V w 1 = 1 := fun w => by
    simp [longitudeDiagonal]
  simp only [differential, NgDGA.signedDer_ι, differentialGen, h1]
  simp [braidAction, letterAction, crossingImage, cord, letterFst, letterSnd, ofCord]

/-- Two values over the integers for `σ₁` at `λ = μ = U = -1`, `V = 1`, the cords being sent to
`2` and `3`. -/
theorem differential_σ_int :
    let ε : FreeAlgebra ℤ (Generator (Fin 2)) →ₐ[ℤ] ℤ := FreeAlgebra.lift ℤ fun
      | .a p => if p.1.1 = 0 then 2 else 3
      | _ => 0
    ε (differential 2 (-1) (-1) (-1) 1 [(0, true)] (ι ℤ (.c 0 0))) = 3 ∧
      ε (differential 2 (-1) (-1) (-1) 1 [(0, true)] (ι ℤ (.c 1 0))) = 1 := by
  intro ε
  have hd := longitudeDiagonal_pos (R := ℤ) (-1) (-1) (-1) 1
  rw [show ([(0, true)] : List (Fin (2 - 1) × Bool)) = wordPos from rfl]
  constructor
  all_goals
    simp only [differential, NgDGA.signedDer_ι, differentialGen, hd]
    simp [ε, wordPos, cord, leftMatrix, letterLeft, blockMatrix, letterFst, letterSnd,
      Matrix.mul_apply, Fin.sum_univ_two, triangleMatrix, ofCord, map_ofNat]

/-- The monomial of `Λ` for `σ₁³` at `U = -1`. -/
theorem longitudeDiagonal_int :
    longitudeDiagonal (R := ℤ) 2 1 1 (-1) 1 [(0, true), (0, true), (0, true)] 0 = -1 := by
  rw [(longitudeDiagonal_values (R := ℤ) 1 1 (-1) 1).1]
  decide

/-- The value over the integers on `b` that fixes the sign in `∂B = A - Λ φ(A) Λ⁻¹`. -/
theorem differential_b_int :
    let ε : FreeAlgebra ℤ (Generator (Fin 2)) →ₐ[ℤ] ℤ := FreeAlgebra.lift ℤ fun
      | .a p => if p.1.1 = 0 then 2 else 3
      | _ => 0
    ε (differential 2 (-1) (-1) (-1) 1 [(0, true)] (ι ℤ (.b ⟨(0, 1), by decide⟩))) = 5 := by
  intro ε
  have hd := longitudeDiagonal_pos (R := ℤ) (-1) (-1) (-1) 1
  rw [show ([(0, true)] : List (Fin (2 - 1) × Bool)) = wordPos from rfl]
  simp only [differential, NgDGA.signedDer_ι, differentialGen, hd]
  simp [ε, wordPos, braidAction, letterAction, crossingImage, cord, letterFst, letterSnd,
    ofCord]

/-- The weights of `B`, `B̂`, `A` and `Â` off the diagonal, for two strands with no crossing at
`μ = 1` and `U = V = -1`: the values of `∂E`, `∂F` and `∂D` with `b` and `a` sent to `2` and
`3`. -/
theorem differential_weights_int :
    let ε : FreeAlgebra ℤ (Generator (Fin 2)) →ₐ[ℤ] ℤ := FreeAlgebra.lift ℤ fun
      | .a p => if p.1.1 = 0 then 2 else 3
      | .b p => if p.1.1 = 0 then 2 else 3
      | _ => 0
    let D := differential (R := ℤ) 2 1 1 (-1) (-1) []
    ε (D (ι ℤ (.e 0 1))) = -2 ∧ ε (D (ι ℤ (.e 1 0))) = -3 ∧
      ε (D (ι ℤ (.f 0 1))) = 2 ∧ ε (D (ι ℤ (.f 1 0))) = 3 ∧
      ε (D (ι ℤ (.d 0 1))) = 4 ∧ ε (D (ι ℤ (.d 1 0))) = 6 := by
  intro ε D
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [D, differential, NgDGA.signedDer_ι, differentialGen]
    repeat erw [Matrix.sub_apply]
    repeat erw [Matrix.mul_apply]
    simp [ε, triangleMatrix, leftMatrix, rightMatrix, longitudeDiagonal, Fin.sum_univ_two, ofCord,
      ← FreeGroup.one_eq_mk]

/-- The example of Aganagic, Ekholm, Ng and Vafa for the Hopf link `σ₁²`, with `μ₁ = μ₂ = μ`,
`λ₁ = λ`, `λ₂ = 1`, `V = 1` and `Q` for `U`: their values on `b₂₁`, `c₁₁`, `c₁₂`, `c₂₁`, the
negative of that on `b₁₂`, as the generator `b₁₂` has the other sign, and that on `c₂₂` with its
quadratic term in the order that the matrix formula gives. -/
theorem differential_hopf (Q : Rˣ) :
    let D := differential 2 (lam * (μ ^ 2)⁻¹) μ Q 1 [(0, true), (0, true)]
    let a := ι R (Generator.a (⟨((0 : Fin 2), (1 : Fin 2)), by decide⟩ :
      {p : Fin 2 × Fin 2 // p.1 ≠ p.2}))
    let a' := ι R (Generator.a (⟨((1 : Fin 2), (0 : Fin 2)), by decide⟩ :
      {p : Fin 2 × Fin 2 // p.1 ≠ p.2}))
    D (ι R (.b ⟨(0, 1), by decide⟩)) = -((lam : R) • a - a) ∧
      D (ι R (.b ⟨(1, 0), by decide⟩)) = a' - ((lam⁻¹ : Rˣ) : R) • a' ∧
      D (ι R (.c 0 0)) = algebraMap R _ ((Q : R) - lam - μ + lam * μ) + (lam : R) • (a * a') ∧
      D (ι R (.c 0 1)) = (Q : R) • a + ((lam : R) * ((μ : R) - 2)) • a +
          (lam : R) • (a * (a' * a)) ∧
      D (ι R (.c 1 0)) = a' - (μ : R) • a' ∧
      D (ι R (.c 1 1)) = algebraMap R _ ((Q : R) - 1) + a' * a := by
  intro D a a'
  have hd : ∀ w : List (Fin (2 - 1) × Bool), w = [(0, true), (0, true)] → ∀ i : Fin 2,
      longitudeDiagonal 2 (lam * (μ ^ 2)⁻¹) μ Q 1 w i = if i = 0 then lam else 1 := by
    rintro w rfl i
    have he : Multiplicative.toAdd (Braid.BraidGroup.exponentSum 2
        (Braid.BraidGroup.mk 2 (FreeGroup.mk
          ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))))) = 2 := by
      rw [Braid.BraidGroup.toAdd_exponentSum_mk]; decide
    fin_cases i <;> simp [longitudeDiagonal, he, zpow_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [D, differential, NgDGA.signedDer_ι, differentialGen, hd _ rfl]
    simp [a, a', braidAction, letterAction, crossingImage, cord, leftMatrix, letterLeft,
      blockMatrix, letterFst, letterSnd, Matrix.mul_apply, Fin.sum_univ_two, triangleMatrix,
      ofCord]
  all_goals
    try simp only [mul_add, add_mul, mul_sub, mul_neg, neg_mul, one_mul, mul_one, mul_assoc,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
  all_goals module

/-- At every homomorphism to a commutative ring, in particular at every augmentation, the Hopf
link gives the printed values of the example, `-b₁₂` standing for the printed `b₁₂`. -/
theorem differential_hopf_eval {S : Type*} [CommRing S] [Algebra R S] (Q : Rˣ)
    (ε : FreeAlgebra R (Generator (Fin 2)) →ₐ[R] S) :
    let D := differential 2 (lam * (μ ^ 2)⁻¹) μ Q 1 [(0, true), (0, true)]
    let a := ε (ι R (Generator.a (⟨((0 : Fin 2), (1 : Fin 2)), by decide⟩ :
      {p : Fin 2 × Fin 2 // p.1 ≠ p.2})))
    let a' := ε (ι R (Generator.a (⟨((1 : Fin 2), (0 : Fin 2)), by decide⟩ :
      {p : Fin 2 × Fin 2 // p.1 ≠ p.2})))
    ε (D (-ι R (.b ⟨(0, 1), by decide⟩))) = (lam : R) • a - a ∧
      ε (D (ι R (.b ⟨(1, 0), by decide⟩))) = a' - ((lam⁻¹ : Rˣ) : R) • a' ∧
      ε (D (ι R (.c 0 0))) = algebraMap R S ((Q : R) - lam - μ + lam * μ) +
          (lam : R) • (a * a') ∧
      ε (D (ι R (.c 1 0))) = a' - (μ : R) • a' ∧
      ε (D (ι R (.c 1 1))) = algebraMap R S ((Q : R) - 1) + a * a' := by
  intro D a a'
  obtain ⟨h₁, h₂, h₃, -, h₅, h₆⟩ := differential_hopf lam μ Q
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [D, a, map_neg, h₁]
  · simp [D, a', h₂]
  · simp [D, a, a', h₃]
  · simp [D, a', h₅]
  · simp [D, a, a', h₆, mul_comm]

/-- Braid words that close to equivalent oriented knots have stable tame isomorphic algebras. -/
theorem differential_invariant {n n' : ℕ} (w : List (Fin (n - 1) × Bool))
    (w' : List (Fin (n' - 1) × Bool))
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K)
    (hK' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) K') (h : K.Equivalent K') :
    IsStableTameIsomorphic Generator.degree (fun g => differential n lam μ U V w (ι R g))
      Generator.degree (fun g => differential n' lam μ U V w' (ι R g)) := by
  simpa [differential] using
    (stableEquiv_differentialGen lam μ U V w w' hK hK' h).isStableTameIsomorphic

/-- The right-handed trefoil `σ₁³`: at `V = 1` its algebra has an augmentation to `ℂ` exactly at the
zeros of the augmentation polynomial that Aganagic, Ekholm, Ng and Vafa print (p. 36). -/
theorem exists_augmentation_trefoil (l m Q : ℂˣ) :
    (∃ ε : FreeAlgebra ℂ (Generator (Fin 2)) →ₐ[ℂ] ℂ,
      (∀ g : Generator (Fin 2), g.degree ≠ 0 → ε (ι ℂ g) = 0) ∧
        ∀ x, ε (differential 2 l m Q 1 [(0, true), (0, true), (0, true)] x) = 0) ↔
      (Q ^ 3 - Q ^ 3 * l - Q ^ 2 * m + Q ^ 2 * l * m - 2 * Q * l * m ^ 2 + 2 * Q ^ 2 * l * m ^ 2 +
        Q * l * m ^ 3 - l ^ 2 * m ^ 3 - Q * l * m ^ 4 + l ^ 2 * m ^ 4 : ℂ) = 0 := by
  have h := (coe_mem_augmentationSet_iff isKnotWord_trefoilWord l m Q 1).symm.trans
    (mem_augmentationSet_trefoilWord_iff _)
  refine h.trans ?_
  rw [aeval_trefoilPoly]
  simp [Fin.forall_fin_succ]
  constructor <;> intro e <;> linear_combination -e

/-- Ng's distinguished augmentation: at `λ = U = V = 1` the algebra of a knot has an augmentation
for every `μ`. -/
theorem exists_augmentation_distinguished {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : IsKnotWord n w) (m : ℂˣ) :
    ∃ ε : FreeAlgebra ℂ (Generator (Fin n)) →ₐ[ℂ] ℂ,
      (∀ g : Generator (Fin n), g.degree ≠ 0 → ε (ι ℂ g) = 0) ∧
        ∀ x, ε (differential n 1 m 1 1 w x) = 0 :=
  (coe_mem_augmentationSet_iff hw 1 m 1 1).1
    ((mem_augmentationSet_iff w _).2 ⟨hw, 1, m, 1, 1, rfl, isAugmentablePoint_reducible m hw⟩)

/-- Markov's move keeps the unknot: every augmentation of the algebra of `σ₁` on two strands lies
over `U - μ - λ (1 - V μ) = 0`, the equation of the word without letters on one strand. -/
theorem augmentation_σ_unknot (ε : FreeAlgebra R (Generator (Fin 2)) →ₐ[R] R)
    (hε : ∀ i j, ε (differential 2 lam μ U V [(0, true)] (ι R (.c i j))) = 0) :
    (U : R) - μ - lam * (1 - V * μ) = 0 := by
  obtain ⟨-, h0, -, h10⟩ := differential_σ lam μ U V
  have e0 := hε 0 0
  have e1 := hε 1 0
  rw [h0] at e0
  rw [h10] at e1
  simp only [map_add, map_sub, map_neg, map_smul, neg_smul, AlgHom.commutes, smul_eq_mul,
    Algebra.algebraMap_self, RingHom.id_apply] at e0 e1
  linear_combination e0 + (lam : R) * e1

section Link

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- Each strand lies in the component of exactly one first strand, so there is one for each
component. -/
theorem existsUnique_mem_firstStrands (w : List (Fin (n - 1) × Bool)) (i : Fin n) :
    ∃! j, j ∈ firstStrands n w ∧ SameComponent w i j :=
  existsUnique_firstStrand w i

/-- The first strand of the component of a strand is the first strand in that component. -/
theorem firstStrand_eq_iff (i j : Fin n) :
    firstStrand w i = j ↔ j ∈ firstStrands n w ∧ SameComponent w i j :=
  have h := And.intro (firstStrand_mem_firstStrands w i) (sameComponent_firstStrand w i)
  ⟨fun e => e ▸ h, (existsUnique_firstStrand w i).unique h⟩

/-- The variables are one pair `λ`, `μ` for each component, the values on its first strand. -/
theorem linkDifferential_congr {lam lam' μ μ' : Fin n → Rˣ}
    (h : ∀ i ∈ firstStrands n w, lam i = lam' i ∧ μ i = μ' i) (Q : Rˣ) :
    linkDifferential n w lam μ Q = linkDifferential n w lam' μ' Q := by
  have hc : linkLongitude w lam μ Q = linkLongitude w lam' μ' Q := by
    funext i
    simp only [linkLongitude]
    split_ifs with hi
    · rw [(h i hi).1, (h i hi).2]
    · rfl
  have hm : μ ∘ firstStrand w = μ' ∘ firstStrand w :=
    funext fun i => (h _ (firstStrand_mem_firstStrands w i)).2
  rw [linkDifferential, linkDifferential]
  congr 1
  funext g
  cases g <;> simp only [linkDifferentialGen, hc, hm]

/-- The differential lowers the degree by one and squares to zero. -/
theorem linkDifferential_isDifferential (lam μ : Fin n → Rˣ) (Q : Rˣ) :
    (∀ g : Generator (Fin n), linkDifferential n w lam μ Q (ι R g) ∈
        NgDGA.homog R Generator.degree (g.degree - 1)) ∧
      ∀ x, linkDifferential n w lam μ Q (linkDifferential n w lam μ Q x) = 0 :=
  ⟨fun g => by
    rw [linkDifferential, NgDGA.signedDer_ι]
    exact linkDifferentialGen_mem_homog _ _ _ _ g, linkDifferential_linkDifferential w lam μ Q⟩

/-- The values for the unknot on one strand. -/
theorem linkDifferential_unknot (l m Q : Rˣ) :
    let D := linkDifferential 1 [] ![l] ![m] Q
    D (ι R (.c 0 0)) = algebraMap R _ (Q - l - m + l * m) ∧
      D (ι R (.d 0 0)) = algebraMap R _ (1 - m - (Q - m) * (l⁻¹ : Rˣ)) ∧
      D (ι R (.e 0 0)) = -ι R (.c 0 0) - (l : R) • ι R (.d 0 0) ∧
      D (ι R (.f 0 0)) = -ι R (.d 0 0) - ((l⁻¹ : Rˣ) : R) • ι R (.c 0 0) := by
  have hl : linkLongitude (n := 1) [] ![l] ![m] Q = fun _ => l := funext fun i => by
    have h1 : Nat.card {j // SameComponent (n := 1) [] i j} = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨i, .refl _ _⟩⟩
    simp [linkLongitude, selfWrithe, firstStrands, -Nat.card_eq_fintype_card, h1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [linkDifferential, NgDGA.signedDer_ι, linkDifferentialGen, hl]
  · erw [Matrix.sub_apply, Matrix.mul_apply]
    simp [linkMatrix, homologyLeftMatrix]
    rw [mul_sub, mul_one]
    abel
  · erw [Matrix.sub_apply, Matrix.mul_apply]
    simp [linkMatrix, homologyRightMatrix]
  · erw [Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply]
    simp [linkMatrix, homologyLeftMatrix, Algebra.smul_def]
  · erw [Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply]
    simp [linkMatrix, homologyRightMatrix, Algebra.smul_def, Algebra.commutes]

/-- The differential of the Hopf link `σ₁²` that Aganagic, Ekholm, Ng and Vafa print (p. 27), with
`-b₁₂` for their `b₁₂` and the two cords of the last value in the order `a₂₁ a₁₂`. -/
theorem linkDifferential_hopf (l₁ l₂ m₁ m₂ Q : Rˣ) :
    let D := linkDifferential 2 [(0, true), (0, true)] ![l₁, l₂] ![m₁, m₂] Q
    let a := ι R (Generator.a ⟨((0 : Fin 2), (1 : Fin 2)), by decide⟩)
    let a' := ι R (Generator.a ⟨((1 : Fin 2), (0 : Fin 2)), by decide⟩)
    D a = 0 ∧ D a' = 0 ∧
      D (-ι R (.b ⟨(0, 1), by decide⟩)) = (l₁ * m₁ * l₂⁻¹ * m₂⁻¹) • a - a ∧
      D (ι R (.b ⟨(1, 0), by decide⟩)) = a' - (l₁⁻¹ * m₁⁻¹ * l₂ * m₂) • a' ∧
      D (ι R (.c 0 0)) = algebraMap R _ (Q - l₁ - m₁ + l₁ * m₁) + (l₁ * m₁ * m₂⁻¹) • (a * a') ∧
      D (ι R (.c 0 1)) = Q • a + (l₁ * m₂⁻¹) •
        (a * (algebraMap R _ (m₁ * m₂ - m₁ - m₂) + m₁ • (a' * a))) ∧
      D (ι R (.c 1 0)) = l₂ • a' - m₁ • a' ∧
      D (ι R (.c 1 1)) = algebraMap R _ (Q - l₂ - m₂ + l₂ * m₂) + l₂ • (a' * a) := by
  intro D a a'
  have hc := linkLongitude_of_toPerm_eq_one toPerm_hopf ![l₁, l₂] ![m₁, m₂] Q
  have hμ : (m₂ : R) * ↑(m₂)⁻¹ = 1 := Units.mul_inv _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [D, a, a', linkDifferential, map_neg, NgDGA.signedDer_ι, linkDifferentialGen, hc]
  all_goals
    try erw [Matrix.sub_apply, Matrix.mul_apply]
    simp [ofLinkCord, homologyBraidAction, homologyLeftMatrix, homologyLetterLeft,
      homologyLetterAction, homologyLift_cord, homologyCrossingImage, letterFst, letterSnd,
      blockMatrix, Matrix.mul_apply, Fin.sum_univ_two, linkMatrix, Units.smul_def]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      mul_add, add_mul, mul_sub, mul_neg, neg_mul, smul_add, smul_sub, smul_neg, smul_smul,
      mul_assoc]
    match_scalars <;> first | ring1 | linear_combination (l₁ : R) * hμ

/-- The order of the two cords in `∂ c₂₂` is forced: with `a₁₂ a₂₁`, as printed, and all other
values kept, the square of the differential is not zero on `e₂₂`. -/
theorem linkDifferential_hopf_order [Nontrivial R] (l₁ l₂ m₁ m₂ Q : Rˣ)
    (d : Generator (Fin 2) → FreeAlgebra R (Generator (Fin 2)))
    (hd : ∀ g, g ≠ .c 1 1 →
      d g = linkDifferential 2 [(0, true), (0, true)] ![l₁, l₂] ![m₁, m₂] Q (ι R g))
    (hc : d (.c 1 1) = algebraMap R _ (Q - l₂ - m₂ + l₂ * m₂) +
      l₂ • (ι R (.a ⟨(0, 1), by decide⟩) * ι R (.a ⟨(1, 0), by decide⟩))) :
    NgDGA.signedDer Generator.degree d (d (.e 1 1)) ≠ 0 := by
  intro h
  have he : linkDifferential 2 [(0, true), (0, true)] ![l₁, l₂] ![m₁, m₂] Q (ι R (.e 1 1)) =
      (l₂ : R) • (ι R (.a ⟨(1, 0), by decide⟩) * ι R (.d 0 1)) - (l₂ : R) • ι R (.d 1 1) -
        ι R (.c 1 1) := by
    have hc := linkLongitude_of_toPerm_eq_one toPerm_hopf ![l₁, l₂] ![m₁, m₂] Q
    simp only [linkDifferential, NgDGA.signedDer_ι, linkDifferentialGen, hc]
    erw [Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply]
    simp [ofLinkCord, homologyLeftMatrix, homologyLetterLeft, homologyLetterAction,
      homologyLift_cord, homologyCrossingImage, letterFst, letterSnd, blockMatrix, Matrix.mul_apply,
      Fin.sum_univ_two, linkMatrix]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    module
  have hs : ∀ f : Generator (Fin 2) → FreeAlgebra R (Generator (Fin 2)),
      NgDGA.signedDer Generator.degree f ((l₂ : R) • (ι R (.a ⟨(1, 0), by decide⟩) * ι R (.d 0 1)) -
        (l₂ : R) • ι R (.d 1 1) - ι R (.c 1 1)) = (l₂ : R) • (ι R (.a ⟨(1, 0), by decide⟩) *
          f (.d 0 1) + f (.a ⟨(1, 0), by decide⟩) * ι R (.d 0 1)) - (l₂ : R) • f (.d 1 1) -
            f (.c 1 1) := fun f => by
    rw [map_sub, map_sub, map_smul, map_smul,
      NgDGA.signedDer_mul_of_mem (NgDGA.ι_mem_homog Generator.degree _)]
    simp [Generator.degree]
  have h0 := linkDifferential_linkDifferential [(0, true), (0, true)] ![l₁, l₂] ![m₁, m₂] Q
    (ι R (.e 1 1))
  have hD : ∀ g, linkDifferential 2 [(0, true), (0, true)] ![l₁, l₂] ![m₁, m₂] Q (ι R g) =
    linkDifferentialGen 2 [(0, true), (0, true)] ![l₁, l₂] ![m₁, m₂] Q g :=
      fun g => NgDGA.signedDer_ι _ _ g
  rw [hd _ (by simp), he, hs, hd _ (by simp), hd _ (by simp), hd _ (by simp)] at h
  rw [he, linkDifferential, hs, ← hD, ← hD, ← hD, ← hD] at h0
  have h1 := sub_right_injective (h.trans h0.symm)
  rw [hc, (linkDifferential_hopf l₁ l₂ m₁ m₂ Q).2.2.2.2.2.2.2] at h1
  have h2 := congrArg (FreeAlgebra.lift R fun g : Generator (Fin 2) => match g with
    | .a p => Matrix.single p.1.1 p.1.2 (1 : R)
    | _ => (0 : Matrix (Fin 2) (Fin 2) R)) (smul_left_cancel l₂ (add_left_cancel h1))
  have h3 := congrFun (congrFun h2 0) 0
  simp at h3

/-- The augmentation variety of the Hopf link (p. 29): there is an augmentation to `ℂ` exactly if
both components satisfy the equation of the unknot, or `λ₂ = μ₁` and `λ₁ = μ₂`. -/
theorem exists_augmentation_hopf (l₁ l₂ m₁ m₂ Q : ℂˣ) :
    (∃ ε : FreeAlgebra ℂ (Generator (Fin 2)) →ₐ[ℂ] ℂ,
      (∀ g : Generator (Fin 2), g.degree ≠ 0 → ε (ι ℂ g) = 0) ∧
        ∀ x, ε (linkDifferential 2 [(0, true), (0, true)] ![l₁, l₂] ![m₁, m₂] Q x) = 0) ↔
      (Q - l₁ - m₁ + l₁ * m₁ : ℂ) = 0 ∧ (Q - l₂ - m₂ + l₂ * m₂ : ℂ) = 0 ∨ l₂ = m₁ ∧ l₁ = m₂ :=
  hasAugmentation_hopf_iff l₁ l₂ m₁ m₂ Q

/-- Two braid words that close to one link, its component `c` passing through the strands `f c` and
`f' c`, have augmentations for the same values of the variables of the components. -/
theorem exists_augmentation_iff_of_isLabelledClosure {n' l : ℕ} {w' : List (Fin (n' - 1) × Bool)}
    {f : Fin l → Fin n} {f' : Fin l → Fin n'}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    (hL : Braid.IsLabelledClosure w f L) (hL' : Braid.IsLabelledClosure w' f' L)
    {lam μ : Fin n → ℂˣ} {lam' μ' : Fin n' → ℂˣ}
    (h : ∀ i j, SameComponent w i j → lam i = lam j ∧ μ i = μ j)
    (h' : ∀ i j, SameComponent w' i j → lam' i = lam' j ∧ μ' i = μ' j)
    (he : ∀ c, lam (f c) = lam' (f' c) ∧ μ (f c) = μ' (f' c)) (Q : ℂˣ) :
    (∃ ε : FreeAlgebra ℂ (Generator (Fin n)) →ₐ[ℂ] ℂ,
      (∀ g : Generator (Fin n), g.degree ≠ 0 → ε (ι ℂ g) = 0) ∧
        ∀ x, ε (linkDifferential n w lam μ Q x) = 0) ↔
      ∃ ε : FreeAlgebra ℂ (Generator (Fin n')) →ₐ[ℂ] ℂ,
        (∀ g : Generator (Fin n'), g.degree ≠ 0 → ε (ι ℂ g) = 0) ∧
          ∀ x, ε (linkDifferential n' w' lam' μ' Q x) = 0 :=
  (hasAugmentation_iff w lam μ Q).trans
    ((exists_augments_iff_of_isLabelledClosure hL hL' h h' he Q).trans
      (hasAugmentation_iff w' lam' μ' Q).symm)

open ReshetikhinTuraev in
/-- The longitudes have linking number `0` with their components: at `Q = 1` there is an
augmentation for all values `m` of the meridians, the longitude of a component being the product of
the meridians of the others to the linking numbers. -/
theorem exists_augmentation_abelian (w : List (Fin (n - 1) × Bool)) (m : Component w → ℂˣ) :
    ∃ ε : FreeAlgebra ℂ (Generator (Fin n)) →ₐ[ℂ] ℂ,
      (∀ g : Generator (Fin n), g.degree ≠ 0 → ε (ι ℂ g) = 0) ∧
        ∀ x, ε (linkDifferential n w
          (fun i => ∏ d ∈ Finset.univ.erase (.mk w i), m d ^ linkingMatrix w (.mk w i) d)
          (fun i => m (.mk w i)) 1 x) = 0 :=
  (hasAugmentation_iff w _ _ _).2 (exists_augments_abelian w m)

private theorem selfWrithe_eq_exponentSum {n : ℕ} (π : Equiv.Perm (Fin n))
    (hπ : ∀ i j, π.SameCycle i j) (w : List (Fin (n - 1) × Bool)) (τ : Equiv.Perm (Fin n))
    (i : Fin n) : selfWrithe π w τ i = Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) := by
  induction w generalizing τ with
  | nil => simp [selfWrithe, ← FreeGroup.one_eq_mk]
  | cons g w ih =>
    obtain ⟨k, b⟩ := g
    rw [selfWrithe, ih, Braid.BraidGroup.toAdd_exponentSum_mk,
      Braid.BraidGroup.toAdd_exponentSum_mk, if_pos ⟨hπ _ _, hπ _ _⟩]
    cases b <;> simp <;> ring

private theorem linkLongitude_eq_longitudeDiagonal (hw : IsKnotWord n w) (l m Q : Rˣ) :
    linkLongitude w (fun _ => l) (fun _ => m) Q = longitudeDiagonal n l m Q 1 w := by
  funext i
  have hfirst : i ∈ firstStrands n w ↔ (i : ℕ) = 0 := by
    simp [firstStrands_of_isKnotWord hw, Fin.ext_iff]
  simp [linkLongitude, longitudeDiagonal, hfirst, hw.2, selfWrithe_eq_exponentSum _ hw.2]

/-- For a knot the link DGA is the knot DGA at `U = Q`, `V = 1`. -/
theorem linkDifferential_eq_differential (hw : IsKnotWord n w) (l m Q : Rˣ) :
    linkDifferential n w (fun _ => l) (fun _ => m) Q = differential n l m Q 1 w := by
  have hχ : (ofLinkCord fun _ => m : HomologyCordAlgebra R n →ₐ[R] _) =
      ofCord.comp (toCords n m) :=
    homologyHom_ext (fun i j hij => by
      simp [ofLinkCord, homologyLift_cord _ _ _ hij, toCords_cord, cord, hij, ofCord])
      fun i => by simp [ofLinkCord, toCords]
  obtain ⟨t₁, t₂, t₃⟩ := toCords_homology (R := R) m w
  have hM : ∀ M : Matrix (Fin n) (Fin n) (HomologyCordAlgebra R n),
      M.map (ofLinkCord fun _ => m) = (M.map (toCords n m)).map ofCord := fun M => by
    rw [hχ]
    rfl
  have hT : ∀ (x y : R) (v : {p : Fin n × Fin n // p.1 ≠ p.2} → FreeAlgebra R (Generator (Fin n))),
      linkMatrix x (fun _ => m) (fun _ => y) v = triangleMatrix x (-(m : R)) y v := fun _ _ _ => rfl
  have hT' : ∀ (x : R) (v : {p : Fin n × Fin n // p.1 ≠ p.2} → FreeAlgebra R (Generator (Fin n))),
      linkMatrix x (fun _ => m) 0 v = triangleMatrix x (-(m : R)) 0 v := fun _ _ => rfl
  rw [linkDifferential, differential]
  congr 1
  funext g
  have hc := linkLongitude_eq_longitudeDiagonal hw l m Q
  have hm : (fun _ => m) ∘ firstStrand w = fun _ => m := rfl
  cases g with
  | a p => rfl
  | b p =>
    have := DFunLike.congr_fun t₁ (homologyCord R p.1.1 p.1.2)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, toCords_cord, cord, dif_neg p.2] at this
    simp only [linkDifferentialGen, differentialGen, hc, hm, hχ, AlgHom.comp_apply, this]
  | c i j =>
    simp only [linkDifferentialGen, differentialGen, hc, hm, hM, t₂, hT]
    simp
  | d i j =>
    simp only [linkDifferentialGen, differentialGen, hc, hm, hM, t₃, hT]
    simp
  | e i j =>
    simp only [linkDifferentialGen, differentialGen, hc, hm, hM, t₂, hT']
  | f i j =>
    simp only [linkDifferentialGen, differentialGen, hc, hm, hM, t₃, hT']
    simp

/-- For a knot this holds with any values on the other strands than the first. -/
theorem linkDifferential_eq_differential_of_first (hw : IsKnotWord n w) (lam μ : Fin n → Rˣ)
    (Q : Rˣ) :
    linkDifferential n w lam μ Q = differential n (lam ⟨0, hw.1⟩) (μ ⟨0, hw.1⟩) Q 1 w := by
  rw [← linkDifferential_eq_differential hw]
  exact linkDifferential_congr (by simp [firstStrands_of_isKnotWord hw]) Q

/-- The value on `b₁₂` for the right-handed trefoil `σ₁³`: its framing is corrected by `μ³ Q⁻¹`. -/
theorem linkDifferential_b_trefoil (l m Q : Rˣ) :
    linkDifferential 2 [(0, true), (0, true), (0, true)] (fun _ => l) (fun _ => m) Q
        (ι R (.b ⟨(0, 1), by decide⟩)) =
      ι R (.a ⟨(0, 1), by decide⟩) + (l * m ^ 3 * Q⁻¹) • ι R (.a ⟨(1, 0), by decide⟩) := by
  have h := differential_b_trefoil l m Q 1
  rw [one_mul] at h
  change linkDifferential 2 trefoilWord _ _ _ _ = _
  rwa [linkDifferential_eq_differential isKnotWord_trefoilWord]

/-- The Hopf link as the closure of `σ₁⁻¹ σ₂²`: the component of the first two strands has
self-writhe `-1`, so its longitude is `λ₁ μ₁⁻¹ Q`. -/
theorem linkDifferential_b_threeStrands (l₁ l₂ m₁ m₂ Q : Rˣ) :
    let a := fun (i j : Fin 3) (h : i ≠ j) => ι R (Generator.a ⟨(i, j), h⟩)
    linkDifferential 3 [(0, false), (1, true), (1, true)] ![l₁, l₁, l₂] ![m₁, m₁, m₂] Q
        (ι R (.b ⟨(0, 2), by decide⟩)) =
      a 0 2 (by decide) - (l₁ * m₁⁻¹ * Q * l₂⁻¹) • (a 1 2 (by decide) +
        a 1 0 (by decide) * (a 0 2 (by decide) - a 0 1 (by decide) * a 1 2 (by decide))) := by
  intro a
  set w : List (Fin (3 - 1) × Bool) := [(0, false), (1, true), (1, true)] with hw
  have hπ : Braid.BraidGroup.toPerm 3 (Braid.BraidGroup.mk 3 (FreeGroup.mk w)) =
      Equiv.swap 0 1 := by
    rw [show FreeGroup.mk w = (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1 * FreeGroup.of 1) from rfl]
    simp only [map_mul, map_inv, Braid.BraidGroup.mk_of, Braid.BraidGroup.toPerm_σ_eq_swap,
      Equiv.swap_mul_self, mul_one, Equiv.swap_inv]
    rfl
  have hs (i j : Fin 3) : SameComponent w i j ↔ (i = 2 ↔ j = 2) := by
    rw [SameComponent, hπ]
    revert i j
    decide
  have hf (i : Fin 3) : i ∈ firstStrands 3 w ↔ i ≠ 1 := by
    simp only [firstStrands, List.mem_filter, List.mem_finRange, hs, true_and, decide_eq_true_eq]
    revert i
    decide
  have hc : linkLongitude w ![l₁, l₁, l₂] ![m₁, m₁, m₂] Q = ![l₁ * m₁⁻¹ * Q, 1, l₂] := by
    have he (i : Fin 3) :
        selfWrithe (Equiv.swap (0 : Fin 3) 1) w 1 i = if i = 2 then 0 else -1 := by
      revert i
      decide
    have hm (i : Fin 3) : Nat.card {j // SameComponent w i j} = if i = 2 then 1 else 2 := by
      simp only [hs, Nat.card_eq_fintype_card]
      revert i
      decide
    funext i
    simp only [linkLongitude, hf, hπ, he, hm]
    fin_cases i <;> simp
  have h₁ (i : Fin 3) : firstStrand w i = if i = 2 then 2 else 0 := by
    rw [firstStrand_eq_iff, hf, hs]
    revert i
    decide
  simp only [linkDifferential, NgDGA.signedDer_ι, linkDifferentialGen, hc]
  rw [hw] at h₁ ⊢
  simp [ofLinkCord, homologyBraidAction, homologyLetterAction, homologyLift_cord, h₁,
    homologyCrossingImage, homologyInverseCrossingImage, letterFst, letterSnd, Units.smul_def, a]
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_smul, Units.mul_inv]

/-- The longitude of the trefoil `σ³` is `λ μ³ Q⁻¹`, placed on the first strand. -/
theorem linkLongitude_trefoil (l m Q : ℂˣ) :
    linkLongitude (n := 2) [(0, true), (0, true), (0, true)] (fun _ => l) (fun _ => m) Q =
      ![l * m ^ 3 * Q⁻¹, 1] := by
  have he : Multiplicative.toAdd (Braid.BraidGroup.exponentSum 2
      (Braid.BraidGroup.mk 2 (FreeGroup.mk trefoilWord))) = 3 := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]; decide
  change linkLongitude trefoilWord _ _ Q = _
  rw [linkLongitude_eq_longitudeDiagonal isKnotWord_trefoilWord]
  funext i
  fin_cases i <;> simp [longitudeDiagonal, he]

/-- The exponent of `μ` in the longitude of a component is its writhe with itself, the entry of the
linking matrix of the closed braid. -/
theorem selfWrithe_eq (i : Fin n) :
    selfWrithe (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w))) w 1 i =
      ReshetikhinTuraev.linkingMatrix w (.mk w i) (.mk w i) :=
  selfWrithe_eq_linkingMatrix w i

end Link

end KnotContact

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
