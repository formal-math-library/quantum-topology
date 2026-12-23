import Canon.Topology.Knot.Tangle.Category
import Canon.Lemmas.BraidGroup.BandGenerator
import Canon.Lemmas.Braid.Stabilisation
import Canon.Lemmas.Braid.PureStabilisation
import Canon.Lemmas.Braid.Combing.Basic

/-!
# Adding a strand and Markov moves in the braid group of the Coxeter matrix of type `A`

The library holds the inclusion `B_n → B_{n+1}` and the Markov moves twice: `Braid.BraidGroup.inclSucc`
and `Braid.MarkovMove` for the braid group of Artin's presentation, `BraidGroup.addStrand` and
`BraidGroup.MarkovMove` for the braid group of the Coxeter matrix of type `A`. This file shows
that the isomorphism `BraidGroup.artinEquiv` between the two braid groups matches them, and
transports the first facts: the inclusion is injective and not surjective, it keeps the exponent
sum and the permutation of the old strands, the reverse of a Markov move is a Markov move, the
moves between braids with the same number of strands are the conjugations, the moves that add a
strand are the two stabilisations, and the parity of the exponent sum plus the number of strands
does not change along a sequence of Markov moves.
-/

namespace BraidGroup

open SigmaWord

/-! ### Adding a strand -/

/-- The inclusion `B_{n+1} → B_{n+2}` sends a generator to the generator with the same index. -/
theorem addStrand_sigma (n : ℕ) (i : Fin n) :
    addStrand n (sigma (n := n + 1) i) = sigma (n := n + 2) i.castSucc :=
  PresentedGroup.toGroup.of _

/-- The isomorphism `BraidGroup.artinEquiv` matches the two inclusions `B_{n+1} → B_{n+2}`. -/
theorem artinEquiv_addStrand (n : ℕ) (b : BraidGroup (n + 1)) :
    artinEquiv (n + 2) (addStrand n b) =
      Braid.BraidGroup.inclSucc (n + 1) (artinEquiv (n + 1) b) := by
  have h : (artinEquiv (n + 2)).toMonoidHom.comp (addStrand n) =
      (Braid.BraidGroup.inclSucc (n + 1)).comp (artinEquiv (n + 1)).toMonoidHom := by
    refine PresentedGroup.ext fun i => ?_
    show artinEquiv (n + 2) (addStrand n (sigma (n := n + 1) i)) =
      Braid.BraidGroup.inclSucc (n + 1) (artinEquiv (n + 1) (sigma (n := n + 1) i))
    rw [addStrand_sigma, artinEquiv_sigma, artinEquiv_sigma]
    exact (Braid.BraidGroup.inclSucc_σ_castSucc n i).symm
  exact DFunLike.congr_fun h b

/-- The isomorphism `BraidGroup.artinEquiv` matches the two exponent sums. -/
theorem exponentSum_artinEquiv {n : ℕ} (b : BraidGroup n) :
    Braid.BraidGroup.exponentSum n (artinEquiv n b) = exponentSum n b := by
  have h : (Braid.BraidGroup.exponentSum n).comp (artinEquiv n).toMonoidHom = exponentSum n := by
    refine PresentedGroup.ext fun i => ?_
    show Braid.BraidGroup.exponentSum n (artinEquiv n (sigma i)) = exponentSum n (sigma i)
    rw [artinEquiv_sigma, Braid.BraidGroup.exponentSum_σ, exponentSum_sigma]
  exact DFunLike.congr_fun h b

/-- Adding a strand is injective: the braid group on `n + 1` strands is a subgroup of the braid
group on `n + 2` strands. -/
theorem addStrand_injective (n : ℕ) : Function.Injective (addStrand n) := fun a b h => by
  apply (artinEquiv (n + 1)).injective
  apply Braid.Combing.inclSucc_injective (n + 1)
  rw [← artinEquiv_addStrand, ← artinEquiv_addStrand, h]

/-- Adding a strand does not change the exponent sum. -/
theorem exponentSum_addStrand (n : ℕ) (b : BraidGroup (n + 1)) :
    exponentSum (n + 2) (addStrand n b) = exponentSum (n + 1) b := by
  rw [← exponentSum_artinEquiv, artinEquiv_addStrand, Braid.BraidGroup.exponentSum_inclSucc,
    exponentSum_artinEquiv]

/-- The permutation of a braid to which a strand has been added moves the old points as the
permutation of the original braid does. -/
theorem toPerm_addStrand_castSucc (n : ℕ) (b : BraidGroup (n + 1)) (k : Fin (n + 1)) :
    toPerm (n + 2) (addStrand n b) k.castSucc = (toPerm (n + 1) b k).castSucc := by
  rw [← toPerm_artinEquiv, artinEquiv_addStrand, Braid.BraidGroup.toPerm_inclSucc_castSucc,
    toPerm_artinEquiv]

/-- The permutation of a braid to which a strand has been added fixes the last point: the added
strand is the last one, and it is straight. -/
theorem toPerm_addStrand_last (n : ℕ) (b : BraidGroup (n + 1)) :
    toPerm (n + 2) (addStrand n b) (Fin.last (n + 1)) = Fin.last (n + 1) := by
  rw [← toPerm_artinEquiv, artinEquiv_addStrand, Braid.BraidGroup.toPerm_inclSucc_last]

/-- Adding a strand is not surjective: the last generator of the braid group on `n + 2` strands,
whose permutation moves the last point, is not in the image. -/
theorem sigma_last_notMem_range_addStrand (n : ℕ) :
    sigma (n := n + 2) (Fin.last n) ∉ Set.range (addStrand n) := by
  rintro ⟨b, hb⟩
  have h1 := toPerm_addStrand_last n b
  rw [hb, toPerm_sigma] at h1
  have h2 : Equiv.swap (⟨(Fin.last n : Fin (n + 1)), by simp⟩ : Fin (n + 2))
      ⟨(Fin.last n : Fin (n + 1)) + 1, by simp⟩ (Fin.last (n + 1)) = ⟨n, by omega⟩ := by
    have : (⟨(Fin.last n : Fin (n + 1)) + 1, by simp⟩ : Fin (n + 2)) = Fin.last (n + 1) :=
      Fin.ext (by simp)
    rw [this, Equiv.swap_apply_right]
    exact Fin.ext (by simp)
  rw [h2, Fin.ext_iff] at h1
  simp at h1

/-! ### Markov moves -/

/-- In a group, if `a b a = b a b` then `a² b a⁴ b³` is the conjugate of `a² b³ a⁴ b` by `a⁻¹`:
both are `a b⁴ a b⁴`. -/
theorem sq_mul_mul_pow_four_mul_cube_eq_conj {G : Type*} [Group G] (a b : G)
    (h : a * b * a = b * a * b) :
    a ^ 2 * b * a ^ 4 * b ^ 3 = a⁻¹ * (a ^ 2 * b ^ 3 * a ^ 4 * b) * a⁻¹⁻¹ := by
  have h1 : ∀ k : ℕ, a ^ k * (b * a) = b * a * b ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, pow_succ, ← mul_assoc, ← mul_assoc, h, mul_assoc, mul_assoc,
        mul_assoc, ← pow_succ, ← pow_succ']
  have h2 : ∀ k : ℕ, a * b * a ^ k = b ^ k * (a * b) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, pow_succ, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc a b a,
        h, mul_assoc]
  have e1 : a⁻¹ * (a ^ 2 * b ^ 3 * a ^ 4 * b) * a⁻¹⁻¹ = a * b ^ 3 * (a ^ 4 * (b * a)) := by
    rw [inv_inv, pow_two]
    simp only [mul_assoc, inv_mul_cancel_left]
  have e2 : a ^ 2 * b * a ^ 4 * b ^ 3 = a * (a * b * a ^ 4) * b ^ 3 := by
    rw [pow_two]
    simp only [mul_assoc]
  have p1 : b * b ^ 3 = b ^ 4 := (pow_succ' b 3).symm
  have p2 : b ^ 3 * b = b ^ 4 := (pow_succ b 3).symm
  rw [e1, e2, h1, h2]
  simp only [mul_assoc]
  rw [p1, ← mul_assoc (b ^ 3) b, p2]

/-- A braid with any number of strands, read in the braid group of Artin's presentation. -/
def toArtinSigma (x : Σ n, BraidGroup n) : Σ n, Braid.BraidGroup n :=
  ⟨x.1, artinEquiv x.1 x.2⟩

/-- Exchanging the two factors of a product is a Markov move. -/
theorem MarkovMove.mul_comm {n : ℕ} (α β : BraidGroup n) : MarkovMove ⟨n, α * β⟩ ⟨n, β * α⟩ := by
  have h := MarkovMove.conj β (α * β)
  rwa [show β * (α * β) * β⁻¹ = β * α by group] at h

/-- The positive stabilisation `b ↦ b σ_{n+1}` is a Markov move. -/
theorem MarkovMove.stab_pos {n : ℕ} (b : BraidGroup (n + 1)) :
    MarkovMove ⟨n + 1, b⟩ ⟨n + 2, addStrand n b * sigma (n := n + 2) (Fin.last n)⟩ := by
  simpa using MarkovMove.stab b 1

/-- The negative stabilisation `b ↦ b σ_{n+1}⁻¹` is a Markov move. -/
theorem MarkovMove.stab_neg {n : ℕ} (b : BraidGroup (n + 1)) :
    MarkovMove ⟨n + 1, b⟩ ⟨n + 2, addStrand n b * (sigma (n := n + 2) (Fin.last n))⁻¹⟩ := by
  simpa using MarkovMove.stab b (-1)

/-- The reverse of a Markov move is a Markov move. -/
theorem MarkovMove.symm {x y : Σ n, BraidGroup n} (h : MarkovMove x y) : MarkovMove y x := by
  cases h with
  | conj a b =>
    have h := MarkovMove.conj a⁻¹ (a * b * a⁻¹)
    rwa [show a⁻¹ * (a * b * a⁻¹) * a⁻¹⁻¹ = b by group] at h
  | stab b ε => exact MarkovMove.destab b ε
  | destab b ε => exact MarkovMove.stab b ε

/-- The three kinds of Markov moves, in a form that can be taken apart without dependent
elimination. -/
theorem MarkovMove.cases_eq {x y : Σ n, BraidGroup n} (h : MarkovMove x y) :
    (∃ (n : ℕ) (a b : BraidGroup n), x = ⟨n, b⟩ ∧ y = ⟨n, a * b * a⁻¹⟩) ∨
    (∃ (n : ℕ) (b : BraidGroup (n + 1)) (ε : ℤˣ), x = ⟨n + 1, b⟩ ∧
      y = ⟨n + 2, addStrand n b * sigma (n := n + 2) (Fin.last n) ^ (ε : ℤ)⟩) ∨
    (∃ (n : ℕ) (b : BraidGroup (n + 1)) (ε : ℤˣ),
      x = ⟨n + 2, addStrand n b * sigma (n := n + 2) (Fin.last n) ^ (ε : ℤ)⟩ ∧ y = ⟨n + 1, b⟩) := by
  cases h with
  | conj a b => exact Or.inl ⟨_, a, b, rfl, rfl⟩
  | stab b ε => exact Or.inr (Or.inl ⟨_, b, ε, rfl, rfl⟩)
  | destab b ε => exact Or.inr (Or.inr ⟨_, b, ε, rfl, rfl⟩)

/-- A Markov move keeps the number of strands, or raises it by one, or lowers it by one. -/
theorem MarkovMove.fst {x y : Σ n, BraidGroup n} (h : MarkovMove x y) :
    y.1 = x.1 ∨ y.1 = x.1 + 1 ∨ y.1 + 1 = x.1 := by
  cases h with
  | conj a b => exact Or.inl rfl
  | stab b ε => exact Or.inr (Or.inl rfl)
  | destab b ε => exact Or.inr (Or.inr rfl)

/-- Between two braids with the same number of strands the Markov moves are the conjugations. -/
theorem markovMove_same_iff {n : ℕ} (β β' : BraidGroup n) :
    MarkovMove ⟨n, β⟩ ⟨n, β'⟩ ↔ ∃ a : BraidGroup n, β' = a * β * a⁻¹ := by
  constructor
  · intro h
    rcases h.cases_eq with ⟨m, a, b, h1, h2⟩ | ⟨m, b, ε, h1, h2⟩ | ⟨m, b, ε, h1, h2⟩
    · obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 h1
      obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 h2
      exact ⟨a, by rw [eq_of_heq h2, eq_of_heq h1]⟩
    · have e1 := congrArg Sigma.fst h1
      have e2 := congrArg Sigma.fst h2
      simp only at e1 e2
      omega
    · have e1 := congrArg Sigma.fst h1
      have e2 := congrArg Sigma.fst h2
      simp only at e1 e2
      omega
  · rintro ⟨a, rfl⟩
    exact MarkovMove.conj a β

/-- The Markov moves from a braid `b` on `n + 1` strands to a braid on `n + 2` strands are the
two stabilisations `b σ_{n+1}` and `b σ_{n+1}⁻¹`. -/
theorem markovMove_succ_iff {n : ℕ} (b : BraidGroup (n + 1)) (c : BraidGroup (n + 2)) :
    MarkovMove ⟨n + 1, b⟩ ⟨n + 2, c⟩ ↔
      c = addStrand n b * sigma (n := n + 2) (Fin.last n) ∨
        c = addStrand n b * (sigma (n := n + 2) (Fin.last n))⁻¹ := by
  constructor
  · intro h
    rcases h.cases_eq with ⟨m, a, b', h1, h2⟩ | ⟨m, b', ε, h1, h2⟩ | ⟨m, b', ε, h1, h2⟩
    · have e1 := congrArg Sigma.fst h1
      have e2 := congrArg Sigma.fst h2
      simp only at e1 e2
      omega
    · have e1 := congrArg Sigma.fst h1
      simp only at e1
      obtain rfl : n = m := by omega
      obtain ⟨-, h1⟩ := Sigma.mk.inj_iff.1 h1
      obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 h2
      obtain rfl := eq_of_heq h1
      obtain rfl := eq_of_heq h2
      rcases Int.units_eq_one_or ε with rfl | rfl
      · left; simp
      · right; simp
    · have e1 := congrArg Sigma.fst h1
      have e2 := congrArg Sigma.fst h2
      simp only at e1 e2
      omega
  · rintro (rfl | rfl)
    · exact MarkovMove.stab_pos b
    · exact MarkovMove.stab_neg b

/-- The isomorphism `BraidGroup.artinEquiv` matches the Markov moves of the two braid groups of
the library. -/
theorem markovMove_iff_artin {x y : Σ n, BraidGroup n} :
    MarkovMove x y ↔ Braid.MarkovMove (toArtinSigma x) (toArtinSigma y) := by
  have hstab : ∀ {n : ℕ} (b : BraidGroup (n + 1)) (ε : ℤˣ),
      Braid.IsStabilisation (toArtinSigma ⟨n + 1, b⟩)
        (toArtinSigma ⟨n + 2, addStrand n b * sigma (n := n + 2) (Fin.last n) ^ (ε : ℤ)⟩) := by
    intro n b ε
    show Braid.IsStabilisation ⟨n + 1, artinEquiv (n + 1) b⟩
      ⟨n + 2, artinEquiv (n + 2) (addStrand n b * sigma (n := n + 2) (Fin.last n) ^ (ε : ℤ))⟩
    rw [Braid.isStabilisation_succ_iff, map_mul, artinEquiv_addStrand, map_zpow, artinEquiv_sigma]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · left
      simp
    · right
      simp
  have hback : ∀ {x y : Σ n, BraidGroup n},
      Braid.IsStabilisation (toArtinSigma x) (toArtinSigma y) → MarkovMove x y := by
    rintro ⟨n, b⟩ ⟨m, c⟩ h
    change Braid.IsStabilisation ⟨n, artinEquiv n b⟩ ⟨m, artinEquiv m c⟩ at h
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by
      have := h.fst_pos
      simp only at this
      omega⟩
    have h' := (Braid.isStabilisation_succ_iff (artinEquiv (k + 1) b) _).1 h
    rcases h' with h' | h'
    · obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h'
      have h3 : artinEquiv (k + 2) c =
          artinEquiv (k + 2) (addStrand k b * sigma (n := k + 2) (Fin.last k)) := by
        rw [eq_of_heq h2, map_mul, artinEquiv_addStrand, artinEquiv_sigma]
      rw [(artinEquiv (k + 2)).injective h3]
      exact MarkovMove.stab_pos b
    · obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h'
      have h3 : artinEquiv (k + 2) c =
          artinEquiv (k + 2) (addStrand k b * (sigma (n := k + 2) (Fin.last k))⁻¹) := by
        rw [eq_of_heq h2, map_mul, map_inv, artinEquiv_addStrand, artinEquiv_sigma]
      rw [(artinEquiv (k + 2)).injective h3]
      exact MarkovMove.stab_neg b
  constructor
  · intro h
    cases h with
    | @conj n a b =>
      refine Or.inl ⟨(artinEquiv n a)⁻¹, ?_⟩
      show (⟨n, artinEquiv n (a * b * a⁻¹)⟩ : Σ n, Braid.BraidGroup n) =
        ⟨n, ((artinEquiv n a)⁻¹)⁻¹ * artinEquiv n b * (artinEquiv n a)⁻¹⟩
      rw [inv_inv, map_mul, map_mul, map_inv]
    | stab b ε => exact Or.inr (Or.inl (hstab b ε))
    | destab b ε => exact Or.inr (Or.inr (hstab b ε))
  · rintro (h | h | h)
    · obtain ⟨n, b⟩ := x
      obtain ⟨m, c⟩ := y
      have hα : ∃ α : Braid.BraidGroup n, (⟨m, artinEquiv m c⟩ : Σ n, Braid.BraidGroup n) =
          ⟨n, α⁻¹ * artinEquiv n b * α⟩ := h
      obtain ⟨α, h⟩ := hα
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
      have h3 : artinEquiv m c =
          artinEquiv m (((artinEquiv m).symm α)⁻¹ * b * ((artinEquiv m).symm α)⁻¹⁻¹) := by
        rw [eq_of_heq h2]
        simp
      rw [(artinEquiv m).injective h3]
      exact MarkovMove.conj _ b
    · exact hback h
    · exact (hback h).symm

/-- Two braids are related by a finite sequence of Markov moves in the braid groups of the
Coxeter matrices of type `A` if and only if their images are Markov equivalent in the braid
groups of Artin's presentation. -/
theorem eqvGen_markovMove_iff_artin {x y : Σ n, BraidGroup n} :
    Relation.EqvGen MarkovMove x y ↔ Braid.MarkovEquiv (toArtinSigma x) (toArtinSigma y) := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => exact Braid.MarkovEquiv.of_move (markovMove_iff_artin.1 h)
    | refl _ => exact Braid.MarkovEquiv.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    have key : ∀ u v : Σ n, Braid.BraidGroup n, Braid.MarkovEquiv u v →
        ∀ x y : Σ n, BraidGroup n, toArtinSigma x = u → toArtinSigma y = v →
          Relation.EqvGen MarkovMove x y := by
      intro u v huv
      induction huv with
      | rel u v h =>
        rintro x y rfl rfl
        exact Relation.EqvGen.rel _ _ (markovMove_iff_artin.2 h)
      | refl u =>
        rintro ⟨n, b⟩ ⟨m, c⟩ rfl h2
        change (⟨m, artinEquiv m c⟩ : Σ n, Braid.BraidGroup n) = ⟨n, artinEquiv n b⟩ at h2
        obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 h2
        rw [(artinEquiv m).injective (eq_of_heq h3)]
        exact Relation.EqvGen.refl _
      | symm u v _ ih => exact fun x y hx hy => Relation.EqvGen.symm _ _ (ih y x hy hx)
      | trans u v w _ _ ih₁ ih₂ =>
        intro x y hx hy
        exact Relation.EqvGen.trans _ ⟨v.1, (artinEquiv v.1).symm v.2⟩ _
          (ih₁ x _ hx (by simp [toArtinSigma])) (ih₂ _ y (by simp [toArtinSigma]) hy)
    exact key _ _ h x y rfl rfl

/-- The exponent sum plus the number of strands of a stabilised braid. -/
theorem toAdd_exponentSum_stab_add {n : ℕ} (b : BraidGroup (n + 1)) (ε : ℤˣ) :
    (Multiplicative.toAdd (exponentSum (n + 2)
      (addStrand n b * sigma (n := n + 2) (Fin.last n) ^ (ε : ℤ))) + ((n + 2 : ℕ) : ℤ)) % 2 =
      (Multiplicative.toAdd (exponentSum (n + 1) b) + ((n + 1 : ℕ) : ℤ)) % 2 := by
  rw [map_mul, exponentSum_addStrand, toAdd_mul, toAdd_exponentSum_sigma_zpow]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · push_cast
    omega
  · push_cast
    omega

/-- A Markov move does not change the parity of the exponent sum plus the number of strands. -/
theorem MarkovMove.exponentSum_add_fst_emod_two {x y : Σ n, BraidGroup n} (h : MarkovMove x y) :
    (Multiplicative.toAdd (exponentSum x.1 x.2) + (x.1 : ℤ)) % 2 =
      (Multiplicative.toAdd (exponentSum y.1 y.2) + (y.1 : ℤ)) % 2 := by
  cases h with
  | conj a b =>
    have hc : exponentSum _ (a * b * a⁻¹) = exponentSum _ b := by
      rw [map_mul, map_mul, map_inv, _root_.mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
    show _ = (Multiplicative.toAdd (exponentSum _ (a * b * a⁻¹)) + _) % 2
    rw [hc]
  | stab b ε => exact (toAdd_exponentSum_stab_add b ε).symm
  | destab b ε => exact toAdd_exponentSum_stab_add b ε

/-- The parity of the exponent sum plus the number of strands is the same for two braids related
by a finite sequence of Markov moves. -/
theorem exponentSum_add_fst_emod_two_of_eqvGen_markovMove {x y : Σ n, BraidGroup n}
    (h : Relation.EqvGen MarkovMove x y) :
    (Multiplicative.toAdd (exponentSum x.1 x.2) + (x.1 : ℤ)) % 2 =
      (Multiplicative.toAdd (exponentSum y.1 y.2) + (y.1 : ℤ)) % 2 := by
  induction h with
  | rel _ _ h => exact h.exponentSum_add_fst_emod_two
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end BraidGroup
