import Canon.GroupTheory.LowerCentralQuotient
import Canon.Lemmas.Braid.GammaGroup.LowerCentral
import Canon.Lemmas.GroupTheory.LieClass
import Canon.Lemmas.GroupTheory.LieClassUnique
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Tests for the nilpotent quotients of a group and the class map of a free group

`Γ_{k+1}/Γ_{k+2}` is central, is the kernel of the projection to
`G ⧸ Γ_{k+1}`, is everything for `k = 0`, and for a free group on two letters contains their
commutator, which is not trivial, and not a letter.  The canonical isomorphism with the free Lie
ring is unique in every degree; it exists in degree one for every free group and in degree two
for two letters, with the values `x ↦ x` and `⁅x, y⁆ ↦ ⁅x, y⁆`.
-/

namespace Group.LowerCentralQuotient.Sanity

open scoped commutatorElement

variable {G K L : Type*} [Group G] [Group K] [Group L]

/-- The term `Γ_{k+1}` of a group, in Mathlib's numbering. -/
abbrev term (G : Type*) [Group G] (k : ℕ) : Subgroup G :=
  (⊤ : Subgroup G).lowerCentralSeries k

/-- The piece is central in the quotient by the next term. -/
theorem piece_le_center (k : ℕ) :
    lowerCentralPiece G k ≤ Subgroup.center (G ⧸ term G (k + 1)) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro y
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  have h : ⁅x, y⁆ ∈ term G (k + 1) :=
    Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y)
  have h' : (QuotientGroup.mk ⁅x, y⁆ : G ⧸ term G (k + 1)) = 1 := (QuotientGroup.eq_one_iff _).2 h
  exact ((commutatorElement_eq_one_iff_mul_comm (g₁ := (QuotientGroup.mk x : G ⧸ term G (k + 1)))
    (g₂ := QuotientGroup.mk y)).1 h').symm

/-- The piece is an abelian group. -/
theorem piece_comm (k : ℕ) (a b : lowerCentralPiece G k) : a * b = b * a :=
  Subtype.ext (Subgroup.mem_center_iff.1 (piece_le_center k b.2) a.1)

/-- The piece is the kernel of the projection `G ⧸ Γ_{k+2} → G ⧸ Γ_{k+1}`. -/
theorem mk_mem_piece_iff (k : ℕ) (x : G) :
    (QuotientGroup.mk x : G ⧸ term G (k + 1)) ∈ lowerCentralPiece G k ↔ x ∈ term G k := by
  constructor
  · rintro ⟨y, hy, e⟩
    have h := Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) (Nat.le_succ k)
      (QuotientGroup.eq.1 e)
    simpa using Subgroup.mul_mem _ hy h
  · exact fun h => ⟨x, h, rfl⟩

/-- For `k = 0` the piece is the whole abelianisation. -/
theorem piece_zero : lowerCentralPiece G 0 = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  exact (mk_mem_piece_iff 0 x).2 trivial

/-- A commutative group has trivial pieces above the first. -/
theorem piece_one_of_comm (h : ∀ a b : G, a * b = b * a) : lowerCentralPiece G 1 = ⊥ := by
  have h1 : term G 1 = ⊥ := by
    rw [eq_bot_iff]
    exact Subgroup.commutator_le.2 fun a _ b _ =>
      Subgroup.mem_bot.2 (commutatorElement_eq_one_iff_mul_comm.2 (h a b))
  rw [eq_bot_iff]
  rintro _ ⟨x, hx, rfl⟩
  rw [show (⊤ : Subgroup G).lowerCentralSeries 1 = term G 1 from rfl, h1] at hx
  exact Subgroup.mem_bot.2 (by rw [Subgroup.mem_bot.1 hx, map_one])

/-- The free group on two letters. -/
abbrev F2 : Type := FreeGroup (Fin 2)

/-- The basic commutator of the two letters. -/
def comm01 : F2 := ⁅(FreeGroup.of 0 : F2), (FreeGroup.of 1 : F2)⁆

/-- A generator of a free group is not in `Γ_2`. -/
theorem of_notMem_term_one {X : Type*} (x : X) : FreeGroup.of x ∉ term (FreeGroup X) 1 :=
    fun h => by
  have h1 := (FreeGroup.leadsIn_lieClass (K := ℚ) 1 h).1
  have h2 : FreeGroup.LeadsIn ℚ X 1 (FreeGroup.of x) 0 :=
    ⟨GradedCompletion.degreeGE_antitone _ (Nat.le_succ _) h1, Submodule.zero_mem _, by
      rw [map_zero, GradedCompletion.mem_degreeGE.mp h1 1 (Nat.lt_succ_self _)]⟩
  exact FreeLieAlgebra.of_ne_zero x
    ((FreeGroup.leadsIn_of (R := ℚ) x).lieClass_eq.symm.trans h2.lieClass_eq)

/-- No power of the basic commutator other than the trivial one lies in `Γ_3`. -/
theorem zpow_comm01_notMem {n : ℤ} (hn : n ≠ 0) : comm01 ^ n ∉ term F2 2 := fun h => by
  have h1 := (FreeGroup.leadsIn_lieClass (K := ℚ) 2 h).1
  have h0 : FreeGroup.LeadsIn ℚ (Fin 2) 2 (comm01 ^ n) 0 :=
    ⟨GradedCompletion.degreeGE_antitone _ (Nat.le_succ _) h1, Submodule.zero_mem _, by
      rw [map_zero, GradedCompletion.mem_degreeGE.mp h1 2 (Nat.lt_succ_self _)]⟩
  have hc : FreeGroup.LeadsIn ℚ (Fin 2) 2 comm01
      ⁅FreeLieAlgebra.of ℚ (0 : Fin 2), FreeLieAlgebra.of ℚ (1 : Fin 2)⁆ := by
    have h2 := (FreeGroup.leadsIn_of (R := ℚ) (0 : Fin 2)).commutator
      (FreeGroup.leadsIn_of (R := ℚ) (1 : Fin 2))
    rw [show 1 + 1 = 2 from rfl] at h2
    rw [comm01, commutatorElement_def]
    exact h2
  have hp : ∀ m : ℕ, FreeGroup.LeadsIn ℚ (Fin 2) 2 (comm01 ^ m)
      (m • ⁅FreeLieAlgebra.of ℚ (0 : Fin 2), FreeLieAlgebra.of ℚ (1 : Fin 2)⁆) := by
    intro m
    induction m with
    | zero => simpa using FreeGroup.leadsIn_one (R := ℚ) (X := Fin 2) 2
    | succ m ih =>
      rw [pow_succ, succ_nsmul]
      exact ih.mul Nat.two_pos hc
  have hz : FreeGroup.LeadsIn ℚ (Fin 2) 2 (comm01 ^ n)
      (n • ⁅FreeLieAlgebra.of ℚ (0 : Fin 2), FreeLieAlgebra.of ℚ (1 : Fin 2)⁆) := by
    rcases n with m | m
    · rw [Int.ofNat_eq_natCast, zpow_natCast, natCast_zsmul]
      exact hp m
    · rw [zpow_negSucc, negSucc_zsmul]
      exact (hp (m + 1)).inv Nat.two_pos
  have e := hz.lieClass_eq.symm.trans h0.lieClass_eq
  rw [← Int.cast_smul_eq_zsmul ℚ, smul_eq_zero] at e
  rcases e with e | e
  · exact hn (by exact_mod_cast e)
  · exact FreeLieAlgebra.lie_of_of_ne_zero (R := ℚ) (by decide) e

/-- The commutator of the two letters is a nontrivial element of the second piece, which does not
contain the class of a letter. -/
theorem piece_free :
    (QuotientGroup.mk ⁅(FreeGroup.of 0 : FreeGroup (Fin 2)), FreeGroup.of 1⁆ :
        FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2) ∈
        lowerCentralPiece (FreeGroup (Fin 2)) 1 ∧
      (QuotientGroup.mk ⁅(FreeGroup.of 0 : FreeGroup (Fin 2)), FreeGroup.of 1⁆ :
        FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2) ≠ 1 ∧
      (QuotientGroup.mk (FreeGroup.of 0) :
        FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2) ∉
        lowerCentralPiece (FreeGroup (Fin 2)) 1 := by
  have hm : comm01 ∈ term F2 1 := by
    rw [comm01]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  refine ⟨(mk_mem_piece_iff 1 comm01).2 hm, ?_, ?_⟩
  · intro e
    have := zpow_comm01_notMem one_ne_zero
    rw [zpow_one] at this
    exact this ((QuotientGroup.eq_one_iff _).1 e)
  · exact fun e => of_notMem_term_one 0 ((mk_mem_piece_iff 1 _).1 e)

/-! ### The canonical isomorphism -/

variable {X : Type*}

/-- An iterated commutator of `k + 1` basis elements lies in `Γ_{k+1}`. -/
theorem monomial_mem (b : FreeGroupBasis X G) (k : ℕ) :
    ∀ m : FreeMagma X, m.length = k + 1 → b.commutatorMonomial m ∈ term G k :=
  b.commutatorMonomial_mem k

/-- Generation: modulo `Γ_{k+2}`, the group `Γ_{k+1}` of a free group is generated by iterated
commutators of `k + 1` basis elements. -/
theorem piece_le_closure (b : FreeGroupBasis X G) : ∀ k : ℕ,
    lowerCentralPiece G k ≤ Subgroup.closure
      {y | ∃ m : FreeMagma X, m.length = k + 1 ∧ y = QuotientGroup.mk (b.commutatorMonomial m)} :=
  b.lowerCentralPiece_le_closure

/-- At most one additive map has the defining property. -/
theorem isLieClassEquiv_unique (b : FreeGroupBasis X G) (k : ℕ)
    {Φ Ψ : Additive (lowerCentralPiece G k) ≃+ FreeLieAlgebra.gradedPart ℤ X (k + 1)}
    (hΦ : b.IsLieClassEquiv k Φ) (hΨ : b.IsLieClassEquiv k Ψ) : Φ = Ψ :=
  hΦ.eq hΨ

/-- The change of coefficients from `ℤ` to `ℚ` on free Lie algebras. -/
noncomputable def toRat : FreeLieAlgebra ℤ X →ₗ⁅ℤ⁆ FreeLieAlgebra ℚ X :=
  FreeLieAlgebra.lift ℤ (FreeLieAlgebra.of ℚ)

/-- The change of coefficients sends each monomial to the same monomial. -/
theorem toRat_monomial (m : FreeMagma X) :
    toRat (FreeLieAlgebra.monomial ℤ X m) = FreeLieAlgebra.monomial ℚ X m := by
  induction m with
  | ih1 i => exact FreeLieAlgebra.lift_of_apply _ i
  | ih2 u v hu hv =>
    change toRat ⁅FreeLieAlgebra.monomial ℤ X u, FreeLieAlgebra.monomial ℤ X v⁆ =
      ⁅FreeLieAlgebra.monomial ℚ X u, FreeLieAlgebra.monomial ℚ X v⁆
    rw [LieHom.map_lie, hu, hv]

/-- An iterated commutator leads with the iterated bracket. -/
theorem leadsIn_monomial (m : FreeMagma X) :
    FreeGroup.LeadsIn ℚ X m.length ((FreeGroupBasis.ofFreeGroup X).commutatorMonomial m)
      (FreeLieAlgebra.monomial ℚ X m) := by
  induction m with
  | ih1 i =>
    change FreeGroup.LeadsIn ℚ X 1 (FreeGroupBasis.ofFreeGroup X i) (FreeLieAlgebra.of ℚ i)
    rw [FreeGroupBasis.ofFreeGroup_apply]
    exact FreeGroup.leadsIn_of i
  | ih2 u v hu hv =>
    change FreeGroup.LeadsIn ℚ X (u.length + v.length) ⁅_, _⁆ ⁅_, _⁆
    rw [commutatorElement_def]
    exact hu.commutator hv

/-- Over `ℚ` the canonical isomorphism is the class in the free Lie algebra that is read off from
the Magnus expansion. -/
theorem isLieClassEquiv_eq_lieClass (k : ℕ)
    {Φ : Additive (lowerCentralPiece (FreeGroup X) k) ≃+ FreeLieAlgebra.gradedPart ℤ X (k + 1)}
    (hΦ : (FreeGroupBasis.ofFreeGroup X).IsLieClassEquiv k Φ) {x : FreeGroup X}
    (hx : x ∈ term (FreeGroup X) k) :
    toRat (Φ (Additive.ofMul ⟨QuotientGroup.mk x, (mk_mem_piece_iff k x).2 hx⟩) :
        FreeLieAlgebra ℤ X) = FreeGroup.lieClass ℚ (k + 1) x := by
  have hP : ∀ y : FreeGroup X ⧸ term (FreeGroup X) (k + 1), (∃ m : FreeMagma X,
      m.length = k + 1 ∧
        y = QuotientGroup.mk ((FreeGroupBasis.ofFreeGroup X).commutatorMonomial m)) →
      y ∈ lowerCentralPiece (FreeGroup X) k := by
    rintro _ ⟨m, hm, rfl⟩
    exact (mk_mem_piece_iff k _).2 (monomial_mem _ k m hm)
  have hdiff : ∀ {a c : FreeGroup X}, a ∈ term (FreeGroup X) k → c ∈ term (FreeGroup X) k →
      (QuotientGroup.mk a : FreeGroup X ⧸ term (FreeGroup X) (k + 1)) = QuotientGroup.mk c →
      FreeGroup.lieClass ℚ (k + 1) a = FreeGroup.lieClass ℚ (k + 1) c := by
    intro a c ha hc e
    have hd : a⁻¹ * c ∈ term (FreeGroup X) (k + 1) := QuotientGroup.eq.1 e
    have h1 := FreeGroup.leadsIn_lieClass (K := ℚ) (k + 1) hd
    have h0 : FreeGroup.LeadsIn ℚ X (k + 1) (a⁻¹ * c) 0 :=
      ⟨GradedCompletion.degreeGE_antitone _ (Nat.le_succ _) h1.1, Submodule.zero_mem _, by
        rw [map_zero, GradedCompletion.mem_degreeGE.mp h1.1 (k + 1) (Nat.lt_succ_self _)]⟩
    have h2 := (FreeGroup.leadsIn_lieClass (K := ℚ) k ha).mul (Nat.succ_pos k) h0
    rw [mul_inv_cancel_left, add_zero] at h2
    exact h2.lieClass_eq.symm
  suffices h : ∀ (z : FreeGroup X ⧸ term (FreeGroup X) (k + 1))
      (hz : z ∈ lowerCentralPiece (FreeGroup X) k), ∀ a ∈ term (FreeGroup X) k,
      QuotientGroup.mk a = z →
      toRat (Φ (Additive.ofMul ⟨z, hz⟩) : FreeLieAlgebra ℤ X) =
        FreeGroup.lieClass ℚ (k + 1) a from h _ _ x hx rfl
  intro z hz
  have hz' := piece_le_closure (FreeGroupBasis.ofFreeGroup X) k hz
  induction hz' using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨m, hm, rfl⟩ := hy
    intro a ha e
    rw [hΦ m ⟨_, hz⟩ hm rfl, toRat_monomial, hdiff ha (monomial_mem _ k m hm) e]
    have := (leadsIn_monomial m).lieClass_eq
    rw [hm] at this
    exact this.symm
  | one =>
    intro a ha e
    rw [hdiff ha (Subgroup.one_mem _) (e.trans (QuotientGroup.mk_one _).symm),
      (FreeGroup.leadsIn_one (R := ℚ) (k + 1)).lieClass_eq]
    change toRat ((Φ 0 : FreeLieAlgebra.gradedPart ℤ X (k + 1)) : FreeLieAlgebra ℤ X) = 0
    rw [map_zero, ZeroMemClass.coe_zero, map_zero]
  | mul u v hu hv ihu ihv =>
    have huP := (Subgroup.closure_le _).2 hP hu
    have hvP := (Subgroup.closure_le _).2 hP hv
    obtain ⟨p, hp, ep⟩ := huP
    obtain ⟨q, hq, eq⟩ := hvP
    intro a ha e
    rw [hdiff ha (Subgroup.mul_mem _ hp hq)
        (e.trans (congrArg₂ (· * ·) ep eq).symm),
      ((FreeGroup.leadsIn_lieClass k hp).mul (Nat.succ_pos k)
        (FreeGroup.leadsIn_lieClass k hq)).lieClass_eq,
      ← ihu ⟨p, hp, ep⟩ p hp ep, ← ihv ⟨q, hq, eq⟩ q hq eq]
    change toRat ((Φ (Additive.ofMul ⟨u, p, hp, ep⟩ + Additive.ofMul ⟨v, q, hq, eq⟩) :
      FreeLieAlgebra.gradedPart ℤ X (k + 1)) : FreeLieAlgebra ℤ X) = _
    rw [map_add, Submodule.coe_add, map_add]
  | inv u hu ihu =>
    have huP := (Subgroup.closure_le _).2 hP hu
    obtain ⟨p, hp, ep⟩ := huP
    intro a ha e
    rw [hdiff ha (Subgroup.inv_mem _ hp) (e.trans (congrArg (·⁻¹) ep).symm),
      ((FreeGroup.leadsIn_lieClass k hp).inv (Nat.succ_pos k)).lieClass_eq,
      ← ihu ⟨p, hp, ep⟩ p hp ep]
    change toRat ((Φ (-Additive.ofMul ⟨u, p, hp, ep⟩) :
      FreeLieAlgebra.gradedPart ℤ X (k + 1)) : FreeLieAlgebra ℤ X) = _
    rw [map_neg, Submodule.coe_neg, map_neg]

/-- A bracketing pattern of length one is a generator. -/
theorem eq_of_length_one (m : FreeMagma X) (hm : m.length = 1) : ∃ i, m = FreeMagma.of i := by
  cases m with
  | of i => exact ⟨i, rfl⟩
  | mul u v =>
    have h : u.length + v.length = 1 := hm
    have := FreeMagma.length_pos u
    have := FreeMagma.length_pos v
    omega

/-- In degree one the isomorphism exists for every free group, and a letter goes to the
generator. -/
theorem exists_isLieClassEquiv_zero :
    ∃ Φ, (FreeGroupBasis.ofFreeGroup X).IsLieClassEquiv 0 Φ := by
  classical
  let P := FreeLieAlgebra.gradedPart ℤ X (0 + 1)
  let gen : X → P := fun i => ⟨FreeLieAlgebra.of ℤ i, FreeLieAlgebra.of_mem_gradedPart_one i⟩
  have hgen : LinearIndependent ℤ gen :=
    LinearIndependent.of_comp P.subtype FreeLieAlgebra.linearIndependent_of
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range gen) := by
    rintro ⟨y, hy⟩ -
    have hy' : y ∈ Submodule.span ℤ (Set.range (FreeLieAlgebra.of ℤ : X → _)) :=
      FreeLieAlgebra.gradedPart_one (R := ℤ) (X := X) ▸ hy
    have e : Submodule.map P.subtype (Submodule.span ℤ (Set.range gen)) =
        Submodule.span ℤ (Set.range (FreeLieAlgebra.of ℤ : X → _)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← e] at hy'
    obtain ⟨z, hz, hzy⟩ := hy'
    rwa [show (⟨y, hy⟩ : P) = z from Subtype.ext hzy.symm]
  let B := Module.Basis.mk hgen hspan
  let F := FreeGroup X
  -- to the Lie algebra
  let f : F →* Multiplicative P := FreeGroup.lift fun i => Multiplicative.ofAdd (gen i)
  have hf : term F (0 + 1) ≤ f.ker := by
    refine Subgroup.commutator_le.2 fun a _ c _ => ?_
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)
  let f' : F ⧸ term F (0 + 1) →* Multiplicative P := QuotientGroup.lift _ f hf
  let fwd : Additive (lowerCentralPiece F 0) →+ P :=
    (f'.comp (lowerCentralPiece F 0).subtype).toAdditiveLeft
  -- from the Lie algebra
  let cls : X → lowerCentralPiece F 0 := fun i =>
    ⟨QuotientGroup.mk (FreeGroup.of i), (mk_mem_piece_iff 0 _).2 (Subgroup.mem_top _)⟩
  letI : AddCommGroup (Additive (lowerCentralPiece F 0)) :=
    { (inferInstance : AddGroup (Additive (lowerCentralPiece F 0))) with
      add_comm := fun a c => piece_comm 0 a c }
  let bwd : P →+ Additive (lowerCentralPiece F 0) :=
    (B.constr ℕ fun i => Additive.ofMul (cls i)).toAddMonoidHom
  have hfb : ∀ y, fwd (bwd y) = y := by
    suffices h : (fwd.comp bwd).toIntLinearMap = LinearMap.id from
      fun y => congrArg (fun L => L y) h
    refine B.ext fun i => ?_
    have e : bwd (B i) = Additive.ofMul (cls i) := B.constr_basis ℕ _ i
    change fwd (bwd (B i)) = B i
    rw [e, Module.Basis.mk_apply]
    change Multiplicative.toAdd (f (FreeGroup.of i)) = gen i
    rw [FreeGroup.lift_apply_of]
    rfl
  have hbf : ∀ (w : F),
      bwd (fwd (Additive.ofMul ⟨QuotientGroup.mk w, (mk_mem_piece_iff 0 w).2 trivial⟩)) =
        Additive.ofMul ⟨QuotientGroup.mk w, (mk_mem_piece_iff 0 w).2 trivial⟩ := by
    intro w
    have hmul : ∀ a c : F, Additive.ofMul (⟨QuotientGroup.mk (a * c),
        (mk_mem_piece_iff 0 _).2 trivial⟩ : lowerCentralPiece F 0) =
        Additive.ofMul ⟨QuotientGroup.mk a, (mk_mem_piece_iff 0 a).2 trivial⟩ +
          Additive.ofMul ⟨QuotientGroup.mk c, (mk_mem_piece_iff 0 c).2 trivial⟩ := fun a c => rfl
    induction w using FreeGroup.induction_on with
    | C1 =>
      change bwd (fwd 0) = 0
      rw [map_zero, map_zero]
    | of i =>
      have e : fwd (Additive.ofMul (cls i)) = B i := by
        rw [Module.Basis.mk_apply]
        change Multiplicative.toAdd (f (FreeGroup.of i)) = gen i
        rw [FreeGroup.lift_apply_of]
        rfl
      change bwd (fwd (Additive.ofMul (cls i))) = Additive.ofMul (cls i)
      rw [e]
      exact B.constr_basis ℕ _ i
    | inv_of i ih =>
      change bwd (fwd (-Additive.ofMul (cls i))) = -Additive.ofMul (cls i)
      rw [map_neg, map_neg]
      exact congrArg Neg.neg ih
    | mul a c ha hc => rw [hmul, map_add, map_add, ha, hc]
  refine ⟨AddEquiv.ofBijective fwd ⟨?_, fun y => ⟨bwd y, hfb y⟩⟩, ?_⟩
  · refine Function.LeftInverse.injective (g := bwd) fun y => ?_
    obtain ⟨z, hz⟩ := y
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective z
    exact hbf w
  · intro m y hm hy
    obtain ⟨i, rfl⟩ := eq_of_length_one m hm
    obtain ⟨z, hz⟩ := y
    obtain rfl : z = QuotientGroup.mk (FreeGroupBasis.ofFreeGroup X i) := hy
    change ((Multiplicative.toAdd (f (FreeGroupBasis.ofFreeGroup X i)) : P) :
      FreeLieAlgebra ℤ X) = FreeLieAlgebra.of ℤ i
    rw [FreeGroupBasis.ofFreeGroup_apply, FreeGroup.lift_apply_of]
    rfl

/-- In degree two, for two letters, the isomorphism exists, and it sends the commutator of the
letters to their bracket, which is not zero. -/
theorem exists_isLieClassEquiv_one :
    ∃ Φ, (FreeGroupBasis.ofFreeGroup (Fin 2)).IsLieClassEquiv 1 Φ ∧
      ∀ y : lowerCentralPiece (FreeGroup (Fin 2)) 1,
        (y : FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries (1 + 1)) =
            QuotientGroup.mk ⁅(FreeGroup.of 0 : FreeGroup (Fin 2)), FreeGroup.of 1⁆ →
          (Φ (Additive.ofMul y) : FreeLieAlgebra ℤ (Fin 2)) =
            ⁅FreeLieAlgebra.of ℤ (0 : Fin 2), FreeLieAlgebra.of ℤ (1 : Fin 2)⁆ := by
  let P := FreeLieAlgebra.gradedPart ℤ (Fin 2) (1 + 1)
  set β : FreeLieAlgebra ℤ (Fin 2) :=
    ⁅FreeLieAlgebra.of ℤ (0 : Fin 2), FreeLieAlgebra.of ℤ (1 : Fin 2)⁆ with hβ
  have hβmem : β ∈ P := FreeLieAlgebra.lie_mem_gradedPart
    (FreeLieAlgebra.of_mem_gradedPart_one _) (FreeLieAlgebra.of_mem_gradedPart_one _)
  let c : Additive (lowerCentralPiece F2 1) :=
    Additive.ofMul ⟨QuotientGroup.mk comm01, piece_free.1⟩
  let fc : ℤ →+ Additive (lowerCentralPiece F2 1) := zmultiplesHom _ c
  let fp : ℤ →+ P := zmultiplesHom P ⟨β, hβmem⟩
  have hmon : ∀ i j : Fin 2, ∃ n : ℤ,
      (QuotientGroup.mk ⁅(FreeGroup.of i : F2), FreeGroup.of j⁆ : F2 ⧸ term F2 2) =
          (QuotientGroup.mk comm01) ^ n ∧
        (⁅FreeLieAlgebra.of ℤ i, FreeLieAlgebra.of ℤ j⁆ : FreeLieAlgebra ℤ (Fin 2)) = n • β := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨0, ((QuotientGroup.eq_one_iff _).2 (by simp)).trans (zpow_zero _).symm, by simp⟩
    · exact ⟨1, (zpow_one _).symm, (one_zsmul _).symm⟩
    · refine ⟨-1, ?_, ?_⟩
      · rw [zpow_neg_one, ← QuotientGroup.mk_inv, comm01, commutatorElement_inv]
        rfl
      · rw [neg_one_zsmul]
        exact (lie_skew _ _).symm
    · exact ⟨0, ((QuotientGroup.eq_one_iff _).2 (by simp)).trans (zpow_zero _).symm, by simp⟩
  have hval : ∀ n : ℤ, ((Additive.toMul (fc n) : lowerCentralPiece F2 1) : F2 ⧸ term F2 2) =
      (QuotientGroup.mk comm01) ^ n := fun n => rfl
  have hbij : Function.Bijective fc := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun n hn => ?_
      by_contra h
      refine zpow_comm01_notMem h ((QuotientGroup.eq_one_iff _).1 ?_)
      rw [QuotientGroup.mk_zpow, ← hval, hn]
      rfl
    · intro y
      obtain ⟨z, hz⟩ := y
      suffices h : ∃ n : ℤ, (QuotientGroup.mk comm01 : F2 ⧸ term F2 2) ^ n = z by
        obtain ⟨n, hn⟩ := h
        exact ⟨n, Subtype.ext ((hval n).trans hn)⟩
      refine (Subgroup.closure_le (Subgroup.zpowers (QuotientGroup.mk comm01))).2 ?_
        (piece_le_closure (FreeGroupBasis.ofFreeGroup (Fin 2)) 1 hz)
      rintro _ ⟨m, hm, rfl⟩
      obtain ⟨i, j, rfl⟩ := FreeMagma.eq_of_mul_of_of_length_eq_two hm
      obtain ⟨n, hn, -⟩ := hmon i j
      refine ⟨n, ?_⟩
      change _ = QuotientGroup.mk
        ⁅(FreeGroupBasis.ofFreeGroup (Fin 2)) i, (FreeGroupBasis.ofFreeGroup (Fin 2)) j⁆
      rw [FreeGroupBasis.ofFreeGroup_apply, FreeGroupBasis.ofFreeGroup_apply, hn]
  have hbijp : Function.Bijective fp := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun n hn => ?_
      have e : n • β = 0 := congrArg Subtype.val hn
      have e' := congrArg (toRat (X := Fin 2)) e
      rw [map_zsmul, map_zero, hβ, LieHom.map_lie] at e'
      rw [show toRat (FreeLieAlgebra.of ℤ (0 : Fin 2)) = FreeLieAlgebra.of ℚ 0 from
          toRat_monomial (FreeMagma.of 0),
        show toRat (FreeLieAlgebra.of ℤ (1 : Fin 2)) = FreeLieAlgebra.of ℚ 1 from
          toRat_monomial (FreeMagma.of 1), ← Int.cast_smul_eq_zsmul ℚ, smul_eq_zero] at e'
      rcases e' with e' | e'
      · exact_mod_cast e'
      · exact absurd e' (FreeLieAlgebra.lie_of_of_ne_zero (by decide))
    · intro y
      suffices h : ∃ n : ℤ, n • β = (y : FreeLieAlgebra ℤ (Fin 2)) by
        obtain ⟨n, hn⟩ := h
        exact ⟨n, Subtype.ext hn⟩
      refine Submodule.mem_span_singleton.1 ((Submodule.span_le.2 ?_) y.2)
      rintro _ ⟨m, hm, rfl⟩
      obtain ⟨i, j, rfl⟩ := FreeMagma.eq_of_mul_of_of_length_eq_two hm
      obtain ⟨n, -, hn⟩ := hmon i j
      exact Submodule.mem_span_singleton.2 ⟨n, hn.symm⟩
  let Φ := (AddEquiv.ofBijective fc hbij).symm.trans (AddEquiv.ofBijective fp hbijp)
  have hΦ : ∀ n : ℤ, (Φ (fc n) : FreeLieAlgebra ℤ (Fin 2)) = n • β := by
    intro n
    have e : (AddEquiv.ofBijective fc hbij).symm (fc n) = n :=
      (AddEquiv.ofBijective fc hbij).symm_apply_apply n
    change ((fp ((AddEquiv.ofBijective fc hbij).symm (fc n)) : P) : FreeLieAlgebra ℤ (Fin 2)) = _
    rw [e]
    rfl
  refine ⟨Φ, ?_, ?_⟩
  · intro m y hm hy
    obtain ⟨i, j, rfl⟩ := FreeMagma.eq_of_mul_of_of_length_eq_two hm
    obtain ⟨n, hn, hn'⟩ := hmon i j
    have ey : Additive.ofMul y = fc n := Subtype.ext (by
      refine Eq.trans ?_ (hval n).symm
      rw [← hn]
      refine hy.trans ?_
      change QuotientGroup.mk
        ⁅(FreeGroupBasis.ofFreeGroup (Fin 2)) i, (FreeGroupBasis.ofFreeGroup (Fin 2)) j⁆ = _
      rw [FreeGroupBasis.ofFreeGroup_apply, FreeGroupBasis.ofFreeGroup_apply])
    rw [ey, hΦ]
    exact hn'.symm
  · intro y hy
    have e : Additive.ofMul y = fc 1 :=
      (Subtype.ext hy : Additive.ofMul y = c).trans (one_zsmul c).symm
    rw [e, hΦ, one_zsmul]

/-- The isomorphism of degree one for two letters. -/
theorem exists_isLieClassEquiv_zero_fin_two :
    ∃ Φ, (FreeGroupBasis.ofFreeGroup (Fin 2)).IsLieClassEquiv 0 Φ :=
  exists_isLieClassEquiv_zero

/-- The opposite of the isomorphism is not one. -/
theorem not_isLieClassEquiv_neg [Nonempty X]
    {Φ : Additive (lowerCentralPiece (FreeGroup X) 0) ≃+ FreeLieAlgebra.gradedPart ℤ X (0 + 1)}
    (hΦ : (FreeGroupBasis.ofFreeGroup X).IsLieClassEquiv 0 Φ) :
    ¬(FreeGroupBasis.ofFreeGroup X).IsLieClassEquiv 0
      (Φ.trans (AddEquiv.neg _)) := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty X›
  let y : lowerCentralPiece (FreeGroup X) 0 :=
    ⟨QuotientGroup.mk ((FreeGroupBasis.ofFreeGroup X).commutatorMonomial (FreeMagma.of i)),
      (mk_mem_piece_iff 0 _).2 (Subgroup.mem_top _)⟩
  have h1 := hΦ (FreeMagma.of i) y rfl rfl
  have h2 := h (FreeMagma.of i) y rfl rfl
  change -(Φ (Additive.ofMul y) : FreeLieAlgebra ℤ X) = _ at h2
  rw [h1] at h2
  have h3 := congrArg (toRat (X := X)) h2
  rw [map_neg, toRat_monomial] at h3
  exact FreeLieAlgebra.of_ne_zero (R := ℚ) i
    ((smul_eq_zero.1 (show (2 : ℚ) • FreeLieAlgebra.monomial ℚ X (FreeMagma.of i) = 0 by
      rw [two_smul]; nth_rewrite 1 [← h3]; exact neg_add_cancel _)).resolve_left two_ne_zero)

end Group.LowerCentralQuotient.Sanity
