/-
The presented elliptic braid group is the braid group of the closed torus.
-/
import Canon.Lemmas.BraidGroup.PuncturedTorus.Filling
import Canon.Lemmas.BraidGroup.PuncturedTorus.Generation
import Canon.Lemmas.BraidGroup.PuncturedTorus.Loops

/-!
# The presentation of the braid group of the closed torus

The homomorphism from the presented elliptic braid group to the fundamental group of the unordered
configurations of the closed torus is bijective: the standard loops generate the fundamental group,
and the monodromy of the elementary moves is a homomorphism in the other direction.
-/

open EllipticBraid EllipticBraidRelations

namespace PuncturedTorusBraid

variable {n m : ℕ}

/-- A relation of the presented group, as an equation in it. -/
theorem mk_eq_of_mem_relators {a b : FreeGroup (Generator n)}
    (h : TorusBraidGroup.rel a b ∈ TorusBraidGroup.relators n) :
    PresentedGroup.mk (TorusBraidGroup.relators n) a = PresentedGroup.mk _ b := by
  have := PresentedGroup.one_of_mem h
  rwa [TorusBraidGroup.rel, map_mul, map_inv, mul_inv_eq_one] at this

/-- The exchanges of the presented group, numbered from the last point. -/
def presentedT (m : ℕ) (i : Fin m) : TorusBraidGroup (m + 1) :=
  TorusBraidGroup.T ⟨m - 1 - i, by omega⟩

/-- Numbered from the last point once more they are the generators. -/
theorem fromLast_presentedT (i : Fin (m + 1 - 1)) :
    fromLast (presentedT m) i = TorusBraidGroup.T i := by
  rw [fromLast_of_lt _ (by omega), presentedT]
  exact congrArg TorusBraidGroup.T (Fin.ext (by simp only; omega))

/-- The loops of the presented group from those of the first point. -/
theorem loopGen_presentedT (j : Fin (m + 1)) :
    loopGen (fromLast (presentedT m)) (TorusBraidGroup.X 0) j = TorusBraidGroup.X j ∧
      loopGen (fromLast (presentedT m)) (TorusBraidGroup.Y 0) j = TorusBraidGroup.Y j := by
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    have hX := mk_eq_of_mem_relators (n := m + 1) (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨⟨j, by omega⟩, ⟨j, by omega⟩, ⟨j + 1, hj⟩, rfl, rfl, Or.inl rfl⟩)
    have hY := mk_eq_of_mem_relators (n := m + 1) (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨⟨j, by omega⟩, ⟨j, by omega⟩, ⟨j + 1, hj⟩, rfl, rfl, Or.inr rfl⟩)
    simp only [map_mul] at hX hY
    have e := fromLast_presentedT (m := m) ⟨j, by omega⟩
    obtain ⟨h1, h2⟩ := ih (by omega)
    simp only at e h1 h2 ⊢
    rw [loopGen_succ, loopGen_succ, h1, h2, e]
    exact ⟨hX, hY⟩

/-- The generators of the presented group satisfy the relations of the standard generators. -/
theorem genRel_presentedT (m : ℕ) :
    GenRel (presentedT m) (TorusBraidGroup.X 0) (TorusBraidGroup.Y 0) := by
  have hcomm : ∀ (i : Fin m), (i : ℕ) + 1 < m →
      Commute (presentedT m i) (TorusBraidGroup.X 0) ∧
        Commute (presentedT m i) (TorusBraidGroup.Y 0) := fun i h => by
    have hne : ((0 : Fin (m + 1)) : ℕ) ≠ m - 1 - i ∧ ((0 : Fin (m + 1)) : ℕ) ≠ m - 1 - i + 1 := by
      simp only [Fin.val_zero]; omega
    have hX := mk_eq_of_mem_relators (n := m + 1) (Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨⟨m - 1 - i, by omega⟩, 0, hne.1, hne.2, Or.inl rfl⟩)
    have hY := mk_eq_of_mem_relators (n := m + 1) (Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨⟨m - 1 - i, by omega⟩, 0, hne.1, hne.2, Or.inr rfl⟩)
    simp only [map_mul] at hX hY
    exact ⟨hX, hY⟩
  -- the exchange of the first two points and the loops of the second one
  have hlast : ∀ i : Fin m, (i : ℕ) + 1 = m →
      presentedT m i * TorusBraidGroup.X 0 * presentedT m i =
          TorusBraidGroup.X ⟨1, Nat.succ_lt_succ i.pos⟩ ∧
        presentedT m i * TorusBraidGroup.Y 0 * presentedT m i =
          TorusBraidGroup.Y ⟨1, Nat.succ_lt_succ i.pos⟩ := fun i hi => by
    have h0 : ((0 : Fin (m + 1)) : ℕ) = m - 1 - i := by simp only [Fin.val_zero]; omega
    have h1 : 1 = m - 1 - (i : ℕ) + 1 := by omega
    have hX := mk_eq_of_mem_relators (n := m + 1) (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨⟨m - 1 - i, by omega⟩, 0, ⟨1, Nat.succ_lt_succ i.pos⟩, h0, h1, Or.inl rfl⟩)
    have hY := mk_eq_of_mem_relators (n := m + 1) (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨⟨m - 1 - i, by omega⟩, 0, ⟨1, Nat.succ_lt_succ i.pos⟩, h0, h1, Or.inr rfl⟩)
    simp only [map_mul] at hX hY
    exact ⟨hX, hY⟩
  refine ⟨⟨fun i j h => ?_, fun i j h => ?_⟩, fun i h => (hcomm i h).1, fun i h => (hcomm i h).2,
    fun i h => ?_, fun i h => ?_, fun i h => ?_⟩
  · have e := mk_eq_of_mem_relators (n := m + 1) (Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨⟨m - 1 - j, by omega⟩, ⟨m - 1 - i, by omega⟩, by simp only; omega, rfl⟩)
    simp only [map_mul] at e
    exact e.symm
  · have e := mk_eq_of_mem_relators (n := m + 1) (Or.inr <| Or.inr <|
      Or.inl ⟨⟨m - 1 - j, by omega⟩, ⟨m - 1 - i, by omega⟩, by simp only; omega, rfl⟩)
    simp only [map_mul] at e
    exact e.symm
  · have e := mk_eq_of_mem_relators (n := m + 1)
      (Or.inl ⟨0, ⟨1, Nat.succ_lt_succ i.pos⟩, rfl⟩)
    simp only [map_mul] at e
    rw [(hlast i h).1, mul_assoc (TorusBraidGroup.X 0), mul_assoc (TorusBraidGroup.X 0),
      (hlast i h).1]
    exact e.symm
  · have e := mk_eq_of_mem_relators (n := m + 1)
      (Or.inr <| Or.inl ⟨0, ⟨1, Nat.succ_lt_succ i.pos⟩, rfl⟩)
    simp only [map_mul] at e
    rw [(hlast i h).2, mul_assoc (TorusBraidGroup.Y 0), mul_assoc (TorusBraidGroup.Y 0),
      (hlast i h).2]
    exact e.symm
  · have e := mk_eq_of_mem_relators (n := m + 1)
      (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨⟨m - 1 - i, by omega⟩, 0, ⟨1, Nat.succ_lt_succ i.pos⟩, by simp only; omega, rfl, rfl, rfl⟩)
    simp only [map_mul, map_pow] at e
    replace e : TorusBraidGroup.X 0 * TorusBraidGroup.Y ⟨1, Nat.succ_lt_succ i.pos⟩ =
      TorusBraidGroup.Y ⟨1, Nat.succ_lt_succ i.pos⟩ * TorusBraidGroup.X 0 * presentedT m i ^ 2 := e
    rw [(hlast i h).2, ← mul_inv_eq_iff_eq_mul.2 e, ← (hlast i h).2]
    group

/-- In the presented group the commutator of the loops of the first point is its loop around the
others. -/
theorem commutator_presented (m : ℕ) :
    (TorusBraidGroup.X 0)⁻¹ * TorusBraidGroup.Y 0 * TorusBraidGroup.X 0 * (TorusBraidGroup.Y 0)⁻¹ =
      pointLoop (fromLast (presentedT m)) m := by
  refine (genRel_presentedT m).commute_loopProd_iff.1 ?_
  have e := mk_eq_of_mem_relators (n := m + 1)
    (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨0, rfl⟩)
  simp only [map_mul, map_list_prod, List.map_ofFn, Function.comp_def] at e
  have hprod : ∀ l (hl : l ≤ m + 1), loopProd (fromLast (presentedT m)) (TorusBraidGroup.Y 0) l =
      (List.ofFn fun j : Fin l => TorusBraidGroup.Y (n := m + 1) (j.castLE hl)).prod := fun l => by
    induction l with
    | zero => simp
    | succ l ih =>
      intro hl
      rw [loopProd_succ, ih (by omega), (loopGen_presentedT ⟨l, by omega⟩).2, List.ofFn_succ',
        List.concat_eq_append, List.prod_append]
      simp
      rfl
  rw [hprod (m + 1) le_rfl]
  exact e

/-- **The elliptic braid group of the closed torus.** The presented group is the fundamental group
of the unordered configurations of points of the torus, the generators being the standard loops
numbered from the last point. -/
theorem exists_torusBraidGroup_mulEquiv (m : ℕ) :
    ∃ e : TorusBraidGroup (m + 1) ≃* PuncturedTorusBraidGroup False (m + 1),
      (∀ i, e (TorusBraidGroup.T i) = exchange False i.rev) ∧
      ∀ j, e (TorusBraidGroup.X j) = horizontalLoop False j.rev ∧
        e (TorusBraidGroup.Y j) = verticalLoop False j.rev := by
  obtain ⟨ρ, hT, hXY⟩ := exists_torusBraidGroup_hom_loops m
  obtain ⟨φ, fT, fX, fY⟩ := (genRel_presentedT m).exists_torusBraidHom (hole := False)
    fun _ => commutator_presented m
  let S := (φ.comp ρ).eqLocus (MonoidHom.id (TorusBraidGroup (m + 1)))
  have h0 : (0 : Fin (m + 1)).rev = Fin.last m := rfl
  have hTS : ∀ i, TorusBraidGroup.T i ∈ S := fun i => by
    show φ (ρ _) = _
    rw [hT, fT]
    exact congrArg TorusBraidGroup.T (Fin.ext (by simp only; omega))
  have hXS : TorusBraidGroup.X 0 ∈ S := by
    show φ (ρ _) = _
    rw [(hXY 0).1, h0, fX]
    rfl
  have hYS : TorusBraidGroup.Y 0 ∈ S := by
    show φ (ρ _) = _
    rw [(hXY 0).2, h0, fY]
    rfl
  have hS : ∀ k, fromLast (presentedT m) k ∈ S := fun k => by
    by_cases hk : k < m
    · exact (fromLast_presentedT (m := m) ⟨k, hk⟩).symm ▸ hTS _
    · rw [fromLast, dif_neg hk]
      exact one_mem S
  have hgen : ∀ z ∈ S, ∀ k, loopGen (fromLast (presentedT m)) z k ∈ S := fun z hz k => by
    induction k with
    | zero => exact hz
    | succ k ih => exact mul_mem (mul_mem (hS k) ih) (hS k)
  have hleft : ∀ g, φ (ρ g) = g := fun g =>
    PresentedGroup.generated_by _ S (by
      rintro (j | j | i)
      · exact (congrArg (· ∈ S) (loopGen_presentedT j).1).mp (hgen _ hXS j)
      · exact (congrArg (· ∈ S) (loopGen_presentedT j).2).mp (hgen _ hYS j)
      · exact hTS i) g
  have hsurj : Function.Surjective ρ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_standard_generators m,
      Subgroup.closure_le]
    rintro _ (⟨i, rfl⟩ | rfl | rfl)
    · exact ⟨TorusBraidGroup.T i.rev, (hT _).trans (congrArg _ (Fin.ext (by simp; omega)))⟩
    · exact ⟨TorusBraidGroup.X 0, (hXY 0).1⟩
    · exact ⟨TorusBraidGroup.Y 0, (hXY 0).2⟩
  exact ⟨MulEquiv.ofBijective ρ ⟨Function.LeftInverse.injective hleft, hsurj⟩,
    fun i => (hT i).trans (congrArg _ (Fin.ext (by simp; omega))), hXY⟩

end PuncturedTorusBraid
