import Canon.Geometry.Manifold.Instances.Stiefel

open Matrix ContinuousMap

namespace HomotopyClassesWidening

/-- The class in `[pt, G]` of the constant map at `g`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Friedl, Algebraic topology I-VI, Lemma 121.4.
Catalogue: ht-con-group-structure-on-x-so-n-and-x-u-n. -/
def constClass (G : Type*) [TopologicalSpace G] (g : G) : HomotopyClasses Unit G :=
  Quotient.mk (homotopicSetoid Unit G) (ContinuousMap.const Unit g)

/-- A group with an element `k ≠ 1` with `k * k = 1` is not isomorphic to `ℤ`: `ℤ` has no
element of order `2`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Friedl, Algebraic topology I-VI, Lemma 121.4.
Catalogue: ht-con-group-structure-on-x-so-n-and-x-u-n. -/
theorem isEmpty_mulEquiv_of_involution {K : Type*} [Group K] (k : K) (hk : k ≠ 1)
    (hk2 : k * k = 1) : IsEmpty (Multiplicative ℤ ≃* K) := by
  refine ⟨fun e => ?_⟩
  have h2 : e.symm k * e.symm k = 1 := by rw [← map_mul, hk2, map_one]
  have h1 : e.symm k ≠ 1 := fun h => hk (by simpa using congrArg e h)
  have h3 := congrArg Multiplicative.toAdd h2
  rw [toAdd_mul, toAdd_one] at h3
  exact h1 (by rw [← toAdd_eq_zero]; omega)

/-- A trivial group is not isomorphic to `ℤ`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Friedl, Algebraic topology I-VI, Lemma 121.4.
Catalogue: ht-con-group-structure-on-x-so-n-and-x-u-n. -/
theorem isEmpty_mulEquiv_of_subsingleton {K : Type*} [Group K] [Subsingleton K] :
    IsEmpty (Multiplicative ℤ ≃* K) := by
  refine ⟨fun e => ?_⟩
  have h : Multiplicative.ofAdd (1 : ℤ) = 1 := e.injective (Subsingleton.elim _ _)
  have h' := congrArg Multiplicative.toAdd h
  simp at h'

/-- The usual standing assumption refuted at the witness, for `SO(n)`: no `n` makes `ℤ`
isomorphic, as a group, to `SO(n)`. For `n ≤ 1` the group `SO(n)` is trivial; for `n ≥ 2` the
rotation `diag(-1, -1, 1, …, 1)` has order `2`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Friedl, Algebraic topology I-VI, Lemma 121.4.
Catalogue: ht-con-group-structure-on-x-so-n-and-x-u-n. -/
theorem isEmpty_mulEquiv_specialOrthogonalGroup (n : ℕ) :
    IsEmpty (Multiplicative ℤ ≃* specialOrthogonalGroup (Fin n) ℝ) := by
  match n with
  | 0 =>
    have : Subsingleton (specialOrthogonalGroup (Fin 0) ℝ) :=
      ⟨fun a b => Subtype.ext (Matrix.ext fun i => i.elim0)⟩
    exact isEmpty_mulEquiv_of_subsingleton
  | 1 =>
    have : Subsingleton (specialOrthogonalGroup (Fin 1) ℝ) := by
      have key : ∀ a : specialOrthogonalGroup (Fin 1) ℝ, a = 1 := fun a => by
        have hdet : (a : Matrix (Fin 1) (Fin 1) ℝ).det = 1 :=
          (mem_specialOrthogonalGroup_iff.1 a.2).2
        rw [det_unique] at hdet
        refine Subtype.ext (Matrix.ext fun i j => ?_)
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        simpa using hdet
      exact ⟨fun a b => (key a).trans (key b).symm⟩
    exact isEmpty_mulEquiv_of_subsingleton
  | m + 2 =>
    let d : Fin (m + 2) → ℝ := fun i => if (i : ℕ) < 2 then -1 else 1
    have hd : ∀ i, d i * d i = 1 := fun i => by
      simp only [d]
      split_ifs <;> norm_num
    have hmem : diagonal d ∈ specialOrthogonalGroup (Fin (m + 2)) ℝ := by
      refine mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
      · rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
        exact congrArg diagonal (funext hd)
      · rw [det_diagonal, Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp [d, Fin.val_succ]
    refine isEmpty_mulEquiv_of_involution ⟨diagonal d, hmem⟩ (fun h => ?_) ?_
    · have h00 := congrArg (fun A : specialOrthogonalGroup (Fin (m + 2)) ℝ =>
        (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) 0 0) h
      simp [d] at h00
      norm_num at h00
    · refine Subtype.ext ?_
      change diagonal d * diagonal d = 1
      rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext hd)

/-- The usual standing assumption refuted at the witness, for `U(n)`: no `n` makes `ℤ`
isomorphic, as a group, to `U(n)`. `U(0)` is trivial; for `n ≥ 1` the matrix `-1` has order `2`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Friedl, Algebraic topology I-VI, Lemma 121.4.
Catalogue: ht-con-group-structure-on-x-so-n-and-x-u-n. -/
theorem isEmpty_mulEquiv_unitaryGroup (n : ℕ) :
    IsEmpty (Multiplicative ℤ ≃* unitaryGroup (Fin n) ℂ) := by
  match n with
  | 0 =>
    have : Subsingleton (unitaryGroup (Fin 0) ℂ) :=
      ⟨fun a b => Subtype.ext (Matrix.ext fun i => i.elim0)⟩
    exact isEmpty_mulEquiv_of_subsingleton
  | m + 1 =>
    have hmem : (-1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ∈ unitaryGroup (Fin (m + 1)) ℂ := by
      rw [mem_unitaryGroup_iff]
      simp
    refine isEmpty_mulEquiv_of_involution ⟨-1, hmem⟩ (fun h => ?_) ?_
    · have h00 := congrArg (fun A : unitaryGroup (Fin (m + 1)) ℂ =>
        (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) 0 0) h
      simp at h00
      norm_num at h00
    · refine Subtype.ext ?_
      change (-1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) * -1 = 1
      simp

/-- The declaration at the witness `G = Multiplicative ℤ` (discrete), `X = pt`, which the usual
assumption excludes: `ℤ` is isomorphic to no `SO(n)` and to no `U(n)`; and in the group `[pt, ℤ]`
the product of the classes of constant maps is the class of the product, and the classes of the
constants at `0` and at `1` differ, so the group is not trivial.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Friedl, Algebraic topology I-VI, Lemma 121.4.
Catalogue: ht-con-group-structure-on-x-so-n-and-x-u-n. -/
theorem int_wider :
    (∀ n, IsEmpty (Multiplicative ℤ ≃* specialOrthogonalGroup (Fin n) ℝ)) ∧
      (∀ n, IsEmpty (Multiplicative ℤ ≃* unitaryGroup (Fin n) ℂ)) ∧
      (∀ a b : Multiplicative ℤ,
        constClass (Multiplicative ℤ) (a * b) =
          constClass (Multiplicative ℤ) a * constClass (Multiplicative ℤ) b) ∧
      constClass (Multiplicative ℤ) (Multiplicative.ofAdd 0) ≠
        constClass (Multiplicative ℤ) (Multiplicative.ofAdd 1) := by
  refine ⟨isEmpty_mulEquiv_specialOrthogonalGroup, isEmpty_mulEquiv_unitaryGroup,
    fun _ _ => rfl, fun h => ?_⟩
  obtain ⟨F⟩ := Quotient.exact h
  have hc : Continuous fun t : unitInterval => F (t, ()) := by fun_prop
  have := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  have h' := congrArg Multiplicative.toAdd this
  simp at h'

/-- `[X, SO(n)]` and `[X, U(n)]` each carry some group structure (`Nonempty (Group _)`; the product
is not named).
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Friedl, Algebraic topology I-VI, Lemma 121.4.
Catalogue: ht-con-group-structure-on-x-so-n-and-x-u-n. -/
theorem printed_case (X : Type*) [TopologicalSpace X] (n : ℕ) :
    Nonempty (Group (HomotopyClasses X (specialOrthogonalGroup (Fin n) ℝ))) ∧
      Nonempty (Group (HomotopyClasses X (unitaryGroup (Fin n) ℂ))) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩

end HomotopyClassesWidening
