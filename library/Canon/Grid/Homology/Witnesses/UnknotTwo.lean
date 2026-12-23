/-
Grid homology of the grid diagram of the unknot of grid number two.
-/
import Canon.Grid.Homology
import Canon.Lemmas.Grid.BlockedBoundary
import Canon.Lemmas.Grid.UnknotTwo
import Canon.Lemmas.Homology.Subquotient

/-!
# Grid homology of the `2 × 2` diagram of the unknot

For the grid diagram `Grid.Diagram.unknotTwo`, over any commutative ring `k` and for any sign
function, the blocked differential sends a generator `U^m x` at the identity state to a signed
sum of generators at the transposition and kills the generators at the transposition.  With the
variable of column `0` set to zero (the hat version) this is a matching of basis vectors, and the
homology can be read off:

* `Grid.Diagram.unknotTwo_blockedHomology_hat`: it is free of rank one in bidegree `(0, 0)`;
* `Grid.Diagram.unknotTwo_blockedHomology_hat_subsingleton`: it vanishes in every other bidegree.

With both variables set to zero (the tilde version) the differential vanishes and the homology is
free of rank one in the bidegrees `(0, 0)` and `(-1, -1)`.  With no variable set to zero (the
minus version) the homology is free of rank one in each bidegree `(-2 j, -j)`, `j` a natural
number, and vanishes elsewhere: it is the polynomial ring in one variable of bidegree `(-2, -1)`.
-/

namespace Grid

namespace Diagram

/-- The blocked differential of `Grid.Diagram.unknotTwo` on a generator at the identity state. -/
theorem unknotTwo_blockedBoundary_one (k : Type*) [CommRing k] (S : EmptyRectB 2 → ℤˣ)
    (Z : Finset (Fin 2)) (m : Fin 2 → ℕ) :
    unknotTwo.blockedBoundary k S Z (Finsupp.single (1, m) 1) =
      (if 0 ∉ Z then Finsupp.single (Equiv.swap 0 1, m + Pi.single 0 1) (colSign k S 1 0 1)
        else 0) +
      (if 1 ∉ Z then Finsupp.single (Equiv.swap 0 1, m + Pi.single 1 1) (colSign k S 1 1 0)
        else 0) :=
  unknotTwo_linearCombination_one k S Z m

/-- The blocked differential of `Grid.Diagram.unknotTwo` kills the generators at the
transposition. -/
theorem unknotTwo_blockedBoundary_swap (k : Type*) [CommRing k] (S : EmptyRectB 2 → ℤˣ)
    (Z : Finset (Fin 2)) (m : Fin 2 → ℕ) :
    unknotTwo.blockedBoundary k S Z (Finsupp.single (Equiv.swap 0 1, m) 1) = 0 :=
  unknotTwo_linearCombination_swap k S Z m

/-- The bidegree of the generator `U^m x` of `Grid.Diagram.unknotTwo` at the identity state. -/
theorem unknotTwo_generatorDegree_one (m : Fin 2 → ℕ) :
    unknotTwo.generatorDegree (1, m) =
      (-1 - 2 * ((m 0 : ℤ) + m 1), fun _ => -1 - ((m 0 : ℚ) + m 1)) := by
  unfold generatorDegree
  simp only [unknotTwo_maslov_one, unknotTwo_alexander_one, unknotTwo_columns, Fin.sum_univ_two]

/-- The bidegree of the generator `U^m x` of `Grid.Diagram.unknotTwo` at the transposition. -/
theorem unknotTwo_generatorDegree_swap (m : Fin 2 → ℕ) :
    unknotTwo.generatorDegree (Equiv.swap 0 1, m) =
      (0 - 2 * ((m 0 : ℤ) + m 1), fun _ => 0 - ((m 0 : ℚ) + m 1)) := by
  unfold generatorDegree
  simp only [unknotTwo_maslov_swap, unknotTwo_alexander_swap, unknotTwo_columns,
    Fin.sum_univ_two]

section Hat

variable (k : Type*) [CommRing k] (S : EmptyRectB 2 → ℤˣ)

/-- The hat version of the complex of `Grid.Diagram.unknotTwo` is a matching of basis vectors:
its homology between any two sets `SA`, `SB` of generators is free on the generators of `SA` at
the transposition that are not `U_1` times a generator of `SB` at the identity state. -/
theorem unknotTwo_hat_matching (SA SB : Set (Equiv.Perm (Fin 2) × (Fin 2 → ℕ))) :
    Nonempty (cyclesModBoundaries (unknotTwo.blockedBoundary k S {0})
        (Finsupp.supported k k SA) (Finsupp.supported k k SB) ≃ₗ[k]
      ({g | g ∈ SA ∧ g ∉ {g : Equiv.Perm (Fin 2) × (Fin 2 → ℕ) | g.1 = 1} ∧
        ∀ g' ∈ SB, g' ∈ {g : Equiv.Perm (Fin 2) × (Fin 2 → ℕ) | g.1 = 1} →
          (Equiv.swap (0 : Fin 2) 1, g'.2 + Pi.single 1 1) ≠ g} →₀ k)) := by
  obtain ⟨u, hu⟩ := unknotTwo_linearCombination_hat_one k S
  exact nonempty_linearEquiv_of_unknotTwo_hat (unknotTwo.blockedBoundary k S {0}) u hu
    (unknotTwo_linearCombination_swap k S {0}) SA SB

/-- The hat grid homology of `Grid.Diagram.unknotTwo` is free of rank one in bidegree
`(0, 0)`, over any commutative ring and for any sign function. -/
theorem unknotTwo_blockedHomology_hat :
    Nonempty (unknotTwo.blockedHomology k S {0} 0 (fun _ => 0) ≃ₗ[k] k) := by
  obtain ⟨e⟩ := unknotTwo_hat_matching k S
    {g | (∀ i ∈ ({0} : Finset (Fin 2)), g.2 i = 0) ∧ unknotTwo.generatorDegree g = (0, fun _ => 0)}
    {g | (∀ i ∈ ({0} : Finset (Fin 2)), g.2 i = 0) ∧
      unknotTwo.generatorDegree g = (0 + 1, fun _ => 0)}
  have hu : Unique {g | g ∈ {g : Equiv.Perm (Fin 2) × (Fin 2 → ℕ) |
        (∀ i ∈ ({0} : Finset (Fin 2)), g.2 i = 0) ∧
          unknotTwo.generatorDegree g = (0, fun _ => 0)} ∧
      g ∉ {g : Equiv.Perm (Fin 2) × (Fin 2 → ℕ) | g.1 = 1} ∧
      ∀ g' ∈ {g : Equiv.Perm (Fin 2) × (Fin 2 → ℕ) |
        (∀ i ∈ ({0} : Finset (Fin 2)), g.2 i = 0) ∧
          unknotTwo.generatorDegree g = (0 + 1, fun _ => 0)},
        g' ∈ {g : Equiv.Perm (Fin 2) × (Fin 2 → ℕ) | g.1 = 1} →
          (Equiv.swap (0 : Fin 2) 1, g'.2 + Pi.single 1 1) ≠ g} := by
    refine ⟨⟨⟨(Equiv.swap 0 1, 0), ⟨fun _ _ => rfl, ?_⟩, by decide, ?_⟩⟩, ?_⟩
    · rw [unknotTwo_generatorDegree_swap]
      simp
    · rintro ⟨x, m⟩ - - h
      have := congrFun (congrArg Prod.snd h) 1
      simp at this
    · rintro ⟨⟨x, m⟩, ⟨hm, hdeg⟩, hx, -⟩
      have hx' : x = Equiv.swap 0 1 := (perm_fin_two x).resolve_left hx
      subst hx'
      rw [unknotTwo_generatorDegree_swap] at hdeg
      have h0 : (0 : ℤ) - 2 * ((m 0 : ℤ) + m 1) = 0 := congrArg Prod.fst hdeg
      have hm0 : m 0 = 0 := by omega
      have hm1 : m 1 = 0 := by omega
      refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
      fin_cases i
      · exact hm0
      · exact hm1
  exact ⟨e.trans (Finsupp.uniqueLinearEquiv k k default)⟩

/-- The hat grid homology of `Grid.Diagram.unknotTwo` vanishes in every bidegree other than
`(0, 0)`, over any commutative ring and for any sign function. -/
theorem unknotTwo_blockedHomology_hat_subsingleton (d : ℤ) (s : unknotTwo.Component → ℚ)
    (h : (d, s) ≠ (0, fun _ => 0)) : Subsingleton (unknotTwo.blockedHomology k S {0} d s) := by
  obtain ⟨e⟩ := unknotTwo_hat_matching k S
    {g | (∀ i ∈ ({0} : Finset (Fin 2)), g.2 i = 0) ∧ unknotTwo.generatorDegree g = (d, s)}
    {g | (∀ i ∈ ({0} : Finset (Fin 2)), g.2 i = 0) ∧ unknotTwo.generatorDegree g = (d + 1, s)}
  have hu : IsEmpty {g | g ∈ {g : Equiv.Perm (Fin 2) × (Fin 2 → ℕ) |
        (∀ i ∈ ({0} : Finset (Fin 2)), g.2 i = 0) ∧ unknotTwo.generatorDegree g = (d, s)} ∧
      g ∉ {g : Equiv.Perm (Fin 2) × (Fin 2 → ℕ) | g.1 = 1} ∧
      ∀ g' ∈ {g : Equiv.Perm (Fin 2) × (Fin 2 → ℕ) |
        (∀ i ∈ ({0} : Finset (Fin 2)), g.2 i = 0) ∧ unknotTwo.generatorDegree g = (d + 1, s)},
        g' ∈ {g : Equiv.Perm (Fin 2) × (Fin 2 → ℕ) | g.1 = 1} →
          (Equiv.swap (0 : Fin 2) 1, g'.2 + Pi.single 1 1) ≠ g} := by
    refine ⟨?_⟩
    rintro ⟨⟨x, m⟩, ⟨hm, hdeg⟩, hx, hne⟩
    have hx' : x = Equiv.swap 0 1 := (perm_fin_two x).resolve_left hx
    subst hx'
    have hm0 : m 0 = 0 := hm 0 (Finset.mem_singleton_self 0)
    rw [unknotTwo_generatorDegree_swap, hm0] at hdeg
    obtain ⟨hd', hs'⟩ := Prod.mk.inj hdeg
    rcases Nat.eq_zero_or_pos (m 1) with hm1 | hm1
    · apply h
      rw [← hd', ← hs', hm1]
      simp
    · obtain ⟨j, hj⟩ : ∃ j, m 1 = j + 1 := ⟨m 1 - 1, by omega⟩
      refine hne (1, ![0, j]) ⟨?_, ?_⟩ rfl ?_
      · intro i hi
        rw [Finset.mem_singleton] at hi
        subst hi
        rfl
      · rw [unknotTwo_generatorDegree_one, ← hd', ← hs', hj]
        refine Prod.ext ?_ (funext fun c => ?_)
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          push_cast
          ring
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          push_cast
          ring
      · refine Prod.ext rfl (funext fun i => ?_)
        fin_cases i
        · simp [hm0]
        · simp [hj]
  exact e.toEquiv.subsingleton

end Hat

section Tilde

variable (k : Type*) [CommRing k] (S : EmptyRectB 2 → ℤˣ)

/-- With both variables set to zero, the differential of `Grid.Diagram.unknotTwo` vanishes: each
of the four rectangles contains an `O` or an `X`. -/
theorem unknotTwo_blockedBoundary_univ : unknotTwo.blockedBoundary k S Finset.univ = 0 := by
  apply Finsupp.lhom_ext'
  rintro ⟨x, m⟩
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rcases perm_fin_two x with rfl | rfl
  · rw [unknotTwo_blockedBoundary_one, if_neg (by simp), if_neg (by simp), add_zero]
  · exact unknotTwo_blockedBoundary_swap k S Finset.univ m

/-- The tilde grid homology of `Grid.Diagram.unknotTwo` in a bidegree is the free module on the
grid states of that bidegree: the differential vanishes. -/
theorem unknotTwo_blockedHomology_tilde (d : ℤ) (s : unknotTwo.Component → ℚ) :
    Nonempty (unknotTwo.blockedHomology k S Finset.univ d s ≃ₗ[k]
      ({g : Equiv.Perm (Fin 2) × (Fin 2 → ℕ) |
        (∀ i ∈ (Finset.univ : Finset (Fin 2)), g.2 i = 0) ∧
          unknotTwo.generatorDegree g = (d, s)} →₀ k)) := by
  have h0 : ∀ v, unknotTwo.blockedBoundary k S Finset.univ v = 0 := fun v => by
    rw [unknotTwo_blockedBoundary_univ]
    rfl
  obtain ⟨e⟩ := Finsupp.nonempty_subquotient_linearEquiv_of_matching
    (unknotTwo.blockedBoundary k S Finset.univ) (∅ : Set (Equiv.Perm (Fin 2) × (Fin 2 → ℕ)))
    id (fun _ => (1 : kˣ)) (Set.injOn_empty _) (fun g hg => absurd hg (Set.notMem_empty g))
    (fun g _ => h0 _)
    {g | (∀ i ∈ (Finset.univ : Finset (Fin 2)), g.2 i = 0) ∧
      unknotTwo.generatorDegree g = (d, s)}
    {g | (∀ i ∈ (Finset.univ : Finset (Fin 2)), g.2 i = 0) ∧
      unknotTwo.generatorDegree g = (d + 1, s)}
    (Cyc := LinearMap.ker (unknotTwo.blockedBoundary k S Finset.univ) ⊓
      unknotTwo.gradedPiece k Finset.univ d s)
    (Bd := (unknotTwo.gradedPiece k Finset.univ (d + 1) s).map
      (unknotTwo.blockedBoundary k S Finset.univ))
    (fun w => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩)
    (fun w => Submodule.mem_map)
  refine ⟨e.trans (Finsupp.domLCongr (Equiv.subtypeEquivRight fun g => ?_))⟩
  simp

/-- The tilde grid homology of `Grid.Diagram.unknotTwo` is free of rank one in bidegree
`(0, 0)`, on the class of the transposition. -/
theorem unknotTwo_blockedHomology_tilde_zero :
    Nonempty (unknotTwo.blockedHomology k S Finset.univ 0 (fun _ => 0) ≃ₗ[k] k) := by
  obtain ⟨e⟩ := unknotTwo_blockedHomology_tilde k S 0 (fun _ => 0)
  have hu : Unique {g : Equiv.Perm (Fin 2) × (Fin 2 → ℕ) |
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), g.2 i = 0) ∧
        unknotTwo.generatorDegree g = (0, fun _ => 0)} := by
    refine ⟨⟨⟨(Equiv.swap 0 1, 0), fun _ _ => rfl, ?_⟩⟩, ?_⟩
    · rw [unknotTwo_generatorDegree_swap]
      simp
    · rintro ⟨⟨x, m⟩, hm, hdeg⟩
      have hm0 : m = 0 := funext fun i => hm i (Finset.mem_univ i)
      subst hm0
      rcases perm_fin_two x with rfl | rfl
      · rw [unknotTwo_generatorDegree_one] at hdeg
        have := congrArg Prod.fst hdeg
        simp at this
      · rfl
  exact ⟨e.trans (Finsupp.uniqueLinearEquiv k k default)⟩

/-- The tilde grid homology of `Grid.Diagram.unknotTwo` is free of rank one in bidegree
`(-1, -1)`, on the class of the identity state. -/
theorem unknotTwo_blockedHomology_tilde_negOne :
    Nonempty (unknotTwo.blockedHomology k S Finset.univ (-1) (fun _ => -1) ≃ₗ[k] k) := by
  obtain ⟨e⟩ := unknotTwo_blockedHomology_tilde k S (-1) (fun _ => -1)
  have hu : Unique {g : Equiv.Perm (Fin 2) × (Fin 2 → ℕ) |
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), g.2 i = 0) ∧
        unknotTwo.generatorDegree g = (-1, fun _ => -1)} := by
    refine ⟨⟨⟨(1, 0), fun _ _ => rfl, ?_⟩⟩, ?_⟩
    · rw [unknotTwo_generatorDegree_one]
      simp
    · rintro ⟨⟨x, m⟩, hm, hdeg⟩
      have hm0 : m = 0 := funext fun i => hm i (Finset.mem_univ i)
      subst hm0
      rcases perm_fin_two x with rfl | rfl
      · rfl
      · rw [unknotTwo_generatorDegree_swap] at hdeg
        have := congrArg Prod.fst hdeg
        simp at this
  exact ⟨e.trans (Finsupp.uniqueLinearEquiv k k default)⟩

/-- The tilde grid homology of `Grid.Diagram.unknotTwo` vanishes outside the bidegrees `(0, 0)`
and `(-1, -1)`. -/
theorem unknotTwo_blockedHomology_tilde_subsingleton (d : ℤ) (s : unknotTwo.Component → ℚ)
    (h0 : (d, s) ≠ (0, fun _ => 0)) (h1 : (d, s) ≠ (-1, fun _ => -1)) :
    Subsingleton (unknotTwo.blockedHomology k S Finset.univ d s) := by
  obtain ⟨e⟩ := unknotTwo_blockedHomology_tilde k S d s
  have hu : IsEmpty {g : Equiv.Perm (Fin 2) × (Fin 2 → ℕ) |
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), g.2 i = 0) ∧
        unknotTwo.generatorDegree g = (d, s)} := by
    refine ⟨?_⟩
    rintro ⟨⟨x, m⟩, hm, hdeg⟩
    have hm0 : m = 0 := funext fun i => hm i (Finset.mem_univ i)
    subst hm0
    rcases perm_fin_two x with rfl | rfl
    · rw [unknotTwo_generatorDegree_one] at hdeg
      apply h1
      rw [← hdeg]
      refine Prod.ext ?_ (funext fun c => ?_) <;> simp
    · rw [unknotTwo_generatorDegree_swap] at hdeg
      apply h0
      rw [← hdeg]
      refine Prod.ext ?_ (funext fun c => ?_) <;> simp
  exact e.toEquiv.subsingleton

end Tilde

section Minus

variable (k : Type*) [CommRing k] (S : EmptyRectB 2 → ℤˣ)

/-- With no variable set to zero, the differential of `Grid.Diagram.unknotTwo` sends the
generator `U^m x` at the identity state to `c₀ U_0 U^m y + c₁ U_1 U^m y`, with a sign `c₀`. -/
theorem unknotTwo_blockedBoundary_empty_one :
    ∃ c₀ c₁ : k, c₀ * c₀ = 1 ∧ ∀ m : Fin 2 → ℕ,
      unknotTwo.blockedBoundary k S ∅ (Finsupp.single (1, m) 1) =
        Finsupp.single (Equiv.swap 0 1, m + Pi.single 0 1) c₀ +
          Finsupp.single (Equiv.swap 0 1, m + Pi.single 1 1) c₁ := by
  have he : EmptyAt (1 : Equiv.Perm (Fin 2)) 0 1 := by
    unfold EmptyAt
    decide
  refine ⟨colSign k S 1 0 1, colSign k S 1 1 0, colSign_mul_self k S 1 0 1 (by decide) he,
    fun m => ?_⟩
  rw [unknotTwo_blockedBoundary_one, if_pos (by simp), if_pos (by simp)]

/-- The minus grid homology of `Grid.Diagram.unknotTwo` is free of rank one in the bidegree
`(-2 j, -j)`, for every natural number `j`, over any commutative ring and for any sign
function. -/
theorem unknotTwo_blockedHomology_minus (j : ℕ) :
    Nonempty (unknotTwo.blockedHomology k S ∅ (-2 * (j : ℤ)) (fun _ => -(j : ℚ)) ≃ₗ[k] k) := by
  obtain ⟨c₀, c₁, h₀, hd1⟩ := unknotTwo_blockedBoundary_empty_one k S
  refine nonempty_linearEquiv_of_unknotTwo_minus (unknotTwo.blockedBoundary k S ∅) c₀ c₁ h₀ hd1
    (unknotTwo_blockedBoundary_swap k S ∅) j
    {g | (∀ i ∈ (∅ : Finset (Fin 2)), g.2 i = 0) ∧
      unknotTwo.generatorDegree g = (-2 * (j : ℤ), fun _ => -(j : ℚ))}
    {g | (∀ i ∈ (∅ : Finset (Fin 2)), g.2 i = 0) ∧
      unknotTwo.generatorDegree g = (-2 * (j : ℤ) + 1, fun _ => -(j : ℚ))} ?_ ?_
  · rintro ⟨x, m⟩
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, hdeg⟩
      rcases perm_fin_two x with rfl | rfl
      · rw [unknotTwo_generatorDegree_one] at hdeg
        have h0 : -1 - 2 * ((m 0 : ℤ) + m 1) = -2 * (j : ℤ) := congrArg Prod.fst hdeg
        omega
      · rw [unknotTwo_generatorDegree_swap] at hdeg
        have h0 : (0 : ℤ) - 2 * ((m 0 : ℤ) + m 1) = -2 * (j : ℤ) := congrArg Prod.fst hdeg
        exact ⟨rfl, by omega⟩
    · rintro ⟨hx, hm⟩
      subst hx
      refine ⟨fun i hi => absurd hi (Finset.notMem_empty i), ?_⟩
      rw [unknotTwo_generatorDegree_swap, ← hm]
      refine Prod.ext ?_ (funext fun c => ?_)
      · push_cast
        ring
      · push_cast
        ring
  · intro m hm
    refine ⟨fun i hi => absurd hi (Finset.notMem_empty i), ?_⟩
    rw [unknotTwo_generatorDegree_one, ← hm]
    refine Prod.ext ?_ (funext fun c => ?_)
    · push_cast
      ring
    · push_cast
      ring

/-- The minus grid homology of `Grid.Diagram.unknotTwo` vanishes outside the bidegrees
`(-2 j, -j)`, over any commutative ring and for any sign function. -/
theorem unknotTwo_blockedHomology_minus_subsingleton (d : ℤ) (s : unknotTwo.Component → ℚ)
    (h : ∀ j : ℕ, (d, s) ≠ (-2 * (j : ℤ), fun _ => -(j : ℚ))) :
    Subsingleton (unknotTwo.blockedHomology k S ∅ d s) := by
  obtain ⟨c₀, c₁, h₀, hd1⟩ := unknotTwo_blockedBoundary_empty_one k S
  refine subsingleton_of_unknotTwo_minus (unknotTwo.blockedBoundary k S ∅) c₀ c₁ h₀ hd1
    {g | (∀ i ∈ (∅ : Finset (Fin 2)), g.2 i = 0) ∧ unknotTwo.generatorDegree g = (d, s)} ?_ _
  rintro ⟨x, m⟩ ⟨-, hdeg⟩
  rcases perm_fin_two x with rfl | rfl
  · rfl
  · exfalso
    apply h (m 0 + m 1)
    rw [← hdeg, unknotTwo_generatorDegree_swap]
    refine Prod.ext ?_ (funext fun c => ?_)
    · push_cast
      ring
    · push_cast
      ring

end Minus

end Diagram

end Grid
