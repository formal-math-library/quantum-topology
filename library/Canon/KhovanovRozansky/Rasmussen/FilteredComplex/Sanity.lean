import Canon.Homology.FilteredComplex.Sanity
import Canon.KhovanovRozansky.Rasmussen.FilteredComplex
import Canon.KhovanovRozansky.Rasmussen.Sanity

/-!
# Tests for Rasmussen's filtered complex `C(n, D)`

* Its differential is the only endomorphism induced by `d₋ + d_v`, and the complex is bounded in
  every quantum degree, so its spectral sequence converges.
* For the unknot, the class of `xᵉ θ` lies in the step `p` in the bidegree `(i, j)` exactly when
  `i = 0`, `j = 2 e + 1 - n` and `p ≤ 1`, and the class of `xᵈ` sits in homological degree `-1`
  and filtration degree `-1`; the differential sends the second to `n + 1` times `x^(d + n) θ`,
  so it is not zero and jumps by two in the filtration.
* For the closed braid of a generator the differential is not zero, and the complex is not
  concentrated in one bidegree: it reaches the homological degree `-3`, which the complex of the
  mirror image does not.
* The maps along the edges of the cube, on the classes of one and two crossings: the identity or
  the multiplication by `x₄ - x₂`, with their directions and signs.
* In the complex of a crossing nothing survives in exterior degree four: `H⁺` is taken of cycles.
* In the complex of a crossing the marks that the oriented resolution joins act in the same way,
  those that it does not join act differently, and the homological degree `-3` is spanned in
  quantum degree `3 n + 3` by two classes.
* The spectral sequence read off the complex of a crossing does not vanish where the homology of
  the unknot is `ℚ`.
-/

namespace KhovanovRozansky
namespace Rasmussen
namespace Sanity

open MvPolynomial

variable (n : ℕ)

/-- The differential of `C(n, D)` is induced by `d₋ + d_v`, and is the only such map. -/
theorem isInducedDifferential_iff_eq_filteredComplex {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (f : homologyPlus n w →ₗ[ℚ] homologyPlus n w) :
    IsInducedDifferential n w f ↔ f = (filteredComplex n w).differential := by
  constructor
  · exact fun h => eq_differential_of_isInducedDifferential n w f h
  · rintro rfl
    exact isInducedDifferential_differential n w

/-- `C(n, D)` has finite length. -/
theorem hasFiniteLength_filteredComplex {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    (filteredComplex n w).HasFiniteLength :=
  (filtration_finiteLength n w).imp fun _ h => h.imp fun _ h q p => h q.1 q.2 p

/-- The differential of `C(n, D)` keeps the quantum degree and raises the homological degree by
one: what it carries out of the bidegree `(i, j)` lies in `(i + 1, j)` and, unless it vanishes, in
no other bidegree. -/
theorem differential_filteredComplex_bidegree {m : ℕ} (w : List (Fin (m - 1) × Bool)) (i j : ℤ)
    (x : (filteredComplex n w).space) (hx : x ∈ (filteredComplex n w).component (i, j)) :
    (filteredComplex n w).differential x ∈ (filteredComplex n w).component (i + 1, j) ∧
      ∀ q : ℤ × ℤ, q ≠ (i + 1, j) →
        (filteredComplex n w).differential x ∈ (filteredComplex n w).component q →
          (filteredComplex n w).differential x = 0 := by
  have h := (filteredComplex n w).component_le_comap (i, j) (i + 1, j) (by simp) hx
  exact ⟨h, fun q hq hq' => Submodule.disjoint_def.1
    ((filteredComplex n w).iSupIndep_component.pairwiseDisjoint hq) _ hq' h⟩

/-- The spectral sequence of `C(n, D)` converges. -/
theorem converges_filteredComplex {m : ℕ} (w : List (Fin (m - 1) × Bool)) (i j : ℤ) :
    FilteredComplex.Converges (filteredComplex n w).differential
      (filteredComplex n w).differential ((filteredComplex n w).piece (i - 1, j))
      ((filteredComplex n w).piece (i, j)) ((filteredComplex n w).piece (i + 1, j)) :=
  Rasmussen.converges n w i j

/-- In the complex of the unknot the class of `xᵉ θ` has homological degree `0`, quantum degree
`2 e + 1 - n` and filtration degree exactly `1`. -/
theorem upperClass_mem_piece_iff (e : ℕ) (i j p : ℤ) :
    upperClass n e ∈ (filteredComplex n unknot).piece (i, j) p ↔
      i = 0 ∧ j = 2 * e + 1 - n ∧ p ≤ 1 := by
  have h1 : upperClass n e ∈ (filteredComplex n unknot).piece (0, 2 * e + 1 - n) 1 :=
    (mem_filtration_unknot_zero n e 1 le_rfl _).2 ⟨1, (one_smul ℚ _).symm⟩
  constructor
  · intro h
    by_cases hij : ((i, j) : ℤ × ℤ) = (0, 2 * (e : ℤ) + 1 - n)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hij
      refine ⟨rfl, rfl, le_of_not_gt fun hp => upperClass_ne_zero n e ?_⟩
      change upperClass n e ∈ filtration n unknot 0 _ p at h
      rw [filtration_unknot_eq_bot n 0 _ p (by omega) (by omega), Submodule.mem_bot] at h
      exact h
    · exact absurd ((filteredComplex n unknot).eq_zero_of_mem_of_mem hij h h1)
        (upperClass_ne_zero n e)
  · rintro ⟨rfl, rfl, hp⟩
    exact (filteredComplex n unknot).antitone _ hp h1

/-- In the complex of the unknot the class of `xᵈ` has homological degree `-1`, quantum degree
`2 d + 1 + n` and filtration degree exactly `-1`. -/
theorem lowerClass_mem_piece_iff (d : ℕ) (i j p : ℤ) :
    lowerClass n d ∈ (filteredComplex n unknot).piece (i, j) p ↔
      i = -1 ∧ j = 2 * d + 1 + n ∧ p ≤ -1 := by
  have h1 : lowerClass n d ∈ (filteredComplex n unknot).piece (-1, 2 * d + 1 + n) (-1) :=
    (mem_filtration_unknot_neg_one n d (-1) le_rfl _).2 ⟨1, (one_smul ℚ _).symm⟩
  constructor
  · intro h
    by_cases hij : ((i, j) : ℤ × ℤ) = (-1, 2 * (d : ℤ) + 1 + n)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hij
      refine ⟨rfl, rfl, le_of_not_gt fun hp => lowerClass_ne_zero n d ?_⟩
      change lowerClass n d ∈ filtration n unknot (-1) _ p at h
      rw [filtration_unknot_eq_bot n (-1) _ p (by omega) (by omega), Submodule.mem_bot] at h
      exact h
    · exact absurd ((filteredComplex n unknot).eq_zero_of_mem_of_mem hij h h1)
        (lowerClass_ne_zero n d)
  · rintro ⟨rfl, rfl, hp⟩
    exact (filteredComplex n unknot).antitone _ hp h1

/-- In the complex of the unknot the differential sends `xᵈ` to `n + 1` times `x^(d + n) θ`: it
is not zero. -/
theorem filteredComplex_differential_lowerClass (d : ℕ) :
    (filteredComplex n unknot).differential (lowerClass n d) =
      ((n : ℚ) + 1) • upperClass n (d + n) ∧
    (filteredComplex n unknot).differential ≠ 0 := by
  refine ⟨differential_lowerClass n d, fun h => ?_⟩
  have h1 : differential n unknot (lowerClass n d) = 0 := LinearMap.congr_fun h _
  rw [differential_lowerClass] at h1
  exact smul_ne_zero (by positivity) (upperClass_ne_zero n (d + n)) h1

/-- The complex of the closed braid of the empty word on one strand, an unknot, has a non-zero
element of filtration degree `1` in homological degree `0` and quantum degree `1 - n`. -/
theorem exists_piece_one_unknot :
    ∃ y : (filteredComplex n ([] : List (Fin (1 - 1) × Bool))).space, y ≠ 0 ∧
      y ∈ (filteredComplex n ([] : List (Fin (1 - 1) × Bool))).piece (0, 1 - n) 1 :=
  ⟨upperClass n 0, upperClass_ne_zero n 0,
    (upperClass_mem_piece_iff n 0 0 _ 1).2 ⟨rfl, by simp, le_rfl⟩⟩

/-- The complex of the closed braid of the empty word on one strand has a differential that is
not zero. -/
theorem exists_differential_unknot :
    ∃ x : (filteredComplex n ([] : List (Fin (1 - 1) × Bool))).space,
      (filteredComplex n ([] : List (Fin (1 - 1) × Bool))).differential x ≠ 0 :=
  ⟨lowerClass n 0, by
    change differential n unknot (lowerClass n 0) ≠ 0
    rw [differential_lowerClass]
    exact smul_ne_zero (by positivity) (upperClass_ne_zero n (0 + n))⟩

/-- The differential of the complex of the closed braid of a generator is not zero on the class
at the wide edge, which has homological degree `-3` and filtration degree `-3`. -/
theorem filteredComplex_crossing :
    bottomClass n crossing (fun _ => true) 1 ∈
        (filteredComplex n crossing).piece (-3, 3 * n + 1) (-3) ∧
      (filteredComplex n crossing).differential (bottomClass n crossing (fun _ => true) 1) ≠ 0 :=
  ⟨(bottomClass_crossing_wide_mem_filtration_iff n _ _ _).2 ⟨rfl, rfl, le_rfl⟩,
    differential_bottomClass_crossing_ne_zero n⟩

/-- The complex of the closed braid of a generator on two strands has a non-zero element of
homological degree `-3`, quantum degree `3 n + 1` and filtration degree `-3`. The complex of the
inverse of the generator has nothing below the homological degree `-2`, so the two closed braids,
a diagram and its mirror image, are told apart. -/
theorem exists_piece_crossing :
    ∃ y : (filteredComplex n ([(0, true)] : List (Fin (2 - 1) × Bool))).space, y ≠ 0 ∧
      y ∈ (filteredComplex n ([(0, true)] : List (Fin (2 - 1) × Bool))).piece (-3, 3 * n + 1) (-3) :=
  ⟨bottomClass n crossing (fun _ => true) 1,
    fun h => (filteredComplex_crossing n).2 ((congrArg _ h).trans (map_zero _)),
    (filteredComplex_crossing n).1⟩

/-! ### The maps along the edges of the cube -/

/-- Value. At a generator the edge of the cube runs from the wide edge to the oriented resolution,
and on the generator at the empty set it is the identity: when the class of that generator goes to
the class of `y`, the constant term of `y` at the oriented resolution is `1`. -/
theorem filteredComplex_edge_crossing :
    ∀ (n : ℕ) (z y : ↥(LinearMap.ker (dPlusPoly n ([(0, true)] : List (Fin (2 - 1) × Bool))))),
      (∀ ε I, (z : CubeSpace ([(0, true)] : List (Fin (2 - 1) × Bool))
          (MvPolynomial (Mark ([(0, true)] : List (Fin (2 - 1) × Bool))) ℚ)) ε I =
        if ε = (fun _ => true) ∧ I = ∅ then 1 else 0) →
      (filteredComplex n ([(0, true)] : List (Fin (2 - 1) × Bool))).differential
          (Rasmussen.cycleClass n _ z) = Rasmussen.cycleClass n _ y →
        eval (fun _ => (0 : ℚ))
          ((y : CubeSpace ([(0, true)] : List (Fin (2 - 1) × Bool))
            (MvPolynomial (Mark ([(0, true)] : List (Fin (2 - 1) × Bool))) ℚ))
              (fun _ => false) ∅) = 1 := by
  intro n z y hz h
  refine differential_bottomClass_crossing n 0 y ?_
  have hzb : z = ⟨bottom crossing (fun _ => true) 1, bottom_mem_ker n crossing _ _⟩ :=
    Subtype.ext (funext fun ε => funext fun I => hz ε I)
  subst hzb
  exact h

/-- Value. At the inverse of a generator the edge runs from the oriented resolution to the wide
edge and multiplies the generator at the empty set by `x₄ - x₂`, which is `c 0 - c 1` on the
diagonal. -/
theorem filteredComplex_edge_crossingInv (c : Fin 2 → ℚ)
    (y : ↥(LinearMap.ker (dPlusPoly n crossingInv)))
    (h : (filteredComplex n crossingInv).differential
      (bottomClass n crossingInv (fun _ => false) 1) = cycleClass n crossingInv y) :
    eval (diagonal crossingInv c)
      ((y : CubeSpace crossingInv (MvPolynomial (Mark crossingInv) ℚ)) (fun _ => true) ∅) =
      c 0 - c 1 :=
  differential_bottomClass_crossingInv n c y h

/-- Value. In exterior degree one the edge of a generator multiplies by `x₄ - x₂` at the set of
the second mark alone and changes the sign: `(x₄ - x₂) e₂ + e₄` goes to `-(x₄ - x₂) (e₂ + e₄)`. -/
theorem filteredComplex_edge_wideSecond (c : Fin 2 → ℚ)
    (y : ↥(LinearMap.ker (dPlusPoly n crossing)))
    (h : (filteredComplex n crossing).differential (wideSecondClass n) = cycleClass n crossing y)
    (I : Finset (Mark crossing)) (hI : I = {toLex (0, 1)} ∨ I = {toLex (1, 1)}) :
    eval (diagonal crossing c)
      ((y : CubeSpace crossing (MvPolynomial (Mark crossing) ℚ)) (fun _ => false) I) =
        c 1 - c 0 :=
  differential_wideSecondClass n c y h I hI

/-- Value. A generator followed by its inverse. From the wide edge at the first crossing and the
oriented resolution at the second, the edge of the first crossing is `1`, and that of the second
is `-(x₄ - x₂)`: it passes a wide edge. -/
theorem filteredComplex_edge_twoCrossings (c : Fin 2 → ℚ)
    (y : ↥(LinearMap.ker (dPlusPoly n twoCrossings)))
    (h : (filteredComplex n twoCrossings).differential
      (bottomClass n twoCrossings (fun j => decide (j = ⟨0, by decide⟩)) 1) =
        cycleClass n twoCrossings y) :
    eval (diagonal twoCrossings c)
        ((y : CubeSpace twoCrossings (MvPolynomial (Mark twoCrossings) ℚ)) (fun _ => false) ∅) =
        1 ∧
      eval (diagonal twoCrossings c)
        ((y : CubeSpace twoCrossings (MvPolynomial (Mark twoCrossings) ℚ)) (fun _ => true) ∅) =
        c 1 - c 0 := by
  have hs : ∀ f : Fin twoCrossings.length → MvPolynomial (Mark twoCrossings) ℚ,
      ∑ j, f j = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := fun f => Fin.sum_univ_two f
  constructor
  all_goals rw [eval_diagonal_of_differential_eq n twoCrossings c _ y h, dVert_apply, hs]
  · rw [if_pos (by decide), if_neg (by decide), add_zero]
    simp only [bottom, vertFactor, wideBefore]
    rw [if_neg (by decide)]
    simp +decide
  · rw [if_neg (by decide), if_pos (by decide), zero_add]
    simp only [bottom, vertFactor, wideBefore]
    rw [if_pos (by decide)]
    simp +decide [diagonal, chiFactor,
      show (ofLex (secondMark twoCrossings ⟨1, by decide⟩)).2 = 1 by decide]
    exact congrArg c (by decide)

/-- Value. The unlink of two components in exterior degree two: the image of the class of `e₁`
is the class of `-(n + 1) x₂ⁿ e₁ ∧ e₂`. -/
theorem filteredComplex_unlink (z y : ↥(LinearMap.ker (dPlusPoly n unlink)))
    (hz : ∀ ε I, (z : CubeSpace unlink (MvPolynomial (Mark unlink) ℚ)) ε I =
      if I = {toLex (0, 0)} then 1 else 0)
    (h : (filteredComplex n unlink).differential (cycleClass n unlink z) = cycleClass n unlink y)
    (ε : Fin unlink.length → Bool) :
    (y : CubeSpace unlink (MvPolynomial (Mark unlink) ℚ)) ε {toLex (0, 0), toLex (0, 1)} =
      -(((n : ℚ) + 1) • X (toLex (0, 1)) ^ n) :=
  differential_unlink_first n z y hz h ε

/-! ### The space of the complex -/

/-- In the complex of a generator the oriented resolution joins the two marks on the right, and
not the mark below on the right to the mark above on the left. -/
theorem filteredComplex_joins_marks :
    (bottomClass n crossing (fun _ => false) (X (toLex (1, 1)) - X (toLex (0, 1))) :
        (filteredComplex n crossing).space) = 0 ∧
      (bottomClass n crossing (fun _ => false) (X (toLex (1, 1)) - X (toLex (0, 0))) :
        (filteredComplex n crossing).space) ≠ 0 :=
  ⟨bottomClass_crossing_eq_zero n, bottomClass_crossing_ne_zero n⟩

/-- In the complex of a generator exterior degree four holds no class in the lowest quantum
degree: `d₊` is injective there, and only cycles give classes. -/
theorem piece_top_crossing_eq_bot :
    ∀ n : ℕ, (filteredComplex n ([(0, true)] : List (Fin (2 - 1) × Bool))).piece
      (2, 1 - 5 * n) 5 = ⊥ := by
  intro n
  rw [Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨z, hz, rfl⟩ := (mem_filtration_iff _ _ _ _ _ _).1 hy
  have hz' := (mem_cubePiece_iff _ _ _ _ _ _).1 hz
  suffices hz0 : z = 0 by
    rw [hz0]
    exact map_zero _
  refine Subtype.ext (funext fun ε => funext fun I => ?_)
  have hdeg : ∀ ε : Fin ([(0, true)] : List (Fin (2 - 1) × Bool)).length → Bool,
      cubeDegree ([(0, true)] : List (Fin (2 - 1) × Bool)) ε = -1 ∨
        (cubeDegree ([(0, true)] : List (Fin (2 - 1) × Bool)) ε = 0 ∧ ε = fun _ => false) := by
    decide
  have hcard : Fintype.card (Mark ([(0, true)] : List (Fin (2 - 1) × Bool))) = 4 := by decide
  have hsupp : ∀ (ε : Fin ([(0, true)] : List (Fin (2 - 1) × Bool)).length → Bool)
      (I : Finset (Mark ([(0, true)] : List (Fin (2 - 1) × Bool)))),
      cubeDegree ([(0, true)] : List (Fin (2 - 1) × Bool)) ε + I.card - ((2 : ℕ) : ℤ) = 2 →
        ε = (fun _ => false) ∧ I = Finset.univ := fun ε I h => by
    have h4 := Finset.card_le_univ I
    rcases hdeg ε with hd | ⟨hd, he⟩ <;> rw [hd] at h <;> rw [hcard] at h4 <;> push_cast at h
    · omega
    · exact ⟨he, Finset.eq_univ_of_card I (by omega)⟩
  by_cases hc : cubeDegree ([(0, true)] : List (Fin (2 - 1) × Bool)) ε + I.card - ((2 : ℕ) : ℤ) = 2
  · obtain ⟨rfl, rfl⟩ := hsupp ε I hc
    have h0 : dPlus n ([(0, true)] : List (Fin (2 - 1) × Bool)) X
        (z : CubeSpace ([(0, true)] : List (Fin (2 - 1) × Bool))
          (MvPolynomial (Mark ([(0, true)] : List (Fin (2 - 1) × Bool))) ℚ))
        (fun _ => false) ({toLex (0, 0)}ᶜ) = 0 :=
      congrFun (congrFun (LinearMap.mem_ker.1 z.2) _) _
    rw [dPlus_coeff, compl_compl, Finset.sum_singleton, Finset.insert_compl_self] at h0
    refine (mul_eq_zero.1 h0).resolve_left (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_)
    rw [rowPair_zero]
    exact sub_ne_zero.2 fun e => absurd (X_injective e) (by decide)
  · exact (hz' ε I).2 fun h => hc h.1

/-- The edge map of a generator raises the homological degree by one and keeps the quantum and
the filtration degree: the class at the wide edge lies in `(-3, 3 n + 1, -3)`, and the class at
the oriented resolution to which it goes in `(-2, 3 n + 1, -3)`, in no higher step. -/
theorem filteredComplex_edge_degrees (i j p : ℤ) :
    (bottomClass n crossing (fun _ => true) 1 ∈ (filteredComplex n crossing).piece (i, j) p ↔
        i = -3 ∧ j = 3 * n + 1 ∧ p ≤ -3) ∧
      (bottomClass n crossing (fun _ => false) 1 ∈ (filteredComplex n crossing).piece (i, j) p ↔
        i = -2 ∧ j = 3 * n + 1 ∧ p ≤ -3) :=
  ⟨bottomClass_crossing_wide_mem_filtration_iff n i j p,
    bottomClass_crossing_mem_filtration_iff n i j p⟩

/-- The late pages of the spectral sequence read off the fields of the complex of a crossing do
not vanish in the bidegrees `(0, 2 e + 1 - n)` with `e < n`, where the link homology of the
unknot is `ℚ`. -/
theorem nontrivial_page_filteredComplex_crossing (k : ℤ) (hk : 9 ≤ k) (e : ℕ) (he : e < n) :
    Nontrivial (DirectSum ℤ fun p => FilteredComplex.page
      (filteredComplex n crossing).differential (filteredComplex n crossing).differential
      ((filteredComplex n crossing).piece (0 - 1, 2 * e + 1 - n))
      ((filteredComplex n crossing).piece (0, 2 * e + 1 - n))
      ((filteredComplex n crossing).piece (0 + 1, 2 * e + 1 - n)) k p) :=
  nontrivial_page_crossing n k hk e he

/-- The class of a polynomial at the wide edge of a generator and the empty set, as a linear map
of the polynomial. -/
noncomputable def wideClassMap :
    MvPolynomial (Mark crossing) ℚ →ₗ[ℚ] homologyPlus n crossing where
  toFun f := bottomClass n crossing (fun _ => true) f
  map_add' f g := by
    unfold bottomClass
    rw [← map_add]
    congr 1
    ext ε I : 3
    by_cases h : ε = (fun _ => true) ∧ I = ∅ <;> simp [bottom, h]
  map_smul' a f := by
    unfold bottomClass
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext ε I : 3
    by_cases h : ε = (fun _ => true) ∧ I = ∅ <;> simp [bottom, h]

/-- At the wide edge of a generator the two marks on the closing arc of a position act in the same
way. -/
theorem wideClassMap_closing (s : Fin 2) :
    wideClassMap n (X (toLex (0, s))) = wideClassMap n (X (toLex (1, s))) := by
  rw [← sub_eq_zero, ← map_sub]
  refine (cycleClass_eq_zero_iff n crossing _).mpr ?_
  change bottom crossing (fun _ => true) (X (toLex (0, s)) - X (toLex (1, s))) ∈ _
  convert rowPair_snd_mul_mem_range n crossing (toLex (0, s))
    (bottom crossing (fun _ => true) 1) (bottom_mem_ker n crossing _ _) using 1
  funext ε I
  rw [rowPair_zero]
  by_cases h : ε = (fun _ => true) ∧ I = ∅
  · simp [bottom, h, arcRow]
    rfl
  · simp [bottom, h]

/-- In the complex of a generator the homological degree `-3` and the quantum degree `3 n + 3`
hold only the classes of linear polynomials at the wide edge, in which the marks of a position
act in the same way: it has no three independent elements. -/
theorem not_linearIndependent_piece_crossing :
    ∀ (n : ℕ) (v : Fin 3 → (filteredComplex n ([(0, true)] : List (Fin (2 - 1) × Bool))).space),
      (∀ k, v k ∈ (filteredComplex n ([(0, true)] : List (Fin (2 - 1) × Bool))).piece (-3, 3 * n + 3) (-3)) →
        ¬ LinearIndependent ℚ v := by
  intro n v hv hli
  classical
  set W : Submodule ℚ (homologyPlus n crossing) :=
    Submodule.span ℚ (Set.range fun s : Fin 2 => wideClassMap n (X (toLex (0, s)))) with hW
  have hX : ∀ r : Mark crossing, wideClassMap n (X r) ∈ W := fun r => by
    have hr : r = toLex ((0 : Fin (crossing.length + 1)), (ofLex r).2) ∨
        r = toLex ((1 : Fin (crossing.length + 1)), (ofLex r).2) := by
      revert r
      decide
    rcases hr with h | h
    · rw [h]
      exact Submodule.subset_span ⟨_, rfl⟩
    · rw [h, ← wideClassMap_closing]
      exact Submodule.subset_span ⟨_, rfl⟩
  have hle : filtration n crossing (-3) (3 * n + 3) (-3) ≤ W := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := (mem_filtration_iff _ _ _ _ _ _).1 hy
    have hz' := (mem_cubePiece_iff _ _ _ _ _ _).1 hz
    have h0 : ∀ ε I, ¬ (ε = (fun _ => true) ∧ I = ∅) →
        (z : CubeSpace crossing (MvPolynomial (Mark crossing) ℚ)) ε I = 0 := fun ε I h => by
      refine (hz' ε I).2 fun hc => h ?_
      have hd := (by decide : ∀ ε' : Fin crossing.length → Bool,
        cubeDegree crossing ε' = -1 ∧ ε' = (fun _ => true) ∨ cubeDegree crossing ε' = 0) ε
      have h1 := hc.1
      rcases hd with ⟨hd, he⟩ | hd
      · exact ⟨he, Finset.card_eq_zero.mp (by omega)⟩
      · omega
    set f := (z : CubeSpace crossing (MvPolynomial (Mark crossing) ℚ)) (fun _ => true) ∅ with hf
    have hzf : z = ⟨bottom crossing (fun _ => true) f, bottom_mem_ker n crossing _ _⟩ := by
      ext ε I : 3
      by_cases h : ε = (fun _ => true) ∧ I = ∅
      · simp [bottom, h, hf]
      · simp [bottom, h, h0 ε I h]
    rw [hzf]
    change wideClassMap n f ∈ W
    rw [MvPolynomial.as_sum f, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hdeg := (hz' (fun _ => true) ∅).1
      ⟨by decide, by simp [show writhe crossing = 1 by decide]⟩ (MvPolynomial.mem_support_iff.1 hd)
    rw [show qShift crossing (fun _ => true) ∅ = 1 by decide,
      show writhe crossing = 1 by decide, Finsupp.weight_apply, Finsupp.sum] at hdeg
    simp only [Finset.card_empty, nsmul_eq_mul, ← Finset.sum_mul] at hdeg
    push_cast at hdeg
    have hsum : ∑ r ∈ d.support, d r = 1 := by
      have h : (((∑ r ∈ d.support, d r : ℕ) : ℤ)) = 1 := by push_cast; linarith
      exact_mod_cast h
    obtain ⟨r, hr⟩ : ∃ r, d = Finsupp.single r 1 :=
      (Finsupp.sum_eq_one_iff d).1 hsum
    rw [hr, show monomial (Finsupp.single r 1) (MvPolynomial.coeff (Finsupp.single r 1) f) =
      MvPolynomial.coeff (Finsupp.single r 1) f • (X r : MvPolynomial (Mark crossing) ℚ) by
        rw [MvPolynomial.X, MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
    exact W.smul_mem _ (hX r)
  have : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  have hind : LinearIndependent ℚ fun k => (⟨v k, hle (hv k)⟩ : W) :=
    LinearIndependent.of_comp W.subtype hli
  have h1 := hind.fintype_card_le_finrank
  have h2 : Module.finrank ℚ W ≤ Fintype.card (Fin 2) := finrank_range_le_card _
  simp only [Fintype.card_fin] at h1 h2
  omega

end Sanity
end Rasmussen
end KhovanovRozansky
