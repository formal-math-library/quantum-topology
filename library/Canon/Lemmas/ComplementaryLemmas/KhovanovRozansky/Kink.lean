import Canon.Lemmas.ComplementaryLemmas.KhovanovRozansky.CurlHomology
import Canon.Lemmas.ComplementaryLemmas.KhovanovRozansky.HomologyPart
import Canon.Topology.Knot.KhovanovRozansky.Polynomial

/-!
# The unknot with one crossing

The homology of Khovanov and Rozansky of the unknot, drawn with one crossing of either sign and with
a mark on each of its two loops, is that of a circle: of dimension one in the cohomological degree
`0` and the internal degrees `1 - n`, `3 - n`, …, `n - 1`.

## Main results

* `ComplementaryLemmas.MarkedDiagram.finrank_krHomology_curl`: the dimensions of the homology.
* `ComplementaryLemmas.MarkedDiagram.krPolynomial_curl`: the two-variable polynomial.
-/

universe u

open CategoryTheory MvPolynomial

namespace ComplementaryLemmas.KhovanovRozansky

/-- The Poincaré polynomial of dimensions that are those of a circle. -/
theorem poincarePolynomial_eq_sum {n : ℕ} {h : ℤ → ℤ → ℕ} (H : ∀ i j, h i j =
    if i = 0 ∧ ∃ a < n, j = 2 * (a : ℤ) + 1 - n then 1 else 0) :
    KhovanovRozansky.poincarePolynomial h =
      ∑ a ∈ Finset.range n, AddMonoidAlgebra.single (0, 2 * (a : ℤ) + 1 - n) 1 := by
  have hinj : Set.InjOn (fun a : ℕ => 2 * (a : ℤ) + 1 - n) (Finset.range n) := by
    intro a _ b _ hab
    have : 2 * (a : ℤ) + 1 - n = 2 * (b : ℤ) + 1 - n := hab
    omega
  rw [KhovanovRozansky.poincarePolynomial, finsum_eq_single _ 0]
  · rw [finsum_eq_sum_of_support_subset (s := (Finset.range n).image fun a : ℕ =>
      2 * (a : ℤ) + 1 - n), Finset.sum_image hinj]
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [H, if_pos ⟨rfl, a, Finset.mem_range.1 ha, rfl⟩, Nat.cast_one]
    · intro j hj
      rw [Function.mem_support, H] at hj
      by_contra hn
      refine hj ?_
      rw [if_neg, Nat.cast_zero, AddMonoidAlgebra.single_zero]
      rintro ⟨-, a, ha, rfl⟩
      exact hn (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 ha)))
  · intro i hi
    refine finsum_eq_zero_of_forall_eq_zero fun j => ?_
    rw [H, if_neg fun h => hi h.1, Nat.cast_zero, AddMonoidAlgebra.single_zero]

end ComplementaryLemmas.KhovanovRozansky

namespace ComplementaryLemmas.FactorizationComplex

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {𝒜 : ℤ → Submodule k R}
  {δ : ℤ} {w : R}

/-- An element of fixed degrees has no coordinate at a basis vector of other degrees. -/
theorem apply_eq_zero {C : FactorizationComplex 𝒜 δ w} {h : ℤ} {s : ZMod 2} {m : ℤ} {x : C.ι → R}
    (hx : x ∈ C.gradedPart h s m) {b : C.ι} (hb : C.hdeg b ≠ h ∨ C.parity b ≠ s) : x b = 0 := by
  have := Submodule.mem_pi.1 hx b (Set.mem_univ b)
  rw [if_neg (not_and_or.2 hb)] at this
  exact (Submodule.mem_bot k).1 this

/-- An element with one coordinate, at a basis vector of the right degrees. -/
theorem mem_gradedPart {C : FactorizationComplex 𝒜 δ w} {h : ℤ} {s : ZMod 2} {m : ℤ}
    {x : C.ι → R} (b₀ : C.ι) (hh : C.hdeg b₀ = h) (hs : C.parity b₀ = s)
    (hm : x b₀ ∈ 𝒜 (m - C.deg b₀)) (h₀ : ∀ b, b ≠ b₀ → x b = 0) : x ∈ C.gradedPart h s m := by
  refine Submodule.mem_pi.2 fun b _ => ?_
  by_cases hb : b = b₀
  · subst hb
    rwa [if_pos ⟨hh, hs⟩]
  · rw [h₀ b hb]
    exact zero_mem _

end ComplementaryLemmas.FactorizationComplex

namespace ComplementaryLemmas.MarkedDiagram

open _root_.KhovanovRozansky ComplementaryLemmas.KhovanovRozansky

section Formulas

variable (D : MarkedDiagram) {k : Type u} [Field k] (n : ℕ) {c : D.C} {x y : D.M}
  (h₁ : D.outMark c 0 = x) (h₂ : D.outMark c 1 = y) (h₃ : D.inMark c 1 = y)
  (h₄ : D.inMark c 0 = x)

include h₁ h₂ h₃ h₄

/-- The differentials of the two resolutions of a positive curl. -/
theorem toLin'_d_positive (μ : ℤ) (u : CurlIndex → MvPolynomial D.M k) :
    Matrix.toLin' (FactorizationComplex.ofMap 0 (chiZero D k n c μ)).d u =
      curlD₀ k x y n u := by
  change Matrix.toLin' (Matrix.fromBlocks (Matrix.fromBlocks 0
      (resolutionZeroMatrices n (X (D.outMark c 0)) (X (D.outMark c 1)) (X (D.inMark c 1))
        (X (D.inMark c 0))).2
      (resolutionZeroMatrices n (X (D.outMark c 0)) (X (D.outMark c 1)) (X (D.inMark c 1))
        (X (D.inMark c 0))).1 0) 0 0 (Matrix.fromBlocks 0
      (resolutionOneMatrices n (X (D.outMark c 0)) (X (D.outMark c 1)) (X (D.inMark c 1))
        (X (D.inMark c 0))).2
      (resolutionOneMatrices n (X (D.outMark c 0)) (X (D.outMark c 1)) (X (D.inMark c 1))
        (X (D.inMark c 0))).1 0)) u = _
  rw [h₁, h₂, h₃, h₄, resolutionZeroMatrices_curl, resolutionOneMatrices_curl]
  exact toLin'_curlD _ _ _ _ u

/-- The differentials of the two resolutions of a negative curl. -/
theorem toLin'_d_negative (l : ℤ) (u : CurlIndex → MvPolynomial D.M k) :
    Matrix.toLin' (FactorizationComplex.ofMap (-1) (chiOne D k n c l)).d u =
      curlD₁ k x y n u := by
  change Matrix.toLin' (Matrix.fromBlocks (Matrix.fromBlocks 0
      (resolutionOneMatrices n (X (D.outMark c 0)) (X (D.outMark c 1)) (X (D.inMark c 1))
        (X (D.inMark c 0))).2
      (resolutionOneMatrices n (X (D.outMark c 0)) (X (D.outMark c 1)) (X (D.inMark c 1))
        (X (D.inMark c 0))).1 0) 0 0 (Matrix.fromBlocks 0
      (resolutionZeroMatrices n (X (D.outMark c 0)) (X (D.outMark c 1)) (X (D.inMark c 1))
        (X (D.inMark c 0))).2
      (resolutionZeroMatrices n (X (D.outMark c 0)) (X (D.outMark c 1)) (X (D.inMark c 1))
        (X (D.inMark c 0))).1 0)) u = _
  rw [h₁, h₂, h₃, h₄, resolutionZeroMatrices_curl, resolutionOneMatrices_curl]
  exact toLin'_curlD _ _ _ _ u

/-- The map between the two resolutions of a positive curl. -/
theorem toLin'_D_positive (μ : ℤ) (u : CurlIndex → MvPolynomial D.M k) :
    Matrix.toLin' (FactorizationComplex.ofMap 0 (chiZero D k n c μ)).D u =
      curlMap !![X x - X y, 0; ((μ : MvPolynomial D.M k) - 1) *
        wideEdgeU₂ n (X x) (X y) (X y) (X x) + crossingQuot n (X x) (X y) (X y) (X x), 1]
        (chiZeroMatrices n μ (X x) (X y) (X y) (X x)).2 u := by
  change Matrix.toLin' (Matrix.fromBlocks 0 0 (Matrix.fromBlocks
      (chiZeroMatrices n μ (X (D.outMark c 0)) (X (D.outMark c 1)) (X (D.inMark c 1))
        (X (D.inMark c 0))).1 0 0
      (chiZeroMatrices n μ (X (D.outMark c 0)) (X (D.outMark c 1)) (X (D.inMark c 1))
        (X (D.inMark c 0))).2) 0) u = _
  rw [h₁, h₂, h₃, h₄]
  refine (toLin'_curlMap _ _ u).trans (congrArg (curlMap · _ u) ?_)
  simp [chiZeroMatrices]

/-- The map between the two resolutions of a negative curl. -/
theorem toLin'_D_negative (l : ℤ) (u : CurlIndex → MvPolynomial D.M k) :
    Matrix.toLin' (FactorizationComplex.ofMap (-1) (chiOne D k n c l)).D u =
      curlMap !![1, 0; (l : MvPolynomial D.M k) * wideEdgeU₂ n (X x) (X y) (X y) (X x) -
        crossingQuot n (X x) (X y) (X y) (X x), X x - X y]
        (chiOneMatrices n l (X x) (X y) (X y) (X x)).2 u := by
  change Matrix.toLin' (Matrix.fromBlocks 0 0 (Matrix.fromBlocks
      (chiOneMatrices n l (X (D.outMark c 0)) (X (D.outMark c 1)) (X (D.inMark c 1))
        (X (D.inMark c 0))).1 0 0
      (chiOneMatrices n l (X (D.outMark c 0)) (X (D.outMark c 1)) (X (D.inMark c 1))
        (X (D.inMark c 0))).2) 0) u = _
  rw [h₁, h₂, h₃, h₄]
  refine (toLin'_curlMap _ _ u).trans (congrArg (curlMap · _ u) ?_)
  simp [chiOneMatrices]

end Formulas

variable (D : MarkedDiagram) {k : Type u} [Field k] [CharZero k] (n : ℕ) {c : D.C} {x y : D.M}
  (h₁ : D.outMark c 0 = x) (h₂ : D.outMark c 1 = y) (h₃ : D.inMark c 1 = y)
  (h₄ : D.inMark c 0 = x) (hxy : x ≠ y)

include h₁ h₂ h₃ h₄ hxy

/-- The homology of a positive curl vanishes in odd parity. -/
theorem subsingleton_positive_odd (μ i j : ℤ) :
    Subsingleton ((FactorizationComplex.ofMap 0 (chiZero D k n c μ)).homologyPiece i 1 j) := by
  let _ : GradedAlgebra (D.grading k) := weightedGradedAlgebra k _
  exact FactorizationComplex.subsingleton_homologyPiece (toLin'_d_positive D n h₁ h₂ h₃ h₄ μ)
    (toLin'_D_positive D n h₁ h₂ h₃ h₄ μ)
    fun v hv hdv _ => exists_eq_curlD₀_odd hxy
      (fun i => FactorizationComplex.apply_eq_zero hv (.inr (zero_ne_one (α := ZMod 2))))
      (fun i => FactorizationComplex.apply_eq_zero hv (.inr (zero_ne_one (α := ZMod 2)))) hdv

/-- The homology of a negative curl vanishes in odd parity. -/
theorem subsingleton_negative_odd (l i j : ℤ) :
    Subsingleton ((FactorizationComplex.ofMap (-1) (chiOne D k n c l)).homologyPiece i 1 j) := by
  let _ : GradedAlgebra (D.grading k) := weightedGradedAlgebra k _
  exact FactorizationComplex.subsingleton_homologyPiece (toLin'_d_negative D n h₁ h₂ h₃ h₄ l)
    (toLin'_D_negative D n h₁ h₂ h₃ h₄ l)
    fun v hv hdv _ => exists_eq_curlD₁_odd hxy
      (fun i => FactorizationComplex.apply_eq_zero hv (.inr (zero_ne_one (α := ZMod 2))))
      (fun i => FactorizationComplex.apply_eq_zero hv (.inr (zero_ne_one (α := ZMod 2)))) hdv

omit hxy in
/-- The homology of a positive curl vanishes outside the cohomological degree zero. -/
theorem subsingleton_positive_of_ne (μ : ℤ) {i : ℤ} (hi : i ≠ 0) (j : ℤ) :
    Subsingleton ((FactorizationComplex.ofMap 0 (chiZero D k n c μ)).homologyPiece i 0 j) := by
  let _ : GradedAlgebra (D.grading k) := weightedGradedAlgebra k _
  exact FactorizationComplex.subsingleton_homologyPiece (toLin'_d_positive D n h₁ h₂ h₃ h₄ μ)
    (toLin'_D_positive D n h₁ h₂ h₃ h₄ μ)
    fun v hv hdv _ => exists_eq_curlMap_even
      (fun i => FactorizationComplex.apply_eq_zero hv (.inl hi.symm))
      (fun i => FactorizationComplex.apply_eq_zero hv (.inr (one_ne_zero (α := ZMod 2)))) hdv

/-- The homology of a negative curl vanishes outside the cohomological degree zero. -/
theorem subsingleton_negative_of_ne (l : ℤ) {i : ℤ} (hi : i ≠ 0) (j : ℤ) :
    Subsingleton ((FactorizationComplex.ofMap (-1) (chiOne D k n c l)).homologyPiece i 0 j) := by
  let _ : GradedAlgebra (D.grading k) := weightedGradedAlgebra k _
  exact FactorizationComplex.subsingleton_homologyPiece (toLin'_d_negative D n h₁ h₂ h₃ h₄ l)
    (toLin'_D_negative D n h₁ h₂ h₃ h₄ l)
    fun v hv hdv hDv => exists_eq_curlD₁_even hxy
      (fun i => FactorizationComplex.apply_eq_zero hv (.inr (one_ne_zero (α := ZMod 2))))
      (fun i => FactorizationComplex.apply_eq_zero hv (.inl hi.symm)) hdv hDv

omit [CharZero k] h₁ h₂ h₃ h₄ hxy in
/-- The degrees of the generator of the homology of a positive curl. -/
theorem firstEven_mem (μ : ℤ) : firstEven 0 (wideEdgeU₂ n (X x) (X y) (X y) (X x)) ∈
    (FactorizationComplex.ofMap 0 (chiZero D k n c μ)).gradedPart 0 0 (1 - n) := by
  refine FactorizationComplex.mem_gradedPart (.inl (.inl 1)) rfl rfl ?_ ?_
  · have h := resolutionOne_fst_mem k n x y y x 1 0
    rw [show (![-1, 3 - 2 * n] : Fin 2 → ℤ) 0 - (![-n, 2 - n] : Fin 2 → ℤ) 1 + (n + 1) =
      1 - n - (2 - 2 * n + (1 - n)) by simp; ring] at h
    exact h
  · rintro ((b | b) | b) hb
    · fin_cases b
      exacts [rfl, absurd rfl hb]
    · rfl
    · rfl

omit [CharZero k] h₁ h₂ h₃ h₄ hxy in
/-- The degrees of the generator of the homology of a negative curl. -/
theorem secondEven_mem (l : ℤ) : secondEven 0 1 ∈
    (FactorizationComplex.ofMap (-1) (chiOne D k n c l)).gradedPart 0 0 (1 - n) := by
  refine FactorizationComplex.mem_gradedPart (.inr (.inl 1)) rfl rfl ?_ ?_
  · have h := isWeightedHomogeneous_one k (fun _ : D.M => (2 : ℤ))
    rw [show (0 : ℤ) = 1 - n - (2 - 2 * n + (n - 1)) by ring] at h
    exact h
  · rintro (b | b | b) hb
    · rfl
    · fin_cases b
      exacts [rfl, absurd rfl hb]
    · rfl

/-- The homology of a positive curl in the cohomological degree zero and even parity. -/
theorem finrank_positive (hσ : ∀ z, z = x ∨ z = y) (μ j : ℤ) :
    Module.finrank k ((FactorizationComplex.ofMap 0 (chiZero D k n c μ)).homologyPiece 0 0 j) =
      if ∃ a < n, j = 2 * (a : ℤ) + 1 - n then 1 else 0 := by
  let _ : GradedAlgebra (D.grading k) := weightedGradedAlgebra k _
  refine (FactorizationComplex.finrank_homologyPiece (toLin'_d_positive D n h₁ h₂ h₃ h₄ μ)
    (toLin'_D_positive D n h₁ h₂ h₃ h₄ μ) (firstEven_mem (x := x) (y := y) D n μ)
    (curlD₀_generator _) exists_curlMap_generator (diagonalIdeal k x y n)
    (curlD₀_relations hxy) fun v hv hdv hDv => exists_eq_smul_generator
      (fun i => FactorizationComplex.apply_eq_zero hv (.inr (one_ne_zero (α := ZMod 2))))
      (fun i => FactorizationComplex.apply_eq_zero hv (.inl one_ne_zero)) hdv hDv).trans ?_
  rw [finrank_quotient_diagonalIdeal hσ]
  refine if_congr (exists_congr fun a => and_congr_right fun _ => ?_) rfl rfl
  constructor <;> intro h <;> omega

omit hxy in
/-- The homology of a negative curl in the cohomological degree zero and even parity. -/
theorem finrank_negative (hσ : ∀ z, z = x ∨ z = y) (l j : ℤ) :
    Module.finrank k ((FactorizationComplex.ofMap (-1) (chiOne D k n c l)).homologyPiece 0 0 j) =
      if ∃ a < n, j = 2 * (a : ℤ) + 1 - n then 1 else 0 := by
  let _ : GradedAlgebra (D.grading k) := weightedGradedAlgebra k _
  refine (FactorizationComplex.finrank_homologyPiece (toLin'_d_negative D n h₁ h₂ h₃ h₄ l)
    (toLin'_D_negative D n h₁ h₂ h₃ h₄ l) (secondEven_mem D n l)
    curlD₁_generator exists_curlMap_secondEven (diagonalIdeal k x y n)
    curlD₁_relations fun v hv hdv _ => exists_eq_smul_secondEven
      (fun i => FactorizationComplex.apply_eq_zero hv (.inl (neg_ne_zero.2 one_ne_zero)))
      (fun i => FactorizationComplex.apply_eq_zero hv (.inr (one_ne_zero (α := ZMod 2))))
      hdv).trans ?_
  rw [finrank_quotient_diagonalIdeal hσ]
  refine if_congr (exists_congr fun a => and_congr_right fun _ => ?_) rfl rfl
  constructor <;> intro h <;> omega

omit [CharZero k] h₁ h₂ h₃ h₄ hxy in
/-- The complex of a crossing is one of the two complexes above. -/
theorem crossingComplex_eq (E : D.CrossingData k n) (c : D.C) :
    (∃ μ, crossingComplex n (D.positive c) (E.χ₀ c) (E.χ₁ c) =
      FactorizationComplex.ofMap 0 (chiZero D k n c μ)) ∨
    ∃ l, crossingComplex n (D.positive c) (E.χ₀ c) (E.χ₁ c) =
      FactorizationComplex.ofMap (-1) (chiOne D k n c l) := by
  cases D.positive c
  · obtain ⟨l, hl⟩ := E.exists_chiOne c
    exact .inr ⟨l, congrArg (FactorizationComplex.ofMap (-1)) hl⟩
  · obtain ⟨μ, hμ⟩ := E.exists_chiZero c
    exact .inl ⟨μ, congrArg (FactorizationComplex.ofMap 0) hμ⟩

variable (E : D.CrossingData k n)

/-- The homology of the complex of a curl vanishes in odd parity. -/
theorem subsingleton_crossing_odd (i j : ℤ) : Subsingleton
    ((crossingComplex n (D.positive c) (E.χ₀ c) (E.χ₁ c)).homologyPiece i 1 j) := by
  obtain ⟨μ, h⟩ | ⟨l, h⟩ := crossingComplex_eq D n E c
  · rw [h]
    exact subsingleton_positive_odd D n h₁ h₂ h₃ h₄ hxy μ i j
  · rw [h]
    exact subsingleton_negative_odd D n h₁ h₂ h₃ h₄ hxy l i j

/-- The homology of the complex of a curl vanishes outside the cohomological degree zero. -/
theorem subsingleton_crossing_of_ne {i : ℤ} (hi : i ≠ 0) (j : ℤ) : Subsingleton
    ((crossingComplex n (D.positive c) (E.χ₀ c) (E.χ₁ c)).homologyPiece i 0 j) := by
  obtain ⟨μ, h⟩ | ⟨l, h⟩ := crossingComplex_eq D n E c
  · rw [h]
    exact subsingleton_positive_of_ne D n h₁ h₂ h₃ h₄ μ hi j
  · rw [h]
    exact subsingleton_negative_of_ne D n h₁ h₂ h₃ h₄ hxy l hi j

/-- The homology of the complex of a curl in the cohomological degree zero and even parity. -/
theorem finrank_crossing (hσ : ∀ z, z = x ∨ z = y) (j : ℤ) : Module.finrank k
    ((crossingComplex n (D.positive c) (E.χ₀ c) (E.χ₁ c)).homologyPiece 0 0 j) =
      if ∃ a < n, j = 2 * (a : ℤ) + 1 - n then 1 else 0 := by
  have h := crossingComplex_eq D n E c
  generalize crossingComplex n (D.positive c) (E.χ₀ c) (E.χ₁ c) = M at h
  obtain ⟨μ, rfl⟩ | ⟨l, rfl⟩ := h
  · exact finrank_positive D n h₁ h₂ h₃ h₄ hxy hσ μ j
  · exact finrank_negative D n h₁ h₂ h₃ h₄ hσ l j

omit [CharZero k] h₁ h₂ h₃ h₄ hxy in
/-- The homology of a marked diagram with one crossing and without arcs and circles is that of the
complex of the crossing. -/
theorem nonempty_krComplex_equiv [IsEmpty D.A] [IsEmpty D.O] (hC : ∀ c', c' = c) (i : ℤ)
    (e : ZMod 2) (j : ℤ) :
    Nonempty ((crossingComplex n (D.positive c) (E.χ₀ c) (E.χ₁ c)).homologyPiece i e j ≃ₗ[k]
      (D.krComplex k n E).homologyPiece i e j) := by
  have hl : (Finset.univ : Finset (D.C ⊕ D.A ⊕ D.O)).toList = [.inl c] := by
    rw [Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ (.inl c), ?_⟩,
      Finset.toList_singleton]
    rintro (c' | a | o) -
    exacts [congrArg _ (hC c'), isEmptyElim a, isEmptyElim o]
  have key (M : ∀ p, FactorizationComplex (D.grading k) (n + 1) (D.piecePotential k n p))
      (M₀ : FactorizationComplex (D.grading k) (n + 1) (D.piecePotential k n (.inl c)))
      (l : List (D.C ⊕ D.A ⊕ D.O)) (h : l = [.inl c]) (h₀ : M (.inl c) = M₀) :
      Nonempty (M₀.homologyPiece i e j ≃ₗ[k]
        (FactorizationComplex.tensorList _ M l).homologyPiece i e j) := by
    subst h h₀
    exact FactorizationComplex.nonempty_tensorList_homologyPiece_equiv M (.inl c) i e j
  unfold MarkedDiagram.krComplex
  exact key _ _ _ hl rfl

/-- The dimensions of the homology of the unknot with one crossing. -/
theorem finrank_krHomology_curl [NeZero n] [IsEmpty D.A] [IsEmpty D.O] (hC : ∀ c', c' = c)
    (hσ : ∀ z, z = x ∨ z = y) (i j : ℤ) : Module.finrank k (D.krHomology k n E i j) =
      if i = 0 ∧ ∃ a < n, j = 2 * (a : ℤ) + 1 - n then 1 else 0 := by
  refine (FactorizationComplex.finrank_prod_of_subsingleton
    (subsingleton_crossing_odd D n h₁ h₂ h₃ h₄ hxy E i j)
    (nonempty_krComplex_equiv D n E hC i 0 j) (nonempty_krComplex_equiv D n E hC i 1 j)).trans ?_
  by_cases hi : i = 0
  · subst hi
    rw [finrank_crossing D n h₁ h₂ h₃ h₄ hxy E hσ]
    exact if_congr (and_iff_right rfl).symm rfl rfl
  · have := subsingleton_crossing_of_ne D n h₁ h₂ h₃ h₄ hxy E hi j
    rw [if_neg fun h => hi h.1]
    exact Module.finrank_zero_of_subsingleton

/-- The homology of Khovanov and Rozansky of the unknot, drawn with one crossing of either sign, is
that of a circle. -/
theorem krPolynomial_curl [NeZero n] [IsEmpty D.A] [IsEmpty D.O] (hC : ∀ c', c' = c)
    (hσ : ∀ z, z = x ∨ z = y) : D.krPolynomial k n E =
      ∑ a ∈ Finset.range n, AddMonoidAlgebra.single (0, 2 * (a : ℤ) + 1 - n) 1 :=
  poincarePolynomial_eq_sum (finrank_krHomology_curl D n h₁ h₂ h₃ h₄ hxy E hC hσ)

end ComplementaryLemmas.MarkedDiagram
