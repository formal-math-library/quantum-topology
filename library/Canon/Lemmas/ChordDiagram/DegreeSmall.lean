/-
The spaces of chord diagrams of orders zero to three on the circle, over any commutative ring.
-/
import Canon.Lemmas.ChordDiagram.FourTermSmall
import Canon.Lemmas.ChordDiagram.Functional
import Canon.Lemmas.ChordDiagram.OrderCount
import Mathlib.Tactic

/-!
# The spaces of chord diagrams of small orders

Over any nontrivial commutative ring the parts of degree `0`, `1`, `2` and `3` of the space of
chord diagrams on the circle are free of ranks `1`, `1`, `2` and `3` (CDM p.106):

* there is one diagram without chords and one with one chord, and their classes are not zero;
* there are two diagrams with two chords, the four-term relations among them are trivial, and the
  two classes are independent (`ChordDiagram.Space.linearIndependent_twoDiagram`);
* there are five diagrams with three chords (`ChordDiagram.OnCircles.order_eq_three_iff`), every
  four-term combination of them cancels in pairs or is one of the two relations of order three,
  and the classes of `0 0 1 1 2 2`, `0 0 1 2 1 2` and `0 1 0 2 1 2` form a basis
  (`ChordDiagram.Space.linearIndependent_threeDiagram`, `ChordDiagram.Space.degree_three_eq_span`).
-/

namespace ChordDiagram

variable (R : Type*) [CommRing R]

/-- A finite family of vectors on which a family of linear functionals takes the values of the
identity matrix is linearly independent. -/
theorem linearIndependent_of_forall_apply {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module R M] (v : ι → M) (φ : ι → M →ₗ[R] R)
    (h : ∀ i j, φ i (v j) = if j = i then 1 else 0) : LinearIndependent R v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 := congrArg (φ i) hg
  simpa [map_sum, h] using h1

/-! ### Orders zero and one -/

/-- The only chord diagram of order zero on the circle is the diagram without chords. -/
theorem OnCircles.order_eq_zero_iff (D : OnCircles 1) :
    D.order = 0 ↔ D = OnCircles.mk ![[]] (by decide) := by
  rw [← OnCircles.mem_ofOrder,
    show OnCircles.ofOrder 1 0 = {OnCircles.mk ![[]] (by decide)} by decide,
    Finset.mem_singleton]

/-- The only chord diagram of order one on the circle is the diagram with one chord. -/
theorem OnCircles.order_eq_one_iff (D : OnCircles 1) :
    D.order = 1 ↔ D = OnCircles.mk ![[0, 0]] (by decide) := by
  rw [← OnCircles.mem_ofOrder,
    show OnCircles.ofOrder 1 1 = {OnCircles.mk ![[0, 0]] (by decide)} by decide,
    Finset.mem_singleton]

/-- If a chord diagram `E` on the circle is the only one of its order, the part of that degree of
the space of chord diagrams is free of rank one, spanned by the class of `E`. -/
theorem Space.finrank_degree_of_unique [Nontrivial R] {n : ℕ} (E : OnCircles 1)
    (hE : ∀ D : OnCircles 1, D.order = n ↔ D = E) :
    Module.finrank R (Space.degree R 1 n) = 1 := by
  have h : Space.degree R 1 n
      = Submodule.span R (Set.range fun _ : Fin 1 => Space.of R E) := by
    unfold Space.degree
    congr 1
    ext x
    constructor
    · rintro ⟨D, hD, rfl⟩
      exact ⟨0, by rw [(hE D).mp hD]⟩
    · rintro ⟨-, rfl⟩
      exact ⟨E, (hE E).mpr rfl, rfl⟩
  have hli : LinearIndependent R fun _ : Fin 1 => Space.of R E :=
    linearIndependent_of_forall_apply R _ (fun _ => Space.orderCount R 1 n) fun i j => by
      rw [Space.orderCount_of, if_pos ((hE E).mpr rfl), if_pos (Subsingleton.elim j i)]
  rw [h, finrank_span_eq_card hli]
  rfl

/-- The space of chord diagrams of order zero on the circle is free of rank one. -/
theorem Space.finrank_degree_zero [Nontrivial R] : Module.finrank R (Space.degree R 1 0) = 1 :=
  Space.finrank_degree_of_unique R _ OnCircles.order_eq_zero_iff

/-- The space of chord diagrams of order one on the circle is free of rank one:
`dim A₁ᶠʳ = 1`. -/
theorem Space.finrank_degree_one [Nontrivial R] : Module.finrank R (Space.degree R 1 1) = 1 :=
  Space.finrank_degree_of_unique R _ OnCircles.order_eq_one_iff

/-! ### Order two -/

/-- Gauss codes of the two chord diagrams with two chords on one circle: two chords side by
side, and two crossing chords. -/
def twoCode : Fin 2 → List ℕ :=
  ![[0, 0, 1, 1], [0, 1, 0, 1]]

/-- The two words are Gauss codes. -/
theorem isCode_twoCode : ∀ i, IsCode (fun _ : Fin 1 => twoCode i) := by decide

/-- The two chord diagrams with two chords on one circle. -/
def twoDiagram (i : Fin 2) : OnCircles 1 :=
  OnCircles.mk (fun _ => twoCode i) (isCode_twoCode i)

/-- The chord diagrams with two chords on one circle are the two diagrams `twoDiagram i`. -/
theorem OnCircles.order_eq_two_iff (D : OnCircles 1) :
    D.order = 2 ↔ ∃ i, D = twoDiagram i := by
  rw [← OnCircles.mem_ofOrder,
    show OnCircles.ofOrder 1 2 = {twoDiagram 0, twoDiagram 1} by decide,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The classes of the two diagrams with two chords are linearly independent in the space of
chord diagrams. -/
theorem Space.linearIndependent_twoDiagram [Nontrivial R] :
    LinearIndependent R fun i : Fin 2 => Space.of R (twoDiagram i) := by
  obtain ⟨ε, hε⟩ := Space.exists_linearMap_cross R (0 : Fin 1)
  have h0 : ε (Space.of R (twoDiagram 0)) = 0 := by
    rw [show twoDiagram 0 = OnCircles.mk (fun _ => twoCode 0) (isCode_twoCode 0) from rfl, hε,
      if_neg (by decide)]
  have h1 : ε (Space.of R (twoDiagram 1)) = 1 := by
    rw [show twoDiagram 1 = OnCircles.mk (fun _ => twoCode 1) (isCode_twoCode 1) from rfl, hε,
      if_pos (by decide)]
  have c : ∀ i : Fin 2, Space.orderCount R 1 2 (Space.of R (twoDiagram i)) = 1 := fun i => by
    rw [Space.orderCount_of, if_pos ((OnCircles.order_eq_two_iff _).mpr ⟨i, rfl⟩)]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have e1 := congrArg ε hg
  have e2 := congrArg (Space.orderCount R 1 2) hg
  simp only [map_add, map_smul, map_zero, h0, h1, c, smul_eq_mul, mul_one, mul_zero, zero_add]
    at e1 e2
  intro i
  fin_cases i
  · simpa [e1] using e2
  · exact e1

/-- The space of chord diagrams of order two on the circle is free of rank two:
`dim A₂ᶠʳ = 2`. -/
theorem Space.finrank_degree_two [Nontrivial R] : Module.finrank R (Space.degree R 1 2) = 2 := by
  have h : Space.degree R 1 2
      = Submodule.span R (Set.range fun i : Fin 2 => Space.of R (twoDiagram i)) := by
    unfold Space.degree
    congr 1
    ext x
    constructor
    · rintro ⟨D, hD, rfl⟩
      obtain ⟨i, rfl⟩ := (OnCircles.order_eq_two_iff D).mp hD
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, (OnCircles.order_eq_two_iff _).mpr ⟨i, rfl⟩, rfl⟩
  rw [h, finrank_span_eq_card (Space.linearIndependent_twoDiagram R)]
  rfl

/-! ### Order three -/

/-- Gauss codes of the five chord diagrams with three chords on one circle: three chords side by
side; two crossing chords and a chord aside; three parallel chords; one chord crossing the two
others; three chords crossing pairwise. -/
def threeCode : Fin 5 → List ℕ :=
  ![[0, 0, 1, 1, 2, 2], [0, 0, 1, 2, 1, 2], [0, 0, 1, 2, 2, 1], [0, 1, 0, 2, 1, 2],
    [0, 1, 2, 0, 1, 2]]

/-- The five words are Gauss codes. -/
theorem isCode_threeCode : ∀ i, IsCode (fun _ : Fin 1 => threeCode i) := by decide

/-- The five chord diagrams with three chords on one circle, numbered in the lexicographic order
of their least Gauss codes `threeCode`. -/
def threeDiagram (i : Fin 5) : OnCircles 1 :=
  OnCircles.mk (fun _ => threeCode i) (isCode_threeCode i)

/-- The chord diagrams with three chords on one circle are the five diagrams
`threeDiagram i`. -/
theorem OnCircles.order_eq_three_iff (D : OnCircles 1) :
    D.order = 3 ↔ ∃ i, D = threeDiagram i := by
  constructor
  · intro hD
    have h : ∀ D ∈ OnCircles.ofOrder 1 3, D = threeDiagram 0 ∨ D = threeDiagram 1 ∨
        D = threeDiagram 2 ∨ D = threeDiagram 3 ∨ D = threeDiagram 4 := by decide +kernel
    rcases h D ((OnCircles.mem_ofOrder (k := 1) (m := 3) (D := D)).mpr hD) with h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
  · rintro ⟨i, rfl⟩
    rw [threeDiagram, OnCircles.order_mk, Fin.sum_univ_one]
    revert i
    decide

/-- The five diagrams are different from each other. -/
theorem threeDiagram_injective : Function.Injective threeDiagram := by
  have h : ∀ i j : Fin 5, threeDiagram i = threeDiagram j → i = j := by decide +kernel
  exact fun i j hij => h i j hij

/-- The sets of standard codes of the five diagrams. -/
theorem val_threeDiagram :
    (threeDiagram 0).1 = codes ![[0, 0, 1, 1, 2, 2]] ∧
      (threeDiagram 1).1 = codes ![[0, 0, 1, 2, 1, 2]] ∧
      (threeDiagram 2).1 = codes ![[0, 0, 1, 2, 2, 1]] ∧
      (threeDiagram 3).1 = codes ![[0, 1, 0, 2, 1, 2]] ∧
      (threeDiagram 4).1 = codes ![[0, 1, 2, 0, 1, 2]] := by
  have h : (fun _ : Fin 1 => threeCode 0) = ![[0, 0, 1, 1, 2, 2]] ∧
      (fun _ : Fin 1 => threeCode 1) = ![[0, 0, 1, 2, 1, 2]] ∧
      (fun _ : Fin 1 => threeCode 2) = ![[0, 0, 1, 2, 2, 1]] ∧
      (fun _ : Fin 1 => threeCode 3) = ![[0, 1, 0, 2, 1, 2]] ∧
      (fun _ : Fin 1 => threeCode 4) = ![[0, 1, 2, 0, 1, 2]] := by decide
  exact ⟨congrArg codes h.1, congrArg codes h.2.1, congrArg codes h.2.2.1,
    congrArg codes h.2.2.2.1, congrArg codes h.2.2.2.2⟩

/-- The coordinates of the five diagrams: the class of `threeDiagram i` in the space of chord
diagrams is the combination, with the coefficients `threeCoord i j`, of the classes of the
diagrams `threeDiagram 0`, `threeDiagram 1` and `threeDiagram 3`. -/
def threeCoord : Fin 5 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 1], ![0, -1, 2]]

/-- The numbers of the three diagrams whose classes form a basis. -/
def threeBasisIndex : Fin 3 → Fin 5 :=
  ![0, 1, 3]

/-- The function on the chord diagrams on the circle that takes the values `p j` on the three
diagrams of the basis, the combination of these values with the coordinates of the diagram on
each of the five diagrams with three chords, and zero on the diagrams of the other orders. -/
def weightThree (p : Fin 3 → R) (D : OnCircles 1) : R :=
  ∑ i : Fin 5, if D = threeDiagram i then ∑ j, (threeCoord i j : R) * p j else 0

/-- The value of the function on one of the five diagrams. -/
theorem weightThree_threeDiagram (p : Fin 3 → R) (i : Fin 5) :
    weightThree R p (threeDiagram i) = ∑ j, (threeCoord i j : R) * p j := by
  unfold weightThree
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro i' _ hi'
    rw [if_neg fun h => hi' (threeDiagram_injective h).symm]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The function vanishes on the diagrams whose order is not three. -/
theorem weightThree_of_order_ne (p : Fin 3 → R) {D : OnCircles 1} (hD : D.order ≠ 3) :
    weightThree R p D = 0 := by
  unfold weightThree
  refine Finset.sum_eq_zero fun i _ => if_neg ?_
  rintro rfl
  exact hD ((OnCircles.order_eq_three_iff _).mpr ⟨i, rfl⟩)

/-- Every four-term combination of chord diagrams of order three on the circle cancels in pairs
or is, up to sign, one of the two relations of order three. So the functions `weightThree p`
vanish on the four-term relations. -/
theorem linearCombination_weightThree_eq_zero (p : Fin 3 → R) {x : OnCircles 1 →₀ R}
    (hx : x ∈ fourTerm R 1) : Finsupp.linearCombination R (weightThree R p) x = 0 := by
  have v₀ : weightThree R p (threeDiagram 0) = p 0 := by
    rw [weightThree_threeDiagram]; simp [threeCoord, Fin.sum_univ_three]
  have v₁ : weightThree R p (threeDiagram 1) = p 1 := by
    rw [weightThree_threeDiagram]; simp [threeCoord, Fin.sum_univ_three]
  have v₂ : weightThree R p (threeDiagram 2) = p 0 := by
    rw [weightThree_threeDiagram]; simp [threeCoord, Fin.sum_univ_three]
  have v₃ : weightThree R p (threeDiagram 3) = p 2 := by
    rw [weightThree_threeDiagram]; simp [threeCoord, Fin.sum_univ_three]
  have v₄ : weightThree R p (threeDiagram 4) = -p 1 + 2 * p 2 := by
    rw [weightThree_threeDiagram]; simp [threeCoord, Fin.sum_univ_three]
  have hle : fourTerm R 1 ≤ LinearMap.ker (Finsupp.linearCombination R (weightThree R p)) := by
    apply Submodule.span_le.mpr
    rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
    obtain ⟨l, b', g₁, g₂, g₃, g₄, hl, hb', hi₁, hi₂, hne', ha, e₁, e₂, e₃, e₄⟩ :=
      exists_standard_form w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul]
    rw [e₁, e₂, e₃, e₄]
    by_cases hlen : l.length = 5
    · rcases l with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, t⟩⟩⟩⟩⟩⟩ <;>
        simp only [List.length_cons, List.length_nil] at hlen <;> try omega
      have h0 : x₀ = 0 := Nat.le_zero.mp (hl 0 (by simp))
      have h1 : x₁ < 2 := Nat.lt_succ_of_le (hl 1 (by simp))
      have h2 : x₂ < 3 := Nat.lt_succ_of_le (hl 2 (by simp))
      have h3 : x₃ < 4 := Nat.lt_succ_of_le (hl 3 (by simp))
      have h4 : x₄ < 5 := Nat.lt_succ_of_le (hl 4 (by simp))
      subst h0
      have hcl := standard_form_three ⟨x₁, h1⟩ ⟨x₂, h2⟩ ⟨x₃, h3⟩ ⟨x₄, h4⟩ ⟨b', hb'⟩ ⟨i₁, hi₁⟩
        ⟨i₂, hi₂⟩ (fun h => hne' (congrArg Fin.val h)) ha g₁
      rcases hcl with ⟨e14, e23⟩ | ⟨e23, ⟨k₁, k₄⟩ | ⟨k₁, k₄⟩⟩ | ⟨e14, ⟨k₂, k₃⟩ | ⟨k₂, k₃⟩⟩ |
        ⟨k₂, k₄, ⟨k₁, k₃⟩ | ⟨k₁, k₃⟩⟩ | ⟨k₁, k₃, ⟨k₂, k₄⟩ | ⟨k₂, k₄⟩⟩
      · rw [show OnCircles.mk _ g₁ = OnCircles.mk _ g₄ from Subtype.ext e14,
          show OnCircles.mk _ g₂ = OnCircles.mk _ g₃ from Subtype.ext e23]
        ring
      · rw [show OnCircles.mk _ g₂ = OnCircles.mk _ g₃ from Subtype.ext e23,
          show OnCircles.mk _ g₁ = threeDiagram 0 from
            Subtype.ext (k₁.trans val_threeDiagram.1.symm),
          show OnCircles.mk _ g₄ = threeDiagram 2 from
            Subtype.ext (k₄.trans val_threeDiagram.2.2.1.symm), v₀, v₂]
        ring
      · rw [show OnCircles.mk _ g₂ = OnCircles.mk _ g₃ from Subtype.ext e23,
          show OnCircles.mk _ g₁ = threeDiagram 2 from
            Subtype.ext (k₁.trans val_threeDiagram.2.2.1.symm),
          show OnCircles.mk _ g₄ = threeDiagram 0 from
            Subtype.ext (k₄.trans val_threeDiagram.1.symm), v₀, v₂]
        ring
      · rw [show OnCircles.mk _ g₁ = OnCircles.mk _ g₄ from Subtype.ext e14,
          show OnCircles.mk _ g₂ = threeDiagram 0 from
            Subtype.ext (k₂.trans val_threeDiagram.1.symm),
          show OnCircles.mk _ g₃ = threeDiagram 2 from
            Subtype.ext (k₃.trans val_threeDiagram.2.2.1.symm), v₀, v₂]
        ring
      · rw [show OnCircles.mk _ g₁ = OnCircles.mk _ g₄ from Subtype.ext e14,
          show OnCircles.mk _ g₂ = threeDiagram 2 from
            Subtype.ext (k₂.trans val_threeDiagram.2.2.1.symm),
          show OnCircles.mk _ g₃ = threeDiagram 0 from
            Subtype.ext (k₃.trans val_threeDiagram.1.symm), v₀, v₂]
        ring
      · rw [show OnCircles.mk _ g₁ = threeDiagram 1 from
            Subtype.ext (k₁.trans val_threeDiagram.2.1.symm),
          show OnCircles.mk _ g₂ = threeDiagram 3 from
            Subtype.ext (k₂.trans val_threeDiagram.2.2.2.1.symm),
          show OnCircles.mk _ g₃ = threeDiagram 4 from
            Subtype.ext (k₃.trans val_threeDiagram.2.2.2.2.symm),
          show OnCircles.mk _ g₄ = threeDiagram 3 from
            Subtype.ext (k₄.trans val_threeDiagram.2.2.2.1.symm), v₁, v₃, v₄]
        ring
      · rw [show OnCircles.mk _ g₁ = threeDiagram 4 from
            Subtype.ext (k₁.trans val_threeDiagram.2.2.2.2.symm),
          show OnCircles.mk _ g₂ = threeDiagram 3 from
            Subtype.ext (k₂.trans val_threeDiagram.2.2.2.1.symm),
          show OnCircles.mk _ g₃ = threeDiagram 1 from
            Subtype.ext (k₃.trans val_threeDiagram.2.1.symm),
          show OnCircles.mk _ g₄ = threeDiagram 3 from
            Subtype.ext (k₄.trans val_threeDiagram.2.2.2.1.symm), v₁, v₃, v₄]
        ring
      · rw [show OnCircles.mk _ g₁ = threeDiagram 3 from
            Subtype.ext (k₁.trans val_threeDiagram.2.2.2.1.symm),
          show OnCircles.mk _ g₂ = threeDiagram 1 from
            Subtype.ext (k₂.trans val_threeDiagram.2.1.symm),
          show OnCircles.mk _ g₃ = threeDiagram 3 from
            Subtype.ext (k₃.trans val_threeDiagram.2.2.2.1.symm),
          show OnCircles.mk _ g₄ = threeDiagram 4 from
            Subtype.ext (k₄.trans val_threeDiagram.2.2.2.2.symm), v₁, v₃, v₄]
        ring
      · rw [show OnCircles.mk _ g₁ = threeDiagram 3 from
            Subtype.ext (k₁.trans val_threeDiagram.2.2.2.1.symm),
          show OnCircles.mk _ g₂ = threeDiagram 4 from
            Subtype.ext (k₂.trans val_threeDiagram.2.2.2.2.symm),
          show OnCircles.mk _ g₃ = threeDiagram 3 from
            Subtype.ext (k₃.trans val_threeDiagram.2.2.2.1.symm),
          show OnCircles.mk _ g₄ = threeDiagram 1 from
            Subtype.ext (k₄.trans val_threeDiagram.2.1.symm), v₁, v₃, v₄]
        ring
    · have h2 := (two_le_order_of_standard_form g₁ hi₁ hi₂ hne').2
      rw [weightThree_of_order_ne R p (by rw [OnCircles.order_mk_insertIdx hi₁.le]; omega),
        weightThree_of_order_ne R p (by rw [OnCircles.order_mk_insertIdx hi₁]; omega),
        weightThree_of_order_ne R p (by rw [OnCircles.order_mk_insertIdx hi₂.le]; omega),
        weightThree_of_order_ne R p (by rw [OnCircles.order_mk_insertIdx hi₂]; omega)]
      simp
  exact LinearMap.mem_ker.mp (hle hx)

/-- The linear functional on the space of chord diagrams that takes the value of `weightThree p`
on the class of every diagram. -/
noncomputable def Space.weightThree (p : Fin 3 → R) : Space R 1 →ₗ[R] R :=
  (fourTerm R 1).liftQ (Finsupp.linearCombination R (ChordDiagram.weightThree R p)) fun _ hx =>
    LinearMap.mem_ker.mpr (linearCombination_weightThree_eq_zero R p hx)

/-- The value of the functional on the class of a diagram. -/
theorem Space.weightThree_of (p : Fin 3 → R) (D : OnCircles 1) :
    Space.weightThree R p (Space.of R D) = ChordDiagram.weightThree R p D := by
  show (fourTerm R 1).liftQ _ _ (Submodule.Quotient.mk (Finsupp.single D 1)) = _
  rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

/-- The classes of the three diagrams of the basis are linearly independent. -/
theorem Space.linearIndependent_threeDiagram :
    LinearIndependent R fun j : Fin 3 => Space.of R (threeDiagram (threeBasisIndex j)) :=
  linearIndependent_of_forall_apply R _ (fun i => Space.weightThree R (Pi.single i 1))
    fun i j => by
      rw [Space.weightThree_of, weightThree_threeDiagram]
      fin_cases i <;> fin_cases j <;> simp [threeCoord, threeBasisIndex, Fin.sum_univ_three]

/-- The first four-term relation of order three: three chords side by side and three parallel
chords have the same class. -/
theorem Space.of_threeDiagram_two : Space.of R (threeDiagram 2) = Space.of R (threeDiagram 0) := by
  have h₁ : IsCode (insertAt ![[0, 1, 1, 2, 0]] 0 0 2) := by decide
  have h₂ : IsCode (insertAfter ![[0, 1, 1, 2, 0]] 0 0 2) := by decide
  have h₃ : IsCode (insertAt ![[0, 1, 1, 2, 0]] 0 4 2) := by decide
  have h₄ : IsCode (insertAfter ![[0, 1, 1, 2, 0]] 0 4 2) := by decide
  have h := Space.of_sub_of_add_of_sub_of R ![[0, 1, 1, 2, 0]] 0 2 0 0 0 4 h₁ h₂ h₃ h₄
    (by decide) (by decide) (by decide)
  have e0 : OnCircles.mk _ h₁ = threeDiagram 1 := Subtype.ext (show codes _ = codes _ by decide)
  have e1 : OnCircles.mk _ h₂ = threeDiagram 2 := Subtype.ext (show codes _ = codes _ by decide)
  have e2 : OnCircles.mk _ h₃ = threeDiagram 0 := Subtype.ext (show codes _ = codes _ by decide)
  have e3 : OnCircles.mk _ h₄ = threeDiagram 1 := Subtype.ext (show codes _ = codes _ by decide)
  rw [e0, e1, e2, e3] at h
  rw [← sub_eq_zero, ← neg_eq_zero, ← h]
  abel

/-- The second four-term relation of order three: the class of three chords crossing pairwise is
twice the class of one chord crossing the two others minus the class of two crossing chords with
a chord aside. -/
theorem Space.of_threeDiagram_four :
    Space.of R (threeDiagram 4)
      = (2 : ℤ) • Space.of R (threeDiagram 3) - Space.of R (threeDiagram 1) := by
  have h₁ : IsCode (insertAt ![[1, 0, 1, 0, 2]] 0 0 2) := by decide
  have h₂ : IsCode (insertAfter ![[1, 0, 1, 0, 2]] 0 0 2) := by decide
  have h₃ : IsCode (insertAt ![[1, 0, 1, 0, 2]] 0 2 2) := by decide
  have h₄ : IsCode (insertAfter ![[1, 0, 1, 0, 2]] 0 2 2) := by decide
  have h := Space.of_sub_of_add_of_sub_of R ![[1, 0, 1, 0, 2]] 1 2 0 0 0 2 h₁ h₂ h₃ h₄
    (by decide) (by decide) (by decide)
  have e0 : OnCircles.mk _ h₁ = threeDiagram 1 := Subtype.ext (show codes _ = codes _ by decide)
  have e1 : OnCircles.mk _ h₂ = threeDiagram 3 := Subtype.ext (show codes _ = codes _ by decide)
  have e2 : OnCircles.mk _ h₃ = threeDiagram 4 := Subtype.ext (show codes _ = codes _ by decide)
  have e3 : OnCircles.mk _ h₄ = threeDiagram 3 := Subtype.ext (show codes _ = codes _ by decide)
  rw [e0, e1, e2, e3] at h
  rw [← sub_eq_zero, ← h]
  abel

/-- The part of degree three of the space of chord diagrams on the circle is spanned by the
classes of the three diagrams of the basis. -/
theorem Space.degree_three_eq_span : Space.degree R 1 3 =
    Submodule.span R
      (Set.range fun j : Fin 3 => Space.of R (threeDiagram (threeBasisIndex j))) := by
  have hB : ∀ j : Fin 3, Space.of R (threeDiagram (threeBasisIndex j)) ∈
      Submodule.span R
        (Set.range fun j : Fin 3 => Space.of R (threeDiagram (threeBasisIndex j))) :=
    fun j => Submodule.subset_span ⟨j, rfl⟩
  unfold Space.degree
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨D, hD, rfl⟩
    obtain ⟨i, rfl⟩ := (OnCircles.order_eq_three_iff D).mp hD
    show Space.of R (threeDiagram i) ∈ _
    fin_cases i
    · exact hB 0
    · exact hB 1
    · show Space.of R (threeDiagram 2) ∈ _
      rw [Space.of_threeDiagram_two]
      exact hB 0
    · exact hB 2
    · show Space.of R (threeDiagram 4) ∈ _
      rw [Space.of_threeDiagram_four]
      exact sub_mem (zsmul_mem (hB 2) 2) (hB 1)
  · apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨_, (OnCircles.order_eq_three_iff _).mpr ⟨_, rfl⟩, rfl⟩

/-- The space of chord diagrams of order three on the circle is free of rank three:
`dim A₃ᶠʳ = 3`. -/
theorem Space.finrank_degree_three [Nontrivial R] :
    Module.finrank R (Space.degree R 1 3) = 3 := by
  rw [Space.degree_three_eq_span, finrank_span_eq_card (Space.linearIndependent_threeDiagram R)]
  rfl

end ChordDiagram
