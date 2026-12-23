import Canon.Jacobi.Wheeling
import Canon.Jacobi.WheelDiagram.Sanity
import Canon.Jacobi.Algebra
import Canon.Jacobi.Glue.Sanity
import Canon.Jacobi.Product.Sanity
import Canon.Jacobi.SymmetrizationAt.Sanity
import Canon.Lemmas.Jacobi.SO3Weight
import Canon.Lemmas.Jacobi.GlueInto
import Canon.Lemmas.Jacobi.GlueStrut
import Canon.Lemmas.Jacobi.DiffOpMul
import Canon.Lemmas.Jacobi.VogelLadder
import Canon.Lemmas.Jacobi.WheelingExp
import Canon.Lemmas.NumberTheory.ModifiedBernoulli

/-!
# Tests for the diagrammatic differential operators and the wheeling map

* The diagrammatic differential operators: on the classes of two open diagrams `∂_C` is the sum
  over the ways of gluing; the operator of the unit is the identity, also on the unit;
  `∂_{w₂}` of two struts is `8 w₂`; a strut glued onto a strut closes a circle and is not
  counted, and the operator of the strut sends two struts to eight struts, each way of gluing
  counting once; only legs of the chosen colour are used; the operator of a product is the
  composite of the operators, `∂_{c₁ c₂} = ∂_{c₁} ∘ ∂_{c₂}`, so that the operators of any two
  elements commute; the operator of a combination of diagrams with `d` legs and `d` trivalent
  vertices vanishes on diagrams with fewer legs, lowers the number of legs by `d` and preserves
  the degree.
* Operators of wheels: `∂_{w₀}` is the identity; `∂_{w_n}` vanishes on diagrams with fewer than
  `n` legs, as in `∂_{w₄} (w₂) = 0`, and on `w_n` itself; it lowers the number of legs by `n` and
  preserves the degree; `∂_{w₂} (w₄)` is a combination of two diagrams with coefficients `8`
  and `4`, which is ten times the first of them; at one of two colours, `∂_{w₂}` of two struts that each have one leg of that colour
  is twice the wheel `w₂` with both legs of the other colour.
* The wheels element: its terms of degree `0`, `1`, `2` are `1`, `0`, `w₂ / 48`, its term of
  degree `4` is `w₂² / 4608 - w₄ / 5760`, where the exponential first shows, and its term of
  degree `6` is `w₆ / 362880 - w₂ w₄ / 276480 + w₂³ / 663552`; it has no terms of odd degree;
  its term of degree `d` is made of diagrams with `d` legs and `d` trivalent vertices.
* The wheeling map: the terms of the wheels element beyond the number of legs do not matter; the
  map fixes the diagrams with at most one leg and the strut, and sends two struts to two struts
  plus `w₂ / 6`; it preserves the degree, is the identity up to diagrams with fewer legs, and is
  bijective; it is the exponential of the operator `∑ b_m ∂_{w_m}`, and the operator of the
  inverse of the wheels element is its inverse; at one of two colours it sends two struts that
  each have one leg of that colour to themselves plus `1 / 24` times the wheel `w₂` with both
  legs of the other colour, which is not zero: the term of the wheels element with as many
  legs as the diagram has of that colour acts.
* The wheeling map followed by the symmetrization map: it sends the strut to the circle with one
  chord and two struts to the circle with two chords side by side, so it carries the square of
  the strut to the square of its image, which the symmetrization map alone does not.
* Two colours with link relations: at the first colour the wheeling map sends a strut of that
  colour together with an edge between the two colours to themselves plus `1 / 12` times the
  wheel `w₂` with one leg of each colour, which the link relations kill; the wheeling map
  followed by the symmetrization map then carries the disjoint union of the strut and the edge
  to the connected sum of their images, a case of the law `Φ_x (b ⊔ u) = Φ b # Φ_x u` in which
  both colours and the link relations enter.
-/

namespace Jacobi

namespace WheelingSanity

open GlueSanity WheelSanity

/-! ### The diagrammatic differential operators -/

/-- On the classes of two open diagrams `C` and `D` the operator `∂_C` is the sum, over the ways
of gluing all the legs of `C` to distinct legs of `D`, of the classes of the diagrams obtained,
those with a connected component without legs left out. -/
theorem diffOp_of_of_open (k : Type*) [CommRing k] [Invertible (2 : k)]
    (C D : TangleDiagram Unit) :
    diffOp k () (Or.inl rfl) (TangleSpace.of k _ C) (TangleSpace.of k open1 D)
      = ∑ φ : C.L ↪ D.L,
        if h : C.GlueAdmissible D φ then TangleSpace.of k open1 (C.glueInto D φ h) else 0 := by
  rw [diffOp_of_of]
  unfold TangleDiagram.diffOp
  refine Finset.sum_congr rfl fun φ _ => ?_
  by_cases h : C.GlueAdmissible D φ
  · rw [dif_pos h]
    exact dif_pos ⟨fun l => (D.legs_cover (φ l)).elim fun _ hl => hl, h⟩
  · rw [dif_neg h]
    exact dif_neg fun h' => h h'.2

/-- The operator of the unit of the algebra of open diagrams is the identity. -/
theorem diffOp_one (k : Type*) [CommRing k] [Invertible (2 : k)] {S : Type} {κ : S → SiteKind}
    (s : S) (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (x : TangleSpace k κ) : diffOp k s hs 1 x = x := by
  have h : diffOp k s hs 1 = LinearMap.id := TangleSpace.hom_ext fun D => by
    have : IsEmpty (TangleDiagram.empty Unit).V := inferInstanceAs (IsEmpty Empty)
    have : IsEmpty (TangleDiagram.empty Unit).L := inferInstanceAs (IsEmpty Empty)
    rw [OpenSpace.one_def, diffOp_of_of, TangleDiagram.diffOp_of_isEmpty]
    rfl
  rw [h, LinearMap.id_apply]

/-- The operator of the unit does not vanish on the unit: the empty diagram has no more legs
than the empty diagram, and yet the value is not zero. -/
theorem diffOp_one_one_ne_zero :
    diffOp ℚ () (Or.inl rfl) (1 : OpenSpace ℚ) (1 : OpenSpace ℚ) ≠ 0 := by
  rw [diffOp_one, OpenSpace.one_def]
  exact TangleSpace.of_ne_zero_of_card_eq_zero ℚ _ (TangleDiagram.empty Unit) rfl

/-- The value of `∂_{w₂}` on two struts is `8 w₂`: of the twelve ways of gluing the two legs of
the wheel `w₂` to two of the four legs, exactly the eight that use both struts count, the other
four leaving a component without legs; each of the eight gives `w₂`. -/
theorem diffOp_wheel_two_twoStruts :
    (∀ (a b : Fin 4) (h : a ≠ b),
      (wheelDiagram 2).GlueAdmissible twoStruts
        (gluing (wheelDiagram 2) twoStruts ![a, b] (injective_pair h)) ↔ partner a ≠ b) ∧
    diffOp ℚ () (Or.inl rfl) (wheel ℚ 2) (TangleSpace.of ℚ _ twoStruts) = 8 • wheel ℚ 2 :=
  ⟨diffOp_wheel_twoStruts.1,
    (diffOp_of_of ℚ () (Or.inl rfl) (wheelDiagram 2) twoStruts).trans diffOp_wheel_twoStruts.2⟩

/-- A strut glued onto a strut closes a circle: neither of the two ways of gluing counts, and
the operator of the strut vanishes on the strut. -/
theorem diffOp_strut_strut :
    (∀ (a b : Fin 2) (h : a ≠ b),
      ¬ strut.GlueAdmissible strut (gluing strut strut ![a, b] (injective_pair h))) ∧
    diffOp ℚ () (Or.inl rfl) (TangleSpace.of ℚ _ strut) (TangleSpace.of ℚ open1 strut) = 0 :=
  ⟨GlueSanity.diffOp_strut_strut.1,
    (diffOp_of_of ℚ () (Or.inl rfl) strut strut).trans GlueSanity.diffOp_strut_strut.2⟩

/-- The operator of the strut on two struts, here the two chords side by side read as an open
diagram: of the twelve ways of gluing the two legs of the strut to two of the four legs, the
eight that use both struts count, each once, and each gives a strut; the other four close a
circle. -/
theorem diffOp_strut_parallelChords :
    diffOp ℚ () (Or.inl rfl) (TangleSpace.of ℚ _ SmallDiagram.strut)
        (TangleSpace.of ℚ (fun _ : Unit => SiteKind.asterisk) SmallDiagram.parallelChords)
      = 8 • TangleSpace.of ℚ _ SmallDiagram.strut :=
  (diffOp_of_of ℚ () (Or.inl rfl) SmallDiagram.strut SmallDiagram.parallelChords).trans
    (SmallDiagram.diffOp_strut_parallelChords ℚ _)

/-- Only legs of the chosen colour are used: when the two legs of that colour are the ends of
one strut, the strut cannot be glued to them, although legs of the other colour are there. -/
theorem diffOp_strut_sortedStruts :
    diffOp ℚ true (Or.inl rfl) (TangleSpace.of ℚ _ strut) (TangleSpace.of ℚ open2 sortedStruts)
      = 0 :=
  (diffOp_of_of ℚ true (Or.inl rfl) strut sortedStruts).trans GlueSanity.diffOp_strut_sortedStruts

/-- The operator of the strut at the colour `true`, on two struts that each have one leg of
that colour: the strut can be glued to these two legs only, in two ways, and a strut with two
legs of the other colour is left. -/
theorem diffOp_strut_mixedStruts :
    (∀ (a b : Fin 4) (h : a ≠ b),
      ((∀ l, (⟨![a, b], injective_pair h⟩ : Fin 2 ↪ Fin 4) l ∈ mixedStruts.legs true) ∧
        strut.GlueAdmissible mixedStruts (gluing strut mixedStruts ![a, b] (injective_pair h)))
        ↔ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧
    diffOp ℚ true (Or.inl rfl) (TangleSpace.of ℚ _ strut) (TangleSpace.of ℚ open2 mixedStruts)
      = 2 • TangleSpace.of ℚ open2 falseStrut :=
  ⟨GlueSanity.diffOp_strut_mixedStruts.1,
    (diffOp_of_of ℚ true (Or.inl rfl) strut mixedStruts).trans
      GlueSanity.diffOp_strut_mixedStruts.2⟩

/-- The operator of a product is the composite of the operators: `∂_{c₁ c₂} = ∂_{c₁} ∘ ∂_{c₂}`
for all `c₁` and `c₂` in the algebra of open diagrams, whose product is the disjoint union.
Gluing the legs of `c₂` first and the legs of `c₁` next, to legs that stayed free, gives each
way of gluing the legs of the disjoint union exactly once. -/
theorem diffOp_mul (k : Type*) [CommRing k] [Invertible (2 : k)] {S : Type} {κ : S → SiteKind}
    (s : S) (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (c₁ c₂ : OpenSpace k) (x : TangleSpace k κ) :
    diffOp k s hs (c₁ * c₂) x = diffOp k s hs c₁ (diffOp k s hs c₂ x) :=
  LinearMap.congr_fun (_root_.Jacobi.diffOp_mul k s hs c₁ c₂) x

/-- The operators of any two elements of the algebra of open diagrams commute. -/
theorem diffOp_comm (k : Type*) [CommRing k] [Invertible (2 : k)] {S : Type} {κ : S → SiteKind}
    (s : S) (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (c₁ c₂ : OpenSpace k) (x : TangleSpace k κ) :
    diffOp k s hs c₁ (diffOp k s hs c₂ x) = diffOp k s hs c₂ (diffOp k s hs c₁ x) := by
  rw [← diffOp_mul, ← diffOp_mul, mul_comm]

section

variable (k : Type*) [CommRing k] [Invertible (2 : k)] {S : Type} {κ : S → SiteKind} (s : S)
  (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) {d : ℕ} {c : OpenSpace k}
  (hc : c ∈ OpenSpace.balancedPart k d) (D : TangleDiagram S)

include hc

/-- The operator of a combination of diagrams with `d` legs vanishes on a diagram that has fewer
than `d` legs at the site. -/
theorem diffOp_eq_zero_of_numLegs_lt (h : D.numLegs s < d) :
    diffOp k s hs c (TangleSpace.of k κ D) = 0 := by
  refine OpenSpace.balancedPart_le_comap ((diffOp k s hs).flip (TangleSpace.of k κ D)) ⊥ d
    (fun C _ hL => ?_) hc
  rw [LinearMap.flip_apply, diffOp_of_of, Submodule.mem_bot]
  exact TangleDiagram.diffOp_eq_zero_of_numLegs_lt C D k κ s (hL ▸ h)

/-- The operator of a combination of diagrams with `d > 0` legs vanishes on a diagram that has
no more than `d` legs in all: gluing would use up all legs. -/
theorem diffOp_eq_zero_of_card_le (hd : 0 < d) (h : Fintype.card D.L ≤ d) :
    diffOp k s hs c (TangleSpace.of k κ D) = 0 := by
  refine OpenSpace.balancedPart_le_comap ((diffOp k s hs).flip (TangleSpace.of k κ D)) ⊥ d
    (fun C _ hL => ?_) hc
  rw [LinearMap.flip_apply, diffOp_of_of, Submodule.mem_bot]
  exact GlueSanity.diffOp_eq_zero_of_card_le k κ s C D
    (Fintype.card_pos_iff.mp (hL ▸ hd)) (hL ▸ h)

/-- The operator of a combination of diagrams with `d` legs lowers the number of legs at the
site by `d`. -/
theorem diffOp_mem_legsLE {n : ℕ} (h : D.numLegs s ≤ n + d) :
    diffOp k s hs c (TangleSpace.of k κ D) ∈ TangleSpace.legsLE k κ s n := by
  refine OpenSpace.balancedPart_le_comap ((diffOp k s hs).flip (TangleSpace.of k κ D))
    (TangleSpace.legsLE k κ s n) d (fun C _ hL => ?_) hc
  rw [LinearMap.flip_apply, diffOp_of_of]
  exact TangleDiagram.diffOp_mem_legsLE C D k κ s (hL ▸ h)

/-- The operator of a combination of diagrams with as many trivalent vertices as legs preserves
the degree. -/
theorem diffOp_mem_degreePart :
    diffOp k s hs c (TangleSpace.of k κ D) ∈ TangleSpace.degreePart k κ D.degree := by
  refine OpenSpace.balancedPart_le_comap ((diffOp k s hs).flip (TangleSpace.of k κ D))
    (TangleSpace.degreePart k κ D.degree) d (fun C hV hL => ?_) hc
  rw [LinearMap.flip_apply, diffOp_of_of]
  exact TangleDiagram.diffOp_mem_degreePart C D k κ s (hV.trans hL.symm)

end

/-! ### Operators of wheels -/

section

variable (k : Type*) [CommRing k] [Invertible (2 : k)] {S : Type} {κ : S → SiteKind} (s : S)
  (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)

/-- The operator of the wheel without spokes is the identity. -/
theorem diffOp_wheel_zero (x : TangleSpace k κ) : diffOp k s hs (wheel k 0) x = x := by
  rw [wheel_zero, diffOp_one]

/-- The operator `∂_{w_n}` vanishes on a diagram with fewer than `n` legs at the site. -/
theorem diffOp_wheel_eq_zero_of_numLegs_lt (n : ℕ) (D : TangleDiagram S)
    (h : D.numLegs s < n) : diffOp k s hs (wheel k n) (TangleSpace.of k κ D) = 0 :=
  diffOp_eq_zero_of_numLegs_lt k s hs (wheel_mem_balancedPart k n) D h

/-- The operator `∂_{w_n}` lowers the number of legs at the site by `n`: a diagram with at most
`m + n` legs there goes to a combination of diagrams with at most `m` legs there. -/
theorem diffOp_wheel_mem_span_numLegs_le (n m : ℕ) (D : TangleDiagram S)
    (h : D.numLegs s ≤ m + n) :
    diffOp k s hs (wheel k n) (TangleSpace.of k κ D)
      ∈ Submodule.span k {x | ∃ E : TangleDiagram S, E.numLegs s ≤ m ∧ x = TangleSpace.of k κ E} :=
  diffOp_mem_legsLE k s hs (wheel_mem_balancedPart k n) D h

/-- The operator `∂_{w_n}` preserves the degree: the wheel `w_n` brings `n` trivalent vertices
and uses up `n` legs. -/
theorem diffOp_wheel_mem_degreePart (n : ℕ) (D : TangleDiagram S) :
    diffOp k s hs (wheel k n) (TangleSpace.of k κ D) ∈ TangleSpace.degreePart k κ D.degree :=
  diffOp_mem_degreePart k s hs (wheel_mem_balancedPart k n) D

/-- The operator `∂_{w_n}` with `n > 0` vanishes on the wheel `w_n` itself: all legs would be
used up. -/
theorem diffOp_wheel_self (n : ℕ) (hn : 0 < n) :
    diffOp k () (Or.inl rfl) (wheel k n) (wheel k n) = 0 :=
  diffOp_eq_zero_of_card_le k () (Or.inl rfl) (wheel_mem_balancedPart k n) (wheelDiagram n) hn
    (Fintype.card_fin n).le

end

/-- The value `∂_{w₂} (w₄)`: each of the twelve ways of gluing the two legs of `w₂` to two of
the four legs of `w₄` counts; the value is eight times the diagram in which `w₂` sits on two
neighbouring spokes of `w₄` plus four times the diagram in which it sits on two opposite
spokes. -/
theorem diffOp_wheel_two_wheel_four :
    (∀ (a b : Fin 4) (h : a ≠ b),
      (wheelDiagram 2).GlueAdmissible (wheelDiagram 4)
        (gluing (wheelDiagram 2) (wheelDiagram 4) ![a, b] (injective_pair h))) ∧
    diffOp ℚ () (Or.inl rfl) (wheel ℚ 2) (wheel ℚ 4)
      = 8 • TangleSpace.of ℚ _ wheelOnSide + 4 • TangleSpace.of ℚ _ wheelAcross :=
  ⟨GlueSanity.diffOp_wheel_two_wheel_four.1,
    (diffOp_of_of ℚ () (Or.inl rfl) (wheelDiagram 2) (wheelDiagram 4)).trans
      GlueSanity.diffOp_wheel_two_wheel_four.2⟩

open Equiv Diagram in
/-- Two graphs on the vertices of `wheelOnSide` have the same class if renaming the vertices and
permuting the slots, by permutations with signs of product `1`, carries one to the other. -/
theorem cls_eq_of_pair {G H : Diagram (Fin 2 ⊕ Fin 4) (Fin 2)} (e : Perm (Fin 2 ⊕ Fin 4))
    (σ : Fin 2 ⊕ Fin 4 → Perm (Fin 3)) (hσ : ∏ v, Perm.sign (σ v) = 1)
    (h : ∀ x, (G.relabel e).pair x = (H.conj (slotsPerm (Fin 2) σ)).pair x) :
    G.cls ℚ = H.cls ℚ := by
  rw [← cls_relabel G e, Diagram.ext h, cls_conj_slotsPerm_of_sign hσ]

open Equiv Diagram in
/-- The small wheel on two neighbouring spokes is twice the small wheel on two opposite spokes.
The IHX relation at a spoke of the small wheel makes each of them twice the graph with a triangle
in place of the small wheel; at the side of the rim next to it, it makes the first of these two
graphs twice the second. -/
theorem cls_wheelOnSide : wheelOnSide.graph.cls ℚ = 2 • wheelAcross.graph.cls ℚ := by
  set t : Perm (HalfEdge (Fin 2 ⊕ Fin 4) (Fin 2)) :=
    swap (Sum.inl (Sum.inl 0, 2)) (Sum.inl (Sum.inr 0, 1))
  have hA : wheelAcross.graph.cls ℚ = 2 • (wheelAcross.graph.conj t).cls ℚ := by
    rw [two_smul, cls_ihx wheelAcross.graph (v := Sum.inl 0) (w := Sum.inr 0) (by decide)
      (by decide)]
    exact congrArg _ (cls_eq_of_pair (swap (Sum.inl 0) (Sum.inr 0))
      (Sum.elim ![swap 1 2, swap 1 2] 1) (by decide) (by decide))
  have hX : wheelOnSide.graph.cls ℚ = 2 • (wheelOnSide.graph.conj t).cls ℚ := by
    rw [two_smul, cls_ihx wheelOnSide.graph (v := Sum.inl 0) (w := Sum.inr 0) (by decide)
      (by decide)]
    exact congrArg _ (cls_eq_of_pair (swap (Sum.inl 0) (Sum.inr 0))
      (Sum.elim ![swap 1 2, swap 1 2] 1) (by decide) (by decide))
  have hU : (wheelOnSide.graph.conj t).cls ℚ = 2 • (wheelAcross.graph.conj t).cls ℚ := by
    rw [← cls_conj_slotsPerm_of_sign (σ := Sum.elim 1
        ![1, swap 1 2 * swap 0 1, swap 0 1 * swap 1 2, 1]) (by decide), two_smul,
      cls_ihx _ (v := Sum.inr 1) (w := Sum.inr 2) (by decide) (by decide)]
    exact congrArg₂ _
      (cls_eq_of_pair 1 (Sum.elim 1 ![1, swap 1 2 * swap 0 1, swap 0 1 * swap 1 2, 1])
        (by decide) (by decide))
      (cls_eq_of_pair (swap (Sum.inl 0) (Sum.inl 1) * swap (Sum.inr 1) (Sum.inr 2))
        (Sum.elim ![swap 0 1 * swap 1 2, swap 1 2 * swap 0 1]
          ![swap 0 1, swap 0 1, swap 0 1 * swap 1 2, 1]) (by decide) (by decide))
  rw [hX, hU, ← hA]

/-- The same for the classes of the diagrams, on an open component or on a skeleton. -/
theorem of_wheelOnSide (κ : Unit → SiteKind) :
    TangleSpace.of ℚ κ wheelOnSide = 2 • TangleSpace.of ℚ κ wheelAcross := by
  have h := congrArg (TangleSpace.ofGraph κ wheelAcross) cls_wheelOnSide
  rwa [map_nsmul, TangleSpace.ofGraph_cls κ wheelAcross _ wheelOnSide.linked_leg,
    TangleSpace.ofGraph_cls κ wheelAcross _ wheelAcross.linked_leg] at h

/-- The value `∂_{w₂} (w₄)` is ten times the diagram in which `w₂` sits on two neighbouring spokes
of `w₄`. -/
theorem diffOp_wheel_two_wheel_four_eq :
    diffOp ℚ () (Or.inl rfl) (wheel ℚ 2) (wheel ℚ 4) = 10 • TangleSpace.of ℚ _ wheelOnSide := by
  rw [diffOp_wheel_two_wheel_four.2, of_wheelOnSide]
  module

/-- The value `∂_{w₄} (w₂) = 0`: the wheel `w₄` has more legs than `w₂`. -/
theorem diffOp_wheel_four_wheel_two :
    diffOp ℚ () (Or.inl rfl) (wheel ℚ 4) (wheel ℚ 2) = 0 :=
  diffOp_wheel_eq_zero_of_numLegs_lt ℚ () (Or.inl rfl) 4 (wheelDiagram 2) (by decide)

/-- The operator `∂_{w₂}` at the colour `true`, on two struts that each have one leg of that
colour and one leg of the colour `false`: the wheel can be glued to the two legs of the colour
`true` only, in two ways, and each way gives the wheel `w₂` with both legs of the colour
`false`. Every leg of the chosen colour is used: legs of the other colour remain. -/
theorem diffOp_wheel_two_mixedStruts :
    (∀ (a b : Fin 4) (h : a ≠ b),
      ((∀ l, (⟨![a, b], injective_pair h⟩ : Fin 2 ↪ Fin 4) l ∈ mixedStruts.legs true) ∧
        (wheelDiagram 2).GlueAdmissible mixedStruts
          (gluing (wheelDiagram 2) mixedStruts ![a, b] (injective_pair h)))
        ↔ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧
    diffOp ℚ true (Or.inl rfl) (wheel ℚ 2) (TangleSpace.of ℚ open2 mixedStruts)
      = 2 • TangleSpace.of ℚ open2 falseWheel :=
  ⟨GlueSanity.diffOp_wheel_mixedStruts.1,
    (diffOp_of_of ℚ true (Or.inl rfl) (wheelDiagram 2) mixedStruts).trans
      GlueSanity.diffOp_wheel_mixedStruts.2⟩

/-! ### The wheels element -/

/-- The wheels element starts with the empty diagram. -/
theorem component_zero_wheelsElement (k : Type*) [Field k] [CharZero k] :
    GradedCompletion.component _ 0 (wheelsElement k) = 1 :=
  GradedCompletion.component_zero_exp _

/-- The wheels element has no term of degree `1`. -/
theorem component_one_wheelsElement (k : Type*) [Field k] [CharZero k] :
    GradedCompletion.component _ 1 (wheelsElement k) = 0 := by
  rw [wheelsElement, GradedCompletion.component_one_exp, GradedCompletion.component_apply]
  simp [modifiedBernoulli_one]

/-- The term of degree `2` of the wheels element is `b₂ w₂ = w₂ / 48`. -/
theorem component_two_wheelsElement (k : Type*) [Field k] [CharZero k] :
    GradedCompletion.component _ 2 (wheelsElement k) = (1 / 48 : k) • wheel k 2 := by
  rw [wheelsElement, GradedCompletion.component_two_exp]
  · simp [GradedCompletion.component_apply, modifiedBernoulli_one, modifiedBernoulli_two]
  · simp [GradedCompletion.component_apply, modifiedBernoulli_zero]

/-- The term of degree `2` of the wheels element is not zero. -/
theorem component_two_wheelsElement_ne_zero (k : Type*) [Field k] [CharZero k] :
    GradedCompletion.component _ 2 (wheelsElement k) ≠ 0 := by
  rw [component_two_wheelsElement]
  exact smul_ne_zero (by norm_num) (wheel_two_ne_zero k)

/-- A power of a power series without terms of degree `0` and `1` has no terms of degree below
twice the exponent. -/
theorem coeff_pow_eq_zero_of_lt_two_mul {A : Type*} [Semiring A] {x : PowerSeries A}
    (h0 : PowerSeries.coeff 0 x = 0) (h1 : PowerSeries.coeff 1 x = 0) {d n : ℕ}
    (h : d < 2 * n) : PowerSeries.coeff d (x ^ n) = 0 := by
  have hx : (PowerSeries.X : PowerSeries A) ^ 2 ∣ x :=
    PowerSeries.X_pow_dvd_iff.mpr fun m hm => by
      interval_cases m
      exacts [h0, h1]
  obtain ⟨y, rfl⟩ := hx
  rw [(PowerSeries.commute_X_pow y 2).symm.mul_pow n, ← pow_mul]
  exact PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _) d h

open GradedCompletion in
/-- The term of degree `4` of `exp x`, for `x` without terms of degree `0` and `1`. -/
theorem component_four_exp {R A : Type*} [CommSemiring R] [Algebra ℚ R] [Semiring A]
    [Algebra R A] {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜] {x : GradedCompletion 𝒜}
    (h0 : component 𝒜 0 x = 0) (h1 : component 𝒜 1 x = 0) :
    component 𝒜 4 (exp x) =
      component 𝒜 4 x + algebraMap ℚ R 2⁻¹ • (component 𝒜 2 x * component 𝒜 2 x) := by
  have p : ∀ n, 4 < 2 * n → component 𝒜 4 (x ^ n) = 0 := fun n hn => by
    rw [component_apply, SubmonoidClass.coe_pow]
    exact coeff_pow_eq_zero_of_lt_two_mul h0 h1 hn
  have p2 : component 𝒜 4 (x ^ 2) = component 𝒜 2 x * component 𝒜 2 x := by
    rw [pow_two, component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => component 𝒜 i x * component 𝒜 j x) 4, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      h0, h1, zero_mul, zero_mul, zero_add, zero_add]
    rw [mul_zero, mul_zero, add_zero, add_zero]
  rw [component_exp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, component_one,
    if_neg (by norm_num), p2, p 3 (by norm_num), p 4 (by norm_num), smul_zero, smul_zero,
    smul_zero, zero_add, add_zero, add_zero]
  norm_num

/-- The term of degree `4` of the wheels element is `b₂² w₂² / 2 + b₄ w₄ = w₂² / 4608 - w₄ / 5760`:
the first term in which the exponential shows. -/
theorem component_four_wheelsElement (k : Type*) [Field k] [CharZero k] :
    GradedCompletion.component _ 4 (wheelsElement k)
      = (1 / 4608 : k) • (wheel k 2 * wheel k 2) - (1 / 5760 : k) • wheel k 4 := by
  rw [wheelsElement, component_four_exp]
  · simp only [GradedCompletion.component_apply, PowerSeries.coeff_mk, modifiedBernoulli_two,
      modifiedBernoulli_four]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, ← map_mul, ← map_mul, add_comm,
      sub_eq_add_neg, ← neg_smul]
    congr 2 <;> norm_num
  · simp [GradedCompletion.component_apply, modifiedBernoulli_zero]
  · simp [GradedCompletion.component_apply, modifiedBernoulli_one]

open GradedCompletion in
/-- The term of degree `6` of `exp x`, for `x` without terms of degree `0` and `1`. -/
theorem component_six_exp {R A : Type*} [CommSemiring R] [Algebra ℚ R] [Semiring A]
    [Algebra R A] {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜] {x : GradedCompletion 𝒜}
    (h0 : component 𝒜 0 x = 0) (h1 : component 𝒜 1 x = 0) :
    component 𝒜 6 (exp x) =
      component 𝒜 6 x
        + algebraMap ℚ R 2⁻¹ • (component 𝒜 2 x * component 𝒜 4 x
          + component 𝒜 3 x * component 𝒜 3 x + component 𝒜 4 x * component 𝒜 2 x)
        + algebraMap ℚ R 6⁻¹ • (component 𝒜 2 x * component 𝒜 2 x * component 𝒜 2 x) := by
  have p : ∀ d n, d < 2 * n → component 𝒜 d (x ^ n) = 0 := fun d n hn => by
    rw [component_apply, SubmonoidClass.coe_pow]
    exact coeff_pow_eq_zero_of_lt_two_mul h0 h1 hn
  have p2 : component 𝒜 6 (x ^ 2) = component 𝒜 2 x * component 𝒜 4 x
      + component 𝒜 3 x * component 𝒜 3 x + component 𝒜 4 x * component 𝒜 2 x := by
    rw [pow_two, component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => component 𝒜 i x * component 𝒜 j x) 6]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, zero_mul, mul_zero,
      zero_add, add_zero, Nat.reduceSub]
  have p4 : component 𝒜 4 (x ^ 2) = component 𝒜 2 x * component 𝒜 2 x := by
    rw [pow_two, component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => component 𝒜 i x * component 𝒜 j x) 4]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, zero_mul, mul_zero,
      zero_add, add_zero, Nat.reduceSub]
  have p3 : component 𝒜 6 (x ^ 3) = component 𝒜 2 x * component 𝒜 2 x * component 𝒜 2 x := by
    rw [pow_succ, component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => component 𝒜 i (x ^ 2) * component 𝒜 j x) 6]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, p 0 2 (by norm_num),
      p 1 2 (by norm_num), p 2 2 (by norm_num), p 3 2 (by norm_num), p4, zero_mul, mul_zero,
      zero_add, add_zero, Nat.reduceSub]
  rw [component_exp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, component_one, p2,
    p3, p 6 4 (by norm_num), p 6 5 (by norm_num), p 6 6 (by norm_num), smul_zero, add_zero]
  norm_num

/-- The term of degree `6` of the wheels element is
`b₆ w₆ + b₂ b₄ w₂ w₄ + b₂³ w₂³ / 6 = w₆ / 362880 - w₂ w₄ / 276480 + w₂³ / 663552`: the terms of
the exponential series up to the third power contribute. -/
theorem component_six_wheelsElement (k : Type*) [Field k] [CharZero k] :
    GradedCompletion.component _ 6 (wheelsElement k)
      = (1 / 362880 : k) • wheel k 6 - (1 / 276480 : k) • (wheel k 2 * wheel k 4)
        + (1 / 663552 : k) • (wheel k 2 * wheel k 2 * wheel k 2) := by
  rw [wheelsElement, component_six_exp]
  · simp only [GradedCompletion.component_apply, PowerSeries.coeff_mk, modifiedBernoulli_two,
      modifiedBernoulli_four, modifiedBernoulli_six,
      modifiedBernoulli_of_odd (by decide : Odd 3), map_zero, zero_smul, mul_zero, add_zero]
    have e1 : algebraMap ℚ k (1 / 362880) • wheel k 6 = (1 / 362880 : k) • wheel k 6 := by
      congr 1
      norm_num
    have e2 : algebraMap ℚ k 2⁻¹ •
        (algebraMap ℚ k (1 / 48) • wheel k 2 * algebraMap ℚ k (-1 / 5760) • wheel k 4 +
          algebraMap ℚ k (-1 / 5760) • wheel k 4 * algebraMap ℚ k (1 / 48) • wheel k 2)
        = -((1 / 276480 : k) • (wheel k 2 * wheel k 4)) := by
      rw [mul_comm (algebraMap ℚ k (-1 / 5760) • wheel k 4), ← two_smul k, smul_mul_smul_comm,
        smul_smul, smul_smul, ← neg_smul]
      congr 1
      norm_num
    have e3 : algebraMap ℚ k 6⁻¹ •
        (algebraMap ℚ k (1 / 48) • wheel k 2 * algebraMap ℚ k (1 / 48) • wheel k 2 *
          algebraMap ℚ k (1 / 48) • wheel k 2)
        = (1 / 663552 : k) • (wheel k 2 * wheel k 2 * wheel k 2) := by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_smul]
      congr 1
      norm_num
    rw [e1, e2, e3, sub_eq_add_neg]
  · simp [GradedCompletion.component_apply, modifiedBernoulli_zero]
  · simp [GradedCompletion.component_apply, modifiedBernoulli_one]

/-- The wheels element has no terms of odd degree. -/
theorem component_wheelsElement_of_odd (k : Type*) [Field k] [CharZero k] {d : ℕ}
    (hd : Odd d) : GradedCompletion.component _ d (wheelsElement k) = 0 :=
  GradedCompletion.component_exp_eq_zero_of_odd _ (fun m hm => by
    rw [GradedCompletion.component_apply]
    simp [modifiedBernoulli_of_odd hm]) hd

/-- The term of degree `d` of the wheels element is a combination of diagrams with `d` legs and
`d` trivalent vertices. -/
theorem component_wheelsElement_mem_balancedPart (k : Type*) [Field k] [CharZero k] (d : ℕ) :
    GradedCompletion.component _ d (wheelsElement k)
      ∈ Submodule.span k {x | ∃ C : TangleDiagram Unit,
        Fintype.card C.V = d ∧ Fintype.card C.L = d ∧ x = TangleSpace.of k _ C} :=
  GradedCompletion.component_exp_mem (ℬ := OpenSpace.balancedPart k) _ (fun m => by
    rw [GradedCompletion.component_apply]
    simp only [PowerSeries.coeff_mk]
    exact Submodule.smul_mem _ _ (wheel_mem_balancedPart k m)) d

/-! ### The wheeling map -/

section

variable (k : Type*) [Field k] [CharZero k] {S : Type} {κ : S → SiteKind} (s : S)
  (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)

/-- The operator of the term of degree `d` of the wheels element vanishes on a diagram with
fewer than `d` legs at the site. -/
theorem diffOp_component_wheelsElement_eq_zero (d : ℕ) (D : TangleDiagram S)
    (h : D.numLegs s < d) :
    diffOp k s hs (GradedCompletion.component _ d (wheelsElement k)) (TangleSpace.of k κ D) = 0 :=
  diffOp_eq_zero_of_numLegs_lt k s hs (component_wheelsElement_mem_balancedPart k d) D h

/-- On the class of a diagram the wheeling map is the sum of the operators of the terms of the
wheels element, taken up to any degree that is at least the number of legs at the site: the
terms of higher degree have more legs than the diagram and act by zero. -/
theorem wheelingMap_of (D : TangleDiagram S) {N : ℕ} (hN : D.numLegs s ≤ N) :
    wheelingMap k s hs (TangleSpace.of k κ D)
      = ∑ d ∈ Finset.range (N + 1),
          diffOp k s hs (GradedCompletion.component _ d (wheelsElement k))
            (TangleSpace.of k κ D) := by
  rw [wheelingMap, TangleSpace.lift_of, wheelsOperator, LinearMap.sum_apply]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun d _ hd => ?_
  exact diffOp_component_wheelsElement_eq_zero k s hs d D (by simpa using hd)

/-- The wheeling map fixes every diagram with at most one leg at the site. -/
theorem wheelingMap_of_numLegs_le_one (D : TangleDiagram S) (hD : D.numLegs s ≤ 1) :
    wheelingMap k s hs (TangleSpace.of k κ D) = TangleSpace.of k κ D := by
  rw [wheelingMap_of k s hs D hD, Finset.sum_range_succ, Finset.sum_range_one,
    component_zero_wheelsElement, component_one_wheelsElement, diffOp_one, map_zero,
    LinearMap.zero_apply, add_zero]

/-- The wheeling map preserves the degree. -/
theorem wheelingMap_mem_degreePart {n : ℕ} {x : TangleSpace k κ}
    (hx : x ∈ TangleSpace.degreePart k κ n) :
    wheelingMap k s hs x ∈ TangleSpace.degreePart k κ n := by
  refine (Submodule.span_le (p := (TangleSpace.degreePart k κ n).comap
    (wheelingMap k s hs))).mpr ?_ hx
  rintro _ ⟨D, rfl, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, wheelingMap_of k s hs D le_rfl]
  exact Submodule.sum_mem _ fun d _ =>
    diffOp_mem_degreePart k s hs (component_wheelsElement_mem_balancedPart k d) D

/-- The wheeling map is the identity up to diagrams with fewer legs at the site. -/
theorem wheelingMap_sub_mem_legsLE {n : ℕ} {x : TangleSpace k κ}
    (hx : x ∈ Submodule.span k
      {x | ∃ D : TangleDiagram S, D.numLegs s ≤ n + 1 ∧ x = TangleSpace.of k κ D}) :
    wheelingMap k s hs x - x ∈ Submodule.span k
      {x | ∃ D : TangleDiagram S, D.numLegs s ≤ n ∧ x = TangleSpace.of k κ D} := by
  change x ∈ TangleSpace.legsLE k κ s (n + 1) at hx
  change _ ∈ TangleSpace.legsLE k κ s n
  refine (Submodule.span_le (p := (TangleSpace.legsLE k κ s n).comap
    (wheelingMap k s hs - LinearMap.id))).mpr ?_ hx
  rintro _ ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply,
    wheelingMap_of k s hs D le_rfl, Finset.sum_range_succ', component_zero_wheelsElement,
    diffOp_one, add_sub_cancel_right]
  exact Submodule.sum_mem _ fun d _ =>
    diffOp_mem_legsLE k s hs (component_wheelsElement_mem_balancedPart k (d + 1)) D (by omega)

/-- The wheeling map is a linear isomorphism. -/
theorem wheelingMap_bijective : Function.Bijective (wheelingMap k s hs) := by
  refine LinearMap.bijective_of_sub_mem_filtration (wheelingMap k s hs)
    (TangleSpace.legsLE k κ s) (TangleSpace.exists_mem_legsLE k κ s) (fun x hx => ?_)
    (fun n x hx => wheelingMap_sub_mem_legsLE k s hs hx)
  have h : x ∈ LinearMap.ker (wheelingMap k s hs - LinearMap.id) := by
    refine (Submodule.span_le (p := LinearMap.ker (wheelingMap k s hs - LinearMap.id))).mpr
      ?_ hx
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      wheelingMap_of_numLegs_le_one k s hs D (hD.trans zero_le_one), sub_self]
  exact sub_eq_zero.mp h

/-- The wheeling map is the exponential of the operator `∑ b_m ∂_{w_m}`, the formula by which
the source defines it: on a combination of diagrams with at most `N` legs at the site,
`∂_Ω = ∑_{j ≤ N} (∑_{m ≤ N} b_m ∂_{w_m}) ^ j / j!`, the powers being composites. The further
terms of both sums act by zero, because the operator of the wheel `w_m` lowers the number of
legs by `m`. -/
theorem wheelingMap_eq_sum_pow {N : ℕ} {x : TangleSpace k κ}
    (hx : x ∈ Submodule.span k
      {x | ∃ D : TangleDiagram S, D.numLegs s ≤ N ∧ x = TangleSpace.of k κ D}) :
    wheelingMap k s hs x
      = ∑ j ∈ Finset.range (N + 1), (j.factorial : k)⁻¹ •
          ((∑ m ∈ Finset.range (N + 1),
            algebraMap ℚ k (modifiedBernoulli m) • diffOp k s hs (wheel k m)) ^ j) x :=
  _root_.Jacobi.wheelingMap_eq_sum_pow k s hs hx

/-- The wheels element has an inverse `Ω⁻¹` in the completed algebra of open diagrams, and the
operator of `Ω⁻¹` is inverse to the wheeling map: on a combination of diagrams with at most `N`
legs at the site, where the operator of `Ω⁻¹` is the sum of the operators of its terms of degree
at most `N`, the two maps undo each other in both orders. -/
theorem wheelingMap_inverse :
    ∃ Ω' : GradedCompletion (TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk)),
      wheelsElement k * Ω' = 1 ∧
        ∀ (N : ℕ) (x : TangleSpace k κ),
          x ∈ Submodule.span k
            {x | ∃ D : TangleDiagram S, D.numLegs s ≤ N ∧ x = TangleSpace.of k κ D} →
          (∑ d ∈ Finset.range (N + 1), diffOp k s hs (GradedCompletion.component _ d Ω'))
              (wheelingMap k s hs x) = x ∧
            wheelingMap k s hs
              ((∑ d ∈ Finset.range (N + 1), diffOp k s hs (GradedCompletion.component _ d Ω'))
                x) = x :=
  _root_.Jacobi.exists_wheelsElement_inverse k s hs

end

/-- The wheeling map fixes the empty diagram. -/
theorem wheelingMap_one (k : Type*) [Field k] [CharZero k] :
    wheelingMap k () (Or.inl rfl) (1 : OpenSpace k) = 1 :=
  wheelingMap_of_numLegs_le_one k () (Or.inl rfl) (TangleDiagram.empty Unit) (Nat.zero_le 1)

/-- The wheeling map fixes the strut: the wheel `w₂` cannot be glued into one strut without
closing a circle. -/
theorem wheelingMap_strut (k : Type*) [Field k] [CharZero k] :
    wheelingMap k () (Or.inl rfl) (TangleSpace.of k _ strut : OpenSpace k)
      = TangleSpace.of k _ strut := by
  rw [wheelingMap_of k () (Or.inl rfl) strut (N := 2) le_rfl, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, component_zero_wheelsElement,
    component_one_wheelsElement, diffOp_one, map_zero, LinearMap.zero_apply, add_zero,
    diffOp_eq_zero_of_card_le k () (Or.inl rfl) (component_wheelsElement_mem_balancedPart k 2)
      strut two_pos le_rfl, add_zero]

/-- The wheeling map on two struts: `∂_Ω` adds `b₂ ∂_{w₂} = (1 / 48) · 8 w₂ = w₂ / 6`. -/
theorem wheelingMap_twoStruts :
    wheelingMap ℚ () (Or.inl rfl) (TangleSpace.of ℚ _ twoStruts : OpenSpace ℚ)
      = TangleSpace.of ℚ _ twoStruts + (1 / 6 : ℚ) • wheel ℚ 2 := by
  rw [wheelingMap_of ℚ () (Or.inl rfl) twoStruts (N := 4) le_rfl, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    component_zero_wheelsElement, component_one_wheelsElement, component_two_wheelsElement,
    component_wheelsElement_of_odd ℚ (by decide : Odd 3), diffOp_one, map_zero, map_smul,
    LinearMap.zero_apply, LinearMap.smul_apply, diffOp_wheel_two_twoStruts.2,
    diffOp_eq_zero_of_card_le ℚ () (Or.inl rfl) (component_wheelsElement_mem_balancedPart ℚ 4)
      twoStruts (by norm_num) le_rfl, add_zero, add_zero, add_zero,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  norm_num

/-- The wheeling map is not the identity: it moves two struts. -/
theorem wheelingMap_twoStruts_ne :
    wheelingMap ℚ () (Or.inl rfl) (TangleSpace.of ℚ _ twoStruts : OpenSpace ℚ)
      ≠ TangleSpace.of ℚ _ twoStruts := by
  rw [wheelingMap_twoStruts]
  intro h
  exact smul_ne_zero (by norm_num) (wheel_two_ne_zero ℚ) (add_eq_left.mp h)

/-- The wheel `w₂` with both legs of the colour `false` is not zero in the space of diagrams
with two free colours: the weight system of the cross product, with every leg evaluated on a
unit vector, takes the value `-2` on it. -/
theorem of_falseWheel_ne_zero : TangleSpace.of ℚ open2 falseWheel ≠ 0 := by
  intro h
  have h2 := congrArg (TangleSpace.so3Lift ℚ open2 (fun _ l => (l.map ![(1 : ℚ), 0, 0]).prod)
    (fun _ h => by cases h) (fun _ _ _ h => (List.Perm.map _ h).prod_eq)
    (fun _ h => by rcases h with h | h <;> cases h)) h
  rw [TangleSpace.so3Lift_of, map_zero, TangleDiagram.so3Sum] at h2
  have h3 : ∀ c : Fin 2 → Fin 3, falseWheel.graph.stateSum (epsilon ℚ) c
      = (((wheelGraph 2).stateSum epsilonInt c : ℤ) : ℚ) := fun c =>
    Diagram.stateSum_ringHom (Int.castRingHom ℚ) epsilonInt (wheelGraph 2) c
  simp only [h3, stateSum_epsilonInt_wheelGraph_two, Fintype.prod_bool, Diagram.sum_fin_succ_fun,
    Diagram.sum_fin_zero_fun, Fin.sum_univ_three] at h2
  simp at h2

/-- The wheeling map at the colour `true`, on two struts that each have one leg of that colour
and one leg of the colour `false`: `∂_Ω` adds `b₂ ∂_{w₂} = (1 / 48) · 2 = 1 / 24` times the
wheel `w₂` with both legs of the colour `false`. The diagram has exactly two legs of the chosen
colour, and the term `b₂ w₂` of `Ω`, which has two legs, does act on it. -/
theorem wheelingMap_mixedStruts :
    wheelingMap ℚ true (Or.inl rfl) (TangleSpace.of ℚ open2 mixedStruts)
      = TangleSpace.of ℚ open2 mixedStruts + (1 / 24 : ℚ) • TangleSpace.of ℚ open2 falseWheel := by
  rw [wheelingMap_of ℚ true (Or.inl rfl) mixedStruts (N := 2) (by decide), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, component_zero_wheelsElement,
    component_one_wheelsElement, component_two_wheelsElement, diffOp_one, map_zero, map_smul,
    LinearMap.zero_apply, LinearMap.smul_apply, diffOp_wheel_two_mixedStruts.2, add_zero,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  norm_num

/-- The wheeling map at one of two colours moves the two struts that each have one leg of that
colour. -/
theorem wheelingMap_mixedStruts_ne :
    wheelingMap ℚ true (Or.inl rfl) (TangleSpace.of ℚ open2 mixedStruts)
      ≠ TangleSpace.of ℚ open2 mixedStruts := by
  rw [wheelingMap_mixedStruts]
  intro h
  exact smul_ne_zero (by norm_num) of_falseWheel_ne_zero (add_eq_left.mp h)

/-! ### The wheeling map followed by the symmetrization map -/

section symmetrization

open TangleSpace

/-- The strut of these tests is the strut of the tests of the symmetrization map. -/
theorem iso_strut (κ : Unit → SiteKind) :
    TangleDiagram.Iso κ SymmetrizationAtSanity.strut strut := by
  refine ⟨finZeroEquiv.symm, Equiv.refl _, ?_, fun s => SiteKind.SameLegs.of_eq _ ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · exact v.elim0
    · fin_cases l <;> rfl
  · rfl

/-- The two struts of these tests are the two struts of the tests of the symmetrization map. -/
theorem iso_twoStruts (κ : Unit → SiteKind) :
    TangleDiagram.Iso κ SymmetrizationAtSanity.twoStruts twoStruts := by
  refine ⟨finZeroEquiv.symm, Equiv.refl _, ?_, fun s => SiteKind.SameLegs.of_eq _ ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · exact v.elim0
    · fin_cases l <;> rfl
  · rfl

/-- The wheeling map followed by the symmetrization map sends the strut to the circle with one
chord. -/
theorem symmetrizationAt_wheelingMap_strut :
    symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
      (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
      (wheelingMap ℚ () (Or.inl rfl) (of ℚ _ strut)) = of ℚ _ strut := by
  rw [wheelingMap_strut, of_iso (iso_strut _), of_iso (iso_strut _)]
  exact SymmetrizationAtSanity.symmetrizationAt_strut

/-- The wheeling map followed by the symmetrization map sends two struts to the circle with two
chords side by side: with `P` this chord diagram and `X` the one with two crossing chords, the
symmetrization of two struts is `(2 / 3) P + (1 / 3) X` and that of `w₂ / 6` is
`(1 / 3) (P - X)`. -/
theorem symmetrizationAt_wheelingMap_twoStruts :
    symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
      (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
      (wheelingMap ℚ () (Or.inl rfl) (of ℚ _ twoStruts)) = of ℚ _ twoStruts := by
  rw [wheelingMap_twoStruts, of_iso (iso_twoStruts _), of_iso (iso_twoStruts _), map_add,
    map_smul, SymmetrizationAtSanity.symmetrizationAt_twoStruts, wheel,
    SymmetrizationAtSanity.symmetrizationAt_wheelDiagram_two]
  module

/-- The disjoint union of two struts is the diagram of two struts. -/
theorem strut_mul_strut :
    (of ℚ _ strut : OpenSpace ℚ) * of ℚ _ strut = of ℚ _ twoStruts := by
  rw [OpenSpace.mul_def, of_iso (iso_strut _), of_iso (iso_twoStruts _)]
  exact ProductTest.union_strut_strut

/-- The connected sum of two circles with one chord is the circle with two chords side by
side. -/
theorem chord_mul_chord :
    (of ℚ _ strut : ClosedSpace ℚ) * of ℚ _ strut = of ℚ _ twoStruts := by
  rw [ClosedSpace.mul_def, of_iso (iso_strut _), of_iso (iso_twoStruts _)]
  exact ProductTest.connSum_strut_strut

/-- The wheeling map followed by the symmetrization map carries the square of the strut in the
algebra of open diagrams to the square of its image in the algebra of closed diagrams. -/
theorem symmetrizationAt_wheelingMap_strut_mul_strut :
    symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
        (wheelingMap ℚ () (Or.inl rfl) ((of ℚ _ strut : OpenSpace ℚ) * of ℚ _ strut))
      = symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
          (wheelingMap ℚ () (Or.inl rfl) (of ℚ _ strut))
        * symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
          (wheelingMap ℚ () (Or.inl rfl) (of ℚ _ strut)) := by
  rw [strut_mul_strut, symmetrizationAt_wheelingMap_twoStruts,
    symmetrizationAt_wheelingMap_strut, chord_mul_chord]

/-- The symmetrization map alone does not carry the square of the strut to the square of its
image: the wheeling map is needed. -/
theorem symmetrizationAt_strut_mul_strut_ne :
    symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
        ((of ℚ _ strut : OpenSpace ℚ) * of ℚ _ strut)
      ≠ symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
          (of ℚ _ strut)
        * symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
          (of ℚ _ strut) := by
  rw [strut_mul_strut, of_iso (iso_strut _), of_iso (iso_twoStruts _),
    SymmetrizationAtSanity.symmetrizationAt_strut, ← of_iso (iso_strut _), chord_mul_chord,
    of_iso (iso_twoStruts _)]
  exact SymmetrizationAtSanity.symmetrizationAt_twoStruts_ne

end symmetrization

/-! ### Two colours with link relations -/

section linkRelations

open TangleSpace

/-- The kinds of two colours with link relations. -/
abbrev link2 : Fin 2 → SiteKind := ![SiteKind.circledAsterisk, SiteKind.circledAsterisk]

/-- The kinds of a circle and a colour with link relations. -/
abbrev circleLink : Fin 2 → SiteKind := ![SiteKind.circle, SiteKind.circledAsterisk]

/-- The tripod with one leg of the colour `0` and two legs of the colour `1`. -/
abbrev mixedTripod : TangleDiagram (Fin 2) where
  V := Unit
  L := Fin 3
  graph := SmallDiagram.tripod.graph
  legs := ![[0], [1, 2]]
  legs_nodup := by decide
  legs_disjoint := by
    have h : ∀ (s t : Fin 2), s ≠ t → ∀ a : Fin 3,
        a ∈ (![[0], [1, 2]] : Fin 2 → List (Fin 3)) s →
          a ∈ (![[0], [1, 2]] : Fin 2 → List (Fin 3)) t → False := by decide
    exact fun s t hst a ha hb => h s t hst a ha hb
  legs_cover := by decide
  linked_leg := fun v => ⟨0, Relation.ReflTransGen.single ⟨Sum.inl (v, 0), rfl, rfl⟩⟩

/-- The wheel with two spokes and legs of two colours is the tripod with its two legs of the
colour `1` merged. -/
theorem iso_fuse_mixedTripod_mixedWheel (κ : Fin 2 → SiteKind) :
    TangleDiagram.Iso κ (mixedTripod.fuse (1 : Fin 3) (2 : Fin 3) (by decide)) mixedWheel := by
  refine ⟨fuseTripodVertex, fuseTripodLeg, ?_, fun s => SiteKind.SameLegs.of_eq _ ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · fin_cases v <;> fin_cases i <;> rfl
    · fin_cases l <;> rfl
  · fin_cases s <;> rfl

/-- With link relations, the wheel with two spokes and legs of two colours is zero: it is the
only term of the link relation of the tripod with two legs of the colour `1`. -/
theorem of_mixedWheel_eq_zero : of ℚ link2 mixedWheel = 0 := by
  have h := of_link (k := ℚ) (κ := link2) mixedTripod (s := (1 : Fin 2)) (ℓ := (2 : Fin 3)) rfl
    (by decide)
  rw [Finset.sum_eq_single (⟨1, by decide⟩ : {v : Fin 3 // v ≠ 2})] at h
  · rw [if_pos (by decide)] at h
    rw [of_iso (iso_fuse_mixedTripod_mixedWheel link2)]
    exact h
  · rintro ⟨v, hv⟩ - hne
    have h0 : v = 0 := by
      fin_cases v
      · rfl
      · exact absurd rfl hne
      · exact absurd rfl hv
    subst h0
    exact if_neg (show (0 : Fin 3) ∉ mixedTripod.legs 1 by decide)
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The operator `∂_{w₂}` at the colour `0`, on a strut of that colour together with a strut
that has one leg of each colour, whatever the kinds of the two colours: of the six ways of
gluing the two legs of the wheel to two of the three legs of the colour `0`, the four that use
both struts count, and each gives the wheel `w₂` with one leg of each colour. -/
theorem diffOp_wheel_two_strutMixed (κ : Fin 2 → SiteKind)
    (hs : κ 0 = SiteKind.asterisk ∨ κ 0 = SiteKind.circledAsterisk) :
    (∀ (a b : Fin 4) (h : a ≠ b),
      ((∀ l, (⟨![a, b], injective_pair h⟩ : Fin 2 ↪ Fin 4) l ∈ strutMixed.legs 0) ∧
        (wheelDiagram 2).GlueAdmissible strutMixed
          (gluing (wheelDiagram 2) strutMixed ![a, b] (injective_pair h)))
        ↔ a ≠ 3 ∧ b ≠ 3 ∧ partner a ≠ b) ∧
    diffOp ℚ (0 : Fin 2) hs (wheel ℚ 2) (of ℚ κ strutMixed) = 4 • of ℚ κ mixedWheel :=
  ⟨(GlueSanity.diffOp_wheel_strutMixed κ).1,
    (diffOp_of_of ℚ (0 : Fin 2) hs (wheelDiagram 2) strutMixed).trans
      (GlueSanity.diffOp_wheel_strutMixed κ).2⟩

/-- The wheeling map at the colour `0`, on a strut of that colour together with a strut that
has one leg of each colour, whatever the kinds of the two colours: `∂_Ω` adds
`b₂ ∂_{w₂} = (1 / 48) · 4 = 1 / 12` times the wheel `w₂` with one leg of each colour. -/
theorem wheelingMap_strutMixed_eq (κ : Fin 2 → SiteKind)
    (hs : κ 0 = SiteKind.asterisk ∨ κ 0 = SiteKind.circledAsterisk) :
    wheelingMap ℚ (0 : Fin 2) hs (of ℚ κ strutMixed)
      = of ℚ κ strutMixed + (1 / 12 : ℚ) • of ℚ κ mixedWheel := by
  rw [wheelingMap_of ℚ (0 : Fin 2) hs strutMixed (N := 3) (by decide),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    component_zero_wheelsElement, component_one_wheelsElement, component_two_wheelsElement,
    component_wheelsElement_of_odd ℚ (by decide : Odd 3), diffOp_one, map_zero, map_smul,
    LinearMap.zero_apply, LinearMap.smul_apply, (diffOp_wheel_two_strutMixed κ hs).2, add_zero,
    add_zero, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  norm_num

/-- With link relations, the wheeling map at the colour `0` fixes the strut of that colour
together with the strut that has one leg of each colour: the wheel with one leg of each colour,
which `∂_Ω` adds, is killed by the link relations. -/
theorem wheelingMap_strutMixed :
    wheelingMap ℚ (0 : Fin 2) (Or.inr rfl) (of ℚ link2 strutMixed) = of ℚ link2 strutMixed := by
  rw [wheelingMap_strutMixed_eq link2 (Or.inr rfl), of_mixedWheel_eq_zero, smul_zero, add_zero]

/-- The orderings of three legs are the rotations of the list and of the list with its first
two entries exchanged. -/
theorem isRotated_of_perm_three : ∀ l : List (Fin 4), l.Perm [0, 1, 2] →
    l.IsRotated [0, 1, 2] ∨ l.IsRotated [1, 0, 2] := by
  intro l hl
  have hmem : l ∈ ([0, 1, 2] : List (Fin 4)).permutations := List.mem_permutations.mpr hl
  have hp : ([0, 1, 2] : List (Fin 4)).permutations =
      [[0, 1, 2], [1, 0, 2], [2, 1, 0], [1, 2, 0], [2, 0, 1], [0, 2, 1]] := by
    simp [List.permutations, List.permutationsAux_cons, List.permutationsAux_nil,
      List.permutationsAux2]
  rw [hp] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exchanging the two ends of the first strut carries the two struts to themselves. -/
theorem strutMixed_pair_swap : ∀ x : HalfEdge (Fin 0) (Fin 4),
    strutMixed.graph.pair
        (TangleDiagram.halfEdgeEquiv (Equiv.refl (Fin 0)) (Equiv.swap (0 : Fin 4) 1) x)
      = TangleDiagram.halfEdgeEquiv (Equiv.refl (Fin 0)) (Equiv.swap (0 : Fin 4) 1)
        (strutMixed.graph.pair x) := by
  decide

/-- The two struts, the second with one leg of each colour, with the three legs of the colour
`0` placed on a circle in any order: all orders give the same diagram, a chord and the foot of
the other strut. -/
theorem of_setLegs_strutMixed (l : List (Fin 4)) (hl : l.Perm (strutMixed.legs 0)) :
    of ℚ circleLink (strutMixed.setLegs 0 l) = of ℚ circleLink strutMixed := by
  have hlegs : (strutMixed.setLegs 0 l).legs 0 = l := TangleDiagram.setLegs_legs_self strutMixed hl
  have hlegs' : (strutMixed.setLegs 0 l).legs 1 = ([3] : List (Fin 4)) :=
    TangleDiagram.setLegs_legs_of_ne strutMixed l (by decide)
  rcases isRotated_of_perm_three l hl with hr | hr
  · refine of_iso (TangleDiagram.Iso.of_pair (κ := circleLink) (D := strutMixed)
      (E := strutMixed.setLegs 0 l) (Equiv.refl (Fin 0)) (Equiv.refl (Fin 4))
      (fun x => by rcases x with ⟨v, i⟩ | x <;> rfl) fun s => ?_)
    fin_cases s
    · change List.IsRotated ((strutMixed.setLegs 0 l).legs 0) (([0, 1, 2] : List (Fin 4)).map id)
      rw [hlegs]
      exact hr
    · change List.Perm ((strutMixed.setLegs 0 l).legs 1) (([3] : List (Fin 4)).map id)
      rw [hlegs']
      exact List.Perm.refl _
  · refine of_iso (TangleDiagram.Iso.of_pair (κ := circleLink) (D := strutMixed)
      (E := strutMixed.setLegs 0 l) (Equiv.refl (Fin 0)) (Equiv.swap (0 : Fin 4) 1)
      strutMixed_pair_swap fun s => ?_)
    fin_cases s
    · change List.IsRotated ((strutMixed.setLegs 0 l).legs 0)
        (([0, 1, 2] : List (Fin 4)).map (Equiv.swap (0 : Fin 4) 1))
      rw [hlegs]
      exact hr
    · change List.Perm ((strutMixed.setLegs 0 l).legs 1)
        (([3] : List (Fin 4)).map (Equiv.swap (0 : Fin 4) 1))
      rw [hlegs']
      exact List.Perm.refl _

/-- The symmetrization map at the colour `0` sends the two struts, the second with one leg of
each colour, to the circle with a chord and the foot of the other strut. -/
theorem symmetrizationAt_strutMixed :
    symmetrizationAt ℚ (0 : Fin 2) link2 circleLink (Or.inr ⟨Or.inr rfl, rfl⟩)
        (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩) (of ℚ link2 strutMixed)
      = of ℚ circleLink strutMixed :=
  SymmetrizationAtSanity.symmetrizationAt_of_eq_of_forall _ _ strutMixed _ of_setLegs_strutMixed

/-- The disjoint union, or the connected sum, of the strut with the edge between the two colours
is the diagram of the two struts, the second with one leg of each colour. -/
theorem iso_strutMixed_unionAt (κ : Fin 2 → SiteKind) :
    TangleDiagram.Iso κ strutMixed
      (TangleDiagram.unionAt (0 : Fin 2) strut SymmetrizationAtSanity.mixedStrut) := by
  refine TangleDiagram.Iso.of_pair (D := strutMixed)
    (E := TangleDiagram.unionAt (0 : Fin 2) strut SymmetrizationAtSanity.mixedStrut)
    (Equiv.sumEmpty (Fin 0) Empty).symm (finSumFinEquiv (m := 2) (n := 2)).symm
    (by decide) fun s => SiteKind.SameLegs.of_eq _ ?_
  fin_cases s <;> decide

/-- The wheeling map followed by the symmetrization map, at the colour `0` of two colours with
link relations, carries the disjoint union of the strut with the edge between the two colours to
the connected sum of their images: the case `b` the strut, `u` the edge between the two colours
of the identity `Φ_x (b ⊔ u) = Φ b # Φ_x u`. -/
theorem symmetrizationAt_wheelingMap_union_strut_mixedStrut :
    symmetrizationAt ℚ (0 : Fin 2) ![SiteKind.circledAsterisk, SiteKind.circledAsterisk]
        ![SiteKind.circle, SiteKind.circledAsterisk] (Or.inr ⟨Or.inr rfl, rfl⟩)
        (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩)
        (wheelingMap ℚ (0 : Fin 2) (Or.inr rfl)
          (TangleSpace.union ℚ _ (0 : Fin 2) (Or.inr rfl) (of ℚ _ strut)
            (of ℚ _ SymmetrizationAtSanity.mixedStrut)))
      = TangleSpace.connSum ℚ _ (0 : Fin 2) (Or.inr rfl)
          (symmetrizationAt ℚ () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
            (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
            (wheelingMap ℚ () (Or.inl rfl) (of ℚ _ strut)))
          (symmetrizationAt ℚ (0 : Fin 2) ![SiteKind.circledAsterisk, SiteKind.circledAsterisk]
            ![SiteKind.circle, SiteKind.circledAsterisk] (Or.inr ⟨Or.inr rfl, rfl⟩)
            (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩)
            (wheelingMap ℚ (0 : Fin 2) (Or.inr rfl)
              (of ℚ _ SymmetrizationAtSanity.mixedStrut))) := by
  rw [union_of_of, of_iso (iso_strutMixed_unionAt link2), wheelingMap_strutMixed,
    symmetrizationAt_strutMixed, symmetrizationAt_wheelingMap_strut,
    wheelingMap_of_numLegs_le_one ℚ (0 : Fin 2) (Or.inr rfl) SymmetrizationAtSanity.mixedStrut
      (by decide),
    SymmetrizationAtSanity.symmetrizationAt_of_numLegs_le_one _ _
      SymmetrizationAtSanity.mixedStrut (by decide), connSum_of_of,
    of_iso (iso_strutMixed_unionAt circleLink)]

end linkRelations

end WheelingSanity

end Jacobi
