/-
The vertex of BF theory of the Heisenberg algebra at the boundary.
-/
import Canon.Lemmas.FieldTheory.BVBFV.HalfEdges
import Canon.Lemmas.FieldTheory.BVBFV.MonomialTheories
import Canon.Lemmas.FieldTheory.BVBFV.ReorderingSign
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingSign
import Canon.Lemmas.FieldTheoryResults.BVBFV.CollapseNormalisation
import Canon.Lemmas.FieldTheoryResults.BVBFV.CollapseValue

/-!
# The vertex of the Heisenberg algebra at the boundary

The interaction of BF theory of the Heisenberg algebra is the term `A⁰ A¹ B₂`.  Its vertex collapses
to a point of `∂₁M` with both fields `A` joined to boundary fields and to a point of `∂₂M` with the
field `B` joined to one.

## Main results

* `Heisenberg.collapseForm_vertexA`: the form on `∂₁M` is one.
* `Heisenberg.collapseForm_vertexB`: the form on `∂₂M` is minus one.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.Heisenberg

open _root_.BVBFV BFLikeTheory

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {inA : Bool} {k m : ℕ} {I : Fin m → List (Fin 3)}

/-- The half-edges of the vertices with a field that does not lead out are joined to letters. -/
theorem exists_letter (Γ : CollapsingGraph (heisenberg n M) inA k I) (v : Fin (k + 1)) {p : Fin 3}
    (hp : (![Sum.inl 0, Sum.inl 1, Sum.inr 2] p : Fin 3 ⊕ Fin 3).isRight ≠ inA) :
    ∃ x : Σ b, Fin (I b).length, Γ.partner (Sum.inl ⟨v, p⟩) = some (Sum.inr x) ∧
      (I x.1).get x.2 = p := by
  cases h : Γ.partner (Sum.inl ⟨v, p⟩) with
  | none => exact absurd (Γ.field_leaf _ h) hp
  | some h' =>
    have hf := Γ.field_partner h
    rcases h' with ⟨w, q⟩ | x
    · change (![Sum.inl 0, Sum.inl 1, Sum.inr 2] (q : Fin 3) : Fin 3 ⊕ Fin 3) =
        (![Sum.inl 0, Sum.inl 1, Sum.inr 2] p : Fin 3 ⊕ Fin 3).swap at hf
      exact absurd hf ((show ∀ q p : Fin 3, (![Sum.inl 0, Sum.inl 1, Sum.inr 2] q : Fin 3 ⊕ Fin 3) ≠
        (![Sum.inl 0, Sum.inl 1, Sum.inr 2] p : Fin 3 ⊕ Fin 3).swap by decide) q p)
    · refine ⟨x, rfl, ?_⟩
      change (if inA then Sum.inr ((I x.1).get x.2) else Sum.inl ((I x.1).get x.2)) =
        (![Sum.inl 0, Sum.inl 1, Sum.inr 2] p : Fin 3 ⊕ Fin 3).swap at hf
      exact (show ∀ (b : Bool) (j p : Fin 3),
        (![Sum.inl 0, Sum.inl 1, Sum.inr 2] p : Fin 3 ⊕ Fin 3).isRight ≠ b →
        (if b then Sum.inr j else Sum.inl j) =
          (![Sum.inl 0, Sum.inl 1, Sum.inr 2] p : Fin 3 ⊕ Fin 3).swap → j = p by decide) _ _ _ hp hf

/-- There are at least as many letters as vertices. -/
theorem succ_le_card (Γ : CollapsingGraph (heisenberg n M) inA k I) {p : Fin 3}
    (hp : (![Sum.inl 0, Sum.inl 1, Sum.inr 2] p : Fin 3 ⊕ Fin 3).isRight ≠ inA) :
    k + 1 ≤ Fintype.card {x : Σ b, Fin (I b).length // (I x.1).get x.2 = p} := by
  choose x hx using fun v => exists_letter Γ v hp
  refine (Fintype.card_fin (k + 1)).symm.trans_le (Fintype.card_le_of_injective
    (fun v => ⟨x v, (hx v).2⟩) fun v w h => ?_)
  have h1 := (Γ.partner_partner (hx v).1).symm.trans
    ((congrArg (fun y => Γ.partner (Sum.inr y)) (Subtype.mk.inj h)).trans
      (Γ.partner_partner (hx w).1))
  exact congrArg Sigma.fst (Sum.inl.inj (Option.some.inj h1))

/-- The subgraphs have letters `0` and `1` in the `A`-representation and `2` in the other. -/
theorem isEmpty_of_forall_notMem {p : Fin 3}
    (hp : (![Sum.inl 0, Sum.inl 1, Sum.inr 2] p : Fin 3 ⊕ Fin 3).isRight ≠ inA)
    (h : ∀ b, p ∉ I b) : IsEmpty (CollapsingGraph (heisenberg n M) inA k I) :=
  ⟨fun Γ => by
    obtain ⟨x, -, hx⟩ := exists_letter Γ 0 hp
    exact h x.1 (hx ▸ List.get_mem _ _)⟩

instance (I : Fin 0 → List (Fin 3)) : IsEmpty (CollapsingGraph (heisenberg n M) inA k I) :=
  isEmpty_of_forall_notMem (p := bif inA then 0 else 2) (by cases inA <;> decide) fun b => b.elim0

/-- The coefficient of a vertex is one. -/
theorem wedgeValue_boundaryCoefficients {P : PolarisedManifold n}
    (Γ : CollapsingGraph (heisenberg n P.M) inA 0 I) (hd : Γ.formDegree = 0) (y : P.N)
    (w : Fin Γ.formDegree → EuclideanSpace ℝ (Fin n)) :
    wedgeValue (Γ.boundaryCoefficients y) w = 1 := by
  have h : Γ.boundaryCoefficients y =
      [] ++ (List.replicate 1 ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1⟩ ++ []) :=
    congrArg (· :: []) (congrArg (Sigma.mk 0) (ContinuousAlternatingMap.ext fun _ => rfl))
  rw [h, wedgeValue_append_ones, List.nil_append, wedgeValue_congr_cast _ hd.symm]
  rfl

section OneField

variable (n M) in
/-- The vertex joined to one composite field `𝔹₂`. -/
def vertexB : CollapsingGraph (heisenberg n M) false 0 (fun _ : Fin 1 => [(2 : Fin 3)]) where
  monomial _ := ()
  word_ne_nil _ := List.cons_ne_nil _ _
  partner := Sum.elim (fun h => if (h.2 : ℕ) = 2 then some (Sum.inr ⟨0, (0 : Fin 1)⟩) else none)
    fun _ => some (Sum.inl ⟨0, (2 : Fin 3)⟩)
  partner_partner := by
    rintro (⟨v, p⟩ | ⟨b, p⟩) h' h
    · change (if (p : ℕ) = 2 then _ else _) = _ at h
      split_ifs at h with hp
      obtain rfl := Option.some.inj h
      obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : p = (2 : Fin 3) := Fin.ext hp
      rfl
    · obtain rfl := Option.some.inj h
      obtain rfl : b = 0 := Subsingleton.elim _ _
      obtain rfl : p = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
  field_partner := by
    rintro (⟨v, p⟩ | ⟨b, p⟩) h' h
    · change (if (p : ℕ) = 2 then _ else _) = _ at h
      split_ifs at h with hp
      obtain rfl := Option.some.inj h
      obtain rfl : p = (2 : Fin 3) := Fin.ext hp
      rfl
    · obtain rfl := Option.some.inj h
      obtain rfl : p = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
  vertex_partner := by
    rintro (⟨v, p⟩ | ⟨b, p⟩) h' h
    · change (if (p : ℕ) = 2 then _ else _) = _ at h
      split_ifs at h with hp
      obtain rfl := Option.some.inj h
      exact Sum.inr_ne_inl
    · obtain rfl := Option.some.inj h
      exact Sum.inl_ne_inr
  field_leaf := by
    rintro (⟨v, p⟩ | ⟨b, p⟩) h
    · change (if (p : ℕ) = 2 then _ else _) = _ at h
      split_ifs at h with hp
      exact (show ∀ p : Fin 3, (p : ℕ) ≠ 2 →
        (![Sum.inl 0, Sum.inl 1, Sum.inr 2] p : Fin 3 ⊕ Fin 3).isRight = false by decide) p hp
    · exact absurd h (Option.some_ne_none _)

/-- It is the only subgraph with this field. -/
theorem eq_vertexB (Γ : CollapsingGraph (heisenberg n M) false 0 fun _ : Fin 1 => [(2 : Fin 3)]) :
    Γ = vertexB n M := by
  obtain ⟨⟨b, q⟩, h2, -⟩ := exists_letter Γ 0 (p := 2) (by decide)
  obtain rfl : b = 0 := Subsingleton.elim _ _
  obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have h0 : ∀ p : Fin 3, (p : ℕ) ≠ 2 → Γ.partner (Sum.inl ⟨0, p⟩) = none := fun p hp => by
    cases h : Γ.partner (Sum.inl ⟨0, p⟩) with
    | none => rfl
    | some h' =>
      rcases h' with ⟨v, q⟩ | ⟨b, q⟩
      · exact absurd (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) v 0)) (Γ.vertex_partner h)
      · obtain rfl : b = 0 := Subsingleton.elim _ _
        obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        have h3 := (Γ.partner_partner h).symm.trans (Γ.partner_partner h2)
        exact absurd (congrArg Fin.val
          (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Option.some.inj h3))).2)) hp
  have hΓ : Γ.partner = (vertexB n M).partner := by
    funext h
    rcases h with ⟨v, p⟩ | ⟨b, q⟩
    · obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      by_cases hp : (p : ℕ) = 2
      · obtain rfl : p = (2 : Fin 3) := Fin.ext hp
        exact h2
      · exact (h0 p hp).trans (if_neg hp).symm
    · obtain rfl : b = 0 := Subsingleton.elim _ _
      obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact Γ.partner_partner h2
  obtain ⟨⟨⟨τ, _, f, _, _⟩, _⟩, _⟩ := Γ
  obtain rfl : f = (vertexB n M).partner := hΓ
  rfl

/-- A sum over the subgraphs with this field. -/
theorem sum_vertexB {R : Type} [AddCommMonoid R] {I : Fin 1 → List (Fin 3)} (hI : I = fun _ => [2])
    (f : ∀ I : Fin 1 → List (Fin 3), CollapsingGraph (heisenberg n M) false 0 I → R) :
    ∑ Γ, f I Γ = f _ (vertexB n M) := by
  subst hI
  exact Fintype.sum_eq_single _ fun Γ h => absurd (eq_vertexB Γ) h

/-- There are none with more vertices. -/
theorem isEmpty_succ_B {I : Fin 1 → List (Fin 3)} (hI : I = fun _ => [2]) :
    IsEmpty (CollapsingGraph (heisenberg n M) false (k + 1) I) := by
  subst hI
  refine ⟨fun Γ => ?_⟩
  have h := succ_le_card Γ (p := 2) (by decide)
  rw [show Fintype.card {x : Σ b : Fin 1, Fin ([2] : List (Fin 3)).length //
    ([2] : List (Fin 3)).get x.2 = 2} = 1 by decide] at h
  omega

theorem edges_vertexB : (vertexB n M).edges =
    [(Sum.inr ⟨0, (0 : Fin 1)⟩, Sum.inl ⟨0, (2 : Fin 3)⟩)] := rfl

theorem leaves_vertexB : (vertexB n M).leaves =
    [Sum.inl ⟨0, (0 : Fin 3)⟩, Sum.inl ⟨0, (1 : Fin 3)⟩] := rfl

/-- The places of the factors in the Feynman rules. -/
def keyB : (vertexB n M).ActionFactor → ℕ
  | some (Sum.inl (Sum.inl _)) => 0
  | some (Sum.inr (Sum.inr _)) => 1
  | some (Sum.inr (Sum.inl h)) => if (h.2 : ℕ) = 2 then 2 else 5 + h.2
  | none => 3
  | some (Sum.inl (Sum.inr _)) => 4

theorem sign_vertexB : (vertexB n M).sign = -1 := by
  rw [CollapsingGraph.sign, reorderingSign_eq_sortingSign _ (key := keyB)]
  · have h : sortingSign (keyed (vertexB n M).factorDegree keyB
        ((((List.finRange (0 + 1)).map Sum.inl ++ (List.finRange 1).map Sum.inr).flatMap fun a =>
          some (Sum.inl a) :: (FeynmanGraph.halfEdgesAt (heisenberg n M) (vertexB n M).monomial
            (fun _ : Fin 1 => (false, [(2 : Fin 3)])) a).map (some ∘ Sum.inr)) ++ [none])) =
        sortingSign [(((0 : ℕ) : ℤ), 0), (1, 5), (1, 6), ((n : ℤ) - 1, 2),
          (compositeDegree n false 1, 4), (1, 1), (-((0 * (n + 1) + 1 * n : ℕ) : ℤ), 3)] := rfl
    rw [h, show (vertexB n M).edges.length = 1 from rfl,
      show (vertexB n M).derivatives = 2 from rfl,
      show (vertexB n M).word.length = 2 from rfl, Fin.prod_univ_one]
    simp only [sortingSign, sortingParity, wordSign, ← Int.negOnePow_add]
    simp [compositeDegree]
    obtain ⟨c, hc⟩ := Int.even_mul_succ_self ((n : ℤ) - 2)
    exact Int.negOnePow_odd _ ⟨-c + 5 * n - 1, by linear_combination -hc⟩
  · show ([some (Sum.inl (Sum.inl 0)), some (Sum.inr (Sum.inr ⟨0, (0 : Fin 1)⟩)),
      some (Sum.inr (Sum.inl ⟨0, (2 : Fin 3)⟩)), none, some (Sum.inl (Sum.inr 0)),
      some (Sum.inr (Sum.inl ⟨0, (0 : Fin 3)⟩)), some (Sum.inr (Sum.inl ⟨0, (1 : Fin 3)⟩))] :
        List (vertexB n M).ActionFactor).Pairwise fun a b => keyB a < keyB b
    simp [keyB]
  · show ∀ a ∈ ([some (Sum.inl (Sum.inl 0)), some (Sum.inr (Sum.inl ⟨0, (0 : Fin 3)⟩)),
      some (Sum.inr (Sum.inl ⟨0, (1 : Fin 3)⟩)), some (Sum.inr (Sum.inl ⟨0, (2 : Fin 3)⟩)),
      some (Sum.inl (Sum.inr 0)), some (Sum.inr (Sum.inr ⟨0, (0 : Fin 1)⟩)), none] :
        List (vertexB n M).ActionFactor), a ∈ ([some (Sum.inl (Sum.inl 0)),
      some (Sum.inr (Sum.inr ⟨0, (0 : Fin 1)⟩)), some (Sum.inr (Sum.inl ⟨0, (2 : Fin 3)⟩)), none,
      some (Sum.inl (Sum.inr 0)), some (Sum.inr (Sum.inl ⟨0, (0 : Fin 3)⟩)),
      some (Sum.inr (Sum.inl ⟨0, (1 : Fin 3)⟩))] : List (vertexB n M).ActionFactor)
    simp

theorem formDegree_vertexB : (vertexB n M).formDegree = 0 := by
  show (∑ _ : Fin (0 + 1), 0) + 1 * n - (0 * (n + 1) + 1 * n) = 0
  simp

/-- **Its form is minus one.** -/
theorem collapseForm_vertexB {P : PolarisedManifold n} (W : ResidualSpace P) {y : P.N}
    (hy : y ∈ P.aPartᶜ) (w : Fin (vertexB n P.M).formDegree → EuclideanSpace ℝ (Fin n)) :
    W.collapseForm (vertexB n P.M) y w = -1 := by
  rw [W.collapseForm_star (vertexB n P.M) (Or.inr le_rfl) rfl hy, sign_vertexB,
    wedgeValue_boundaryCoefficients _ formDegree_vertexB]
  simp

end OneField

section TwoFields

/-- The cases of a half-edge at the two fields `𝔸⁰`, `𝔸¹`. -/
theorem forall_letters
    {p : (Σ b : Fin 2, Fin ((![[0], [1]] : Fin 2 → List (Fin 3)) b).length) → Prop}
    (h0 : p ⟨0, (0 : Fin 1)⟩) (h1 : p ⟨1, (0 : Fin 1)⟩) (x) : p x := by
  obtain ⟨b, q⟩ := x
  revert q
  refine Fin.cases (fun q => ?_) (fun c => ?_) b
  · rwa [show q = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]
  · obtain rfl : c = 0 := Subsingleton.elim _ _
    intro q
    rwa [show q = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]

variable (n M) in
/-- The vertex joined to the fields `𝔸⁰` and `𝔸¹`. -/
def vertexA : CollapsingGraph (heisenberg n M) true 0 (![[0], [1]] : Fin 2 → List (Fin 3)) where
  monomial _ := ()
  word_ne_nil b := by fin_cases b <;> exact List.cons_ne_nil _ _
  partner := Sum.elim (fun h => (![some (Sum.inr ⟨0, (0 : Fin 1)⟩), some (Sum.inr ⟨1, (0 : Fin 1)⟩),
      none] : Fin 3 → Option (FeynmanGraph.HalfEdge (heisenberg n M) (fun _ : Fin (0 + 1) => ())
        fun b : Fin 2 => (true, (![[0], [1]] : Fin 2 → List (Fin 3)) b))) h.2)
    fun h => some (Sum.inl ⟨0, (Fin.castSucc h.1 : Fin 3)⟩)
  partner_partner := by
    rintro (⟨v, p⟩ | x) h' h
    · obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      change Fin 3 at p
      fin_cases p <;> first | exact absurd h.symm (Option.some_ne_none _) | skip
      all_goals
        obtain rfl := Option.some.inj h
        rfl
    · obtain rfl := Option.some.inj h
      clear h
      revert x
      exact forall_letters rfl rfl
  field_partner := by
    rintro (⟨v, p⟩ | x) h' h
    · change Fin 3 at p
      fin_cases p <;> first | exact absurd h.symm (Option.some_ne_none _) | skip
      all_goals
        obtain rfl := Option.some.inj h
        rfl
    · obtain rfl := Option.some.inj h
      clear h
      revert x
      exact forall_letters rfl rfl
  vertex_partner := by
    rintro (⟨v, p⟩ | x) h' h
    · change Fin 3 at p
      fin_cases p <;> first | exact absurd h.symm (Option.some_ne_none _) | skip
      all_goals
        obtain rfl := Option.some.inj h
        exact Sum.inr_ne_inl
    · obtain rfl := Option.some.inj h
      exact Sum.inl_ne_inr
  field_leaf := by
    rintro (⟨v, p⟩ | x) h
    · change Fin 3 at p
      fin_cases p <;> first | exact absurd h (Option.some_ne_none _) | rfl
    · exact absurd h (Option.some_ne_none _)

/-- It is the only subgraph with these fields. -/
theorem eq_vertexA
    (Γ : CollapsingGraph (heisenberg n M) true 0 (![[0], [1]] : Fin 2 → List (Fin 3))) :
    Γ = vertexA n M := by
  have h0 : Γ.partner (Sum.inl ⟨0, (0 : Fin 3)⟩) = some (Sum.inr ⟨0, (0 : Fin 1)⟩) := by
    obtain ⟨x, h, hx⟩ := exists_letter Γ 0 (p := 0) (by decide)
    rw [h]
    clear h
    revert x
    exact forall_letters (fun _ => rfl) fun h => absurd h (by decide)
  have h1 : Γ.partner (Sum.inl ⟨0, (1 : Fin 3)⟩) = some (Sum.inr ⟨1, (0 : Fin 1)⟩) := by
    obtain ⟨x, h, hx⟩ := exists_letter Γ 0 (p := 1) (by decide)
    rw [h]
    clear h
    revert x
    exact forall_letters (fun h => absurd h (by decide)) fun _ => rfl
  have h2 : Γ.partner (Sum.inl ⟨0, (2 : Fin 3)⟩) = none := by
    cases h : Γ.partner (Sum.inl ⟨0, (2 : Fin 3)⟩) with
    | none => rfl
    | some h' =>
      rcases h' with ⟨v, q⟩ | x
      · exact absurd (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) v 0)) (Γ.vertex_partner h)
      · exact absurd (Γ.field_partner h) Sum.inr_ne_inl
  have hΓ : Γ.partner = (vertexA n M).partner := by
    funext h
    rcases h with ⟨v, p⟩ | x
    · obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      change Fin 3 at p
      fin_cases p
      exacts [h0, h1, h2]
    · revert x
      exact forall_letters (Γ.partner_partner h0) (Γ.partner_partner h1)
  obtain ⟨⟨⟨τ, _, f, _, _⟩, _⟩, _⟩ := Γ
  obtain rfl : f = (vertexA n M).partner := hΓ
  rfl

/-- A sum over the subgraphs with these fields. -/
theorem sum_vertexA {R : Type} [AddCommMonoid R] {I : Fin 2 → List (Fin 3)} (hI : I = ![[0], [1]])
    (f : ∀ I : Fin 2 → List (Fin 3), CollapsingGraph (heisenberg n M) true 0 I → R) :
    ∑ Γ, f I Γ = f _ (vertexA n M) := by
  subst hI
  exact Fintype.sum_eq_single _ fun Γ h => absurd (eq_vertexA Γ) h

/-- There are none with more vertices. -/
theorem isEmpty_succ_A {I : Fin 2 → List (Fin 3)} (hI : I = ![[0], [1]]) :
    IsEmpty (CollapsingGraph (heisenberg n M) true (k + 1) I) := by
  subst hI
  refine ⟨fun Γ => ?_⟩
  have h := succ_le_card Γ (p := 0) (by decide)
  rw [show Fintype.card {x : Σ b : Fin 2, Fin ((![[0], [1]] : Fin 2 → List (Fin 3)) b).length //
    ((![[0], [1]] : Fin 2 → List (Fin 3)) x.1).get x.2 = 0} = 1 by decide] at h
  omega

/-- The places of the factors in the Feynman rules. -/
def keyA : (vertexA n M).ActionFactor → ℕ
  | some (Sum.inl (Sum.inl _)) => 0
  | some (Sum.inr (Sum.inl h)) => if (h.2 : ℕ) = 2 then 8 else 1 + 2 * h.2
  | some (Sum.inr (Sum.inr h)) => 2 + 2 * h.1
  | none => 5
  | some (Sum.inl (Sum.inr b)) => 6 + b

theorem edges_vertexA : (vertexA n M).edges =
    [(Sum.inl ⟨0, (0 : Fin 3)⟩, Sum.inr ⟨0, (0 : Fin 1)⟩),
      (Sum.inl ⟨0, (1 : Fin 3)⟩, Sum.inr ⟨1, (0 : Fin 1)⟩)] := rfl

theorem leaves_vertexA : (vertexA n M).leaves = [Sum.inl ⟨0, (2 : Fin 3)⟩] := rfl

theorem sign_vertexA : (vertexA n M).sign = 1 := by
  rw [CollapsingGraph.sign, reorderingSign_eq_sortingSign _ (key := keyA)]
  · have h : sortingSign (keyed (vertexA n M).factorDegree keyA
        ((((List.finRange (0 + 1)).map Sum.inl ++ (List.finRange 2).map Sum.inr).flatMap fun a =>
          some (Sum.inl a) :: (FeynmanGraph.halfEdgesAt (heisenberg n M) (vertexA n M).monomial
            (fun b : Fin 2 => (true, (![[0], [1]] : Fin 2 → List (Fin 3)) b)) a).map
              (some ∘ Sum.inr)) ++ [none])) =
        sortingSign [(((0 : ℕ) : ℤ), 0), (1, 1), (1, 3), ((n : ℤ) - 1, 8),
          (compositeDegree n true 1, 6), ((n : ℤ) - 1, 2),
          (compositeDegree n true 1, 7), ((n : ℤ) - 1, 4),
          (-((0 * (n + 1) + 2 * n : ℕ) : ℤ), 5)] := rfl
    rw [h, show (vertexA n M).edges.length = 2 from rfl,
      show (vertexA n M).derivatives = 1 from rfl,
      show (vertexA n M).word.length = 1 from rfl, Fin.prod_univ_two]
    simp only [sortingSign, sortingParity, wordSign, ← Int.negOnePow_add]
    simp [compositeDegree]
    exact Int.negOnePow_even _ ⟨2 * (n - 1), by ring⟩
  · show ([some (Sum.inl (Sum.inl 0)), some (Sum.inr (Sum.inl ⟨0, (0 : Fin 3)⟩)),
      some (Sum.inr (Sum.inr ⟨0, (0 : Fin 1)⟩)), some (Sum.inr (Sum.inl ⟨0, (1 : Fin 3)⟩)),
      some (Sum.inr (Sum.inr ⟨1, (0 : Fin 1)⟩)), none, some (Sum.inl (Sum.inr 0)),
      some (Sum.inl (Sum.inr 1)), some (Sum.inr (Sum.inl ⟨0, (2 : Fin 3)⟩))] :
        List (vertexA n M).ActionFactor).Pairwise fun a b => keyA a < keyA b
    simp [keyA]
  · show ∀ a ∈ ([some (Sum.inl (Sum.inl 0)), some (Sum.inr (Sum.inl ⟨0, (0 : Fin 3)⟩)),
      some (Sum.inr (Sum.inl ⟨0, (1 : Fin 3)⟩)), some (Sum.inr (Sum.inl ⟨0, (2 : Fin 3)⟩)),
      some (Sum.inl (Sum.inr 0)), some (Sum.inr (Sum.inr ⟨0, (0 : Fin 1)⟩)),
      some (Sum.inl (Sum.inr 1)), some (Sum.inr (Sum.inr ⟨1, (0 : Fin 1)⟩)), none] :
        List (vertexA n M).ActionFactor), a ∈ ([some (Sum.inl (Sum.inl 0)),
      some (Sum.inr (Sum.inl ⟨0, (0 : Fin 3)⟩)), some (Sum.inr (Sum.inr ⟨0, (0 : Fin 1)⟩)),
      some (Sum.inr (Sum.inl ⟨0, (1 : Fin 3)⟩)), some (Sum.inr (Sum.inr ⟨1, (0 : Fin 1)⟩)), none,
      some (Sum.inl (Sum.inr 0)), some (Sum.inl (Sum.inr 1)),
      some (Sum.inr (Sum.inl ⟨0, (2 : Fin 3)⟩))] : List (vertexA n M).ActionFactor)
    simp

theorem formDegree_vertexA : (vertexA n M).formDegree = 0 := by
  show (∑ _ : Fin (0 + 1), 0) + 2 * n - (0 * (n + 1) + 2 * n) = 0
  simp

/-- **Its form is one.** -/
theorem collapseForm_vertexA {P : PolarisedManifold n} (W : ResidualSpace P) (hn : n ≠ 0) {y : P.N}
    (hy : y ∈ P.aPart) (w : Fin (vertexA n P.M).formDegree → EuclideanSpace ℝ (Fin n)) :
    W.collapseForm (vertexA n P.M) y w = 1 := by
  rw [W.collapseForm_star (vertexA n P.M) (Or.inl hn) rfl hy, sign_vertexA,
    wedgeValue_boundaryCoefficients _ formDegree_vertexA]
  simp [mul_comm (n + 1) 2, pow_mul]

end TwoFields

end FieldTheoryResults.BVBFV.Heisenberg
