/-
The weighted colour sums of doubles of half diagrams in a unitary modular category.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.CutPositivity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationRedirect

/-!
# Weighted colour sums of doubles

A half diagram has `g` arcs with pairs of ends on the cutting line and further closed components.
The double of two half diagrams `x` and `y` is `x` followed by `y` upside down: the arcs close up
to `g` circles and the other components of the two halves keep their own labels.  In a unitary
ribbon fusion category with positive dimensions the weighted colour sums of the doubles form a
positive semidefinite matrix.

## Main definitions

* `Canon.SlicedTangle.double`: the double of two half diagrams.

## Main results

* `Canon.HasPositiveDimensions.re_sum_colouringSum_double_nonneg`: positivity.
-/

noncomputable section

open CategoryTheory MonoidalCategory ComplexConjugate

namespace Canon

universe v u w w' i

namespace SlicedTangle

variable {κ : Type w} {κ' : Type w'}

/-- A row of pairs with new colours. -/
theorem map_pairEnds (σ : κ → κ') (l : List κ) :
    (cutPairEnds l).map (Prod.map σ _root_.id) = cutPairEnds (l.map σ) := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [cutPairEnds, ih]

/-- Colouring commutes with turning a slice upside down. -/
theorem Slice.colourStrands_upsideDown (f : κ → κ') (x : Slice κ (NoCoupon κ)) :
    (x.upsideDown.colourStrands f : Slice κ' (NoCoupon κ')) =
      (x.colourStrands f).upsideDown := by
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon box => exact box.elim
  | _ => simp [Slice.upsideDown, Slice.colourStrands, Generator.upsideDown,
      Generator.colourStrands]

/-- Colours given twice are colours given once, for colours in any universe. -/
theorem Slice.colourStrands_comp {μ : Type*} (f : μ → κ) (f' : κ → κ')
    (x : Slice μ (NoCoupon μ)) :
    ((x.colourStrands f : Slice κ (NoCoupon κ)).colourStrands f' : Slice κ' (NoCoupon κ')) =
      x.colourStrands (f' ∘ f) := by
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon box => exact box.elim
  | _ => simp [Slice.colourStrands, Generator.colourStrands, Prod.map]

variable {g m n : ℕ}

/-- The labels of the lower half in a double: those of the arcs and the first further ones. -/
def doubleLeft : Fin (g + m) → Fin (g + (m + n)) :=
  Fin.addCases (Fin.castAdd (m + n)) fun j => Fin.natAdd g (Fin.castAdd n j)

/-- The labels of the upper half in a double: those of the arcs and the last further ones. -/
def doubleRight : Fin (g + n) → Fin (g + (m + n)) :=
  Fin.addCases (Fin.castAdd (m + n)) fun j => Fin.natAdd g (Fin.natAdd m j)

/-- The double of two half diagrams with the same arcs: the first followed by the second upside
down, their further components labelled apart. -/
def double (l : List (Fin g))
    (x : SlicedTangle (Fin (g + m)) (NoCoupon _) [] (cutPairEnds (l.map (Fin.castAdd m))))
    (y : SlicedTangle (Fin (g + n)) (NoCoupon _) [] (cutPairEnds (l.map (Fin.castAdd n)))) :
    SlicedTangle (Fin (g + (m + n))) (NoCoupon _) [] [] :=
  ((x.colourStrands (doubleLeft (n := n))).copy rfl
      (t' := cutPairEnds (l.map (Fin.castAdd (m + n))))
      (by simp [map_pairEnds, doubleLeft, Function.comp_def])).comp
    ((y.colourStrands (doubleRight (m := m))).copy rfl
      (t' := cutPairEnds (l.map (Fin.castAdd (m + n))))
      (by simp [map_pairEnds, doubleRight, Function.comp_def])).upsideDown

/-- A half diagram coloured by given colours of the arcs and of the further components. -/
def colourHalf (l : List (Fin g))
    (x : SlicedTangle (Fin (g + m)) (NoCoupon _) [] (cutPairEnds (l.map (Fin.castAdd m))))
    (a : Fin g → κ) (b : Fin m → κ) :
    SlicedTangle κ (NoCoupon κ) [] (cutPairEnds (l.map a)) :=
  (x.colourStrands (Fin.append a b)).copy rfl (by simp [map_pairEnds, Function.comp_def])

/-- A coloured double is the lower coloured half followed by the upper one upside down. -/
theorem colourStrands_double (l : List (Fin g))
    (x : SlicedTangle (Fin (g + m)) (NoCoupon _) [] (cutPairEnds (l.map (Fin.castAdd m))))
    (y : SlicedTangle (Fin (g + n)) (NoCoupon _) [] (cutPairEnds (l.map (Fin.castAdd n))))
    (a : Fin g → κ) (b : Fin m → κ) (c : Fin n → κ) :
    ((double l x y).colourStrands (Fin.append a (Fin.append b c)) :
        SlicedTangle κ (NoCoupon κ) [] []) =
      (colourHalf l x a b).comp (colourHalf l y a c).upsideDown := by
  have hx : Fin.append a (Fin.append b c) ∘ doubleLeft (n := n) = Fin.append a b := by
    funext i
    induction i using Fin.addCases <;> simp [doubleLeft]
  have hy : Fin.append a (Fin.append b c) ∘ doubleRight (m := m) = Fin.append a c := by
    funext i
    induction i using Fin.addCases <;> simp [doubleRight]
  apply SlicedTangle.ext
  simp only [double, colourHalf, colourStrands, comp, copy, upsideDown, List.map_append,
    List.map_map, List.map_reverse]
  congr 1
  · exact List.map_congr_left fun s _ => (Slice.colourStrands_comp _ _ s).trans
      (by rw [hx])
  · refine congrArg List.reverse (List.map_congr_left fun s _ => ?_)
    simp only [Function.comp_apply]
    rw [Slice.colourStrands_upsideDown, Slice.colourStrands_comp, hy]

end SlicedTangle

namespace HasPositiveDimensions

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] [Finite (SimpleClass C)]

open SlicedTangle in
/-- **Positivity of doubles.** The weighted colour sums of the doubles of half diagrams with the
same arcs form a positive semidefinite matrix. -/
theorem re_sum_colouringSum_double_nonneg (h : HasPositiveDimensions C) (hU : IsUnitary C)
    {g : ℕ} (l : List (Fin g)) {ι : Type i} (S : Finset ι) (z : ι → ℂ) (n : ι → ℕ)
    (x : ∀ p, SlicedTangle (Fin (g + n p)) (NoCoupon _) []
      (cutPairEnds (l.map (Fin.castAdd (n p)))))
    (hx : ∀ p q, (double l (x p) (x q)).IsComponentLabelled) :
    0 ≤ (∑ p ∈ S, ∑ q ∈ S,
      z p * conj (z q) * colouringSum ℂ C (double l (x p) (x q)) (hx p q)).re := by
  classical
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨U⟩ := hU
  choose w hw0 hwr hη hε using fun s : SimpleClass C =>
    U.exists_dagger_duality s.rep (id_nonzero _) (h.conj_qdim s.rep).1 (h.conj_qdim s.rep).2
  have hdual : DaggerDuality (fun s : SimpleClass C => s.rep) U w := ⟨hw0, hwr, hη, hε⟩
  choose r hr hqr using fun s : SimpleClass C => h s.rep inferInstance
  have hq : ∀ s : SimpleClass C, qdim ℂ s.rep = r s := fun s => endScalar_eq_iff.2 (hqr s)
  -- the sum over the colours of the arcs of the forms of the weighted sums of coloured halves
  suffices H : ∀ p q, colouringSum ℂ C (double l (x p) (x q)) (hx p q) =
      ∑ a : Fin g → SimpleClass C, (∏ i, qdim ℂ (a i).rep) *
        ∑ b : Fin (n p) → SimpleClass C, ∑ c : Fin (n q) → SimpleClass C,
          ((∏ i, qdim ℂ (b i).rep) * conj (∏ i, qdim ℂ (c i).rep)) *
            endScalar ℂ (X := 𝟙_ C) (((colourHalf l (x p) a b).comp
              (colourHalf l (x q) a c).upsideDown).eval (fun s : SimpleClass C => s.rep)
                (noCouponMap fun s : SimpleClass C => s.rep)) by
    have hsum : (∑ p ∈ S, ∑ q ∈ S,
        z p * conj (z q) * colouringSum ℂ C (double l (x p) (x q)) (hx p q)) =
        ∑ a : Fin g → SimpleClass C, ((∏ i, r (a i) : ℝ) : ℂ) *
          ∑ P ∈ S.sigma fun p => (Finset.univ : Finset (Fin (n p) → SimpleClass C)),
            ∑ Q ∈ S.sigma fun p => (Finset.univ : Finset (Fin (n p) → SimpleClass C)),
              (z P.1 * ∏ i, qdim ℂ (P.2 i).rep) * conj (z Q.1 * ∏ i, qdim ℂ (Q.2 i).rep) *
                endScalar ℂ (X := 𝟙_ C) (((colourHalf l (x P.1) a P.2).comp
                  (colourHalf l (x Q.1) a Q.2).upsideDown).eval (fun s : SimpleClass C => s.rep)
                    (noCouponMap fun s : SimpleClass C => s.rep)) := by
      simp only [H, Finset.mul_sum, Finset.sum_sigma]
      rw [Finset.sum_comm]
      conv_lhs => enter [2, q]; rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun c _ => ?_
      simp only [map_mul, hq, Complex.ofReal_prod]
      ring
    rw [hsum, Complex.re_sum]
    refine Finset.sum_nonneg fun a _ => ?_
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg (Finset.prod_nonneg fun i _ => (hr _).le)
      (re_sum_endScalar_comp_upsideDown_nonneg hdual (fun s => ⟨r s, hr s, hq s⟩) _ _ _ _)
  intro p q
  rw [colouringSum]
  simp only [← eval_colourStrands]
  rw [← (Fin.appendEquiv g (n p + n q)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (Fin.appendEquiv (n p) (n q)).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc : conj (∏ i, qdim ℂ (c i).rep) = ∏ i, qdim ℂ (c i).rep :=
    (map_prod _ _ _).trans (Finset.prod_congr rfl fun i _ => (h.conj_qdim _).1)
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk]
  rw [colourStrands_double, Fin.prod_univ_add, Fin.prod_univ_add, hc]
  simp only [Fin.append_left, Fin.append_right]
  ring

end HasPositiveDimensions

end Canon

end
