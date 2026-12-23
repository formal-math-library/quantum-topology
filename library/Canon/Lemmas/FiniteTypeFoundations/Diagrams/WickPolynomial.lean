import Canon.Lemmas.FiniteTypeFoundations.Diagrams.SeriesWick
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.WickStrutMove
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Derivation.Basic

/-!
# A gluing as a polynomial in its weight

A linear functional of the gluing of a fixed combination of diagrams is a polynomial in the
weight of the pairs of colours, homogeneous in the degree that is lost. Multiplying the diagrams
by half the struts of a matrix `L` applies to it the derivation that sends the weight `w` to
`w L w`.

## Main definitions and results

* `sandwich L u`: the weight `u L u`.
* `DiagramSpace.wickPoly ψ`: the polynomial; `eval_wickPoly`.
* `DiagramSpace.wickPoly_isHomogeneous`: its degree.
* `DiagramSpace.wickPoly_halfStruts_mul`: the derivation rule.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.GaussianParts MvPolynomial

variable {C S : Type}

/-- The product rule of a derivation for a finite product. -/
theorem derivation_prod {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq ι]
    (D : Derivation R A A) (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih,
      Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum, add_comm]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i hi => ?_)
    have hai : a ≠ i := fun e => ha (e ▸ hi)
    rw [Finset.erase_insert_of_ne hai, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h)),
      mul_assoc]

section sandwich

variable [Fintype S] {R R' : Type*} [CommRing R] [Algebra ℚ R] [CommRing R'] [Algebra ℚ R']

/-- The weight `u L u` of a matrix `L`, symmetrised, between two copies of a weight `u`. -/
def sandwich (L : Matrix S S ℚ) (u : Sym2 S → R) : Sym2 S → R :=
  Sym2.lift ⟨fun x y => ∑ a, ∑ b, algebraMap ℚ R (L a b / 2) *
      (u s(a, x) * u s(b, y) + u s(a, y) * u s(b, x)),
    fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      congrArg _ (add_comm _ _)⟩

/-- Maps of algebras commute with the weight `u L u`. -/
theorem map_sandwich (φ : R →ₐ[ℚ] R') (L : Matrix S S ℚ) (u : Sym2 S → R) (z : Sym2 S) :
    φ (sandwich L u z) = sandwich L (fun z => φ (u z)) z := by
  induction z using Sym2.ind with
  | _ x y => simp [sandwich]

end sandwich

namespace DiagramSpace

/-- Maps of rings commute with extending a weight by zero. -/
theorem map_rightWeight {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (w : Sym2 S → R) (z : Sym2 (C ⊕ S)) :
    φ (rightWeight w z) = rightWeight (fun z => φ (w z)) z := by
  induction z using Sym2.ind with
  | _ a b => rcases a with a | a <;> rcases b with b | b <;> simp

variable (ψ : DiagramSpace ℚ C →ₗ[ℚ] ℚ)

/-- The functional of one gluing of named legs. -/
def gluedValue {L : Type} [Fintype L] [DecidableEq L] (col : L → C ⊕ S) (m : LegPairs L) :
    Space ℚ L →ₗ[ℚ] ℚ :=
  ψ.comp ((keepLeft ℚ).toLinearMap.comp
    ((ofSpace ℚ fun y : {l // m.1 l = l} => col y.1).comp (Space.contract ℚ 0 m.1 m.2)))

/-- The polynomial in the weight of a functional of the gluings of named legs. -/
def wickPolyAt {L : Type} [Fintype L] [DecidableEq L] (col : L → C ⊕ S) :
    Space ℚ L →ₗ[ℚ] MvPolynomial (Sym2 S) ℚ :=
  ∑ m : LegPairs L, (gluedValue ψ col m).smulRight
    (pairWeight (fun z => rightWeight (X : Sym2 S → MvPolynomial (Sym2 S) ℚ) (z.map col)) m.1)

/-- Its value at a weight. -/
theorem eval_wickPolyAt {L : Type} [Fintype L] [DecidableEq L] (col : L → C ⊕ S) (w : Sym2 S → ℚ)
    (x : Space ℚ L) :
    eval w (wickPolyAt ψ col x) = ψ (keepLeft ℚ (glueExpAt 0 (rightWeight w) col x)) := by
  simp only [wickPolyAt, LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum,
    glueExpAt_apply, map_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_eval, smul_eq_mul, mul_comm]
  refine congrArg₂ (· * ·) ((map_prod (eval w) _ _).trans (Finset.prod_congr rfl fun z _ => ?_)) rfl
  rw [map_rightWeight]
  simp only [eval_X]

/-- **The functional of a gluing as a polynomial in the weight.** -/
def wickPoly : DiagramSpace ℚ (C ⊕ S) →ₗ[ℚ] MvPolynomial (Sym2 S) ℚ :=
  lift (fun _ _ _ col => wickPolyAt ψ col) fun L L' _ _ _ _ e col x =>
    MvPolynomial.funext fun w => by
      rw [eval_wickPolyAt, eval_wickPolyAt, glueExpAt_relabelLegs]

/-- The value of the polynomial at a weight is the functional of the gluing. -/
theorem eval_wickPoly (w : Sym2 S → ℚ) (x : DiagramSpace ℚ (C ⊕ S)) :
    eval w (wickPoly ψ x) = ψ (wick 0 w x) := by
  refine LinearMap.congr_fun (f := (aeval w).toLinearMap.comp (wickPoly ψ))
    (g := ψ.comp (wick 0 w)) (hom_ext fun n L _ _ G col => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, wickPoly, lift_of, wick_apply, glueExp_of]
  exact eval_wickPolyAt ψ col w (G.cls ℚ)

/-! ### The degree -/

/-- An involution moves an even number of legs, two in each of its pairs. -/
theorem card_fixed_add_two_mul_movedPairs {L : Type} [Fintype L] [DecidableEq L]
    (m : LegPairs L) :
    Fintype.card {l // m.1 l = l} + 2 * (movedPairs m.1).card = Fintype.card L := by
  have h : Fintype.card {l // ¬ m.1 l = l} = 2 * (movedPairs m.1).card := by
    rw [← Fintype.card_congr (pairEnds m), Fintype.card_prod, Fintype.card_coe, Fintype.card_bool,
      mul_comm]
  rw [← h, Fintype.card_subtype_compl]
  have := Fintype.card_subtype_le fun l => m.1 l = l
  omega

/-- The functional of the degree `n` part of a gluing of a graph: a gluing counts only when it
loses the right number of pairs. -/
theorem gluedValue_degreeProj_eq_zero (φ : DiagramSpace ℚ C →ₗ[ℚ] ℚ) {n j : ℕ} {V L : Type}
    [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] (G : Diagram V L)
    (hG : Fintype.card V + Fintype.card L = 2 * j) (col : L → C ⊕ S) (m : LegPairs L)
    (hm : n + (movedPairs m.1).card ≠ j) :
    gluedValue (φ.comp (degreeProj n)) col m (G.cls ℚ) = 0 := by
  rw [gluedValue, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, Space.contract_cls, AlgHom.toLinearMap_apply, map_smul, map_smul, ofSpace_cls]
  have hcard := card_fixed_add_two_mul_movedPairs m
  rcases colours_left_or_right (fun y : {l // m.1 l = l} => col y.1) with ⟨c, hc⟩ | ⟨y, s, hy⟩
  · rw [hc, keepLeft_of, map_smul,
      degreeProj_eq_zero (show j - (movedPairs m.1).card ≠ n by omega)
        (of_mem_degreePart _ _ (by omega)), smul_zero, map_zero]
  · rw [keepLeft_of_inr _ _ (l := y) hy, smul_zero, map_zero, map_zero]

/-- The part of degree `n` of the gluing of diagrams of degree `j` is homogeneous of degree
`j - n` in the weight, and zero when `j < n`. -/
theorem wickPoly_isHomogeneous (φ : DiagramSpace ℚ C →ₗ[ℚ] ℚ) {n j : ℕ}
    {x : DiagramSpace ℚ (C ⊕ S)} (hx : x ∈ degreePart ℚ (C ⊕ S) j) :
    (wickPoly (φ.comp (degreeProj n)) x).IsHomogeneous (j - n) ∧
      (j < n → wickPoly (φ.comp (degreeProj n)) x = 0) := by
  classical
  induction hx using Submodule.span_induction with
  | zero => exact ⟨by rw [map_zero]; exact isHomogeneous_zero _ _ _, fun _ => map_zero _⟩
  | add a b _ _ ha hb =>
    rw [map_add]
    exact ⟨ha.1.add hb.1, fun h => by rw [ha.2 h, hb.2 h, add_zero]⟩
  | smul r a _ ha =>
    rw [map_smul]
    exact ⟨(homogeneousSubmodule _ ℚ _).smul_mem r ha.1, fun h => by rw [ha.2 h, smul_zero]⟩
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [basedOf_eq]
    obtain ⟨r, hr⟩ := even_card_vertices D.graph
    have hG : Fintype.card D.V + Fintype.card D.L = 2 * j := by
      rw [ListedDiagram.degree] at hD
      omega
    rw [wickPoly, lift_of, wickPolyAt, LinearMap.sum_apply]
    simp only [LinearMap.smulRight_apply]
    refine ⟨IsHomogeneous.sum _ _ _ fun m _ => ?_, fun h => Finset.sum_eq_zero fun m _ => ?_⟩
    · by_cases hm : n + (movedPairs m.1).card = j
      · refine (homogeneousSubmodule _ ℚ _).smul_mem _ ?_
        rw [show j - n = ∑ _z ∈ movedPairs m.1, 1 by rw [Finset.sum_const, smul_eq_mul]; omega]
        refine IsHomogeneous.prod _ _ _ fun z _ => ?_
        induction z.map (colour D) using Sym2.ind with
        | _ a b =>
          rcases a with a | a <;> rcases b with b | b <;>
            simp [isHomogeneous_zero, isHomogeneous_X]
      · rw [gluedValue_degreeProj_eq_zero φ D.graph hG _ m hm, zero_smul]
        exact isHomogeneous_zero _ _ _
    · rw [gluedValue_degreeProj_eq_zero φ D.graph hG _ m (by omega), zero_smul]

/-! ### Struts between the glued colours -/

variable [Fintype S]

/-- Half the struts of `L` between the glued colours. -/
def halfStruts (L : Matrix S S ℚ) : DiagramSpace ℚ (C ⊕ S) :=
  recolour ℚ Sum.inr (strutsOfMatrix ℚ ((1 / 2 : ℚ) • L))

/-- The two directions in which a pair is met by half the struts of `L`. -/
def halfMove (L : Matrix S S ℚ) (w : Sym2 S → ℚ) (p q : C ⊕ S) : ℚ :=
  ∑ a, ∑ b, L a b / 2 * (rightWeight w s(Sum.inr a, p) * rightWeight w s(Sum.inr b, q))

/-- The derivation at a pair of colours. -/
theorem eval_mkDerivation_rightWeight (L : Matrix S S ℚ) (w : Sym2 S → ℚ) (p q : C ⊕ S) :
    eval w (mkDerivation ℚ (sandwich L (X : Sym2 S → MvPolynomial (Sym2 S) ℚ))
      (rightWeight (X : Sym2 S → MvPolynomial (Sym2 S) ℚ) s(p, q))) =
      halfMove L w p q + halfMove L w q p := by
  rcases p with p | p <;> rcases q with q | q <;>
    simp [halfMove, sandwich, mkDerivation_X, mul_add, Finset.sum_add_distrib]

variable {L : Type} [Fintype L] [DecidableEq L]

/-- The derivation of the weight of a pairing is a sum over the moved legs. -/
theorem eval_mkDerivation_pairWeight (A : Matrix S S ℚ) (w : Sym2 S → ℚ) (col : L → C ⊕ S)
    (m : LegPairs L) :
    eval w (mkDerivation ℚ (sandwich A (X : Sym2 S → MvPolynomial (Sym2 S) ℚ))
      (pairWeight (fun z => rightWeight (X : Sym2 S → MvPolynomial (Sym2 S) ℚ) (z.map col)) m.1)) =
      ∑ l : {l // m.1 l ≠ l}, halfMove A w (col l.1) (col (m.1 l.1)) *
        ∏ z ∈ (movedPairs m.1).erase s(l.1, m.1 l.1), rightWeight w (z.map col) := by
  rw [pairWeight, derivation_prod, map_sum, ← Finset.sum_coe_sort,
    ← Fintype.sum_equiv (pairEnds m) _ _ fun _ => rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : z.1 = s(z.1.out.1, m.1 z.1.out.1) := (eq_mk_out_of_mem m z.2).1.symm
  rw [map_mul, map_prod, Fintype.sum_bool]
  simp only [map_rightWeight, eval_X, pairEnds, Equiv.coe_fn_mk, cond_true, cond_false, m.2]
  rw [show s(m.1 z.1.out.1, z.1.out.1) = s(z.1.out.1, m.1 z.1.out.1) from Sym2.eq_swap, ← hz,
    ← add_mul, mul_comm]
  refine congrArg₂ (· * ·) ?_ rfl
  conv_lhs => rw [hz, Sym2.map_mk]
  rw [eval_mkDerivation_rightWeight, add_comm]

/-- Gluing one leg moved by half the struts, at one pairing. -/
theorem sum_moved_pairWeight (A : Matrix S S ℚ) (w : Sym2 S → ℚ) (col : L → C ⊕ S)
    (m : LegPairs L) {l : L} (hl : m.1 l ≠ l) :
    ∑ a, ∑ b, A a b / 2 * (rightWeight w s(Sum.inr a, col l) *
        pairWeight (fun z => rightWeight w (z.map (Function.update col l (Sum.inr b)))) m.1) =
      halfMove A w (col l) (col (m.1 l)) *
        ∏ z ∈ (movedPairs m.1).erase s(l, m.1 l), rightWeight w (z.map col) := by
  simp only [halfMove, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [pairWeight, ← Finset.mul_prod_erase _ _ (mk_mem_movedPairs hl),
    Finset.prod_congr rfl (g := fun z => rightWeight w (z.map col)) fun z hz => ?_]
  · rw [Sym2.map_mk, Function.update_self, Function.update_of_ne hl]
    ring
  · obtain ⟨hne, hz⟩ := Finset.mem_erase.mp hz
    induction z using Sym2.ind with
    | _ p q =>
      obtain ⟨rfl, -⟩ := (mk_mem_movedPairs_iff m p q).mp hz
      rw [Sym2.map_mk, Sym2.map_mk, Function.update_of_ne fun e => hne (by rw [e]),
        Function.update_of_ne fun e => hne (by rw [← e, m.2, Sym2.eq_swap])]

omit [Fintype S] in
/-- The functional of the gluing of a graph with one leg moved. -/
theorem gluedValue_update (col : L → C ⊕ S) (m : LegPairs L) (l : L) (b : S) (x : Space ℚ L) :
    gluedValue ψ (Function.update col l (Sum.inr b)) m x =
      if m.1 l = l then 0 else gluedValue ψ col m x := by
  rw [gluedValue, gluedValue]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  split_ifs with h
  · rw [keepLeft_ofSpace_inr (fun y : {z // m.1 z = z} => Function.update col l (Sum.inr b) y.1)
      (l := ⟨l, h⟩) (Function.update_self _ _ _), map_zero]
  · rw [show (fun y : {z // m.1 z = z} => Function.update col l (Sum.inr b) y.1) =
        fun y : {z // m.1 z = z} => col y.1 from
      funext fun y => Function.update_of_ne (fun e => h (by rw [← e]; exact y.2)) _ _]

/-- The functional of one pairing of a gluing by half the struts and a graph. -/
theorem sum_moved_gluedValue (A : Matrix S S ℚ) (w : Sym2 S → ℚ) (col : L → C ⊕ S)
    (m : LegPairs L) (x : Space ℚ L) :
    ∑ a, ∑ b, ∑ l, A a b / 2 * (rightWeight w s(Sum.inr a, col l) *
        (pairWeight (fun z => rightWeight w (z.map (Function.update col l (Sum.inr b)))) m.1 *
          gluedValue ψ (Function.update col l (Sum.inr b)) m x)) =
      eval w (gluedValue ψ col m x • mkDerivation ℚ
        (sandwich A (X : Sym2 S → MvPolynomial (Sym2 S) ℚ))
        (pairWeight (fun z => rightWeight (X : Sym2 S → MvPolynomial (Sym2 S) ℚ) (z.map col))
          m.1)) := by
  rw [smul_eval, eval_mkDerivation_pairWeight, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_comm) (Finset.sum_comm.trans ?_)
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => m.1 l ≠ l)]
  refine Eq.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => ?_)
    (Finset.sum_eq_zero fun l _ => ?_)) (add_zero _)
  · rw [← sum_moved_pairWeight A w col m l.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [gluedValue_update, if_neg l.2]
    ring
  · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rw [gluedValue_update, if_pos (not_not.mp l.2), mul_zero, mul_zero, mul_zero]

/-- **Half the struts of `L` act as the derivation** `w ↦ w L w`. -/
theorem wickPoly_halfStruts_mul (A : Matrix S S ℚ) (x : DiagramSpace ℚ (C ⊕ S)) :
    wickPoly ψ (halfStruts A * x) =
      mkDerivation ℚ (sandwich A (X : Sym2 S → MvPolynomial (Sym2 S) ℚ)) (wickPoly ψ x) := by
  classical
  refine MvPolynomial.funext fun w => LinearMap.congr_fun
    (f := (aeval w).toLinearMap.comp ((wickPoly ψ).comp (mulHom ℚ (C ⊕ S) (halfStruts A))))
    (g := (aeval w).toLinearMap.comp ((mkDerivation ℚ
      (sandwich A (X : Sym2 S → MvPolynomial (Sym2 S) ℚ))).toLinearMap.comp (wickPoly ψ)))
    (hom_ext fun n K _ _ G col => ?_) x
  change eval w (wickPoly ψ (halfStruts A * of ℚ G col)) =
    eval w (mkDerivation ℚ (sandwich A X) (wickPoly ψ (of ℚ G col)))
  have hrhs : eval w (mkDerivation ℚ (sandwich A X) (wickPoly ψ (of ℚ G col))) =
      ∑ m : LegPairs K, ∑ a, ∑ b, ∑ l, A a b / 2 * (rightWeight w s(Sum.inr a, col l) *
        (pairWeight (fun z => rightWeight w (z.map (Function.update col l (Sum.inr b)))) m.1 *
          gluedValue ψ (Function.update col l (Sum.inr b)) m (G.cls ℚ))) := by
    rw [wickPoly, lift_of, wickPolyAt, LinearMap.sum_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [LinearMap.smulRight_apply, Derivation.map_smul]
    exact (sum_moved_gluedValue ψ A w col m _).symm
  have hterm : ∀ (b : S) (l : K),
      ψ (wick 0 w (of ℚ G (Function.update col l (Sum.inr b)))) = ∑ m : LegPairs K,
        pairWeight (fun z => rightWeight w (z.map (Function.update col l (Sum.inr b)))) m.1 *
          gluedValue ψ (Function.update col l (Sum.inr b)) m (G.cls ℚ) := fun b l => by
    rw [wick_apply, glueExp_of, glueExpAt_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
    rfl
  rw [hrhs, eval_wickPoly, mul_comm, halfStruts, strutsOfMatrix]
  simp only [map_sum, map_smul, recolour_strut, Finset.mul_sum, mul_smul_comm, wick_mul_strut_inr,
    legMoveHom_of, hterm, smul_eq_mul, Matrix.smul_apply]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  ring

end DiagramSpace

end FiniteTypeFoundations

end
