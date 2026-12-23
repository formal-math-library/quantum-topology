import Canon.GaussDiagram.BasedRealizable
import Canon.GaussDiagram.Based.Sanity
import Canon.GaussDiagram.KnotRealizable.Sanity
import Canon.Lemmas.GaussDiagram.BasedCrossed
import Canon.Lemmas.GaussDiagram.BasedCut
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.Tactic.NormNum.Inv

/-!
# Tests for realizable based Gauss diagrams

The based diagrams of both trefoils and the diagrams with at most one arrow are realizable; two
arrows that cross each other are not, by Gauss's parity condition.  A based diagram is realizable
exactly if the Gauss diagram on the circle from which it is cut is the Gauss diagram of a plane
knot diagram, whichever way the circle is closed up and wherever the base point is put.  The
formal sums of realizable diagrams are the free abelian group on the realizable diagrams, a
subgroup of the group of all formal sums.
-/

namespace BasedGaussDiagram

open Tests GaussDiagramB

/-! ### Based diagrams used in the tests -/

/-- The based Gauss diagram of the left trefoil: the diagram `trefoil` with three negative
arrows. -/
def Tests.leftTrefoil : BasedGaussDiagram where
  arrows := 3
  partner := fun i => i + 3
  isHead := fun i => decide (i.val % 2 = 1)
  sign := fun _ => -1
  partner_partner := by decide
  isHead_partner := by decide
  sign_partner _ := rfl

/-! ### The circle closed up -/

/-- **The closed diagram decides**: if the based diagram `D` is the Gauss diagram `G` on a circle
cut open at a base point, then `D` is realizable exactly if `G` is the Gauss diagram of a plane
knot diagram.  So it does not matter which diagram on the circle is taken. -/
theorem isRealizable_iff_of_isCutOf {D : BasedGaussDiagram} {G : GaussDiagramB 1}
    (h : D.IsCutOf G) : D.IsRealizable ↔ G.IsKnotRealizable :=
  ⟨fun ⟨_, h', hG'⟩ => hG'.iso (iso_of_cut h' h), fun hG => ⟨G, h, hG⟩⟩

/-- **Gauss's parity condition**: in a realizable based Gauss diagram the two points of a pair
have positions of different parity, so an even number of points lies between them. -/
theorem IsRealizable.odd_add_partner {D : BasedGaussDiagram} (h : D.IsRealizable)
    (i : Fin (2 * D.arrows)) : Odd ((i : ℕ) + (D.partner i : ℕ)) := by
  obtain ⟨G, hcut, hG⟩ := h
  obtain ⟨e, he, hD⟩ := exists_equiv_of_cut hcut
  have hm := next_pow_apply e he i ((D.partner i : ℕ) + (2 * D.arrows - i))
  have hlt := (D.partner i).2
  have hlt' := i.2
  have hidx : ((i : ℕ) + ((D.partner i : ℕ) + (2 * D.arrows - i))) % (2 * D.arrows) =
      D.partner i := by
    rw [show (i : ℕ) + ((D.partner i : ℕ) + (2 * D.arrows - i)) =
      (D.partner i : ℕ) + 2 * D.arrows by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  simp only [hidx, Fin.eta] at hm
  rw [(hD i).2.1] at hm
  have hodd := odd_of_isKnotRealizable G hG (e i).1 (e i).2 _ hm
  rw [Nat.odd_iff] at hodd ⊢
  omega

/-- A realizable based Gauss diagram has as many arrows as some plane knot diagram has crossings. -/
theorem IsRealizable.exists_crossingNumber_eq {D : BasedGaussDiagram} (h : D.IsRealizable) :
    ∃ P : Diagram.PlaneDiagram 1, P.crossingNumber = D.arrows := by
  obtain ⟨G, hcut, hG⟩ := h
  obtain ⟨e, -, -⟩ := exists_equiv_of_cut hcut
  obtain ⟨P, hP, -⟩ := hG.exists_crossingNumber_eq
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at hcard
  exact ⟨P, by omega⟩

/-! ### Examples -/

/-- The based diagram without arrows is realizable: it comes from the round circle. -/
theorem isRealizable_empty : Tests.empty.IsRealizable :=
  ⟨noArrows, ⟨fun i => i.elim0, rfl, fun i => i.elim0⟩, isKnotRealizable_noArrows⟩

/-- The four based diagrams with one arrow are realizable: they come from a circle with one kink,
with the base point before or after the kink. -/
theorem isRealizable_oneArrow (h : Bool) (s : ℤˣ) : (oneArrow h s).IsRealizable := by
  refine ⟨oneLoop s, ⟨![((0 : Fin 1), h), (0, !h)], ?_, fun i => ?_⟩, isKnotRealizable_oneLoop s⟩
  · cases h
    · rfl
    · exact (by decide : (↑[tail (0 : Fin 1), head 0] : Cycle (Fin 1 × Bool)) =
        (↑[head (0 : Fin 1), tail 0] : Cycle (Fin 1 × Bool)))
  · fin_cases i <;> exact ⟨rfl, rfl, rfl⟩

/-- Every based Gauss diagram with at most one arrow is realizable. -/
theorem isRealizable_of_arrows_le_one (D : BasedGaussDiagram) (h : D.arrows ≤ 1) :
    D.IsRealizable := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
  · rw [eq_empty_of_arrows_eq_zero D h0]
    exact isRealizable_empty
  · obtain ⟨b, s, rfl⟩ := exists_eq_oneArrow D h1
    exact isRealizable_oneArrow b s

/-- The based diagram of the trefoil with three positive arrows is the Gauss diagram of the
standard trefoil diagram with positive crossings, cut open before its first overpass. -/
theorem isCutOf_trefoil : trefoil.IsCutOf (trefoilDiagram 1) :=
  ⟨![tail 0, head 1, tail 2, head 0, tail 1, head 2], rfl, by decide⟩

/-- The based diagram of the right trefoil, with three positive arrows, is realizable. -/
theorem isRealizable_trefoil : trefoil.IsRealizable :=
  ⟨_, isCutOf_trefoil, isKnotRealizable_trefoilDiagram 1⟩

/-- **The left trefoil**: the based diagram with three negative arrows, each crossing the two
others, is realizable; it is cut from the Gauss diagram of the plane diagram of the left
trefoil. -/
theorem isRealizable_leftTrefoil : leftTrefoil.IsRealizable :=
  ⟨trefoilDiagram (-1), ⟨![tail 0, head 1, tail 2, head 0, tail 1, head 2], rfl, by decide⟩,
    isKnotRealizable_trefoilDiagram (-1)⟩

/-! ### A based diagram that is not realizable -/

/-- **Not every based Gauss diagram is realizable**: two arrows that cross each other are not,
whatever their signs, since one point lies between the two ends of each arrow. -/
theorem not_isRealizable_crossedPair (s t : ℤˣ) : ¬ (crossedPair s t).IsRealizable := fun h => by
  have h0 : Odd (0 + 2) := h.odd_add_partner (0 : Fin 4)
  exact absurd h0 (by decide)

/-- The based diagram of two crossed arrows is cut from a Gauss diagram on the circle which no
plane knot diagram has. -/
theorem isCutOf_crossedPair (s t : ℤˣ) : (crossedPair s t).IsCutOf (crossedBigonDiagram s t) :=
  ⟨![tail 0, tail 1, head 0, head 1], rfl, fun i => by fin_cases i <;> exact ⟨rfl, rfl, rfl⟩⟩

/-- Realizable diagrams are not the diagrams of classical knots: two crossed arrows of opposite
signs are not realizable, although a second Reidemeister move of Gauss diagrams carries the
diagram on the circle from which they are cut to the diagram without arrows. -/
theorem not_isRealizable_crossedPair_of_virtualEquiv (s : ℤˣ) :
    ¬ (crossedPair s (-s)).IsRealizable ∧ (crossedPair s (-s)).IsCutOf (crossedCircle s (-s)) ∧
      (crossedCircle s (-s)).VirtualEquiv emptyCircle ∧ emptyCircle.IsKnotRealizable :=
  ⟨not_isRealizable_crossedPair s (-s), isCutOf_crossedPair s (-s), virtualEquiv_crossedCircle s,
    isKnotRealizable_of_arrows_eq_zero _ rfl⟩

/-! ### The base point -/

/-- Moving the base point past one point of the diagram does not change the Gauss diagram on the
circle from which the based diagram is cut. -/
theorem isCutOf_rotate_iff (D : BasedGaussDiagram) (G : GaussDiagramB 1) :
    (rotate D).IsCutOf G ↔ D.IsCutOf G := by
  change (∃ e : Fin (2 * D.arrows) → Fin G.arrows × Bool, G.circle 0 = ↑(List.ofFn e) ∧
    ∀ j, (e j).2 = D.isHead (finRotate _ j) ∧
      (e ((finRotate _).symm (D.partner (finRotate _ j)))).1 = (e j).1 ∧
      G.sign (e j).1 = D.sign (finRotate _ j)) ↔ _
  constructor
  · rintro ⟨e, he, h⟩
    refine ⟨e ∘ (finRotate _).symm, ?_, fun i => ?_⟩
    · rw [he, ← coe_ofFn_comp_finRotate (e ∘ (finRotate _).symm)]
      congr 2
      funext j
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    · have hi := h ((finRotate _).symm i)
      simp only [Equiv.apply_symm_apply] at hi
      exact hi
  · rintro ⟨e, he, h⟩
    refine ⟨e ∘ finRotate _, by rw [he, coe_ofFn_comp_finRotate], fun j => ?_⟩
    have hj := h (finRotate _ j)
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact hj

/-- **Realizability does not depend on the base point**: a based diagram is realizable exactly if
the diagram seen from a base point moved past one point is.  The long knots with these two
diagrams have the same closure. -/
theorem isRealizable_rotate_iff (D : BasedGaussDiagram) :
    (rotate D).IsRealizable ↔ D.IsRealizable :=
  exists_congr fun G => and_congr_left' (isCutOf_rotate_iff D G)

/-! ### The formal sums of realizable diagrams -/

/-- The formal sums of realizable diagrams are Mathlib's free abelian group on the set of the
realizable based Gauss diagrams, a diagram corresponding to the sum whose only term is this
diagram, with coefficient `1`. -/
theorem ZGDre.exists_addEquiv_freeAbelianGroup :
    ∃ e : FreeAbelianGroup {D : BasedGaussDiagram // D.IsRealizable} ≃+ ZGDre,
      ∀ D, e (FreeAbelianGroup.of D) = Finsupp.single D 1 :=
  ⟨FreeAbelianGroup.equivFinsupp _, fun D => FreeAbelianGroup.toFinsupp_of D⟩

/-- **Extension by additivity**: a function on the realizable diagrams with values in an abelian
group, such as the values of a knot invariant on the long knots that the diagrams encode, extends
to the formal sums by exactly one additive map. -/
theorem ZGDre.existsUnique_addMonoidHom {A : Type*} [AddCommGroup A]
    (v : {D : BasedGaussDiagram // D.IsRealizable} → A) :
    ∃! φ : ZGDre →+ A, ∀ D, φ (Finsupp.single D 1) = v D := by
  refine ⟨Finsupp.liftAddHom fun D => zmultiplesHom A (v D), fun D => ?_, fun ψ hψ => ?_⟩
  · simp
  · refine Finsupp.addHom_ext' fun D => AddMonoidHom.ext_int ?_
    simpa using hψ D

/-- Every formal sum has a negative: the coefficients may be negative. -/
theorem ZGDre.exists_add_eq_zero (x : ZGDre) : ∃ y : ZGDre, x + y = 0 :=
  ⟨-x, add_neg_cancel x⟩

/-- A realizable diagram is not twice a formal sum: the coefficients are integers. -/
theorem ZGDre.add_self_ne_single (D : {D : BasedGaussDiagram // D.IsRealizable}) (x : ZGDre) :
    x + x ≠ Finsupp.single D 1 := by
  intro h
  have h1 := DFunLike.congr_fun h D
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at h1
  omega

/-- Formal sums are added coefficient by coefficient. -/
theorem ZGDre.add_apply (x y : ZGDre) (D : {D : BasedGaussDiagram // D.IsRealizable}) :
    (x + y) D = x D + y D :=
  Finsupp.add_apply x y D

/-- Every diagram of a formal sum in `ℤGDre` is realizable. -/
theorem ZGDre.isRealizable_of_mem_support (x : ZGDre) :
    ∀ D ∈ x.support, (D : BasedGaussDiagram).IsRealizable :=
  fun D _ => D.2

/-- **`ℤGDre` inside `ℤGD`**: sending each realizable diagram to itself embeds the formal sums of
realizable diagrams into the formal sums of all based Gauss diagrams, onto the sums all of whose
diagrams are realizable. -/
theorem ZGDre.exists_injective_addMonoidHom :
    ∃ ι : ZGDre →+ ZGD, Function.Injective ι ∧
      (∀ D, ι (Finsupp.single D 1) = Finsupp.single (D : BasedGaussDiagram) 1) ∧
      ∀ y : ZGD, y ∈ ι.range ↔ ∀ D, y D ≠ 0 → D.IsRealizable := by
  classical
  have hnot : ∀ (x : ZGDre) (D : BasedGaussDiagram), ¬ D.IsRealizable →
      Finsupp.mapDomain Subtype.val x D = 0 := fun x D hD =>
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨D', rfl⟩; exact hD D'.2)
  refine ⟨Finsupp.mapDomain.addMonoidHom Subtype.val,
    Finsupp.mapDomain_injective Subtype.val_injective, fun D => Finsupp.mapDomain_single,
    fun y => ⟨?_, fun hy => ⟨y.subtypeDomain _, ?_⟩⟩⟩
  · rintro ⟨x, rfl⟩ D hD
    by_contra hD'
    exact hD (hnot x D hD')
  · ext D
    by_cases hD : D.IsRealizable
    · exact Finsupp.mapDomain_apply Subtype.val_injective (y.subtypeDomain IsRealizable) ⟨D, hD⟩
    · have h0 : y D = 0 := by_contra fun h => hD (hy D h)
      rw [h0]
      exact hnot _ D hD

/-- Two crossed arrows are not a formal sum of realizable diagrams: under any additive map to
`ℤGD` that sends each realizable diagram to itself, no formal sum of realizable diagrams goes to
the based diagram of two crossed arrows. -/
theorem ZGDre.single_crossedPair_notMem_range (ι : ZGDre →+ ZGD)
    (hι : ∀ D, ι (Finsupp.single D 1) = Finsupp.single (D : BasedGaussDiagram) 1) (s t : ℤˣ) :
    Finsupp.single (crossedPair s t) 1 ∉ ι.range := by
  classical
  have hι' : ι = Finsupp.mapDomain.addMonoidHom Subtype.val := by
    refine Finsupp.addHom_ext' fun D => AddMonoidHom.ext_int ?_
    simpa using hι D
  rintro ⟨x, hx⟩
  have h1 := DFunLike.congr_fun hx (crossedPair s t)
  rw [hι', Finsupp.single_eq_same] at h1
  have h0 : Finsupp.mapDomain Subtype.val x (crossedPair s t) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨D', hD'⟩
      exact not_isRealizable_crossedPair s t (hD' ▸ D'.2))
  exact absurd (h0.symm.trans h1) (by decide)

/-- The writhe of a realizable diagram, the sum of the signs of its arrows, extends to an additive
function on the formal sums of realizable diagrams, with the value `-3` on the diagram of the left
trefoil, `3` on the diagram of the right trefoil, and `-3 - 2 * 3 = -9` on the sum
`left trefoil - 2 · right trefoil`. -/
theorem ZGDre.exists_writhe :
    ∃ w : ZGDre →+ ℤ, (∀ D, w (Finsupp.single D 1) =
        ∑ i ∈ Finset.univ.filter (fun i => D.1.isHead i = true), (D.1.sign i : ℤ)) ∧
      w (Finsupp.single ⟨leftTrefoil, isRealizable_leftTrefoil⟩ 1) = -3 ∧
      w (Finsupp.single ⟨trefoil, isRealizable_trefoil⟩ 1) = 3 ∧
      w (Finsupp.single ⟨leftTrefoil, isRealizable_leftTrefoil⟩ 1 -
        (2 : ℤ) • Finsupp.single ⟨trefoil, isRealizable_trefoil⟩ 1) = -9 := by
  obtain ⟨w, hw, -⟩ := ZGDre.existsUnique_addMonoidHom fun D =>
    ∑ i ∈ Finset.univ.filter (fun i => D.1.isHead i = true), (D.1.sign i : ℤ)
  have h1 : w (Finsupp.single ⟨leftTrefoil, isRealizable_leftTrefoil⟩ 1) = -3 := by
    rw [hw]
    decide
  have h2 : w (Finsupp.single ⟨trefoil, isRealizable_trefoil⟩ 1) = 3 :=
    (hw _).trans trefoil_writhe
  refine ⟨w, hw, h1, h2, ?_⟩
  rw [map_sub, map_zsmul, h1, h2]
  rfl

section Competitors

/-- Formal sums of realizable diagrams with natural numbers as coefficients do not all have a
negative: the diagram without arrows, as a sum with one term, has none. -/
theorem ZGDre.nat_not_exists_add_eq_zero :
    ¬ ∀ x : {D : BasedGaussDiagram // D.IsRealizable} →₀ ℕ,
      ∃ y : {D : BasedGaussDiagram // D.IsRealizable} →₀ ℕ, x + y = 0 := by
  intro h
  obtain ⟨y, hy⟩ := h (Finsupp.single ⟨Tests.empty, isRealizable_empty⟩ 1)
  have h1 := DFunLike.congr_fun hy ⟨Tests.empty, isRealizable_empty⟩
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at h1
  exact absurd h1 (by
    rw [Finsupp.zero_apply]
    omega)

/-- With rational numbers as coefficients a realizable diagram is twice a formal sum: the diagram
without arrows is twice the sum whose only term is this diagram with the coefficient `1 / 2`. -/
theorem ZGDre.rat_not_add_self_ne_single :
    ¬ ∀ (D : {D : BasedGaussDiagram // D.IsRealizable})
      (x : {D : BasedGaussDiagram // D.IsRealizable} →₀ ℚ), x + x ≠ Finsupp.single D 1 := by
  intro h
  refine h ⟨Tests.empty, isRealizable_empty⟩
    (Finsupp.single ⟨Tests.empty, isRealizable_empty⟩ (1 / 2)) ?_
  rw [← Finsupp.single_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num]

/-- Among the formal sums of all based Gauss diagrams some have a diagram which is not
realizable: the sum whose only term is the diagram of two crossed arrows. -/
theorem ZGDre.not_forall_isRealizable_of_mem_support :
    ¬ ∀ x : BasedGaussDiagram →₀ ℤ, ∀ D ∈ x.support, D.IsRealizable := by
  intro h
  refine not_isRealizable_crossedPair 1 1 (h (Finsupp.single (crossedPair 1 1) 1) _ ?_)
  rw [Finsupp.mem_support_iff, Finsupp.single_eq_same]
  exact one_ne_zero

end Competitors

end BasedGaussDiagram
