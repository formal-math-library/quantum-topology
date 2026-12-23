import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.EndHeights
import Canon.Bridge.Proofs.Export.Skein.TopCoefficient.StackExponent
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.PlusPiece

/-!
# The power of the parameter in the value of an embedded diagram with positive signs

In an ideal triangle let the ends on each side be numbered so that an end which comes before
another in the direction of the boundary has the larger number. Exchanging the heights of two
neighbours changes the count of the pairs of ends on one side whose numbers increase with the
heights, less the pairs whose numbers decrease, by two and the value by the square of the
parameter. If on stacks this count is the form of the triangle on the exponents of the arcs, it is
the power of the parameter in the value at all heights.

## Main definitions

* `Canon.IdealTriangulation.endOrderSum`: the count.

## Main results

* `Canon.IdealTriangulation.value_plus_eq_zpow_smul_monomial`
-/

noncomputable section

open Set Finset
open scoped Manifold Matrix

namespace Canon.IdealTriangulation

open Skein BasedQuantumTorus MulOpposite

/-- The pairs of points of one class whose places increase with the levels, less those whose places
decrease. -/
def endOrderSum {ι E L : Type*} [Fintype ι] [DecidableEq E] [LinearOrder L] (e : ι → E)
    (u : ι → L) (place : ι → ℕ) : ℤ :=
  ∑ p, ∑ q, if e p = e q ∧ u p < u q then ((place q : ℤ) - place p).sign else 0

section Count

variable {ι E L : Type*} [Fintype ι] [DecidableEq E] [LinearOrder L] {e : ι → E} {u : ι → L}
  {place : ι → ℕ}

/-- The count depends on the order of the levels within the classes only. -/
theorem endOrderSum_congr {L' : Type*} [LinearOrder L'] {w : ι → L'}
    (h : ∀ p q, e p = e q → (u p < u q ↔ w p < w q)) :
    endOrderSum e u place = endOrderSum e w place :=
  sum_congr rfl fun p _ => sum_congr rfl fun q _ => if_congr (and_congr_right (h p q)) rfl rfl

/-- Exchanging the levels of two neighbours of a class changes the count by two. -/
theorem endOrderSum_comp_swap [DecidableEq ι] (hu : Function.Injective fun p => (e p, u p))
    {p q : ι} (hpq : e p = e q) (hlt : u p < u q)
    (hgap : ∀ a, e a = e p → ¬(u p < u a ∧ u a < u q)) :
    endOrderSum e u place =
      endOrderSum e (u ∘ Equiv.swap p q) place + 2 * ((place q : ℤ) - place p).sign := by
  have hne : p ≠ q := fun h => (h ▸ hlt).false
  -- a third point of the class is above both or below both
  have hside : ∀ a, e a = e p → a ≠ p → a ≠ q →
      (u a < u p ↔ u a < u q) ∧ (u p < u a ↔ u q < u a) := fun a ha h1 h2 => by
    have n₁ : u a ≠ u p := fun h => h1 (hu (Prod.ext ha h))
    have n₂ : u a ≠ u q := fun h => h2 (hu (Prod.ext (ha.trans hpq) h))
    have := hgap a ha
    constructor <;> constructor <;> intro h
    · exact h.trans hlt
    · exact n₁.lt_or_gt.resolve_right fun h' => this ⟨h', h⟩
    · exact n₂.lt_or_gt.resolve_left fun h' => this ⟨h, h'⟩
    · exact hlt.trans h
  have hsame : ∀ a b, e a = e b → ¬(a = p ∧ b = q) → ¬(a = q ∧ b = p) →
      ((u ∘ Equiv.swap p q) a < (u ∘ Equiv.swap p q) b ↔ u a < u b) := fun a b hab h₁ h₂ => by
    simp only [Function.comp_apply]
    rcases eq_or_ne a b with rfl | hab'
    · simp
    rcases eq_or_ne a p with rfl | hap
    · have hbq : b ≠ q := fun h => h₁ ⟨rfl, h⟩
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab'.symm hbq]
      exact (hside b hab.symm hab'.symm hbq).2.symm
    rcases eq_or_ne a q with rfl | haq
    · have hbp : b ≠ p := fun h => h₂ ⟨rfl, h⟩
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbp hab'.symm]
      exact (hside b (hab.symm.trans hpq.symm) hbp hab'.symm).2
    rcases eq_or_ne b p with rfl | hbp
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hap haq]
      exact (hside a hab hap haq).1.symm
    rcases eq_or_ne b q with rfl | hbq
    · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hap haq]
      exact (hside a (hab.trans hpq.symm) hap haq).1
    · rw [Equiv.swap_apply_of_ne_of_ne hap haq, Equiv.swap_apply_of_ne_of_ne hbp hbq]
  have key : ∀ a b, (if e a = e b ∧ u a < u b then ((place b : ℤ) - place a).sign else 0) =
      (if e a = e b ∧ (u ∘ Equiv.swap p q) a < (u ∘ Equiv.swap p q) b then
          ((place b : ℤ) - place a).sign else 0) +
        ((if a = p ∧ b = q then ((place q : ℤ) - place p).sign else 0) +
          (if a = q ∧ b = p then ((place q : ℤ) - place p).sign else 0)) := fun a b => by
    by_cases h₁ : a = p ∧ b = q
    · obtain ⟨rfl, rfl⟩ := h₁
      simp [hpq, hlt, hlt.not_gt, hne]
    by_cases h₂ : a = q ∧ b = p
    · obtain ⟨rfl, rfl⟩ := h₂
      simp only [hpq, hlt, hlt.not_gt, hne, hne.symm, Function.comp_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right, and_self, and_false,
        if_true, if_false]
      rw [show ((place b : ℤ) - place a) = -((place a : ℤ) - place b) by ring, Int.sign_neg]
      ring
    rw [if_neg h₁, if_neg h₂, add_zero, add_zero]
    exact if_congr (and_congr_right fun h => (hsame a b h h₁ h₂).symm) rfl rfl
  simp only [endOrderSum]
  rw [sum_congr rfl fun a _ => sum_congr rfl fun b _ => key a b]
  simp [sum_add_distrib, ite_and, two_mul]

end Count

variable {P : MarkedSurface} {R : Type*} [CommRing R]

/-- An algebra map with the values of a triangle sends an embedded diagram of arcs between
different sides with positive signs to the monomial of its numbers of ends times the power of the
parameter given by the count of the pairs of ends on one side, if places on the sides increase
against the boundary and for two stacked arcs the count is the form on their exponents. -/
theorem value_plus_eq_zpow_smul_monomial (hP : P.IsIdealTriangle) (T : IdealTriangulation P)
    (ω : Rˣ) (g : StatedSkeinAlgebra P.puncturedOrientation ω⁻¹ →ₐ[R]
      (T.gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ)
    (hg : T.HasCornerValues ω fun α =>
      unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α)))
    (β : Tangle P.punctured) (hβ : β.IsEmbeddedDiagram) (hloop : β.numLoops = 0)
    (hne : ∀ i, T.endEdge β (i, false) ≠ T.endEdge β (i, true)) (place : β.End → ℕ)
    (hplace : ∀ p q, T.endEdge β p = T.endEdge β q →
      P.BoundaryPrecedes (β.endPoint q).proj.1.1 (β.endPoint p).proj.1.1 → place p < place q)
    (hcross : ∀ i j, (∑ c, ∑ c', if T.endEdge β (i, c) = T.endEdge β (j, c') then
        ((place (j, c') : ℤ) - place (i, c)).sign else 0) =
      plusArcExponent (T.endEdge β) i ⬝ᵥ T.gluing.skewAdjacency *ᵥ
        plusArcExponent (T.endEdge β) j) :
    unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ ⟨β, fun _ => 1⟩)) =
      ((ω ^ endOrderSum (T.endEdge β) (fun p => (β.endPoint p).height) place : Rˣ) : R) •
        monomial ω T.gluing.skewAdjacency (signSum (T.endEdge β) fun _ => 1) := by
  classical
  have := P.secondCountableTopology_carrier
  have : LocallyCompactSpace P.punctured := P.punctured.isOpen.locallyCompactSpace
  let e := T.endEdge β
  let mk := StatedSkeinAlgebra.mk (R := R) P.puncturedOrientation ω⁻¹
  have hiso : ∀ {a b : StatedTangle P.punctured}, a.IsIsotopic b → mk a = mk b := fun h =>
    StatedSkeinAlgebra.mk_eq_of_isIsotopic h
  have hcomp : ∀ p q, β.endComponent p = β.endComponent q ↔ e p = e q := fun p q => by
    rw [← β.sameBoundaryEdge_iff_endComponent_eq]
    refine ⟨fun h => ((T.endEdge_eq_iff).2
      (T.mem_edge_of_sameBoundaryEdge h (T.endOnEdge_endEdge β p))).symm, fun h => ?_⟩
    exact T.sameBoundaryEdge_of_mem_edge (β.isTangleBand.end_boundary p.1 p.2)
      (T.endOnEdge_endEdge β p) ((T.endEdge_eq_iff).1 h.symm)
  have hown := Tangle.injective_endComponent_height (T := β)
  obtain ⟨v, hv, hbelow⟩ := hβ.exists_stacked_endHeights fun i h => hne i ((hcomp _ _).1 h)
  -- up to the power given by the count the class is that of the diagram at the stacked levels
  let r : (β.End → Ioo (0 : ℝ) 1) → (β.End → Ioo (0 : ℝ) 1) → Prop := fun u w =>
    ∀ hu, ∃ hw, ((ω ^ (-endOrderSum e u place) : Rˣ) : R) •
        mk ⟨hβ.withEndHeights u hu, fun _ => 1⟩ =
      ((ω ^ (-endOrderSum e w place) : Rˣ) : R) • mk ⟨hβ.withEndHeights w hw, fun _ => 1⟩
  have hr : r (fun p => ⟨(β.endPoint p).height, β.isTangleBand.arc_height p.1 _
      (endTime_mem p.2)⟩) v := by
    refine Canon.rel_of_forall_exchange β.endComponent (r := r)
      (fun h₁ h₂ hu => ?_) hown hv (fun u _ hsame hu => ⟨hv, ?_⟩)
      fun u _ p q hc hlt hgap _ _ hu => ?_
    · obtain ⟨hw, h₁⟩ := h₁ hu
      obtain ⟨hx, h₂⟩ := h₂ hw
      exact ⟨hx, h₁.trans h₂⟩
    · rw [endOrderSum_congr fun p q h => hsame p q ((hcomp p q).2 h)]
      congr 1
      refine hiso (StatedTangle.isIsotopic_withEndHeights ⟨hβ.withEndHeights u hu, fun _ => 1⟩
        (hβ.isEmbeddedDiagram_withEndHeights hu) (u := v) hv fun p q h => ?_)
      have hp := congrArg Prod.snd (hβ.proj_endPoint_withEndHeights hu p)
      have hq := congrArg Prod.snd (hβ.proj_endPoint_withEndHeights hu q)
      simp only at hp hq
      exact (show (_ : ℝ) < _ ↔ (u p : ℝ) < (u q : ℝ) by rw [← hp, ← hq]; rfl).trans (hsame p q h)
    have hσ : ∀ a, β.endComponent (Equiv.swap p q a) = β.endComponent a := fun a => by
      rcases eq_or_ne a p with rfl | h1
      · rw [Equiv.swap_apply_left, hc]
      rcases eq_or_ne a q with rfl | h2
      · rw [Equiv.swap_apply_right, hc]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hu' : Function.Injective fun a => (β.endComponent a, (u ∘ Equiv.swap p q) a) :=
      fun a b h => (Equiv.swap p q).injective (hu (by simpa [hσ] using h))
    refine ⟨hu', ?_⟩
    let α : StatedTangle P.punctured := ⟨β, fun _ => 1⟩
    obtain ⟨ψ, a, b, hψ, hab, hxp, hxq⟩ :=
      α.exists_chart_endPoints hβ hc hlt P.puncturedOrientation
    have hsum := endOrderSum_comp_swap (e := e) (place := place)
      (fun a b h => hu (Prod.ext ((hcomp a b).2 (congrArg Prod.fst h)) (congrArg Prod.snd h :)))
      ((hcomp p q).1 hc) hlt fun a ha => hgap a ((hcomp a p).2 ha)
    rw [hsum]
    rcases hab.lt_or_gt with hlt' | hlt'
    · -- the higher end is the earlier one
      have hs : ((place q : ℤ) - place p).sign = 1 := Int.sign_eq_one_of_pos <| by
        have := hplace p q ((hcomp p q).1 hc) (by
          change P.BoundaryPrecedes (α.endPoint q).proj.1.1 (α.endPoint p).proj.1.1
          rw [hxp, hxq]
          exact hψ.boundaryPrecedes hlt')
        omega
      have h := (StatedTangle.mk_withEndHeights_exchange (R := R) (A := ω⁻¹) α hβ hψ hxp hxq hlt'
        hu hlt hgap hu').1 rfl
      rw [show mk ⟨hβ.withEndHeights u hu, fun _ => 1⟩ = _ from h, smul_smul, ← Units.val_mul, hs]
      congr 2
      rw [inv_pow, inv_inv, ← zpow_natCast, ← zpow_add]
      congr 1
      push_cast
      ring
    · have hs : ((place q : ℤ) - place p).sign = -1 := Int.sign_eq_neg_one_of_neg <| by
        have := hplace q p ((hcomp p q).1 hc).symm (by
          change P.BoundaryPrecedes (α.endPoint p).proj.1.1 (α.endPoint q).proj.1.1
          rw [hxp, hxq]
          exact hψ.boundaryPrecedes hlt')
        omega
      have h := (StatedTangle.mk_withEndHeights_exchange (R := R) (A := ω⁻¹) α hβ hψ hxq hxp hlt'
        hu' (by simpa using hlt) (α.gap_comp_swap hc hgap)
        (α.injective_comp_swap_swap hu)).1 rfl
      have hback : mk ⟨hβ.withEndHeights ((u ∘ Equiv.swap p q) ∘ Equiv.swap q p)
          (α.injective_comp_swap_swap hu), fun _ => 1⟩ =
            mk ⟨hβ.withEndHeights u hu, fun _ => 1⟩ := by
        congr 3
        funext a
        simp [Equiv.swap_comm q p]
      rw [show mk ⟨hβ.withEndHeights (u ∘ Equiv.swap p q) hu', fun _ => 1⟩ = _ from h,
        show StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹
          ⟨hβ.withEndHeights ((u ∘ Equiv.swap p q) ∘ Equiv.swap q p)
            (α.injective_comp_swap_swap hu), α.state⟩ = _ from hback,
        smul_smul, ← Units.val_mul, hs]
      congr 2
      rw [inv_pow, inv_inv, ← zpow_natCast, ← zpow_add]
      congr 1
      push_cast
      ring
  obtain ⟨_, hmk⟩ := hr hown
  -- the value at the stacked levels
  have hval := value_plus_stack_eq hP T ω g hg
    ⟨hβ.withEndHeights v hv, fun _ => 1⟩ (fun _ => rfl) hloop
    (fun i s hs t ht h => (hβ.2.2.2.2 i i s hs t ht h).2)
    (hβ.isEmbeddedDiagram_withEndHeights hv).2.1 e (T.endOnEdge_endEdge β) hne
    (fun i => (i : ℤ)) (fun i j h => Fin.ext (by simpa using h))
    fun i j hij => hbelow i j (by simpa using hij)
  have hlevel : ∀ {i j : Fin β.numArcs} {c c' : Bool}, i < j → e (i, c) = e (j, c') →
      v (i, c) < v (j, c') := fun {i j c c'} hij h => by
    have hp := congrArg Prod.snd (hβ.proj_endPoint_withEndHeights hv (i, c))
    have hq := congrArg Prod.snd (hβ.proj_endPoint_withEndHeights hv (j, c'))
    simp only at hp hq
    have := (hbelow i j hij).2 c c' (.inl
      ((β.sameBoundaryEdge_iff_endComponent_eq (i, c) (j, c')).2 ((hcomp _ _).2 h)))
    exact (show (v (i, c) : ℝ) < v (j, c') by rw [← hp, ← hq]; exact this)
  have hstack : endOrderSum e v place = ∑ i : Fin β.numArcs, ∑ j : Fin β.numArcs,
      if ((i : ℕ) : ℤ) < (j : ℕ) then
      plusArcExponent e i ⬝ᵥ T.gluing.skewAdjacency *ᵥ plusArcExponent e j
      else 0 := by
    rw [endOrderSum, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_congr rfl fun c _ => Fintype.sum_prod_type _, Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · rw [if_pos (by exact_mod_cast (Fin.lt_def.1 hij)), ← hcross i j]
      exact sum_congr rfl fun c _ => sum_congr rfl fun c' _ =>
        if_congr (and_iff_left_of_imp (hlevel hij)) rfl rfl
    rw [if_neg fun h => hij (Fin.lt_def.2 (by exact_mod_cast h))]
    refine sum_eq_zero fun c _ => sum_eq_zero fun c' _ => if_neg fun ⟨h, hlt⟩ => ?_
    rcases (not_lt.1 hij).lt_or_eq with h' | rfl
    · exact hlt.not_gt (hlevel h' h.symm)
    · have : c = c' := by
        by_contra hcc
        cases c <;> cases c' <;> first | exact hcc rfl | exact hne _ h | exact hne _ h.symm
      exact (this ▸ hlt).false
  rw [← hstack] at hval
  rw [show StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ ⟨β, fun _ => 1⟩ = _ from
    hiso (StatedTangle.isIsotopic_withEndHeights ⟨β, fun _ => 1⟩ hβ hown fun p q _ => Iff.rfl)]
  have h := congrArg (fun x => ((ω ^ endOrderSum e (fun p => (β.endPoint p).height) place : Rˣ) : R)
    • unop (g x)) hmk
  have hΦ : endOrderSum e (fun p : β.End => (⟨(β.endPoint p).height, β.isTangleBand.arc_height
      p.1 _ (endTime_mem p.2)⟩ : Ioo (0 : ℝ) 1)) place =
      endOrderSum e (fun p => (β.endPoint p).height) place :=
    endOrderSum_congr fun _ _ _ => Iff.rfl
  simp only [map_smul, unop_smul, smul_smul, ← Units.val_mul, ← zpow_add, hΦ, add_neg_cancel,
    zpow_zero, Units.val_one, one_smul] at h
  refine h.trans ?_
  show _ • unop (g (mk _)) = _
  rw [show unop (g (mk ⟨hβ.withEndHeights v hv, fun _ => 1⟩)) = _ from hval, smul_smul,
    ← Units.val_mul, ← zpow_add]
  congr 2
  congr 1
  rw [add_assoc, neg_add_cancel, add_zero]

end Canon.IdealTriangulation
