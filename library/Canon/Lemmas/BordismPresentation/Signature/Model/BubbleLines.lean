/-
The classes on the closed-up surface of the middle of a bubble.
-/
import Canon.Bordism.SignatureGluing
import Canon.Lemmas.BordismPresentation.Signature.Model.BoundingGluing
import Canon.Lemmas.BordismPresentation.Signature.Model.CircleClass
import Canon.Lemmas.BordismPresentation.Signature.Model.MappingCylinderMap
import Mathlib.Topology.TietzeExtension

/-!
# The classes of the middle of a bubble

The composite `S` of `R : A → A₂` and `P : A₂ → A` has on its closed-up surface maps to the
circle given by maps of the two surfaces which agree over the middle and vanish over the ends.
Let `χ` be `0` or `1 / 2` on each part of the bounding surface of the middle.  Then `χ` on `R`
and `1 - χ` on `P` give a map `a` over the bounding 3-manifold of `S`, and changing `q` on `P` by
a real function equal to `m (1 - 2 χ) + k` over the middle and to zero over the waist adds `m a`
to its class.

## Main results

* `BordismPresentation.Signature.exists_closedMap`: maps of the three pieces of a closed-up
  surface which agree on the seams are one map.
* `BordismPresentation.Signature.exists_bubble_lifts`: the map `a` with its lifts.
* `BordismPresentation.Signature.circleClass_change`: the class of the changed map.
-/

open CategoryTheory Set Function Manifold AlgebraicTopology BordismB BordismB.CSig
open scoped Manifold ContDiff Topology
open BordismPresentation.SignatureLayer

noncomputable section

namespace BordismPresentation.Signature

variable {A A₂ B : Obj}

/-- Maps of the three pieces of a closed-up surface which agree on the seams are one map. -/
theorem exists_closedMap (f : Hom A B) {T : Type*} [TopologicalSpace T]
    {u : A.bounding.carrier → T} {v : f.bordism.carrier → T} {w : B.bounding.carrier → T}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w)
    (hin : ∀ y, u (A.bounding.outEnd y) = v (f.bordism.inEnd y))
    (hout : ∀ y, v (f.bordism.outEnd y) = w (B.bounding.outEnd y)) :
    ∃ m : C(f.closed.carrier, T), (∀ p, m (f.inclIn p) = u p) ∧
      (∀ p, m (f.inclBordism p) = v p) ∧ ∀ p, m (f.inclOut p) = w p := by
  obtain ⟨G, a₁, a₂, c, hG, hC, hI, hS⟩ := f.isClosedUp
  obtain ⟨g, hg, g₁, g₂⟩ := exists_continuous_of_images
    (hG.continuous_left.isClosedEmbedding hG.injective_left)
    (hG.continuous_right.isClosedEmbedding hG.injective_right) continuous_id
    (fun x => hG.2.2.1.1.ge (mem_univ x)) hu hv fun a b hab => by
      obtain ⟨y, rfl, rfl⟩ := (hG.eq_iff a b).1 hab
      exact hin y
  obtain ⟨ε, hε, he⟩ := hG.exists_outCollar
  obtain ⟨m, hm, m₁, m₂⟩ := exists_continuous_of_images
    (hC.continuous_left.isClosedEmbedding hC.injective_left)
    (hC.continuous_right.isClosedEmbedding hC.injective_right) continuous_id
    (fun x => hC.2.2.1.1.ge (mem_univ x)) hg
    (show Continuous (w : B.bounding.reverse.carrier → T) from hw) fun a b hab => by
      obtain ⟨y, rfl, rfl⟩ := (hC.eq_iff a b).1 hab
      rw [← he _ (Unoriented.BordismB.TwoBordism.halfLineMk_zero_lt hε y),
        g₂ _ _ rfl]
      exact hout y
  refine ⟨⟨m, hm⟩, fun p => ?_, fun p => ?_, fun p => m₂ _ p rfl⟩
  · exact (m₁ _ (a₁ p) (congrFun hI p)).trans (g₁ _ p rfl)
  · exact (m₁ _ (a₂ p) (congrFun hS p)).trans (g₂ _ p rfl)

/-- An integer is zero on the circle. -/
theorem coe_intCast_unitAddCircle (m : ℤ) : ((m : ℝ) : UnitAddCircle) = 0 := by
  rw [show (m : ℝ) = m • (1 : ℝ) by simp, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]

/-- The inclusion of the closed-up surface in the bounding 3-manifold, as a continuous map. -/
def boundaryMap (f : Hom A B) : C(f.closed.carrier, f.bounding.carrier) :=
  ⟨f.boundaryIncl, f.continuous_incl.2⟩

variable {R : Hom A A₂} {P : Hom A₂ A} {S : Hom A A} {a₁ : R.bordism.carrier → S.bordism.carrier}
  {a₂ : P.bordism.carrier → S.bordism.carrier} {k₁ : R.bounding.carrier → S.bounding.carrier}
  {k₂ : P.bounding.carrier → S.bounding.carrier}

/-- A real function on the bounding surface of an end extends over the bounding 3-manifold. -/
theorem exists_extension {X : Type*} [TopologicalSpace X] [CompactSpace X] {Y : Type}
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {i : X → Y} (hi : Continuous i)
    (hinj : Injective i) (χ : C(X, ℝ)) : ∃ φ : C(Y, ℝ), ∀ x, φ (i x) = χ x := by
  obtain ⟨φ, hφ⟩ := ContinuousMap.exists_extension (hi.isClosedEmbedding hinj) χ
  exact ⟨φ, fun x => DFunLike.congr_fun hφ x⟩

/-- Maps of the two bounding surfaces of the ends and of the two surfaces which agree on the
seams are one map of the closed-up surface of a composite. -/
theorem exists_compositeMap (hS : R.IsGluing P S a₁ a₂ k₁ k₂) {T : Type*} [TopologicalSpace T]
    {vI : A.bounding.carrier → T} {vR : R.bordism.carrier → T} {vP : P.bordism.carrier → T}
    {vO : A.bounding.carrier → T} (hI : Continuous vI) (hR : Continuous vR) (hP : Continuous vP)
    (hO : Continuous vO) (hIR : ∀ y, vI (A.bounding.outEnd y) = vR (R.bordism.inEnd y))
    (hRP : ∀ y, vR (R.bordism.outEnd y) = vP (P.bordism.inEnd y))
    (hPO : ∀ y, vP (P.bordism.outEnd y) = vO (A.bounding.outEnd y)) :
    ∃ q : C(S.closed.carrier, T), (∀ p, q (S.inclIn p) = vI p) ∧ (∀ p, q (S.inclOut p) = vO p) ∧
      (∀ p, q (S.inclBordism (a₁ p)) = vR p) ∧ ∀ p, q (S.inclBordism (a₂ p)) = vP p := by
  have hSb := hS.1
  obtain ⟨ε, hε, he⟩ := hSb.exists_inCollar
  obtain ⟨ε', hε', he'⟩ := hSb.exists_outCollar
  obtain ⟨b, hb, b₁, b₂⟩ := exists_continuous_of_images
    (hSb.continuous_left.isClosedEmbedding hSb.injective_left)
    (hSb.continuous_right.isClosedEmbedding hSb.injective_right) continuous_id
    (fun x => hSb.2.2.1.1.ge (mem_univ x)) hR hP fun p p' hp => by
      obtain ⟨y, rfl, rfl⟩ := (hSb.eq_iff p p').1 hp
      exact hRP y
  obtain ⟨q, q₁, q₂, q₃⟩ := exists_closedMap S hI hb hO
    (fun y => (hIR y).trans (b₁ _ _
      (he _ (Unoriented.BordismB.TwoBordism.halfLineMk_zero_lt hε y)).symm).symm)
    fun y => (b₂ _ _
      (he' _ (Unoriented.BordismB.TwoBordism.halfLineMk_zero_lt hε' y)).symm).trans (hPO y)
  exact ⟨q, q₁, q₃, fun p => (q₂ _).trans (b₁ _ p rfl), fun p => (q₂ _).trans (b₂ _ p rfl)⟩

/-- Every point of the closed-up surface of a composite lies on one of the four parts. -/
theorem forall_closed_composite (hS : R.IsGluing P S a₁ a₂ k₁ k₂) {p : S.closed.carrier → Prop}
    (hI : ∀ x, p (S.inclIn x)) (hR : ∀ x, p (S.inclBordism (a₁ x)))
    (hP : ∀ x, p (S.inclBordism (a₂ x))) (hO : ∀ x, p (S.inclOut x)) (z : S.closed.carrier) :
    p z := by
  obtain ⟨G, b₁, b₂, c, hG, hC, hI', hS'⟩ := S.isClosedUp
  rcases hC.2.2.1.1.ge (mem_univ z) with ⟨g, rfl⟩ | ⟨o, rfl⟩
  · rcases hG.2.2.1.1.ge (mem_univ g) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [show c (b₁ x) = S.inclIn x from (congrFun hI' x).symm]
      exact hI x
    · rw [show c (b₂ x) = S.inclBordism x from (congrFun hS' x).symm]
      rcases hS.1.2.2.1.1.ge (mem_univ x) with ⟨r, rfl⟩ | ⟨r, rfl⟩
      exacts [hR r, hP r]
  · exact hO o

/-- **The map over the bounding 3-manifold.**  The functions `χ` on one factor and `1 - χ` on
the other give a map to the circle over the bounding 3-manifold of the composite. -/
theorem exists_bubble_lifts (hS : R.IsGluing P S a₁ a₂ k₁ k₂) (χ : C(A₂.bounding.carrier, ℝ))
    (hχ : ∀ p, χ p = 0 ∨ χ p = 1 / 2) :
    ∃ (a : C(S.closed.carrier, UnitAddCircle)) (rI : C(A.bounding.carrier, ℝ))
      (rR : C(R.bordism.carrier, ℝ)) (rP : C(P.bordism.carrier, ℝ))
      (rO : C(A.bounding.carrier, ℝ)),
      circleClass a ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 (boundaryMap S)) ∧
      ((∀ p, a (S.inclIn p) = rI p) ∧ (∀ p, a (S.inclOut p) = rO p) ∧
        (∀ p, a (S.inclBordism (a₁ p)) = rR p) ∧ ∀ p, a (S.inclBordism (a₂ p)) = rP p) ∧
      (∀ y, rI (A.bounding.outEnd y) = rR (R.bordism.inEnd y)) ∧
      (∀ y, rR (R.bordism.outEnd y) = χ (A₂.bounding.outEnd y)) ∧
      (∀ y, rP (P.bordism.inEnd y) = 1 - χ (A₂.bounding.outEnd y)) ∧
      ∀ y, rP (P.bordism.outEnd y) = rO (A.bounding.outEnd y) := by
  obtain ⟨-, -, hkI, hkR, hkP, hkO⟩ := id hS
  obtain ⟨⟨bR, iR, oR⟩, cR⟩ := R.continuous_incl
  obtain ⟨⟨bP, iP, oP⟩, cP⟩ := P.continuous_incl
  have injOut : Injective fun p => R.boundaryIncl (R.inclOut p) := by
    obtain ⟨G, _, _, c, _, hC, -, -⟩ := R.isClosedUp
    exact fun p p' h => hC.injective_right (congrArg Prod.snd (R.bounding.injective_targetCollar h))
  have injIn : Injective fun p => P.boundaryIncl (P.inclIn p) := by
    obtain ⟨G, b, _, c, hG, hC, hI, -⟩ := P.isClosedUp
    exact fun p p' h => (hI ▸ hC.injective_left.comp hG.injective_left)
      (congrArg Prod.snd (P.bounding.injective_targetCollar h))
  obtain ⟨φR, hφR⟩ := exists_extension
    (show Continuous (fun p : A₂.bounding.carrier => R.boundaryIncl (R.inclOut p)) from cR.comp oR)
    injOut χ
  obtain ⟨φP, hφP⟩ := exists_extension (cP.comp iP) injIn (1 - χ)
  have hhalf : ∀ p, (χ p : UnitAddCircle) = ((1 - χ p : ℝ) : UnitAddCircle) := fun p => by
    rcases hχ p with h | h <;> rw [h]
    · rw [sub_zero, AddCircle.coe_period, QuotientAddGroup.mk_zero]
    · norm_num
  obtain ⟨G, hG, G₁, G₂⟩ := exists_boundingMap_of_isGluing hS
    (u := fun p => (φR p : UnitAddCircle)) (v := fun p => (φP p : UnitAddCircle))
    ((AddCircle.continuous_mk' 1).comp φR.continuous)
    ((AddCircle.continuous_mk' 1).comp φP.continuous) fun p =>
      (congrArg _ (hφR p)).trans ((hhalf p).trans (congrArg _ (hφP p)).symm)
  refine ⟨(⟨G, hG⟩ : C(S.bounding.carrier, UnitAddCircle)).comp (boundaryMap S),
    ⟨fun p => φR (R.boundaryIncl (R.inclIn p)), by fun_prop⟩,
    ⟨fun p => φR (R.boundaryIncl (R.inclBordism p)), by fun_prop⟩,
    ⟨fun p => φP (P.boundaryIncl (P.inclBordism p)), by fun_prop⟩,
    ⟨fun p => φP (P.boundaryIncl (P.inclOut p)), φP.continuous.comp (cP.comp oP)⟩,
    circleClass_mem_range (G := (⟨G, hG⟩ : C(S.bounding.carrier, UnitAddCircle))) fun _ => rfl,
    ⟨fun p => (congrArg G (hkI p)).trans (G₁ _), fun p => (congrArg G (hkO p)).trans (G₂ _),
      fun p => (congrArg G (hkR p)).trans (G₁ _), fun p => (congrArg G (hkP p)).trans (G₂ _)⟩,
    fun y => congrArg (fun z => φR (R.boundaryIncl z)) (R.inclIn_outEnd y),
    fun y => ?_, fun y => ?_,
    fun y => congrArg (fun z => φP (P.boundaryIncl z)) (P.inclOut_outEnd y).symm⟩
  · exact (congrArg (fun z => φR (R.boundaryIncl z)) (R.inclOut_outEnd y)).symm.trans (hφR _)
  · exact (congrArg (fun z => φP (P.boundaryIncl z)) (P.inclIn_outEnd y)).symm.trans (hφP _)

/-- An integral multiple of a point of the circle read on a representative. -/
theorem zsmul_coe_unitAddCircle (m : ℤ) (r : ℝ) :
    m • (r : UnitAddCircle) = ((m * r : ℝ) : UnitAddCircle) := by
  rw [← zsmul_eq_mul, AddCircle.coe_zsmul]

/-- **The change of a map by a real function.**  A map `q'` which is `q` changed on the second
surface by a real function, `m (1 - 2 χ) + k` over the middle and zero over the waist, has the
class of `q` plus `m` times that of `a`. -/
theorem circleClass_change (hS : R.IsGluing P S a₁ a₂ k₁ k₂) (χ : C(A₂.bounding.carrier, ℝ))
    {a q q' : C(S.closed.carrier, UnitAddCircle)} (rI : C(A.bounding.carrier, ℝ))
    (rR : C(R.bordism.carrier, ℝ)) (rP : C(P.bordism.carrier, ℝ)) (rO : C(A.bounding.carrier, ℝ))
    (ha : (∀ p, a (S.inclIn p) = rI p) ∧ (∀ p, a (S.inclOut p) = rO p) ∧
      (∀ p, a (S.inclBordism (a₁ p)) = rR p) ∧ ∀ p, a (S.inclBordism (a₂ p)) = rP p)
    (hIR : ∀ y, rI (A.bounding.outEnd y) = rR (R.bordism.inEnd y))
    (hRm : ∀ y, rR (R.bordism.outEnd y) = χ (A₂.bounding.outEnd y))
    (hPm : ∀ y, rP (P.bordism.inEnd y) = 1 - χ (A₂.bounding.outEnd y))
    (hPO : ∀ y, rP (P.bordism.outEnd y) = rO (A.bounding.outEnd y))
    (qI : ∀ p, q' (S.inclIn p) = q (S.inclIn p)) (qO : ∀ p, q' (S.inclOut p) = q (S.inclOut p))
    (qR : ∀ p, q' (S.inclBordism (a₁ p)) = q (S.inclBordism (a₁ p)))
    (ℓ : C(P.bordism.carrier, ℝ))
    (qP : ∀ p, q' (S.inclBordism (a₂ p)) = q (S.inclBordism (a₂ p)) + (ℓ p : UnitAddCircle))
    (m k : ℤ) (hℓw : ∀ y, ℓ (P.bordism.outEnd y) = 0)
    (hℓm : ∀ y, ℓ (P.bordism.inEnd y) = m * (1 - 2 * χ (A₂.bounding.outEnd y)) + k) :
    circleClass q' = circleClass ((1 : ℤ) • q + m • a) := by
  obtain ⟨L, LI, LO, LR, LP⟩ := exists_compositeMap hS
    (vI := fun p => (k : ℝ) - m * rI p) (vR := fun p => (k : ℝ) - m * rR p)
    (vP := fun p => ℓ p - m * rP p) (vO := fun p => -(m * rO p))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (fun y => by simp only [hIR])
    (fun y => by rw [hRm, hPm, hℓm]; ring) fun y => by rw [hℓw, hPO, zero_sub]
  refine circleClass_eq_of_lift (-L) fun x => ?_
  rw [one_zsmul, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.neg_apply]
  refine forall_closed_composite (p := fun x => q x + m • a x = q' x + ((-L x : ℝ) :
    UnitAddCircle)) hS ?_ ?_ ?_ ?_ x <;> intro p
  · rw [qI, ha.1, LI, zsmul_coe_unitAddCircle, neg_sub, AddCircle.coe_sub,
      coe_intCast_unitAddCircle, sub_zero]
  · rw [qR, ha.2.2.1, LR, zsmul_coe_unitAddCircle, neg_sub, AddCircle.coe_sub,
      coe_intCast_unitAddCircle, sub_zero]
  · rw [qP, ha.2.2.2, LP, zsmul_coe_unitAddCircle, neg_sub, AddCircle.coe_sub, add_assoc,
      add_sub_cancel]
  · rw [qO, ha.2.1, LO, zsmul_coe_unitAddCircle, neg_neg]

end BordismPresentation.Signature
