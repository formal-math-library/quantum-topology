import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Objects
import Canon.Lemmas.CobordismLow.Companions.StructureBijections

/-!
# Bijections between sums of standard points are structural

A class of basis-preserving bijections between the sums of standard points named by words which
has the identities, is closed under composition, inversion and disjoint union, and holds the
rebracketings, the two insertions of an empty summand and the exchanges of summands, holds every
bijection: a point is moved into a first summand and the rest is matched by induction.

## Main definitions

* `CobordismLow.FramedPoints.IsStructuralClass`: the closure conditions.

## Main results

* `CobordismLow.FramedPoints.IsStructuralClass.all`: such a class holds every bijection.
-/

open Set Function Canon SymmetricMonoidalComputad
open Canon.Bord2.Oriented (Point)

noncomputable section

namespace CobordismLow

namespace FramedPoints

variable {X Y Z : FramedPoints}

/-- Conditions on a class of bijections between the sums named by words: it has the identities,
compositions, inverses and disjoint unions, rebracketings, insertions of an empty summand and
exchanges. The last four are given by their values on tagged points. -/
structure IsStructuralClass
    (C : ∀ {a b : Word Point}, (wordPoints a).Bijection (wordPoints b) → Prop) : Prop where
  refl : ∀ a, C (Bijection.refl (wordPoints a))
  trans : ∀ {a b c} {e : (wordPoints a).Bijection (wordPoints b)}
    {e' : (wordPoints b).Bijection (wordPoints c)}, C e → C e' → C (e.trans e')
  symm : ∀ {a b} {e : (wordPoints a).Bijection (wordPoints b)}, C e → C e.symm
  disjUnion : ∀ {a b a' b'} {e : (wordPoints a).Bijection (wordPoints a')}
    {e' : (wordPoints b).Bijection (wordPoints b')}, C e → C e' →
      C (a := .tensor a b) (b := .tensor a' b') (e.disjUnion e')
  associator : ∀ a b c (e : (wordPoints (.tensor (.tensor a b) c)).Bijection
      (wordPoints (.tensor a (.tensor b c)))),
    (∀ u ∈ (wordPoints a).carrier, e.toFun (pointTag 0 (pointTag 0 u)) = pointTag 0 u) →
    (∀ u ∈ (wordPoints b).carrier,
      e.toFun (pointTag 0 (pointTag 1 u)) = pointTag 1 (pointTag 0 u)) →
    (∀ u ∈ (wordPoints c).carrier, e.toFun (pointTag 1 u) = pointTag 1 (pointTag 1 u)) → C e
  leftUnitor : ∀ a (e : (wordPoints (.tensor .unit a)).Bijection (wordPoints a)),
    (∀ u ∈ (wordPoints a).carrier, e.toFun (pointTag 1 u) = u) → C e
  rightUnitor : ∀ a (e : (wordPoints a).Bijection (wordPoints (.tensor a .unit))),
    (∀ u ∈ (wordPoints a).carrier, e.toFun u = pointTag 0 u) → C e
  braiding : ∀ a b (e : (wordPoints (.tensor a b)).Bijection (wordPoints (.tensor b a))),
    (∀ u ∈ (wordPoints a).carrier, e.toFun (pointTag 0 u) = pointTag 1 u) →
    (∀ u ∈ (wordPoints b).carrier, e.toFun (pointTag 1 u) = pointTag 0 u) → C e

/-- The rebracketing has the values on tagged points asked of associators. -/
theorem exists_assoc_values (X Y Z : FramedPoints) :
    ∃ e : ((X.disjUnion Y).disjUnion Z).Bijection (X.disjUnion (Y.disjUnion Z)),
      (∀ u ∈ X.carrier, e.toFun (pointTag 0 (pointTag 0 u)) = pointTag 0 u) ∧
      (∀ u ∈ Y.carrier, e.toFun (pointTag 0 (pointTag 1 u)) = pointTag 1 (pointTag 0 u)) ∧
      ∀ u ∈ Z.carrier, e.toFun (pointTag 1 u) = pointTag 1 (pointTag 1 u) :=
  ⟨Bijection.assoc X Y Z,
    fun _ hu ↦ (Bijection.toFun_assoc (pointTag_zero_mem_iff.2 (pointTag_zero_mem_iff.2 hu))).trans
      (by simp [assocPoint]),
    fun _ hu ↦ (Bijection.toFun_assoc (pointTag_zero_mem_iff.2 (pointTag_one_mem_iff.2 hu))).trans
      (by simp [assocPoint]),
    fun _ hu ↦ (Bijection.toFun_assoc (pointTag_one_mem_iff.2 hu)).trans (by simp [assocPoint])⟩

/-- A bijection of unions which matches two one-point first summands restricts to one of the
second summands. -/
theorem exists_right {A A' B B' : FramedPoints}
    (f : (A.disjUnion B).Bijection (A'.disjUnion B')) {x x' : Ambient}
    (hA : ∀ u, u ∈ A.carrier ↔ u = x) (hA' : ∀ u, u ∈ A'.carrier ↔ u = x')
    (hf : f.toFun (pointTag 0 x) = pointTag 0 x') :
    ∃ f' : B.Bijection B', ∀ u ∈ B.carrier,
      f.toFun (pointTag 1 u) = pointTag 1 (f'.toFun u) := by
  have key : ∀ u ∈ B.carrier, ∃ w ∈ B'.carrier, f.toFun (pointTag 1 u) = pointTag 1 w := by
    intro u hu
    rcases mem_carrier_disjUnion.1 (f.mapsTo_toFun (pointTag_one_mem_iff.2 hu)) with
      ⟨w, hw, he⟩ | ⟨w, hw, he⟩
    · rw [(hA' w).1 hw, ← hf] at he
      have h := congrArg f.symm.toFun he
      rw [f.symm_toFun_toFun (pointTag_zero_mem_iff.2 ((hA x).2 rfl)),
        f.symm_toFun_toFun (pointTag_one_mem_iff.2 hu)] at h
      exact absurd h (pointTag_ne zero_ne_one x u)
    · exact ⟨w, hw, he.symm⟩
  have key' : ∀ w ∈ B'.carrier, ∃ u ∈ B.carrier,
      f.symm.toFun (pointTag 1 w) = pointTag 1 u := by
    intro w hw
    rcases mem_carrier_disjUnion.1 (f.symm.mapsTo_toFun (pointTag_one_mem_iff.2 hw)) with
      ⟨u, hu, he⟩ | ⟨u, hu, he⟩
    · have h := congrArg f.toFun he
      rw [f.toFun_symm_toFun (pointTag_one_mem_iff.2 hw), (hA u).1 hu, hf] at h
      exact absurd h (pointTag_ne zero_ne_one x' w)
    · exact ⟨u, hu, he.symm⟩
  let f' := Bijection.ofMaps (X := B) (Y := B')
    (fun u ↦ unshiftCoords (f.toFun (pointTag 1 u)))
    (fun w ↦ unshiftCoords (f.symm.toFun (pointTag 1 w)))
    (fun u hu ↦ by
      obtain ⟨w, hw, he⟩ := key u hu
      rw [he, unshiftCoords_pointTag, ← he, f.symm_toFun_toFun (pointTag_one_mem_iff.2 hu),
        unshiftCoords_pointTag]
      refine ⟨hw, rfl, ?_⟩
      have h := f.frame_toFun (pointTag_one_mem_iff.2 hu)
      rwa [he, frame_disjUnion_pointTag_one, frame_disjUnion_pointTag_one] at h)
    (fun w hw ↦ by
      obtain ⟨u, hu, he⟩ := key' w hw
      rw [he, unshiftCoords_pointTag, ← he, f.toFun_symm_toFun (pointTag_one_mem_iff.2 hw),
        unshiftCoords_pointTag]
      exact ⟨hu, rfl⟩)
  refine ⟨f', fun u hu ↦ ?_⟩
  obtain ⟨w, -, he⟩ := key u hu
  rw [(Bijection.toFun_ofMaps _ _ hu : f'.toFun u = _), he, unshiftCoords_pointTag]

/-- The two kinds of standard basis are different. -/
theorem eq_of_standardBasis_eq {p q : Point} (h : standardBasis p = standardBasis q) : p = q := by
  have := congrArg Prod.snd (congrFun h 1)
  cases p <;> cases q <;> simp [standardBasis] at this <;> first | rfl | linarith

namespace IsStructuralClass

variable {C : ∀ {a b : Word Point}, (wordPoints a).Bijection (wordPoints b) → Prop}
  (hC : IsStructuralClass @C)

include hC in
/-- Any point of a sum of standard points can be moved into a first standard point. -/
theorem exists_extract (w : Word Point) {p : Ambient} (hp : p ∈ (wordPoints w).carrier) :
    ∃ g r, ∃ d : (wordPoints w).Bijection (wordPoints (.tensor (.of g) r)),
      C d ∧ d.toFun p = pointTag 0 0 := by
  induction w generalizing p with
  | unit => exact absurd hp (Finset.notMem_empty p)
  | of g =>
    have hd : ∀ u ∈ (wordPoints (.of g)).carrier,
        (Bijection.rightUnit (wordPoints (.of g))).symm.toFun u = pointTag 0 u :=
      fun u hu ↦ Bijection.toFun_of_mem _ hu
    refine ⟨g, .unit, _, hC.rightUnitor _ _ hd, (hd p hp).trans ?_⟩
    have : p ∈ ({0} : Finset Ambient) := (standardPoint_spec g).1 ▸ hp
    rw [Finset.mem_singleton.1 this]
  | tensor a b iha ihb =>
    rcases mem_carrier_disjUnion.1 hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨g, r, d, hd, hdx⟩ := iha hq
      obtain ⟨α, h₁, h₂, h₃⟩ :=
        exists_assoc_values (wordPoints (.of g)) (wordPoints r) (wordPoints b)
      refine ⟨g, .tensor r b, (d.disjUnion (Bijection.refl _)).trans α,
        hC.trans (hC.disjUnion hd (hC.refl b)) (hC.associator (.of g) r b α h₁ h₂ h₃), ?_⟩
      refine (Bijection.toFun_trans _ _ (pointTag_zero_mem_iff.2 hq)).trans ?_
      erw [Bijection.toFun_disjUnion_left _ _ hq, hdx]
      exact h₁ 0 ((standardPoint_spec g).1 ▸ Finset.mem_singleton_self 0)
    · obtain ⟨g, r, d, hd, hdx⟩ := ihb hq
      obtain ⟨α, h₁, h₂, h₃⟩ :=
        exists_assoc_values (wordPoints (.of g)) (wordPoints r) (wordPoints a)
      let β := Bijection.braid (wordPoints a) (wordPoints b)
      have k₁ : ∀ u ∈ (wordPoints a).carrier, β.toFun (pointTag 0 u) = pointTag 1 u := fun u hu ↦
        (Bijection.toFun_braid (pointTag_zero_mem_iff.2 hu)).trans (splitPoint_left _ _ u)
      have k₂ : ∀ u ∈ (wordPoints b).carrier, β.toFun (pointTag 1 u) = pointTag 0 u := fun u hu ↦
        (Bijection.toFun_braid (pointTag_one_mem_iff.2 hu)).trans (splitPoint_right _ _ u)
      refine ⟨g, .tensor r a, (β.trans (d.disjUnion (Bijection.refl _))).trans α,
        hC.trans (hC.trans (hC.braiding a b β k₁ k₂) (hC.disjUnion hd (hC.refl a)))
          (hC.associator (.of g) r a α h₁ h₂ h₃), ?_⟩
      refine (Bijection.toFun_trans _ _ (pointTag_one_mem_iff.2 hq)).trans ?_
      erw [Bijection.toFun_trans _ _ (pointTag_one_mem_iff.2 hq), k₂ q hq,
        Bijection.toFun_disjUnion_left _ _ hq, hdx]
      exact h₁ 0 ((standardPoint_spec g).1 ▸ Finset.mem_singleton_self 0)

include hC in
/-- A word without points is joined to the empty word. -/
theorem exists_unit (w : Word Point) (h : (wordPoints w).carrier = ∅) :
    ∃ d : (wordPoints w).Bijection (wordPoints .unit), C d := by
  induction w with
  | unit => exact ⟨_, hC.refl .unit⟩
  | of g =>
    exact absurd ((standardPoint_spec g).1.symm.trans h) (Finset.singleton_ne_empty 0)
  | tensor a b iha ihb =>
    obtain ⟨d, hd⟩ := iha (Finset.eq_empty_of_forall_notMem fun q hq ↦
      Finset.notMem_empty _ (h ▸ pointTag_zero_mem_iff.2 hq : pointTag 0 q ∈ (∅ : Finset Ambient)))
    obtain ⟨d', hd'⟩ := ihb (Finset.eq_empty_of_forall_notMem fun q hq ↦
      Finset.notMem_empty _ (h ▸ pointTag_one_mem_iff.2 hq : pointTag 1 q ∈ (∅ : Finset Ambient)))
    exact ⟨_, hC.trans (hC.disjUnion hd hd')
      (hC.leftUnitor .unit (Bijection.leftUnit _) fun u hu ↦ absurd hu (Finset.notMem_empty u))⟩

include hC in
/-- A structural class holds every bijection between sums of standard points. -/
theorem all {a b : Word Point} (e : (wordPoints a).Bijection (wordPoints b)) : C e := by
  classical
  have congr' : ∀ {a b : Word Point} {e e' : (wordPoints a).Bijection (wordPoints b)},
      C e → EqOn e.toFun e'.toFun (wordPoints a).carrier → C e' :=
    fun h he ↦ Bijection.ext_toFun he ▸ h
  generalize hn : (wordPoints a).carrier.card = n
  induction n using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
  rcases (wordPoints a).carrier.eq_empty_or_nonempty with h0 | ⟨p, hp⟩
  · obtain ⟨d, hd⟩ := hC.exists_unit a h0
    obtain ⟨d', hd'⟩ := hC.exists_unit b (Finset.eq_empty_of_forall_notMem fun q hq ↦
      Finset.notMem_empty _ (h0 ▸ e.symm.mapsTo_toFun hq : e.symm.toFun q ∈ (∅ : Finset Ambient)))
    exact congr' (hC.trans hd (hC.symm hd')) fun q hq ↦
      absurd (h0 ▸ hq : q ∈ (∅ : Finset Ambient)) (Finset.notMem_empty q)
  obtain ⟨g, r, d, hd, hdp⟩ := hC.exists_extract a hp
  obtain ⟨g', r', d', hd', hdp'⟩ := hC.exists_extract b (e.mapsTo_toFun hp)
  set f := d.symm.trans (e.trans d')
  have hpt : pointTag 0 0 ∈ (wordPoints (.tensor (.of g) r)).carrier := hdp ▸ d.mapsTo_toFun hp
  have hf : f.toFun (pointTag 0 0) = pointTag 0 0 := by
    rw [Bijection.toFun_trans _ _ hpt, ← hdp, d.symm_toFun_toFun hp,
      Bijection.toFun_trans _ _ hp, hdp']
    exact hdp.symm
  obtain rfl : g = g' := by
    have h₁ := f.frame_toFun hpt
    rw [hf] at h₁
    simp only [wordPoints, frame_disjUnion_pointTag_zero, (standardPoint_spec g).2,
      (standardPoint_spec g').2] at h₁
    exact (eq_of_standardBasis_eq h₁).symm
  have hone : ∀ u, u ∈ (wordPoints (.of g)).carrier ↔ u = 0 := fun u ↦ by
    change u ∈ (standardPoint g).carrier ↔ u = 0
    rw [(standardPoint_spec g).1, Finset.mem_singleton]
  obtain ⟨f', hf'⟩ := exists_right f hone hone hf
  have hlt : (wordPoints r).carrier.card < n := by
    subst hn
    refine lt_of_le_of_lt (Finset.card_le_card_of_injOn (fun u ↦ d.symm.toFun (pointTag 1 u))
      (t := (wordPoints a).carrier.erase p) (fun u hu ↦ ?_) fun u hu u' hu' h ↦ ?_)
      (Finset.card_erase_lt_of_mem hp)
    · refine Finset.mem_erase.2 ⟨fun h ↦ ?_, d.symm.mapsTo_toFun (pointTag_one_mem_iff.2 hu)⟩
      have h' := congrArg d.toFun h
      rw [d.toFun_symm_toFun (pointTag_one_mem_iff.2 hu), hdp] at h'
      exact pointTag_ne one_ne_zero u 0 h'
    · have h' := congrArg d.toFun h
      simp only at h'
      rw [d.toFun_symm_toFun (pointTag_one_mem_iff.2 hu),
        d.toFun_symm_toFun (pointTag_one_mem_iff.2 hu')] at h'
      exact injective_pointTag 1 h'
  have hmid : C (a := .tensor (.of g) r) (b := .tensor (.of g) r')
      ((Bijection.refl _).disjUnion f') :=
    hC.disjUnion (hC.refl (.of g)) (ih _ hlt f' rfl)
  refine congr' (hC.trans (hC.trans hd hmid) (hC.symm hd')) fun q hq ↦ ?_
  have hmain : ((Bijection.refl (wordPoints (.of g))).disjUnion f').toFun (d.toFun q) =
      f.toFun (d.toFun q) := by
    rcases mem_carrier_disjUnion.1 (d.mapsTo_toFun hq) with ⟨y, hy, hyq⟩ | ⟨y, hy, hyq⟩
    · rw [← hyq, Bijection.toFun_disjUnion_left _ _ hy, Bijection.toFun_refl, (hone y).1 hy, hf]
    · rw [← hyq, Bijection.toFun_disjUnion_right _ _ hy]
      exact (hf' y hy).symm
  have hdq := d.mapsTo_toFun hq
  refine (Bijection.toFun_trans _ _ hq).trans ?_
  erw [Bijection.toFun_trans _ _ hq, hmain, Bijection.toFun_trans _ _ hdq,
    d.symm_toFun_toFun hq, Bijection.toFun_trans _ _ hq]
  exact d'.symm_toFun_toFun (e.mapsTo_toFun hq)

end IsStructuralClass

end FramedPoints

end CobordismLow
