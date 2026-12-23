/-
The boundary circles and the weight of a component in the record of an abstract cobordism.
-/
import Canon.Lemmas.BarNatan.CompId
import Canon.Lemmas.Checks.AbstractCobordism.Classification

/-!
# Boundary circles and weights

The boundary circles of a component of an abstract cobordism are the circles made of its ports,
so the weight of the component is its Euler characteristic minus half the number of its boundary
points.

## Main results

* `Checks.AbstractCobordism.boundaryCount_eq`: the boundary circles of a component.
* `Checks.AbstractCobordism.partWeight_eq`: the weight of a component.
-/

open Set Function

noncomputable section

namespace Checks.AbstractCobordism

open BarNatan OpenClosedTFT

variable {k : ℕ} {O O' : Smoothing k} {d : Datum O O'} {C : Cobordism O O'}

/-- Arcs start at points of even number. -/
theorem even_num (x : Start k ⊕ Start k) : Even (num x : ℕ) := by
  rcases x with x | x <;> exact x.2

/-- Two arcs lie on one circle of the boundary exactly when their starting points do. -/
theorem sameCycle_sideSucc_iff (x y : Start k ⊕ Start k) :
    (sideSucc O O').SameCycle x y ↔ O.SameCircle O' (num x) (num y) := by
  rw [Smoothing.sameCircle_iff_sameCycle O O' (even_num x) (even_num y)]
  constructor
  · exact fun h => Equiv.Perm.sameCycle_setoid_le_of_step (sideSucc O O')
      (Setoid.comap num (Equiv.Perm.SameCycle.setoid (O'.pairPerm * O.pairPerm)))
      (by rintro (a | a); exacts [⟨1, rfl⟩, ⟨0, rfl⟩]) h
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have hstart : ∀ x : Start k ⊕ Start k,
        (sideSucc O O').SameCycle x (.inl ⟨num x, even_num x⟩) := by
      rintro (a | a)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    have key : ∀ (n : ℕ) (a : Start k), ∃ b : Start k,
        (b : Fin k) = ((O'.pairPerm * O.pairPerm) ^ n) a ∧
          (sideSucc O O').SameCycle (.inl a) (.inl b) := by
      intro n a
      induction n with
      | zero => exact ⟨a, rfl, ⟨0, rfl⟩⟩
      | succ n ih =>
        obtain ⟨b, hb, hab⟩ := ih
        refine ⟨⟨O'.pair (O.pair b), (O'.even_pair_iff _).2 fun h => (O.even_pair_iff _).1 h b.2⟩,
          ?_, hab.trans ⟨2, rfl⟩⟩
        rw [pow_succ', Equiv.Perm.mul_apply, ← hb]
        rfl
    obtain ⟨b, hb, hab⟩ := key n ⟨num x, even_num x⟩
    obtain rfl : b = ⟨num y, even_num y⟩ := Subtype.ext (hb.trans hn)
    exact (hstart x).trans (hab.trans (hstart y).symm)

open Classical in
/-- **The boundary circles of a component.**  Their number is the number of circles made of the
ports on the component. -/
theorem boundaryCount_eq (h : d.succ = sideSucc O O') (hw : ∀ p, d.windows p = 0) (p : d.Comp) :
    d.boundaryCount p = circleCount O O' (Finset.univ.filter fun x => portComp d x = p) := by
  have hcirc := Smoothing.sameCircle_equivalence O O'
  have hcls : ∀ i j, O.SameCircle O' i j ↔ Finset.univ.filter (O.SameCircle O' i) =
      Finset.univ.filter (O.SameCircle O' j) := fun i j => by
    refine ⟨fun h => Finset.filter_congr fun _ _ =>
      ⟨hcirc.trans (hcirc.symm h), hcirc.trans h⟩, fun h => ?_⟩
    have : j ∈ Finset.univ.filter (O.SameCircle O' j) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hcirc.refl j⟩
    exact (Finset.mem_filter.1 (h ▸ this)).2
  unfold SurfaceDatum.boundaryCount circleCount
  rw [hw, add_zero, add_comm]
  congr 1
  · let G : Quotient (Equiv.Perm.SameCycle.setoid (sideSucc O O')) → Finset (Fin k) :=
      Quotient.lift (fun x => Finset.univ.filter (O.SameCircle O' (num x))) fun x y hxy =>
        (hcls _ _).1 ((sameCycle_sideSucc_iff x y).1 hxy)
    have hG : Injective G := by
      intro x y hxy
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      exact Quotient.sound ((sameCycle_sideSucc_iff _ _).2 ((hcls _ _).2 hxy))
    rw [h, SurfaceDatum.cycleCount, ← ncard_image_of_injective _ hG, image_image,
      ← ncard_coe_finset]
    congr 1
    ext c
    simp only [mem_image, mem_preimage, mem_singleton_iff, Finset.coe_image, Finset.coe_filter,
      Finset.mem_univ, Finset.mem_filter, true_and, mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨num x, (intv_eq_portComp h x).symm.trans hx, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨.inl (arcAt O i), hi, ((hcls _ _).1 ?_).symm⟩
      by_cases hi : Even (i : ℕ)
      · rw [show num (.inl (arcAt O i)) = i from congrArg Subtype.val (arcAt_coe O ⟨i, hi⟩)]
        exact hcirc.refl i
      · rw [show num (.inl (arcAt O i)) = O.pair i from arcAt_of_not_even O hi]
        exact O.sameCircle_pair O' i
  · rw [← ncard_coe_finset]
    congr 1
    ext l
    simp only [mem_preimage, mem_singleton_iff, Finset.coe_filter, Finset.mem_univ,
      Finset.mem_filter, true_and, mem_ofPred_eq]
    rfl

/-- Half of the boundary points in a set closed under the arcs of `O` are the starts of these
arcs. -/
theorem pointCount_div_two {α : Type} [DecidableEq α] (O : Smoothing k) (S : Finset (Fin k ⊕ α))
    (hS : ∀ i, Sum.inl i ∈ S → Sum.inl (O.pair i) ∈ S) : pointCount S / 2 =
      (Finset.univ.filter fun a : Start k => (Sum.inl (a : Fin k) : Fin k ⊕ α) ∈ S).card := by
  rw [pointCount, O.card_filter_eq_two_mul _ hS, Nat.mul_div_cancel_left _ two_pos,
    ← Finset.card_map (Embedding.subtype _)]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Embedding.subtype_apply,
    Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun ⟨h, h'⟩ => ⟨h', h⟩⟩

open Classical in
/-- **The weight of a component** is its Euler characteristic minus the number of the arcs of `O`
on it. -/
theorem partWeight_eq (h : Describes C d) (x : Port O O') :
    partWeight O O' ((C.cls x).sup C.genus) (C.cls x) = d.eulerChar (portComp d x) -
      (Finset.univ.filter fun a : Start k => portComp d (.inl a) = portComp d x).card := by
  have hcls : C.cls x = Finset.univ.filter fun y => portComp d y = portComp d x :=
    Finset.filter_congr fun y _ => (h.rel_iff x y).trans eq_comm
  have hpc : pointCount (C.cls x) / 2 =
      (Finset.univ.filter fun a : Start k => portComp d (.inl a) = portComp d x).card := by
    rw [pointCount_div_two O _ fun i hi =>
      C.mem_cls.2 (C.rel.trans (C.mem_cls.1 hi) (C.rel_pair i)), hcls]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Cobordism.sup_genus_cls, SurfaceDatum.eulerChar, boundaryCount_eq h.succ_eq h.windows_eq,
    h.genus_eq, ← hcls, partWeight, hpc]

open Classical in
/-- The weights of the components in `A`, all with boundary, add up to their Euler characteristics
minus the number of the arcs of `O` on them. -/
theorem sum_partWeight_eq (h : Describes C d) (S : Finset (Port O O')) (A : Finset d.Comp)
    (hS : ∀ x, x ∈ S ↔ portComp d x ∈ A) (hA : ∀ u ∈ A, u ∈ range (portComp d)) :
    ∑ r ∈ S.image C.cls, partWeight O O' (r.sup C.genus) r =
      ∑ u ∈ A, d.eulerChar u -
        (Finset.univ.filter fun a : Start k => (Sum.inl (a : Fin k) : Port O O') ∈ S).card := by
  have hcls : ∀ x, C.cls x = Finset.univ.filter fun y => portComp d y = portComp d x := fun x =>
    Finset.filter_congr fun y _ => (h.rel_iff x y).trans eq_comm
  have h1 : ∑ u ∈ A, (d.eulerChar u -
        ((Finset.univ.filter fun a : Start k => portComp d (.inl a) = u).card : ℤ)) =
      ∑ r ∈ S.image C.cls, partWeight O O' (r.sup C.genus) r := by
    refine Finset.sum_nbij (fun u => Finset.univ.filter fun y => portComp d y = u) ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨x, rfl⟩ := hA u hu
      rw [← hcls]
      exact Finset.mem_image_of_mem _ ((hS x).2 hu)
    · intro u hu v _ huv
      obtain ⟨x, rfl⟩ := hA u hu
      have : x ∈ Finset.univ.filter fun y => portComp d y = portComp d x :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
      rw [show Finset.univ.filter (fun y => portComp d y = portComp d x) =
        Finset.univ.filter fun y => portComp d y = v from huv] at this
      exact (Finset.mem_filter.1 this).2
    · intro r hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hr
      exact ⟨portComp d x, (hS x).1 hx, (hcls x).symm⟩
    · intro u hu
      obtain ⟨x, rfl⟩ := hA u hu
      rw [← hcls, partWeight_eq h]
  rw [← h1, Finset.sum_sub_distrib, ← Nat.cast_sum]
  congr 2
  rw [Finset.card_eq_sum_card_fiberwise (t := A) (f := fun a : Start k => portComp d (.inl a))
    fun a ha => (hS _).1 (Finset.mem_filter.1 ha).2]
  refine Finset.sum_congr rfl fun u hu => congrArg Finset.card ?_
  rw [Finset.filter_filter]
  exact Finset.filter_congr fun a _ => ⟨fun h => ⟨(hS _).2 (h ▸ hu), h⟩, fun h => h.2⟩

end Checks.AbstractCobordism
