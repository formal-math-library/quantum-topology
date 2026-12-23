/-
The operators of the slabs of a Morse decomposition, form by form.
-/
import Canon.Bordism.SlabOperator
import Canon.Lemmas.Bordism.SlabStateSum
import Canon.Lemmas.Bordism.SlicingConnected

/-!
# The operators of the four elementary cobordisms

A slab of a Morse decomposition of a surface is a union of cylinders, except for the component of
its critical point, which has one of four forms.  The operator `BordismB.morseOperator.cospan` of a
slab is defined by one formula for all patterns of circles.  This file computes it for the four
forms, with any number of cylinders beside the component of the critical point and the circles in
any order.

## Main results

* `BordismB.AdaptedMorseFunction.Slicing.exists_isListing_slabOperator`: the operator is the
  identity on the factors of the cylinders, and on the other factors the unit, the counit, the
  product or the coproduct of the Frobenius algebra.
* `BordismB.AdaptedMorseFunction.Slicing.exists_slabOperator_eq_reindex`: without a critical point
  it carries the factors along the cylinders.
-/

open Set Function Manifold PiTensorProduct
open scoped TensorProduct Manifold

noncomputable section

namespace BordismB

namespace morseOperator

variable {k C P : Type*} {m m' n r r' : ℕ} {inc : Fin m → P} {out : Fin m' → P} {K : P}

/-- The enumerations `e` and `e'` of the circles of the two levels of a slab list first the circles
in the component `K`, and then the ends of `n` cylinders, the two ends of each cylinder in the same
place. -/
structure IsListing (inc : Fin m → P) (out : Fin m' → P) (K : P) (e : Fin m ≃ Fin r ⊕ Fin n)
    (e' : Fin m' ≃ Fin r' ⊕ Fin n) : Prop where
  inc_inl : ∀ a, inc (e.symm (.inl a)) = K
  out_inl : ∀ b, out (e'.symm (.inl b)) = K
  out_inr : ∀ j, out (e'.symm (.inr j)) = inc (e.symm (.inr j))
  inc_inr_ne : ∀ j, inc (e.symm (.inr j)) ≠ K
  injective_inc_inr : Injective fun j => inc (e.symm (.inr j))
  strictMono_inl : StrictMono fun b => e'.symm (.inl b)

namespace IsListing

variable {e : Fin m ≃ Fin r ⊕ Fin n} {e' : Fin m' ≃ Fin r' ⊕ Fin n}
  (h : IsListing inc out K e e')

include h

/-- The product of the entries of the circles of the component `K`. -/
theorem fiberProd_self [CommSemiring C] (u : Fin r → C) (v : Fin n → C) :
    fiberProd C inc (Sum.elim u v ∘ e) K = ∏ a, u a := by
  classical
  rw [fiberProd_eq, Finset.prod_filter, ← e.symm.prod_comp, Fintype.prod_sum_type]
  simp [h.inc_inl, h.inc_inr_ne]

/-- The product of the entries of the circles of a cylinder. -/
theorem fiberProd_inr [CommSemiring C] (u : Fin r → C) (v : Fin n → C) (j : Fin n) :
    fiberProd C inc (Sum.elim u v ∘ e) (inc (e.symm (.inr j))) = v j := by
  classical
  rw [fiberProd_eq, Finset.prod_filter, ← e.symm.prod_comp, Fintype.prod_sum_type]
  have hinj : ∀ j', inc (e.symm (.inr j')) = inc (e.symm (.inr j)) ↔ j' = j := fun j' =>
    h.injective_inc_inr.eq_iff
  simp [h.inc_inl, (h.inc_inr_ne _).symm, hinj]

/-- The upper end of a cylinder is the first outgoing circle of its component. -/
theorem isFirst_inr (j : Fin n) : IsFirst out (e'.symm (.inr j)) := by
  intro b hb hout
  obtain ⟨b | j', rfl⟩ := e'.symm.surjective b
  · rw [h.out_inl, h.out_inr] at hout
    exact h.inc_inr_ne j hout.symm
  · rw [h.out_inr, h.out_inr] at hout
    exact hb.ne (by rw [h.injective_inc_inr hout])

/-- The first outgoing circle of the component `K` is the first in the list. -/
theorem isFirst_inl_iff (b : Fin r') : IsFirst out (e'.symm (.inl b)) ↔ ∀ b', b ≤ b' := by
  refine ⟨fun hb b' => not_lt.1 fun hlt => hb _ (h.strictMono_inl hlt) ?_, fun hb b' hb' hout => ?_⟩
  · rw [h.out_inl, h.out_inl]
  · obtain ⟨b' | j, rfl⟩ := e'.symm.surjective b'
    · exact (h.strictMono_inl.lt_iff_lt.1 hb').not_ge (hb b')
    · rw [h.out_inl, h.out_inr] at hout
      exact h.inc_inr_ne j hout

end IsListing

section Values

variable [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]
  {e : Fin m ≃ Fin r ⊕ Fin n}

/-- The operator of a slab on a pure tensor. -/
theorem cospan_tprod (inc : Fin m → P) (out : Fin m' → P) (x : Fin m → C) :
    cospan k C inc out (tprod k x) = cospanFun k C inc out x := by
  rw [cospan, PiTensorProduct.lift.tprod]
  rfl

open Classical in
/-- The operator of a slab on a pure tensor, when no two outgoing circles lie in one component: it
multiplies the entries of the incoming circles of every component, and it applies the counit to the
product when the component has no outgoing circle. -/
theorem cospan_tprod_of_injective (inc : Fin m → P) (hout : Injective out)
    (x : Fin m → C) :
    cospan k C inc out (tprod k x) =
      (∏ K ∈ Finset.univ.image inc with K ∉ range out,
        Coalgebra.counit (R := k) (fiberProd C inc x K)) •
        tprod k fun b => fiberProd C inc x (out b) := by
  have hfirst : ∀ b, IsFirst out b := fun b b' hb' h => hb'.ne (hout h)
  rw [cospan_tprod, cospanFun]
  congr 1
  · rw [Finset.prod_eq_one, mul_one]
    · simp [hfirst]
    · rintro q hq
      rw [Finset.mem_filter] at hq
      exact absurd (hout hq.2.2.2) hq.2.2.1.ne

/-- When the component `K` has at most one outgoing circle, no two outgoing circles lie in one
component. -/
theorem IsListing.injective_out [Subsingleton (Fin r')] {e' : Fin m' ≃ Fin r' ⊕ Fin n}
    (h : IsListing inc out K e e') : Injective out := by
  intro b b' hb
  obtain ⟨b | j, rfl⟩ := e'.symm.surjective b <;> obtain ⟨b' | j', rfl⟩ := e'.symm.surjective b'
  · rw [Subsingleton.elim b b']
  · rw [h.out_inl, h.out_inr] at hb
    exact absurd hb.symm (h.inc_inr_ne j')
  · rw [h.out_inl, h.out_inr] at hb
    exact absurd hb (h.inc_inr_ne j)
  · rw [h.out_inr, h.out_inr] at hb
    rw [h.injective_inc_inr hb]

/-- The operator of a slab whose component `K` has one outgoing circle: it multiplies the entries of
the incoming circles of `K`, and it is the identity on the factors of the cylinders. -/
theorem IsListing.cospan_one {e' : Fin m' ≃ Fin 1 ⊕ Fin n} (h : IsListing inc out K e e')
    (u : Fin r → C) (v : Fin n → C) :
    cospan k C inc out (tprod k (Sum.elim u v ∘ e)) =
      tprod k (Sum.elim ![∏ a, u a] v ∘ e') := by
  classical
  rw [cospan_tprod_of_injective inc h.injective_out, Finset.prod_eq_one, one_smul]
  · congr 1
    funext b
    obtain ⟨b | j, rfl⟩ := e'.symm.surjective b
    · simp [h.out_inl, h.fiberProd_self]
    · simp [h.out_inr, h.fiberProd_inr]
  · intro K' hK'
    obtain ⟨hK', hn⟩ := Finset.mem_filter.1 hK'
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hK'
    obtain ⟨a | j, rfl⟩ := e.symm.surjective a
    · exact absurd ⟨e'.symm (.inl 0), (h.out_inl 0).trans (h.inc_inl a).symm⟩ hn
    · exact absurd ⟨_, h.out_inr j⟩ hn

/-- The operator of a slab whose component `K` has no outgoing circle: it applies the counit to the
product of the entries of the incoming circles of `K`, if there are any, and it is the identity on
the factors of the cylinders. -/
theorem IsListing.cospan_zero {e' : Fin m' ≃ Fin 0 ⊕ Fin n} (h : IsListing inc out K e e')
    (u : Fin r → C) (v : Fin n → C) :
    cospan k C inc out (tprod k (Sum.elim u v ∘ e)) =
      (if r = 0 then 1 else Coalgebra.counit (R := k) (∏ a, u a)) •
        tprod k (Sum.elim ![] v ∘ e') := by
  classical
  have hK : ({K ∈ Finset.univ.image inc | K ∉ range out} : Finset P) =
      if r = 0 then ∅ else {K} := by
    ext K'
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, -, rfl⟩, hn⟩
      obtain ⟨a | j, rfl⟩ := e.symm.surjective a
      · rw [if_neg (Fin.pos a).ne', h.inc_inl]
        exact Finset.mem_singleton_self K
      · exact absurd ⟨_, h.out_inr j⟩ hn
    · intro hK'
      split_ifs at hK' with hr
      · simp at hK'
      · obtain rfl := Finset.mem_singleton.1 hK'
        refine ⟨⟨e.symm (.inl ⟨0, Nat.pos_of_ne_zero hr⟩), Finset.mem_univ _, h.inc_inl _⟩, ?_⟩
        rintro ⟨b, hb⟩
        obtain ⟨b | j, rfl⟩ := e'.symm.surjective b
        · exact b.elim0
        · exact h.inc_inr_ne j ((h.out_inr j).symm.trans hb)
  rw [cospan_tprod_of_injective inc h.injective_out, hK]
  congr 1
  · split_ifs
    · exact Finset.prod_empty
    · rw [Finset.prod_singleton, h.fiberProd_self]
  · congr 1
    funext b
    obtain ⟨b | j, rfl⟩ := e'.symm.surjective b
    · exact b.elim0
    · simp [h.out_inr, h.fiberProd_inr]

omit [Coalgebra k C] in
/-- A pure tensor times elements in the first two places of the list. -/
theorem tprod_mul_single_mul_single (e' : Fin m' ≃ Fin 2 ⊕ Fin n) (a c x y : C) (v : Fin n → C) :
    tprod k (Sum.elim ![a, c] v ∘ e') *
        (singleAlgHom (R := k) (A := fun _ : Fin m' => C) (e'.symm (.inl 0)) x *
          singleAlgHom (R := k) (A := fun _ : Fin m' => C) (e'.symm (.inl 1)) y) =
      tprod k (Sum.elim ![a * x, c * y] v ∘ e') := by
  rw [singleAlgHom_apply, singleAlgHom_apply,
    tprod_mul_tprod, tprod_mul_tprod]
  congr 1
  funext b
  obtain ⟨b | j, rfl⟩ := e'.symm.surjective b
  · fin_cases b <;> simp
  · simp

/-- The operator of a slab whose component `K` has two outgoing circles: it applies the coproduct to
the product of the entries of the incoming circles of `K`, and it is the identity on the factors of
the cylinders. -/
theorem IsListing.cospan_two [FrobeniusAlgebra k C] {e' : Fin m' ≃ Fin 2 ⊕ Fin n}
    (h : IsListing inc out K e e') (u : Fin r → C) (v : Fin n → C) {ι : Type*} (S : Finset ι)
    {x y : ι → C} (hxy : Coalgebra.comul (R := k) (∏ a, u a) = ∑ i ∈ S, x i ⊗ₜ[k] y i) :
    cospan k C inc out (tprod k (Sum.elim u v ∘ e)) =
      ∑ i ∈ S, tprod k (Sum.elim ![x i, y i] v ∘ e') := by
  classical
  have h0 : IsFirst out (e'.symm (.inl 0)) := (h.isFirst_inl_iff 0).2 fun b' => Fin.zero_le b'
  have h1 : ¬ IsFirst out (e'.symm (.inl 1)) := fun h1 =>
    absurd ((h.isFirst_inl_iff 1).1 h1 0) (by decide)
  have hrange : ∀ a, inc a ∈ range out := fun a => by
    obtain ⟨a | j, rfl⟩ := e.symm.surjective a
    · exact ⟨e'.symm (.inl 0), (h.out_inl 0).trans (h.inc_inl a).symm⟩
    · exact ⟨_, h.out_inr j⟩
  have hpair : ∀ q : Fin m' × Fin m', (IsFirst out q.1 ∧ q.1 < q.2 ∧ out q.1 = out q.2) ↔
      q = (e'.symm (.inl 0), e'.symm (.inl 1)) := by
    rintro ⟨b, b'⟩
    refine ⟨fun ⟨hb, hlt, hout⟩ => ?_, ?_⟩
    · have hb' : ¬ IsFirst out b' := fun hb' => hlt.ne (hb.eq_of_eq hb' hout)
      obtain ⟨b' | j, rfl⟩ := e'.symm.surjective b'
      · have : b' = 1 := by
          fin_cases b'
          · exact absurd h0 hb'
          · rfl
        subst this
        exact Prod.ext (hb.eq_of_eq h0 (hout.trans ((h.out_inl 1).trans (h.out_inl 0).symm))) rfl
      · exact absurd (h.isFirst_inr j) hb'
    · rintro ⟨⟩
      exact ⟨h0, h.strictMono_inl (by decide), (h.out_inl 0).trans (h.out_inl 1).symm⟩
  rw [cospan_tprod, cospanFun, Finset.prod_filter, Finset.prod_filter]
  have h2 : ∀ K' ∈ Finset.univ.image inc, (if K' ∉ range out then
      Coalgebra.counit (R := k) (fiberProd C inc (Sum.elim u v ∘ e) K') else 1) = 1 := by
    intro K' hK'
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hK'
    exact if_neg (not_not.2 (hrange a))
  simp only [hpair]
  rw [Finset.prod_congr rfl h2, Finset.prod_const_one, one_smul, Finset.prod_ite_eq',
    if_pos (Finset.mem_univ _)]
  have h3 : (fun b => if IsFirst out b then fiberProd C inc (Sum.elim u v ∘ e) (out b) else 1) =
      Sum.elim ![∏ a, u a, 1] v ∘ e' := by
    funext b
    obtain ⟨b | j, rfl⟩ := e'.symm.surjective b
    · fin_cases b
      · simp [h0, h.out_inl, h.fiberProd_self]
      · simp [h1]
    · simp [h.isFirst_inr, h.out_inr, h.fiberProd_inr]
  have h4 : ∀ (a : C) (t : C ⊗[k] C), tprod k (Sum.elim ![a, 1] v ∘ e') *
      Algebra.TensorProduct.productMap
        (singleAlgHom (R := k) (A := fun _ : Fin m' => C) (e'.symm (.inl 0)))
        (singleAlgHom (R := k) (A := fun _ : Fin m' => C) (e'.symm (.inl 1))) t =
      tprod k (Sum.elim ![1, 1] v ∘ e') *
      Algebra.TensorProduct.productMap
        (singleAlgHom (R := k) (A := fun _ : Fin m' => C) (e'.symm (.inl 0)))
        (singleAlgHom (R := k) (A := fun _ : Fin m' => C) (e'.symm (.inl 1)))
        ((LinearMap.mulLeft k a).rTensor C t) := by
    intro a t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.productMap_apply_tmul,
        Algebra.TensorProduct.productMap_apply_tmul, tprod_mul_single_mul_single,
        tprod_mul_single_mul_single, LinearMap.mulLeft_apply, one_mul, one_mul]
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  rw [h3, copairAt, h4, ← FrobeniusAlgebra.comul_eq_mulLeft_comul_one, hxy, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.TensorProduct.productMap_apply_tmul, tprod_mul_single_mul_single, one_mul, one_mul]

end Values

/-- If every component other than `K` which contains a circle is a cylinder, with one incoming and
one outgoing circle, the circles can be listed with those of `K` first. -/
theorem exists_isListing (inc : Fin m → P) (out : Fin m' → P) (K : P)
    (hin : ∀ a, inc a ≠ K → ∃ b, out b = inc a) (hout : ∀ b, out b ≠ K → ∃ a, inc a = out b)
    (hin' : ∀ a a', inc a ≠ K → inc a = inc a' → a = a')
    (hout' : ∀ b b', out b ≠ K → out b = out b' → b = b') :
    ∃ (r r' n : ℕ) (e : Fin m ≃ Fin r ⊕ Fin n) (e' : Fin m' ≃ Fin r' ⊕ Fin n),
      IsListing inc out K e e' := by
  classical
  choose g hg using hin
  have hbij : Bijective fun a : {a // ¬ inc a = K} =>
      (⟨g a a.2, fun h => a.2 ((hg a a.2).symm.trans h)⟩ : {b // ¬ out b = K}) := by
    refine ⟨fun a a' h => Subtype.ext (hin' _ _ a.2 ?_), fun b => ?_⟩
    · rw [← hg a a.2, ← hg a' a'.2]
      exact congrArg (fun b : {b // ¬ out b = K} => out b) h
    · obtain ⟨a, ha⟩ := hout b b.2
      have ha' : inc a ≠ K := fun h => b.2 (ha.symm.trans h)
      exact ⟨⟨a, ha'⟩, Subtype.ext (hout' _ _ (fun h => ha' ((hg a ha').symm.trans h))
        ((hg a ha').trans ha))⟩
  let σ := Equiv.ofBijective _ hbij
  let τ := Fintype.equivFin {a // ¬ inc a = K}
  let ρ := Fintype.orderIsoFinOfCardEq {b // out b = K} rfl
  refine ⟨_, _, _, (Equiv.sumCompl fun a => inc a = K).symm.trans
      (Equiv.sumCongr (Fintype.equivFin {a // inc a = K}) τ),
    (Equiv.sumCompl fun b => out b = K).symm.trans (Equiv.sumCongr ρ.symm.toEquiv (σ.symm.trans τ)),
    fun a => ?_, fun b => ?_, fun j => ?_, fun j => ?_, fun j j' h => ?_, fun b b' h => ?_⟩
  · exact ((Fintype.equivFin {a // inc a = K}).symm a).2
  · exact (ρ b).2
  · exact hg _ (τ.symm j).2
  · exact (τ.symm j).2
  · exact τ.symm.injective (Subtype.ext (hin' _ _ (τ.symm j).2 h))
  · exact ρ.strictMono h

end morseOperator

namespace AdaptedMorseFunction.Slicing

open morseOperator

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {f : AdaptedMorseFunction W} {p q : ℕ}
  {oin : Fin p ≃ ConnectedComponents M.carrier} {oout : Fin q ≃ ConnectedComponents N.carrier}
  (s : f.Slicing oin oout) (i : Fin s.slabs)

/-- If every component of a slab other than `K` is a cylinder, the circles of the two levels can be
listed with those of `K` first. -/
theorem exists_isListing {K : Set W.carrier}
    (h : ∀ y ∈ s.slab i, connectedComponentIn (s.slab i) y ≠ K →
      HasFormBetween W f.toFun (s.level i.castSucc) (s.level i.succ) y
        (cylinder BordismB.circle)) :
    ∃ (r r' n : ℕ) (e : Fin (s.count i.castSucc) ≃ Fin r ⊕ Fin n)
      (e' : Fin (s.count i.succ) ≃ Fin r' ⊕ Fin n),
      IsListing (s.incoming i) (s.outgoing i) K e e' := by
  have hcirc : ConnectedSpace BordismB.circle.carrier := connectedSpace_circle
  have hin : ∀ a, ∃ y ∈ s.slab i, s.incoming i a = connectedComponentIn (s.slab i) y := fun a => by
    obtain ⟨z, hz⟩ := s.nonempty_circle _ a
    have h1 := s.circle_subset_incoming i a hz
    rw [s.incoming_eq_connectedComponentIn i a hz] at h1
    exact ⟨z, connectedComponentIn_subset _ _ h1, s.incoming_eq_connectedComponentIn i a hz⟩
  have hout : ∀ b, ∃ y ∈ s.slab i, s.outgoing i b = connectedComponentIn (s.slab i) y := fun b => by
    obtain ⟨z, hz⟩ := s.nonempty_circle _ b
    have h1 := s.circle_subset_outgoing i b hz
    rw [s.outgoing_eq_connectedComponentIn i b hz] at h1
    exact ⟨z, connectedComponentIn_subset _ _ h1, s.outgoing_eq_connectedComponentIn i b hz⟩
  refine morseOperator.exists_isListing _ _ _ (fun a ha => ?_) (fun b hb => ?_)
    (fun a a' ha haa => ?_) fun b b' hb hbb => ?_
  · obtain ⟨y, hy, hay⟩ := hin a
    rw [hay]
    exact exists_outgoing_eq (h y hy (hay ▸ ha))
  · obtain ⟨y, hy, hby⟩ := hout b
    rw [hby]
    exact exists_incoming_eq (h y hy (hby ▸ hb))
  · obtain ⟨y, hy, hay⟩ := hin a
    exact incoming_injOn (h y hy (hay ▸ ha)) hay (haa.symm.trans hay)
  · obtain ⟨y, hy, hby⟩ := hout b
    exact outgoing_injOn (h y hy (hby ▸ hb)) hby (hbb.symm.trans hby)

section Count

variable {s i} {M' N' : ClosedOrientedManifold 1} {E : BordismB M' N'} {x : W.carrier} {r r' n : ℕ}
  {e : Fin (s.count i.castSucc) ≃ Fin r ⊕ Fin n} {e' : Fin (s.count i.succ) ≃ Fin r' ⊕ Fin n}

/-- A component with a connected incoming end has one incoming circle. -/
theorem incoming_card_eq_one [ConnectedSpace M'.carrier]
    (h : IsListing (s.incoming i) (s.outgoing i) (connectedComponentIn (s.slab i) x) e e')
    (hE : HasFormBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x E) : r = 1 := by
  obtain ⟨d, hd⟩ := exists_incoming_eq hE
  obtain ⟨a | j, rfl⟩ := e.symm.surjective d
  · have hs : Subsingleton (Fin r) := ⟨fun a a' => Sum.inl_injective (e.symm.injective
      (incoming_injOn hE (h.inc_inl a) (h.inc_inl a')))⟩
    have := Fin.subsingleton_iff_le_one.1 hs
    have := a.pos
    omega
  · exact absurd hd (h.inc_inr_ne j)

/-- A component with a connected outgoing end has one outgoing circle. -/
theorem outgoing_card_eq_one [ConnectedSpace N'.carrier]
    (h : IsListing (s.incoming i) (s.outgoing i) (connectedComponentIn (s.slab i) x) e e')
    (hE : HasFormBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x E) : r' = 1 := by
  obtain ⟨d, hd⟩ := exists_outgoing_eq hE
  obtain ⟨b | j, rfl⟩ := e'.symm.surjective d
  · have hs : Subsingleton (Fin r') := ⟨fun b b' => Sum.inl_injective (e'.symm.injective
      (outgoing_injOn hE (h.out_inl b) (h.out_inl b')))⟩
    have := Fin.subsingleton_iff_le_one.1 hs
    have := b.pos
    omega
  · exact absurd ((h.out_inr j).symm.trans hd) (h.inc_inr_ne j)

/-- The numbers of circles of two levels in terms of a listing. -/
theorem count_eq_of_equiv (e : Fin (s.count i.castSucc) ≃ Fin r ⊕ Fin n)
    (e' : Fin (s.count i.succ) ≃ Fin r' ⊕ Fin n) :
    s.count i.castSucc = r + n ∧ s.count i.succ = r' + n := by
  constructor
  · simpa using Fintype.card_congr e
  · simpa using Fintype.card_congr e'

end Count

variable (k C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]
  [FrobeniusAlgebra k C]

/-- **The operator of a union of cylinders.**  If the Morse function has no critical point, each
component of the slab is a cylinder, and the operator of the slab carries the factor of the incoming
circle of each component to the factor of its outgoing circle. -/
theorem exists_slabOperator_eq_reindex (h : ∀ x, ¬ IsCriticalPoint (𝓡∂ 2) f.toFun x) :
    ∃ σ : Fin (s.count i.castSucc) ≃ Fin (s.count i.succ),
      (∀ a, s.outgoing i (σ a) = s.incoming i a) ∧
        s.slabOperator k C i = (reindex k (fun _ => C) σ).toLinearMap := by
  have hcyl : ∀ y ∈ s.slab i, HasFormBetween W f.toFun (s.level i.castSucc) (s.level i.succ) y
      (cylinder BordismB.circle) := by
    intro y hy
    have htriv := f.isTrivialBetween_of_forall_not_isNondegenerateCriticalPoint
      fun x hx => h x hx.2.1
    have h1 : s.slabs = 1 := by
      rcases s.existsUnique_critical i with ⟨x, ⟨hx, -⟩, -⟩ | ⟨h, -⟩
      · exact absurd hx (h x)
      · exact h
    have hi0 : i.castSucc = 0 := Fin.ext (by simp; omega)
    have hi1 : i.succ = Fin.last s.slabs := Fin.ext (by simp; omega)
    have hy' : f.toFun y ∈ Icc (s.level i.castSucc) (s.level i.succ) := hy
    rw [hi0, hi1, s.level_zero, s.level_last] at hy' ⊢
    exact htriv y hy'
  obtain ⟨r, r', n, e, e', hl⟩ := s.exists_isListing i (K := ∅) fun y hy _ => hcyl y hy
  have hr : r = 0 := by
    by_contra hr
    have h1 := hl.inc_inl ⟨0, Nat.pos_of_ne_zero hr⟩
    exact ((s.nonempty_circle _ _).mono (s.circle_subset_incoming i _)).ne_empty h1
  have hr' : r' = 0 := by
    by_contra hr'
    have h1 := hl.out_inl ⟨0, Nat.pos_of_ne_zero hr'⟩
    exact ((s.nonempty_circle _ _).mono (s.circle_subset_outgoing i _)).ne_empty h1
  subst hr hr'
  refine ⟨e.trans e'.symm, fun a => ?_, PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)⟩
  · obtain ⟨a | j, rfl⟩ := e.symm.surjective a
    · exact a.elim0
    · simpa using hl.out_inr j
  · have hx : x = Sum.elim ![] (fun j => x (e.symm (.inr j))) ∘ e := by
      funext a
      obtain ⟨a | j, rfl⟩ := e.symm.surjective a
      · exact a.elim0
      · simp
    rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply, hx,
      LinearEquiv.coe_coe, reindex_tprod, slabOperator, hl.cospan_zero, if_pos rfl, one_smul]
    congr 1
    funext b
    simp

/-- **The operators of the elementary cobordisms.**  Let the slab `i` contain the critical point
`x`.  The circles of its two levels can be listed so that those of the component of `x` come first
and the two ends of each cylinder have the same place.  Then the operator of the slab is the
identity on the factors of the cylinders, and on the first factors it is

* the unit `1` of `C`, if `x` has index `0`;
* the counit of `C`, if `x` has index `2`;
* the product or the coproduct of `C`, if `x` has index `1`. -/
theorem exists_isListing_slabOperator {x : W.carrier}
    (hx : IsCriticalPoint (𝓡∂ 2) f.toFun x) (hxi : x ∈ s.slab i) :
    (morseIndexB (𝓡∂ 2) f.toFun x = 0 ∧
      ∃ (n : ℕ) (e : Fin (s.count i.castSucc) ≃ Fin 0 ⊕ Fin n)
        (e' : Fin (s.count i.succ) ≃ Fin 1 ⊕ Fin n),
        IsListing (s.incoming i) (s.outgoing i) (connectedComponentIn (s.slab i) x) e e' ∧
          ∀ v : Fin n → C, s.slabOperator k C i (tprod k (Sum.elim ![] v ∘ e)) =
            tprod k (Sum.elim ![1] v ∘ e')) ∨
    (morseIndexB (𝓡∂ 2) f.toFun x = 2 ∧
      ∃ (n : ℕ) (e : Fin (s.count i.castSucc) ≃ Fin 1 ⊕ Fin n)
        (e' : Fin (s.count i.succ) ≃ Fin 0 ⊕ Fin n),
        IsListing (s.incoming i) (s.outgoing i) (connectedComponentIn (s.slab i) x) e e' ∧
          ∀ (a : C) (v : Fin n → C), s.slabOperator k C i (tprod k (Sum.elim ![a] v ∘ e)) =
            (Coalgebra.counit a : k) • tprod k (Sum.elim ![] v ∘ e')) ∨
    (morseIndexB (𝓡∂ 2) f.toFun x = 1 ∧
      ∃ (n : ℕ) (e : Fin (s.count i.castSucc) ≃ Fin 2 ⊕ Fin n)
        (e' : Fin (s.count i.succ) ≃ Fin 1 ⊕ Fin n),
        IsListing (s.incoming i) (s.outgoing i) (connectedComponentIn (s.slab i) x) e e' ∧
          ∀ (a b : C) (v : Fin n → C), s.slabOperator k C i (tprod k (Sum.elim ![a, b] v ∘ e)) =
            tprod k (Sum.elim ![a * b] v ∘ e')) ∨
    (morseIndexB (𝓡∂ 2) f.toFun x = 1 ∧
      ∃ (n : ℕ) (e : Fin (s.count i.castSucc) ≃ Fin 1 ⊕ Fin n)
        (e' : Fin (s.count i.succ) ≃ Fin 2 ⊕ Fin n),
        IsListing (s.incoming i) (s.outgoing i) (connectedComponentIn (s.slab i) x) e e' ∧
          ∀ (a : C) (v : Fin n → C) (S : Finset (C × C)),
            (Coalgebra.comul a : C ⊗[k] C) = ∑ y ∈ S, y.1 ⊗ₜ[k] y.2 →
              s.slabOperator k C i (tprod k (Sum.elim ![a] v ∘ e)) =
                ∑ y ∈ S, tprod k (Sum.elim ![y.1, y.2] v ∘ e')) := by
  have hcirc : ConnectedSpace BordismB.circle.carrier := connectedSpace_circle
  obtain ⟨x₁, hx₁, hform⟩ := s.exists_isElementaryBetween ⟨x, f.nondegenerate x hx⟩ i
  have hx₁i : x₁ ∈ s.slab i := by
    rcases hform with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h | h⟩ <;> exact h.1
  obtain rfl := s.eq_of_isCriticalPoint_of_mem_slab i hx hx₁.2.1 hxi hx₁i
  have key : ∀ {M' N' : ClosedOrientedManifold 1} {E : BordismB M' N'},
      IsElementaryBetween W f.toFun (s.level i.castSucc) (s.level i.succ) x E →
      ∃ (r r' n : ℕ) (e : Fin (s.count i.castSucc) ≃ Fin r ⊕ Fin n)
        (e' : Fin (s.count i.succ) ≃ Fin r' ⊕ Fin n),
        IsListing (s.incoming i) (s.outgoing i) (connectedComponentIn (s.slab i) x) e e' := by
    intro M' N' E hE
    refine s.exists_isListing i fun y hy hne => hE.2.2 y hy fun hyx => hne ?_
    exact (connectedComponentIn_eq hyx).symm
  obtain ⟨hdisc, hcap, hpants, hcopants⟩ := s.count_succ_of_isElementaryBetween i x
  rcases hform with ⟨hidx, hE⟩ | ⟨hidx, hE⟩ | ⟨hidx, hE | hE⟩
  · obtain ⟨r, r', n, e, e', h⟩ := key hE
    obtain rfl := outgoing_card_eq_one h hE.2.1
    obtain ⟨h1, h2⟩ := count_eq_of_equiv e e'
    obtain rfl : r = 0 := by
      have := hdisc hE
      omega
    refine Or.inl ⟨hidx, n, e, e', h, fun v => ?_⟩
    rw [slabOperator, h.cospan_one, Fin.prod_univ_zero]
  · obtain ⟨r, r', n, e, e', h⟩ := key hE
    obtain rfl := incoming_card_eq_one h hE.2.1
    obtain ⟨h1, h2⟩ := count_eq_of_equiv e e'
    obtain rfl : r' = 0 := by
      have := hcap hE
      omega
    refine Or.inr (Or.inl ⟨hidx, n, e, e', h, fun a v => ?_⟩)
    rw [slabOperator, h.cospan_zero, if_neg one_ne_zero, Fin.prod_univ_one]
    rfl
  · obtain ⟨r, r', n, e, e', h⟩ := key hE
    obtain rfl := outgoing_card_eq_one h hE.2.1
    obtain ⟨h1, h2⟩ := count_eq_of_equiv e e'
    obtain rfl : r = 2 := by
      have := hpants hE
      omega
    refine Or.inr (Or.inr (Or.inl ⟨hidx, n, e, e', h, fun a b v => ?_⟩))
    rw [slabOperator, h.cospan_one, Fin.prod_univ_two]
    rfl
  · obtain ⟨r, r', n, e, e', h⟩ := key hE
    obtain rfl := incoming_card_eq_one h hE.2.1
    obtain ⟨h1, h2⟩ := count_eq_of_equiv e e'
    obtain rfl : r' = 2 := by
      have := hcopants hE
      omega
    refine Or.inr (Or.inr (Or.inr ⟨hidx, n, e, e', h, fun a v S hS => ?_⟩))
    exact h.cospan_two _ v S (by simpa using hS)

end AdaptedMorseFunction.Slicing

end BordismB
