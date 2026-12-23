import Canon.Lemmas.ClassicalLanglands.SquareRoot.Limit
import Canon.RepresentationTheory.FiniteReductive.DeligneLusztig.Torus

/-!
# The centraliser and the unipotent radical of a cocharacter

Let `l` be a cocharacter of an affine group over a field `k`. Its centraliser `L(l)` consists of the
points that `l` fixes by conjugation, and the unipotent radical `U(l)` of its parabolic subgroup of
the points with the limit `1`.

* `dynamicRadical_inf_dynamicLevi`: the two subgroups meet trivially.
* `FrobeniusTorus.torus_eq_centralizer`: over an infinite field, a maximal torus is the centraliser
  of each of its elements that has a commutative centraliser.
-/

noncomputable section

universe u

open HopfAlgebra LaurentPolynomial

namespace ComplementaryLemmas

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] (l : H →ₐc[k] k[T;T⁻¹])

/-- The centraliser of a cocharacter consists of the points that it fixes by conjugation. -/
theorem mem_dynamicLevi_iff_isFixed {g : Points k H k} : g ∈ dynamicLevi l k ↔
    IsFixed (l : H →ₐc[k] AddMonoidAlgebra k ℤ) (AddMonoidHom.id ℤ) g := by
  refine ⟨?_, fun h ↦ ⟨g, h.symm⟩⟩
  rintro ⟨y, hy⟩
  have h := (congrArg (pointsMap k H (evalOneHom k k)) hy).trans
    (pointsMap_evalOneHom_cocharConj (torus := (l : H →ₐc[k] AddMonoidAlgebra k ℤ))
      (n := AddMonoidHom.id ℤ) g)
  rw [pointsMap_pointsMap, Subsingleton.elim ((evalOneHom k k).comp _) (AlgHom.id k k)] at h
  obtain rfl : y = g := h
  exact hy.symm

/-- The unipotent radical of the parabolic subgroup of a cocharacter consists of the points with the
limit one. -/
theorem mem_dynamicRadical_iff_hasLimit {g : Points k H k} : g ∈ dynamicRadical l k ↔
    HasLimit (l : H →ₐc[k] AddMonoidAlgebra k ℤ) (AddMonoidHom.id ℤ) g 1 :=
  exists_congr fun _ ↦ and_comm

/-- The unipotent radical meets the centraliser of the cocharacter trivially. -/
theorem dynamicRadical_inf_dynamicLevi : dynamicRadical l k ⊓ dynamicLevi l k = ⊥ :=
  eq_bot_iff.2 fun _ hg ↦ Subgroup.mem_bot.2
    (((mem_dynamicLevi_iff_isFixed l).1 hg.2).hasLimit.unique
      ((mem_dynamicRadical_iff_hasLimit l).1 hg.1))

/-- The value of a Laurent polynomial at a unit. -/
def evalUnit (t : kˣ) : k[T;T⁻¹] →ₐ[k] k :=
  { eval₂ (RingHom.id k) t with commutes' := eval₂_C (RingHom.id k) t }

/-- A Laurent polynomial over an infinite field that vanishes at all units is zero. -/
theorem eq_zero_of_evalUnit [Infinite k] {f : k[T;T⁻¹]} (hf : ∀ t : kˣ, evalUnit t f = 0) :
    f = 0 := by
  obtain ⟨n, p, hp⟩ := f.exists_T_pow
  have h0 : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p
      ((Set.finite_singleton (0 : k)).infinite_compl.mono fun x hx ↦ ?_)
    have h : evalUnit (Units.mk0 x hx) (Polynomial.toLaurent p) = p.eval x :=
      (eval₂_toLaurent _ _ p).trans Polynomial.eval₂_id
    rw [hp, map_mul, hf, zero_mul] at h
    exact h.symm
  rw [h0, map_zero] at hp
  simpa [mul_T_assoc] using congrArg (· * T (-n : ℤ)) hp.symm

theorem evalUnit_comp_laurentCharacter (t : kˣ) :
    (evalUnit t : k[T;T⁻¹] →* k).comp (laurentCharacter (AddMonoidHom.id ℤ)) =
      (Units.coeHom k).comp (zpowersHom kˣ t) :=
  MonoidHom.ext fun n ↦ eval₂_T (RingHom.id k) t n.toAdd

/-- Over an infinite field the centraliser of a cocharacter consists of the points that commute with
its values. -/
theorem mem_dynamicLevi_iff_forall_commute [Infinite k] {g : Points k H k} :
    g ∈ dynamicLevi l k ↔ ∀ t : kˣ, Commute (torusPoint (l : H →ₐ[k] AddMonoidAlgebra k ℤ)
      ((Units.coeHom k).comp (zpowersHom kˣ t))) g := by
  have key (t : kˣ) : pointsMap k H (evalUnit t) (cocharConj (l : H →ₐc[k] AddMonoidAlgebra k ℤ)
      (AddMonoidHom.id ℤ) g) = pointsMap k H (evalUnit t) (pointsMap k H (laurentConst k k) g) ↔
      Commute (torusPoint (l : H →ₐ[k] AddMonoidAlgebra k ℤ)
        ((Units.coeHom k).comp (zpowersHom kˣ t))) g := by
    rw [cocharConj_apply, map_mul, map_mul, map_inv, pointsMap_torusPoint, mul_inv_eq_iff_eq_mul,
      pointsMap_pointsMap, Subsingleton.elim ((evalUnit t).comp _) (AlgHom.id k k),
      evalUnit_comp_laurentCharacter]
    rfl
  rw [mem_dynamicLevi_iff_isFixed]
  refine ⟨fun h t ↦ (key t).1 (congrArg _ h), fun hg ↦ Points.toAlgHom_injective (AlgHom.ext fun x ↦
    sub_eq_zero.1 (eq_zero_of_evalUnit fun t ↦ ?_))⟩
  rw [map_sub, sub_eq_zero]
  exact AlgHom.congr_fun (congrArg Points.toAlgHom ((key t).2 (hg t))) x

/-- A point that commutes with the centraliser of a cocharacter lies in it. -/
theorem mem_dynamicLevi_of_forall [Infinite k] {g : Points k H k}
    (hg : ∀ a ∈ dynamicLevi l k, a * g = g * a) : g ∈ dynamicLevi l k :=
  (mem_dynamicLevi_iff_forall_commute l).2 fun _ ↦
    hg _ ((mem_dynamicLevi_iff_isFixed l).2 (isFixed_torusPoint _))

/-- A maximal torus is the centraliser of each of its elements that has a commutative
centraliser. -/
theorem FrobeniusTorus.torus_eq_centralizer [Infinite k] {φ : H →ₐc[k] H} (T : FrobeniusTorus φ)
    {s : Points k H k} (hs : s ∈ T.torus)
    (hc : ∀ a ∈ Subgroup.centralizer {s}, ∀ b ∈ Subgroup.centralizer {s}, a * b = b * a) :
    T.torus = Subgroup.centralizer {s} := by
  have hle : T.torus ≤ Subgroup.centralizer {s} := fun a ha ↦
    Subgroup.mem_centralizer_singleton_iff.2 (T.comm a ha s hs)
  exact hle.antisymm fun b hb ↦ mem_dynamicLevi_of_forall _ fun a ha ↦ hc a (hle ha) b hb

end ComplementaryLemmas
