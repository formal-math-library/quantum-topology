import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.WholeGroup
import Canon.RepresentationTheory.FiniteReductive.DeligneLusztig.Torus

/-!
# Deligne–Lusztig induction in commutative groups

In a commutative group every stable maximal torus is the whole group, with trivial unipotent radical, so
Deligne–Lusztig induction is the identity.
-/

noncomputable section

universe u

open HopfAlgebra

namespace ComplementaryLemmas

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

theorem val_pointsMap {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (g : Points k H R) (a : H) :
    (pointsMap k H f g).val.ofConv a = f (g.val.ofConv a) := rfl

theorem points_ext {R : Type*} [CommRing R] [Algebra k R] {g h : Points k H R}
    (H : ∀ a, g.val.ofConv a = h.val.ofConv a) : g = h :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext H))

variable [Coalgebra.IsCocomm k H]

theorem points_mul_comm {R : Type*} [CommRing R] [Algebra k R] (a b : Points k H R) :
    a * b = b * a :=
  Units.ext (mul_comm a.val b.val)

/-- In a commutative group conjugation with a cocharacter is trivial. -/
theorem conjByCocharacter_eq (l : H →ₐc[k] LaurentPolynomial k) {R : Type*} [CommRing R]
    [Algebra k R] (g : Points k H R) :
    conjByCocharacter l R g = pointsMap k H (IsScalarTower.toAlgHom k R (LaurentPolynomial R)) g :=
  (congrArg (· * _) (points_mul_comm _ _)).trans (mul_inv_cancel_right _ _)

theorem dynamicLevi_eq_top (l : H →ₐc[k] LaurentPolynomial k) (R : Type*) [CommRing R]
    [Algebra k R] : dynamicLevi l R = ⊤ :=
  top_unique fun g _ => ⟨g, (conjByCocharacter_eq l g).symm⟩

theorem dynamicRadical_eq_bot (l : H →ₐc[k] LaurentPolynomial k) (R : Type*) [CommRing R]
    [Algebra k R] : dynamicRadical l R = ⊥ := by
  refine bot_unique fun g ⟨h, hh, hg⟩ => points_ext fun a => ?_
  rw [conjByCocharacter_eq] at hg
  have h1 : h.val.ofConv a = Polynomial.C (g.val.ofConv a) := by
    apply Polynomial.toLaurent_injective
    have h2 := congrArg (fun x : Points k H (LaurentPolynomial R) => x.val.ofConv a) hg
    simp only [val_pointsMap] at h2
    exact h2.trans (Polynomial.toLaurent_C _).symm
  have h3 := congrArg (fun x : Points k H R => x.val.ofConv a) (MonoidHom.mem_ker.1 hh)
  simp only [val_pointsMap, h1] at h3
  exact (Polynomial.aeval_C (0 : R) _).symm.trans h3

omit [Coalgebra.IsCocomm k H] in
theorem deligneLusztigInduction_of_comm {G : Type*} [Group G] (hG : ∀ a b : G, a * b = b * a)
    (F : G →* G) [Finite (F.eqLocus (MonoidHom.id G))] {K : Type*} [Field K] [CharZero K]
    {U L : Subgroup G} (hU : U = ⊥) (hL : L = ⊤)
    (f : L.subgroupOf (F.eqLocus (MonoidHom.id G)) → K) (g : F.eqLocus (MonoidHom.id G)) :
    deligneLusztigInduction F U L K f g =
      f ⟨g, Subgroup.mem_subgroupOf.2 (hL ▸ Subgroup.mem_top _)⟩ := by
  subst hU hL
  refine deligneLusztigInduction_bot_top F (fun x h => congrArg f ?_) g
  refine Subtype.ext (Subtype.ext ?_)
  change (x.1.1)⁻¹ * h.1.1 * x.1.1 = h.1.1
  rw [hG, mul_inv_cancel_left]

variable {φ : H →ₐc[k] H}

theorem FrobeniusTorus.mem_torus (T : FrobeniusTorus φ) (g : Points k H k) : g ∈ T.torus := by
  rw [FrobeniusTorus.torus, dynamicLevi_eq_top]
  exact Subgroup.mem_top g

variable [Finite ((pointsEnd φ k).eqLocus (MonoidHom.id _))] {K : Type u} [Field K]

theorem FrobeniusTorus.induction_apply [CharZero K] (T : FrobeniusTorus φ) (f : T.fixed → K)
    (g : (pointsEnd φ k).eqLocus (MonoidHom.id _)) :
    T.induction K f g = f ⟨g, Subgroup.mem_subgroupOf.2 (T.mem_torus _)⟩ :=
  deligneLusztigInduction_of_comm points_mul_comm _ (dynamicRadical_eq_bot _ _)
    (dynamicLevi_eq_top _ _) f g

end ComplementaryLemmas

end
