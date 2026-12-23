/-
Loops of cocharacters and the unipotent radical on loops.
-/
import Canon.ClassicalLanglands.GrassmannianOrbit
import Canon.Lemmas.Hopf.SubgroupPoints

/-!
# The translations `t^l` and the subgroup `N(k((t)))`

For a Borel subgroup with a maximal torus and unipotent radical `N`, the elements `t^l` form a
homomorphism from the cocharacters to the loop group and normalise the subgroup of loops in `N`.

## Main results

* `HopfAlgebra.BorelTorus.exists_translationHom`: the homomorphism.
* `HopfAlgebra.BorelTorus.exists_radicalLoops`: the subgroup.
* `HopfAlgebra.BorelTorus.conj_loopPoint_radical`: normalisation.
-/

noncomputable section

universe u

open AlgebraicGeometry WithConv

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)

/-- The value of `t^l` at a function is that of the torus character map `x ↦ t^(l x)`. -/
theorem loopPoint_apply (l : X →+ ℤ) (a : H) :
    (P.loopPoint l).val.ofConv a =
      LaurentPolynomial.toLaurentSeriesAlgHom k (P.cocharacterHom l a) :=
  rfl

omit [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- The characters of the sum of two cocharacters multiply. -/
theorem toLaurentSeries_mapDomain_single (l : X →+ ℤ) (x : X) (c : k) :
    LaurentPolynomial.toLaurentSeriesAlgHom k
        (AddMonoidAlgebra.mapDomainBialgHom k l (AddMonoidAlgebra.single x c)) =
      algebraMap k (LaurentSeries k) c * HahnSeries.single (l x) 1 := by
  rw [AddMonoidAlgebra.mapDomainBialgHom_single,
    LaurentPolynomial.toLaurentSeriesAlgHom, AddMonoidAlgebra.lift_single, Algebra.smul_def]
  rfl

/-- `t^(l+m) = t^l t^m`. -/
theorem loopPoint_add (l m : X →+ ℤ) :
    P.loopPoint (l + m) = P.loopPoint l * P.loopPoint m := by
  refine Units.ext (WithConv.ofConv_injective ?_)
  have hconv : toConv ((LaurentPolynomial.toLaurentSeriesAlgHom k).comp
        (AddMonoidAlgebra.mapDomainBialgHom k (l + m) :
          AddMonoidAlgebra k X →ₐ[k] LaurentPolynomial k)) =
      toConv ((LaurentPolynomial.toLaurentSeriesAlgHom k).comp
        (AddMonoidAlgebra.mapDomainBialgHom k l :
          AddMonoidAlgebra k X →ₐ[k] LaurentPolynomial k)) *
      toConv ((LaurentPolynomial.toLaurentSeriesAlgHom k).comp
        (AddMonoidAlgebra.mapDomainBialgHom k m :
          AddMonoidAlgebra k X →ₐ[k] LaurentPolynomial k)) := by
    refine WithConv.ofConv_injective
      (AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _))
    rw [AlgHom.convMul_apply, AddMonoidAlgebra.comul_single, CommSemiring.comul_apply]
    simp only [TensorProduct.map_tmul, AlgHom.coe_comp, Function.comp_apply,
      BialgHom.coe_toAlgHom, Algebra.TensorProduct.lift_tmul, AddMonoidAlgebra.lsingle_apply]
    simp only [toLaurentSeries_mapDomain_single, map_one, one_mul, HahnSeries.single_mul_single,
      AddMonoidHom.add_apply]
  have := congrArg (fun f => (WithConv.ofConv f).comp (P.torus : H →ₐ[k] AddMonoidAlgebra k X))
    hconv
  simp only [AlgHom.convMul_comp_bialgHom_distrib] at this
  exact this

/-- The translations form a homomorphism from the cocharacters to the loop group. -/
theorem exists_translationHom :
    ∃ τ : Multiplicative (X →+ ℤ) →* LoopGroup k H k,
      ∀ l, τ (Multiplicative.ofAdd l) = P.loopPoint l :=
  ⟨MonoidHom.mk' (fun l => P.loopPoint l.toAdd) fun _ _ => P.loopPoint_add _ _, fun _ => rfl⟩

/-- The loops in the unipotent radical form a subgroup. -/
theorem exists_radicalLoops :
    ∃ N : Subgroup (LoopGroup k H k),
      ∀ n, n ∈ N ↔ ∀ a ∈ P.radical, n.val.ofConv a = 0 := by
  have : P.radical.IsHopfIdeal k := P.isUnipotentRadical.1.2.1.1
  exact ⟨{
    carrier := {n | ∀ a ∈ P.radical, n.val.ofConv a = 0}
    mul_mem' := fun hg hh _ ha => HopfPoint.mul_apply_eq_zero P.radical hg hh ha
    one_mem' := fun a ha => by
      have hc : Coalgebra.counit (R := k) a = 0 := by
        exact this.toIsCoideal.counit_eq_zero ha
      rw [HopfPoint.one_apply, hc, map_zero]
    inv_mem' := fun hg _ ha => HopfPoint.inv_apply_eq_zero P.radical hg ha }, fun _ => Iff.rfl⟩

/-- The translation `t^l` is a loop in `B`. -/
theorem loopPoint_apply_borel (l : X →+ ℤ) {a : H} (ha : a ∈ P.borel) :
    (P.loopPoint l).val.ofConv a = 0 := by
  have h0 : P.torus a = 0 := P.borel_le_ker_torus ha
  rw [loopPoint_apply]
  change LaurentPolynomial.toLaurentSeriesAlgHom k
    (AddMonoidAlgebra.mapDomainBialgHom k l (P.torus a)) = 0
  rw [h0, map_zero, map_zero]

/-- The translations normalise the loops in the unipotent radical. -/
theorem conj_loopPoint_radical (l : X →+ ℤ) {n : LoopGroup k H k}
    (hn : ∀ a ∈ P.radical, n.val.ofConv a = 0) :
    ∀ a ∈ P.radical, (P.loopPoint l * n * (P.loopPoint l)⁻¹).val.ofConv a = 0 :=
  P.isUnipotentRadical.1.2.2.1 (LaurentSeries k) _ n (fun _ ha => P.loopPoint_apply_borel l ha) hn

end HopfAlgebra.BorelTorus
