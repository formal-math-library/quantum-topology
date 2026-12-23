import Canon.AlgebraicGeometry.Stack.BunG.Sanity

noncomputable section
universe u
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Coalgebra Module
open HopfAlgebra AlgebraicGeometry
namespace BunGSanity

section BorelSubgroup

variable {k : Type*} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y) (b : G.rootDatum.Base)
  {R : Type*} [CommRing R] [Algebra k R]

lemma conjTwoRhoCheck_mul (g g' : Points k H R) :
    G.conjTwoRhoCheck b (g * g') = G.conjTwoRhoCheck b g * G.conjTwoRhoCheck b g' := by
  simp only [SplitReductiveGroup.conjTwoRhoCheck, map_mul]
  group

lemma conjTwoRhoCheck_one : G.conjTwoRhoCheck b (1 : Points k H R) = 1 := by
  simp only [SplitReductiveGroup.conjTwoRhoCheck, map_one, mul_one, mul_inv_cancel]

lemma conjTwoRhoCheck_inv (g : Points k H R) :
    G.conjTwoRhoCheck b g⁻¹ = (G.conjTwoRhoCheck b g)⁻¹ := by
  simp only [SplitReductiveGroup.conjTwoRhoCheck, map_inv]
  group

lemma mem_borel_iff_range (g : Points k H R) : g ∈ G.borel b R ↔
    ∀ h : H, (G.conjTwoRhoCheck b g).val.ofConv h ∈ (Polynomial.toLaurentAlg (R := R)).range := by
  constructor
  · rintro ⟨φ, hφ⟩ h
    exact (AlgHom.mem_range _).2 ⟨φ h, hφ h⟩
  · intro hg
    choose φ hφ using fun h => (AlgHom.mem_range _).1 (hg h)
    exact ⟨φ, hφ⟩

lemma points_mul_mem_range (x y : Points k H (LaurentPolynomial R))
    (hx : ∀ h : H, x.val.ofConv h ∈ (Polynomial.toLaurentAlg (R := R)).range)
    (hy : ∀ h : H, y.val.ofConv h ∈ (Polynomial.toLaurentAlg (R := R)).range) (h : H) :
    (x * y).val.ofConv h ∈ (Polynomial.toLaurentAlg (R := R)).range := by
  rw [Units.val_mul]
  change (x.val * y.val) h ∈ _
  rw [AlgHom.convMul_apply]
  generalize Coalgebra.comul (R := k) h = t
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · rw [map_zero]; exact Subalgebra.zero_mem _
  · intro a c
    rw [Algebra.TensorProduct.lift_tmul]; exact Subalgebra.mul_mem _ (hx a) (hy c)
  · intro u v hu hv
    rw [map_add]; exact Subalgebra.add_mem _ hu hv

lemma points_val_inv_apply {C : Type*} [CommRing C] [Algebra k C] (x : Points k H C) (h : H) :
    (x⁻¹).val.ofConv h = x.val.ofConv (HopfAlgebra.antipode k h) := by
  have key : x.val * WithConv.toConv (x.val.ofConv.comp (HopfAlgebra.antipodeAlgHom k H)) = 1 := by
    apply WithConv.ofConv_injective
    ext c
    change (x.val * WithConv.toConv (x.val.ofConv.comp (HopfAlgebra.antipodeAlgHom k H))) c =
      (1 : WithConv (H →ₐ[k] C)) c
    rw [AlgHom.convMul_apply, AlgHom.convOne_apply, ← (Coalgebra.Repr.arbitrary k c).eq, map_sum]
    simp only [Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
      HopfAlgebra.antipodeAlgHom_apply, ← map_mul, ← map_sum,
      HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit, AlgHom.commutes]
  rw [Units.inv_eq_of_mul_eq_one_right key]
  rfl

lemma mem_unipotentRadical_iff_exists (g : Points k H R) : g ∈ G.unipotentRadical b R ↔
    ∀ h : H, ∃ p : Polynomial R, Polynomial.toLaurent p = (G.conjTwoRhoCheck b g).val.ofConv h ∧
      p.eval 0 = algebraMap k R (Coalgebra.counit h) := by
  constructor
  · rintro ⟨φ, hφ⟩ h
    exact ⟨φ h, hφ h⟩
  · intro hg
    choose φ hφ using hg
    exact ⟨φ, hφ⟩

lemma points_mul_mem_unipotent (x y : Points k H (LaurentPolynomial R))
    (hx : ∀ h : H, ∃ p : Polynomial R, Polynomial.toLaurent p = x.val.ofConv h ∧
      p.eval 0 = algebraMap k R (Coalgebra.counit h))
    (hy : ∀ h : H, ∃ p : Polynomial R, Polynomial.toLaurent p = y.val.ofConv h ∧
      p.eval 0 = algebraMap k R (Coalgebra.counit h)) (h : H) :
    ∃ p : Polynomial R, Polynomial.toLaurent p = (x * y).val.ofConv h ∧
      p.eval 0 = algebraMap k R (Coalgebra.counit h) := by
  choose φ hφ using hx
  choose ψ hψ using hy
  let r := Coalgebra.Repr.arbitrary k h
  refine ⟨∑ i ∈ r.index, φ (r.left i) * ψ (r.right i), ?_, ?_⟩
  · rw [map_sum]
    simp only [map_mul, fun a => (hφ a).1, fun a => (hψ a).1]
    rw [Units.val_mul]
    change _ = (x.val * y.val) h
    rw [AlgHom.convMul_apply, ← r.eq, map_sum]
    simp only [Algebra.TensorProduct.lift_tmul]
  · rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, fun a => (hφ a).2, fun a => (hψ a).2, ← map_mul, ← map_sum]
    congr 1
    conv_rhs => rw [← Coalgebra.sum_counit_smul r]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]

end BorelSubgroup

end BunGSanity
end
