import Canon.Lemmas.DerivedGeometry.Presentation.RegularRelations
import Mathlib.RingTheory.Extension.Cotangent.Basis
import Mathlib.RingTheory.Smooth.Basic

/-!
# Smooth algebras with free differentials are complete intersections

Let `B` be a smooth algebra over a field of characteristic zero whose module of differentials is
free, as for the functions on an affine algebraic group. Adjoining as many variables with value
zero as the rank of the differentials makes the conormal module of a presentation free; its
basis lifts to equations, after one more variable, with split Jacobian. So `B` is the quotient of
a polynomial algebra by a weakly regular sequence.

## Main results

* `DerivedGeometry.exists_split_presentation`: generators and equations with split Jacobian.
* `DerivedGeometry.exists_regular_presentation`: the regular sequence.
-/

universe u

open MvPolynomial KaehlerDifferential RingTheory

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B : Type u} [CommRing B] [Algebra k B]

/-- The kernel of a surjection onto `Ω`, extended by zero on a copy of `Ω`, is a copy of the
source: the source is stably isomorphic to the kernel. -/
noncomputable def extendedKerEquiv {V W Ω : Type u} [AddCommGroup V] [Module B V]
    [AddCommGroup W] [Module B W] [AddCommGroup Ω] [Module B Ω] (g : V →ₗ[B] Ω)
    (s : Ω →ₗ[B] V) (hs : g ∘ₗ s = LinearMap.id) (e : Ω ≃ₗ[B] W) :
    LinearMap.ker (g ∘ₗ LinearMap.fst B V W) ≃ₗ[B] V where
  toFun x := x.1.1 + s (e.symm x.1.2)
  map_add' x y := by
    simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, map_add]
    abel
  map_smul' r x := by simp [smul_add]
  invFun v := ⟨(v - s (g v), e (g v)), by
    have h : g (s (g v)) = g v := LinearMap.congr_fun hs (g v)
    simp [h]⟩
  left_inv x := by
    obtain ⟨⟨v, w⟩, hv⟩ := x
    have hv' : g v = 0 := hv
    have h : g (s (e.symm w)) = e.symm w := LinearMap.congr_fun hs (e.symm w)
    ext <;> simp [hv', h]
  right_inv v := by simp

variable [Algebra.Smooth k B]

/-- A smooth algebra with free differentials has generators and equations whose Jacobian has a
right inverse. -/
theorem exists_split_presentation [Module.Free B (Ω[B⁄k])] :
    ∃ (n c : ℕ) (f : Fin c → MvPolynomial (Fin n) k) (φ : MvPolynomial (Fin n) k →ₐ[k] B)
      (N : Matrix (Fin n) (Fin c) B), Function.Surjective φ ∧
        RingHom.ker φ = Ideal.span (Set.range f) ∧
          (Matrix.of fun j l => φ (pderiv l (f j))) * N = 1 := by
  classical
  cases subsingleton_or_nontrivial B
  · refine ⟨0, 1, fun _ => 1, aeval Fin.elim0, 0, fun b => ⟨0, Subsingleton.elim _ _⟩, ?_,
      Subsingleton.elim _ _⟩
    rw [RingHom.ker_eq_top_of_subsingleton, Set.range_const, Ideal.span_singleton_one]
  obtain ⟨n₀, ⟨P₀⟩⟩ :=
    (Algebra.FiniteType.iff_exists_generators (R := k) (S := B)).mp inferInstance
  let κ := Module.Free.ChooseBasisIndex B (Ω[B⁄k])
  let b := Module.Free.chooseBasis B (Ω[B⁄k])
  have : Finite κ := Module.Finite.finite_basis b
  -- the generators, with new ones of value zero
  have hsurj : Function.Surjective
      (aeval (R := k) (Sum.elim P₀.val fun _ : κ => (0 : B))) := fun x =>
    ⟨rename Sum.inl (P₀.σ x), by rw [aeval_rename]; exact P₀.aeval_val_σ x⟩
  let P : Algebra.Generators k B (Fin n₀ ⊕ κ) :=
    Algebra.Generators.ofSurjective (Sum.elim P₀.val fun _ => 0) hsurj
  let g : (Fin n₀ ⊕ κ →₀ B) →ₗ[B] Ω[B⁄k] :=
    P.toExtension.toKaehler ∘ₗ P.cotangentSpaceBasis.repr.symm.toLinearMap
  let g₀ : (Fin n₀ →₀ B) →ₗ[B] Ω[B⁄k] :=
    P₀.toExtension.toKaehler ∘ₗ P₀.cotangentSpaceBasis.repr.symm.toLinearMap
  have hg : g ∘ₗ (Finsupp.sumFinsuppLEquivProdFinsupp B).symm.toLinearMap =
      g₀ ∘ₗ LinearMap.fst B _ _ := by
    refine LinearMap.prod_ext (Finsupp.lhom_ext fun i r => ?_) (Finsupp.lhom_ext fun i r => ?_)
    · have e : (Finsupp.sumFinsuppLEquivProdFinsupp B).symm
          ((Finsupp.single i r, 0) : (Fin n₀ →₀ B) × (κ →₀ B)) =
            Finsupp.single (Sum.inl i) r := by
        ext (j | j) <;> simp [Finsupp.single_apply]
      show g ((Finsupp.sumFinsuppLEquivProdFinsupp B).symm (Finsupp.single i r, 0)) =
        g₀ (Finsupp.single i r)
      rw [e]
      simp [g, g₀, P, Algebra.Generators.toKaehler_cotangentSpaceBasis]
    · have e : (Finsupp.sumFinsuppLEquivProdFinsupp B).symm
          ((0, Finsupp.single i r) : (Fin n₀ →₀ B) × (κ →₀ B)) =
            Finsupp.single (Sum.inr i) r := by
        ext (j | j) <;> simp [Finsupp.single_apply]
      show g ((Finsupp.sumFinsuppLEquivProdFinsupp B).symm (0, Finsupp.single i r)) = g₀ 0
      rw [e]
      simp [g, P, Algebra.Generators.toKaehler_cotangentSpaceBasis]
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g₀ LinearMap.id
    (P₀.toExtension.toKaehler_surjective.comp P₀.cotangentSpaceBasis.repr.symm.surjective)
  -- the conormal module is free
  let d : P.toExtension.Cotangent →ₗ[B] (Fin n₀ →₀ B) × (κ →₀ B) :=
    (Finsupp.sumFinsuppLEquivProdFinsupp B).toLinearMap ∘ₗ
      P.cotangentSpaceBasis.repr.toLinearMap ∘ₗ P.toExtension.cotangentComplex
  have hd : Function.Injective d :=
    (Finsupp.sumFinsuppLEquivProdFinsupp B).injective.comp
      (P.cotangentSpaceBasis.repr.injective.comp
        ((Algebra.Extension.subsingleton_h1Cotangent P.toExtension).mp
          P.equivH1Cotangent.subsingleton))
  have hrange : LinearMap.range d = LinearMap.ker (g₀ ∘ₗ LinearMap.fst B _ (κ →₀ B)) := by
    ext x
    rw [LinearMap.mem_ker, ← hg]
    constructor
    · rintro ⟨y, rfl⟩
      simpa [g, d] using P.toExtension.exact_cotangentComplex_toKaehler.apply_apply_eq_zero y
    · intro hx
      obtain ⟨y, hy⟩ := (P.toExtension.exact_cotangentComplex_toKaehler _).1 hx
      exact ⟨y, by simp [d, hy]⟩
  let bc : Module.Basis (Fin n₀) B P.toExtension.Cotangent := Module.Basis.ofRepr
    ((LinearEquiv.ofInjective d hd).trans
      ((LinearEquiv.ofEq _ _ hrange).trans (extendedKerEquiv g₀ s hs b.repr)))
  obtain ⟨Q, bq, -, hbq⟩ := P.exists_presentation_of_basis_cotangent bc
  -- a left inverse of the cotangent complex
  obtain ⟨r, hr⟩ : ∃ r, r ∘ₗ Q.toExtension.cotangentComplex = LinearMap.id :=
    (((Q.toExtension.exact_cotangentComplex_toKaehler).split_tfae'.out 0 1 rfl rfl).mp
      ⟨(Algebra.Extension.subsingleton_h1Cotangent Q.toExtension).mp
        Q.equivH1Cotangent.subsingleton,
        Module.projective_lifting_property _ _ Q.toExtension.toKaehler_surjective⟩).2
  let eι : Fin (Nat.card (Unit ⊕ (Fin n₀ ⊕ κ))) ≃ Unit ⊕ (Fin n₀ ⊕ κ) :=
    (Finite.equivFin _).symm
  let eσ : Fin (Nat.card (Unit ⊕ Fin n₀)) ≃ Unit ⊕ Fin n₀ := (Finite.equivFin _).symm
  refine ⟨_, _, fun j => rename eι.symm (Q.relation (eσ j)), aeval (Q.val ∘ eι),
    Matrix.of fun l i => bq.repr (r (Q.cotangentSpaceBasis (eι l))) (eσ i), fun x => ?_, ?_, ?_⟩
  · exact ⟨rename eι.symm (Q.σ x), by
      rw [aeval_rename]
      simp [Function.comp_assoc, Q.aeval_val_σ]⟩
  · have hcomp : (aeval (Q.val ∘ eι) : MvPolynomial _ k →ₐ[k] B).comp
        (renameEquiv k eι.symm).toAlgHom = aeval Q.val :=
      MvPolynomial.algHom_ext fun i => by simp
    have hker : RingHom.ker (aeval (Q.val ∘ eι) : MvPolynomial _ k →ₐ[k] B) =
        (RingHom.ker (aeval Q.val : MvPolynomial _ k →ₐ[k] B)).map
          (renameEquiv k eι.symm).toRingEquiv.toRingHom := by
      rw [← hcomp]
      refine (Ideal.map_comap_of_surjective _ (renameEquiv k eι.symm).surjective _).symm.trans ?_
      rfl
    rw [hker, ← Q.ker_eq_ker_aeval_val, ← Q.span_range_relation_eq_ker, Ideal.map_span,
      ← Set.range_comp]
    refine congrArg Ideal.span (Set.ext fun p => ?_)
    simp only [Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨j, hj⟩ => ⟨eσ.symm j, by simpa using hj⟩, fun ⟨j, hj⟩ => ⟨eσ j, hj⟩⟩
  · ext j i
    have hexp := congrArg (fun v => bq.repr (r v) (eσ i))
      (Q.cotangentSpaceBasis.sum_repr (Q.toExtension.cotangentComplex (bq (eσ j))))
    have hr' : r (Q.toExtension.cotangentComplex (bq (eσ j))) = bq (eσ j) :=
      LinearMap.congr_fun hr _
    rw [hr', Module.Basis.repr_self] at hexp
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul] at hexp
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine (Eq.trans ?_ hexp).trans ?_
    · refine Fintype.sum_equiv eι _ _ fun l => ?_
      rw [hbq, Algebra.Extension.cotangentComplex_mk]
      refine congrArg (· * _) ?_
      refine Eq.trans ?_ (Q.cotangentSpaceBasis_repr_one_tmul (Q.relation (eσ j)) (eι l)).symm
      have h := pderiv_rename eι.symm.injective (x := eι l) (p := Q.relation (eσ j))
      rw [Equiv.symm_apply_apply] at h
      simp only [Matrix.of_apply, h, aeval_rename]
      simp [Function.comp_assoc]
    · simp [Finsupp.single_apply]

/-- A smooth algebra with free differentials over a field of characteristic zero is the quotient
of a polynomial algebra by a weakly regular sequence. -/
theorem exists_regular_presentation [IsDomain k] [Algebra ℚ k] [IsNoetherianRing k]
    [Module.Free B (Ω[B⁄k])] :
    ∃ (ι : Type) (_ : Finite ι) (φ : MvPolynomial ι k →ₐ[k] B)
      (l : List (MvPolynomial ι k)), Function.Surjective φ ∧ RingHom.ker φ = Ideal.ofList l ∧
        Sequence.IsWeaklyRegular (MvPolynomial ι k) l := by
  obtain ⟨n, c, f, φ, N, hφ, hker, hN⟩ := exists_split_presentation (k := k) (B := B)
  let N' : Matrix (Fin n) (Fin c) (MvPolynomial (Fin n) k) :=
    fun l i => Function.surjInv hφ (N l i)
  have hN' : (SplitJacobian.jacobian f * N').map φ = 1 := by
    rw [Matrix.map_mul, ← hN]
    congr 1
    ext l i
    exact Function.surjInv_eq hφ _
  refine ⟨Option (Fin n), inferInstance, aeval fun o => o.elim (1 : B) fun l => φ (X l),
    SplitJacobian.relations f N', fun x => ?_, SplitJacobian.ker_eq_ofList f N' hker hN',
    SplitJacobian.isWeaklyRegular_relations f N'⟩
  obtain ⟨p, rfl⟩ := hφ x
  exact ⟨rename some p, (aeval_rename _ _ _).trans (AlgHom.congr_fun (aeval_unique φ).symm p)⟩

end DerivedGeometry
