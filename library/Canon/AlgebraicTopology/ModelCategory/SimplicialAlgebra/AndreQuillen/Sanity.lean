import Canon.AlgebraicTopology.ModelCategory.SimplicialAlgebra.AndreQuillen
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Kaehler.Polynomial

universe u v w

open CategoryTheory Opposite Simplicial HomotopicalAlgebra TensorProduct

namespace TrivSqZeroExt.AlgSection

section

variable {A : Type u} {B : Type v} {M : Type w} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [Module B M] [Module Bᵐᵒᵖ M] [IsCentralScalar B M]
  [IsScalarTower A B M] [IsScalarTower A Bᵐᵒᵖ M]

/-- The `M`-component of a section of `B ⊕ M → B` satisfies the Leibniz rule
`d(ab) = a d(b) + b d(a)`. -/
theorem snd_mul (s : AlgSection A B M) (a b : B) :
    (s.1 (a * b)).snd = a • (s.1 b).snd + b • (s.1 a).snd := by
  have hf (x : B) : (s.1 x).fst = x := congrArg (fun f : B →ₐ[A] B => f x) s.2
  rw [map_mul, TrivSqZeroExt.snd_mul, hf, hf, op_smul_eq_smul]

/-- Every `A`-derivation `D : B → M` is the `M`-component of a section, `b ↦ (b, D b)`. -/
theorem exists_snd_eq (D : Derivation A B M) :
    ∃ s : AlgSection A B M, ∀ b, (s.1 b).snd = D b := by
  let f : B →ₐ[A] TrivSqZeroExt B M :=
    { toFun := fun b => TrivSqZeroExt.inl b + TrivSqZeroExt.inr (D b)
      map_one' := TrivSqZeroExt.ext (by simp) (by simp)
      map_mul' := fun a b => TrivSqZeroExt.ext (by simp)
        (by simp [D.leibniz, op_smul_eq_smul, add_comm])
      map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
      map_add' := fun a b => TrivSqZeroExt.ext (by simp [add_add_add_comm])
        (by simp [add_add_add_comm])
      commutes' := fun r => TrivSqZeroExt.ext (by simp [TrivSqZeroExt.algebraMap_eq_inl'])
        (by simp [TrivSqZeroExt.algebraMap_eq_inl']) }
  exact ⟨⟨f, AlgHom.ext fun b => by simp [f]⟩, fun b => by simp [f]⟩

end

/-- Over `B = A` every section has zero `M`-component (`Der_A(A, M) = 0`): sections are
`A`-algebra maps, not just ring maps. -/
theorem snd_eq_zero_self {A : Type u} {M : Type w} [CommRing A] [AddCommGroup M] [Module A M]
    [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [IsScalarTower A Aᵐᵒᵖ M] (s : AlgSection A A M)
    (a : A) : (s.1 a).snd = 0 := by
  have h : s.1 a = algebraMap A (TrivSqZeroExt A M) a := s.1.commutes a
  rw [h, TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.snd_inl]

end TrivSqZeroExt.AlgSection

/-- The absolute Kähler differentials of `ℤ` vanish, `Ω_ℤ = 0`. -/
theorem subsingleton_kaehlerDifferential_int : Subsingleton Ω[ℤ⁄ℤ] := by
  refine subsingleton_of_forall_eq 0 fun ω => ?_
  have hω : ω ∈ Submodule.span ℤ (Set.range (KaehlerDifferential.D ℤ ℤ)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx => obtain ⟨n, rfl⟩ := hx; exact (KaehlerDifferential.D ℤ ℤ).map_algebraMap n
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, add_zero]
  | smul a x _ hx => rw [hx, smul_zero]

open Polynomial in
/-- `Ω_{k[x]/k}` is free of rank one on `dx`. -/
theorem exists_kaehlerDifferential_polynomial_equiv (k : Type u) [CommRing k] :
    ∃ e : Ω[k[X]⁄k] ≃ₗ[k[X]] k[X], e (KaehlerDifferential.D k k[X] X) = 1 :=
  ⟨KaehlerDifferential.polynomialEquiv k, by simp⟩

namespace CommAlgCat

/-- Along the identity, `derivationsAlong` consists exactly of Mathlib's derivations
`Derivation A B M`. -/
theorem mem_derivationsAlong_id_iff {A B M : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M] (d : B →ₗ[A] M) :
    d ∈ derivationsAlong M (AlgHom.id A B) ↔ ∃ D : Derivation A B M, (D : B →ₗ[A] M) = d := by
  constructor
  · intro h
    exact ⟨Derivation.mk' d h, rfl⟩
  · rintro ⟨D, rfl⟩ a b
    exact D.leibniz a b

open modelCategoryQuillen in
/-- In degree `0` the resolving algebra of a cofibrant resolution admits an `A`-algebra map to
`A` (a retract of a free map out of a retract of `A`); fails for non-cofibrant `Q•`, e.g. the
constant zero ring. -/
theorem CofibrantResolution.nonempty_augmentation {A : Type u} [CommRing A]
    {B : SimplicialObject (CommAlgCat.{u} A)} (Q : CofibrantResolution B) :
    Nonempty (Q.P _⦋0⦌ ⟶ CommAlgCat.of A A) := by
  obtain ⟨Z, W, g, ρ, Bs, -, hB⟩ := Q.cofibration_unit.mem
  obtain ⟨k, -, -⟩ := hB 0 (Z _⦋0⦌) (𝟙 _) fun _ => 0
  exact ⟨ρ.i.right.app (op ⦋0⦌) ≫ k ≫ ρ.r.left.app (op ⦋0⦌)⟩

/-- `A → A[X]` makes the polynomial algebra free on its variables in `CommAlgCat A`. -/
theorem isFreeOn_mvPolynomial_andreQuillen (A : Type u) [CommRing A] (X : Type u) :
    SimplicialObject.IsFreeOn (CommAlgCat.ofHom (Algebra.ofId A (MvPolynomial X A)) :
      CommAlgCat.of A A ⟶ CommAlgCat.of A (MvPolynomial X A)) (Set.range MvPolynomial.X) := by
  intro T g h
  refine ⟨CommAlgCat.ofHom (MvPolynomial.aeval fun x => h ⟨MvPolynomial.X x, x, rfl⟩),
    ⟨CommAlgCat.hom_ext (Subsingleton.elim (α := A →ₐ[A] _) _ _), ?_⟩, ?_⟩
  · rintro ⟨_, x, rfl⟩
    exact MvPolynomial.aeval_X _ x
  · rintro k ⟨-, hk⟩
    refine CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun x => ?_)
    rw [hk ⟨_, x, rfl⟩, CommAlgCat.hom_ofHom, MvPolynomial.aeval_X]

open modelCategoryQuillen in
/-- The constant polynomial algebra `A[X]` as its own cofibrant resolution, `π = 𝟙`. -/
noncomputable def mvPolynomialResolution (A : Type u) [CommRing A] (X : Type u) :
    CofibrantResolution ((SimplicialObject.const _).obj (CommAlgCat.of A (MvPolynomial X A))) where
  P := _
  π := 𝟙 _
  cofibration_unit := ⟨MorphismProperty.le_retracts _ _ ⟨fun _ => Set.range MvPolynomial.X,
    fun _ _ _ hy => hy, fun _ => isFreeOn_mvPolynomial_andreQuillen A X⟩⟩
  weakEquivalence_π := ⟨by
    show QuasiIso (((SimplicialObject.whiskering _ _).obj
      (forget₂ (CommAlgCat.{u} A) (AlgCat.{u} A) ⋙ forget₂ (AlgCat.{u} A) (ModuleCat.{u} A)) ⋙
        AlgebraicTopology.alternatingFaceMapComplex _).map (𝟙 _))
    rw [CategoryTheory.Functor.map_id]
    infer_instance⟩

section Const

variable {A B M : Type u} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module B M]
  [Module A M] [IsScalarTower A B M]

/-- For the constant simplicial algebra `B` over itself (`π = 𝟙`), the coface
differential from degree `n` is `0` for `n` even and the identity for `n` odd. -/
theorem derivationsCosimplicial_const_objD (n : ℕ)
    (x : (derivationsCosimplicial M ((SimplicialObject.const _).obj (CommAlgCat.of A B))
      (𝟙 _)).obj ⦋n⦌) :
    (AlgebraicTopology.AlternatingCofaceMapComplex.objD (derivationsCosimplicial M
      ((SimplicialObject.const _).obj (CommAlgCat.of A B)) (𝟙 _)) n).hom x =
        if Even n then 0 else x := by
  have hδ (i : Fin (n + 2)) : (derivationsCosimplicial M
      ((SimplicialObject.const _).obj (CommAlgCat.of A B)) (𝟙 _)).δ i = 𝟙 _ := by
    ext
    rfl
  rw [AlgebraicTopology.AlternatingCofaceMapComplex.objD]
  simp only [hδ, ModuleCat.hom_sum, LinearMap.sum_apply]
  have key {V : Type u} [AddCommGroup V] (v : V) :
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • v = if Even n then 0 else v := by
    rw [← Finset.sum_smul, Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i), neg_one_geom_sum]
    by_cases h : Even n
    · rw [if_pos (by simpa [Nat.even_add] using h), if_pos h, zero_smul]
    · rw [if_neg (by simpa [Nat.even_add] using h), if_neg h, one_smul]
  exact key x

end Const

section Poly

variable (A X M : Type u) [CommRing A] [AddCommGroup M] [Module (MvPolynomial X A) M]
  [Module A M] [IsScalarTower A (MvPolynomial X A) M]

/-- `H⁰_A(A[X], M) ≅ Der_A(A[X], M)`, computed on the constant resolution of `A[X]`. -/
theorem nonempty_andreQuillenCohomology_mvPolynomial_zero :
    Nonempty (andreQuillenCohomology M (mvPolynomialResolution A X) 0 ≅
      ModuleCat.of A (derivationsAlong M (AlgHom.id A (MvPolynomial X A)))) := by
  let K := (AlgebraicTopology.alternatingCofaceMapComplex _).obj
    (derivationsCosimplicial M (mvPolynomialResolution A X).P (mvPolynomialResolution A X).π)
  have e : K.d 0 (0 + 1) = AlgebraicTopology.AlternatingCofaceMapComplex.objD
      (derivationsCosimplicial M (mvPolynomialResolution A X).P
        (mvPolynomialResolution A X).π) 0 := by
    dsimp only [K, AlgebraicTopology.alternatingCofaceMapComplex_obj,
      AlgebraicTopology.AlternatingCofaceMapComplex.obj]
    exact CochainComplex.of_d (V := ModuleCat.{u} A) _ _ 0
  have hd : K.d 0 1 = 0 := by
    ext x
    rw [e]
    exact (derivationsCosimplicial_const_objD 0 x).trans (if_pos ⟨0, rfl⟩)
  exact ⟨K.isoHomologyπ₀.symm ≪≫ K.iCyclesIso 0 1 (by simp) hd⟩

/-- `H^{s+1}_A(A[X], M) = 0`, computed on the constant resolution of `A[X]`. -/
theorem isZero_andreQuillenCohomology_mvPolynomial_succ (s : ℕ) :
    Limits.IsZero (andreQuillenCohomology M (mvPolynomialResolution A X) (s + 1)) := by
  let K := (AlgebraicTopology.alternatingCofaceMapComplex _).obj
    (derivationsCosimplicial M (mvPolynomialResolution A X).P (mvPolynomialResolution A X).π)
  change Limits.IsZero (K.homology (s + 1))
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' K s (s + 1) (s + 2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  have e (n : ℕ) : K.d n (n + 1) = AlgebraicTopology.AlternatingCofaceMapComplex.objD
      (derivationsCosimplicial M (mvPolynomialResolution A X).P
        (mvPolynomialResolution A X).π) n := by
    change (AlgebraicTopology.AlternatingCofaceMapComplex.obj (derivationsCosimplicial M
      (mvPolynomialResolution A X).P (mvPolynomialResolution A X).π)).d n (n + 1) = _
    dsimp only [AlgebraicTopology.AlternatingCofaceMapComplex.obj]
    exact CochainComplex.of_d (V := ModuleCat.{u} A) _ _ n
  by_cases h : Even s
  · have hs : ¬Even (s + 1) := by rw [Nat.even_add_one, not_not]; exact h
    have hg := (derivationsCosimplicial_const_objD (M := M) (s + 1) x).trans (if_neg hs)
    change (K.d (s + 1) (s + 1 + 1)).hom x = 0 at hx
    rw [e] at hx
    refine ⟨0, ?_⟩
    rw [map_zero]
    exact (hg.symm.trans hx).symm
  · refine ⟨x, ?_⟩
    change (K.d s (s + 1)).hom x = x
    rw [e]
    exact (derivationsCosimplicial_const_objD s x).trans (if_neg h)

end Poly

/-- Agreement: for `π = id` the relations of `B ⊗_B Ω_{B/A}` are Mathlib's
`KaehlerDifferential.kerTotal`, so the module is `Ω[B⁄A]`. -/
theorem nonempty_cotangentModule_id_iso (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    Nonempty (cotangentModule (AlgHom.id A B) ≅ ModuleCat.of B Ω[B⁄A]) :=
  ⟨((Submodule.quotEquivOfEq _ _ (show cotangentRel (AlgHom.id A B) =
    KaehlerDifferential.kerTotal A B from rfl)).trans
      (KaehlerDifferential.quotKerTotalEquiv A B)).toModuleIso⟩

/-- Degenerate case: `B ⊗_A Ω_{A/A} = 0` for `Q = A` (the generators `da`, `a ∈ A`, vanish). -/
theorem subsingleton_cotangentModule_ofId (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] : Subsingleton (cotangentModule (Algebra.ofId A B)) := by
  change Subsingleton ((A →₀ B) ⧸ cotangentRel (Algebra.ofId A B))
  refine subsingleton_of_forall_eq 0 fun x => ?_
  induction x using Submodule.Quotient.induction_on with | _ f => ?_
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  induction f using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add f g hf hg => exact add_mem hf hg
  | single a b =>
    rw [← mul_one b, ← smul_eq_mul, ← Finsupp.smul_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨a, rfl⟩))

section Extend

open ChangeOfRings

variable {A B Q : Type u} [CommRing A] [CommRing B] [Algebra A B] [CommRing Q] [Algebra A Q]
  (π : Q →ₐ[A] B)

/-- The generator `1 ⊗ dq` of `B ⊗_Q ((Q →₀ Q) ⧸ kerTotal)`. -/
noncomputable def extendGen (q : Q) : (ModuleCat.extendScalars π.toRingHom).obj
    (ModuleCat.of Q ((Q →₀ Q) ⧸ KaehlerDifferential.kerTotal A Q)) :=
  (1 : B) ⊗ₜ[Q, π.toRingHom]
    (Submodule.Quotient.mk (Finsupp.single q 1) : (Q →₀ Q) ⧸ KaehlerDifferential.kerTotal A Q)

set_option backward.isDefEq.respectTransparency false in
/-- `π(c) • (1 ⊗ m) = 1 ⊗ (c • m)` in `B ⊗_Q ((Q →₀ Q) ⧸ kerTotal)`. -/
theorem smul_one_tmul_kerTotal (c : Q) (m : (Q →₀ Q) ⧸ KaehlerDifferential.kerTotal A Q) :
    π c • (show (ModuleCat.extendScalars π.toRingHom).obj
      (ModuleCat.of Q ((Q →₀ Q) ⧸ KaehlerDifferential.kerTotal A Q)) from
        (1 : B) ⊗ₜ[Q, π.toRingHom] m) = (1 : B) ⊗ₜ[Q, π.toRingHom] (c • m) :=
  (ModuleCat.ExtendScalars.smul_tmul π.toRingHom (π c) 1
    (show ModuleCat.of Q ((Q →₀ Q) ⧸ KaehlerDifferential.kerTotal A Q) from m)).trans <|
    TensorProduct.smul_tmul (R := Q) (R' := Q) c
      (show (ModuleCat.restrictScalars π.toRingHom).obj (ModuleCat.of B B) from (1 : B)) m

/-- `π(c) • (1 ⊗ dq) = 1 ⊗ c dq`. -/
theorem smul_extendGen (q c : Q) :
    π c • extendGen π q = (1 : B) ⊗ₜ[Q, π.toRingHom]
      (Submodule.Quotient.mk (Finsupp.single q c) :
        (Q →₀ Q) ⧸ KaehlerDifferential.kerTotal A Q) := by
  rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul]
  exact smul_one_tmul_kerTotal π c _

set_option backward.isDefEq.respectTransparency false in
/-- `1 ⊗ d(x + y) = 1 ⊗ dx + 1 ⊗ dy`. -/
theorem extendGen_add (x y : Q) : extendGen π (x + y) = extendGen π x + extendGen π y :=
  (congrArg (fun m : (Q →₀ Q) ⧸ KaehlerDifferential.kerTotal A Q =>
    (1 : B) ⊗ₜ[Q, π.toRingHom] m)
    (KaehlerDifferential.kerTotal_mkQ_single_add A Q x y 1)).trans
    (TensorProduct.tmul_add
      (M := (ModuleCat.restrictScalars π.toRingHom).obj (ModuleCat.of B B)) _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- `1 ⊗ d(x y) = π(x) • (1 ⊗ dy) + π(y) • (1 ⊗ dx)`. -/
theorem extendGen_mul (x y : Q) :
    extendGen π (x * y) = π x • extendGen π y + π y • extendGen π x := by
  rw [smul_extendGen, smul_extendGen]
  refine (congrArg (fun m : (Q →₀ Q) ⧸ KaehlerDifferential.kerTotal A Q =>
    (1 : B) ⊗ₜ[Q, π.toRingHom] m)
    (KaehlerDifferential.kerTotal_mkQ_single_mul A Q x y 1)).trans ?_
  rw [one_mul, one_mul]
  exact TensorProduct.tmul_add
    (M := (ModuleCat.restrictScalars π.toRingHom).obj (ModuleCat.of B B)) _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- `1 ⊗ d(a) = 0` for `a ∈ A`. -/
theorem extendGen_algebraMap (a : A) : extendGen π (algebraMap A Q a) = 0 :=
  (congrArg (fun m : (Q →₀ Q) ⧸ KaehlerDifferential.kerTotal A Q =>
    (1 : B) ⊗ₜ[Q, π.toRingHom] m)
    (KaehlerDifferential.kerTotal_mkQ_single_algebraMap A Q a 1)).trans
    (TensorProduct.tmul_zero
      (M := (ModuleCat.restrictScalars π.toRingHom).obj (ModuleCat.of B B)) _ _)

set_option backward.isDefEq.respectTransparency false in
/-- `dq ↦ 1 ⊗ dq`, from the presentation to `B ⊗_Q ((Q →₀ Q) ⧸ kerTotal)`. -/
noncomputable def cotangentModuleToExtend : cotangentModule π ⟶
    (ModuleCat.extendScalars π.toRingHom).obj
      (ModuleCat.of Q ((Q →₀ Q) ⧸ KaehlerDifferential.kerTotal A Q)) :=
  ModuleCat.ofHom (Y := (ModuleCat.extendScalars π.toRingHom).obj
      (ModuleCat.of Q ((Q →₀ Q) ⧸ KaehlerDifferential.kerTotal A Q))) <|
    (cotangentRel π).liftQ (Finsupp.linearCombination B (extendGen π)) <| by
    rw [cotangentRel, Submodule.span_le]
    rintro _ ((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨a, rfl⟩) <;>
      rw [SetLike.mem_coe, LinearMap.mem_ker]
    · rw [map_sub, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, one_smul, one_smul, one_smul, extendGen_add, sub_self]
    · rw [map_sub, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, one_smul, extendGen_mul, add_comm, sub_self]
    · rw [Finsupp.linearCombination_single, one_smul, extendGen_algebraMap]

/-- `c • dq = π(c) dq` in `cotangentModule π` regarded as a `Q`-module along `π`. -/
theorem smul_mk_single_restrictScalars (q c : Q) :
    c • (show (ModuleCat.restrictScalars π.toRingHom).obj (cotangentModule π) from
      Submodule.Quotient.mk (p := cotangentRel π) (Finsupp.single q (1 : B))) =
      Submodule.Quotient.mk (p := cotangentRel π) (Finsupp.single q (π c)) := by
  rw [ModuleCat.restrictScalars.smul_def]
  change π c • (Submodule.Quotient.mk (p := cotangentRel π) (Finsupp.single q (1 : B))) = _
  rw [← Submodule.Quotient.mk_smul, Finsupp.smul_single_one]

set_option backward.isDefEq.respectTransparency false in
/-- `dq ↦ dq`, the `Q`-linear map `(Q →₀ Q) ⧸ kerTotal → cotangentModule π` along `π`. -/
noncomputable def kerTotalToCotangentModule :
    ModuleCat.of Q ((Q →₀ Q) ⧸ KaehlerDifferential.kerTotal A Q) ⟶
      (ModuleCat.restrictScalars π.toRingHom).obj (cotangentModule π) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars π.toRingHom).obj (cotangentModule π)) <|
    (KaehlerDifferential.kerTotal A Q).liftQ
    (Finsupp.linearCombination Q fun q =>
      show (ModuleCat.restrictScalars π.toRingHom).obj (cotangentModule π) from
        Submodule.Quotient.mk (p := cotangentRel π) (Finsupp.single q (1 : B))) <| by
    rw [KaehlerDifferential.kerTotal, Submodule.span_le]
    rintro _ ((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨a, rfl⟩) <;>
      rw [SetLike.mem_coe, LinearMap.mem_ker]
    · rw [map_sub, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, one_smul, one_smul, one_smul]
      exact (Submodule.Quotient.mk_eq_zero (cotangentRel π)).2
        (Submodule.subset_span (Or.inl (Or.inl ⟨x, rfl⟩)))
    · rw [map_sub, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, one_smul, smul_mk_single_restrictScalars,
        smul_mk_single_restrictScalars]
      exact (Submodule.Quotient.mk_eq_zero (cotangentRel π)).2
        (Submodule.subset_span (Or.inl (Or.inr ⟨x, rfl⟩)))
    · rw [Finsupp.linearCombination_single, one_smul]
      change Submodule.Quotient.mk (p := cotangentRel π) _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span (Or.inr ⟨a, rfl⟩)

/-- `1 ⊗ dq ↦ dq`, the `B`-linear map adjoint to `kerTotalToCotangentModule`. -/
noncomputable def extendToCotangentModule : (ModuleCat.extendScalars π.toRingHom).obj
    (ModuleCat.of Q ((Q →₀ Q) ⧸ KaehlerDifferential.kerTotal A Q)) ⟶ cotangentModule π :=
  ((ModuleCat.extendRestrictScalarsAdj π.toRingHom).homEquiv _ _).symm
    (kerTotalToCotangentModule π)

set_option backward.isDefEq.respectTransparency false in
/-- `extendToCotangentModule` on `1 ⊗ m` is `kerTotalToCotangentModule` on `m`. -/
theorem extendToCotangentModule_one_tmul (m : (Q →₀ Q) ⧸ KaehlerDifferential.kerTotal A Q) :
    extendToCotangentModule π ((1 : B) ⊗ₜ[Q, π.toRingHom] m) =
      kerTotalToCotangentModule π m := by
  have h := ModuleCat.extendRestrictScalarsAdj_homEquiv_apply (extendToCotangentModule π)
    (show ModuleCat.of Q ((Q →₀ Q) ⧸ KaehlerDifferential.kerTotal A Q) from m)
  rw [extendToCotangentModule, Equiv.apply_symm_apply] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- `kerTotalToCotangentModule` on `c dq` is `π(c) dq`. -/
theorem kerTotalToCotangentModule_mk_single (q c : Q) :
    kerTotalToCotangentModule π (Submodule.Quotient.mk (Finsupp.single q c)) =
      Submodule.Quotient.mk (p := cotangentRel π) (Finsupp.single q (π c)) := by
  change Finsupp.linearCombination Q _ (Finsupp.single q c) = _
  rw [Finsupp.linearCombination_single, smul_mk_single_restrictScalars]

set_option backward.isDefEq.respectTransparency false in
/-- The presentation agrees with `B ⊗_Q ((Q →₀ Q) ⧸ kerTotal)`, `dq ↦ 1 ⊗ dq`. -/
noncomputable def cotangentModuleIsoExtend : cotangentModule π ≅
    (ModuleCat.extendScalars π.toRingHom).obj
      (ModuleCat.of Q ((Q →₀ Q) ⧸ KaehlerDifferential.kerTotal A Q)) where
  hom := cotangentModuleToExtend π
  inv := extendToCotangentModule π
  hom_inv_id := by
    refine ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| Finsupp.lhom_ext fun q b => ?_
    change extendToCotangentModule π
      (Finsupp.linearCombination B (extendGen π) (Finsupp.single q b)) = _
    rw [Finsupp.linearCombination_single, map_smul, extendGen, extendToCotangentModule_one_tmul,
      kerTotalToCotangentModule_mk_single, map_one]
    change b • Submodule.Quotient.mk (p := cotangentRel π) (Finsupp.single q (1 : B)) = _
    rw [← Submodule.Quotient.mk_smul, Finsupp.smul_single_one]
    rfl
  inv_hom_id := by
    refine ModuleCat.ExtendScalars.hom_ext fun m => ?_
    rw [ModuleCat.comp_apply, extendToCotangentModule_one_tmul]
    induction m using Submodule.Quotient.induction_on with | _ x => ?_
    induction x using Finsupp.induction_linear with
    | zero =>
      rw [Submodule.Quotient.mk_zero, map_zero, map_zero]
      exact (TensorProduct.tmul_zero
        (M := (ModuleCat.restrictScalars π.toRingHom).obj (ModuleCat.of B B)) _ _).symm
    | add x y hx hy =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, hx, hy]
      exact (TensorProduct.tmul_add
        (M := (ModuleCat.restrictScalars π.toRingHom).obj (ModuleCat.of B B)) _ _ _).symm
    | single q c =>
      rw [kerTotalToCotangentModule_mk_single]
      change Finsupp.linearCombination B (extendGen π) (Finsupp.single q (π c)) = _
      rw [Finsupp.linearCombination_single, smul_extendGen]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- Agreement (row 3): the presented module `cotangentModule π` is Mathlib's base change
`B ⊗_Q Ω[Q⁄A]` of the Kähler differentials along `π : Q → B`, for every `π`. -/
theorem nonempty_cotangentModule_iso_extendScalars :
    Nonempty (cotangentModule π ≅
      (ModuleCat.extendScalars π.toRingHom).obj (ModuleCat.of Q Ω[Q⁄A])) :=
  ⟨cotangentModuleIsoExtend π ≪≫ (ModuleCat.extendScalars π.toRingHom).mapIso
    (KaehlerDifferential.quotKerTotalEquiv A Q).toModuleIso⟩

end Extend

/-- The cotangent complex of the initial `A`-algebra `A[∅] ≅ A` vanishes in every degree,
computed on its constant resolution. -/
theorem subsingleton_cotangentComplex_mvPolynomial_pEmpty (A : Type u) [CommRing A]
    (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((cotangentComplex (mvPolynomialResolution A PEmpty.{u + 1})).obj n) := by
  obtain ⟨e⟩ := nonempty_cotangentModule_id_iso A (MvPolynomial PEmpty.{u + 1} A)
  have : Subsingleton Ω[MvPolynomial PEmpty.{u + 1} A⁄A] :=
    KaehlerDifferential.subsingleton_of_surjective A _ (MvPolynomial.C_surjective _)
  exact e.toLinearEquiv.toEquiv.subsingleton

/-- On the constant resolution of `A[X]` every simplicial structure map of the cotangent complex,
in particular every face map, is the identity of `B ⊗_B Ω_{B/A}`, `B = A[X]`. -/
theorem cotangentComplex_mvPolynomial_map_eq_id (A X : Type u) [CommRing A]
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    (cotangentComplex (mvPolynomialResolution A X)).map f = 𝟙 _ :=
  ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun q =>
    LinearMap.ext_ring <| by
      change Submodule.Quotient.mk (p := cotangentRel ((mvPolynomialResolution A X).π.app m).hom)
        (Finsupp.mapDomain ((mvPolynomialResolution A X).P.map f).hom (Finsupp.single q 1)) =
          Submodule.Quotient.mk (Finsupp.single q 1)
      rw [Finsupp.mapDomain_single]
      rfl

end CommAlgCat

namespace AlgCat

/-- In `Λ_{B/A}` the left and right `B`-actions of `D_{B/A}` agree: the unit `x ↦ 1 ⊗ x` has
image spanning `Λ_n` and carries both `b ⊗ 1` and `1 ⊗ bᵒᵖ` to `b`. -/
theorem exists_derivedDifferentialsSymm_unit {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (Q : CofibrantResolution ((SimplicialObject.const _).obj (AlgCat.of A B)))
    (n : SimplexCategoryᵒᵖ) :
    ∃ ι : (differentialsSimplicial Q.P Q.π).obj n →+ (derivedDifferentialsSymm Q).obj n,
      Submodule.span B (Set.range ι) = ⊤ ∧
      ∀ (b : B) (x : (differentialsSimplicial Q.P Q.π).obj n),
        ι ((b ⊗ₜ[A] (1 : Bᵐᵒᵖ)) • x) = b • ι x ∧
          ι (((1 : B) ⊗ₜ[A] MulOpposite.op b) • x) = b • ι x := by
  let η := ((ModuleCat.extendRestrictScalarsAdj (Algebra.TensorProduct.envMul A B)).unit.app
    ((differentialsSimplicial Q.P Q.π).obj n)).hom
  let ι : (differentialsSimplicial Q.P Q.π).obj n →+ (derivedDifferentialsSymm Q).obj n :=
    η.toAddMonoidHom
  have key (r : B ⊗[A] Bᵐᵒᵖ) (x : (differentialsSimplicial Q.P Q.π).obj n) :
      ι (r • x) = Algebra.TensorProduct.envMul A B r • ι x := η.map_smul r x
  refine ⟨ι, Submodule.eq_top_iff'.2 fun y => ?_, fun b x => ⟨?_, ?_⟩⟩
  · induction y using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul s x =>
      have h : ((show B from s) • ι x : (derivedDifferentialsSymm Q).obj n) = s ⊗ₜ x :=
        (ModuleCat.ExtendScalars.smul_tmul (Algebra.TensorProduct.envMul A B) (show B from s) 1
          x).trans
          (by congr 1; exact mul_one _)
      rw [← h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
    | add y z hy hz => exact add_mem hy hz
  · refine (key _ x).trans ?_
    simp [Algebra.TensorProduct.envMul, Algebra.TensorProduct.lift_tmul]
  · refine (key _ x).trans ?_
    simp [Algebra.TensorProduct.envMul, Algebra.TensorProduct.lift_tmul]

open modelCategoryQuillen in
/-- The constant simplicial algebra `A` over itself as its own cofibrant resolution
(`A → A` is free on `∅`). -/
noncomputable def selfResolution (A : Type u) [CommRing A] :
    CofibrantResolution ((SimplicialObject.const _).obj (AlgCat.of A A)) where
  P := _
  π := 𝟙 _
  cofibration_unit := ⟨MorphismProperty.le_retracts _ _ ⟨fun _ => ∅, fun _ _ _ hy => hy,
    fun _ _ g _ => ⟨g, ⟨AlgCat.hom_ext _ (Subsingleton.elim (α := A →ₐ[A] _) _ _),
      fun b => absurd b.2 (Set.notMem_empty _)⟩,
      fun _ _ => AlgCat.hom_ext _ (Subsingleton.elim (α := A →ₐ[A] _) _ _)⟩⟩⟩
  weakEquivalence_π := ⟨by
    show QuasiIso (((SimplicialObject.whiskering _ _).obj
      (forget₂ (AlgCat.{u} A) (ModuleCat.{u} A)) ⋙
        AlgebraicTopology.alternatingFaceMapComplex _).map (𝟙 _))
    rw [CategoryTheory.Functor.map_id]
    infer_instance⟩

/-- Degenerate case: `Λ_{A/A} = 0` in every degree on the constant resolution of `A`
(`I_{A/A} = 0`). -/
theorem subsingleton_derivedDifferentialsSymm_self (A : Type u) [CommRing A]
    (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((derivedDifferentialsSymm (selfResolution A)).obj n) := by
  have key : ∀ x : A ⊗[A] Aᵐᵒᵖ,
      x = TensorProduct.Algebra.moduleAux x (1 : A) ⊗ₜ[A] (1 : Aᵐᵒᵖ) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, LinearMap.zero_apply, zero_tmul]
    | tmul a b =>
      obtain ⟨c, rfl⟩ := MulOpposite.op_surjective b
      have hc : MulOpposite.op c = c • (1 : Aᵐᵒᵖ) :=
        MulOpposite.unop_injective (by rw [MulOpposite.unop_smul, MulOpposite.unop_one,
          MulOpposite.unop_op, smul_eq_mul, mul_one])
      rw [TensorProduct.Algebra.moduleAux_apply, op_smul_eq_mul, one_mul, smul_eq_mul, hc,
        ← TensorProduct.smul_tmul, smul_eq_mul, mul_comm c a]
    | add x y hx hy => rw [map_add, LinearMap.add_apply, add_tmul, ← hx, ← hy]
  have hI : ∀ m : Algebra.noncommKaehler A A, m = 0 := fun m => Subtype.ext <| by
    have hm := m.2
    simp only [Algebra.noncommKaehler, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hm
    rw [key m.1]
    exact (congrArg (· ⊗ₜ[A] (1 : Aᵐᵒᵖ)) hm).trans (zero_tmul _ _)
  have hT : ∀ y : differentialsTensor A A A, y = 0 := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => rfl
    | tmul r m => rw [hI m, tmul_zero]
    | add y z hy hz => rw [hy, hz, add_zero]
  have hD : ∀ x : (differentialsSimplicial (selfResolution A).P (selfResolution A).π).obj n,
      x = 0 := fun x => by
    induction x using Submodule.Quotient.induction_on with | _ x => ?_
    rw [hT x]
    rfl
  refine subsingleton_of_forall_eq 0 fun y => ?_
  induction y using TensorProduct.induction_on with
  | zero => rfl
  | tmul s x =>
    rw [hD x, tmul_zero]
    rfl
  | add y z hy hz =>
    rw [hy, hz]
    exact add_zero _

end AlgCat
