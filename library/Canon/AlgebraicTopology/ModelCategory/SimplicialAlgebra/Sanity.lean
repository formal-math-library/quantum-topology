import Canon.AlgebraicTopology.ModelCategory.SimplicialAlgebra
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Ring.GeomSum

universe u

open CategoryTheory Opposite Simplicial HomotopicalAlgebra TensorProduct

namespace CategoryTheory.SimplicialObject

/-- A map of constant simplicial objects from a nonzero module to a zero module (along
`U`) is not a `quasiIsoVia U`: `H₀` of the source is the source, `H₀` of the target is `0`. -/
theorem not_quasiIsoVia_const {C : Type*} [Category* C] (U : C ⥤ ModuleCat.{0} ℤ) {X Y : C}
    (f : X ⟶ Y) (hX : ∃ x : U.obj X, x ≠ 0) (hY : Subsingleton (U.obj Y)) :
    ¬ quasiIsoVia U ((SimplicialObject.const C).map f) := by
  intro h
  obtain ⟨x, hx⟩ := hX
  let K := (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj
    (((whiskering C (ModuleCat.{0} ℤ)).obj U).obj ((SimplicialObject.const C).obj X))
  let L := (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} ℤ)).obj
    (((whiskering C (ModuleCat.{0} ℤ)).obj U).obj ((SimplicialObject.const C).obj Y))
  have hq : QuasiIso (((whiskering C (ModuleCat.{0} ℤ)).obj U ⋙
      AlgebraicTopology.alternatingFaceMapComplex _).map ((SimplicialObject.const C).map f)) := h
  have hL : L.ExactAt 0 :=
    ShortComplex.exact_of_isZero_X₂ (h := @ModuleCat.isZero_of_subsingleton _ _ (U.obj Y) hY)
  have hK : K.ExactAt 0 := (quasiIsoAt_iff_exactAt' _ 0 hL).1 (hq.quasiIsoAt 0)
  rw [HomologicalComplex.exactAt_iff' (K := K) (i := 1) (j := 0) (k := 0) (hi := by simp)
    (hk := by simp), ShortComplex.moduleCat_exact_iff] at hK
  obtain ⟨y, hy⟩ := hK x (by simp; rfl)
  have hd : (K.sc' 1 0 0).f = 0 := by
    have hδ (i : Fin (0 + 2)) : (((whiskering C (ModuleCat.{0} ℤ)).obj U).obj
        ((SimplicialObject.const C).obj X)).δ i = 𝟙 _ := U.map_id X
    change (AlgebraicTopology.AlternatingFaceMapComplex.obj _).d (0 + 1) 0 = 0
    rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
    simp only [hδ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp
    abel
  rw [hd] at hy
  apply hx
  rw [← hy]
  rfl

/-- `A → A⟨X⟩` makes the free algebra free on its generators. -/
theorem isFreeOn_freeAlgebra (A : Type u) [CommRing A] (X : Type u) :
    IsFreeOn (AlgCat.ofHom (Algebra.ofId A (FreeAlgebra A X)) :
      AlgCat.of A A ⟶ AlgCat.of A (FreeAlgebra A X)) (Set.range (FreeAlgebra.ι A)) := by
  intro T g h
  refine ⟨AlgCat.ofHom (FreeAlgebra.lift A fun x => h ⟨FreeAlgebra.ι A x, x, rfl⟩),
    ⟨AlgCat.hom_ext _ (Subsingleton.elim (α := A →ₐ[A] _) _ _), ?_⟩, ?_⟩
  · rintro ⟨_, x, rfl⟩
    simp
  · rintro k ⟨-, hk⟩
    refine AlgCat.hom_ext _ (FreeAlgebra.hom_ext (funext fun x => ?_))
    simpa using hk ⟨_, x, rfl⟩

/-- `ℤ → ℤ⟨x⟩` is not free on the empty set: the extensions `x ↦ x` and `x ↦ 0` differ. -/
theorem not_isFreeOn_freeAlgebra_empty :
    ¬ IsFreeOn (AlgCat.ofHom (Algebra.ofId ℤ (FreeAlgebra ℤ Unit)) :
      AlgCat.of ℤ ℤ ⟶ AlgCat.of ℤ (FreeAlgebra ℤ Unit)) ∅ := by
  intro hfree
  obtain ⟨k, -, hk⟩ := hfree (AlgCat.of ℤ (FreeAlgebra ℤ Unit))
    (AlgCat.ofHom (Algebra.ofId ℤ _)) fun b => absurd b.2 (Set.notMem_empty _)
  have h1 := hk (𝟙 _) ⟨AlgCat.hom_ext _ (Subsingleton.elim (α := ℤ →ₐ[ℤ] _) _ _),
    fun b => absurd b.2 (Set.notMem_empty _)⟩
  have h2 := hk (AlgCat.ofHom (FreeAlgebra.lift ℤ fun _ => 0))
    ⟨AlgCat.hom_ext _ (Subsingleton.elim (α := ℤ →ₐ[ℤ] _) _ _),
      fun b => absurd b.2 (Set.notMem_empty _)⟩
  have := congrArg (fun φ => φ.hom (FreeAlgebra.ι ℤ ())) (h1.trans h2.symm)
  simp [FreeAlgebra.ι_ne_zero] at this

end CategoryTheory.SimplicialObject

namespace AlgCat

open modelCategoryQuillen in
/-- The map from the constant simplicial ring `ℤ` to the constant zero ring is not a weak
equivalence of simplicial `ℤ`-algebras (on `H₀` it is `ℤ → 0`). -/
theorem not_weakEquivalence_const_int_punit :
    ¬ WeakEquivalence ((SimplicialObject.const (AlgCat.{0} ℤ)).map
      (AlgCat.ofHom (Algebra.ofId ℤ PUnit.{1}))) := fun h =>
  SimplicialObject.not_quasiIsoVia_const _ _ ⟨(1 : ℤ), (one_ne_zero : (1 : ℤ) ≠ 0)⟩
    (inferInstanceAs (Subsingleton PUnit)) h.mem

open modelCategoryQuillen in
/-- The constant free algebra `A⟨X⟩` is its own cofibrant resolution: `A → A⟨X⟩` is free on `X`
in every degree and the identity is a weak equivalence. -/
theorem nonempty_cofibrantResolution_freeAlgebra (A : Type u) [CommRing A] (X : Type u) :
    Nonempty (CofibrantResolution
      ((SimplicialObject.const _).obj (AlgCat.of A (FreeAlgebra A X)))) := by
  refine ⟨⟨_, 𝟙 _, ⟨MorphismProperty.le_retracts _ _ ⟨fun _ => Set.range (FreeAlgebra.ι A),
    fun n i y hy => by simpa [SimplicialObject.σ] using hy,
    fun n => SimplicialObject.isFreeOn_freeAlgebra A X⟩⟩, ⟨?_⟩⟩⟩
  show QuasiIso (((SimplicialObject.whiskering _ _).obj (forget₂ (AlgCat.{u} A) (ModuleCat.{u} A)) ⋙
    AlgebraicTopology.alternatingFaceMapComplex _).map (𝟙 _))
  rw [CategoryTheory.Functor.map_id]
  infer_instance

open modelCategoryQuillen in
/-- In degree `0` the resolving algebra of a cofibrant resolution admits an `A`-algebra map to
`A` (a retract of a free map out of a retract of `A`). -/
theorem CofibrantResolution.nonempty_augmentation {A : Type u} [CommRing A]
    {R : SimplicialObject (AlgCat.{u} A)} (Q : CofibrantResolution R) :
    Nonempty (Q.P _⦋0⦌ ⟶ AlgCat.of A A) := by
  obtain ⟨Z, W, g, ρ, B, -, hB⟩ := Q.cofibration_unit.mem
  obtain ⟨k, -, -⟩ := hB 0 (Z _⦋0⦌) (𝟙 _) fun _ => 0
  exact ⟨ρ.i.right.app (op ⦋0⦌) ≫ k ≫ ρ.r.left.app (op ⦋0⦌)⟩

/-- Along the identity `R → R`, `derivationsAlong` consists exactly of the bimodule derivations
`d (a b) = a d(b) + d(a) b`. -/
theorem mem_derivationsAlong_id_iff {A R M : Type u} [CommRing A] [Ring R] [Algebra A R]
    [AddCommGroup M] [Module (R ⊗[A] Rᵐᵒᵖ) M] [Module A M] [IsScalarTower A (R ⊗[A] Rᵐᵒᵖ) M]
    (d : R →ₗ[A] M) :
    d ∈ derivationsAlong M (AlgHom.id A R) ↔ ∃ D : BimoduleDerivation A R M, ⇑D = ⇑d := by
  constructor
  · intro h
    exact ⟨{ toLinearMap := d, leibniz' := h }, rfl⟩
  · rintro ⟨D, hD⟩ a b
    rw [← hD]
    exact D.leibniz' a b

/-- In `Rᵉ ⊗_{Pᵉ} I_{P/A}` scalars of `Pᵉ` move across the tensor sign through `πᵉ`:
`πᵉ(x) ⊗ m = 1 ⊗ x m`. -/
theorem mk_differentialsRel {A R P : Type u} [CommRing A] [Ring R] [Algebra A R] [Ring P]
    [Algebra A P] (π : P →ₐ[A] R) (x : P ⊗[A] Pᵐᵒᵖ) (m : Algebra.noncommKaehler A P) :
    Submodule.Quotient.mk (p := differentialsRel π)
        (Algebra.TensorProduct.map π (AlgHom.op π) x ⊗ₜ[A] m) =
      Submodule.Quotient.mk ((1 : R ⊗[A] Rᵐᵒᵖ) ⊗ₜ[A] (x • m)) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(x, m), rfl⟩)

/-- `Rᵉ ⊗_{Pᵉ} I_{P/A}` is killed by the kernel of `Pᵉ → Rᵉ`: if `πᵉ(x) = 0` then
`1 ⊗ x m = 0`. -/
theorem mk_one_tmul_smul_eq_zero {A R P : Type u} [CommRing A] [Ring R] [Algebra A R] [Ring P]
    [Algebra A P] (π : P →ₐ[A] R) (x : P ⊗[A] Pᵐᵒᵖ)
    (hx : Algebra.TensorProduct.map π (AlgHom.op π) x = 0) (m : Algebra.noncommKaehler A P) :
    Submodule.Quotient.mk (p := differentialsRel π) ((1 : R ⊗[A] Rᵐᵒᵖ) ⊗ₜ[A] (x • m)) = 0 := by
  rw [← mk_differentialsRel, hx, TensorProduct.zero_tmul, Submodule.Quotient.mk_zero]

end AlgCat

namespace CommAlgCat

open modelCategoryQuillen in
/-- The map from the constant simplicial ring `ℤ` to the constant zero ring is not a weak
equivalence of simplicial commutative `ℤ`-algebras. -/
theorem not_weakEquivalence_const_int_punit :
    ¬ WeakEquivalence ((SimplicialObject.const (CommAlgCat.{0} ℤ)).map
      (CommAlgCat.ofHom (Algebra.ofId ℤ PUnit.{1}))) := fun h =>
  SimplicialObject.not_quasiIsoVia_const _ _ ⟨(1 : ℤ), (one_ne_zero : (1 : ℤ) ≠ 0)⟩
    (inferInstanceAs (Subsingleton PUnit)) h.mem

end CommAlgCat

namespace AlgCat

open modelCategoryQuillen in
/-- The constant free algebra `A⟨X⟩` as its own cofibrant resolution, `π = 𝟙`. -/
noncomputable def freeAlgebraResolution (A : Type u) [CommRing A] (X : Type u) :
    CofibrantResolution ((SimplicialObject.const _).obj (AlgCat.of A (FreeAlgebra A X))) where
  P := _
  π := 𝟙 _
  cofibration_unit := ⟨MorphismProperty.le_retracts _ _ ⟨fun _ => Set.range (FreeAlgebra.ι A),
    fun _ _ _ hy => hy, fun _ => SimplicialObject.isFreeOn_freeAlgebra A X⟩⟩
  weakEquivalence_π := ⟨by
    show QuasiIso (((SimplicialObject.whiskering _ _).obj
      (forget₂ (AlgCat.{u} A) (ModuleCat.{u} A)) ⋙
        AlgebraicTopology.alternatingFaceMapComplex _).map (𝟙 _))
    rw [CategoryTheory.Functor.map_id]
    infer_instance⟩

/-- For the constant simplicial algebra `R` over itself (`π = 𝟙`), the coface
differential `Der_A(R, M) → Der_A(R, M)` from degree `n` is `0` for `n` even and the identity for
`n` odd (all cofaces are identities). -/
theorem derivationsCosimplicial_const_objD {A R : Type u} [CommRing A] [Ring R] [Algebra A R]
    (M : ModuleCat.{u} (R ⊗[A] Rᵐᵒᵖ)) (n : ℕ)
    (x : (derivationsCosimplicialFunctor ((SimplicialObject.const _).obj (AlgCat.of A R))
      (𝟙 _)).obj M |>.obj ⦋n⦌) :
    (AlgebraicTopology.AlternatingCofaceMapComplex.objD ((derivationsCosimplicialFunctor
      ((SimplicialObject.const _).obj (AlgCat.of A R)) (𝟙 _)).obj M) n).hom x =
        if Even n then 0 else x := by
  have hδ (i : Fin (n + 2)) : ((derivationsCosimplicialFunctor
      ((SimplicialObject.const _).obj (AlgCat.of A R)) (𝟙 _)).obj M).δ i = 𝟙 _ := by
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

/-- `Der^s_A(R, -)` vanishes on the zero bimodule, in every degree and for every cofibrant
resolution. -/
theorem isZero_derivedDerivations_punit {A R : Type u} [CommRing A] [Ring R] [Algebra A R]
    (Q : CofibrantResolution ((SimplicialObject.const _).obj (AlgCat.of A R))) (s : ℕ) :
    Limits.IsZero ((derivedDerivations Q s).obj (ModuleCat.of (R ⊗[A] Rᵐᵒᵖ) PUnit.{u + 1})) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (@ModuleCat.isZero_of_subsingleton _ _ _
    ⟨fun _ _ => Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩)

/-- `Der⁰_A(A⟨X⟩, M) ≅ Der_A(A⟨X⟩, M)` on the identity resolution of the constant free algebra
(`M` an `A⟨X⟩`-bimodule, an `A`-module by restriction of scalars). -/
theorem nonempty_derivedDerivations_freeAlgebra_zero (A X : Type u) [CommRing A]
    (M : ModuleCat.{u} (FreeAlgebra A X ⊗[A] (FreeAlgebra A X)ᵐᵒᵖ)) :
    letI := envModule A (FreeAlgebra A X) M
    haveI := isScalarTower_envModule (A := A) (R := FreeAlgebra A X) M
    Nonempty ((derivedDerivations (freeAlgebraResolution A X) 0).obj M ≅
      ModuleCat.of A (derivationsAlong M (AlgHom.id A (FreeAlgebra A X)))) := by
  let K := (derivationsComplex (freeAlgebraResolution A X).P
    (freeAlgebraResolution A X).π).obj M
  have e : K.d 0 (0 + 1) = AlgebraicTopology.AlternatingCofaceMapComplex.objD
      ((derivationsCosimplicialFunctor _ (𝟙 _)).obj M) 0 := by
    dsimp only [K, derivationsComplex, Functor.comp_obj,
      AlgebraicTopology.alternatingCofaceMapComplex_obj,
      AlgebraicTopology.AlternatingCofaceMapComplex.obj]
    exact CochainComplex.of_d (V := ModuleCat.{u} A) _ _ 0
  have hd : K.d 0 1 = 0 := by
    ext x
    rw [e]
    exact (derivationsCosimplicial_const_objD M 0 x).trans (if_pos ⟨0, rfl⟩)
  exact ⟨K.isoHomologyπ₀.symm ≪≫ K.iCyclesIso 0 1 (by simp) hd⟩

/-- `Der^{s+1}_A(A⟨X⟩, M) = 0` on the identity resolution of the constant free algebra: the
coface differentials alternate between `0` and the identity. -/
theorem isZero_derivedDerivations_freeAlgebra_succ (A X : Type u) [CommRing A]
    (M : ModuleCat.{u} (FreeAlgebra A X ⊗[A] (FreeAlgebra A X)ᵐᵒᵖ)) (s : ℕ) :
    Limits.IsZero ((derivedDerivations (freeAlgebraResolution A X) (s + 1)).obj M) := by
  let K := (derivationsComplex (freeAlgebraResolution A X).P
    (freeAlgebraResolution A X).π).obj M
  change Limits.IsZero (K.homology (s + 1))
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' K s (s + 1) (s + 2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  have e (n : ℕ) : K.d n (n + 1) = AlgebraicTopology.AlternatingCofaceMapComplex.objD
      ((derivationsCosimplicialFunctor _ (𝟙 _)).obj M) n := by
    change (AlgebraicTopology.AlternatingCofaceMapComplex.obj
      ((derivationsCosimplicialFunctor _ (𝟙 _)).obj M)).d n (n + 1) = _
    dsimp only [AlgebraicTopology.AlternatingCofaceMapComplex.obj]
    exact CochainComplex.of_d (V := ModuleCat.{u} A) _ _ n
  by_cases h : Even s
  · have hs : ¬Even (s + 1) := by rw [Nat.even_add_one, not_not]; exact h
    have hg := (derivationsCosimplicial_const_objD M (s + 1) x).trans (if_neg hs)
    change (K.d (s + 1) (s + 1 + 1)).hom x = 0 at hx
    rw [e] at hx
    refine ⟨0, ?_⟩
    rw [map_zero]
    exact (hg.symm.trans hx).symm
  · refine ⟨x, ?_⟩
    change (K.d s (s + 1)).hom x = x
    rw [e]
    exact (derivationsCosimplicial_const_objD M s x).trans (if_neg h)

/-- The face maps of `D_{R/A}` are `Rᵉ ⊗ I(dᵢ)` on generators:
`dᵢ [r ⊗ m] = [r ⊗ I(dᵢ) m]`. -/
theorem differentialsSimplicial_δ_mk {A R : Type u} [CommRing A] [Ring R] [Algebra A R]
    (P : SimplicialObject (AlgCat.{u} A))
    (π : P ⟶ (SimplicialObject.const _).obj (AlgCat.of A R)) {n : ℕ} (i : Fin (n + 2))
    (r : R ⊗[A] Rᵐᵒᵖ) (m : Algebra.noncommKaehler A (P _⦋n + 1⦌)) :
    ((differentialsSimplicial P π).δ i).hom
        (@Submodule.Quotient.mk _ _ Algebra.TensorProduct.instRing TensorProduct.addCommGroup
          TensorProduct.leftModule (differentialsRel (π.app (op ⦋n + 1⦌)).hom) (r ⊗ₜ[A] m)) =
      @Submodule.Quotient.mk _ _ Algebra.TensorProduct.instRing TensorProduct.addCommGroup
        TensorProduct.leftModule (differentialsRel (π.app (op ⦋n⦌)).hom)
        (r ⊗ₜ[A] Algebra.noncommKaehlerMap (P.δ i).hom m) :=
  rfl

/-- Degenerate case: `Aᵉ ⊗_{Aᵉ} I_{A/A} = 0` for `A` over itself (`I_{A/A} = 0`). -/
theorem subsingleton_differentials_self (A : Type u) [CommRing A] :
    Subsingleton (differentials (R := A) (AlgHom.id A A)) := by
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
  change Subsingleton (differentialsTensor A A A ⧸ differentialsRel (AlgHom.id A A))
  refine ⟨fun x y => ?_⟩
  induction x using Submodule.Quotient.induction_on with | _ x => ?_
  induction y using Submodule.Quotient.induction_on with | _ y => ?_
  rw [hT x, hT y]

/-- `r ⊗ m ↦ r m`, `Rᵉ ⊗[A] I_{R/A} → Rᵉ`. -/
noncomputable def differentialsTensorMul (A R : Type u) [CommRing A] [Ring R] [Algebra A R] :
    differentialsTensor A R R →ₗ[A] R ⊗[A] Rᵐᵒᵖ :=
  TensorProduct.lift ((LinearMap.mul A (R ⊗[A] Rᵐᵒᵖ)).compl₂
    ((Algebra.noncommKaehler A R).subtype.restrictScalars A))

/-- `differentialsTensorMul` is `Rᵉ`-linear. -/
theorem differentialsTensorMul_smul {A R : Type u} [CommRing A] [Ring R] [Algebra A R]
    (s : R ⊗[A] Rᵐᵒᵖ) (y : differentialsTensor A R R) :
    differentialsTensorMul A R (s • y) = s * differentialsTensorMul A R y := by
  induction y using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, mul_zero]
  | tmul r m =>
    rw [TensorProduct.smul_tmul']
    simp only [differentialsTensorMul, lift.tmul, LinearMap.compl₂_apply, LinearMap.mul_apply',
      LinearMap.coe_restrictScalars, Submodule.coe_subtype, smul_eq_mul, mul_assoc]
  | add y z hy hz => rw [smul_add, map_add, map_add, hy, hz, mul_add]

/-- `differentialsTensorMul` kills the balancing relations of `Rᵉ ⊗_{Rᵉ} I_{R/A}`. -/
theorem differentialsTensorMul_eq_zero {A R : Type u} [CommRing A] [Ring R] [Algebra A R]
    {y : differentialsTensor A R R} (hy : y ∈ differentialsRel (AlgHom.id A R)) :
    differentialsTensorMul A R y = 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨x, m⟩, rfl⟩ := hy
    rw [show AlgHom.op (AlgHom.id A R) = AlgHom.id A Rᵐᵒᵖ from rfl, Algebra.TensorProduct.map_id]
    simp only [differentialsTensorMul, map_sub, lift.tmul, LinearMap.compl₂_apply,
      LinearMap.mul_apply', LinearMap.coe_restrictScalars, Submodule.coe_subtype,
      AlgHom.id_apply, Submodule.coe_smul, smul_eq_mul, one_mul, sub_self]
  | zero => exact map_zero _
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul s y _ hy => rw [differentialsTensorMul_smul, hy, mul_zero]

/-- `a ⊗ bᵒᵖ ↦ ε(a) λ(b)` on `A⟨x⟩ᵉ`, with `ε` the augmentation `x ↦ 0` and `λ` the
coefficient of `x`, read off through `A⟨x⟩ → A[ε]`, `x ↦ ε`. -/
noncomputable def freeAlgebraUnitFunctional (A : Type u) [CommRing A] :
    FreeAlgebra A Unit ⊗[A] (FreeAlgebra A Unit)ᵐᵒᵖ →ₗ[A] A :=
  TensorProduct.lift ((LinearMap.mul A A).compl₁₂
    ((TrivSqZeroExt.fstHom A A A).toLinearMap ∘ₗ
      (FreeAlgebra.lift A fun _ => DualNumber.eps).toLinearMap)
    (TrivSqZeroExt.sndHom A A ∘ₗ (FreeAlgebra.lift A fun _ => DualNumber.eps).toLinearMap ∘ₗ
      (MulOpposite.opLinearEquiv A).symm.toLinearMap))

/-- Non-vanishing: `Rᵉ ⊗_{Rᵉ} I_{R/A} ≠ 0` for the free algebra `R = A⟨x⟩` over itself (`A`
nontrivial): the class of `1 ⊗ d x` is nonzero. -/
theorem nontrivial_differentials_freeAlgebra (A : Type u) [CommRing A] [Nontrivial A] :
    Nontrivial (differentials (AlgHom.id A (FreeAlgebra A Unit))) := by
  let R := FreeAlgebra A Unit
  let y : differentialsTensor A R R := (1 : R ⊗[A] Rᵐᵒᵖ) ⊗ₜ[A]
    Algebra.noncommKaehlerD A R (FreeAlgebra.ι A ())
  have hy : y ∉ differentialsRel (AlgHom.id A R) := fun hy => by
    have h0 := congrArg (freeAlgebraUnitFunctional A) (differentialsTensorMul_eq_zero hy)
    rw [show differentialsTensorMul A R y = (1 : R) ⊗ₜ[A] MulOpposite.op (FreeAlgebra.ι A ()) -
      FreeAlgebra.ι A () ⊗ₜ[A] (1 : Rᵐᵒᵖ) from one_mul _] at h0
    simp only [freeAlgebraUnitFunctional, map_sub, lift.tmul, LinearMap.compl₁₂_apply,
      LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply, map_one,
      TrivSqZeroExt.fstHom_apply, LinearEquiv.coe_coe,
      MulOpposite.coe_opLinearEquiv_symm, MulOpposite.unop_op, FreeAlgebra.lift_ι_apply,
      TrivSqZeroExt.sndHom_apply, DualNumber.snd_eps, LinearMap.mul_apply_apply, mul_one,
      DualNumber.fst_eps, map_zero, MulOpposite.unop_one, TrivSqZeroExt.snd_one,
      sub_zero, one_ne_zero] at h0
  change Nontrivial (differentialsTensor A R R ⧸ differentialsRel (AlgHom.id A R))
  exact ⟨⟨Submodule.Quotient.mk y, 0, fun h => hy ((Submodule.Quotient.mk_eq_zero _).1 h)⟩⟩

end AlgCat

namespace Algebra

/-- Functoriality of `P ↦ I_{P/A}`: identities. -/
theorem noncommKaehlerMap_id {A P : Type u} [CommRing A] [Ring P] [Algebra A P] :
    noncommKaehlerMap (AlgHom.id A P) = LinearMap.id := by
  ext x
  change Algebra.TensorProduct.map (AlgHom.id A P) (AlgHom.op (AlgHom.id A P)) (x : _) = x
  rw [show AlgHom.op (AlgHom.id A P) = AlgHom.id A Pᵐᵒᵖ from rfl, Algebra.TensorProduct.map_id]
  rfl

/-- Functoriality of `P ↦ I_{P/A}`: composition. -/
theorem noncommKaehlerMap_comp {A P Q S : Type u} [CommRing A] [Ring P] [Algebra A P] [Ring Q]
    [Algebra A Q] [Ring S] [Algebra A S] (f : P →ₐ[A] Q) (g : Q →ₐ[A] S) :
    noncommKaehlerMap (g.comp f) = (noncommKaehlerMap g).comp (noncommKaehlerMap f) := by
  ext x
  change Algebra.TensorProduct.map (g.comp f) (AlgHom.op (g.comp f)) (x : _) =
    Algebra.TensorProduct.map g (AlgHom.op g) (Algebra.TensorProduct.map f (AlgHom.op f) x)
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
  rfl

end Algebra

namespace CommAlgCat

/-- `A → A[X]` makes the polynomial algebra free on its variables in `CommAlgCat A`. -/
theorem isFreeOn_mvPolynomial (A : Type u) [CommRing A] (X : Type u) :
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

/-- `ℤ → ℤ[x]` is not free on the empty set in `CommAlgCat ℤ`: the extensions `x ↦ x` and
`x ↦ 0` differ. -/
theorem not_isFreeOn_mvPolynomial_empty :
    ¬ SimplicialObject.IsFreeOn (CommAlgCat.ofHom (Algebra.ofId ℤ (MvPolynomial Unit ℤ)) :
      CommAlgCat.of ℤ ℤ ⟶ CommAlgCat.of ℤ (MvPolynomial Unit ℤ)) ∅ := by
  intro hfree
  obtain ⟨k, -, hk⟩ := hfree (CommAlgCat.of ℤ (MvPolynomial Unit ℤ))
    (CommAlgCat.ofHom (Algebra.ofId ℤ _)) fun b => absurd b.2 (Set.notMem_empty _)
  have h1 := hk (𝟙 _) ⟨CommAlgCat.hom_ext (Subsingleton.elim (α := ℤ →ₐ[ℤ] _) _ _),
    fun b => absurd b.2 (Set.notMem_empty _)⟩
  have h2 := hk (CommAlgCat.ofHom (MvPolynomial.aeval fun _ => 0))
    ⟨CommAlgCat.hom_ext (Subsingleton.elim (α := ℤ →ₐ[ℤ] _) _ _),
      fun b => absurd b.2 (Set.notMem_empty _)⟩
  have := congrArg (fun φ => φ.hom (MvPolynomial.X ())) (h1.trans h2.symm)
  simp only [CommAlgCat.hom_id, AlgHom.id_apply, CommAlgCat.hom_ofHom, MvPolynomial.aeval_X]
    at this
  exact MvPolynomial.X_ne_zero () this

end CommAlgCat
