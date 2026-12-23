import Canon.AlgebraicTopology.Quasicategory.DGAlgebra.Sanity
import Canon.DerivedGeometry.DG.Quotient
import Canon.Lemmas.FurtherTheory.DGExamples.KoszulAlgebra
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Tests of dg ideals

* The dg ideals are exactly the kernels of the maps of dg algebras.
* The zero ideal and the whole algebra are dg ideals.  In `ℚ[x, ε]` with `|ε| = 1` and `dε = x`
  the elements without constant term are one too: it is neither of the two, and its member `ε` is
  not a cycle.
* In `ℚ[ε]` with `|ε| = 1` and `dε = 1` the multiples of `ε` are closed under components but not
  under the differential.
* In `ℚ[t, t⁻¹]` with `|t| = 1` and `d = 0` the functions vanishing at `t = -1` are closed under
  the differential but not under components.
* The quotient map is surjective with the ideal as its kernel, and every map of dg algebras that
  kills the ideal factors through it in exactly one way; by the zero ideal it is injective and by
  the whole algebra the quotient is zero.
-/

namespace DerivedGeometry.DGQuotientSanity

open CategoryTheory DirectSum DGQuotient _root_.DGAlgCat.Sanity DualNumber TrivSqZeroExt

universe u v

/-- The whole algebra is a dg ideal. -/
theorem isDGIdeal_top {k : Type v} [CommRing k] (A : DGAlgCat.{u} k) :
    IsDGIdeal A (⊤ : TwoSidedIdeal A.carrier) :=
  ⟨fun _ _ => trivial, fun _ => trivial⟩

/-- The zero ideal is a dg ideal. -/
theorem isDGIdeal_bot {k : Type v} [CommRing k] (A : DGAlgCat.{u} k) :
    IsDGIdeal A (⊥ : TwoSidedIdeal A.carrier) where
  component_mem {x} hx n := by
    rw [(TwoSidedIdeal.mem_bot _).1 hx]
    simp
  d_mem {x} hx := by
    rw [(TwoSidedIdeal.mem_bot _).1 hx, map_zero]
    exact zero_mem _

/-- The multiples of `ε`. -/
noncomputable def epsIdeal : TwoSidedIdeal dual.carrier :=
  TwoSidedIdeal.ker (fstHom ℚ ℚ ℚ)

/-- The multiples of `ε` contain `ε` and not its differential `1`. -/
theorem not_isDGIdeal_epsIdeal : ¬ IsDGIdeal dual epsIdeal := fun h => by
  have h1 := h.d_mem (x := (ε : DualNumber ℚ)) ((TwoSidedIdeal.mem_ker _).2 fst_eps)
  have h2 : fstHom ℚ ℚ ℚ (dualD (ε : DualNumber ℚ)) = 0 := (TwoSidedIdeal.mem_ker _).1 h1
  simp [dualD] at h2

/-- The kernel of a map of dg algebras is a dg ideal. -/
theorem isDGIdeal_ker {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k} (φ : A ⟶ B) :
    IsDGIdeal A (TwoSidedIdeal.ker φ.toAlgHom) where
  component_mem {x} hx n := by
    rw [TwoSidedIdeal.mem_ker] at hx ⊢
    have h : ∀ y : A.carrier, (decompose B.deg (φ.toAlgHom y) n : B.carrier) =
        φ.toAlgHom (decompose A.deg y n) := fun y => by
      induction y using DirectSum.Decomposition.inductionOn A.deg with
      | zero => simp
      | add y z hy hz => simp [hy, hz]
      | @homogeneous m y =>
        obtain rfl | hm := eq_or_ne m n
        · rw [decompose_of_mem_same _ (φ.map_mem y.2), decompose_of_mem_same _ y.2]
        · rw [decompose_of_mem_ne _ (φ.map_mem y.2) hm, decompose_of_mem_ne _ y.2 hm, map_zero]
    rw [← h, hx, decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
  d_mem {x} hx := by
    rw [TwoSidedIdeal.mem_ker] at hx ⊢
    rw [φ.map_d, hx, map_zero]

/-- Polynomials in `x` with a generator `ε` of degree one and `dε = x`, on their constant terms. -/
noncomputable def constantTerm : (FurtherTheory.koszulAlgebra ℚ (Polynomial.X : Polynomial ℚ)).obj ⟶
    (CommDGAlgCat.ofAlgebra ℚ ℚ).obj :=
  (FurtherTheory.koszulAugmentation ℚ (Polynomial.aeval (0 : ℚ)) (Polynomial.aeval_X 0)).hom

/-- A dg ideal may be proper and have members that are not cycles: the elements of `ℚ[x, ε]`
without constant term have the member `ε`, whose differential is `x`. -/
theorem exists_isDGIdeal_not_cycle : ∃ (A : DGAlgCat.{0} ℚ) (I : TwoSidedIdeal A.carrier)
    (x : A.carrier), IsDGIdeal A I ∧ 1 ∉ I ∧ x ∈ I ∧ A.d x ≠ 0 := by
  refine ⟨_, TwoSidedIdeal.ker constantTerm.toAlgHom, FurtherTheory.KoszulAlgebra.eps ℚ _,
    isDGIdeal_ker _, fun h => ?_, ?_, fun h => ?_⟩
  · rw [TwoSidedIdeal.mem_ker, map_one] at h
    exact one_ne_zero (α := ℚ) h
  · exact (TwoSidedIdeal.mem_ker _).2 (map_zero (Polynomial.aeval (R := ℚ) (0 : ℚ)))
  · rw [FurtherTheory.KoszulAlgebra.d_eps] at h
    exact Polynomial.X_ne_zero (R := ℚ) (congrArg TrivSqZeroExt.fst h)

/-- The Laurent polynomials `ℚ[t, t⁻¹]` with `|t| = 1` and zero differential. -/
noncomputable abbrev laurent : DGAlgCat.{0} ℚ where
  carrier := AddMonoidAlgebra ℚ ℤ
  deg := AddMonoidAlgebra.grade ℚ
  d := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  d_mul _ _ := by simp

/-- The value at `t = -1`. -/
noncomputable def evalNegOne : AddMonoidAlgebra ℚ ℤ →ₐ[ℚ] ℚ :=
  AddMonoidAlgebra.lift ℚ ℚ ℤ ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (-1)))

/-- The functions vanishing at `t = -1` contain `1 + t` and not its component `1`. -/
theorem not_isDGIdeal_evalNegOne : ¬ IsDGIdeal laurent (TwoSidedIdeal.ker evalNegOne) := fun h => by
  let a : AddMonoidAlgebra ℚ ℤ := AddMonoidAlgebra.single 0 1
  let b : AddMonoidAlgebra ℚ ℤ := AddMonoidAlgebra.single 1 1
  have hab : a + b ∈ TwoSidedIdeal.ker evalNegOne := by
    rw [TwoSidedIdeal.mem_ker, map_add]
    rw [evalNegOne, AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single]
    simp
  have ha : a ∈ laurent.deg 0 := AddMonoidAlgebra.single_mem_grade _ _
  have hb : b ∈ laurent.deg 1 := AddMonoidAlgebra.single_mem_grade _ _
  have h1 := h.component_mem hab 0
  rw [decompose_add, DirectSum.add_apply, Submodule.coe_add, decompose_of_mem_same _ ha,
    decompose_of_mem_ne _ hb (one_ne_zero), add_zero, TwoSidedIdeal.mem_ker] at h1
  rw [evalNegOne, AddMonoidAlgebra.lift_single] at h1
  simp at h1

section quotient

variable {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k} {I : TwoSidedIdeal A.carrier}
  (h : IsDGIdeal A I)

/-- The quotient map is onto and kills exactly the ideal. -/
theorem quotientMap_surjective_and_kernel :
    Function.Surjective (quotientMap h).toAlgHom ∧
      ∀ x, (quotientMap h).toAlgHom x = 0 ↔ x ∈ I :=
  ⟨mk_surjective, fun _ => mk_eq_zero⟩

/-- The dg ideals are the kernels of the maps of dg algebras. -/
theorem isDGIdeal_iff_exists_ker (I : TwoSidedIdeal A.carrier) :
    IsDGIdeal A I ↔ ∃ (B : DGAlgCat.{u} k) (φ : A ⟶ B), I = TwoSidedIdeal.ker φ.toAlgHom := by
  refine ⟨fun h => ⟨_, quotientMap h, ?_⟩, ?_⟩
  · ext x
    exact ((quotientMap_surjective_and_kernel h).2 x).symm.trans (TwoSidedIdeal.mem_ker _).symm
  · rintro ⟨B, φ, rfl⟩
    exact isDGIdeal_ker φ

/-- A map of dg algebras that kills the ideal factors uniquely through the quotient. -/
theorem existsUnique_factor (φ : A ⟶ B) (hφ : ∀ x ∈ I, φ.toAlgHom x = 0) :
    ∃! ψ : quotient h ⟶ B, quotientMap h ≫ ψ = φ := by
  let f : I.ringCon.Quotient → B.carrier := fun q => Quotient.liftOn' q φ.toAlgHom
    fun x y hxy => sub_eq_zero.1
      ((map_sub _ _ _).symm.trans (hφ _ ((TwoSidedIdeal.rel_iff _ _ _).1 hxy)))
  let ψ : quotient h ⟶ B :=
    { toAlgHom :=
        { toFun := f
          map_one' := map_one φ.toAlgHom
          map_mul' := fun p q => by
            obtain ⟨x, rfl⟩ := mk_surjective p
            obtain ⟨y, rfl⟩ := mk_surjective q
            exact map_mul φ.toAlgHom x y
          map_zero' := map_zero φ.toAlgHom
          map_add' := fun p q => by
            obtain ⟨x, rfl⟩ := mk_surjective p
            obtain ⟨y, rfl⟩ := mk_surjective q
            exact map_add φ.toAlgHom x y
          commutes' := fun c => φ.toAlgHom.commutes c }
      map_mem := by
        rintro n _ ⟨x, hx, rfl⟩
        exact φ.map_mem hx
      map_d := fun q => by
        obtain ⟨x, rfl⟩ := mk_surjective q
        exact φ.map_d x }
  refine ⟨ψ, DGAlgCat.Hom.ext (AlgHom.ext fun _ => rfl), fun χ hχ => ?_⟩
  refine DGAlgCat.Hom.ext (AlgHom.ext fun q => ?_)
  obtain ⟨x, rfl⟩ := mk_surjective q
  exact congrArg (fun g : A ⟶ B => g.toAlgHom x) hχ

end quotient

/-- Dividing by the zero ideal loses nothing, and by the whole algebra leaves zero. -/
theorem quotient_extremes {k : Type v} [CommRing k] (A : DGAlgCat.{u} k) :
    Function.Injective (quotientMap (isDGIdeal_bot A)).toAlgHom ∧
      Subsingleton (quotient (isDGIdeal_top A)).carrier := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx =>
    (TwoSidedIdeal.mem_bot _).1 ((mk_eq_zero).1 hx), ⟨fun p q => ?_⟩⟩
  obtain ⟨x, rfl⟩ := mk_surjective p
  obtain ⟨y, rfl⟩ := mk_surjective q
  exact ((mk_eq_zero (I := ⊤)).2 trivial).trans ((mk_eq_zero (I := ⊤) (x := y)).2 trivial).symm

end DerivedGeometry.DGQuotientSanity
