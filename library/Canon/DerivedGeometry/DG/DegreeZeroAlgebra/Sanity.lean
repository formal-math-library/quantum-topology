import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.PolynomialForms.Sanity
import Canon.Lemmas.DerivedGeometry.DGExamples.PolynomialTensor
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulDiscrete
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for algebras in degree zero

Commutative algebras form a full subcategory of the commutative dg algebras: those without elements
of other degrees, so the forms on the line are not among them.  The homology gives back the algebra,
and a map from a connective dg algebra to an algebra is a map from its homology of degree zero.  The
ground ring gives back the ground algebra.  The variables of a polynomial algebra are semifree
generators in degree zero, so a map out of it is a tuple of cycles, while a product of two fields is
not semifree.
-/

namespace DerivedGeometry.DegreeZeroAlgebraSanity

universe u

open CategoryTheory CommDGAlgCat Opposite Simplicial

variable (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]

/-- Commutative algebras, with their maps, are the dg algebras that sit in degree zero. -/
theorem exists_functor :
    ∃ F : CommAlgCat.{u} k ⥤ CommDGAlgCat.{u} k, (∀ A, F.obj A = ofAlgebra k A) ∧
      F.Full ∧ F.Faithful ∧ ∀ R, F.essImage R ↔ ∀ n ≠ 0, R.obj.deg n = ⊥ := by
  let F : CommAlgCat.{u} k ⥤ CommDGAlgCat.{u} k :=
    { obj := fun A => ofAlgebra k A
      map := fun f => ofAlgebraMap f.hom }
  refine ⟨F, fun _ => rfl, ⟨fun f => ⟨CommAlgCat.ofHom f.hom.toAlgHom, rfl⟩⟩,
    ⟨fun h => CommAlgCat.hom_ext (congrArg (fun f => f.hom.toAlgHom) h)⟩,
    fun R => ⟨?_, fun hR => ?_⟩⟩
  · rintro ⟨A, ⟨e⟩⟩ n hn
    refine eq_bot_iff.2 fun x hx => ?_
    have h : e.hom.hom.toAlgHom (e.inv.hom.toAlgHom x) = x :=
      congrArg (fun f : R ⟶ R => f.hom.toAlgHom x) e.inv_hom_id
    rw [Submodule.mem_bot, ← h, show e.inv.hom.toAlgHom x = 0 from
      eq_zero_of_mem_degreeZeroDeg hn (e.inv.hom.map_mem hx), map_zero]
  · have h0 (x : R.obj.carrier) : x ∈ R.obj.deg 0 := by
      induction x using DirectSum.Decomposition.inductionOn R.obj.deg with
      | zero => exact zero_mem _
      | add x y hx hy => exact add_mem hx hy
      | @homogeneous n x =>
        rcases eq_or_ne n 0 with rfl | hn
        · exact x.2
        · exact (show x.1 = 0 by simpa [hR n hn] using x.2) ▸ zero_mem _
    let : CommRing R.obj.carrier :=
      { (inferInstance : Ring R.obj.carrier) with
        mul_comm := fun x y => by simpa using R.property (h0 x) (h0 y) }
    have hd (x : R.obj.carrier) : R.obj.d x = 0 := by
      simpa [hR] using R.obj.d_mem (h0 x)
    have hz {n : ℤ} (hn : n ≠ 0) {x : R.obj.carrier} (hx : x ∈ R.obj.deg n) : x = 0 := by
      simpa [hR n hn] using hx
    refine ⟨CommAlgCat.of k R.obj.carrier, ⟨⟨ObjectProperty.homMk
      { toAlgHom := AlgHom.id k R.obj.carrier
        map_mem := fun {n x} hx => ?_
        map_d := fun x => (hd x).symm },
      ObjectProperty.homMk
      { toAlgHom := AlgHom.id k R.obj.carrier
        map_mem := fun {n x} hx => ?_
        map_d := hd }, rfl, rfl⟩⟩⟩ <;> rcases eq_or_ne n 0 with rfl | hn
    · exact h0 x
    · exact (eq_zero_of_mem_degreeZeroDeg hn hx : x = 0) ▸ zero_mem _
    · exact mem_degreeZeroDeg_zero _
    · exact hz hn hx ▸ zero_mem _

/-- The polynomial forms on the line do not come from an algebra. -/
theorem isEmpty_iso_polynomialForms [Nontrivial k] :
    IsEmpty ((polynomialForms k).obj (op ⦋1⦌) ≅ ofAlgebra k A) := by
  obtain ⟨F, hF, -, -, h⟩ := exists_functor k
  refine ⟨fun e => PolynomialFormsSanity.dt_ne_zero k (0 : Fin 1) ?_⟩
  have := (h _).1 ⟨CommAlgCat.of k A, ⟨eqToIso (hF _) ≪≫ e.symm⟩⟩ (-1) (by decide)
  exact (Submodule.eq_bot_iff _).1 this _ (PolynomialFormsSanity.dt_mem_deg k 0)

/-- The homology of degree zero gives back the algebra. -/
theorem nonempty_equiv_zeroHomology : Nonempty (A ≃ₐ[k] (ofAlgebra k A).zeroHomology) := by
  let c : A →ₐ[k] zeroCycles (ofAlgebra k A) :=
    (AlgHom.id k A).codRestrict _ fun a => ⟨mem_degreeZeroDeg_zero a, rfl⟩
  refine ⟨AlgEquiv.ofBijective ((toZeroHomology (ofAlgebra k A)).comp c) ⟨?_, fun z => ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨y, -, hy⟩ := Ideal.Quotient.eq_zero_iff_mem.1 ha
    exact hy.symm
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨z.1, rfl⟩

/-- There is no other homology. -/
theorem homologyVanishes {n : ℤ} (hn : n ≠ 0) :
    (DGModule.self (ofAlgebra k A).obj).HomologyVanishes n := fun x hx => by
  obtain rfl : x = 0 :=
    eq_zero_of_mem_degreeZeroDeg (k := k) (A := A) hn hx.1
  exact zero_mem _

/-- The maps from a connective dg algebra to an algebra are the algebra maps from its homology of
degree zero. -/
theorem exists_equiv_hom {R : CommDGAlgCat.{u} k} (hR : ∀ n < 0, R.obj.deg n = ⊥) :
    ∃ e : (R ⟶ ofAlgebra k A) ≃ (R.zeroHomology →ₐ[k] A),
      ∀ f (z : zeroCycles R), e f (toZeroHomology R z) = f.hom.toAlgHom z.1 := by
  have hX : ∀ n < 0, ∀ x ∈ R.obj.deg n, x = 0 := fun n hn x hx => by simpa [hR n hn] using hx
  refine ⟨Equiv.ofBijective (fun f => Ideal.Quotient.liftₐ (zeroBoundaries R)
    (f.hom.toAlgHom.comp (zeroCycles R).val) fun z ⟨y, _, e⟩ =>
      (congrArg f.hom.toAlgHom e.symm).trans (f.hom.map_d y)) ⟨fun f g h => ?_, fun g =>
    ⟨toHomologyAlgebra hX ≫ ofAlgebraMap g, Ideal.Quotient.algHom_ext k <| AlgHom.ext fun z =>
      congrArg (fun z => g (toZeroHomology R z)) (zeroPartHom_cycle hX z)⟩⟩, fun _ _ => rfl⟩
  refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => ?_))
  induction x using DirectSum.Decomposition.inductionOn R.obj.deg with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | @homogeneous n x =>
    rcases eq_or_ne n 0 with rfl | hn
    · exact DFunLike.congr_fun h
        (toZeroHomology R ⟨x.1, x.2, by simpa [hR] using R.obj.d_mem x.2⟩)
    · exact (eq_zero_of_mem_degreeZeroDeg hn (f.hom.map_mem x.2)).trans
        (eq_zero_of_mem_degreeZeroDeg hn (g.hom.map_mem x.2)).symm

/-- For `A = k` this is the ground algebra. -/
theorem ofAlgebra_self : ofAlgebra k k = groundAlgebra k := rfl

/-- The functions on affine `n`-space are the polynomials in `n` variables, with their
multiplication. -/
theorem polynomialDGAlgebra_carrier (n : ℕ) :
    Nonempty ((polynomialDGAlgebra k n).1.obj.carrier ≃ₐ[k] MvPolynomial (Fin n) k) :=
  ⟨AlgEquiv.refl⟩

/-- The functions on affine `0`-space are the ground algebra. -/
theorem polynomialDGAlgebra_zero :
    Nonempty ((polynomialDGAlgebra k 0).1 ≅ groundAlgebra k) := by
  let e := MvPolynomial.isEmptyAlgEquiv k (Fin 0)
  exact ⟨⟨ofAlgebraMap e.toAlgHom, ofAlgebraMap e.symm.toAlgHom,
    ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext e.symm_apply_apply)),
    ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext e.apply_symm_apply))⟩⟩

/-- The maps from the functions on affine `n`-space to a dg algebra are the `n`-tuples of its cycles
of degree zero: the values of the variables. -/
theorem exists_equiv_polynomialDGAlgebra_hom (n : ℕ) (R : CommDGAlgCat.{u} k) :
    ∃ e : ((polynomialDGAlgebra k n).1 ⟶ R) ≃ (Fin n → zeroCycles R),
      ∀ f i, (e f i).1 = f.hom.toAlgHom (MvPolynomial.X i : MvPolynomial (Fin n) k) :=
  ⟨{ toFun := fun f i => ⟨_, mem_zeroCycles_of_hom f (MvPolynomial.X i : MvPolynomial (Fin n) k)⟩
     invFun := DGExamples.polynomialDesc
     left_inv := fun _ => DGExamples.polynomial_hom_ext fun i => DGExamples.polynomialDesc_X _ i
     right_inv := fun _ => funext fun i => Subtype.ext (DGExamples.polynomialDesc_X _ i) },
    fun _ _ => rfl⟩

/-- A product of two copies of `ℚ` in degree zero is not semifree. -/
theorem not_isSemifree_pair : ¬ IsSemifree (ofAlgebra ℚ (ℚ × ℚ)) := by
  classical
  rintro ⟨ι, _, x, deg, hx, -, b, hb⟩
  have : Finite {e : ι →₀ ℕ // ∀ i, Odd (deg i) → e i ≤ 1} :=
    Module.Finite.finite_basis (R := ℚ) (M := ℚ × ℚ) b
  have hcard := Module.finrank_eq_nat_card_basis b
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · have h1 : Nat.card {e : ι →₀ ℕ // ∀ i, Odd (deg i) → e i ≤ 1} = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨⟨0, fun i => by simp⟩⟩⟩
    rw [h1] at hcard
    change Module.finrank ℚ (ℚ × ℚ) = 1 at hcard
    simp at hcard
  · have hd : deg i = 0 := by
      by_contra hne
      refine b.ne_zero ⟨Finsupp.single i 1, fun j _ => by
        rw [Finsupp.single_apply]; split <;> omega⟩ ?_
      rw [hb]
      have h0 : x i = 0 :=
        eq_zero_of_mem_degreeZeroDeg (by exact_mod_cast hne) (hx i)
      simp [orderedMonomial, h0]
    have hmem : ∀ n : ℕ, ∀ j, Odd (deg j) → Finsupp.single i n j ≤ 1 := fun n j hj => by
      rcases eq_or_ne i j with rfl | hij
      · simp [hd] at hj
      · simp [Finsupp.single_eq_of_ne hij.symm]
    have : Finite ℕ := Finite.of_injective (fun n => (⟨_, hmem n⟩ :
      {e : ι →₀ ℕ // ∀ i, Odd (deg i) → e i ≤ 1})) fun n m h =>
        Finsupp.single_injective i (congrArg Subtype.val h)
    exact not_finite ℕ

end DerivedGeometry.DegreeZeroAlgebraSanity
