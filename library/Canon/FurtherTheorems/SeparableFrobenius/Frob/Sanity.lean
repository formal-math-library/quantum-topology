/-
Tests for the bicategory of separable symmetric Frobenius algebras and compatible Morita contexts.
-/
import Canon.Frobenius.NondegenerateTrace
import Canon.Frobenius.Witnesses.Examples
import Canon.Lemmas.Frobenius.ClassicallySeparable
import Canon.Lemmas.Frobenius.GroundRing
import Canon.Lemmas.Frobenius.SeparableCenter
import Canon.Lemmas.Frobenius.SeparableFinite
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.ContextIso
import Canon.Lemmas.Morita.MatrixContext
import Canon.Lemmas.Morita.ScalarContext
import Canon.FurtherTheorems.SeparableFrobenius.Frob

namespace FurtherTheorems.SeparableFrobenius.FrobSanity

open CategoryTheory Bicategory Morita

open scoped TensorProduct

/-- No object of `Frob` has the dual numbers as its algebra: they carry a symmetric Frobenius
algebra, but they are not separable. -/
theorem ne_dualNumber (X : Frob ℚ) : X.A ≠ Alg2.of ℚ (DualNumber ℚ) := fun h =>
  Frobenius.DualNumberWitness.not_isSeparableAlgebra_dualNumber (h ▸ X.separable)

/-- The objects of `Frob` are the fully dualizable algebras with a nondegenerate symmetric trace:
a linear form `l` on an algebra `A` is the form of an object if and only if `A` is separable and
finitely generated projective, `l (x * y) = l (y * x)`, and `x ↦ l (x * ·)` is a bijection from `A`
to its dual. -/
theorem exists_algEquiv_iff (k A : Type) [CommRing k] [Ring A] [Algebra k A] (l : A →ₗ[k] k) :
    (∃ (X : Frob k) (φ : X.A.carrier ≃ₐ[k] A), X.form = l ∘ₗ φ.toLinearMap) ↔
      Frobenius.IsFullyDualizable k A ∧ (∀ x y : A, l (x * y) = l (y * x)) ∧
        Function.Bijective ((LinearMap.mul k A).compr₂ l) := by
  constructor
  · rintro ⟨X, φ, h⟩
    have hl (x : X.A.carrier) : l (φ x) = X.form x := by rw [h]; rfl
    have hX := X.frobenius.frobenius.snakeRelations
    have := hX.projective
    have := hX.finite
    refine ⟨⟨X.separable.of_algEquiv φ, .of_equiv φ.toLinearEquiv, .equiv φ.toLinearEquiv⟩,
      fun x y => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := φ.surjective x
      obtain ⟨y, rfl⟩ := φ.surjective y
      rw [← map_mul, ← map_mul, hl, hl, X.frobenius.symmetric]
    · have hb := φ.toLinearEquiv.dualMap.symm.bijective.comp
        (hX.bijective.comp φ.symm.bijective)
      convert hb using 1
      ext x y
      obtain ⟨x, rfl⟩ := φ.surjective x
      obtain ⟨y, rfl⟩ := φ.surjective y
      simp [h]
  · rintro ⟨hA, hs, hb⟩
    have := hA.projective
    have := hA.finite
    obtain ⟨e, he⟩ := Frobenius.exists_snakeRelations hb
    exact ⟨⟨⟨Alg2.of k A, e, l, hA.separable, Frobenius.isFrobeniusTriple_of_snakeRelations he,
      hs⟩⟩, AlgEquiv.refl, rfl⟩

/-- A Frobenius form has to be symmetric: no object of `Frob` has the `2 × 2` matrices as its
algebra and `x ↦ tr (d x)` with `d = !![1, 1; 0, 1]` as its form, which is a Frobenius form on a
separable algebra. -/
theorem not_exists_shear (k : Type) [CommRing k] [Nontrivial k] :
    Frobenius.IsSeparableAlgebra k (Matrix (Fin 2) (Fin 2) k) ∧
      (∃ e, Frobenius.IsFrobeniusTriple (Frobenius.MatrixWitness.twistedTrace
        (Frobenius.MatrixWitness.shear k : Matrix (Fin 2) (Fin 2) k)) e) ∧
      ¬ ∃ (X : Frob k) (φ : X.A.carrier ≃ₐ[k] Matrix (Fin 2) (Fin 2) k),
        X.form = Frobenius.MatrixWitness.twistedTrace
          (Frobenius.MatrixWitness.shear k : Matrix (Fin 2) (Fin 2) k) ∘ₗ φ.toLinearMap :=
  ⟨Frobenius.MatrixWitness.isSeparableAlgebra_matrix,
    ⟨_, Frobenius.MatrixWitness.isFrobeniusTriple_shear⟩, fun h =>
      Frobenius.MatrixWitness.twistedTrace_shear_not_symmetric
        ((exists_algEquiv_iff k _ _).1 h).2.1⟩

/-- The algebra of an object of `Frob` is finitely generated and projective, and its centre is
separable. -/
theorem isSeparableAlgebra_center (k : Type) [CommRing k] (X : Frob k) :
    Module.Finite k X.A.carrier ∧ Module.Projective k X.A.carrier ∧
      Frobenius.IsSeparableAlgebra k (Subalgebra.center k X.A.carrier) :=
  ⟨X.frobenius.frobenius.snakeRelations.finite, X.frobenius.frobenius.snakeRelations.projective,
    X.separable.center⟩

/-- Over a field, the algebra of an object of `Frob` is finite-dimensional and semisimple. -/
theorem isSemisimpleRing (k : Type) [Field k] (X : Frob k) :
    FiniteDimensional k X.A.carrier ∧ IsSemisimpleRing X.A.carrier :=
  ⟨X.separable.finite_of_projective, X.separable.isSemisimpleRing⟩

/-- Over a perfect field, every finite-dimensional semisimple algebra with a nondegenerate symmetric
trace is an object of `Frob`. -/
theorem exists_of_isSemisimpleRing (k A : Type) [Field k] [PerfectField k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] [IsSemisimpleRing A] (l : A →ₗ[k] k)
    (hl : Frobenius.IsNondegenerateTrace l) :
    ∃ (X : Frob k) (φ : X.A.carrier ≃ₐ[k] A), X.form = l ∘ₗ φ.toLinearMap :=
  (exists_algEquiv_iff k A l).2
    ⟨⟨.of_isSemisimpleRing_of_perfectField k A, inferInstance, inferInstance⟩,
      fun x y => by simpa [sub_eq_zero] using hl.map_commutator x y, hl.bijective⟩

/-- Over an algebraically closed field, the algebras of the objects of `Frob` are the
finite-dimensional semisimple algebras. -/
theorem exists_algEquiv_iff_isSemisimpleRing (k A : Type) [Field k] [IsAlgClosed k] [Ring A]
    [Algebra k A] : (∃ X : Frob k, Nonempty (X.A.carrier ≃ₐ[k] A)) ↔
      FiniteDimensional k A ∧ IsSemisimpleRing A := by
  constructor
  · rintro ⟨X, ⟨φ⟩⟩
    have := X.separable.of_algEquiv φ
    exact ⟨this.finite_of_projective, this.isSemisimpleRing⟩
  · rintro ⟨_, _⟩
    obtain ⟨n, d, -, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k A
    let l : (Π i, Matrix (Fin (d i)) (Fin (d i)) k) →ₗ[k] k :=
      ∑ i, Matrix.traceLinearMap _ k k ∘ₗ LinearMap.proj i
    have hl (x) : l x = ∑ i, (x i).trace := by simp [l]
    have hs : Frobenius.IsSeparableAlgebra k (Π i, Matrix (Fin (d i)) (Fin (d i)) k) :=
      .pi fun _ => Frobenius.MatrixWitness.isSeparableAlgebra_matrix
    have hi : Function.Injective ((LinearMap.mul k _).compr₂ l) := by
      refine (injective_iff_map_eq_zero _).2 fun x hx => funext fun i =>
        Matrix.ext_iff_trace_mul_right.2 fun y => ?_
      have h := LinearMap.congr_fun hx (Pi.single i y)
      simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', hl, LinearMap.zero_apply] at h
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at h
      simpa using h
    obtain ⟨X, φ, -⟩ := (exists_algEquiv_iff k _ l).2 ⟨⟨hs, inferInstance, inferInstance⟩,
      fun x y => by simp [hl, Matrix.trace_mul_comm (x _)],
      hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        Subspace.dual_finrank_eq.symm).1 hi⟩
    exact ⟨X, ⟨φ.trans e.symm⟩⟩

/-- The 1-morphisms of `Frob` are the Morita contexts that are compatible with the forms. -/
theorem exists_hom_iff (k : Type) [CommRing k] (X Y : Frob k) (f : Context X.A Y.A) :
    (∃ F : X ⟶ Y, F.obj.f = f) ↔ f.IsCompatible X.form Y.form := by
  refine ⟨by rintro ⟨F, rfl⟩; exact F.property.form, fun h => ?_⟩
  have h := FrobeniusTheories.isFrobeniusCompatible_of_isCompatible X.frobenius Y.frobenius h
  exact ⟨⟨FrobeniusTheories.homOfContext f h, h⟩, rfl⟩

/-- So `Frob` has the 1-morphisms of `Morita.Frob`. -/
theorem bijective_obj (k : Type) [CommRing k] (X Y : Frob k) :
    Function.Bijective fun F : X ⟶ Y => F.obj :=
  ⟨fun _ _ h => ObjectProperty.FullSubcategory.ext h, fun F => ⟨⟨F, F.compatible⟩, rfl⟩⟩

/-- A commutative ring and the matrices over it, two algebras that are in general not isomorphic,
are joined by a 1-morphism of `Frob`. -/
theorem exists_hom_matrix (k : Type) [CommRing k] (ι : Type) [Fintype ι] [DecidableEq ι]
    [Inhabited ι] : ∃ X Y : Frob k, X.A = Alg2.of k k ∧ Y.A = Alg2.of k (Matrix ι ι k) ∧
      Nonempty (X ⟶ Y) := by
  have h : (Context.matrix k ι).IsCompatible (((1 : kˣ) : k) • LinearMap.id)
      (Matrix.traceLinearMap ι k k) :=
    Context.isCompatible_of_pairing (fun x y => Matrix.trace_mul_comm x y)
      fun (w v : ι → k) => by
        show Matrix.trace (Matrix.vecMulVec w v) = (1 : k) • (v ⬝ᵥ w)
        rw [Matrix.trace_vecMulVec, one_smul, dotProduct_comm]
  let X : Frob k := ⟨⟨Alg2.of k k, _, _, Frobenius.isSeparableAlgebra_groundRing k,
    Frobenius.isSymmetricFrobeniusTriple_groundRing (1 : kˣ)⟩⟩
  let Y : Frob k := ⟨⟨Alg2.of k (Matrix ι ι k), _, _,
    Frobenius.MatrixWitness.isSeparableAlgebra_matrix,
    Frobenius.MatrixWitness.isSymmetricFrobeniusTriple_trace_copairing (k := k) (n := ι)⟩⟩
  obtain ⟨F, -⟩ := (exists_hom_iff k X Y (Context.matrix k ι)).2 h
  exact ⟨X, Y, rfl, rfl, ⟨F⟩⟩

/-- A 1-morphism between two forms on a field shows that they are equal. -/
theorem form_eq_of_hom (k : Type) [Field k] (X Y : Frob k) (hX : X.A = Alg2.of k k)
    (hY : Y.A = Alg2.of k k) (F : X ⟶ Y) : X.form 1 = Y.form 1 := by
  obtain ⟨⟨A, e, l, hs, hf⟩⟩ := X
  obtain ⟨⟨B, e', l', hs', hf'⟩⟩ := Y
  obtain rfl : A = Alg2.of k k := hX
  obtain rfl : B = Alg2.of k k := hY
  have : Nontrivial (Alg2.of k k).carrier := inferInstanceAs (Nontrivial k)
  obtain ⟨n, m, hnm⟩ := F.obj.f.exists_pairA_ne_zero
  have h₁ : l' (F.obj.f.pairB m n) = l (F.obj.f.pairA n m) := F.property.form.pairing m n
  rw [Context.pairB_eq_pairA (k := k) F.obj.f m n] at h₁
  have h₂ : ∀ (φ : k →ₗ[k] k) (x : k), φ x = x * φ 1 := fun φ x => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  exact mul_left_cancel₀ hnm ((h₂ l _).symm.trans (h₁.symm.trans (h₂ l' _)))

/-- The 2-morphisms of `Frob` are the isomorphisms of Morita contexts. -/
theorem bijective_hom (k : Type) [CommRing k] (X Y : Frob k) (F G : X ⟶ Y) :
    Function.Bijective fun a : F ⟶ G => (a.hom : F.obj.f ≅ G.obj.f) :=
  ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun a => ⟨ObjectProperty.homMk a, rfl⟩⟩

/-- Every 2-morphism of `Frob` is invertible. -/
theorem isIso_hom₂ (k : Type) [CommRing k] (X Y : Frob k) (F G : X ⟶ Y) (a : F ⟶ G) : IsIso a :=
  (ObjectProperty.isoMk _ (Frob.Hom.isoMk a.hom)).isIso_hom

/-- The bicategory `Frob` is a 2-groupoid: every 1-morphism has an inverse up to isomorphism. -/
theorem exists_inverse (k : Type) [CommRing k] (X Y : Frob k) (F : X ⟶ Y) :
    ∃ G : Y ⟶ X, Nonempty (F ≫ G ≅ 𝟙 X) ∧ Nonempty (G ≫ F ≅ 𝟙 Y) := by
  obtain ⟨G, hG⟩ := (exists_hom_iff k Y X F.obj.f.symm).2
    (F.property.form.symm X.frobenius.symmetric)
  obtain ⟨a, -⟩ := FrobeniusTheories.exists_secondIso_eq (c := F.obj.f.comp F.obj.f.symm)
    (c' := Context.refl X.A) F.obj.f.counit
  obtain ⟨b, -⟩ := FrobeniusTheories.exists_secondIso_eq (c := F.obj.f.symm.comp F.obj.f)
    (c' := Context.refl Y.A) F.obj.f.unit.symm
  rw [← hG] at a b
  exact ⟨G, ⟨ObjectProperty.isoMk _ (Frob.Hom.isoMk a)⟩,
    ⟨ObjectProperty.isoMk _ (Frob.Hom.isoMk b)⟩⟩

end FurtherTheorems.SeparableFrobenius.FrobSanity
