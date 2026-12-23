import Canon.DerivedGeometry.PolynomialTheory
import Canon.Lemmas.DerivedGeometry.AnimatedDG.AlgebraPresheaves
import Canon.Lemmas.DerivedGeometry.Cotangent.SquareZeroPoints
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Tests of the categories of polynomial algebras and of free modules over them

* Pairs are the free modules of finite rank over polynomial algebras with the semilinear maps;
  sums are coproducts, and tensor powers of these modules are free.
* The functor that adds the zero module is fully faithful and adjoint on both sides to the functor
  that forgets the module.
* The differentials of a polynomial algebra represent its derivations, and maps act on them as on
  Kähler differentials; the points of an algebra with a module become those of the square-zero
  extension.
-/


namespace DerivedGeometry.PolynomialTheorySanity

open CategoryTheory MvPolynomial Opposite PolynomialModuleCat
open scoped TensorProduct

variable {k : Type} [CommRing k]

/-- The zero module maps to the line in one way only: a map of modules fixes the origin. -/
theorem moduleHom_from_zero (f g : (⟨⟨0⟩, 0⟩ : PolynomialModuleCat (ZMod 2)) ⟶ ⟨⟨0⟩, 1⟩) :
    f = g :=
  PolynomialModuleCat.hom_ext (MvPolynomial.algHom_ext fun i => i.elim0)
    (Matrix.ext fun i => i.elim0)

/-- A map out of the algebra in `n` variables is the same as an `n`-tuple of elements. -/
theorem algebraMap_bijective (R S : PolynomialAlgebraCat k) :
    Function.Bijective fun (f : R ⟶ S) (i : Fin R.arity) =>
      (show R.Ring →ₐ[k] S.Ring from f) (X i) :=
  ⟨fun _ _ h => MvPolynomial.algHom_ext fun i => congrFun h i,
    fun x => ⟨(aeval x : R.Ring →ₐ[k] S.Ring), funext fun i => aeval_X x i⟩⟩

/-- The ground ring, the algebra without variables, is initial. -/
theorem exists_initial : ∃ R : PolynomialAlgebraCat k, ∀ S, Nonempty (Unique (R ⟶ S)) :=
  ⟨⟨0⟩, fun _ => ⟨⟨⟨(aeval fun i => i.elim0 : MvPolynomial (Fin 0) k →ₐ[k] _)⟩,
    fun _ => MvPolynomial.algHom_ext fun i => i.elim0⟩⟩⟩

/-- The category is the full subcategory of Mathlib's commutative `k`-algebras on the algebras
isomorphic to a polynomial algebra in finitely many variables, the ground ring included. -/
theorem exists_fullyFaithful_commAlgCat :
    ∃ F : PolynomialAlgebraCat k ⥤ CommAlgCat.{0} k, F.Full ∧ F.Faithful ∧
      ∀ A : CommAlgCat.{0} k, (∃ R, Nonempty (F.obj R ≅ A)) ↔
        ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) k ≃ₐ[k] A) := by
  let F : PolynomialAlgebraCat k ⥤ CommAlgCat.{0} k :=
    { obj := fun R => CommAlgCat.of k R.Ring, map := fun f => CommAlgCat.ofHom f }
  refine ⟨F, ⟨fun g => ⟨g.hom, rfl⟩⟩, ⟨fun {_ _ f g} h => congrArg CommAlgCat.Hom.hom h⟩,
    fun A => ⟨?_, ?_⟩⟩
  · rintro ⟨R, ⟨e⟩⟩
    exact ⟨R.arity, ⟨CommAlgCat.algEquivOfIso e⟩⟩
  · rintro ⟨n, ⟨e⟩⟩
    exact ⟨⟨n⟩, ⟨CommAlgCat.isoMk e⟩⟩

/-- The polynomial algebras of the category are the symmetric algebras of the free modules of finite
rank: every such symmetric algebra is one, and each is the symmetric algebra of its variables. -/
theorem exists_symmetricAlgebra_equiv :
    (∀ (M : Type) [AddCommGroup M] [Module k M] [Module.Free k M] [Module.Finite k M],
      ∃ R : PolynomialAlgebraCat k, Nonempty (SymmetricAlgebra k M ≃ₐ[k] R.Ring)) ∧
    ∀ R : PolynomialAlgebraCat k,
      ∃ e : SymmetricAlgebra k (Fin R.arity → k) ≃ₐ[k] R.Ring,
        ∀ i, e (SymmetricAlgebra.ι k _ (Pi.single i 1)) = X i := by
  refine ⟨fun M _ _ _ _ => ?_, fun R => ⟨SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k _),
    fun i => ?_⟩⟩
  · let b := Module.Free.chooseBasis k M
    exact ⟨⟨Fintype.card (Module.Free.ChooseBasisIndex k M)⟩,
      ⟨(SymmetricAlgebra.equivMvPolynomial b).trans (renameEquiv k (Fintype.equivFin _))⟩⟩
  · rw [← Pi.basisFun_apply]
    exact SymmetricAlgebra.equivMvPolynomial_ι_apply _ i

/-- The two inclusions make the sum the coproduct of polynomial algebras. -/
theorem sum_universal (R S T : PolynomialAlgebraCat k) (f : R ⟶ T) (g : S ⟶ T) :
    ∃! h : R.sum S ⟶ T, R.inl S ≫ h = f ∧ R.inr S ≫ h = g := by
  let F : R.Ring →ₐ[k] T.Ring := f
  let G : S.Ring →ₐ[k] T.Ring := g
  refine ⟨(aeval (Fin.append (fun i => F (X i)) fun i => G (X i)) :
    (R.sum S).Ring →ₐ[k] T.Ring), ⟨?_, ?_⟩, fun h ⟨h₁, h₂⟩ => ?_⟩
  · refine MvPolynomial.algHom_ext fun i => ?_
    show (AlgHom.comp _ (rename _)) (X i) = F (X i)
    simp
  · refine MvPolynomial.algHom_ext fun i => ?_
    show (AlgHom.comp _ (rename _)) (X i) = G (X i)
    simp
  · refine MvPolynomial.algHom_ext fun i => ?_
    refine i.addCases (fun i => ?_) fun i => ?_
    · have : (AlgHom.comp (show (R.sum S).Ring →ₐ[k] T.Ring from h)
          (rename (Fin.castAdd S.arity))) (X i) = F (X i) :=
        congrArg (fun φ : R ⟶ T => (show R.Ring →ₐ[k] T.Ring from φ) (X i)) h₁
      simpa [F] using this
    · have : (AlgHom.comp (show (R.sum S).Ring →ₐ[k] T.Ring from h)
          (rename (Fin.natAdd R.arity))) (X i) = G (X i) :=
        congrArg (fun φ : S ⟶ T => (show S.Ring →ₐ[k] T.Ring from φ) (X i)) h₂
      simpa [G] using this

/-- Composition of pairs composes the semilinear maps: a basis vector goes to the image under
the second map of the coordinates, times the matrix of the second map. -/
theorem comp_matrix_apply {P Q R : PolynomialModuleCat k} (f : P ⟶ Q) (g : Q ⟶ R)
    (i : Fin P.rank) (j : Fin R.rank) :
    (f ≫ g).matrix i j = ∑ l, g.algebraMap (f.matrix i l) * g.matrix l j := by
  rw [PolynomialModuleCat.comp_matrix, Matrix.mul_apply]
  rfl

/-- The morphisms out of an object are the tuples of elements, one for each variable. -/
theorem hom_equiv (R S : PolynomialAlgebraCat k) :
    Nonempty ((R ⟶ S) ≃ (Fin R.arity → S.Ring)) :=
  ⟨Equiv.ofBijective _ (algebraMap_bijective R S)⟩

/-- A morphism of pairs is a tuple for the variables together with a matrix. -/
theorem moduleHom_equiv (P Q : PolynomialModuleCat k) :
    Nonempty ((P ⟶ Q) ≃
      (Fin P.algebra.arity → Q.algebra.Ring) × Matrix (Fin P.rank) (Fin Q.rank) Q.algebra.Ring) :=
  ⟨{  toFun := fun f => (fun i => f.algebraMap (X i), f.matrix)
      invFun := fun x => ⟨aeval x.1, x.2⟩
      left_inv := fun _ => PolynomialModuleCat.hom_ext
        (MvPolynomial.algHom_ext fun _ => aeval_X _ _) rfl
      right_inv := fun _ => Prod.ext (funext fun _ => aeval_X _ _) rfl }⟩

/-- The semilinear map of a morphism of pairs. -/
noncomputable def toSemilinear {P Q : PolynomialModuleCat k} (f : P ⟶ Q) :
    (Fin P.rank → P.algebra.Ring) →ₛₗ[f.algebraMap.toRingHom] (Fin Q.rank → Q.algebra.Ring) where
  toFun v := Matrix.vecMul (f.algebraMap ∘ v) f.matrix
  map_add' v w := by
    rw [← Matrix.add_vecMul]
    exact congrArg (Matrix.vecMul · _) (funext fun i => map_add f.algebraMap _ _)
  map_smul' a v := by
    rw [← Matrix.smul_vecMul]
    exact congrArg (Matrix.vecMul · _) (funext fun i => map_mul f.algebraMap _ _)

/-- Morphisms of pairs are maps of algebras with semilinear maps of the free modules, and they are
composed as such. -/
theorem exists_semilinearEquiv :
    ∃ e : ∀ P Q : PolynomialModuleCat k, (P ⟶ Q) ≃
        Σ f : P.algebra.Ring →ₐ[k] Q.algebra.Ring,
          (Fin P.rank → P.algebra.Ring) →ₛₗ[f.toRingHom] (Fin Q.rank → Q.algebra.Ring),
      (∀ P Q f, (e P Q f).1 = f.algebraMap) ∧ (∀ P v, (e P P (𝟙 P)).2 v = v) ∧
        ∀ P Q R (f : P ⟶ Q) (g : Q ⟶ R) v,
          (e P R (f ≫ g)).2 v = (e Q R g).2 ((e P Q f).2 v) := by
  classical
  refine ⟨fun P Q => Equiv.ofBijective (fun f => ⟨f.algebraMap, toSemilinear f⟩) ⟨fun f g h => ?_,
    fun x => ?_⟩, fun _ _ _ => rfl, fun P v => ?_, fun P Q R f g v => ?_⟩
  · obtain ⟨f, A⟩ := f
    obtain ⟨g, B⟩ := g
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
    change f = g at h₁
    subst h₁
    refine hom_ext rfl (Matrix.ext fun i j => ?_)
    have := congrFun (LinearMap.congr_fun (eq_of_heq h₂) (Pi.single i 1)) j
    have key : ∀ C : Matrix (Fin P.rank) (Fin Q.rank) Q.algebra.Ring,
        Matrix.vecMul (f ∘ (Pi.single i 1 : Fin P.rank → P.algebra.Ring)) C j = C i j := fun C => by
      rw [show (f ∘ (Pi.single i 1 : Fin P.rank → P.algebra.Ring)) = Pi.single i 1 from
        funext fun l => by
          by_cases hl : l = i
          · subst hl; simp
          · simp [Pi.single_eq_of_ne hl], Matrix.single_one_vecMul]
      rfl
    exact (key A).symm.trans (this.trans (key B))
  · obtain ⟨f, l⟩ := x
    refine ⟨⟨f, Matrix.of fun i => l (Pi.single i 1)⟩, ?_⟩
    refine Sigma.ext rfl (heq_of_eq (LinearMap.ext fun v => ?_))
    change Matrix.vecMul (f ∘ v) (Matrix.of fun i => l (Pi.single i 1)) = l v
    conv_rhs => rw [← Finset.univ_sum_single v, map_sum]
    funext j
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.sum_apply, Function.comp_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (Pi.single i (v i) : Fin P.rank → P.algebra.Ring) = v i • Pi.single i 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], LinearMap.map_smulₛₗ]
    rfl
  · change Matrix.vecMul (id ∘ v) 1 = v
    rw [Matrix.vecMul_one]
    rfl
  · change Matrix.vecMul ((g.algebraMap.comp f.algebraMap) ∘ v)
        (f.matrix.map g.algebraMap * g.matrix) =
      Matrix.vecMul (g.algebraMap ∘ Matrix.vecMul (f.algebraMap ∘ v) f.matrix) g.matrix
    rw [← Matrix.vecMul_vecMul]
    congr 1
    funext j
    simp [Matrix.vecMul, dotProduct]

/-- Every free module of finite rank over a polynomial algebra is the module of a pair. -/
theorem exists_pair_of_free (R : PolynomialAlgebraCat k) (N : Type) [AddCommGroup N]
    [Module R.Ring N] [Module.Free R.Ring N] [Module.Finite R.Ring N] :
    ∃ P : PolynomialModuleCat k, P.algebra = R ∧
      Nonempty (N ≃ₗ[R.Ring] (Fin P.rank → R.Ring)) := by
  rcases subsingleton_or_nontrivial R.Ring with h | h
  · have := Module.subsingleton R.Ring N
    exact ⟨⟨R, 0⟩, rfl, ⟨LinearEquiv.ofSubsingleton _ _⟩⟩
  · exact ⟨⟨R, Module.finrank R.Ring N⟩, rfl,
      ⟨(Module.finBasis R.Ring N).equivFun⟩⟩

/-- The tensor powers of the module of a pair are free, of the power of the rank. -/
theorem exists_tensorPower (P : PolynomialModuleCat k) (n : ℕ) :
    ∃ Q : PolynomialModuleCat k, Q.algebra = P.algebra ∧ Q.rank = P.rank ^ n ∧
      Nonempty ((⨂[P.algebra.Ring] _ : Fin n, (Fin P.rank → P.algebra.Ring)) ≃ₗ[P.algebra.Ring]
        (Fin Q.rank → P.algebra.Ring)) :=
  ⟨⟨P.algebra, P.rank ^ n⟩, rfl, rfl,
    ⟨((Basis.piTensorProduct fun _ : Fin n => Pi.basisFun P.algebra.Ring (Fin P.rank)).reindex
      finFunctionFinEquiv).equivFun⟩⟩

/-- The two inclusions make the sum the coproduct of pairs. -/
theorem moduleSum_universal (P Q T : PolynomialModuleCat k) (f : P ⟶ T) (g : Q ⟶ T) :
    ∃! h : P.sum Q ⟶ T, inl P Q ≫ h = f ∧ inr P Q ≫ h = g := by
  classical
  have hl (h : P.sum Q ⟶ T) : (inl P Q ≫ h).matrix = fun i j => h.matrix (Fin.castAdd Q.rank i) j := by
    refine Matrix.ext fun i j => ?_
    rw [comp_matrix, Matrix.mul_apply, Finset.sum_eq_single (Fin.castAdd Q.rank i)]
    · simp [inl]
    · intro l _ hl
      simp [inl, hl]
    · simp
  have hr (h : P.sum Q ⟶ T) : (inr P Q ≫ h).matrix = fun i j => h.matrix (Fin.natAdd P.rank i) j := by
    refine Matrix.ext fun i j => ?_
    rw [comp_matrix, Matrix.mul_apply, Finset.sum_eq_single (Fin.natAdd P.rank i)]
    · simp [inr]
    · intro l _ hl
      simp [inr, hl]
    · simp
  let φ : (P.sum Q).algebra.Ring →ₐ[k] T.algebra.Ring :=
    aeval (Fin.append (fun i => f.algebraMap (X i)) fun i => g.algebraMap (X i))
  let M : Fin (P.rank + Q.rank) → Fin T.rank → T.algebra.Ring :=
    Fin.addCases (motive := fun _ => Fin T.rank → T.algebra.Ring) f.matrix g.matrix
  have hf (i) : M (Fin.castAdd Q.rank i) = f.matrix i := Fin.addCases_left i
  have hg (i) : M (Fin.natAdd P.rank i) = g.matrix i := Fin.addCases_right i
  refine ⟨⟨φ, M⟩, ⟨?_, ?_⟩, fun h ⟨h₁, h₂⟩ => ?_⟩
  · refine hom_ext (MvPolynomial.algHom_ext fun i => ?_) ((hl _).trans (Matrix.ext fun i j => ?_))
    · change φ (rename (Fin.castAdd Q.algebra.arity) (X i)) = _
      simp [φ]
    · exact congrFun (hf i) j
  · refine hom_ext (MvPolynomial.algHom_ext fun i => ?_) ((hr _).trans (Matrix.ext fun i j => ?_))
    · change φ (rename (Fin.natAdd P.algebra.arity) (X i)) = _
      simp [φ]
    · exact congrFun (hg i) j
  · refine hom_ext (MvPolynomial.algHom_ext fun i => ?_) (Matrix.ext fun i j => ?_)
    · refine i.addCases (fun i => ?_) fun i => ?_
      · have := congrArg (fun m : P ⟶ T => m.algebraMap (X i)) h₁
        change h.algebraMap (rename (Fin.castAdd Q.algebra.arity) (X i)) = _ at this
        simpa [φ] using this
      · have := congrArg (fun m : Q ⟶ T => m.algebraMap (X i)) h₂
        change h.algebraMap (rename (Fin.natAdd P.algebra.arity) (X i)) = _ at this
        simpa [φ] using this
    · refine i.addCases (fun i => ?_) fun i => ?_
      · exact (congrFun (congrFun ((hl h).symm.trans (congrArg Hom.matrix h₁)) i) j).trans
          (congrFun (hf i) j).symm
      · exact (congrFun (congrFun ((hr h).symm.trans (congrArg Hom.matrix h₂)) i) j).trans
          (congrFun (hg i) j).symm

/-- The functor that forgets the module of a pair. -/
def forgetModule : PolynomialModuleCat k ⥤ PolynomialAlgebraCat k where
  obj P := P.algebra
  map f := f.algebraMap

/-- The functor that adds the zero module is a section of the functor that forgets the module,
and it is adjoint to it on both sides. -/
theorem exists_forget_adjunctions :
    ∃ F : PolynomialModuleCat k ⥤ PolynomialAlgebraCat k, (∀ P, F.obj P = P.algebra) ∧
      zeroModule k ⋙ F = 𝟭 _ ∧ Nonempty (zeroModule k ⊣ F) ∧ Nonempty (F ⊣ zeroModule k) :=
  ⟨forgetModule, fun _ => rfl, rfl,
    ⟨Adjunction.mkOfHomEquiv
      { homEquiv := fun _ _ =>
          { toFun := fun f => f.algebraMap
            invFun := fun f => ⟨f, fun i => i.elim0⟩
            left_inv := fun _ => hom_ext rfl (Matrix.ext fun i => i.elim0)
            right_inv := fun _ => rfl }
        homEquiv_naturality_left_symm := fun _ _ => hom_ext rfl (Matrix.ext fun i => i.elim0)
        homEquiv_naturality_right := fun _ _ => rfl }⟩,
    ⟨Adjunction.mkOfHomEquiv
      { homEquiv := fun _ _ =>
          { toFun := fun f => ⟨f, fun _ i => i.elim0⟩
            invFun := fun f => f.algebraMap
            left_inv := fun _ => rfl
            right_inv := fun _ => hom_ext rfl (Matrix.ext fun _ i => i.elim0) }
        homEquiv_naturality_left_symm := fun _ _ => rfl
        homEquiv_naturality_right := fun _ _ => hom_ext rfl (Matrix.ext fun _ i => i.elim0) }⟩⟩

/-- Maps between pairs with zero module are the maps of the algebras. -/
theorem zeroModule_fullyFaithful : Nonempty (zeroModule k).FullyFaithful :=
  ⟨{ preimage := fun f => f.algebraMap
     map_preimage := fun _ => hom_ext rfl (Matrix.ext fun i => i.elim0)
     preimage_map := fun _ => rfl }⟩

/-- The map `x ↦ y²` of algebras in one variable sends `dx` to `2y dy`. -/
theorem differentials_map_square :
    ((differentials k).map (X := ⟨1⟩) (Y := ⟨1⟩)
      (aeval fun _ => X 0 ^ 2 : MvPolynomial (Fin 1) k →ₐ[k] MvPolynomial (Fin 1) k)).matrix
        (0 : Fin 1) (0 : Fin 1) = 2 * X (0 : Fin 1) := by
  change pderiv (0 : Fin 1) ((aeval fun _ => (X 0 : MvPolynomial (Fin 1) k) ^ 2)
    (X (0 : Fin 1))) = 2 * (X 0 : MvPolynomial (Fin 1) k)
  simp

/-- Derivations of a polynomial algebra are the linear maps out of its module of differentials:
the value at a variable is that at its differential. -/
theorem exists_derivation_equiv (R : PolynomialAlgebraCat k) (N : Type) [AddCommGroup N]
    [Module k N] [Module R.Ring N] [IsScalarTower k R.Ring N] :
    ∃ e : Derivation k R.Ring N ≃
        ((Fin ((differentials k).obj R).rank → R.Ring) →ₗ[R.Ring] N),
      ∀ D (i : Fin R.arity), e D (Pi.single i 1) = D (X i) :=
  ⟨(mkDerivationEquiv k).symm.toEquiv.trans
      ((Pi.basisFun R.Ring (Fin R.arity)).constr R.Ring).toEquiv, fun D i => by
    classical
    refine (congrArg _ (Pi.basisFun_apply R.Ring _ i).symm).trans
      (((Pi.basisFun R.Ring (Fin R.arity)).constr_basis R.Ring _ i).trans ?_)
    rfl⟩

/-- A map of polynomial algebras acts on the differentials as on Mathlib's module of Kähler
differentials. -/
theorem differentials_map_eq_kaehler {R S : PolynomialAlgebraCat k} (f : R.Ring →ₐ[k] S.Ring)
    (i : Fin R.arity) (j : Fin S.arity) :
    ((differentials k).map (X := R) (Y := S) f).matrix i j =
      (KaehlerDifferential.mvPolynomialBasis k (Fin S.arity)).repr
        (KaehlerDifferential.D k S.Ring (f (X i))) j := by
  rw [KaehlerDifferential.mvPolynomialBasis_repr_apply]
  rfl

section points

variable (A : Type) [CommRing A] [Algebra k A]

/-- The points of an algebra on the algebra in `n` variables are its `n`-tuples. -/
theorem algebraPoints_equiv (R : PolynomialAlgebraCat k) :
    Nonempty ((PolynomialAlgebraCat.points A).obj (Opposite.op R) ≃ (Fin R.arity → A)) :=
  ⟨{  toFun := fun (φ : R.Ring →ₐ[k] A) i => φ (X i)
      invFun := fun x => (aeval x : R.Ring →ₐ[k] A)
      left_inv := fun _ => MvPolynomial.algHom_ext fun _ => aeval_X _ _
      right_inv := fun _ => funext fun _ => aeval_X _ _ }⟩

/-- A map of polynomial algebras substitutes: `x ↦ y²` sends the point `a` to `a²`. -/
theorem algebraPoints_square (φ : MvPolynomial (Fin 1) k →ₐ[k] A) :
    (show MvPolynomial (Fin 1) k →ₐ[k] A from
      (PolynomialAlgebraCat.points A).map
        (Quiver.Hom.op (show (⟨1⟩ : PolynomialAlgebraCat k) ⟶ ⟨1⟩ from
          (aeval fun _ => X 0 ^ 2 : MvPolynomial (Fin 1) k →ₐ[k] MvPolynomial (Fin 1) k))) φ)
        (X 0) = φ (X 0) ^ 2 := by
  change φ ((aeval fun _ => X 0 ^ 2 : MvPolynomial (Fin 1) k →ₐ[k] MvPolynomial (Fin 1) k)
    (X 0)) = _
  simp

/-- Commutative algebras are the presheaves of sets on the category that take the algebra without
variables to a point and sums to products: the functor of points is fully faithful with this
image. -/
theorem exists_points_fullyFaithful :
    ∃ F : CommAlgCat.{0} k ⥤ (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type,
      (∀ B, F.obj B = PolynomialAlgebraCat.points B) ∧ F.Full ∧ F.Faithful ∧
        ∀ G : (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type, F.essImage G ↔
          Nonempty (Unique (G.obj (op ⟨0⟩))) ∧ ∀ R S : PolynomialAlgebraCat k,
            Function.Bijective fun x : G.obj (op (R.sum S)) =>
              (G.map (R.inl S).op x, G.map (R.inr S).op x) := by
  refine ⟨AlgebraPresheaf.points k, fun _ => rfl, inferInstance, inferInstance, fun G =>
    ⟨?_, fun hG => AlgebraPresheaf.exists_points_iso hG⟩⟩
  rintro ⟨B, ⟨e⟩⟩
  obtain ⟨⟨h₀⟩, h⟩ := AlgebraPresheaf.isProductPreserving_points B
  let ε (R : PolynomialAlgebraCat k) := (e.app (op R)).toEquiv
  refine ⟨⟨(ε ⟨0⟩).symm.unique⟩, fun R S => ?_⟩
  convert ((ε R).bijective.prodMap (ε S).bijective).comp ((h R S).comp (ε _).symm.bijective) using 1
  funext x
  obtain ⟨y, rfl⟩ := (ε _).surjective x
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  exact Prod.ext (NatTrans.naturality_apply e.hom _ _).symm (NatTrans.naturality_apply e.hom _ _).symm

variable (M : Type) [AddCommGroup M] [Module A M]

/-- The points of an algebra and a module on a pair are tuples of scalars and tuples of
vectors. -/
theorem modulePoints_equiv (P : PolynomialModuleCat k) :
    Nonempty ((PolynomialModuleCat.points A M).obj (Opposite.op P) ≃
      (Fin P.algebra.arity → A) × (Fin P.rank → M)) :=
  ⟨{  toFun := fun (x : (P.algebra.Ring →ₐ[k] A) × (Fin P.rank → M)) =>
        (fun i => x.1 (X i), x.2)
      invFun := fun x => ((aeval x.1 : P.algebra.Ring →ₐ[k] A), x.2)
      left_inv := fun _ => Prod.ext (MvPolynomial.algHom_ext fun _ => aeval_X _ _) rfl
      right_inv := fun _ => Prod.ext (funext fun _ => aeval_X _ _) rfl }⟩

/-- The pair map `x ↦ y²`, `e ↦ y e'` sends the point `(a, m)` to `(a², a • m)`. -/
theorem modulePoints_semilinear (φ : MvPolynomial (Fin 1) k →ₐ[k] A) (m : M) :
    ((show (MvPolynomial (Fin 1) k →ₐ[k] A) × (Fin 1 → M) from
      (PolynomialModuleCat.points A M).map
        (Quiver.Hom.op (show (⟨⟨1⟩, 1⟩ : PolynomialModuleCat k) ⟶ ⟨⟨1⟩, 1⟩ from
          ⟨aeval fun _ => X 0 ^ 2, Matrix.of fun _ _ => X 0⟩)) (φ, fun _ => m)).2 0) =
      φ (X 0) • m := by
  change (∑ j : Fin 1, φ (X 0) • m) = _
  simp

/-- The points of an algebra with a module on the pairs with zero module are the points of the
algebra. -/
theorem nonempty_zeroModule_points_iso :
    Nonempty ((zeroModule k).op ⋙ points A M ≅ PolynomialAlgebraCat.points A) :=
  ⟨zeroModulePointsIso⟩

/-- The points of an algebra with a module on the algebras with their differentials are the points
of the trivial square-zero extension. -/
theorem nonempty_differentials_points_iso [Module k M] [IsScalarTower k A M] [Module Aᵐᵒᵖ M]
    [IsCentralScalar A M] :
    Nonempty ((differentials k).op ⋙ points A M ≅
      PolynomialAlgebraCat.points (TrivSqZeroExt A M)) :=
  ⟨differentialsPointsIso⟩

end points

end DerivedGeometry.PolynomialTheorySanity
