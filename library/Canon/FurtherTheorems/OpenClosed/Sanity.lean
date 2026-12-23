/-
Tests for the tensor products of open-closed TQFTs and of knowledgeable Frobenius objects.
-/
import Canon.FurtherTheorems.OpenClosed
import Canon.Bordism.OpenClosed.TQFT.Sanity
import Canon.Lemmas.FurtherTheorems.OpenClosed.WordTensor

/-!
# Tests for the tensor products of open-closed TQFTs and of knowledgeable Frobenius objects

The value at a sequence is a strict symmetric monoidal functor of the theory, and a cobordism is a
monoidal transformation between two such functors.  So the numbers that two linear theories give to
a closed cobordism are multiplied.  The theory of the two by two matrices has a square with a
sixteen-dimensional space of states on the interval and the value `4` on the disc, and exchanging
the two factors of the square is not the identity.

The open and the closed algebra are strict symmetric monoidal functors of the knowledgeable Frobenius
object to Mathlib's category of monoids, and `ι` is a monoidal transformation between them. The
product and the unit of the open object are the composites (2.10) and (2.11) of the source, and on
vector spaces the product, the coproduct, the counit, `ι` and `ι*` are the usual ones.
-/

noncomputable section

namespace FurtherTheorems.OpenClosed.Sanity

open CategoryTheory MonoidalCategory OpenClosedWord
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

universe v u

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]

section Theories

/-- The structure is that of the category of symmetric monoidal functors. -/
theorem symmetricCategory_eq : TQFT.symmetricCategory (V := V) = BraidedFunctor.symmetricCategory :=
  rfl

/-- The value at a sequence `w`, as a symmetric monoidal functor of the theory. -/
def evaluation (w : OpenClosedWord) : BraidedFunctor (OpenClosedTQFT V) V where
  toFunctor :=
    { obj := fun Z => Z.obj w
      map := fun α => α.hom.app w }
  braided :=
    { toMonoidal := Functor.CoreMonoidal.toMonoidal
        { εIso := Iso.refl _
          μIso := fun _ _ => Iso.refl _
          μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
          μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
          associativity := fun X Y Z => by
            change 𝟙 (X.obj w ⊗ Y.obj w) ▷ Z.obj w ≫ 𝟙 _ ≫ (α_ _ _ _).hom =
              (α_ _ _ _).hom ≫ X.obj w ◁ 𝟙 (Y.obj w ⊗ Z.obj w) ≫ 𝟙 _
            simp
          left_unitality := fun X => by
            change (λ_ (X.obj w)).hom = 𝟙 (𝟙_ V) ▷ X.obj w ≫ 𝟙 _ ≫ (λ_ (X.obj w)).hom
            simp
          right_unitality := fun X => by
            change (ρ_ (X.obj w)).hom = X.obj w ◁ 𝟙 (𝟙_ V) ≫ 𝟙 _ ≫ (ρ_ (X.obj w)).hom
            simp }
      braided := fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm }

/-- Products, constraints and symmetry of theories have the values that those of `V` have. -/
theorem isStrict_evaluation (w : OpenClosedWord) :
    Functor.Monoidal.IsStrict (evaluation (V := V) w).toFunctor :=
  ⟨⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

/-- The value at a sequence respects products also in a category of words, where the order of two
factors can be read off. -/
theorem exists_isStrict_obj (w : OpenClosedWord) :
    ∃ F : BraidedFunctor (OpenClosedTQFT WordTensor) WordTensor,
      Functor.Monoidal.IsStrict F.toFunctor ∧ ∀ Z, F.obj Z = Z.obj w :=
  ⟨evaluation w, isStrict_evaluation w, fun _ => rfl⟩

/-- The value of a cobordism is monoidal in the theory. -/
theorem exists_hom_evaluation {w w' : OpenClosedWord} (f : w ⟶ w') :
    ∃ α : evaluation (V := V) w ⟶ evaluation w', ∀ Z, α.hom.app Z = Z.map f :=
  ⟨{ hom :=
      { app := fun Z => Z.map f
        naturality := fun _ _ α => (α.hom.naturality f).symm }
     isMonoidal :=
      { unit := Category.id_comp _
        tensor := fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm } }, fun _ => rfl⟩

/-- The comparison of the value of the empty sequence with the unit, for a product of functors. -/
theorem tensorObj_η (F G : OpenClosedWord ⥤ V) [F.Monoidal] [G.Monoidal] :
    η (F ⊗ G) = (η F ⊗ₘ η G) ≫ (λ_ (𝟙_ V)).hom := by
  have h : ((λ_ (𝟙_ V)).inv ≫ (ε F ⊗ₘ ε G)) ≫ (η F ⊗ₘ η G) ≫ (λ_ (𝟙_ V)).hom = 𝟙 _ := by
    simp
  rw [← Functor.Monoidal.tensorObj_ε] at h
  exact (cancel_epi (ε (F ⊗ G))).1 ((Functor.Monoidal.ε_η (F ⊗ G)).trans h.symm)

/-- A product of theories multiplies the values of a closed cobordism. -/
theorem tensorObj_closed (Z Z' : OpenClosedTQFT V) (f : 𝟙_ OpenClosedWord ⟶ 𝟙_ OpenClosedWord) :
    ε (Z ⊗ Z').toFunctor ≫ (Z ⊗ Z').map f ≫ η (Z ⊗ Z').toFunctor = (λ_ (𝟙_ V)).inv ≫
      ((ε Z.toFunctor ≫ Z.map f ≫ η Z.toFunctor) ⊗ₘ
        (ε Z'.toFunctor ≫ Z'.map f ≫ η Z'.toFunctor)) ≫ (λ_ (𝟙_ V)).hom := by
  have h : ((λ_ (𝟙_ V)).inv ≫ (ε Z.toFunctor ⊗ₘ ε Z'.toFunctor)) ≫ (Z.map f ⊗ₘ Z'.map f) ≫
      (η Z.toFunctor ⊗ₘ η Z'.toFunctor) ≫ (λ_ (𝟙_ V)).hom = (λ_ (𝟙_ V)).inv ≫
      ((ε Z.toFunctor ≫ Z.map f ≫ η Z.toFunctor) ⊗ₘ
        (ε Z'.toFunctor ≫ Z'.map f ≫ η Z'.toFunctor)) ≫ (λ_ (𝟙_ V)).hom := by
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]
  rw [← Functor.Monoidal.tensorObj_ε, ← tensorObj_η] at h
  exact h

/-- The scalar that a linear theory gives to a closed cobordism. -/
def closedValue {k : Type u} [Field k] (Z : OpenClosedTQFT (ModuleCat.{u} k))
    (f : 𝟙_ OpenClosedWord ⟶ 𝟙_ OpenClosedWord) : k :=
  (ε Z.toFunctor ≫ Z.map f ≫ η Z.toFunctor).hom (1 : k)

/-- The scalars of closed cobordisms are multiplied. -/
theorem closedValue_tensorObj {k : Type u} [Field k] (Z Z' : OpenClosedTQFT (ModuleCat.{u} k))
    (f : 𝟙_ OpenClosedWord ⟶ 𝟙_ OpenClosedWord) :
    closedValue (Z ⊗ Z') f = closedValue Z f * closedValue Z' f := by
  rw [closedValue, tensorObj_closed]
  rfl

/-- Example: the square of the theory of the two by two matrices. -/
theorem exists_square_matrix_theory : ∃ Z : OpenClosedTQFT (ModuleCat.{0} ℂ),
    Module.finrank ℂ ((Z ⊗ Z).obj interval) = 16 ∧
    closedValue (Z ⊗ Z) (discHom ≫ capHom) = 1 ∧
    closedValue (Z ⊗ Z) (halfDiscHom ≫ halfDiscCapHom) = 4 ∧
    (β_ Z Z).hom ≠ 𝟙 (Z ⊗ Z) := by
  obtain ⟨Z, h1, h4, hs, hd, a, b, hab⟩ := OpenClosedTQFT.TQFTSanity.exists_matrix_theory
  refine ⟨Z, ?_, ?_, ?_, fun e => ?_⟩
  · change Module.finrank ℂ (Z.obj interval ⊗[ℂ] Z.obj interval) = 16
    rw [Module.finrank_tensorProduct, h4]
  · rw [closedValue_tensorObj]
    change closedValue Z _ = 1 at hs
    rw [hs, one_mul]
  · rw [closedValue_tensorObj]
    change closedValue Z _ = 2 at hd
    rw [hd]
    norm_num
  · have h : b ⊗ₜ[ℂ] a = a ⊗ₜ[ℂ] b :=
      congrArg (fun α : Z ⊗ Z ⟶ Z ⊗ Z => (α.hom.app interval).hom (a ⊗ₜ[ℂ] b)) e
    exact hab (by rw [h])

end Theories

section Algebras

open MonObj ComonObj

/-- The open algebra, as a symmetric monoidal functor of the knowledgeable Frobenius object. -/
def openAlgebra : BraidedFunctor (KnowledgeableFrobenius V) (Mon V) where
  toFunctor :=
    { obj := fun P => ⟨P.A⟩
      map := fun φ => ⟨φ.homA⟩ }
  braided :=
    { toMonoidal := Functor.CoreMonoidal.toMonoidal
        { εIso := Iso.refl _
          μIso := fun _ _ => Iso.refl _
          μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
          μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
          associativity := fun P Q R => Mon.Hom.ext' (by
            change 𝟙 (P.A ⊗ Q.A) ▷ R.A ≫ 𝟙 _ ≫ (α_ _ _ _).hom =
              (α_ _ _ _).hom ≫ P.A ◁ 𝟙 (Q.A ⊗ R.A) ≫ 𝟙 _
            simp)
          left_unitality := fun P => Mon.Hom.ext' (by
            change (λ_ P.A).hom = 𝟙 (𝟙_ V) ▷ P.A ≫ 𝟙 _ ≫ (λ_ P.A).hom
            simp)
          right_unitality := fun P => Mon.Hom.ext' (by
            change (ρ_ P.A).hom = P.A ◁ 𝟙 (𝟙_ V) ≫ 𝟙 _ ≫ (ρ_ P.A).hom
            simp) }
      braided := fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm }

/-- The closed algebra, as a symmetric monoidal functor of the knowledgeable Frobenius object. -/
def closedAlgebra : BraidedFunctor (KnowledgeableFrobenius V) (Mon V) where
  toFunctor :=
    { obj := fun P => ⟨P.C⟩
      map := fun φ => ⟨φ.homC⟩ }
  braided :=
    { toMonoidal := Functor.CoreMonoidal.toMonoidal
        { εIso := Iso.refl _
          μIso := fun _ _ => Iso.refl _
          μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
          μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
          associativity := fun P Q R => Mon.Hom.ext' (by
            change 𝟙 (P.C ⊗ Q.C) ▷ R.C ≫ 𝟙 _ ≫ (α_ _ _ _).hom =
              (α_ _ _ _).hom ≫ P.C ◁ 𝟙 (Q.C ⊗ R.C) ≫ 𝟙 _
            simp)
          left_unitality := fun P => Mon.Hom.ext' (by
            change (λ_ P.C).hom = 𝟙 (𝟙_ V) ▷ P.C ≫ 𝟙 _ ≫ (λ_ P.C).hom
            simp)
          right_unitality := fun P => Mon.Hom.ext' (by
            change (ρ_ P.C).hom = P.C ◁ 𝟙 (𝟙_ V) ≫ 𝟙 _ ≫ (ρ_ P.C).hom
            simp) }
      braided := fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm }

/-- Both algebras of a product are the products of the algebras, with Mathlib's structure on the
tensor product of two monoids. -/
theorem isStrict_openAlgebra_and_closedAlgebra :
    Functor.Monoidal.IsStrict (openAlgebra (V := V)).toFunctor ∧
      Functor.Monoidal.IsStrict (closedAlgebra (V := V)).toFunctor :=
  ⟨⟨⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩, ⟨⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩⟩

/-- The homomorphisms `ι` form a monoidal transformation from the closed to the open algebra. -/
theorem exists_hom_closedAlgebra : ∃ α : closedAlgebra (V := V) ⟶ openAlgebra,
    ∀ P, (α.hom.app P).hom = P.ι := by
  refine ⟨⟨{ app := fun P => { hom := P.ι, isMonHom_hom := P.isKnowledgeable.toIsMonHom }, naturality := ?_ },
    ⟨?_, ?_⟩⟩, fun P => rfl⟩
  · exact fun _ _ φ => Mon.Hom.ext' φ.ι_comm.symm
  · exact Category.id_comp _
  · exact fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm

/-- The open algebra respects products also in a category of words, where the order of two factors
can be read off. -/
theorem exists_isStrict_openAlgebra :
    ∃ F : BraidedFunctor (KnowledgeableFrobenius WordTensor) (Mon WordTensor),
      Functor.Monoidal.IsStrict F.toFunctor ∧ ∀ P, (F.obj P).X = P.A :=
  ⟨openAlgebra, isStrict_openAlgebra_and_closedAlgebra.1, fun _ => rfl⟩

variable (P Q : KnowledgeableFrobenius V)

/-- The morphism `ι*` of a product is the product of the morphisms `ι*`, here followed by the
symmetry. -/
theorem tensorObj_ιStar_braiding :
    (P ⊗ Q).ιStar ≫ (β_ P Q).hom.homC = (P.ιStar ⊗ₘ Q.ιStar) ≫ (β_ P.C Q.C).hom :=
  rfl

/-- The product of the open object, as in (2.10) of the source, with the open parts of the
constraints and of the symmetry. -/
theorem tensorObj_mul : μ[(P ⊗ Q).A] =
    (α_ P Q (P ⊗ Q)).hom.homA ≫ P.A ◁ (α_ Q P Q).inv.homA ≫ P.A ◁ (β_ Q P).hom.homA ▷ Q.A ≫
      P.A ◁ (α_ P Q Q).hom.homA ≫ (α_ P P (Q ⊗ Q)).inv.homA ≫ (μ[P.A] ⊗ₘ μ[Q.A]) := by
  change tensorμ P.A Q.A P.A Q.A ≫ (μ[P.A] ⊗ₘ μ[Q.A]) =
    (α_ P.A Q.A (P.A ⊗ Q.A)).hom ≫ P.A ◁ (α_ Q.A P.A Q.A).inv ≫ P.A ◁ (β_ Q.A P.A).hom ▷ Q.A ≫
      P.A ◁ (α_ P.A Q.A Q.A).hom ≫ (α_ P.A P.A (Q.A ⊗ Q.A)).inv ≫ (μ[P.A] ⊗ₘ μ[Q.A])
  simp only [tensorμ, Category.assoc]

/-- The unit of the open object, as in (2.11) of the source. -/
theorem tensorObj_one : η[(P ⊗ Q).A] = (λ_ (𝟙_ V)).inv ≫ (η[P.A] ⊗ₘ η[Q.A]) :=
  rfl

/-- On pure tensors of vector spaces the structure is the usual one. -/
theorem tensorObj_tmul {k : Type u} [Field k] (P Q : KnowledgeableFrobenius (ModuleCat.{u} k))
    (a a' : P.A) (b b' : Q.A) (c : P.C) (d : Q.C) :
    (μ[(P ⊗ Q).A] :).hom ((a ⊗ₜ[k] b) ⊗ₜ[k] (a' ⊗ₜ[k] b')) =
      (μ[P.A] :).hom (a ⊗ₜ[k] a') ⊗ₜ[k] (μ[Q.A] :).hom (b ⊗ₜ[k] b') ∧
    (ε[(P ⊗ Q).A] :).hom (a ⊗ₜ[k] b) = ((ε[P.A] :).hom a * (ε[Q.A] :).hom b : k) ∧
    (P ⊗ Q).ι.hom (c ⊗ₜ[k] d) = P.ι.hom c ⊗ₜ[k] Q.ι.hom d ∧
    (P ⊗ Q).ιStar.hom (a ⊗ₜ[k] b) = P.ιStar.hom a ⊗ₜ[k] Q.ιStar.hom b ∧
    (β_ P Q).hom.homA.hom (a ⊗ₜ[k] b) = b ⊗ₜ[k] a ∧
    (β_ P Q).hom.homC.hom (c ⊗ₜ[k] d) = d ⊗ₜ[k] c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The coproduct of a product of vector spaces, from the coproducts of the two factors. -/
theorem tensorObj_comul_tmul {k : Type u} [Field k] (P Q : KnowledgeableFrobenius (ModuleCat.{u} k))
    {a : P.A} {b : Q.A} {m n : ℕ} {x y : Fin m → P.A} {z w : Fin n → Q.A}
    (ha : (Δ[P.A] :).hom a = ∑ i, x i ⊗ₜ[k] y i) (hb : (Δ[Q.A] :).hom b = ∑ j, z j ⊗ₜ[k] w j) :
    (Δ[(P ⊗ Q).A] :).hom (a ⊗ₜ[k] b) =
      ∑ i, ∑ j, (x i ⊗ₜ[k] z j) ⊗ₜ[k] (y i ⊗ₜ[k] w j) := by
  change (tensorμ P.A P.A Q.A Q.A).hom ((Δ[P.A] :).hom a ⊗ₜ[k] (Δ[Q.A] :).hom b) = _
  rw [ha, hb, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.tmul_sum, map_sum]
  rfl

variable (V) in
/-- The unit object is `(1, 1, id, id)`, and the operations of its two Frobenius objects are the
identity of `1` and the unit isomorphism of `1 ⊗ 1`. -/
theorem tensorUnit_operations :
    (𝟙_ (KnowledgeableFrobenius V)).ι = 𝟙 (𝟙_ V) ∧
    (𝟙_ (KnowledgeableFrobenius V)).ιStar = 𝟙 (𝟙_ V) ∧
    μ[(𝟙_ (KnowledgeableFrobenius V)).A] = (λ_ (𝟙_ V)).hom ∧
    η[(𝟙_ (KnowledgeableFrobenius V)).A] = 𝟙 (𝟙_ V) ∧
    Δ[(𝟙_ (KnowledgeableFrobenius V)).A] = (λ_ (𝟙_ V)).inv ∧
    ε[(𝟙_ (KnowledgeableFrobenius V)).A] = 𝟙 (𝟙_ V) ∧
    μ[(𝟙_ (KnowledgeableFrobenius V)).C] = (λ_ (𝟙_ V)).hom ∧
    η[(𝟙_ (KnowledgeableFrobenius V)).C] = 𝟙 (𝟙_ V) ∧
    Δ[(𝟙_ (KnowledgeableFrobenius V)).C] = (λ_ (𝟙_ V)).inv ∧
    ε[(𝟙_ (KnowledgeableFrobenius V)).C] = 𝟙 (𝟙_ V) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open OpenClosed.KnowledgeableAlgebraSanity in
/-- Example: the square of the two by two matrices over a one-dimensional closed algebra. -/
theorem exists_square_matrices : ∃ P : KnowledgeableFrobenius (ModuleCat.{0} ℂ),
    Module.finrank ℂ (P ⊗ P).A = 16 ∧ Module.finrank ℂ (P ⊗ P).C = 1 ∧
    (β_ P P).hom ≠ 𝟙 (P ⊗ P) := by
  obtain ⟨P, hA, hC, -, -⟩ := exists_knowledgeableFrobenius (matrices 2 1 one_ne_zero)
  have h4 : Module.finrank ℂ P.A = 4 := by
    rw [hA]
    exact finrank_matrices 2 1 one_ne_zero
  have h1 : Module.finrank ℂ P.C = 1 := by
    rw [hC]
    exact Module.finrank_self ℂ
  refine ⟨P, ?_, ?_, fun e => ?_⟩
  · change Module.finrank ℂ (P.A ⊗[ℂ] P.A) = 16
    rw [Module.finrank_tensorProduct, h4]
  · change Module.finrank ℂ (P.C ⊗[ℂ] P.C) = 1
    rw [Module.finrank_tensorProduct, h1]
  · have : FiniteDimensional ℂ P.A := Module.finite_of_finrank_eq_succ h4
    let b := Module.finBasisOfFinrankEq ℂ P.A h4
    have h : b 1 ⊗ₜ[ℂ] b 0 = b 0 ⊗ₜ[ℂ] b 1 :=
      congrArg (fun α : P ⊗ P ⟶ P ⊗ P => α.homA.hom (b 0 ⊗ₜ[ℂ] b 1)) e
    have h' := congrArg (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (b.coord 0) (b.coord 1)) h
    simp at h'

end Algebras

end FurtherTheorems.OpenClosed.Sanity

end
