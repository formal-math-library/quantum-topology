/-
Tests for the finite tensor category of vector spaces graded by a finite group.
-/
import Canon.FusionFieldTheory.GradedVect
import Canon.Lemmas.GroupCohomology.SignCocycle
import Canon.Lemmas.TensorCat.VecG.Fibre
import Canon.Lemmas.TensorCat.VecG.FrameCocycle
import Canon.Lemmas.TensorCat.VecG.Lines
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.TensorCat.TC.Vect
import Canon.TensorCat.VecG.Sanity
import Canon.TensorCat.VecG.Untwisted

/-!
# Tests for `Vec_G` as a finite tensor category

For a field `k` and a finite group `G`:

* it is a fusion category with `|G|` classes of simple objects, represented by objects `δ g`
  with scalar endomorphisms and no morphisms between distinct ones, of which every object is a
  finite direct sum; the unit is `δ 1`, `δ g ⊗ δ h ≅ δ (g * h)` and `δ g⁻¹` is dual to `δ g`;
* the associator and the unitors carry no scalar, and the isomorphisms
  `δ (g * h) ≅ δ g ⊗ δ h` can be chosen compatible with the associator;
* objects are the finite graded bases: every family of multiplicities occurs and it determines
  the object up to isomorphism, and morphisms between objects of disjoint degrees are zero;
* every finite-dimensional graded vector space is the graded space of an object, and the
  morphisms are exactly the linear maps that preserve the grading, composed as linear maps;
* the degree of a tensor product of basis vectors is the product of their degrees, in this
  order, so graded dimensions multiply by convolution; the unit is one line in degree `1`, with
  scalar endomorphisms; every object has one object as its left and as its right dual, with the
  inverse degrees;
* it is the category `UntwistedVecG k G` and, over `ℂ`, tensor equivalent to the twisted group
  category of the trivial 2-cocycle;
* for the trivial group it is tensor equivalent to `Vect`, and for no other group;
* the tensor product is not commutative when `G` is not;
* finiteness of the group cannot be dropped: graded vector spaces over an infinite group are
  not a finite abelian category;
* it differs from a twisted category: on the group with two elements the category of the sign
  cocycle is not tensor equivalent to it.
-/

namespace FusionFieldTheory

namespace GradedVectSanity

open CategoryTheory MonoidalCategory groupCohomology TensorCat HermitianLineCocycle

universe w v

variable (k : Type w) [Field k] (G : Type v) [Group G] [Finite G]

/-- It is the category of graded vector spaces with the trivial associator: the same type with
the same category, additive, linear and monoidal structures as `UntwistedVecG k G`. -/
theorem eq_untwistedVecG :
    (gradedVect k G).carrier = UntwistedVecG k G ∧
      ((gradedVect k G).category : Category (UntwistedVecG k G)) =
        UntwistedVecG.instCategory k G ∧
      ((gradedVect k G).preadditive : Preadditive (UntwistedVecG k G)) =
        UntwistedVecG.instPreadditive k G ∧
      ((gradedVect k G).linear : Linear k (UntwistedVecG k G)) =
        UntwistedVecG.instLinear k G ∧
      ((gradedVect k G).monoidal : MonoidalCategory (UntwistedVecG k G)) =
        UntwistedVecG.instMonoidalCategory k G :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- It is a fusion category. -/
theorem isFusion : IsFusion k (gradedVect k G).carrier :=
  VecG.isFusion (k := k) (G := G) (ω := 1)

/-- It has as many classes of simple objects as the group has elements. -/
theorem rank_eq_card : rank (gradedVect k G).carrier = Nat.card G :=
  VecG.rank_eq k (1 : mulCocycles₃ G kˣ)

/-- The objects of the elements of the group, with the fusion rules of the group. -/
theorem exists_simple_objects :
    ∃ δ : G → (gradedVect k G).carrier,
      (∀ (x : G) (f : δ x ⟶ δ x), ∃ a : k, f = a • 𝟙 (δ x)) ∧
      (∀ x y : G, x ≠ y → ∀ f : δ x ⟶ δ y, f = 0) ∧
      (∀ W : (gradedVect k G).carrier, ∃ (n : ℕ) (idx : Fin n → G)
        (ι : ∀ j, δ (idx j) ⟶ W) (π : ∀ j, W ⟶ δ (idx j)),
        (∀ j, ι j ≫ π j = 𝟙 _) ∧ (∀ j j', j ≠ j' → ι j ≫ π j' = 0) ∧
          ∑ j, π j ≫ ι j = 𝟙 W) ∧
      Nonempty (𝟙_ (gradedVect k G).carrier ≅ δ 1) ∧
      (∀ x y : G, Nonempty (δ x ⊗ δ y ≅ δ (x * y))) ∧
      ∀ x : G, Nonempty (ExactPairing (δ x) (δ x⁻¹)) :=
  VecG.exists_simple_objects k 1

/-- The associator only reassociates the basis vectors: its entries there are `1`. -/
theorem associator_entry (X Y Z : (gradedVect k G).carrier)
    (p : (X.1.ι × Y.1.ι) × Z.1.ι) :
    (α_ X Y Z).hom.1 p (p.1.1, p.1.2, p.2) = 1 :=
  (VecG.mat_associator_hom (ω := (1 : mulCocycles₃ G kˣ)) X Y Z p _).trans (if_pos rfl)

/-- The unitors only forget the basis vector of the unit object: their entries there are
`1`. -/
theorem unitors_entry (X : (gradedVect k G).carrier) (i : X.1.ι) :
    (λ_ X).hom.1 (PUnit.unit, i) i = 1 ∧ (ρ_ X).hom.1 (i, PUnit.unit) i = 1 :=
  ⟨((VecG.mat_leftUnitor_hom (ω := (1 : mulCocycles₃ G kˣ)) X (PUnit.unit, i) i).trans
      (if_pos rfl)).trans (by simp),
    ((VecG.mat_rightUnitor_hom (ω := (1 : mulCocycles₃ G kˣ)) X (i, PUnit.unit) i).trans
      (if_pos rfl)).trans (by simp)⟩

/-- The associator is trivial: isomorphisms `δ (x * y) ≅ δ x ⊗ δ y` can be chosen so that the
two ways to split `δ (x * y * z)` into three factors agree through the associator. -/
theorem exists_coherent_fusion :
    ∃ (δ : G → (gradedVect k G).carrier) (m : ∀ x y : G, δ (x * y) ≅ δ x ⊗ δ y),
      (∀ x y : G, x ≠ y → ∀ f : δ x ⟶ δ y, f = 0) ∧ (∀ x : G, 𝟙 (δ x) ≠ 0) ∧
      ∀ x y z : G,
        (m (x * y) z).hom ≫ (m x y).hom ▷ δ z ≫ (α_ (δ x) (δ y) (δ z)).hom =
          eqToHom (congrArg δ (mul_assoc x y z)) ≫ (m x (y * z)).hom ≫
            δ x ◁ (m y z).hom := by
  refine ⟨fun x => (VecG.single k 1 x : VecG k 1),
    fun x y => (VecG.monoIso (X := VecG.single k 1 (x * y))
      (Y := (VecG.single k 1 x ⊗ VecG.single k 1 y : VecG k 1))
      (Equiv.prodPUnit PUnit).symm (fun _ => rfl) fun _ => 1),
    fun _ _ h f => VecGSanity.hom_single_eq_zero k 1 h f,
    fun x => VecGSanity.id_single_ne_zero k 1 x, fun x y z => ?_⟩
  exact (VecG.fusionHom_assoc (k := k) (ω := 1) x y z).trans
    (by rw [show ((1 : mulCocycles₃ G kˣ).1 x y z : k) = 1 from rfl, one_smul]; rfl)

/-- Finiteness of the group cannot be dropped: for an infinite group the category of graded
vector spaces has a simple object in every degree, so it is no finite abelian category. -/
theorem not_isFiniteAbelian_of_infinite (H : Type v) [Group H] [Infinite H] :
    ¬ IsFiniteAbelian k (UntwistedVecG k H) := by
  rintro ⟨-, n, S, -, hall⟩
  have hg : ∀ x : H, ∃ i, Nonempty
      ((VecG.single k (1 : mulCocycles₃ H kˣ) x : UntwistedVecG k H) ≅ S i) :=
    fun x => hall _ (inferInstanceAs (Simple (VecG.single k (1 : mulCocycles₃ H kˣ) x)))
  choose i hi using hg
  have hinj : Function.Injective i := fun x y hxy =>
    (VecGSanity.single_iso_iff k (1 : mulCocycles₃ H kˣ) x y).1
      ⟨(hi x).some ≪≫ eqToIso (congrArg S hxy) ≪≫ (hi y).some.symm⟩
  exact not_finite_iff_infinite.2 inferInstance (Finite.of_injective i hinj)

/-- Every family of multiplicities is the family of graded dimensions of an object. -/
theorem exists_card_fibre (n : G →₀ ℕ) :
    ∃ X : (gradedVect k G).carrier, ∀ g : G, Nat.card {i // X.1.deg i = g} = n g :=
  VecGSanity.exists_card_fibre (k := k) (ω := (1 : mulCocycles₃ G kˣ)) n

/-- The graded dimensions determine an object up to isomorphism. -/
theorem nonempty_iso_iff_card_fibre_eq (X Y : (gradedVect k G).carrier) :
    Nonempty (X ≅ Y) ↔ ∀ g : G,
      Nat.card {i // X.1.deg i = g} = Nat.card {j // Y.1.deg j = g} :=
  VecGSanity.nonempty_iso_iff_card_fibre_eq (ω := (1 : mulCocycles₃ G kˣ)) X Y

/-- Objects without a degree in common have no nonzero morphism between them. -/
theorem hom_eq_zero_of_disjoint (X Y : (gradedVect k G).carrier)
    (h : ∀ (i : X.1.ι) (j : Y.1.ι), X.1.deg i ≠ Y.1.deg j)
    (f : X ⟶ Y) : f = 0 :=
  VecG.hom_ext (ω := (1 : mulCocycles₃ G kˣ)) fun i j => VecG.mat_eq_zero f (h i j)

/-- Every finite-dimensional `G`-graded vector space is the graded space of an object: the
component of degree `g` consists of the coordinate vectors supported in degree `g`. -/
theorem exists_linearEquiv_grading {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [DecidableEq G] (𝒱 : G → Submodule k V)
    (h : DirectSum.IsInternal 𝒱) :
    ∃ (X : (gradedVect k G).carrier) (e : ((Prod.fst X).ι → k) ≃ₗ[k] V), ∀ g v,
      e v ∈ 𝒱 g ↔ ∀ i, (Prod.fst X).deg i ≠ g → v i = 0 := by
  obtain ⟨X, e, he⟩ :=
    VecGSanity.exists_linearEquiv_map_component (1 : mulCocycles₃ G kˣ) 𝒱 h
  refine ⟨X, e, fun g v => ?_⟩
  rw [← he g, Submodule.mem_map_equiv, e.symm_apply_apply]
  rfl

/-- The morphisms are exactly the linear maps that preserve the grading, each given by one
morphism. -/
theorem existsUnique_hom_iff_preserves_grading (X Y : (gradedVect k G).carrier)
    (φ : ((Prod.fst X).ι → k) →ₗ[k] ((Prod.fst Y).ι → k)) :
    (∃! f : X ⟶ Y, Matrix.vecMulLinear (Subtype.val f) = φ) ↔
      ∀ g v, (∀ i, (Prod.fst X).deg i ≠ g → v i = 0) →
        ∀ j, (Prod.fst Y).deg j ≠ g → φ v j = 0 := by
  refine ⟨fun ⟨f, hf, _⟩ g v hv => ?_, fun h => ?_⟩
  · subst hf
    exact VecGSanity.toLin_mem_component (ω := (1 : mulCocycles₃ G kˣ)) f g hv
  · exact VecGSanity.existsUnique_toLin_eq (ω := (1 : mulCocycles₃ G kˣ)) φ h

/-- Morphisms compose as linear maps. -/
theorem linearMap_comp (X Y Z : (gradedVect k G).carrier) (f : X ⟶ Y) (g : Y ⟶ Z) :
    Matrix.vecMulLinear (Subtype.val (f ≫ g)) =
      (Matrix.vecMulLinear (Subtype.val g)).comp (Matrix.vecMulLinear (Subtype.val f)) :=
  VecGSanity.toLin_comp (ω := (1 : mulCocycles₃ G kˣ)) f g

/-- Homogeneous basis vectors of degrees `g` and `h` have a tensor product of degree `g * h`. -/
theorem deg_tensor (X Y : (gradedVect k G).carrier) (i : X.1.ι) (j : Y.1.ι) :
    (X ⊗ Y).1.deg (i, j) = X.1.deg i * Y.1.deg j :=
  rfl

/-- The graded dimension of a tensor product at `g` is the sum over `x` of the dimension of
the first factor at `x` times that of the second at `x⁻¹ * g`. -/
theorem card_fibre_tensor (G : Type v) [Group G] [Fintype G]
    (X Y : (gradedVect k G).carrier) (g : G) :
    Nat.card {p // (X ⊗ Y).1.deg p = g} =
      ∑ x : G, Nat.card {i // X.1.deg i = x} *
        Nat.card {j // Y.1.deg j = x⁻¹ * g} :=
  VecGSanity.card_fibre_tensor (ω := (1 : mulCocycles₃ G kˣ)) X Y g

/-- The unit object is one line in degree `1`, and its endomorphisms are the scalars. -/
theorem unit_line :
    Nat.card {u // (𝟙_ (gradedVect k G).carrier).1.deg u = (1 : G)} = 1 ∧
      Module.finrank k (𝟙_ (gradedVect k G).carrier ⟶ 𝟙_ (gradedVect k G).carrier) = 1 :=
  ⟨VecGSanity.card_fibre_unit (k := k) (ω := (1 : mulCocycles₃ G kˣ)),
    VecG.finrank_unit_hom_unit (k := k) (ω := (1 : mulCocycles₃ G kˣ))⟩

/-- Every object has one object as left and as right dual, with the inverse degrees. -/
theorem exists_dual (X : (gradedVect k G).carrier) :
    ∃ Y : (gradedVect k G).carrier, Nonempty (ExactPairing X Y) ∧ Nonempty (ExactPairing Y X) ∧
      ∀ g : G, Nat.card {j // Y.1.deg j = g} =
        Nat.card {i // X.1.deg i = g⁻¹} :=
  ⟨VecG.dual (ω := (1 : mulCocycles₃ G kˣ)) X, ⟨VecG.instExactPairing X⟩,
    ⟨VecG.exactPairingLeft X⟩,
    fun _ => Nat.card_congr (Equiv.subtypeEquivRight fun _ => inv_eq_iff_eq_inv)⟩

/-- For the trivial group it is the category of finite-dimensional vector spaces. -/
theorem isTensorEquivalent_vect (G : Type) [Group G] [Finite G] [Subsingleton G] :
    IsTensorEquivalent k (gradedVect k G).carrier (FinTensorCat.vect k).carrier :=
  VecG.isTensorEquivalent_fgModuleCat_of_subsingleton (1 : mulCocycles₃ G kˣ)

/-- For a group with more than one element it is not the category of vector spaces. -/
theorem not_isTensorEquivalent_vect (G : Type) [Group G] [Finite G] [Nontrivial G] :
    ¬ IsTensorEquivalent k (gradedVect k G).carrier (FinTensorCat.vect k).carrier := fun h =>
  not_subsingleton G (VecG.subsingleton_of_isTensorEquivalent_fgModuleCat _ h)

/-- The tensor product is not commutative on the permutations of three letters. -/
theorem exists_not_iso_tensor_swap :
    ∃ X Y : (gradedVect k (Equiv.Perm (Fin 3))).carrier, IsEmpty (X ⊗ Y ≅ Y ⊗ X) :=
  ⟨_, _, VecGSanity.not_iso_tensor_swap k (1 : mulCocycles₃ (Equiv.Perm (Fin 3)) kˣ)
    (g := Equiv.swap 0 1) (h := Equiv.swap 1 2) (by decide)⟩

/-- Over `ℂ` it is the twisted group category of the trivial 2-cocycle. -/
theorem isTensorEquivalent_twistedGroupCategory (G : Type) [Group G] [Finite G] :
    IsTensorEquivalent ℂ
      (twistedGroupCategory (ofMulCocycle₃ (1 : G → G → G → Circle) isMulCocycle₃_one)).carrier
      (gradedVect ℂ G).carrier :=
  VecG.isTensorEquivalent_frameValue_inv_ofMulCocycle₃_one _

/-- It is not a twisted category: on the group with two elements the category of the sign
cocycle is not tensor equivalent to it. -/
theorem not_isTensorEquivalent_signCocycle :
    ¬ IsTensorEquivalent ℂ
      (twistedGroupCategory (ofMulCocycle₃ signCocycle isMulCocycle₃_signCocycle)).carrier
      (gradedVect ℂ (Multiplicative (ZMod 2))).carrier := fun h =>
  VecG.not_isTensorEquivalent_signCocycle_inv
    (((VecG.isTensorEquivalent_frameValue_inv_ofMulCocycle₃ signCocycle
        isMulCocycle₃_signCocycle _).symm.trans h).trans
      ((VecG.isTensorEquivalent_frameValue_inv_ofMulCocycle₃_one
        (Classical.choice (ofMulCocycle₃ (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) →
          Multiplicative (ZMod 2) → Circle) isMulCocycle₃_one).nonempty_frame)).symm.trans
        (VecG.isTensorEquivalent_frameValue_inv_ofMulCocycle₃ _ isMulCocycle₃_one _)))

end GradedVectSanity

end FusionFieldTheory
