import Canon.KazhdanWenzl.SelfDualityScalar
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.KazhdanWenzl.DihedralPlane
import Canon.Lemmas.KazhdanWenzl.PointedExamples
import Canon.Lemmas.TensorCat.RibbonDual
import Canon.Lemmas.TensorCat.Shadow.Caps
import Canon.Lemmas.TensorCat.VecFusion
import Canon.RepresentationTheory.PolynomialRep
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Tests for the self-duality scalar

General properties of `TubaWenzl.IsSelfDualityScalar`: the scalar is unique, the evaluation
followed by the coevaluation is the scalar times an idempotent, the scalar is computed by any
one pairing when all endomorphisms of the object are scalar, it only depends on the
isomorphism class of the object and is preserved and reflected by full and faithful linear
monoidal functors. In a braided category with a twist it is the dimension up to the sign `α` of the
source. It is computed completely in the pointed braided category of a bicharacter,
where every structure morphism is a scalar, with two closed examples from
`Canon.Lemmas.KazhdanWenzl.PointedExamples`.

An example of the kind of the source, from `Canon.Lemmas.KazhdanWenzl.DihedralPlane`: the plane
representation of the dihedral group of order six, a finite group of orthogonal
transformations, has self-duality scalar `2`.

For a vector representation with scalar endomorphisms the scalar is the size `N` of the
matrices when they are orthogonal, through the invariant symmetric form, and `-2 * N` when
they are symplectic of size `2 * N`, through the invariant alternating form. These are the
values of the source for the vector representations of the complex orthogonal group `O(N)` and
of the complex symplectic group `Sp(N)`, whose endomorphisms are scalar. In vector spaces,
where the plane is not simple, the two forms give `2` and `-2`, and the plane has no
self-duality scalar.
-/

namespace TubaWenzl

namespace SelfDualityScalarSanity

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed

universe w v u

/-! ### General properties of the self-duality scalar -/

section Monoidal

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- An object has at most one self-duality scalar, when the unit object is not zero. -/
theorem isSelfDualityScalar_unique (h1 : 𝟙 (𝟙_ C) ≠ 0) {X : C} {d d' : k}
    (h : IsSelfDualityScalar k X d) (h' : IsSelfDualityScalar k X d') : d = d' := by
  obtain ⟨⟨p⟩, hp⟩ := h
  have e : d • 𝟙 (𝟙_ C) = d' • 𝟙 (𝟙_ C) := (hp p).symm.trans (h'.2 p)
  by_contra hne
  have h0 : (d - d') • 𝟙 (𝟙_ C) = 0 := by rw [sub_smul, e, sub_self]
  have h2 := congrArg (fun g => (d - d')⁻¹ • g) h0
  simp only [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul, smul_zero] at h2
  exact h1 h2

/-- For an object with self-duality scalar `d`, the evaluation followed by the coevaluation of
any pairing of the object with itself is `d` times an idempotent: its square is `d` times
itself. -/
theorem isSelfDualityScalar_evaluation_comp_coevaluation_sq {X : C} {d : k}
    (h : IsSelfDualityScalar k X d) (p : ExactPairing X X) :
    (p.evaluation' ≫ p.coevaluation') ≫ p.evaluation' ≫ p.coevaluation' =
      d • (p.evaluation' ≫ p.coevaluation') := by
  rw [Category.assoc, reassoc_of% h.2 p, Linear.smul_comp, Linear.comp_smul, Category.id_comp]

/-- For an object all of whose endomorphisms are scalar, such as a simple object over an
algebraically closed field, any one pairing of the object with itself computes the
self-duality scalar, when the tensor product is bilinear: the composite does not depend on the
pairing. -/
theorem isSelfDualityScalar_iff_of_scalar_end [MonoidalPreadditive C] [MonoidalLinear k C]
    {X : C} (hX : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (p : ExactPairing X X) (d : k) :
    IsSelfDualityScalar k X d ↔ p.coevaluation' ≫ p.evaluation' = d • 𝟙 (𝟙_ C) :=
  ⟨fun h => h.2 p, fun h => ⟨⟨p⟩, fun p' => (exactPairing_scalar_unique hX p' p).trans h⟩⟩

/-- The unit object, when its endomorphisms are scalar, has self-duality scalar `1`. -/
theorem isSelfDualityScalar_unit [MonoidalPreadditive C] [MonoidalLinear k C]
    (h : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, f = c • 𝟙 (𝟙_ C)) : IsSelfDualityScalar k (𝟙_ C) 1 := by
  refine (isSelfDualityScalar_iff_of_scalar_end h
    (exactPairingUnit : ExactPairing (𝟙_ C) (𝟙_ C)) 1).2 ?_
  change (ρ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom = (1 : k) • 𝟙 (𝟙_ C)
  rw [Iso.inv_hom_id, one_smul]

/-- The morphisms `i` and `d` of the source. An isomorphism `φ` from the dual `X*` to `X` turns the
duality morphisms `𝟙 ⟶ X ⊗ X*` and `X* ⊗ X ⟶ 𝟙` into `i : 𝟙 ⟶ X ⊗ X` and `d : X ⊗ X ⟶ 𝟙`. When
all endomorphisms of `X` are scalar, the self-duality scalar is their composite `d ∘ i`. -/
theorem isSelfDualityScalar_iff_of_dual_iso [MonoidalPreadditive C] [MonoidalLinear k C] {X : C}
    [HasRightDual X] (hX : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (φ : Xᘁ ≅ X) (d : k) :
    IsSelfDualityScalar k X d ↔
      (η_ X Xᘁ ≫ X ◁ φ.hom) ≫ φ.inv ▷ X ≫ ε_ X Xᘁ = d • 𝟙 (𝟙_ C) :=
  isSelfDualityScalar_iff_of_scalar_end hX (exactPairingCongrRight φ.symm) d

/-- The value of the source: the self-duality scalar is `α` times the dimension, for a sign `α`.
In a braided category with a twist `θ`, let all endomorphisms of `X` be scalar. Then the twist on
one factor followed by the braiding multiplies every `i : 𝟙 ⟶ X ⊗ X` by the same sign `α`. -/
theorem exists_sign_smul_ribbonDim [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
    [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {X : C}
    (hX : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) {d : k} (h : IsSelfDualityScalar k X d) :
    ∃ α : k, (α = 1 ∨ α = -1) ∧
      (∀ i : 𝟙_ C ⟶ X ⊗ X, i ≫ θ.hom.app X ▷ X ≫ (β_ X X).hom = α • i) ∧
      d • 𝟙 (𝟙_ C) = α • ribbonDim θ X := by
  obtain ⟨⟨p⟩, hp⟩ := h
  let _ := p
  have key (f : 𝟙_ C ⟶ X ⊗ X) : ∃ c : k, f = c • η_ X X := by
    let e := tensorRightHomEquiv (𝟙_ C) X X X
    obtain ⟨c, hc⟩ := hX ((λ_ X).inv ≫ e.symm f)
    have h₁ : e.symm f = c • (λ_ X).hom := by
      rw [← Category.id_comp (e.symm f), ← (λ_ X).hom_inv_id, Category.assoc, hc, Linear.comp_smul,
        Category.comp_id]
    have h₂ : e (c • (λ_ X).hom) = c • e (λ_ X).hom := by
      simp [e, tensorRightHomEquiv, MonoidalLinear.smul_whiskerRight]
    have h₃ : e (λ_ X).hom = η_ X X := by simp [e, tensorRightHomEquiv, unitors_equal]
    exact ⟨c, by rw [← h₃, ← h₂, ← h₁, Equiv.apply_symm_apply]⟩
  have hdim : ribbonDim θ X = Shadow.turn θ (η_ X X) ≫ ε_ X X := by
    simp [ribbonDim, ribbonTrace_eq_of_exactPairing θ X X, Shadow.turn]
  obtain ⟨α, hα, h₁⟩ : ∃ α : k, (α = 1 ∨ α = -1) ∧ Shadow.turn θ (η_ X X) = α • η_ X X := by
    obtain ⟨a, ha⟩ := key (Shadow.turn θ (η_ X X))
    obtain h₀ | h₀ := eq_or_ne (η_ X X) 0
    · exact ⟨1, .inl rfl, by simp [h₀, Shadow.turn]⟩
    · refine ⟨a, mul_self_eq_one_iff.1 (smul_left_injective k h₀ ?_), ha⟩
      have h₂ := Shadow.turn_turn hθ (η_ X X)
      rw [ha, Shadow.turn, Linear.smul_comp] at h₂
      exact (smul_smul a a _).symm.trans
        ((congrArg (a • ·) ha).symm.trans (h₂.trans (one_smul k _).symm))
  refine ⟨α, hα, fun i => ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := key i
    rw [Linear.smul_comp, smul_comm]
    exact congrArg (c • ·) h₁
  · rw [hdim, h₁, Linear.smul_comp, smul_smul, mul_self_eq_one_iff.2 hα, one_smul]
    exact (hp p).symm

end Monoidal

/-! ### Self-duality scalars and monoidal functors -/

section Functorial

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- The self-duality scalar of an object only depends on its isomorphism class. -/
theorem isSelfDualityScalar_of_iso {X Y : C} (e : X ≅ Y) {d : k}
    (h : IsSelfDualityScalar k X d) : IsSelfDualityScalar k Y d := by
  obtain ⟨⟨p₀⟩, hp⟩ := h
  refine ⟨⟨@exactPairingCongr C _ _ Y X Y X p₀ e.symm e.symm⟩, fun q => ?_⟩
  have h1 := hp (@exactPairingCongr C _ _ X Y X Y q e e)
  have h2 : ((q.coevaluation' ≫ Y ◁ e.inv) ≫ e.inv ▷ X) ≫ X ◁ e.hom ≫ e.hom ▷ Y ≫
      q.evaluation' = d • 𝟙 (𝟙_ C) := h1
  rw [Category.assoc, Category.assoc, ← whisker_exchange_assoc, whiskerLeft_inv_hom_assoc,
    inv_hom_whiskerRight_assoc] at h2
  exact h2

/-- A full and faithful linear monoidal functor preserves and reflects the self-duality
scalar: it is an invariant of tensor equivalence. -/
theorem isSelfDualityScalar_map_iff (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]
    [F.Full] [F.Faithful] (X : C) (d : k) :
    IsSelfDualityScalar k (F.obj X) d ↔ IsSelfDualityScalar k X d := by
  have down : ∀ q : ExactPairing (F.obj X) (F.obj X),
      q.coevaluation' ≫ q.evaluation' = d • 𝟙 (𝟙_ D) ↔
        (@ExactPairing.ofFullyFaithful C D _ _ _ _ F _ _ _ X X q).coevaluation' ≫
          (@ExactPairing.ofFullyFaithful C D _ _ _ _ F _ _ _ X X q).evaluation' =
            d • 𝟙 (𝟙_ C) := fun q => by
    rw [← F.map_injective.eq_iff]
    change _ ↔ F.map (F.preimage (η F ≫ q.coevaluation' ≫ μ F X X) ≫
      F.preimage (δ F X X ≫ q.evaluation' ≫ ε F)) = F.map (d • 𝟙 (𝟙_ C))
    rw [F.map_comp, F.map_preimage, F.map_preimage, F.map_smul, F.map_id]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
    constructor
    · intro hq
      rw [reassoc_of% hq, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
        Functor.Monoidal.η_ε]
    · intro hq
      have h3 := congrArg (fun g => ε F ≫ g ≫ η F) hq
      simp only [Category.assoc, Functor.Monoidal.ε_η_assoc, Functor.Monoidal.ε_η,
        Category.comp_id, Linear.comp_smul, Linear.smul_comp, Category.id_comp] at h3
      exact h3
  have up : ∀ p : ExactPairing X X,
      (@Functor.Monoidal.mapExactPairing C _ _ D _ _ F _ X X p).coevaluation' ≫
        (@Functor.Monoidal.mapExactPairing C _ _ D _ _ F _ X X p).evaluation' = d • 𝟙 (𝟙_ D) ↔
          p.coevaluation' ≫ p.evaluation' = d • 𝟙 (𝟙_ C) := fun p => by
    change (ε F ≫ F.map p.coevaluation' ≫ δ F X X) ≫ μ F X X ≫ F.map p.evaluation' ≫ η F =
      d • 𝟙 (𝟙_ D) ↔ _
    simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc]
    rw [← F.map_comp_assoc]
    constructor
    · intro hp
      apply F.map_injective
      have h3 := congrArg (fun g => η F ≫ g ≫ ε F) hp
      simp only [Category.assoc, Functor.Monoidal.η_ε_assoc, Functor.Monoidal.η_ε,
        Category.comp_id, Linear.comp_smul, Linear.smul_comp, Category.id_comp] at h3
      rw [h3, F.map_smul, F.map_id]
    · intro hp
      rw [hp, F.map_smul, F.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
        Functor.Monoidal.ε_η]
  constructor
  · rintro ⟨⟨q⟩, hq⟩
    exact ⟨⟨@ExactPairing.ofFullyFaithful C D _ _ _ _ F _ _ _ X X q⟩, fun p =>
      (up p).1 (hq _)⟩
  · rintro ⟨⟨p⟩, hp⟩
    exact ⟨⟨@Functor.Monoidal.mapExactPairing C _ _ D _ _ F _ X X p⟩, fun q =>
      (down q).2 (hp _)⟩

end Functorial

/-! ### The pointed braided category of a bicharacter -/

section PointedModel

variable {k : Type v} [Field k] {G : Type u} [AddCommGroup G] (b : Bicharacter G k)

/-- In the pointed category of a bicharacter, an object is its own dual exactly when twice its
degree is zero, and its self-duality scalar is then `1`. -/
theorem pointed_isSelfDualityScalar_iff (x : Pointed b) (d : k) :
    IsSelfDualityScalar k x d ↔ x.deg + x.deg = 0 ∧ d = 1 := by
  have key : ∀ p : ExactPairing x x, x.deg + x.deg = 0 ∧
      (p.coevaluation' ≫ p.evaluation' = d • 𝟙 (𝟙_ (Pointed b)) ↔ d = 1) := fun p => by
    have hdeg : x.deg + x.deg = 0 := by
      by_contra hne
      have h0 : p.coevaluation' = 0 := eq_zero_of_deg_ne _ fun h => hne h.symm
      have h1 := congrArg scalar p.coevaluation_evaluation'
      rw [h0] at h1
      simp at h1
    refine ⟨hdeg, ?_⟩
    have h1 := congrArg scalar p.coevaluation_evaluation'
    simp only [scalar_comp, scalar_whiskerLeft, scalar_whiskerRight, scalar_associator_inv,
      scalar_rightUnitor_hom, scalar_leftUnitor_inv, mul_one, one_mul] at h1
    constructor
    · intro hp
      have h2 := congrArg scalar hp
      simp only [scalar_comp, scalar_smul, scalar_id, smul_eq_mul, mul_one] at h2
      exact h2.symm.trans h1
    · rintro rfl
      exact hom_ext (by simpa using h1)
  constructor
  · rintro ⟨⟨p⟩, hp⟩
    exact ⟨(key p).1, (key p).2.1 (hp p)⟩
  · rintro ⟨hdeg, rfl⟩
    exact ⟨⟨{ coevaluation' := ofScalar 1 hdeg.symm
              evaluation' := ofScalar 1 hdeg
              coevaluation_evaluation' := hom_ext (by simp)
              evaluation_coevaluation' := hom_ext (by simp) }⟩, fun p => (key p).2.2 rfl⟩

end PointedModel

/-- Non-example. The line of degree `1` in the pointed category of the integers is not its own
dual: it has no self-duality scalar. -/
theorem not_isSelfDualityScalar_line (d : ℚ) : ¬ IsSelfDualityScalar ℚ (line 1) d := fun h => by
  have h2 := ((pointed_isSelfDualityScalar_iff powBicharacter (line 1) d).1 h).1
  exact absurd h2 (by decide)

/-- Example. The odd line of super vector spaces is its own dual with self-duality
scalar `1`. -/
theorem isSelfDualityScalar_oddLine : IsSelfDualityScalar (ZMod 3) oddLine 1 :=
  (pointed_isSelfDualityScalar_iff signBicharacter oddLine 1).2 ⟨by decide, rfl⟩

/-- Non-example. The self-duality scalar of the odd line is `1` and not `-1`; `-1` is the
scalar of its braiding, not of its duality. -/
theorem not_isSelfDualityScalar_oddLine_neg : ¬ IsSelfDualityScalar (ZMod 3) oddLine (-1) :=
  fun h => absurd ((pointed_isSelfDualityScalar_iff signBicharacter oddLine (-1)).1 h).2
    (by decide)

/-! ### The plane representation of the dihedral group of order six -/

/-- Example. The plane representation of the dihedral group of order six is its own dual
through its invariant symmetric form, and its self-duality scalar is `2`, its dimension: the
value of the vector representation of an orthogonal group of `2 × 2` matrices. -/
theorem isSelfDualityScalar_dihedralPlane : IsSelfDualityScalar ℂ dihedralPlane 2 := by
  obtain ⟨p, hp⟩ := exists_exactPairing_dihedralPlane
  exact (isSelfDualityScalar_iff_of_scalar_end exists_eq_smul_id_dihedralPlane p 2).2 hp

/-- The plane representation has no other self-duality scalar. -/
theorem isSelfDualityScalar_dihedralPlane_iff (d : ℂ) :
    IsSelfDualityScalar ℂ dihedralPlane d ↔ d = 2 := by
  refine ⟨fun h => ?_, fun h => h ▸ isSelfDualityScalar_dihedralPlane⟩
  have h1 : 𝟙 (𝟙_ (FDRep ℂ (DihedralGroup 3))) ≠ 0 := fun h0 => by
    have h2 : RepParity.lin (𝟙 (𝟙_ (FDRep ℂ (DihedralGroup 3)))) (1 : ℂ) =
        RepParity.lin (0 : 𝟙_ (FDRep ℂ (DihedralGroup 3)) ⟶ 𝟙_ (FDRep ℂ (DihedralGroup 3)))
          (1 : ℂ) := by
      rw [h0]
    exact one_ne_zero (α := ℂ) h2
  exact isSelfDualityScalar_unique h1 h isSelfDualityScalar_dihedralPlane

/-- Non-example. The self-duality scalar of the plane representation is not `-2`, the value
that an alternating form would give. -/
theorem not_isSelfDualityScalar_dihedralPlane_neg : ¬ IsSelfDualityScalar ℂ dihedralPlane (-2) :=
  fun h => by
    have h1 := (isSelfDualityScalar_dihedralPlane_iff (-2)).1 h
    norm_num at h1

/-! ### Symmetric and alternating forms -/

section Forms

variable {k : Type} [Field k] {G : Type} [Monoid G] {n : Type} [Fintype n] [DecidableEq n]

/-- In the vector representation an element acts through its matrix. -/
theorem vector_ρ_eq_toLin' (ι : G →* Matrix n n k) (g : G) :
    ((Matrix.toLinAlgEquiv' : Matrix n n k ≃ₐ[k] _).toAlgHom.toMonoidHom.comp ι) g =
      Matrix.toLin' (ι g) := rfl

/-- The vector representation of a monoid of orthogonal matrices is its own dual through the
standard symmetric form; when its endomorphisms are scalar, its self-duality scalar is the
size of the matrices. -/
theorem isSelfDualityScalar_vector_of_orthogonal (ι : G →* Matrix n n k)
    (h : ∀ g, ι g * (ι g).transpose = 1)
    (hend : ∀ f : FDRep.vector ι ⟶ FDRep.vector ι, ∃ c : k, f = c • 𝟙 (FDRep.vector ι)) :
    IsSelfDualityScalar k (FDRep.vector ι) (Fintype.card n : k) := by
  have hN : ∀ g, ι g * 1 * (ι g).transpose = 1 := fun g => by rw [mul_one, h]
  have hM : ∀ g, (ι g).transpose * 1 * ι g = 1 := fun g => by
    rw [mul_one, mul_eq_one_comm.1 (h g)]
  refine (isSelfDualityScalar_iff_of_scalar_end hend
    (repPairing _ ι (vector_ρ_eq_toLin' ι) 1 1 (one_mul 1) hN hM) _).2
    ((repPairing_comp _ ι (vector_ρ_eq_toLin' ι) 1 1 (one_mul 1) hN hM).trans ?_)
  congr 1
  simp [Matrix.one_apply]

/-- The vector representation of a monoid of symplectic matrices is its own dual through the
standard alternating form; when its endomorphisms are scalar, its self-duality scalar is minus
the size of the matrices. -/
theorem isSelfDualityScalar_vector_of_symplectic {l : Type} [Fintype l] [DecidableEq l]
    (ι : G →* Matrix (l ⊕ l) (l ⊕ l) k) (h : ∀ g, ι g ∈ Matrix.symplecticGroup l k)
    (hend : ∀ f : FDRep.vector ι ⟶ FDRep.vector ι, ∃ c : k, f = c • 𝟙 (FDRep.vector ι)) :
    IsSelfDualityScalar k (FDRep.vector ι) (-(2 * Fintype.card l : k)) := by
  have hMN : Matrix.J l k * -Matrix.J l k = 1 := by
    rw [mul_neg, Matrix.J_squared, neg_neg]
  have hN : ∀ g, ι g * -Matrix.J l k * (ι g).transpose = -Matrix.J l k := fun g => by
    rw [mul_neg, neg_mul, SymplecticGroup.mem_iff.1 (h g)]
  have hM : ∀ g, (ι g).transpose * Matrix.J l k * ι g = Matrix.J l k := fun g =>
    SymplecticGroup.mem_iff'.1 (h g)
  refine (isSelfDualityScalar_iff_of_scalar_end hend
    (repPairing _ ι (vector_ρ_eq_toLin' ι) (Matrix.J l k) (-Matrix.J l k) hMN hN hM) _).2
    ((repPairing_comp _ ι (vector_ρ_eq_toLin' ι) (Matrix.J l k) (-Matrix.J l k) hMN hN hM).trans
      ?_)
  congr 1
  simp only [Matrix.J, Fintype.sum_sum_type, Matrix.neg_apply, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.one_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
    neg_neg, mul_neg, mul_ite, mul_one, Finset.sum_neg_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

/-- Every endomorphism of the vector representation of a monoid of matrices is scalar, as soon
as every matrix that commutes with the matrices of the monoid is scalar. -/
theorem exists_eq_smul_id_vector (ι : G →* Matrix n n k)
    (h : ∀ M : Matrix n n k, (∀ g, M * ι g = ι g * M) → ∃ c : k, M = c • 1)
    (f : FDRep.vector ι ⟶ FDRep.vector ι) : ∃ c : k, f = c • 𝟙 (FDRep.vector ι) := by
  let φ : (n → k) →ₗ[k] (n → k) := f.hom.hom.hom
  have hcomm : ∀ g v, φ (Matrix.toLin' (ι g) v) = Matrix.toLin' (ι g) (φ v) := fun g v =>
    congrArg (fun t => t.hom.hom v) (f.comm g)
  obtain ⟨c, hc⟩ := h (LinearMap.toMatrix' φ) fun g => by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    exact LinearMap.ext fun v => hcomm g v
  refine ⟨c, Action.Hom.ext (FGModuleCat.hom_ext ?_)⟩
  change φ = c • LinearMap.id
  apply LinearMap.toMatrix'.injective
  rw [hc, map_smul, LinearMap.toMatrix'_id]

/-- Example. The vector representation of the orthogonal group of `N × N` complex matrices has
the self-duality scalar `N`, the value of the source for the orthogonal group. -/
theorem isSelfDualityScalar_vector_orthogonalGroup (N : ℕ) :
    IsSelfDualityScalar ℂ (FDRep.vector (Matrix.orthogonalGroup (Fin N) ℂ).subtype) (N : ℂ) := by
  have h := isSelfDualityScalar_vector_of_orthogonal (Matrix.orthogonalGroup (Fin N) ℂ).subtype
    (fun g => (Matrix.mem_orthogonalGroup_iff _ _).1 g.2)
    (exists_eq_smul_id_vector _ fun M hM =>
      exists_eq_smul_one_of_commute_orthogonal two_ne_zero fun g hg =>
        hM ⟨g, (Matrix.mem_orthogonalGroup_iff _ _).2 hg⟩)
  rwa [Fintype.card_fin] at h

/-- Example. The vector representation of the symplectic group of `2N × 2N` complex matrices
has the self-duality scalar `-2N`, the value of the source for the symplectic group. -/
theorem isSelfDualityScalar_vector_symplecticGroup (N : ℕ) :
    IsSelfDualityScalar ℂ (FDRep.vector (Matrix.symplecticGroup (Fin N) ℂ).subtype)
      (-(2 * N : ℂ)) := by
  have h := isSelfDualityScalar_vector_of_symplectic (Matrix.symplecticGroup (Fin N) ℂ).subtype
    (fun g => g.2)
    (exists_eq_smul_id_vector _ fun M hM =>
      exists_eq_smul_one_of_commute_symplectic fun g hg => hM ⟨g, hg⟩)
  rwa [Fintype.card_fin] at h

end Forms

/-- Non-example. In vector spaces the plane is its own dual through the standard symmetric
form, with composite `2`, and through the alternating form, with composite `-2`: the plane is
not simple, the composite depends on the pairing, and the plane has no self-duality scalar. -/
theorem not_isSelfDualityScalar_vec_plane (d : ℂ) :
    ¬ IsSelfDualityScalar ℂ (FGModuleCat.of ℂ (Fin 2 → ℂ)) d := by
  rintro ⟨-, h⟩
  have hMN : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, -1; 1, 0] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h1 := (h (matrixPairing 1 1 (one_mul 1))).symm.trans (matrixPairing_comp 1 1 (one_mul 1))
  have h2 := (h (matrixPairing _ _ hMN)).symm.trans (matrixPairing_comp _ _ hMN)
  have h3 : (∑ i : Fin 2, ∑ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℂ) i j *
      (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) = 2 := by
    simp [Matrix.one_apply]
  have h4 : (∑ i : Fin 2, ∑ j : Fin 2, (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) i j *
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) i j) = -2 := by
    simp [Fin.sum_univ_two]
    norm_num
  rw [h3] at h1
  rw [h4] at h2
  have h6 := sub_eq_zero.2 (h1.symm.trans h2)
  rw [← sub_smul] at h6
  norm_num at h6
  exact one_ne_zero (α := ℂ)
    ((fgModuleCat_isTensor (k := ℂ)).unit_end.1 (by rw [map_one, map_zero]; exact h6))

end SelfDualityScalarSanity

end TubaWenzl
